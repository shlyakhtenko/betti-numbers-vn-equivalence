"""Render the offline dashboard only from an up-to-date proof audit."""
from pathlib import Path
from datetime import datetime
from collections import Counter
from html import escape as e
from hashlib import sha256
import re, json, sys
from audit import ROOT, verified, require

from references import validate

def data():
    report=verified()
    meta=json.loads((ROOT/"targets.json").read_text())
    for p,h in meta["manuscript"].items():
        require(sha256((ROOT/p).read_bytes()).hexdigest()==h, "Manuscript changed. Review mappings for "+p)
    validate(meta)
    rows=meta["targets"]
    lookup={r["id"]:r for r in rows}
    require(len(rows)==len(lookup),"Duplicate target")
    proved=report["theorems"]
    used=set()
    for t in rows:
        require(1<=int(t["section"])<=len(meta["sections"]), "Missing section")
        require(all(s in lookup for s in t["deps"]), "Dangling dependency")
        names=[]
        for m in t["modules"]:
            found=[n for n in proved if n=="Microstates."+m or n.startswith("Microstates."+m+".")]
            require(found, "No theorem for "+m)
            names.extend(found)
        require(len(names)==len(set(names)) and used.isdisjoint(names), "A proof was counted twice in "+t['ref'])
        used.update(names)
        require(all(proved[n]['root']=='Microstates' for n in names), "Check scope")
        t["names"]=names
        require(bool(names)==bool(t["proved"]), "Explain the proof status for "+t["ref"])
        if t["endpoints"]:
            require(all("Microstates."+n in names for n in t["endpoints"]) and not t["todo"],
                    "Missing audited endpoint or outstanding obligations for "+t["ref"])
            state="checked"
        else:
            require(t["todo"],"Describe remaining work for "+t["ref"])
            state="partial" if names else "open"
        t["state"]=state
    require(used=={n for n in proved if proved[n]['root']!='Reused'}, "Every new theorem needs exactly one target")
    def visit(i,path):
        require(i not in path,"Circular dependency at "+i)
        for j in lookup[i]["deps"]:
            require(lookup[i]["state"]!="checked" or lookup[j]["state"]=="checked","Checked result needs open target")
            visit(j,path+[i])
    for i in lookup: visit(i,[])
    return report,meta,lookup

def next_target(lookup, priority):
    require(set(priority) <= lookup.keys(), "Unknown priority target")
    for key in dict.fromkeys([*priority, *lookup]):
        row = lookup[key]
        if row["state"] != "checked" and all(lookup[d]["state"] == "checked" for d in row["deps"]):
            return row
    return None

def next_step(lookup, priority):
    row = next_target(lookup, priority)
    if row is None:
        return "All targets are checked."
    return f'<a href="#r{e(row["id"])}">{e(row["ref"])}</a> · {e(row["todo"])}'

def formula(text):
    s=e(text)
    s=s.replace('ℒ_{μ_A}', 'ℒ<sub>μ<sub>A</sub></sub>')
    s=re.sub(r'_\{([^}]+)\}',r'<sub>\1</sub>',s)
    return re.sub(r'_(\w)',r'<sub>\1</sub>',s)

def render():
    report,meta,lookup=data()
    tex=[line.rstrip() for line in (ROOT/"paper/Microstates.tex").read_text().splitlines()]
    proofs=report["theorems"]
    def row(t):
        state=t['state']
        page="pp." if re.search("[,–]",t["pages"]) else "p."
        html=f'''<details class="entry" id="r{t['id']}" data-state="{state}">
<summary><span class="head"><span class="ref">{e(t["ref"])}</span><span class="badge {state}">{state.title()}</span>
<span class="page">{page} {e(t['pages'])}</span></span><span class="title">{e(t['title'])}</span>
<span class="claim">{e(t['claim'])}</span>'''
        if t["formula"]:html+=f'<span class="formula">{formula(t["formula"])}</span>'
        html+='</summary><div class="more">'
        if t["deps"]:
            html+='<div class="links">Uses '+''.join(f'<a class="dep" href="#r{d}">{e(lookup[d]["ref"])}</a>' for d in t['deps'])+'</div>'
        if t['proved']:html+='<h3>Proved in Lean</h3><p>'+e(t['proved'])+'</p>'
        if t['todo']:html+='<div class="next"><h3>Remaining work</h3>'+e(t['todo'])+'</div>'
        for lo,hi in t["source"]:
            require(1<=lo<=hi<=len(tex),"Invalid source range")
            html+=f'<details class="code"><summary>Manuscript · Microstates.tex, lines {lo}–{hi}</summary><pre class="tex">{e(chr(10).join(tex[lo-1:hi]))}</pre></details>'
        # Give readers the local meanings of the hypotheses alongside the proofs.
        modules=sorted(set(proofs[n]['file'] for n in t['names']))
        defs=[]
        for module in modules:
            lines=(ROOT/module).read_text().splitlines()
            for i,line in enumerate(lines):
                match=re.match(r"^(?:noncomputable )?def ([\w'₀-₉]+)",line)
                if not match:continue
                end=next((j for j in range(i+1,len(lines)) if re.match(r"^[^\s|]",lines[j])),len(lines))
                defs.append('-- '+Path(module).stem+'.'+match[1]+'  · line '+str(i+1)+'\n'+'\n'.join(lines[i:end]).rstrip())
        if defs:
            body=e('\n\n'.join(defs))
            html+=f'<details class="code"><summary>Lean definitions used here</summary><pre>{body}</pre></details>'
        if t['names']:
            html+=f'<h3 style="margin-top:18px">Lean declarations · {len(t["names"])}</h3>'
        for n in t["names"]:
            r=proofs[n]
            source=(ROOT/r["file"]).read_text().splitlines()
            i=r["line"]-1
            tail=next((j for j in range(i+1,len(source)) if re.match(r"^[^\s|]",source[j])),len(source))
            code='\n'.join(source[i:tail]).rstrip()
            short=n.removeprefix('Microstates.')
            flag=' · endpoint' if short in t["endpoints"] else ''
            ax=', '.join(r['axioms']) or 'none'
            html+=f'''<details class="code"><summary><code>{e(short)}</code>{flag}</summary>
<div class="source">{e(r['file'])} · line {r['line']} · Axioms · {e(ax)}</div>
<h3>Elaborated statement</h3><pre class="tex">{e(r['signature'])}</pre>
<h3>Proof source</h3><pre>{e(code)}</pre></details>'''
        return html+'</div></details>\n'

    counts=Counter(t['state'] for t in lookup.values())
    sizes=Counter(t['root'] for t in proofs.values())
    n=len(lookup)
    nav=body=""
    for i,title in enumerate(meta["sections"],1):
        rows=[t for t in lookup.values() if t["section"]==str(i)]
        nav+=f'<a href="#s{i}"><span>{i}</span>{e(title.split(" · ")[0])}</a>'
        body+=f'<section id="s{i}"><h2><small>§ {i}</small>{e(title)}</h2>'
        if i==4:
            body+='<p class="fine">Theorem 4.2 is tracked with <a href="#rC">Theorem C</a>.</p>'
        body+=''.join(row(t) for t in rows)+'</section>'
    filters=''.join(f'<option value="{s}">{s.title()} ({counts[s]})</option>' for s in ('checked','partial','open'))
    stamp=datetime.fromisoformat(report['checked_at'])
    checkpoint=datetime.fromisoformat((ROOT/'site/checkpoint.txt').read_text().strip())
    fields=dict(CHECKPOINT=checkpoint.strftime('%d %b %Y · %H:%M:%S UTC'),STAMP=stamp.strftime('%d %b %Y · %H:%M UTC%z'),CORE=report['toolchain'].split(':v')[-1],PIN=report['mathlib'][:10],PAGES=meta['pages'],
                DATE=meta['date'],NEXT=next_step(lookup, meta['priority']),HASH=report['sha256'][:16],
                BASE=meta['manuscript']['paper/Microstates.lyx'][:12],
                NPROOFS=sizes["Microstates"],NFILES=len({t['file'] for t in proofs.values() if t['root']=='Microstates'}),
                VENDORED=len(json.loads((ROOT/'reuse.json').read_text())['files']),
                IMPORTED=len({t["file"] for t in proofs.values() if t['root']=='Reused'}),
                NAUDIT=len(proofs),REUSED=sizes["Reused"],CHECKED=counts["checked"],
                TOTAL=n,PARTIAL=counts["partial"],FILTERS=filters,NAV=nav,SECTIONS=body)
    html=(ROOT/"site/template.html").read_text()
    for k,v in fields.items():
        html=html.replace('@@'+k+'@@',str(v))
    require('@@' not in html,"Unfilled template")
    ids=re.findall(r'\bid="([^"]+)"',html)
    require(len(ids)==len(set(ids)),"Duplicate HTML id")
    require(set(re.findall(r'href="#([^"]+)"',html))<=set(ids),"Broken cross-link")
    require(html.count('class="entry"')==len(lookup) and html.count('Elaborated statement')==sizes["Microstates"],"Wrong report counts")
    print(f"{sizes['Microstates']} active proofs · {counts['checked']}/{n} checked · {counts['partial']} partial · {counts['open']} open")
    return html

if __name__=="__main__":
    html=render()
    p=ROOT/"index.html"
    if '--verify' in sys.argv:
        require(p.read_text()==html, 'Regenerate the dashboard with make check')
    else:
        p.write_text(html)
