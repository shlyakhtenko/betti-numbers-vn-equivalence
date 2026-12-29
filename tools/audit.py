"""Build Lean and record the axioms of each project theorem, failing closed."""
from pathlib import Path
from datetime import datetime
from hashlib import sha256
import json, re, subprocess, sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
THEOREM = re.compile(r'^(?:@\[[^\n]+?\] )?(?:lemma|theorem) ([\w.\']+)', re.M)


def sources():
    base = ROOT
    files = sorted((base / 'Microstates').rglob('*.lean'))
    files = [p for p in files if '.lake' not in p.relative_to(base).parts]
    files.extend([base / 'Microstates.lean'])
    return base, files


def fingerprint(base, files):
    h = sha256()
    for f in files + [base / 'lean-toolchain', base / 'lakefile.toml', base / 'lake-manifest.json']:
        h.update(f.relative_to(ROOT).as_posix().encode() + b'\0' + f.read_bytes() + b'\0')
    return h.hexdigest()


def declarations(files):
    entries = {}
    for file in files:
        source = file.read_text()
        if re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|implemented_by)\b', source):
            raise ValueError(f'Unexpected proof escape or axiom in {file.name}')
        for match in THEOREM.finditer(source):
            namespace = re.search(r'^namespace (\S+)',source,re.M)[1]
            name = namespace + '.' + match[1]
            if name in entries:
                raise ValueError(f'Duplicate declaration {name}')
            entries[name] = dict(file=file.relative_to(ROOT).as_posix(),
                                 line=source.count('\n', 0, match.start()) + 1)
    if not entries:
        raise ValueError('No declarations found')
    return entries


def parse(log, entries):
    # Process the ordered #check / #print pairs once, including multiline
    # signatures. Match each report to its requested declaration.
    end=0
    reports=re.finditer(r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)
    for name, rec in entries.items():
        hit=next(reports,None)
        require(hit is not None and hit[1]==name, f'Missing or out-of-order evidence for {name}')
        axioms={a.strip() for a in (hit[2] or '').split(',') if a.strip()}
        require(axioms<=ALLOWED, f'Unapproved axioms for {name}: {axioms - ALLOWED}')
        sig=re.search(rf"^{re.escape(name)}(?=\s|:|\.{{).*",log[end:hit.start()],re.S|re.M)
        require(sig is not None, f'Missing signature for {name}')
        rec['signature']=sig[0].strip()
        rec['axioms']=sorted(axioms)
        end=hit.end()
    require(next(reports,None) is None, 'Unexpected extra audit evidence')


def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def snapshot():
    base, files = sources()
    roots = {}
    for root in ("Microstates",):
        text=(ROOT/(root+".lean")).read_text()
        require(all(not s.strip() or s.startswith(("--","import Microstates.")) for s in text.splitlines()),
                "Entrypoints only contain imports")
        for m in re.findall(r"^import Microstates\.(\w+)$", text, re.M):
            require(m not in roots, "Duplicate root import "+m)
            roots[m]=root
    require(set(roots)=={f.stem for f in files[:-1]}, "Add each module to exactly one root")
    reuse=json.loads((ROOT/'reuse.json').read_text())
    deps=[ROOT/p for p in sorted(reuse['files'])]
    actual={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
            for base0 in ('Complementation','FreeComplements','CStarAbsorption') for p in (ROOT/base0).rglob('*.lean')}
    require(reuse['files']==actual, 'Reused source differs from the recorded snapshot')
    # All vendored files are hash-checked. Count and audit the full dependency
    # closure of the current Lean root, excluding unused reference sources.
    pending=list(files)
    reached=set()
    while pending:
        for line in pending.pop().read_text().splitlines():
            imp=re.match(r'^\s*(?:public\s+)?import\s+(.*)',line)
            if not imp: continue
            names=imp[1].split('--')[0].split()
            for module in names:
                if module.split('.')[0] in ('Mathlib','Microstates'): continue
                rel=module.replace('.','/')+'.lean'
                require(rel in actual,'Unrecorded dependency: '+rel)
                if rel not in reached:
                    reached.add(rel)
                    pending.append(ROOT/rel)
    entries=declarations(files+[ROOT/p for p in sorted(reached)])
    for f in files[:-1]:
        s=f.read_text()
        require(re.findall(r"^namespace (\S+)", s, re.M)==["Microstates."+f.stem], "Check namespace "+str(f))
        require(THEOREM.search(s), "Missing public theorems in "+str(f))
        for imp in re.findall(r'^import (\S+)',s,re.M):
            require(imp.startswith("Mathlib.") or imp.replace(".", "/")+".lean" in actual or (imp.startswith("Microstates.") and
                 roots[imp.split(".")[1]] == roots[f.stem]), "Unexpected import "+imp)
    for t in entries.values():
        t['root']='Reused' if t['file'] in actual else roots[Path(t['file']).stem]
    pkg=json.loads((ROOT/'lake-manifest.json').read_text())['packages']
    return dict(toolchain=(ROOT/'lean-toolchain').read_text().strip(),
                mathlib=next(x["rev"] for x in pkg if x["name"]=="mathlib"),
                sha256=fingerprint(base,files+deps+[ROOT/'reuse.json']), reuse= reuse['commit'], theorems=entries)

def audit():
    report=snapshot()
    subprocess.run(['lake','build','Microstates'],cwd=ROOT,check=True)
    actual=subprocess.check_output(['git','-C',str(ROOT/'.lake/packages/mathlib'),
                                    'rev-parse','HEAD'],text=True).strip()
    require(actual==report['mathlib'], "Mathlib revision mismatch")
    v=subprocess.check_output(['lake','env','lean','--version'],cwd=ROOT,text=True)
    require("version "+report["toolchain"].split(":v")[1]+"," in v, "Lean version mismatch")
    check=ROOT/'.lake/Audit.lean'
    check.write_text("import Microstates\n"+
                     "".join(f'#check {n}\n#print axioms {n}\n' for n in report["theorems"]))
    proc=subprocess.run(['lake','env','lean',str(check)],cwd=ROOT,capture_output=True,text=True)
    if proc.returncode:
        sys.exit(proc.stdout+proc.stderr)
    parse(proc.stdout,report['theorems'])
    require(report['sha256']==snapshot()['sha256'], "Sources changed during verification")
    report['checked_at']=datetime.now().astimezone().isoformat(timespec='seconds')
    (ROOT/'proofs.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
    print(f'Checked {len(report["theorems"])} public theorems. All transitive axioms allowed.')

def verified():
    report=json.loads((ROOT/'proofs.json').read_text())
    now=snapshot()
    require(all(report[k]==now[k] for k in ['sha256','toolchain','mathlib','reuse']), 'Stale audit. Run make check.')
    require(report['theorems'].keys()==now['theorems'].keys(), 'Stale theorem list')
    for n,t in report['theorems'].items():
        require(all(t[k]==v for k,v in now['theorems'][n].items()) and
                t['signature'].startswith(n) and set(t['axioms'])<=ALLOWED, 'Invalid record for '+n)
    return report

if __name__=='__main__':
    audit()
