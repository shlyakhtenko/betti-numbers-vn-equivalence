"""Compare source anchors with a clean LaTeX build. Never edit the LyX source."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json, re, subprocess, shutil
from hashlib import sha256

ROOT=Path(__file__).resolve().parents[1]

def compiled(directory):
    base=Path(directory)/'Microstates'
    log=base.with_suffix('.log').read_text(errors='replace')
    if re.search(r'undefined references|undefined citations|multiply defined|Rerun to get',log):
        raise ValueError('LaTeX cross references have not settled')
    labels={key:[num,int(page)] for key,num,page in re.findall(
        r'^\\newlabel\{([^}]+:[^}]+)\}\{\{([^}]+)\}\{(\d+)\}',base.with_suffix('.aux').read_text(),re.M)}
    return dict(pages=int(re.search(r'Output written on .*?\((\d+) pages',log)[1]),
                tex=sha256(base.with_suffix('.tex').read_bytes()).hexdigest(),labels=labels)

def validate(meta):
    record=json.loads((ROOT/'paper/references.json').read_text())
    if meta['pages']!=record['pages'] or record['tex']!=meta['manuscript']['paper/Microstates.tex']:
        raise ValueError('Stale pagination')
    lines=(ROOT/'paper/Microstates.tex').read_text().splitlines()
    tex=' '.join(' '.join(lines).split())
    def body(label,env):
        return tex.split(r'\label{'+label+'}',1)[1].split(r'\end{'+env+'}',1)[0].strip()
    for first,repeat in [('thm:main','thm:dimension'),('thm:counter','thm:examples')]:
        if r'\begin{mainresult}[Theorem~\ref{'+repeat+r'}] \label{'+first+'}' not in tex:
            raise ValueError('Wrong cross-reference for '+first)
        a,b=body(first,'mainresult'),body(repeat,'thm')
        if first=='thm:main':
            # The restatement makes the choice of generating set explicit.
            a,b=[(v.split(' factor.')[0],v.split('Then ')[-1]) for v in (a,b)]
        if a!=b:
            raise ValueError('Review changed restatement of '+first)
    covered=set()
    for row in meta['targets']:
        excerpt='\n'.join('\n'.join(lines[a-1:b]) for a,b in row['source'])
        pages=set()
        for part in row['pages'].split(', '):
            pair=part.split('–')
            pages.update(range(int(pair[0]),int(pair[-1])+1))
        if not pages or min(pages)<1 or max(pages)>record['pages']:
            raise ValueError(row['id']+' invalid page range')
        for label,num in row['anchors'].items():
            actual,page=record['labels'][label]
            if actual!=num or page not in pages or '\\label{'+label+'}' not in excerpt:
                raise ValueError(row['id']+' mismatched anchor '+label)
            kind=label.split(':')[0]
            prefix={'lem':'Lemma','cor':'Corollary','prop':'Proposition','thm':'Theorem'}.get(kind)
            if prefix and row['id']!='betti' and not re.search(
                    re.escape(prefix+' '+num)+r'(?![.0-9])',row['ref']):
                raise ValueError(row['id']+' incorrect displayed reference')
            covered.add(label)
    # Section 6 is part of the manuscript but outside the Lean project.
    boundary=lines.index(r'\section{Applications}\label{sec:applications}')+1
    excluded=meta['excluded']['6']
    labels=set(re.findall(r'\\label\{([^}]+:[^}]+)\}', '\n'.join(lines[boundary-1:])))
    if (excluded['title']!='Applications' or set(excluded['anchors'])!=labels
            or covered & labels or record['labels']['sec:applications'][0]!='6'
            or any(hi>=boundary for row in meta['targets'] for _,hi in row['source'])):
        raise ValueError('Review the boundary of the excluded Applications section')
    missing=set(record['labels'])-covered-labels
    if missing:
        raise ValueError('Unmapped results '+str(missing))

if __name__=='__main__':
    with TemporaryDirectory() as d:
        shutil.copyfile(ROOT/'paper/Microstates.tex',Path(d)/'Microstates.tex')
        for _ in range(3):
            subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error','-interaction=batchmode',
                            'Microstates.tex'],cwd=d,check=True,stdout=subprocess.DEVNULL)
        result=compiled(d)
        if result!=json.loads((ROOT/'paper/references.json').read_text()):
            raise ValueError('Compiled numbering or pagination changed. Review targets.')
        validate(json.loads((ROOT/'targets.json').read_text()))
        print('Verified',len(result['labels']),'compiled labels on',result['pages'],'pages.')
