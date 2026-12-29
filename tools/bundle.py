"""Package only the reproducible project files, without .lake or local Git history."""
from zipfile import ZipFile, ZIP_DEFLATED
from audit import ROOT, require
from render import render

def bundle():
    page=ROOT/'index.html'
    require(page.read_text()==render(), 'Stale report')
    name='Microstates-formalization'
    files={ROOT/f for f in ['.gitattributes','.gitignore','README.md','DEFINITION_AUDIT.md','PLAN.md','Makefile','lakefile.toml',
            'lake-manifest.json','lean-toolchain','proofs.json','targets.json','reuse.json',
            'Microstates.lean','site/template.html','site/checkpoint.txt','.githooks/pre-commit','index.html',
            'paper/Microstates.lyx','paper/Microstates.tex','paper/Microstates.pdf','paper/references.json']}
    for d in ['Microstates','FreeComplements','Complementation','CStarAbsorption']:
        files.update((ROOT/d).rglob('*.lean'))
    for glob in ['*.py','*.js']:
        files.update((ROOT/'tools').glob(glob))
    dst=ROOT/(name+'.zip')
    with ZipFile(dst,'w',compression=ZIP_DEFLATED,compresslevel=9) as arc:
        for p in sorted(files):
            arc.write(p,name+'/'+p.relative_to(ROOT).as_posix())
    with ZipFile(dst) as arc:
        require(not arc.testzip() and len(arc.namelist())==len(files), 'Archive failed validation')
        require(all(arc.read(name+'/'+p.relative_to(ROOT).as_posix())==p.read_bytes() for p in files),
                'Bundle failed byte comparison')
    print('Packaged',len(files),'files in',dst.name)

if __name__=='__main__':
    bundle()
