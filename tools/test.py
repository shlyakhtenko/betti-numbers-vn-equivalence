from html.parser import HTMLParser
import re, unittest, json, subprocess, shutil
from audit import ROOT, parse, verified, ALLOWED
from render import render, data, next_target, next_step

class Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.depth=0
        self.rows=[]
        self.section=None
    def handle_starttag(self, tag, attrs):
        a=dict(attrs)
        if tag=='section': self.section=a['id']
        if tag=='details':
            if not self.depth:
                assert a.get('class')=='entry'
                self.rows.append(dict(id=a['id'],state=a['data-state'],section=self.section,text=''))
            self.depth+=1
    def handle_endtag(self,tag):
        if tag=='details': self.depth-=1
        if tag=='section': self.section=None
    def handle_data(self,d):
        if self.depth: self.rows[-1]['text']+=' '+d

class Checks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.page=Page()
        cls.html=(ROOT/'index.html').read_text()
        cls.page.feed(cls.html)
        cls.report,cls.meta,cls.lookup=data()

    def test_fresh(self):
        self.assertEqual(render(),self.html)
        self.assertIn("Last verified", self.html)
        self.assertIn(self.report["checked_at"][11:16], self.html)
        self.assertNotIn('@@',self.html)
        self.assertNotRegex(self.html, r'<(?:script|img|link)[^>]+(?:src|href)=')
        self.assertEqual(self.page.depth,0)
        self.assertEqual(len(self.page.rows),len(self.lookup))

    def test_next_step(self):
        priority = self.meta["priority"]
        self.assertIn(next_step(self.lookup, priority), self.html)
        rows = {k: dict(v) for k, v in self.lookup.items()}
        while any(t["state"] != "checked" for t in rows.values()):
            row = next_target(rows, priority)
            self.assertIsNotNone(row)
            self.assertNotEqual(row["state"], "checked")
            self.assertTrue(all(rows[k]["state"] == "checked" for k in row["deps"]))
            self.assertTrue(row["todo"])
            row["state"] = "checked"
        self.assertIsNone(next_target(rows, priority))
        self.assertEqual(next_step(rows, priority), "All targets are checked.")

    def test_prime_independent_of_treeability(self):
        self.assertNotIn("Bprime", self.lookup)
        self.assertIn("RandomTree.examples", self.lookup["B"]["endpoints"])
        self.assertIn("Microstates.DirectPrime.pair", self.lookup["B"]["names"])
        pending = ["DirectPrime"]
        seen = set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            source = (ROOT / "Microstates" / (name + ".lean")).read_text()
            self.assertNotRegex(source, r"(?m)^import Microstates\s*$")
            pending.extend(re.findall(r"(?m)^import Microstates\.(\w+)", source))
        self.assertIn("Prime", seen)
        self.assertIn("Examples", seen)
        self.assertNotIn("Treeability", seen)

    def test_vendored_imports(self):
        from hashlib import sha256
        files=json.loads((ROOT/'reuse.json').read_text())['files']
        lake=(ROOT/'lakefile.toml').read_text()
        roots=set(re.findall(r'\[\[lean_lib\]\]\s*name\s*=\s*"([^"]+)"',lake))
        self.assertNotRegex(lake,r'(?m)^\s*path\s*=')
        self.assertEqual(lake.count('[[require]]'),1)
        self.assertIn('name = "mathlib"',lake)
        for path,digest in files.items():
            f=ROOT/path
            self.assertTrue(f.resolve().is_relative_to(ROOT) and not f.is_symlink())
            self.assertIn(path.split('/')[0],roots)
            self.assertEqual(sha256(f.read_bytes()).hexdigest(),digest)
            for module in re.findall(r'^(?:public )?import (\S+)',f.read_text(),re.M):
                if module.split('.')[0]!='Mathlib':
                    self.assertIn(module.replace('.','/')+'.lean',files,path)

    def test_definitions(self):
        entries={r['id']:r['text'] for r in self.page.rows}
        self.assertIn('Section 6 (Applications) excluded', self.html)
        for letter in 'ABC':
            self.assertIn('Definitions.theorem'+letter, self.lookup[letter]['endpoints'])
        self.assertIn('AlgebraGenerators.arbitrary', self.lookup['C']['endpoints'])
        self.assertIn('def Estimates',entries['r2.3'])
        self.assertIn('def firstBetti',entries['rdim'])
        self.assertIn('def harmonic',entries['rdim'])
        self.assertNotIn('def firstBetti',entries['rA'])

    def test_trust(self):
        for evidence in ["", "'x' depends on axioms: [sorryAx]", "'x' depends on axioms: [Extra]"]:
            with self.assertRaises(ValueError): parse("x : True\n"+evidence,{'x':{}})
        for n,r in self.report['theorems'].items():
            self.assertTrue(set(r['axioms'])<=ALLOWED)
            self.assertIn(n.split('.')[-1],(ROOT/r["file"]).read_text().splitlines()[r["line"]-1])
            self.assertTrue(r['signature'].startswith(n))

    def test_scope(self):
        for row in self.page.rows:
            t=self.lookup[row['id'][1:]]
            self.assertEqual(row['section'],'s'+t['section'])
            self.assertEqual(row['state'],t['state'])
            self.assertIn(row['state'],('checked','partial','open'))
            self.assertEqual(bool(t['endpoints']),row['state']=='checked')
            for n in t['names']: self.assertIn(n,row['text'])
        self.assertIn('Theorem 4.2',self.lookup['C']['ref'])
        self.assertNotIn('4.2',self.lookup)
        self.assertIn('Theorem 5.1',self.lookup['B']['ref'])
        self.assertNotIn('5.1',self.lookup)
        self.assertEqual(len(self.meta['sections']),5)

    def test_exclusion(self):
        from references import validate
        meta=json.loads((ROOT/'targets.json').read_text())
        meta['excluded']['6']['anchors'].append('thm:main')
        with self.assertRaises(ValueError): validate(meta)

    def test_stale_labels(self):
        from references import validate
        for field,value in [('pages','1'),('anchors',{'thm:examples':'6.1'}),('source',[[112,124]])]:
            meta=json.loads((ROOT/'targets.json').read_text())
            next(t for t in meta['targets'] if t['id']=='B')[field]=value
            with self.assertRaises(ValueError): validate(meta)

    @unittest.skipUnless(shutil.which("node"),"Node unavailable")
    def test_controls(self):
        js=re.search(r'<script>(.*?)</script>',self.html,re.S)[1]
        mock=(ROOT/'tools/controls.js').read_text()
        a,b=mock.split('// INSERT PAGE SCRIPT')
        subprocess.run(['node'],text=True,check=True,input="const raw="+json.dumps(self.page.rows)+";\n"+a+js+b)

if __name__=='__main__': unittest.main()
