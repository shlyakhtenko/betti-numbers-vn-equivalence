// Unit test the dashboard script using the rows and text from the rendered file.
const assert = require('node:assert/strict');
const elements = {};
function elem(id) {
  const o = {id, hidden:false, open:false, value:'', addEventListener(k,fn){o[k]=fn},
    scrollIntoView(){}, classList:{contains:k=>k==='entry' && id.startsWith('r')},
    closest:s=>null};
  elements[id]=o; return o;
}
for(const name of ['query','filter','toggle','reset','count','empty']) elem(name);
const entries=raw.map(r=>Object.assign(elem(r.id),{dataset:{state:r.state},textContent:r.text,innerText:r.text,section:r.section}));
const sections=[...new Set(raw.map(r=>r.section))].map(id=>Object.assign(elem(id),{querySelector:s=>entries.find(t=>t.section===id&&!t.hidden)}));
const document={getElementById:id=>elements[id],querySelectorAll:s=>s==='.entry'?entries:s==='main section'?sections:[]};
const location={hash:''},window={addEventListener(){}};
// INSERT PAGE SCRIPT
q.value='regular_kernel';q.input();
assert.deepEqual(entries.filter(x=>!x.hidden).map(x=>x.id),['rfox']);
toggle.onclick();assert.equal(elements.rfox.open,true);
toggle.onclick();assert.equal(elements.rfox.open,false);
q.value='no-result-xy123';q.input();assert.equal(elements.empty.hidden,false);
elements.reset.onclick();assert.equal(elements.empty.hidden,true);
f.value='partial';f.change();assert(entries.every(x=>x.hidden===(x.dataset.state!=='partial')));
// A visible target keeps the filter. Navigating to a hidden one clears it.
const shown=entries.find(x=>!x.hidden);
if(shown){go('#'+shown.id);assert(shown.open);assert.equal(f.value,'partial')}
const hidden=entries.find(x=>x.hidden);
if(hidden){go('#'+hidden.id);assert(hidden.open&&!hidden.hidden);assert.equal(f.value,'')}
assert.equal(entries.filter(x=>!x.hidden).length,entries.length);
