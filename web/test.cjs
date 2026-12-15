'use strict';
// Offline check with Node.js built-ins. No browser, network or packages required.
const fs=require('node:fs'), path=require('node:path'),vm=require('node:vm'),assert=require('node:assert/strict');
const read=file=>fs.readFileSync(path.join(__dirname,file),'utf8');
const html=read('index.html');
assert.doesNotMatch(html,/https?:|<link |<script src|fetch\(/i);
const scripts=Object.fromEntries([...html.matchAll(/<script id="([^"]+)"[^>]*>([\s\S]*?)<\/script>/g)].map(m=>[m[1],m[2]]));
const inputs=read('../data/optima.csv').trim().split(/\r?\n/).slice(1).map(line=>{
 const c=line.split(',');
 return [+c[0],+c[1],+c[3],+c[5],c[6].split(' ').map(Number)];
});
assert.deepEqual(JSON.parse(scripts.records),inputs);
assert.equal(inputs.length,357);
assert.equal(new Set(inputs.map(([k,L])=>k+'-'+L)).size,357);
const elements=Object.fromEntries([...html.matchAll(/ id="([^"]+)"/g)].map(m=>[m[1],{clientWidth:940,children:[],setAttribute(name,v){this[name]=v}}]));
elements.records.textContent=scripts.records;
const context=vm.createContext({document:{getElementById:id=>elements[id]},window:{addEventListener(type,f){this[type]=f}}});
vm.runInContext(scripts.engine,context);
vm.runInContext(scripts.app,context);
const e=elements;
assert.equal(e.minimum.textContent,13);
assert.equal(e.count.textContent,'6');
let windows=0,checks=0;
for(const row of inputs){
 const [k,L,m,count,marks]=row;
 assert.equal(marks.length,m);
 assert.equal(marks[0],0);
 assert.equal(marks[m-1],L);
 assert.ok(marks.every((x,i)=>!i||x>marks[i-1]));
 assert.ok(context.certify(row));
 // Independent oracle enumerates all candidate starting coordinates, not pairs.
 for(let s=1;s<m-k;s++){
  windows++;
  const alive=new Set(marks);
  for(let j=s;j<s+k;j++)alive.delete(marks[j]);
  const actual=context.windowPairs(row,s);
  assert.deepEqual(Array.from(actual.kept),[...alive]);
  for(let d=1;d<=L;d++){
   checks++;
   const expected=[];
   for(let x=0;x<=L-d;x++)if(alive.has(x)&&alive.has(x+d))expected.push([x,x+d]);
   assert.ok(expected.length);
   assert.equal(JSON.stringify(actual.pairs[d]),JSON.stringify(expected));
  }
 }
 e.k.value=k;e.k.onchange();
 e.length.value=L;e.length.onchange();
 assert.equal(e.minimum.textContent,m);
 assert.equal(e.count.textContent,count.toLocaleString('en-US'));
 e.ruler.clientWidth=320;
 e.window.value=m-k-1;e.window.oninput();
 e.distance.value=L;e.distance.oninput();
 assert.ok(e.pairs.innerHTML.includes('0 ↔ '+L));
 assert.equal(e.coverage.textContent,L+' of '+L+' distances');
 assert.doesNotMatch(e.ruler.innerHTML,/NaN|undefined|Infinity/);
 e.ruler.clientWidth=940;context.window.resize();
}
assert.equal(context.certify([1,6,4,1,[0,1,4,6]]),false);
e.reset.onclick();
assert.equal(e.minimum.textContent,13);
const click=(element,i)=>element.onclick({target:{closest:()=>({dataset:{i}})}});
click(e.map,1);click(e.pairs,1);
assert.match(e.ruler.innerHTML,/2 − 1 = 1/);
console.log('PASS',inputs.length,'cases,',windows,'windows,',checks,'distance checks plus simulated controls.');
