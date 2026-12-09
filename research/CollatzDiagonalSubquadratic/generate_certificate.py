from pathlib import Path
w=Path(__file__).resolve().parent
def build(q,kmax,smax,targets):
 width=24
 row=[[int(s==0 and r%3!=0) for r in range(q)] for s in range(smax+1)]
 lines=['import Mathlib','namespace DiagonalCertificate','set_option maxRecDepth 100000','set_option maxHeartbeats 0','def entry (p r : ℕ) := (p >>> (24*r)) % 16777216','def valid (v a b : ℕ) (_s r : ℕ) : Bool :=','  decide (entry v (r%243) ≤ entry a (2*r%243) + (if r%3=2 then entry b (((2*r-1)/3)%243) else 0))','']
 for k in range(kmax+1):
  vals=[sum(n<<(width*i) for i,n in enumerate(v)) for v in row]
  assert all(n<(1<<width) for v in row for n in v)
  lines+=['def row'+str(k)+' : Array ℕ := #['+',\n'.join(hex(n) for n in vals)+']']
  if k:
   lines += [f'theorem row{k}_ok : (List.range {smax+1}).all (fun s =>',f'  (List.range 729).all (valid (row{k}[s]!) (row{k-1}[s]!) (row{k-1}[s-1]!) s)) = true := by decide +kernel']
  else:
   lines += [f'theorem row0_ok : (List.range {smax+1}).all (fun s => (List.range 243).all (fun r => decide (entry (row0[s]!) r ≤ if s=0 ∧ r%3≠0 then 1 else 0))) = true := by decide +kernel']
  if k in targets:
   s,m=targets[k]
   print(k,s,min(row[s][r] for r in range(q) if r%3))
   lines += [f'theorem bound{k} : (List.range 243).all (fun r => decide (r%3=0 ∨ {m} ≤ entry (row{k}[{s}]!) r)) = true := by decide +kernel']
  row=[[prev[2*r%q]+(min(row[max(s-1,0)][((2*r-1)//3+j*q//3)%q] for j in range(3)) if r%3==2 else 0) for r in range(q)] for s,prev in enumerate(row)]
 lines+=['end DiagonalCertificate']
 (w/'PackedCounts.lean').write_text('\n'.join(lines)+'\n')
build(243,40,10,{25:(6,250),40:(10,14168)})
