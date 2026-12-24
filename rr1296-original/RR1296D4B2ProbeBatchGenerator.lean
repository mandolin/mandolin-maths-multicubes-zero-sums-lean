import RR1296D4B2AuditMasterCache
import RR1296D4B2AuditFourAdd
import RR1296D4B2AuditExtendedReceipt
namespace RR1296D4B2ProbeBatchGenerator
open RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditFourAdd RR1296D4B2AuditMasterCache Multicubes
def qinv (a:Q):Q:=
 let d:=a.1^2-a.1*a.2+a.2^2
 ((a.1-a.2)/d,-a.2/d)
def finv (a:Four):Four:=⟨a.plus⁻¹,a.minus⁻¹,qinv a.qp,qinv a.qm⟩
structure Candidate where
 perm:Array Nat
 cols:Array Nat
 swapRows:Array Nat
 lower:Array (Array Four)
 upper:Array (Array Four)
 valid:Bool
def make (rows:List (List Four))(width:Nat):Candidate:=Id.run do
 let f:=rows.length
 let m:=rows.head!.length
 let mut A:=rows.toArray.map List.toArray
 let mut L:=Array.replicate f (Array.replicate f zeroF)
 let mut P:=(List.range f).toArray
 let mut J:Array Nat:=#[]
 let mut K:Array Nat:=#[]
 let mut ok:=true
 for c in [:(min width m)] do
  let t:=J.size
  if t≥f then break
  match (List.range (f-t)).find? (fun r=>decide ((A[t+r]!)[c]!.plus≠0)) with
  | none => pure ()
  | some k0 =>
   let k:=t+k0
   let pr:=A[k]!
   let tr:=A[t]!
   A:= (A.set! k tr).set! t pr
   let pk:=P[k]!
   let pt:=P[t]!
   P:=(P.set! k pt).set! t pk
   let mut lk:=L[k]!
   let mut lt:=L[t]!
   for h in [:t] do
    let a:=lk[h]!
    let b:=lt[h]!
    lk:=lk.set! h b
    lt:=lt.set! h a
   L:=(L.set! k lk).set! t (lt.set! t oneF)
   let pv:=pr[c]!
   if allUnits pv then
    J:=J.push c
    K:=K.push k
    let pi:=finv pv
    for r in [t+1:f] do
     let row:=A[r]!
     let ell:=fourMul row[c]! pi
     L:=L.set! r ((L[r]!).set! t ell)
     let new:=(List.range m).toArray.map (fun j=>fourSub row[j]! (fourMul ell pr[j]!))
     A:=A.set! r new
   else
    ok:=false
    break
 return ⟨P,J,K,L,A,ok && decide (J.size=f)⟩
def inversePerm (P:Array Nat):Array Nat:=
 (List.range P.size).toArray.map (fun r=>P.toList.findIdx (fun v=>v==r))
def orders (P K:Array Nat):Array (Array Nat):=Id.run do
 let mut cur:=inversePerm P
 let mut arr:=#[cur]
 for t in [:K.size] do
  let k:=K[t]!
  let a:=cur[t]!
  let b:=cur[k]!
  cur:=(cur.set! k a).set! t b
  arr:=arr.push cur
 return arr
open System RR1296D4B2AuditLinearBatch RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel
def base:Nat:=2^45
def coord (x:Four)(j:Nat):Nat:=
 if j=0 then x.plus.val else if j=1 then x.minus.val else
 if j=2 then x.qp.1.val else if j=3 then x.qp.2.val else
 if j=4 then x.qm.1.val else x.qm.2.val
def pack (v:List Nat):Nat:=v.foldr (fun d acc=>d+base*acc) 0
def packedA (c:Candidate):Array (Array Nat):=
 c.lower.map fun row=>(List.range 6).toArray.map fun j=>pack (row.toList.map fun x=>coord x j)
def packedC (c:Candidate):Array (Array Nat):=
 (List.range (c.cols.back!+1)).toArray.map fun col=>
  (List.range 6).toArray.map fun j=>pack ((c.upper.toList.map fun row=>coord row[col]! j).reverse)
def nstr (r:Array Nat):String:="#["++String.intercalate "," (r.toList.map toString)++"]"
def mstrNat (r:Array (Array Nat)):String:="#[\n"++String.intercalate ",\n" (r.toList.map nstr)++"]"
def exportLabel (id:Nat)(c:Candidate):String:=
 let keep:=(List.range c.upper[0]!.size).filter (fun j=> !(c.cols.contains j)) |>.toArray
 let q:=c.cols++keep
 String.intercalate "\n" [
 s!"namespace L{id}",
 s!"def b : RRLabel:=labelLinear ⟨{id},by decide⟩",
 "abbrev f:=nfix b", "abbrev n:=rankWidth b",
 "lemma hf:0<f:=by decide +kernel",
 s!"def pa : Array (Array Nat):={mstrNat (packedA c)}",
 s!"def pc : Array (Array Nat):={mstrNat (packedC c)}",
 s!"def pp : Array Nat:={nstr c.perm}",
 s!"def oo : Array (Array Nat):={mstrNat (orders c.perm c.swapRows)}",
 s!"def jj : Array Nat:={nstr c.cols}",
 s!"def kk : Array Nat:={nstr c.swapRows}",
 s!"def qq : Array Nat:={nstr q}",
 s!"def qi : Array Nat:={nstr (inversePerm q)}",
 s!"def keep : Array Nat:={nstr keep}",
 "def pfun (r:Fin f):Fin f:=⟨pp[r.val]!%f,Nat.mod_lt _ hf⟩",
 "def ofun (t:Nat)(r:Fin f):Fin f:=⟨(oo[t]!)[r.val]!%f,Nat.mod_lt _ hf⟩",
 "def qfun (r:Fin n):Fin n:=⟨qq[r.val]!%n,Nat.mod_lt _ (width_pos b)⟩",
 "def qifun (r:Fin n):Fin n:=⟨qi[r.val]!%n,Nat.mod_lt _ (width_pos b)⟩",
 "def d : PackedLabelData b:=⟨(fun r j=>(pa[r]!)[j.val]!), (fun c j=>(pc[c]!)[j.val]!), pfun,ofun,(fun t=>jj[t]!),(fun t=>kk[t]!),qfun,qifun,(fun k=>keep[k.val]!)⟩",
 "theorem checked:ProbeChecks b (2^45) 100049 hf (width_pos b) (fixed_width b) d:=by decide +kernel",
 "theorem receipt:ExtendedReceipt b:=Or.inr ⟨hf,d,checked⟩",
 "#print axioms checked", "#print axioms receipt",
 s!"end L{id}", ""]
def frozenIds:List Nat:=[0,688,689,1292,1294,1295]
def run (start stop:Nat)(out:FilePath):IO Unit:=do
 if start≥stop || stop>1296 || stop-start>16 then throw (IO.userError "Expected nonempty half-open range within 0..1296, at most16.")
 let ids:=List.range (stop-start)|>.map (start+·)
 if ids.any (fun i=>frozenIds.contains i) then throw (IO.userError "Range intersects immutable already-verified labels; split the range.")
 let ns:=s!"RR1296D4B2ProbeBatch{start}To{stop}"
 let mut code:=String.intercalate "\n" [
 "import RR1296D4B2AuditExtendedReceipt",
 s!"namespace {ns}",
 "open Multicubes RR1296D4B2AuditLinearBatch RR1296D4B2AuditExtendedReceipt RR1296D4B2AuditUnifiedProbeReceipt RR1296D4B2AuditUnifiedPackedReceipt RR1296D4B2AuditLabelRankBoundary RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel",
 "set_option maxRecDepth 100000","set_option maxHeartbeats 12000000",""]
 for id in ids do
  let b:=labelLinear ⟨id%1296,by omega⟩
  let f:=nfix b
  let n:=rankWidth b
  let c:=make (cachedFull b) (f+18)
  if !c.valid || c.perm.size != f || c.upper[0]!.size != n || c.cols.size != f then
   throw (IO.userError s!"Untrusted candidate generation did not complete for label {id}")
  code:=code++exportLabel id c++"\n"
  IO.println s!"candidate {id} mask={id/81} trit={id%81} f={f} n={n} pivots={c.cols.size} probeWidth={c.cols.back!+1}; not proof"
 code:=code++s!"theorem range_receipts (k:Fin {stop-start}):ExtendedReceipt (labelLinear (batchIndex {start} {stop-start} (by decide) k)):=by\n fin_cases k\n"
 for id in ids do
  code:=code++s!" · exact L{id}.receipt\n"
 code:=code++s!"#print axioms range_receipts\nend {ns}\n"
 IO.FS.createDirAll out
 let target:=out / (ns++".lean")
 if ←target.pathExists then throw (IO.userError "Refusing to overwrite existing batch source.")
 IO.FS.writeFile target code
 IO.println s!"Wrote {target}; candidate generation only. Compile the emitted source for mathematical acceptance."
end RR1296D4B2ProbeBatchGenerator
def main (args:List String):IO Unit:=do
 match args with
 | [a,b,out] =>
   match a.toNat?,b.toNat? with
   | some start,some stop => RR1296D4B2ProbeBatchGenerator.run start stop ⟨out⟩
   | _,_=>throw (IO.userError "Invalid numeric range.")
 | _=>throw (IO.userError "Usage: lean --run Generator.lean START STOP OUTPUT_DIRECTORY")



