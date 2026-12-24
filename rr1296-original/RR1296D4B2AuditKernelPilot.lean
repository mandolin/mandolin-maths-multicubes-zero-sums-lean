import RR1296D4B2AuditFourArithmetic
import RR1296D4B2ActualLabelB0FullSource
namespace RR1296D4B2AuditKernelPilot
open Multicubes RR1296D4B2AuditComputableMatrix RR1296D4B2AuditFourArithmetic RR1296D4B2ActualLabelB0FullSource RR1296D4B2FullPhysicalSplit
def auditRow (p:List Four)(r:List Four):List Four:=
 List.zipWith (fun x y=>fourSub (fourMul p.head! x) (fourMul r.head! y)) r.tail p.tail
def auditScan : Nat→List (List Four)→Bool
 | 0, rows => rows.isEmpty
 | fuel+1, rows =>
  if rows.isEmpty then true else
   let k:=rows.findIdx (fun r=>decide (r.head!.plus≠0))
   if k<rows.length then
    let p:=rows[k]!
    if allUnits p.head! then
     auditScan fuel ((rows.set k rows.head!).tail.map (auditRow p))
    else false
   else auditScan fuel (rows.map List.tail)
def auditInput (b:RRLabel):List (List Four):=
 (List.finRange (nfix b)).map fun r=>
  (List.finRange (nfix b+18)).map fun j=>liftFour (fastSample b r (leadCol b j))
def label1:RRLabel:=(fun _=>0,fun j=>if j.val=3 then 1 else 0)
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
lemma label1_check : auditScan (nfix label1+18) (auditInput label1)=true:=by decide +kernel
#print axioms label1_check
end RR1296D4B2AuditKernelPilot


