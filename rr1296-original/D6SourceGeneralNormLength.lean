import D6SourceGeneralNorm
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts
variable {A:Type*}[CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
local notation "AT" => SourceAtom (Fin 364) A
lemma atomPolyAdd_length (d:Fin 364→A)(a b:List AT):(atomPolyAdd d a b).length=max a.length b.length:=by simp [atomPolyAdd]
lemma atomPolySub_length (d:Fin 364→A)(a b:List AT):(atomPolySub d a b).length=max a.length b.length:=by rw [atomPolySub,atomPolyAdd_length];simp [atomPolyNeg]
lemma atomPolyScale_length (d:Fin 364→A)(u i q eu ei:C0)(a:List AT)(b:AT):(atomPolyScale d u i q eu ei a b).length=a.length:=by simp [atomPolyScale]
lemma atomPolyCb_length (d:Fin 364→A)(u i q eu ei:C0)(a:List AT):(atomPolyCb d u i q eu ei a).length=3*a.length-2:=by
 unfold atomPolyCb atomPolySq
 rw [atomPolyMul_length,atomPolyMul_length]
 omega
attribute [local irreducible] atomPolyMul atomPolyAdd atomPolySub atomPolyCb atomPolyScale
lemma atomNor_length (r:Nat)(hr:0<r)(d:Fin 364→A)(u i q eu ei:C0)(a b c P:List AT)
 (ha:a.length=r+4)(hb:b.length=r+2)(hc:c.length=r)(hP:P.length=7):
 (atomNor d u i q eu ei a b c P).length=3*r+10:=by
 unfold atomNor
 rw [atomPolySub_length,atomPolyAdd_length,atomPolyCb_length,atomPolyMul_length,atomPolyAdd_length,atomPolyCb_length,atomPolyMul_length,atomPolyCb_length,
 atomPolyScale_length,atomPolyMul_length,atomPolyMul_length,atomPolyMul_length,ha,hb,hc,hP]
 omega
lemma sourceNormGeneral_length (r:Nat)(hr:0<r)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA):
 (sourceNormGeneral r T d u i q eu ei a).length=3*r+10:=by
 unfold sourceNormGeneral
 exact atomNor_length r hr d u i q eu ei _ _ _ _ (by simp [generalA]) (by simp [generalB]) (by simp [generalC]) rfl
lemma sourceLabel_degree_sum (exp:Fin 9→Nat):
 ((List.finRange 9).map (fun j=>exp j*sourceBlockDegree j)).sum=
 3*exp 0+6*exp 2+6*exp 3+exp 4+2*exp 5+4*exp 6+4*exp 7+exp 8:=by
 have h:List.finRange 9=[0,1,2,3,4,5,6,7,8]:=by decide
 rw [h]
 simp [sourceBlockDegree]
 <;> ring
theorem sourceGeneralH_length_from_label (d:Fin 364→A)(u i q eu ei:C0)(exp:Fin 9→Nat)(r:Nat)
 (h:3*exp 0+3*exp 1+6*exp 2+6*exp 3+exp 4+2*exp 5+4*exp 6+4*exp 7+exp 8+18=3*r):
 (sourceHGeneral d u i q eu ei exp).length+27+3*exp 1=3*r+10:=by
 rw [sourceHGeneral_length,sourceLabel_degree_sum]
 omega
#print axioms sourceNormGeneral_length
#print axioms sourceGeneralH_length_from_label
end AtlasD6SourceCell
