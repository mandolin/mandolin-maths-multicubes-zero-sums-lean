import RR1296D4B2ActualRawStartupPrincipalSupply
import RR1296D4B2ActualCenteredOrderBasis
namespace RR1296D4B2ActualRawWitnessReadback
open AtlasEmbed AtlasRaw137 AtlasIntegralBasis RR1296D4B2ActualRaw137FourBlocks RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualCenteredOrderBasis Module
lemma actual_witness_x (v:Fin 137→ℤ)(x:Fin 6→ℤ)(hx:∀i:Fin 6,v ⟨i.val,by omega⟩=x i):newX v=x := funext hx
lemma actual_witness_phi (v:Fin 137→ℤ)(x:Fin 6→ℤ)(hx:∀i:Fin 6,v ⟨6+i.val,by omega⟩=x i):newPhi v=x :=funext hx
lemma actual_witness_a (v:Fin 137→ℤ)(x:Fin 16→Fin 6→ℤ)(hx:∀j:Fin 16,∀i:Fin 6,v ⟨40+6*j.val+i.val,by omega⟩=x j i):newA v=x:=funext (fun j=>funext (hx j))
lemma actual_witness_delta_sigma (v:Fin 137→ℤ)(j:Fin 4):actualRawDelta (rInt v) v j=4*sigmaInt v j+1:=by
 unfold actualRawDelta sigmaInt tInput rawBlock
 change (2*v (blockIdx j 0)-1)^2+4*rInt v*v (blockIdx j 1)=_
 ring
lemma actual_witness_center_eq {T:Type*}[CommRing T][IsDomain T][CharZero T](v:Fin 137→ℤ)(d:Fin 4→ℤ)(z:Fin 4→T)
 (hd:∀j,actualRawDelta (rInt v) v j=d j)(hz:∀j,4*(z j^2-z j)+1=(d j:T)):
 ∀j,z j^2=z j+sigmaInt v j := by
 intro j
 have H:=congrArg (fun x:ℤ=>(x:T)) ((actual_witness_delta_sigma v j).symm.trans (hd j))
 push_cast at H
 have J:4*(z j^2-(z j+sigmaInt v j))=0:=by linear_combination hz j-H
 exact sub_eq_zero.mp ((mul_eq_zero.mp J).resolve_left (by norm_num))
lemma actual_upper_beta_tape {T:Type*}[CommRing T](B:Basis (Fin 16×Fin 6) ℤ T)(P:T)(z:Fin 4→T)(hB:∀i,B i=P^i.2.val*centerMon z i.1)(β:T):
 ∃ A:Fin 16→Fin 6→ℤ,β=1+centerEval P z A:=by
 let A:Fin 16→Fin 6→ℤ:=fun j i=>B.equivFun (β-1) (j,i)
 refine ⟨A,?_⟩
 have H:centerEval P z A=β-1:=by rw [centerEval_basis B P z hB];exact B.equivFun.symm_apply_apply (β-1)
 rw [H];ring
#print axioms actual_witness_center_eq
#print axioms actual_upper_beta_tape
end RR1296D4B2ActualRawWitnessReadback
