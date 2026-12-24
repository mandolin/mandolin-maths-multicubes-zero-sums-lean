import D6SourceGeneralColumnCenter
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6ActualVmat D6ActualProjectedTagOne D6Tag1PhysicalVmat D6Tag1CenteredPhysical GammaActualFixedBasis GammaActualKxLane
variable {A K:Type*}[CommRing A][Nontrivial A][DecidableEq A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
lemma scalarGeneralPacks (r:Nat)(k:Fin ((r+4)+(r+2)+r)→K)(z:K[X]):
 (∑ j:Fin ((r+4)+(r+2)+r),C (k j)*X^(generalMon r j).1*z^(generalMon r j).2.val)=
 polyOf (fun j:Fin (r+4)=>k ⟨j.val,by omega⟩)+
 polyOf (fun j:Fin (r+2)=>k ⟨r+4+j.val,by omega⟩)*z+
 polyOf (fun j:Fin r=>k ⟨r+4+(r+2)+j.val,by omega⟩)*z^2:=by
 have hA (j:Fin (r+4)):generalMon r (Fin.castAdd r (Fin.castAdd (r+2) j))=(j.val,0):=generalMon_A r j
 have hB (j:Fin (r+2)):generalMon r (Fin.castAdd r (Fin.natAdd (r+4) j))=(j.val,1):=generalMon_B r j
 have hC (j:Fin r):generalMon r (Fin.natAdd ((r+4)+(r+2)) j)=(j.val,2):=generalMon_C r j
 rw [Fin.sum_univ_add,Fin.sum_univ_add]
 simp only [polyOf,Finset.sum_mul,hA,hB,hC,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one]
 rfl
noncomputable def actualProjectedGeneral (d:Fin 364→A)(r:Nat)(T:LabelBasis r)(D:(j:Fin 4)→Fin (width j+1)→PT)(z:(j:Fin 4)→Fin (width j)→PT)(u i:C0):Matrix (Fin 18) (Fin 24) PT:=
 sparseProject d (physicalVmatGeneral d r D z) (basisEvalGeneral d r T (toPort u) (toPort i)) (basisKeepGeneral r T)
theorem generalProjected_centered_U (φ:A→+*K)(d rawIn:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(L:ColumnLayout)(r:Nat)(T:LabelBasis r)
 (D:(j:Fin 4)→Fin (width j+1)→PT)(z:(j:Fin 4)→Fin (width j)→PT)
 (hm:∀j,(pol φ d (D j)).Monic)(hn:∀j,(pol φ d (D j)).natDegree=width j)(u i:C0)(h181:d 181=rawIn 181+rawIn 182*q)(j:Fin 4):
 let V:=actualProjectedGeneral d r T D z u i
 let aa:=aaGeneral d rawIn q L V
 let Q:=Cell.plain q
 let U:=fun k:Fin (width j)=>uLaneGeneral d rawIn q L V (row j k)
 (pol φ d (generalPortA r T d u i Q aa)+pol φ d (generalPortB r T d u i Q aa)*pol φ d (z j)+pol φ d (generalPortC r T d u i Q aa)*(pol φ d (z j))^2)%ₘ(pol φ d (D j))=
 C (φ q)*pol φ d U:=by
 let basis:=basisEvalGeneral d r T (toPort u) (toPort i)
 let V:=actualProjectedGeneral d r T D z u i
 let a:=aaGeneral d rawIn q L V
 let τ:=D6FormalActualPorts.value φ d∘a
 let aa:=basis.map (D6FormalActualPorts.value φ d)*ᵥτ
 let pp:=fun j=>pol φ d (D j)
 let zz:=fun j=>pol φ d (z j)
 let m:=fun k:Fin ((r+4)+(r+2)+r)=>((generalMon r k).1,(generalMon r k).2.val)
 let U:=fun j=>D6FormalActualPorts.value φ d (uLaneGeneral d rawIn q L V j)
 have H:=actual_U_ordered_four pp zz hn hm m aa (φ q) U ?_ j
 · have he:actualU (pp j) (fun k=>U (row j (Fin.cast (hn j) k)))=pol φ d (fun k:Fin (width j)=>uLaneGeneral d rawIn q L V (row j k)):=by
     ext k
     by_cases hk:k<(pp j).natDegree
     · let i:Fin (pp j).natDegree:=⟨k,hk⟩
       have hh:k<width j:=by simpa only [←hn j] using hk
       change (actualU (pp j) (fun k=>U (row j (Fin.cast (hn j) k)))).coeff i.val=_
       rw [actual_U_low]
       unfold pol
       rw [polyOf_coeff,dif_pos hh]
       rfl
     · have hh:¬k<width j:=by simpa only [←hn j] using hk
       rw [actual_U_high _ _ _ (Nat.le_of_not_gt hk)]
       unfold pol
       rw [polyOf_coeff,dif_neg hh]
   rw [he] at H
   have haa:aa=fixedStart (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (generalBasis r T) τ:=by
     unfold aa basis
     rw [basisEvalGeneral_value φ d hd r T,actual_Fixed_eval_eq_start]
   change ((∑ k:Fin ((r+4)+(r+2)+r),C (aa k)*X^(generalMon r k).1*(zz j)^(generalMon r k).2.val)%ₘ(pp j))=_ at H
   rw [scalarGeneralPacks,haa] at H
   obtain ⟨hA,hB,hC⟩:=generalPorts_pack φ d hd r T u i (Cell.plain q) a
   have ha:=generalInitialPair_ev r T τ (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort (Cell.plain (I:=Fin 364) q)))
   change (pol φ d (generalPortA r T d u i (Cell.plain q) a)+pol φ d (generalPortB r T d u i (Cell.plain q) a)*zz j+pol φ d (generalPortC r T d u i (Cell.plain q) a)*(zz j)^2)%ₘ(pp j)=_
   rw [hA,hB,hC]
   unfold generalPackA generalPackB generalPackC
   simp only [generalInitialPair_ev] 
   exact H
 · intro j k
   have hp:=projectedRowsGeneral_value φ d hd r D z hm hn basis (basisKeepGeneral r T) (basisKeepGeneral_mask φ d hd r T (toPort u) (toPort i))
   change V.map (D6FormalActualPorts.value φ d)=physicalGeneral pp zz hn m (basis.map (D6FormalActualPorts.value φ d)) at hp
   have hv:=actual_general_centered_rows φ d rawIn hd q L V h181 (row j k)
   change (V.map (D6FormalActualPorts.value φ d)*ᵥτ) (row j k)=_ at hv
   rw [hp] at hv
   have hR:=rowE.symm_apply_apply ⟨j,k⟩
   change rowE.symm (row j k)=⟨j,k⟩ at hR
   change ((stacked pp zz hn m*basis.map (D6FormalActualPorts.value φ d))*ᵥτ) (rowE.symm (row j k))=_ at hv
   rw [hR,←Matrix.mulVec_mulVec] at hv
   exact hv
#print axioms generalProjected_centered_U
end AtlasD6SourceCell
