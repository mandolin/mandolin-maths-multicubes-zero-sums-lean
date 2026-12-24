import D6SourceZeroTagVFold
import D6SourceGeneralProjectedU
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6ActualProjectedTagOne D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6LiteralTapes D6PhysicalActualELiteral Matrix Polynomial
variable {A K:Type*}[CommRing A][Nontrivial A][DecidableEq A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
theorem zero_direct_centered_U (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(s:Start A)
 (hm:∀j,(pol φ d (fourStageD d s.raw s.q s.pts j)).Monic)
 (hn:∀j,(pol φ d (fourStageD d s.raw s.q s.pts j)).natDegree=width j)
 (h181:d 181=s.raw 181+s.raw 182*s.q)(j:Fin 4):
 let aa:=zeroAA s d
 let z:=pol φ d (fourStageZ d s.raw s.q s.pts j)
 (pol φ d (zeroA aa)+pol φ d (zeroB aa)*z+pol φ d (zeroC aa)*z^2)%ₘ (pol φ d (fourStageD d s.raw s.q s.pts j))=C (φ s.q)*pol φ d (zeroU s d j):=by
 let D:=fourStageD d s.raw s.q s.pts
 let z:=fourStageZ d s.raw s.q s.pts
 let V:=zeroV s d
 let a:=zeroAA s d
 let τ:=value φ d∘a
 let pp:=fun j=>pol φ d (D j)
 let zz:=fun j=>pol φ d (z j)
 let m:=fun k:Fin 24=>((generalMon 6 k).1,(generalMon 6 k).2.val)
 let U:=fun j=>value φ d (uLaneGeneral d s.raw s.q zeroLayout V j)
 have H:=actual_U_ordered_four pp zz hn hm m τ (φ s.q) U ?_ j
 · have he:actualU (pp j) (fun k=>U (row j (Fin.cast (hn j) k)))=pol φ d (zeroU s d j):=by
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
   change ((∑ k:Fin 24,C (τ k)*X^(generalMon 6 k).1*(zz j)^(generalMon 6 k).2.val)%ₘ(pp j))=_ at H
   have hp:=scalarGeneralPacks 6 τ (zz j)
   rw [hp] at H
   exact H
 · intro j k
   have hv:=actual_general_centered_rows φ d s.raw hd s.q zeroLayout V h181 (row j k)
   change (V.map (value φ d)*ᵥτ) (row j k)=_ at hv
   have hR:=rowE.symm_apply_apply ⟨j,k⟩
   change rowE.symm (row j k)=⟨j,k⟩ at hR
   have he:∀i t,(V.map (value φ d)) i t=stacked pp zz hn m (rowE.symm i) t:=by
     intro i t
     let R:=rowE.symm i
     have h:=monoTape_value φ d hd (D R.1) (hm R.1) (hn R.1) (z R.1) (generalMon 6 t).1 (generalMon 6 t).2
     have hh:=congrArg (fun f:K[X]=>f.coeff R.2.val) h
     simp only [pol,polyOf_coeff,dif_pos R.2.isLt,Function.comp_apply] at hh
     exact hh
   unfold Matrix.mulVec dotProduct at hv ⊢
   simp only [he,hR] at hv
   exact hv
#print axioms zero_direct_centered_U
end AtlasD6SourceLabel