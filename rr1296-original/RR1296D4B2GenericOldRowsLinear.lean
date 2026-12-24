import D6SourceGeneralStagePorts
import RR1296D4B2ActualNumberFieldGammaTarget
namespace RR1296D4B2GenericOldRowsLinear
open Matrix GammaActualAllFixedNat GammaActualSmallMasterFibres
open scoped BigOperators
variable {K ι κ:Type*}[Field K][CharZero K][Fintype ι][Fintype κ]
set_option maxHeartbeats 1300000
lemma weighted_row_transfer (ab:ι→ℕ×ℕ)(M:Matrix ι κ K)(a:κ→K)(f:ι→K)
 (h:∀k,∑j,legacyWeight ab (fun j=>M j k) j*f j=0):
 ∑j,legacyWeight ab (M*ᵥa) j*f j=0:=by
 classical
 unfold legacyWeight at h ⊢
 simp only [Matrix.mulVec, dotProduct]
 calc
  _ = ∑ j, ∑ k, a k*(M j k*((2:K)^(ab j).1*32^(ab j).2)*f j):=by
   apply Finset.sum_congr rfl
   intro j _
   rw [Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl;intro k _;ring
  _=∑ k,∑ j,a k*(M j k*((2:K)^(ab j).1*32^(ab j).2)*f j):=Finset.sum_comm
  _=0:=by
   simp only [←Finset.mul_sum,h,mul_zero,Finset.sum_const_zero]
lemma weighted_if_transfer (ab:ι→ℕ×ℕ)(M:Matrix ι κ K)(a:κ→K)(f:ι→K)
 (P:ι→Prop)[DecidablePred P]
 (h:∀k,(∑j,if P j then legacyWeight ab (fun j=>M j k) j*f j else 0)=0):
 (∑j,if P j then legacyWeight ab (M*ᵥa) j*f j else 0)=0:=by
 have E(c:ι→K): (∑j,if P j then legacyWeight ab c j*f j else 0)=∑j,legacyWeight ab c j*(if P j then f j else 0):=by
  apply Finset.sum_congr rfl;intro j _
  by_cases H:P j <;> simp [H]
 simp only [E] at h ⊢
 exact weighted_row_transfer ab M a (fun j=>if P j then f j else 0) h
lemma OldRows_matrix_mulVec [Nonempty κ](u i:K)(x:Tag)(ab:ι→ℕ×ℕ)(M:Matrix ι κ K)(a:κ→K)
 (h:∀k,OldRows u i x ab (fun j=>M j k)):
 OldRows u i x ab (M*ᵥa):=by
 let k:κ:=Classical.choice inferInstance
 let h0:=h k
 refine ⟨h0.small,h0.b5ok,h0.b6ok,h0.quartic7,h0.quartic8,h0.power,h0.order,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro hb l hl
   exact weighted_if_transfer ab M a (fun j=>(-u/2)^(ab j).2) (fun j=>(ab j).1=l) (fun k=>(h k).G1 hb l hl)
 · intro hb l hl
   exact weighted_if_transfer ab M a (fun j=>(u/2)^(ab j).2) (fun j=>23-((ab j).1+(23-x.n))-2*(ab j).2=l) (fun k=>(h k).G2 hb l hl)
 · intro hb t b
   simp_rw [mul_comm (GammaActualTwoPulledBack.Source.masterEntry _ ab t b _)]
   apply weighted_row_transfer
   intro k
   simpa only [mul_comm (GammaActualTwoPulledBack.Source.masterEntry _ ab t b _)] using (h k).G3 hb t b
 · intro hb t b
   simp_rw [mul_comm (GammaActualTwoPulledBack.Source.masterEntry _ ab t b _)]
   apply weighted_row_transfer
   intro k
   simpa only [mul_comm (GammaActualTwoPulledBack.Source.masterEntry _ ab t b _)] using (h k).G4 hb t b
 · intro b hb
   exact weighted_if_transfer ab M a (fun j=>(-1:K)^(ab j).1) (fun j=>(ab j).2=b) (fun k=>(h k).G5 b hb)
 · intro b hb
   exact weighted_if_transfer ab M a (fun j=>ramA (ab j).1) (fun j=>(ab j).2=b) (fun k=>(h k).G6A b hb)
 · intro b hb
   exact weighted_if_transfer ab M a (fun j=>ramB (ab j).1) (fun j=>(ab j).2=b) (fun k=>(h k).G6B b hb)
 · intro hb r
   exact weighted_row_transfer ab M a _ (fun k=>(h k).G7V hb r)
 · intro hb r
   exact weighted_row_transfer ab M a _ (fun k=>(h k).G7T hb r)
 · intro hb r
   exact weighted_row_transfer ab M a _ (fun k=>(h k).G8V hb r)
 · intro hb r
   exact weighted_row_transfer ab M a _ (fun k=>(h k).G8T hb r)
 · intro b hb
   have H:=weighted_if_transfer ab M a (fun _=>1) (fun j=>(ab j).2=b) (fun k=>by simpa using (h k).G9 b hb)
   simpa using H
#print axioms OldRows_matrix_mulVec
end RR1296D4B2GenericOldRowsLinear

