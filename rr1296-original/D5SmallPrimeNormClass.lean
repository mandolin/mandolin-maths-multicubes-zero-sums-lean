import D5ActualLocalFivePlus
import D5SmallPrimeSplit
namespace D5SmallPrimeNormClass
open Polynomial D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge
open D5ActualNormQuotient D5OddCubicLocal D5SplitBetaNoGuard D5SmallPrimeSplit
variable {K:Type*}[Field K]

/-- Explicit external local reciprocity interface; not a new axiom.
    These are the actual norm quotients constructed earlier. -/
structure CardTwo (d A:K):Prop where
  finiteBase:Finite (QBase A)
  finiteCub:Finite (QCub d A)
  cardBase:Nat.card (QBase A)=2
  cardCub:Nat.card (QCub d A)=2

theorem cubic_case_norm (d A C0 Z h k:K)(hA:A≠0)(h2:(2:K)≠0)(hc:C0≠0)(hz:Z^3-d≠0)
    (hH:h^2+A*k^2=C0*(Z^3-d))
    (hRec:(¬∃ j:K,j^2= -A)→CardTwo d A):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=by
  classical
  by_cases H:∃ j:K,j^2= -A
  · obtain ⟨j,hj⟩:=H
    have hn:j≠0:=by intro E;rw [E,zero_pow (by decide:2≠0)] at hj;exact hA (neg_eq_zero.mp hj.symm)
    exact split_beta_seed d A C0 Z j h2 hj hn
  · let C:=hRec H
    letI:Finite (QBase A):=C.finiteBase
    letI:Finite (QCub d A):=C.finiteCub
    letI:Fintype (QBase A):=Fintype.ofFinite _
    letI:Fintype (QCub d A):=Fintype.ofFinite _
    have h1:Fintype.card (QBase A)=2:=by rw [←Nat.card_eq_fintype_card];exact C.cardBase
    have h2':Fintype.card (QCub d A)=2:=by rw [←Nat.card_eq_fintype_card];exact C.cardCub
    exact actual_odd_cubic_beta_seed d A C0 Z h k h1 h2' hc hz hH

/-- Original normalized p=3 dichotomy fully bound to actual norm.
    Only conditional local reciprocity of the nonsplit cubic field
    case remains as external input. -/
theorem padic3_normalized_seed [Fact (Nat.Prime 3)] (r d:ℤ_[3])(C0 Z h k:ℚ_[3])
    (hr:(r:ℚ_[3])≠0)(hd:4*d+r^3+1=0)(hc:C0≠0)(hz:Z^3-(d:ℚ_[3])≠0)
    (hH:h^2+(r:ℚ_[3])*k^2=C0*(Z^3-(d:ℚ_[3])))
    (hRec:Irreducible (X^3-C (d:ℚ_[3]))→(¬∃ j:ℚ_[3],j^2= -(r:ℚ_[3]))→CardTwo (d:ℚ_[3]) (r:ℚ_[3])):
    ∃ w:Six (d:ℚ_[3]) (r:ℚ_[3]),w*star w=beta (d:ℚ_[3]) (r:ℚ_[3]) C0 Z:=by
  rcases padic3_split_or_cubic r d hd with H|H
  · exact cubic_case_norm _ _ _ _ _ _ hr (by norm_num) hc hz hH (hRec H)
  · obtain ⟨j,hj⟩:=H
    have hj':(j:ℚ_[3])^2= -(r:ℚ_[3]):=by
      have E:=congrArg (PadicInt.Coe.ringHom (p:=3)) hj
      simp only [map_pow,map_neg] at E
      exact E
    have hjn:(j:ℚ_[3])≠0:=by
      intro E
      rw [E,zero_pow (by decide:2≠0)] at hj'
      exact hr (neg_eq_zero.mp hj'.symm)
    exact split_beta_seed _ _ _ _ (j:ℚ_[3]) (by norm_num) hj' hjn
#print axioms cubic_case_norm
#print axioms padic3_normalized_seed
end D5SmallPrimeNormClass

