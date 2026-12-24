import RR1296D3ProjectiveChartsValidity
namespace RR1296D3ActualFiberCardinality
open Multicubes Polynomial RR1296D3ActiveCurvePoints RR1296D3ActiveSimpleRoots
open RR1296D3ActiveFiberRemainder RR1296D3ProjectiveFiberBoundary RR1296D3ActualActiveRows
variable {K : Type*} [Field K] [CharZero K]
def actualFiniteFiber (x y : Fin 4 → K) (g : Fin 4) :=
  {p : K×K // 4*p.2^3=p.1^6-1 ∧ projectiveMatches (finiteImage g p.1 p.2) (x g) (y g)}
noncomputable def actualFiberEquiv (x y : Fin 4 → K) (g : Fin 4) (hg : goodParams x y)
    (hx0 : x 0≠0) (hx1 : x 1≠0) [DecidableEq K] :
    actualFiniteFiber x y g ≃ ↥((rrVariableDivisor y g).roots.toFinset) where
  toFun p := ⟨p.val.1, by
    have hh := (actual_projective_finite_fiber x y g p.val.1 p.val.2 hg hx0 hx1 p.property.1).mp p.property.2
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (actual_original_D_monic y g).ne_zero).mpr hh.1)⟩
  invFun a := ⟨(a.val,(rrVariableZ x y g).eval a.val), by
    have ha := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp a.property)
    have hc := active_root_formula x y g a.val hg ha
    exact ⟨hc,(actual_projective_finite_fiber x y g a.val _ hg hx0 hx1 hc).mpr ⟨ha,rfl⟩⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ((actual_projective_finite_fiber x y g p.val.1 p.val.2 hg hx0 hx1 p.property.1).mp p.property.2).2
  right_inv a := by
    apply Subtype.ext
    rfl

theorem actual_fiber_cardinality [IsAlgClosed K] (x y : Fin 4 → K) (g : Fin 4)
    (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0) :
    Nat.card (actualFiniteFiber x y g)=rrVariableRows g := by
  classical
  rw [Nat.card_congr (actualFiberEquiv x y g hg hx0 hx1)]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Multiset.toFinset_card_of_nodup
    (active_roots_nodup x y g hg)]
  rw [←(IsAlgClosed.splits (rrVariableDivisor y g)).natDegree_eq_card_roots]
  exact original_active_divisor_degree y g
#print axioms actualFiberEquiv
#print axioms actual_fiber_cardinality
end RR1296D3ActualFiberCardinality