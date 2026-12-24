import RR1296D3ActualStalkVanishing
import RR1296D3AllLabelLocalSections
namespace RR1296D3ActualStalkBlockConditions
open AlgebraicGeometry CategoryTheory Polynomial Multicubes
open RR1296D3ActualStalkVanishing RR1296D3ActualAffineNormalForm
open RR1296D3ActualFixedActiveSections RR1296D3ActualNegQuadraticBlocks RR1296D3ActualWeierstrassBlock
open RR1296D3ActiveCurvePoints RR1296D3ActiveSupportConditions RR1296D3ActualWeierstrassGeometry RR1296D3Quartic RR1296D3Bridge RR1296D3QuarticJets
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
def activeStalkVanishing (x y : Fin 4 → K) (g : Fin 4) (p : ActualAffine K) : Prop :=
  ∀ a ∈ (rrVariableDivisor y g).roots, finiteStalkVanish a ((rrVariableZ x y g).eval a) 1 p
def quarticStalkVanishing (u : K) (b : RRLabel) (g : Fin 9) (p : ActualAffine K) : Prop :=
  ∀ a ∈ (quarticD u g.val).roots, finiteStalkVanish a ((quarticZ u g.val).eval a) (qOrder b g.val) p
def weierStalkVanishing (u i : K) (g : Nat) (p : ActualAffine K) : Prop :=
  ∀ w ∈ (weierD u i g).roots, ∀ s : K, s^3=2*w^3 → finiteStalkVanish s (s*w) 1 p
theorem activeStalkVanishing_iff (x y : Fin 4 → K) (g : Fin 4) (p : ActualAffine K)
    (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0) :
    activeVanishing x y g p ↔ activeStalkVanishing x y g p := by
  unfold activeVanishing activeStalkVanishing
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  have h := active_root_formula x y g a hg (Polynomial.isRoot_of_mem_roots ha)
  have hc := actual_active_Z_nonzero x y hg hx0 hx1 g a (Polynomial.isRoot_of_mem_roots ha)
  simpa only [pow_one] using all_nonramified_series_iff a _ h hc 1 p
theorem quarticStalkVanishing_iff (u : K) (b : RRLabel) (g : Fin 9) (p : ActualAffine K) (hu : u^3=2) :
    quarticVanishing u b g p ↔ quarticStalkVanishing u b g p := by
  unfold quarticVanishing quarticStalkVanishing
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  have H := RR1296D3Constants.actual_quartic_constants u a g.val hu ha
  exact all_nonramified_series_iff a _ H.1 H.2 (qOrder b g.val) p
theorem weierStalkVanishing_iff (u i : K) (g : Nat) (p : ActualAffine K) (hu : u^3=2) (hi : i^2= -1) :
    weierVanishing u i g p ↔ weierStalkVanishing u i g p := by
  unfold weierVanishing weierStalkVanishing
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  have H := actual_weier_point u i w s g hu hi (Polynomial.isRoot_of_mem_roots hw) hs
  simpa only [pow_one] using all_nonramified_series_iff s _ H.1 H.2 1 p
theorem ramifiedStalkVanishing_iff (a : K) (n : ℕ) (p : ActualAffine K) (ha : a^6=1) :
    ramifiedVanishing a n p ↔ finiteStalkVanish a 0 n p := all_ramified_series_iff a ha n p
#print axioms activeStalkVanishing_iff
#print axioms quarticStalkVanishing_iff
#print axioms weierStalkVanishing_iff
#print axioms ramifiedStalkVanishing_iff
end RR1296D3ActualStalkBlockConditions
