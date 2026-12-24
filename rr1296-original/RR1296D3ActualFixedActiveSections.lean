import RR1296D3ActualRamifiedSection
import RR1296D3WorkingJetFinal
namespace RR1296D3ActualFixedActiveSections
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3ActualFiniteSection RR1296D3ActiveFormalOrder RR1296D3ActiveSimpleRoots
open RR1296D3ActiveCurvePoints RR1296D3Quartic RR1296D3QuarticJets RR1296D3Bridge
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
def blockZero (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 9) : Prop :=
  ∀ h < rrSelectedRows b g, ∑ j, rrChartEntry u i x y (rrN b) (g.val,h)
       ((rrMonomials (rrN b)).getD j.val (0,0))*v j=0
def activeVanishing (x y : Fin 4 → K) (g : Fin 4) (p : ActualAffine K) : Prop :=
  ∀ a ∈ (rrVariableDivisor y g).roots, ∀ Z : PowerSeries K,
    PowerSeries.constantCoeff Z=(rrVariableZ x y g).eval a →
    ∀ hc : PowerSeries.C (4:K)*Z^3=localS a^6-1,
      (PowerSeries.X : PowerSeries K) ∣ actualAffineToFinite a Z hc p
theorem actual_active_block_iff (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 4) (hg : goodParams x y)
    (hnz : ∀ a ∈ (rrVariableDivisor y g).roots, (rrVariableZ x y g).eval a ≠ 0) :
    (∀ h < rrVariableRows g, ∑ j, rrChartEntry u i x y (rrN b) (9+g.val,h)
        ((rrMonomials (rrN b)).getD j.val (0,0)) * v j = 0) ↔
      activeVanishing x y g (actualColumnPoleSpaceEquiv b v).val := by
  rw [actual_active_fiber_vanishing u i x y b v g hg]
  constructor
  · intro H a ha Z hz hc
    exact (actual_active_column_order_one x y b v g a Z hz hc).mpr (H a ha)
  · intro H a ha
    obtain ⟨Z,hZ,_⟩ := actual_active_root_unique_local_series x y g a hg
      (Polynomial.isRoot_of_mem_roots ha) (hnz a ha)
    exact (actual_active_column_order_one x y b v g a Z hZ.1 hZ.2).mp
      (H a ha Z hZ.1 hZ.2)
def quarticVanishing (u : K) (b : RRLabel) (g : Fin 9) (p : ActualAffine K) : Prop :=
  ∀ a ∈ (quarticD u g.val).roots, ∀ Z : PowerSeries K,
    PowerSeries.constantCoeff Z=(quarticZ u g.val).eval a →
    ∀ hc : PowerSeries.C (4:K)*Z^3=localS a^6-1,
      (PowerSeries.X : PowerSeries K)^(qOrder b g.val) ∣ actualAffineToFinite a Z hc p
theorem actual_quartic_block_iff (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 9) (hg : g.val=6 ∨ g.val=7)
    (hu : u^3=2) :
    blockZero u i x y b v g ↔ quarticVanishing u b g (actualColumnPoleSpaceEquiv b v).val := by
  classical
  obtain ⟨Zf,hZ,hC,r,hr,hiff⟩ := RR1296D3WorkingJetFinal.selected_base_iff_working_jet_actual_rows
    (RingHom.id K) u i x y b v g hg hu
  simp only [RingHom.id_apply] at hZ hC hiff
  have hv : (RingHom.id K) ∘ v = v := by rfl
  rw [hv] at hiff
  have H : blockZero u i x y b v g ↔ ∀ k h,
      (rrChartMatrix u i x y b *ᵥ v) (r k h)=0 := by
    constructor
    · intro hh k h
      have hlt : 4*k.val+h.val<rrSelectedRows b g := by rw [qSelected b g hg]; omega
      simpa only [Matrix.mulVec,dotProduct,rrChartMatrix,hr] using hh _ hlt
    · intro hh h hlt
      have hq : h/4<qOrder b g.val := by rw [qSelected b g hg] at hlt; omega
      let k : Fin (qOrder b g.val) := ⟨h/4,hq⟩
      let l : Fin 4 := ⟨h%4,by omega⟩
      have he : 4*k.val+l.val=h := by dsimp [k,l]; omega
      simpa only [Matrix.mulVec,dotProduct,rrChartMatrix,hr,he] using hh k l
  rw [H,hiff]
  constructor
  · intro hh a ha Z hz hc
    have hn := (RR1296D3Constants.actual_quartic_constants u a g.val hu ha).2
    have he : Z=Zf a := RR1296D3BranchUnique.cube_eq_of_same_nonzero_residue
      _ (by norm_num) hn _ _ hz (hZ a ha)
      (mul_left_cancel₀ (by simp : PowerSeries.C (4:K)≠0) (hc.trans (hC a ha).symm))
    rw [actual_column_finite_eval,he]
    exact hh a ha
  · intro hh a ha
    rw [←actual_column_finite_eval b v a (Zf a) (hC a ha)]
    exact hh a ha (Zf a) (hZ a ha) (hC a ha)
#print axioms actual_active_block_iff
#print axioms actual_quartic_block_iff
end RR1296D3ActualFixedActiveSections

