import RR1296D3Quartic
open Multicubes RR1296D3Bridge RR1296D3Quartic Polynomial
open scoped BigOperators Matrix
namespace RR1296D3Transport
variable {K L : Type*} [Field K] [Field L] (f : K →+* L)
@[simp] theorem mapD (u : K) (g : Nat) :
    (quarticD u g).map f = quarticD (f u) g := by
  by_cases h : g = 6 <;> simp [quarticD,h,map_div₀,map_ofNat]
@[simp] theorem mapZ (u : K) (g : Nat) :
    (quarticZ u g).map f = quarticZ (f u) g := by
  by_cases h : g = 6 <;> simp [quarticZ,h,map_div₀,map_ofNat]
@[simp] theorem mapV (u : K) (g : Nat) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) :
    (valueSection u g b v).map f = valueSection (f u) g b (f ∘ v) := by
  change Polynomial.mapRingHom f (valueSection u g b v) = _
  simp [valueSection,qValueMon,map_sum]
@[simp] theorem mapT (u : K) (g : Nat) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) :
    (tangentSection u g b v).map f = tangentSection (f u) g b (f ∘ v) := by
  change Polynomial.mapRingHom f (tangentSection u g b v) = _
  simp [tangentSection,qTangentMon,map_sum,map_ofNat]

theorem valueRow_map (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (g : Nat) (hg : g=6 ∨ g=7) (h : Fin 4)
    (r : Fin (rrRowCount (rrN b)))
    (hr : (rrChartRows b).getD r.val (0,0) = (g,h.val)) :
    f ((rrChartMatrix u i x y b *ᵥ v) r) =
      (rrChartMatrix (f u) (f i) (f ∘ x) (f ∘ y) b *ᵥ (f ∘ v)) r := by
  rw [qValueRow u i x y b v g hg h r hr,
    qValueRow (f u) (f i) (f ∘ x) (f ∘ y) b (f ∘ v) g hg h r hr]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f (actual_quartic_monic_degree u g).1, mapV, mapD]

theorem tangentRow_map (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (g : Nat) (hg : g=6 ∨ g=7) (h : Fin 4)
    (r : Fin (rrRowCount (rrN b)))
    (hr : (rrChartRows b).getD r.val (0,0) = (g,h.val+4)) :
    f ((rrChartMatrix u i x y b *ᵥ v) r) =
      (rrChartMatrix (f u) (f i) (f ∘ x) (f ∘ y) b *ᵥ (f ∘ v)) r := by
  rw [qTangentRow u i x y b v g hg h r hr,
    qTangentRow (f u) (f i) (f ∘ x) (f ∘ y) b (f ∘ v) g hg h r hr]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f (actual_quartic_monic_degree u g).1, mapT, mapD]
end RR1296D3Transport
#print axioms RR1296D3Transport.valueRow_map
#print axioms RR1296D3Transport.tangentRow_map



