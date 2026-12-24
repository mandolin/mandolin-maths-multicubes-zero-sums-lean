import RR1296D3Transport
import RR1296D3Separable
import RR1296D3Constants
import Multicubes.RR1296D3Construct

open Multicubes RR1296D3Bridge RR1296D3Quartic RR1296D3QuarticJets
open PowerSeries
open scoped Matrix

namespace RR1296D3WorkingJet
theorem selected_base_iff_working_jet {K L : Type*} [Field K] [Field L]
    [CharZero L] [IsAlgClosed L] (f : K →+* L)
    (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K)
    (g : Fin 9) (hg : g.val=6 ∨ g.val=7)
    (hlen : (rrChartRows b).length=rrRowCount (rrN b)) (hu : u^3=2) :
    ∃ Zf : L → PowerSeries L,
      (∀ a ∈ (quarticD (f u) g.val).roots, constantCoeff (Zf a)=(quarticZ (f u) g.val).eval a) ∧
      (∀ a ∈ (quarticD (f u) g.val).roots, C (4:L)*(Zf a)^3=localS a^6-1) ∧
      ∃ r : Fin (qOrder b g.val) → Fin 4 → Fin (rrRowCount (rrN b)),
       (∀ k h, (rrChartRows b).getD (r k h).val (0,0) = (g.val,4*k.val+h.val)) ∧
       ((∀ k h, (rrChartMatrix u i x y b *ᵥ v) (r k h)=0) ↔
         ∀ a ∈ (quarticD (f u) g.val).roots,
           (X : PowerSeries L)^(qOrder b g.val) ∣ fullFormalSection b (f ∘ v) a (Zf a)) := by
  have hu' : (f u)^3=2 := by simpa only [map_pow,map_ofNat] using congrArg f hu
  obtain ⟨hs,hn⟩ := RR1296D3Separable.quartic_splits_nodup (f u) g.val hu'
  have hc := fun a ha => RR1296D3Constants.actual_quartic_constants (f u) a g.val hu' ha
  obtain ⟨Zf,hZ,hcurve,r,hr,he⟩ :=
    RR1296D3Construct.actual_quartic_selected_with_constructed_series
      (f u) (f i) (f ∘ x) (f ∘ y) b (f ∘ v) g hg hlen hs hn
      (by norm_num) (by norm_num) (fun a ha => (hc a ha).2) (fun a ha => (hc a ha).1)
  refine ⟨Zf,hZ,hcurve,r,hr,?_⟩
  have hm (k : Fin (qOrder b g.val)) (h : Fin 4) :
      f ((rrChartMatrix u i x y b *ᵥ v) (r k h)) =
        (rrChartMatrix (f u) (f i) (f ∘ x) (f ∘ y) b *ᵥ (f ∘ v)) (r k h) := by
    have hbound := qOrder_lt b g.val
    have hlt := k.isLt
    rcases (show k.val=0 ∨ k.val=1 by omega) with hk | hk
    · apply RR1296D3Transport.valueRow_map f u i x y b v g.val hg h
      simpa [hk] using hr k h
    · apply RR1296D3Transport.tangentRow_map f u i x y b v g.val hg h
      simpa [hk, Nat.add_comm] using hr k h
  refine Iff.trans ?_ he
  constructor
  · intro H k h
    rw [← hm k h, H k h, map_zero]
  · intro H k h
    apply f.injective
    rw [hm k h, H k h, map_zero]
end RR1296D3WorkingJet
#print axioms RR1296D3WorkingJet.selected_base_iff_working_jet

