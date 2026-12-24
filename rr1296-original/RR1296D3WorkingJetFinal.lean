import RR1296D3RowLength
import RR1296D3Transport
import RR1296D3Separable
import RR1296D3Constants
import Multicubes.RR1296D3Construct

open Multicubes RR1296D3Bridge RR1296D3Quartic RR1296D3QuarticJets
open PowerSeries
open scoped Matrix

namespace RR1296D3WorkingJetFinal
theorem selected_base_iff_working_jet_actual_rows {K L : Type*} [Field K] [Field L]
    [CharZero L] [IsAlgClosed L] (f : K →+* L)
    (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K)
    (g : Fin 9) (hg : g.val=6 ∨ g.val=7)
    (hu : u^3=2) :
    ∃ Zf : L → PowerSeries L,
      (∀ a ∈ (quarticD (f u) g.val).roots, constantCoeff (Zf a)=(quarticZ (f u) g.val).eval a) ∧
      (∀ a ∈ (quarticD (f u) g.val).roots, C (4:L)*(Zf a)^3=localS a^6-1) ∧
      ∃ r : Fin (qOrder b g.val) → Fin 4 → Fin (rrRowCount (rrN b)),
       (∀ k h, (rrChartRows b).getD (r k h).val (0,0) = (g.val,4*k.val+h.val)) ∧
       ((∀ k h, (rrChartMatrix u i x y b *ᵥ v) (r k h)=0) ↔
         ∀ a ∈ (quarticD (f u) g.val).roots,
           (X : PowerSeries L)^(qOrder b g.val) ∣ fullFormalSection b (f ∘ v) a (Zf a)) := by
  exact RR1296D3WorkingJet.selected_base_iff_working_jet f u i x y b v g hg
    (RR1296D3RowLength.actual_rows_length b) hu

#print axioms selected_base_iff_working_jet_actual_rows
end RR1296D3WorkingJetFinal
