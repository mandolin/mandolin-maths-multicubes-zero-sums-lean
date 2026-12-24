import D6GenericActualStart
set_option linter.all false
namespace AtlasD6LabelDegree
open Polynomial GammaActualAllFixedNat GammaActualFixedStartJoined GammaActualFixedInfinityRows GammaIntegralJetRows GammaActualIntegralFixedHandoff GammaActualFixedBasis GammaActualKxLane AtlasD6GenericActualStart AtlasD6GenericLabelPacks AtlasD6GenericLabelBasis
variable {K:Type*}[Field K][CharZero K]
theorem labAB_degree (n:Nat)(hn:9≤n)(r:Fin (msize n)):(labAB n r).1+2*(labAB n r).2≤n:=by
  refine Fin.addCases ?_ ?_ r
  · intro s
    refine Fin.addCases ?_ ?_ s
    · intro i
      change (labAB n (ixA n i)).1+2*(labAB n (ixA n i)).2≤n
      simp [labAB,monoA]
      omega
    · intro i
      change (labAB n (ixB n i)).1+2*(labAB n (ixB n i)).2≤n
      simp [labAB,monoB]
      omega
  · intro i
    change (labAB n (ixC n i)).1+2*(labAB n (ixC n i)).2≤n
    simp [labAB,monoC]
    omega
theorem physical_tail_length (x:Tag):9≤x.n ∧ x.dH+28+3*flag x.b1=3*x.n+1:=by
 have h: x.dH+27=3*x.n-3*flag x.b1:=
  (actual_label_cutoff_arithmetic (flag x.b0) (flag x.b1) (flag x.b2) (flag x.b3) x.b4 x.b5 x.b6 x.b7).2.2.2
 have hn:9≤x.n:=by unfold Tag.n labelh;omega
 have hb:flag x.b1≤1:=by cases x.b1 <;> decide
 omega
theorem label_norm_fits (x:Tag)(c:Fin (msize x.n)→K):
 (normP (labAB x.n) c).natDegree<x.dH+28+3*flag x.b1:=by
 have hn:9≤x.n:=(physical_tail_length x).1
 have h:=labAB_degree x.n hn
 have hd:(normP (labAB x.n) c).natDegree≤3*x.n:=
   GammaFixedActualG2.coarse_source_norm x.n (by omega) _ _ _
     (manifest_pack_degree (labAB x.n) c x.n 0 h) (manifest_pack_degree (labAB x.n) c x.n 1 h) (manifest_pack_degree (labAB x.n) c x.n 2 h)
 rw [(physical_tail_length x).2]
 omega
#print axioms physical_tail_length
#print axioms label_norm_fits
end AtlasD6LabelDegree