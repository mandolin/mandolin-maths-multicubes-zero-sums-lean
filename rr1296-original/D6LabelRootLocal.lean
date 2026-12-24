import D6LabelHNLocal
import D6CleanActualRoot228
set_option linter.all false
namespace AtlasD6LabelRootLocal
open AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FoldHLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6ActualLiftLocality AtlasD6InitialHLocality AtlasD6ActualG4Locality AtlasD6ActualRoot228 AtlasD6PrimitiveLocality AtlasD6KxLocality
open AtlasD6LabelRootSupport AtlasD6LabelRootBank AtlasD6UniversalStart AtlasD6LabelLocal AtlasD6LabelHNLocal AtlasD6GenericLabelPacks AtlasD6GenericLabelProjection
open D6FormalActualPorts D6LiteralAdjMV D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualUpperPorts D6ActualVmat GammaActualAllFixedNat
local notation "PT" => Port (Fin 364) ℚ
noncomputable section
variable (x:Tag)(C:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(s:Start ℚ)
variable (hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))
include hY hZ in
lemma dx_local (j:Fin 4)(k:Fin (width j+1)):Local Early (fun d=>dX s d j k):=
 fourD_local s.raw s.q s.pts hY hZ j k
lemma lh0_local (k:Fin (x.dH+1)):Local Early (fun d=>lh0 x s d k):=by
 have hu:=u_local s.raw s.q s.b s.bU
 have hi:=i_local s.raw s.q s.b s.bI
 have hq:=const_local Early s.q
 have he:=eu_local s.raw s.q s.b s.bU s.eU
 have hf:=ei_local s.raw s.q s.b s.bI s.eI
 exact kxval_local _ _ _ hu hi hq _ (labelH_local x _ _ _ _ _ hu hi hq he hf k.val)
include hY hZ in
lemma lh1_local (k:_):Local Early (fun d=>lh1 x s d k):=
 removeH_local (n:=3) _ _ (lh0_local x s) (dx_local s hY hZ 0) k
include hY hZ in
lemma lh2_local (k:_):Local Early (fun d=>lh2 x s d k):=
 removeH_local (n:=3) _ _ (lh1_local x s hY hZ) (dx_local s hY hZ 1) k
include hY hZ in
lemma lh3_local (k:_):Local Early (fun d=>lh3 x s d k):=
 removeH_local (n:=6) _ _ (lh2_local x s hY hZ) (dx_local s hY hZ 2) k
include hY hZ in
theorem lsupport_local (j:Fin 4):Local Early (lsupport x s j):=by
 fin_cases j
 · exact support_det_local 2 _ _ (padded_local _ (dx_local s hY hZ 0)) (lh0_local x s)
 · exact support_det_local 2 _ _ (padded_local _ (dx_local s hY hZ 1)) (lh1_local x s hY hZ)
 · exact support_det_local 5 _ _ (padded_local _ (dx_local s hY hZ 2)) (lh2_local x s hY hZ)
 · exact support_det_local 5 _ _ (padded_local _ (dx_local s hY hZ 3)) (lh3_local x s hY hZ)
include hX hY hZ
lemma lAA_local (k:Fin 24):Local Early (fun d=>lAA x C s d k):=
 aa_local x.n C s.raw s.q s.pts _ _ hX hY hZ (u_local _ _ _ _) (i_local _ _ _ _) k
lemma lG0_local (k:Fin 28):Local Early (fun d=>lG0 x C s d k):=
 labelLift_local x _ C _ _ _ _ _ (u_local _ _ _ _) (i_local _ _ _ _) (const_local Early s.q)
  (eu_local _ _ _ _ _) (ei_local _ _ _ _ _) _ (lAA_local x C s hX hY hZ) _ k
lemma lG1_local (k:Fin 25):Local Early (fun d=>lG1 x C s d k):=
 quot_local (n:=3) _ _ (padded_local _ (dx_local s hY hZ 0)) (lG0_local x C s hX hY hZ) k
lemma lG2_local (k:Fin 22):Local Early (fun d=>lG2 x C s d k):=
 quot_local (n:=3) _ _ (padded_local _ (dx_local s hY hZ 1)) (lG1_local x C s hX hY hZ) k
lemma lG3_local (k:Fin 16):Local Early (fun d=>lG3 x C s d k):=
 quot_local (n:=6) _ _ (padded_local _ (dx_local s hY hZ 2)) (lG2_local x C s hX hY hZ) k
lemma lG4_local (k:Fin 10):Local Early (fun d=>lG4 x C s d k):=
 quot_local (n:=6) _ _ (padded_local _ (dx_local s hY hZ 3)) (lG3_local x C s hX hY hZ) k
lemma llead_local:Local Early (fun d=>lead215 (lG4 x C s d)):=
 mul_local (const_local Early 6) (lG4_local x C s hX hY hZ 9)
lemma lA_local (k:Fin (x.n+1)):Local Early (fun d=>lA x C s d k):=by
 change Local Early (fun d=>AtlasD6GenericLabelBasis.startRead C d (lu s d) (li s d) (lAA x C s d) (ixA x.n k))
 exact read_local C (lu s) (li s) (u_local _ _ _ _) (i_local _ _ _ _) (lAA x C s) (lAA_local x C s hX hY hZ) (ixA x.n k)
lemma lB_local (k:Fin (x.n-1)):Local Early (fun d=>lB x C s d k):=by
 change Local Early (fun d=>AtlasD6GenericLabelBasis.startRead C d (lu s d) (li s d) (lAA x C s d) (ixB x.n k))
 exact read_local C (lu s) (li s) (u_local _ _ _ _) (i_local _ _ _ _) (lAA x C s) (lAA_local x C s hX hY hZ) (ixB x.n k)
lemma lC_local (k:Fin (x.n-3)):Local Early (fun d=>lC x C s d k):=by
 change Local Early (fun d=>AtlasD6GenericLabelBasis.startRead C d (lu s d) (li s d) (lAA x C s d) (ixC x.n k))
 exact read_local C (lu s) (li s) (u_local _ _ _ _) (i_local _ _ _ _) (lAA x C s) (lAA_local x C s hX hY hZ) (ixC x.n k)
lemma lD0_local (k:Fin 10):Local Before228 (fun d=>D0Tape d s.raw s.q (lG4 x C s d) k):=by
 have hv:Local Before228 (fun d=>(lowerLeadInv d s.raw (lead215 (lG4 x C s d))).1):=
   (inverse_local 215 (Or.inr (Or.inl rfl):Before228 215) (s.raw 215) (s.raw 216) _ (widen (llead_local x C s hX hY hZ))).1
 have ha:=mul_local (const_local Before228 6) hv
 unfold D0Tape monic9Tape
 split
 · exact (center_local 217 (Or.inr (Or.inr rfl):Before228 217) s.q (s.raw 217) (s.raw 218) _
      _ (mul_local (widen (lG4_local x C s hX hY hZ _)) ha)).1
 · exact const_local Before228 1
lemma lR_local (k:Fin (2*x.n-3)):Local Before228 (fun d=>label_R x.n d (lA x C s d) (lB x C s d) (lC x C s d) k):=
 widen (add_local (mulTape_local _ _ (lB_local x C s hX hY hZ) (lB_local x C s hX hY hZ) k.val)
 (neg_local (mulTape_local _ _ (lA_local x C s hX hY hZ) (lC_local x C s hX hY hZ) k.val)))
theorem lproj_local:Local Before228 (lproj x C s):=
 support_det_local 8 _ _ (padded_local _ (lD0_local x C s hX hY hZ)) (lR_local x C s hX hY hZ)
#print axioms lsupport_local
#print axioms lG4_local
#print axioms lproj_local
end
end AtlasD6LabelRootLocal