import RR1296D4B2ActualNeutralNormModq
import RR1296D4B2ActualNineInterpolationSupply
namespace RR1296D4B2ActualGeometryNineToLate
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 D6LiteralTapes D6LiteralAdjMV D6Tag1PhysicalOrchestration RR1296D4B2ActualGeometryAffineTargets RR1296D4B2ActualGeometrySectionRoots RR1296D4B2ActualNeutralNormModq RR1296D4B2ActualNineInterpolationSupply RR1296D4B2ActualNineTargetResidues
set_option maxHeartbeats 1500000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
abbrev PT:=Port (Fin 364) ℤ
lemma actual_geometry_nine_to_late (p:ℕ)[Fact p.Prime](h6:(6:ZMod p)≠0)(raw:Fin 364→ℤ)(st:Stage ℤ 25 10 34)(A:Fin 12→PT)(B:Fin 10→PT)(C0:Fin 8→PT)
 (h215:raw 215*(lead215 st.G).num+raw 216*(p:ℤ)=1)(h217:raw 217+raw 218*(p:ℤ)=1)
 (h228:raw 228*(actualSupportD one 8 (padded (List.ofFn (D0Tape one raw (p:ℤ) st.G))) (List.ofFn (projectionR one A B C0))).1.num+raw 229*(p:ℤ)=1)
 (h230:raw 230+raw 231*(p:ℤ)=1)
 (hR:let φ:=Int.castRingHom ℚ;residual φ one (p:ℤ) (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ one A) (pol φ one B) (pol φ one C0)) st)
 (x z t:Fin 9→ZMod p)(hx:Function.Injective x)(ht:Function.Injective t)(hxt:∀j,x j=2+36*t j)
 (hP:∀j,(z j)^3=GammaActualLowerTerminal.P.eval (x j))
 (hSec:let φ:=Int.castRingHom (ZMod p);∀j,(pol φ one A).eval (x j)+(pol φ one B).eval (x j)*z j+(pol φ one C0).eval (x j)*(z j)^2=0)
 (hH:∀j,(pol (Int.castRingHom (ZMod p)) one st.H).eval (x j)≠0)
 (D Y:ℤ[X])(hD:D.Monic)(hD9:D.natDegree=9)(hY:Y.natDegree<9)
 (hDt:∀j,(D.map (Int.castRingHom (ZMod p))).eval (t j)=0)
 (hYt:∀j,(Y.map (Int.castRingHom (ZMod p))).eval (t j)=81*((6:ZMod p)⁻¹)^5*z j):
 (∀k:Fin 9,((rescaleD one (phasePort false) (h215Tape one raw st.G) (D0Tape one raw (p:ℤ) st.G) k).num:ZMod p)=(D.coeff k.val:ZMod p)) ∧
 (∀k:Fin 9,((rescaleZ one (phasePort false) (h215Tape one raw st.G) (lateZ one raw (p:ℤ) st.G A B C0) k).num:ZMod p)=(Y.coeff k.val:ZMod p)):=by
 let φ:=Int.castRingHom (ZMod p)
 let Dbar:=nineD x
 let Zbar:=nineZ x z
 obtain ⟨hDm,hDbar9,hZdeg,hZnd,hDr,hZr⟩:=actual_nine_interpolation x z hx
 have hRq:=neutral_residual_modq p (p:ℤ) st A B C0 hR
 have H(j:Fin 9):=(actual_modq_stage_geometry_roots p st A B C0 (x j) (z j) hRq (hP j) (hSec j) (hH j))
 have hDpoly:D.map φ=C ((6:ZMod p)⁻¹)^18*GammaActualLowerTerminal.change36 1 Dbar:=
  affine_D_target h6 Dbar (D.map φ) hDm hDbar9 (hD.map φ) (by rw [hD.natDegree_map,hD9]) x t ht hxt hDr hDt
 have hYpoly:Y.map φ=81*C ((6:ZMod p)⁻¹)^5*GammaActualLowerTerminal.change36 1 Zbar:=by
  apply affine_Y_target h6 Zbar (Y.map φ) hZnd ((natDegree_map_le).trans_lt hY) x t ht hxt
  intro j;rw [hYt,hZr]
 apply actual_nine_target_residues p raw st.G A B C0 h215 h217 h228 h230 Dbar Zbar hDm hDbar9 hZdeg x hx hDr _ _ D Y hDpoly hYpoly
 · exact fun j=>(H j).1
 · dsimp only;intro j;rw [show Zbar.eval (x j)=z j from hZr j];exact (H j).2
#print axioms actual_geometry_nine_to_late
end RR1296D4B2ActualGeometryNineToLate
