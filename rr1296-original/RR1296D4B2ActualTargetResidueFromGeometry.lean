import RR1296D4B2ActualProjectionResidue
namespace RR1296D4B2ActualTargetResidueFromGeometry
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalProjectionZ D6PhysicalComp36 D6LiteralTapes D6LiteralAdjMV D6Tag1ActualCRT RR1296D4B2ActualRescaledResidue RR1296D4B2ActualProjectionResidue
set_option maxHeartbeats 1000000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
abbrev PT:=Port (Fin 364) ℤ
lemma actual_target_residue_from_geometry (p:ℕ)[Fact p.Prime](raw:Fin 364→ℤ)(G:Fin 10→PT)(A:Fin 12→PT)(B:Fin 10→PT)(C0:Fin 8→PT)
 (h215:raw 215*(lead215 G).num+raw 216*(p:ℤ)=1)(h217:raw 217+raw 218*(p:ℤ)=1)
 (h228:raw 228*(actualSupportD one 8 (padded (List.ofFn (D0Tape one raw (p:ℤ) G))) (List.ofFn (projectionR one A B C0))).1.num+raw 229*(p:ℤ)=1)
 (h230:raw 230+raw 231*(p:ℤ)=1)
 (Dbar Zbar:(ZMod p)[X])(D Y:ℤ[X])
 (hDbar:let φ:=Int.castRingHom (ZMod p);Dbar=C (value φ one (G 9))⁻¹*pol φ one G)
 (hz:Zbar.degree<Dbar.degree)
 (hZ:let φ:=Int.castRingHom (ZMod p)
   AdjoinRoot.mk Dbar (Zbar*((pol φ one B)^2-pol φ one A*pol φ one C0))=
    AdjoinRoot.mk Dbar (GammaActualLowerTerminal.P*(pol φ one C0)^2-pol φ one A*pol φ one B))
 (hD:D.map (Int.castRingHom (ZMod p))=C ((6:ZMod p)⁻¹)^18*GammaActualLowerTerminal.change36 1 Dbar)
 (hY:Y.map (Int.castRingHom (ZMod p))=81*C ((6:ZMod p)⁻¹)^5*GammaActualLowerTerminal.change36 1 Zbar):
 (∀k:Fin 9,((rescaleD one (phasePort false) (h215Tape one raw G) (D0Tape one raw (p:ℤ) G) k).num:ZMod p)=(D.coeff k.val:ZMod p)) ∧
 (∀k:Fin 9,((rescaleZ one (phasePort false) (h215Tape one raw G) (lateZ one raw (p:ℤ) G A B C0) k).num:ZMod p)=(Y.coeff k.val:ZMod p)):=by
 let φ:=Int.castRingHom (ZMod p)
 have hd:∀i:Fin 364,φ (one i)≠0:=by intro;simp [φ]
 have Hd:pol φ one (D0Tape one raw (p:ℤ) G)=Dbar:=(actual_D0_modq p raw G h215 h217).trans hDbar.symm
 have Hz:tap φ one (lateZ one raw (p:ℤ) G A B C0)=Zbar:=by
  apply actual_project_Z_modq p raw G A B C0 h228 h230 Zbar
  · rwa [Hd]
  · dsimp only;rw [Hd];exact hZ
 have H6:=h215Tape_exact φ one raw hd (p:ℤ) G h215.symm
 have h6:6*value φ one (h215Tape one raw G)=1:=by simpa [φ] using H6
 have six:(6:ZMod p)≠0:=by intro H;rw [H,zero_mul] at h6;exact zero_ne_one h6
 have hh:value φ one (h215Tape one raw G)=(6:ZMod p)⁻¹:=by
  apply mul_left_cancel₀ six;rw [h6,mul_inv_cancel₀ six]
 apply actual_rescale_modq p raw G A B C0 h215 D Y
 · change D.map φ=C (value φ one (h215Tape one raw G))^18*_;rw [hh,Hd];exact hD
 · change Y.map φ=81*C (value φ one (h215Tape one raw G))^5*_;rw [hh,Hz];exact hY
#print axioms actual_target_residue_from_geometry
end RR1296D4B2ActualTargetResidueFromGeometry
