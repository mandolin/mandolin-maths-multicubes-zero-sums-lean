import RR1296D4B2ActualNineGeometryProjection
namespace RR1296D4B2ActualNineTargetResidues
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 D6LiteralTapes D6LiteralAdjMV RR1296D4B2ActualTargetResidueFromGeometry RR1296D4B2ActualNineGeometryProjection
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
abbrev PT:=Port (Fin 364) ℤ
lemma actual_nine_target_residues (p:ℕ)[Fact p.Prime](raw:Fin 364→ℤ)(G:Fin 10→PT)(A:Fin 12→PT)(B:Fin 10→PT)(C0:Fin 8→PT)
 (h215:raw 215*(lead215 G).num+raw 216*(p:ℤ)=1)(h217:raw 217+raw 218*(p:ℤ)=1)
 (h228:raw 228*(actualSupportD one 8 (padded (List.ofFn (D0Tape one raw (p:ℤ) G))) (List.ofFn (projectionR one A B C0))).1.num+raw 229*(p:ℤ)=1)
 (h230:raw 230+raw 231*(p:ℤ)=1)
 (Dbar Zbar:(ZMod p)[X])(hDm:Dbar.Monic)(hD9:Dbar.natDegree=9)(hz:Zbar.degree<Dbar.degree)(x:Fin 9→ZMod p)(hx:Function.Injective x)(hDr:∀i,Dbar.eval (x i)=0)
 (hGr:∀i,(pol (Int.castRingHom (ZMod p)) one G).eval (x i)=0)
 (hZr:let φ:=Int.castRingHom (ZMod p)
  ∀i,Zbar.eval (x i)*((pol φ one B)^2-pol φ one A*pol φ one C0).eval (x i)=
   (GammaActualLowerTerminal.P*(pol φ one C0)^2-pol φ one A*pol φ one B).eval (x i))
 (D Y:ℤ[X])
 (hD:D.map (Int.castRingHom (ZMod p))=C ((6:ZMod p)⁻¹)^18*GammaActualLowerTerminal.change36 1 Dbar)
 (hY:Y.map (Int.castRingHom (ZMod p))=81*C ((6:ZMod p)⁻¹)^5*GammaActualLowerTerminal.change36 1 Zbar):
 (∀k:Fin 9,((rescaleD one (phasePort false) (h215Tape one raw G) (D0Tape one raw (p:ℤ) G) k).num:ZMod p)=(D.coeff k.val:ZMod p)) ∧
 (∀k:Fin 9,((rescaleZ one (phasePort false) (h215Tape one raw G) (lateZ one raw (p:ℤ) G A B C0) k).num:ZMod p)=(Y.coeff k.val:ZMod p)):=by
 let φ:=Int.castRingHom (ZMod p)
 let GG:=pol φ one G
 have hGnd:GG.natDegree≤9:=by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  unfold GG pol
  rw [polyOf_coeff,dif_neg (by omega)]
 have hcoeff:GG.coeff 9=value φ one (G 9):=by unfold GG pol;rw [polyOf_coeff,dif_pos (by decide)];rfl
 have hd:∀i:Fin 364,φ (one i)≠0:=by intro;simp [φ]
 have HA:=D6Tag1ProjectionClosure.a215_exact φ one raw hd (p:ℤ) G h215.symm
 have Hmul:value φ one (D6Tag1ProjectionClosure.a215 one raw G)*value φ one (G 9)=1:=by simpa [φ] using HA
 have hG9:value φ one (G 9)≠0:=by intro H;rw [H,mul_zero] at Hmul;exact zero_ne_one Hmul
 obtain ⟨hmon,hnd⟩:=normalized_g_monic GG hGnd (by rwa [hcoeff])
 have hroot:∀i,(C (GG.coeff 9)⁻¹*GG).eval (x i)=0:=by intro i;change (C (GG.coeff 9)⁻¹*pol φ one G).eval (x i)=0;rw [eval_mul, hGr, mul_zero]
 have H:=monic_nine_match Dbar (C (GG.coeff 9)⁻¹*GG) hDm hmon hD9 hnd.le x hx hDr hroot
 have HD:Dbar=C (value φ one (G 9))⁻¹*GG:=by rw [←hcoeff];exact H.symm
 have HZ:=nine_projection_eq Dbar Zbar ((pol φ one B)^2-pol φ one A*pol φ one C0) (GammaActualLowerTerminal.P*(pol φ one C0)^2-pol φ one A*pol φ one B) hDm hD9 x hx hDr hZr
 exact actual_target_residue_from_geometry p raw G A B C0 h215 h217 h228 h230 Dbar Zbar D Y HD hz HZ hD hY
#print axioms actual_nine_target_residues
end RR1296D4B2ActualNineTargetResidues
