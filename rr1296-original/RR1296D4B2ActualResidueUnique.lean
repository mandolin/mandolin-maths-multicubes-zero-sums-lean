import RR1296D4B2ActualPhysicalKernelCenterReverse
import D6Tag1IntegratedLowerResidue
namespace RR1296D4B2ActualResidueUnique
set_option maxHeartbeats 2000000
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6Tag1ActualCRT
abbrev PT:=Port (Fin 364) ℤ
lemma unique_residue_error (q:ℚ)(hq:q≠0)(D Y P E F:ℚ[X]) (hE:(Y^3-P)%ₘD=C q*E)(hF:(Y^3-P)%ₘD=C q*F):E=F:=by
 apply mul_left_cancel₀ (C_ne_zero.mpr hq);rw [←hE,←hF]
lemma actual_late_error_exact (raw:Fin 364→ℤ)(q:ℤ)(hq:q≠0)(G:Fin 10→PT)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT)
 (h215:(1:ℤ)=raw 215*(lead215 G).num+raw 216*q)(h217:(1:ℤ)=raw 217+raw 218*q)
 (h228:(1:ℤ)=raw 228*(D6LiteralAdjMV.actualSupportD (fun _=>1) 8 (padded (List.ofFn (D0Tape (fun _=>1) raw q G))) (List.ofFn (projectionR (fun _=>1) a b c))).1.num+raw 229*q)
 (h230:(1:ℤ)=raw 230+raw 231*q)(h241:(1:ℤ)=raw 241+raw 242*q)(h252:(1:ℤ)=raw 252+raw 253*q)
 {l m:ℕ}(HH:Fin l→PT)(err:Fin m→PT)
 (hN:GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol (Int.castRingHom ℚ) (fun _=>1) a) (pol (Int.castRingHom ℚ) (fun _=>1) b) (pol (Int.castRingHom ℚ) (fun _=>1) c)=
 pol (Int.castRingHom ℚ) (fun _=>1) HH*pol (Int.castRingHom ℚ) (fun _=>1) G+C (q:ℚ)*pol (Int.castRingHom ℚ) (fun _=>1) err)
 (D Y E:ℚ[X])
 (hD:bankPoly (Int.castRingHom ℚ) (fun _=>1) (lateDD (fun _=>1) raw q G false)=D)
 (hY:bankPoly (Int.castRingHom ℚ) (fun _=>1) (lateY (fun _=>1) raw q G false a b c)=Y)
 (hE:(Y^3-GammaActualUpperPE.Pe (1:ℚ))%ₘD=C (q:ℚ)*E):
 bankPoly (Int.castRingHom ℚ) (fun _=>1) (lateE (fun _=>1) raw q G false a b c HH err)=E:=by
 have H:=actual_tag1_fold_lower_residue (Int.castRingHom ℚ) (fun _=>1) raw (fun _=>by norm_num) q G a b c h215 h217 h228 h230 h241 h252 HH err hN
 dsimp only at H
 rw [hD,hY] at H
 exact unique_residue_error (q:ℚ) (by exact_mod_cast hq) D Y _ _ E H hE
#print axioms actual_late_error_exact
end RR1296D4B2ActualResidueUnique

