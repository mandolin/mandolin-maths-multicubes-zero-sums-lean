import RR1296D4B2ActualLateDYUpperPatchInvariant
import RR1296D4B2ActualResidueUnique
namespace RR1296D4B2ActualLateDYEUpperInvariant
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 D6LiteralTapes D6Tag1ActualCRT D6LiteralAdjMV RR1296D4B2ActualLateDYUpperPatchInvariant RR1296D4B2ActualResidueUnique RR1296D4B2ActualLateRawLocality
set_option maxHeartbeats 4000000
lemma actual_lateDYE_agree263 (raw w:Fin 364→ℤ)(q:ℤ)(hq:q≠0)(G:Fin 10→PT)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT)
 (hp:∀k,k.val<263→w k=raw k)
 (h215:(1:ℤ)=raw 215*(lead215 G).num+raw 216*q)(h217:(1:ℤ)=raw 217+raw 218*q)
 (h228:(1:ℤ)=raw 228*(actualSupportD (fun _=>1) 8 (padded (List.ofFn (D0Tape (fun _=>1) raw q G))) (List.ofFn (projectionR (fun _=>1) a b c))).1.num+raw 229*q)
 (h230:(1:ℤ)=raw 230+raw 231*q)(h241:(1:ℤ)=raw 241+raw 242*q)(h252:(1:ℤ)=raw 252+raw 253*q)
 {l m:ℕ}(HH:Fin l→PT)(err:Fin m→PT)
 (hN:GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol (Int.castRingHom ℚ) (fun _=>1) a) (pol (Int.castRingHom ℚ) (fun _=>1) b) (pol (Int.castRingHom ℚ) (fun _=>1) c)=
 pol (Int.castRingHom ℚ) (fun _=>1) HH*pol (Int.castRingHom ℚ) (fun _=>1) G+C (q:ℚ)*pol (Int.castRingHom ℚ) (fun _=>1) err):
 lateDD (fun _=>1) w q G false=lateDD (fun _=>1) raw q G false ∧
 lateY (fun _=>1) w q G false a b c=lateY (fun _=>1) raw q G false a b c ∧
 bankPoly (Int.castRingHom ℚ) (fun _=>1) (lateE (fun _=>1) w q G false a b c HH err)=bankPoly (Int.castRingHom ℚ) (fun _=>1) (lateE (fun _=>1) raw q G false a b c HH err):=by
 obtain ⟨HD,HY⟩:=actual_lateDY_agree263 (fun _=>1) raw w q G false a b c hp
 have HH215:(1:ℤ)=w 215*(lead215 G).num+w 216*q:=by simpa only [hp 215 (by decide),hp 216 (by decide)] using h215
 have HH217:(1:ℤ)=w 217+w 218*q:=by simpa only [hp 217 (by decide),hp 218 (by decide)] using h217
 have HH228:(1:ℤ)=w 228*(actualSupportD (fun _=>1) 8 (padded (List.ofFn (D0Tape (fun _=>1) w q G))) (List.ofFn (projectionR (fun _=>1) a b c))).1.num+w 229*q:=by
  rw [hp 228 (by decide),hp 229 (by decide),D0_agree (fun _=>1) raw w q G (fun k hk=>hp k (by omega))];exact h228
 have HH230:(1:ℤ)=w 230+w 231*q:=by simpa only [hp 230 (by decide),hp 231 (by decide)] using h230
 have HH241:(1:ℤ)=w 241+w 242*q:=by simpa only [hp 241 (by decide),hp 242 (by decide)] using h241
 have HH252:(1:ℤ)=w 252+w 253*q:=by simpa only [hp 252 (by decide),hp 253 (by decide)] using h252
 let φ:=Int.castRingHom ℚ
 let D:=bankPoly φ (fun _=>1) (lateDD (fun _=>1) raw q G false)
 let Y:=bankPoly φ (fun _=>1) (lateY (fun _=>1) raw q G false a b c)
 let E:=bankPoly φ (fun _=>1) (lateE (fun _=>1) raw q G false a b c HH err)
 have H:=D6Tag1ActualUpperPorts.actual_tag1_fold_lower_residue φ (fun _=>1) raw (fun _=>by simp [φ]) q G a b c h215 h217 h228 h230 h241 h252 HH err hN
 have hD:bankPoly φ (fun _=>1) (lateDD (fun _=>1) w q G false)=D:=congrArg (bankPoly φ (fun _=>1)) HD
 have hY:bankPoly φ (fun _=>1) (lateY (fun _=>1) w q G false a b c)=Y:=congrArg (bankPoly φ (fun _=>1)) HY
 refine ⟨HD,HY,?_⟩
 exact actual_late_error_exact w q hq G a b c HH215 HH217 HH228 HH230 HH241 HH252 HH err hN D Y E hD hY H
#print axioms actual_lateDYE_agree263
end RR1296D4B2ActualLateDYEUpperInvariant
