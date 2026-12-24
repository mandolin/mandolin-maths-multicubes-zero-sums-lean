import RR1296D4B2ActualLateDYPolynomial
namespace RR1296D4B2ActualLateDYEExact
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 D6LiteralTapes D6Tag1ActualCRT D6LiteralAdjMV RR1296D4B2ActualLateCenterPatch RR1296D4B2ActualLateDYPolynomial RR1296D4B2ActualResidueUnique RR1296D4B2ActualLateRawLocality
set_option maxHeartbeats 4000000
abbrev PInt:=Port (Fin 364) ℤ
lemma actual_late_DYE_reverse (raw:Fin 364→ℤ)(q:ℕ)(hq:q≠0)(G:Fin 10→PInt)(a:Fin 12→PInt)(b:Fin 10→PInt)(c:Fin 8→PInt)(D Y E:ℚ[X])
 (D0 Y0:ℤ[X])(hm:D0.Monic)(hn:D0.natDegree=9)(hy:Y0.natDegree<9)
 (hD0:D0.map (Int.castRingHom ℚ)=D)(hY0:Y0.map (Int.castRingHom ℚ)=Y)
 (hD:∀k:Fin 9,((rescaleD (fun _=>1) (phasePort false) (h215Tape (fun _=>1) raw G) (D0Tape (fun _=>1) raw (q:ℤ) G) k).num:ZMod q)=(D0.coeff k.val:ZMod q))
 (hY:∀k:Fin 9,((rescaleZ (fun _=>1) (phasePort false) (h215Tape (fun _=>1) raw G) (lateZ (fun _=>1) raw (q:ℤ) G a b c) k).num:ZMod q)=(Y0.coeff k.val:ZMod q))
 (h215:(1:ℤ)=raw 215*(lead215 G).num+raw 216*(q:ℤ))(h217:(1:ℤ)=raw 217+raw 218*(q:ℤ))
 (h228:(1:ℤ)=raw 228*(actualSupportD (fun _=>1) 8 (padded (List.ofFn (D0Tape (fun _=>1) raw (q:ℤ) G))) (List.ofFn (projectionR (fun _=>1) a b c))).1.num+raw 229*(q:ℤ))
 (h230:(1:ℤ)=raw 230+raw 231*(q:ℤ))
 {l m:ℕ}(HH:Fin l→PInt)(err:Fin m→PInt)
 (hN:GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol (Int.castRingHom ℚ) (fun _=>1) a) (pol (Int.castRingHom ℚ) (fun _=>1) b) (pol (Int.castRingHom ℚ) (fun _=>1) c)=
 pol (Int.castRingHom ℚ) (fun _=>1) HH*pol (Int.castRingHom ℚ) (fun _=>1) G+C (q:ℚ)*pol (Int.castRingHom ℚ) (fun _=>1) err)
 (hE:(Y^3-GammaActualUpperPE.Pe (1:ℚ))%ₘD=C (q:ℚ)*E):
 ∃w:Fin 364→ℤ,(∀k,k.val<241→w k=raw k)∧w 241+w 242*(q:ℤ)=1∧w 252+w 253*(q:ℤ)=1∧
 bankPoly (Int.castRingHom ℚ) (fun _=>1) (lateDD (fun _=>1) w (q:ℤ) G false)=D∧
 bankPoly (Int.castRingHom ℚ) (fun _=>1) (lateY (fun _=>1) w (q:ℤ) G false a b c)=Y∧
 bankPoly (Int.castRingHom ℚ) (fun _=>1) (lateE (fun _=>1) w (q:ℤ) G false a b c HH err)=E:=by
 obtain ⟨w,hp,h241,h252,hwD,hwY⟩:=actual_late_DY_polynomial raw q G false a b c D0 Y0 hm hn hy hD hY
 rw [hD0] at hwD;rw [hY0] at hwY
 have HH215:(1:ℤ)=w 215*(lead215 G).num+w 216*(q:ℤ):=by rw [hp 215 (by decide),hp 216 (by decide)];exact h215
 have HH217:(1:ℤ)=w 217+w 218*(q:ℤ):=by rw [hp 217 (by decide),hp 218 (by decide)];exact h217
 have HH228:(1:ℤ)=w 228*(actualSupportD (fun _=>1) 8 (padded (List.ofFn (D0Tape (fun _=>1) w (q:ℤ) G))) (List.ofFn (projectionR (fun _=>1) a b c))).1.num+w 229*(q:ℤ):=by
  rw [hp 228 (by decide),hp 229 (by decide),D0_agree (fun _=>1) raw w (q:ℤ) G hp];exact h228
 have HH230:(1:ℤ)=w 230+w 231*(q:ℤ):=by rw [hp 230 (by decide),hp 231 (by decide)];exact h230
 refine ⟨w,hp,h241,h252,hwD,hwY,?_⟩
 exact actual_late_error_exact w (q:ℤ) (by exact_mod_cast hq) G a b c HH215 HH217 HH228 HH230 h241.symm h252.symm HH err hN D Y E hwD hwY hE
#print axioms actual_late_DYE_reverse
end RR1296D4B2ActualLateDYEExact

