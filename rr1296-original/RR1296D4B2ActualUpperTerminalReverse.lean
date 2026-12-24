import RR1296D4B2ActualUpperSemanticReadback
namespace RR1296D4B2ActualUpperTerminalReverse
open Polynomial D6Tag1ActualCRT RR1296D4B2ActualUpperBankReverse RR1296D4B2ActualUpperBankRestored RR1296D4B2ActualUpperSemanticReadback RR1296D4B2ActualSourceUpperReverse RR1296D4B2ActualTopRowExact RR1296D4B2ActualIntegerTopUnit RR1296D4B2ExactTargetTranslations RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetInterpolation GammaActualUpperCRT GammaActualUpperFinalChain GammaActualUpperRemainders
lemma actual_upper_int_ef (D Y e g Tg:ℤ[X])(q:ℤ)(hD:D.Monic)
 (hg:g+(Y-g)%ₘ D+C q*Tg=g)(hY:(Y^3-targetP)%ₘ D=C q*e):
 (g^3-targetP)%ₘ D=C q*((e+cubeHigh Y Tg (C q))%ₘ D):=by
 have H:=congrArg (AdjoinRoot.mk D) hg
 simp only [map_add,map_mul,map_sub,mk_rem_eq,AdjoinRoot.mk_C] at H
 have G:AdjoinRoot.mk D g=AdjoinRoot.mk D Y+AdjoinRoot.of D q*AdjoinRoot.mk D Tg:=by linear_combination -H
 exact actual_f_remainder D g targetP e Tg Y hD q G hY
lemma actual_source_upper_terminal (raw d:Fin 364→ℤ)(q:ℤ)(hq:q≠0)(D Y e g a Tg Ta:ℤ[X])
 (hD:D.Monic)(hD9:D.natDegree=9)(hg:g.Monic)(hg11:g.natDegree=11)(ha:a.natDegree<33)(hTg:Tg.natDegree<9)(hTa:Ta.natDegree<9)(hd:d 274=1)
 (hgR:g+(Y-g)%ₘ D+C q*Tg=g)(haR:a-a%ₘ D+C q*Ta=a)(harem:a%ₘ D=C q*Ta)
 (hY:(Y^3-targetP)%ₘ D=C q*e)
 (f:ℤ[X])(hf:f.Monic)(hf33:f.natDegree=33)(hfEq:f=g^3-targetP)
 (n:ℕ)(hn:0<n)(t y H S Z:ℤ)(hroot:(n:ℤ)∣f.eval t)(hgy:((g.eval t:ℤ):ZMod n)=(y:ZMod n))
 (hNorm:Algebra.norm ℤ (AdjoinRoot.mk f a)=(n:ℤ)*q^9)
 (hsum:Ideal.span ({AdjoinRoot.mk f a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t)
 (hS:(S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)))(hZ:(Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n)):
 let φ:=Int.castRingHom ℚ
 let w:=patchUpper raw g a Tg Ta
 let R:=sameBankUpper φ d w q 1 (D.map φ) (Y.map φ) (e.map φ) (hD.map φ) (by rw [hD.natDegree_map,hD9])
 R.N=(n:ℚ) ∧ ∃ l jh js jz:ℤ,(H:ℚ)=(l:ℚ)*R.H+R.N*(jh:ℚ) ∧ (S:ℚ)=(l:ℚ)*R.S+R.N*(js:ℚ) ∧ (Z:ℚ)=(l:ℚ)^2*R.Z+R.N*(jz:ℚ):=by
 dsimp only
 let φ:=Int.castRingHom ℚ
 have read:=actual_upper_semantic_readback φ raw d q D Y e g a Tg Ta hD hD9 hg hg11 ha hTg hTa hd hgR haR f hf hf33 hfEq
 have E: f%ₘ D=C q*((e+cubeHigh Y Tg (C q))%ₘ D):=by rw [hfEq];exact actual_upper_int_ef D Y e g Tg q hD hgR hY
 have hN:=actual_slotDet_reverse f hf hf33 D ((e+cubeHigh Y Tg (C q))%ₘ D) a Ta hD hD9 ha q (n:ℤ) hq E harem hNorm
 have hnD:(n:ℤ)∣Algebra.norm ℤ (AdjoinRoot.mk f a):=⟨q^9,hNorm⟩
 obtain ⟨l,jh,js,jz,Hh,Hs,Hz⟩:=actual_top_row_original_exact f hf hf33 (AdjoinRoot.mk f a) n hn t y H S Z hroot g hgy hnD hsum hS hZ
 have RN:=read.1
 rw [hN] at RN
 refine ⟨RN,⟨l,jh,js,jz,?_,?_,?_⟩⟩
 · rw [read.2.1,RN];simpa only [φ,Int.coe_castRingHom,actualThetaInt_one,Int.cast_add,Int.cast_mul,Int.cast_natCast] using congrArg (fun x:ℤ=>(x:ℚ)) Hh
 · rw [read.2.2.1,RN];simpa only [φ,Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_natCast] using congrArg (fun x:ℤ=>(x:ℚ)) Hs
 · rw [read.2.2.2,RN];simpa only [φ,Int.coe_castRingHom,actualThetaInt_one,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using congrArg (fun x:ℤ=>(x:ℚ)) Hz
#print axioms actual_source_upper_terminal
end RR1296D4B2ActualUpperTerminalReverse

