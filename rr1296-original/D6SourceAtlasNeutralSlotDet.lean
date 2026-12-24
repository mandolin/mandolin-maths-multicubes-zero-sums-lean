import D6SourceAtlasGamma364Corrected
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT
open GammaActualUpperSlots GammaActualUpperFinalChain GammaActualQuotientMul
variable {K:Type*}[Field K][CharZero K]
theorem actual_slotDet_neutral (D f Ef:K[X])(hD:D.Monic)(hd:D.natDegree=9)
 (hf:f.Monic)(hfdeg:f.natDegree=33)(hEf:f%ₘD=Ef):
 slotDet D f Ef 1 1=1:=by
 have h1:(1:K[X])%ₘD=1:=by
   apply (modByMonic_eq_self_iff hD).2
   rw [degree_eq_natDegree hD.ne_zero,hd]
   simp
 have he0:(1:K[X])%ₘD=C (1:K)*1:=by simpa using h1
 have hEf':f%ₘD=C (1:K)*Ef:=by simpa using hEf
 have h:=every_actual_slot_det D f Ef (1:K[X]) (1:K[X]) hD hd hf hfdeg (by simp) 1 hEf' he0
 rw [map_one,map_one,Matrix.det_one,one_pow,one_mul] at h
 exact h.symm
variable {I:Type*}[Fintype I][DecidableEq I]
theorem actual_generic_slot_neutral_num (φ:ℚ→+*K)(d:I→ℚ)(hd:∀i,d i=1)
 (D:Fin 10→Port I ℚ)(F:Fin 34→Port I ℚ)(Ef:Fin 9→Port I ℚ)
 (α:Fin 33→Port I ℚ)(e:Fin 9→Port I ℚ)
 (hD:(crtTapePoly φ d D).Monic)(hD9:(crtTapePoly φ d D).natDegree=9)
 (hF:(crtTapePoly φ d F).Monic)(hF33:(crtTapePoly φ d F).natDegree=33)
 (hEf:crtTapePoly φ d F%ₘcrtTapePoly φ d D=crtTapePoly φ d Ef)
 (hα:crtTapePoly φ d α=1)(he:crtTapePoly φ d e=1):
 (genericPhysicalSlotN d D F Ef α e).num=1:=by
 have hd':∀i,φ (d i)≠0:=by intro i;rw [hd,map_one];exact one_ne_zero
 have h:=genericPhysical_slotN_read φ d hd' D F Ef α e hD hD9 hF hF33
 rw [hα,he,actual_slotDet_neutral _ _ _ hD hD9 hF hF33 hEf] at h
 apply φ.injective
 rw [map_one]
 simpa [value,m,hd] using h
#print axioms actual_slotDet_neutral
#print axioms actual_generic_slot_neutral_num
end AtlasD6SourceMultiCRT
