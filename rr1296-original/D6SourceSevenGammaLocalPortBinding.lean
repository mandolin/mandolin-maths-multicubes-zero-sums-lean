import D6SourceSevenGammaLocalPhysicalEval
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial AtlasD6SevenInterface
noncomputable local instance sgPortCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
noncomputable def sgPortShift (tag:Fin 16)(pos:Bool)(i:Fin 7)(j:Fin 12):SevenGammaR[X]:=
 C (deltaCoord sgM9 sgMasks (sgRows tag pos) sgNoise (sgLocalIdx i) j)
theorem sgLocalPort_eq (tag:Fin 16)(pos:Bool)(i:Fin 7)(j:Fin 12):
 sgLocalPort tag pos i j=C (sgLocalMask i*sgRows tag pos (sgLocalIdx i) j)+X^sgLocalExp i*sgPortShift tag pos i j:=by
 unfold sgLocalPort sgPortShift
 rw [map_mul]
theorem sgLocalL2_B (tag:Fin 16)(pos:Bool):
 sgLocalL2 tag pos 0=sourceL2 (sgLocalMask 0) (sgTail 56) 0 (sgPortShift tag pos 0 10) (sgPortShift tag pos 0 11):=by
 unfold sgLocalL2 sourceL2
 simp only [sgLocalPort_eq]
 rw [show sgLocalExp 0=1 by decide,pow_one]
 rfl
theorem sgLocalL2_N (tag:Fin 16)(pos:Bool):
 sgLocalL2 tag pos 1=NlocalL2 sgNMask (sgTail 68) (sgTail 69) (sgPortShift tag pos 1 10) (sgPortShift tag pos 1 11):=by
 unfold sgLocalL2 NlocalL2
 simp only [sgLocalPort_eq,sgLocalMask_N]
 rw [show sgLocalExp 1=2 by decide]
 rfl
theorem sgLocalL1_n1 (tag:Fin 16)(pos:Bool):
 sgLocalL1 tag pos 4=sourceL1 sgLamSplit1 (sgTail 88) (sgTail 89) (sgPortShift tag pos 4 8) (sgPortShift tag pos 4 9):=by
 unfold sgLocalL1 sourceL1
 simp only [sgLocalPort_eq,sgLocalMask_n1]
 rw [show sgLocalExp 4=1 by decide,pow_one]
 rfl
theorem sgLocalL2_n1 (tag:Fin 16)(pos:Bool):
 sgLocalL2 tag pos 4=sourceL2 sgLamSplit1 1 0 (sgPortShift tag pos 4 10) (sgPortShift tag pos 4 11):=by
 unfold sgLocalL2 sourceL2
 simp only [sgLocalPort_eq,sgLocalMask_n1]
 rw [show sgLocalExp 4=1 by decide,pow_one]
 rfl
theorem sgLocalL1_n0 (tag:Fin 16)(pos:Bool):
 sgLocalL1 tag pos 5=sourceL1 sgLamSplit0 1 0 (sgPortShift tag pos 5 8) (sgPortShift tag pos 5 9):=by
 unfold sgLocalL1 sourceL1
 simp only [sgLocalPort_eq,sgLocalMask_n0]
 rw [show sgLocalExp 5=1 by decide,pow_one]
 rfl
theorem sgLocalL2_n0 (tag:Fin 16)(pos:Bool):
 sgLocalL2 tag pos 5=sourceL2 sgLamSplit0 1 0 (sgPortShift tag pos 5 10) (sgPortShift tag pos 5 11):=by
 unfold sgLocalL2 sourceL2
 simp only [sgLocalPort_eq,sgLocalMask_n0]
 rw [show sgLocalExp 5=1 by decide,pow_one]
 rfl
#print axioms sgLocalPort_eq
#print axioms sgLocalL2_B
#print axioms sgLocalL2_N
#print axioms sgLocalL1_n1
#print axioms sgLocalL2_n1
#print axioms sgLocalL1_n0
#print axioms sgLocalL2_n0
end AtlasD6SevenActual

