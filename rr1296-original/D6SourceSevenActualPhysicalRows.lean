import D6SourceSevenActualPhysicalCore
import D6SourceSevenGammaCommonK
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface
noncomputable local instance sgSourceCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
noncomputable def sgNoise:Fin 12→SevenGammaR:=fun j=>sgTail (Fin.ofNat 149 (129+j.val))
noncomputable def sgCommon12 (i:Fin 16)(pos:Bool)(j:Fin 12):SevenGammaR:=commonCoord sgM9 sgMasks (sgRows i pos) sgNoise j
noncomputable def sgL1 (i:Fin 16)(pos:Bool):Fin 5→SevenGammaR:=
 let z:=sgCommon12 i pos
 ![z 8,-z 8,z 9,-z 9,0]
noncomputable def sgL2 (i:Fin 16)(pos:Bool):Fin 5→SevenGammaR:=
 let z:=sgCommon12 i pos
 ![z 10,z 11,-z 10,0,-z 11]
noncomputable def sgRaw5 (i:Fin 16)(pos:Bool):Fin 5→SevenGammaR:=
 secTriple (sgA0 i) (sgL1 i pos) (sgL2 i pos) (faceSeedRow (sgCommon8 (sgRows i pos) sgNoise))
theorem sgRowLow2_exact (i:Fin 16)(pos:Bool):
 (fun j=>sgRows i pos 7 (sgRowIdx j))=sgRowLow2 pos:=by funext j;fin_cases j <;> rfl
theorem sgRowLow3_exact (i:Fin 16)(pos:Bool):
 (fun j=>sgRows i pos 8 (sgRowIdx j))=sgRowLow3:=by funext j;fin_cases j <;> rfl
theorem sgRaw5_fixedK (i:Fin 16)(pos:Bool)(j:Fin 5):
 ((2:SevenGammaR)^152*3^40)∣sgRaw5 i pos j:=by
 unfold sgRaw5
 apply sgCommon_rawK (sgRows i pos) sgNoise (sgA0 i) (sgL1 i pos) (sgL2 i pos)
 · rw [sgRowLow2_exact]
   cases pos <;> simp [sgRowLow2]
 · rw [sgRowLow3_exact]
   rfl
#print axioms sgE17B_rel
#print axioms sgE17D_rel
#print axioms sgF8_shape
#print axioms sgRowLow2_exact
#print axioms sgRowLow3_exact
#print axioms sgRaw5_fixedK
end AtlasD6SevenActual

