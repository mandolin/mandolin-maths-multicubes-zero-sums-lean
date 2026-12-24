import D6SourceSevenGammaFixedK
import D6SourceSevenGammaNPhysicalOrder
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface
noncomputable local instance sgCommonCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
noncomputable def sgM9:Fin 9→SevenGammaR:=M9 sgMods
noncomputable def sgMasks:Fin 9→SevenGammaR:=fun i=>sgTail (Fin.ofNat 149 (120+i.val))
theorem sgLam3_actual_mask:mask9 sgM9 sgMasks 8=sgLam3:=by
 have hf:Finset.univ.erase (8:Fin 9)=({0,1,2,3,4,5,6,7}:Finset (Fin 9)):=by decide
 unfold mask9
 rw [hf]
 simp [sgM9,M9,sgMasks,sgLam3]
 ring
theorem sgN_actual_mask:mask9 sgM9 sgMasks 1=sgNMask:=by
 have hf:Finset.univ.erase (1:Fin 9)=({0,2,3,4,5,6,7,8}:Finset (Fin 9)):=by decide
 unfold mask9
 rw [hf]
 simp [sgM9,M9,sgMasks,sgNMask,N_actual_mask_prod,sgMods]
 ring
def sgRowIdx (j:Fin 8):Fin 12:=⟨j.val,by omega⟩
theorem sgRowWeight (j:Fin 8):sevenWeights (sgRowIdx j)=unit2Weights j:=by fin_cases j <;> rfl
noncomputable def sgCommon8 (rows:Fin 9→Fin 12→SevenGammaR)(noise:Fin 12→SevenGammaR):Fin 8→SevenGammaR:=
 fun j=>commonCoord sgM9 sgMasks rows noise (sgRowIdx j)
noncomputable def sgShift8 (rows:Fin 9→Fin 12→SevenGammaR)(noise:Fin 12→SevenGammaR)(i:Fin 9):Fin 8→SevenGammaR:=
 fun j=>deltaCoord sgM9 sgMasks rows noise i (sgRowIdx j)
theorem sgCommon8_gate2 (rows:Fin 9→Fin 12→SevenGammaR)(noise:Fin 12→SevenGammaR):
 sgCommon8 rows noise=fun j=>u2Weighted (mask9 sgM9 sgMasks 7) (fun j=>rows 7 (sgRowIdx j)) j+128*sgShift8 rows noise 7 j:=by
 funext j
 have h:=actual_common_crt sgM9 sgMasks rows noise 7 (sgRowIdx j)
 rw [sgRowWeight] at h
 have hm:sgM9 7=128:=rfl
 rw [hm] at h
 exact h
theorem sgCommon8_gate3 (rows:Fin 9→Fin 12→SevenGammaR)(noise:Fin 12→SevenGammaR):
 sgCommon8 rows noise=fun j=>u2Weighted sgLam3 (fun j=>rows 8 (sgRowIdx j)) j+9*sgShift8 rows noise 8 j:=by
 funext j
 have h:=actual_common_crt sgM9 sgMasks rows noise 8 (sgRowIdx j)
 rw [sgRowWeight,sgLam3_actual_mask] at h
 have hm:sgM9 8=9:=rfl
 rw [hm] at h
 exact h
theorem sgCommon8_seed2_dvd19 (rows:Fin 9→Fin 12→SevenGammaR)(noise:Fin 12→SevenGammaR)
 (h: (fun j=>rows 7 (sgRowIdx j))=unit2PosRow (sgTail 102) (sgTail 103) (sgTail 104) (sgTail 105) (sgTail 106) ∨
 (fun j=>rows 7 (sgRowIdx j))=unit2NegRow (sgTail 102) (sgTail 103) (sgTail 104) (sgTail 105) (sgTail 106))(j:Fin 5):
 (2:SevenGammaR)^19∣faceSeedRow (sgCommon8 rows noise) j:=by
 rw [sgCommon8_gate2]
 rcases h with h|h
 · rw [h]
   exact unit2Pos_actual_weighted_seed_dvd19 _ _ _ _ _ _ _ _
 · rw [h]
   exact unit2Neg_actual_weighted_seed_dvd19 _ _ _ _ _ _ _ _
theorem sgCommon8_seed3_dvd5 (rows:Fin 9→Fin 12→SevenGammaR)(noise:Fin 12→SevenGammaR)
 (h: (fun j=>rows 8 (sgRowIdx j))=unit3row (sgTail 111) (sgTail 112) (sgTail 113) (sgTail 114) (sgTail 115) (unit3ActualD (sgTail 111) (sgTail 112) (sgTail 114)))(j:Fin 5):
 (3:SevenGammaR)^5∣faceSeedRow (sgCommon8 rows noise) j:=by
 rw [sgCommon8_gate3,h]
 exact sgUnit3_actual_seed_dvd5 _ _
theorem sgCommon_rawK (rows:Fin 9→Fin 12→SevenGammaR)(noise:Fin 12→SevenGammaR)(A L1 L2:Fin 5→SevenGammaR)
 (h2: (fun j=>rows 7 (sgRowIdx j))=unit2PosRow (sgTail 102) (sgTail 103) (sgTail 104) (sgTail 105) (sgTail 106) ∨
 (fun j=>rows 7 (sgRowIdx j))=unit2NegRow (sgTail 102) (sgTail 103) (sgTail 104) (sgTail 105) (sgTail 106))
 (h3: (fun j=>rows 8 (sgRowIdx j))=unit3row (sgTail 111) (sgTail 112) (sgTail 113) (sgTail 114) (sgTail 115) (unit3ActualD (sgTail 111) (sgTail 112) (sgTail 114)))(j:Fin 5):
 ((2:SevenGammaR)^152*3^40)∣secTriple A L1 L2 (faceSeedRow (sgCommon8 rows noise)) j:=
 rawK_from_seed_div A L1 L2 _ (sgCommon8_seed2_dvd19 rows noise h2) (sgCommon8_seed3_dvd5 rows noise h3) j
#print axioms sgLam3_actual_mask
#print axioms sgN_actual_mask
#print axioms sgCommon8_gate2
#print axioms sgCommon8_gate3
#print axioms sgCommon_rawK
end AtlasD6SevenActual
