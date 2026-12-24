import D6SourceSevenUnit2DAGNegMap
import D6SourceSevenUnit2Perturbed
import D6SourceSevenUnit2RawFaces
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def unit2NegRow (x v z rr l:R):Fin 8→R:=![(u2Negc79 x v z rr l),(u2Negc80 x v z rr l),(u2Negc84 x v z rr l),(u2Negc87 x v z rr l),(u2Negc90 x v z rr l),(u2Negc94 x v z rr l),(u2Negc100 x v z rr l),(u2Negc104 x v z rr l)]
def unit2NegNf (x v z rr l:R):Fin 7→R:=![(u2Negc134 x v z rr l),(u2Negc137 x v z rr l),(u2Negc138 x v z rr l),(u2Negc139 x v z rr l),(u2Negc141 x v z rr l),(u2Negc142 x v z rr l),(u2Negc143 x v z rr l)]
theorem unit2Neg_RowM_source (x v z rr l:R):rowM (unit2NegRow x v z rr l)=(u2Negc109 x v z rr l):=by
 simpa [unit2NegRow,rowM] using (unit2Neg_m_source x v z rr l).symm
theorem unit2Neg_Nf_source (x v z rr l:R):unit2RawNf (u2Negc1 x v z rr l) (u2Negc3 x v z rr l) (u2Negc74 x v z rr l) (u2Negc75 x v z rr l) (u2Negc69 x v z rr l) (u2Negc38 x v z rr l) (u2Negc71 x v z rr l) (u2Negc100 x v z rr l) (u2Negc104 x v z rr l) (u2Negc34 x v z rr l)=unit2NegNf x v z rr l:=by
 unfold unit2RawNf
 dsimp only
 rw [unit2Neg_raw_source_row]
 have hm:rowM (![(u2Negc79 x v z rr l),(u2Negc80 x v z rr l),(u2Negc84 x v z rr l),(u2Negc87 x v z rr l),(u2Negc90 x v z rr l),(u2Negc94 x v z rr l),(u2Negc100 x v z rr l),(u2Negc104 x v z rr l)]:Fin 8→R)=(u2Negc109 x v z rr l):=unit2Neg_RowM_source x v z rr l
 have hd:unit2D16 (u2Negc1 x v z rr l) (u2Negc3 x v z rr l) (u2Negc74 x v z rr l) (u2Negc75 x v z rr l) (u2Negc69 x v z rr l) (u2Negc38 x v z rr l)=(u2Negc134 x v z rr l):=by
  rw [unit2Neg_D16_source,unit2Neg_j_source] <;> rfl
 have hl:unit2L16 (u2Negc1 x v z rr l) (u2Negc3 x v z rr l) (u2Negc74 x v z rr l) (u2Negc75 x v z rr l) (u2Negc38 x v z rr l) (u2Negc71 x v z rr l) (u2Negc112 x v z rr l) (u2Negc109 x v z rr l)=(u2Negc123 x v z rr l):=by
  rw [unit2Neg_L16_source,unit2Neg_j_source] <;> unfold unit2L16 <;> ring
 rw [hd,(unit2Neg_delta_source x v z rr l).symm,hm,hl]
 unfold unit2NegNf
 funext i
 fin_cases i <;> simp [unit2Neg_fa_source,unit2Neg_fb_source,unit2Neg_fe_source,unit2Neg_ga_source,unit2Neg_gb_source,unit2Neg_ge_source]
theorem unit2Neg_face_source (x v z rr l:R)(j:Fin 7):rowFaces (unit2NegRow x v z rr l) j=16*unit2NegNf x v z rr l j:=by
 have h:=unit2Raw_faces_actual (u2Negc1 x v z rr l) (u2Negc3 x v z rr l) (u2Negc74 x v z rr l) (u2Negc75 x v z rr l) (u2Negc69 x v z rr l) (u2Negc38 x v z rr l) (u2Negc71 x v z rr l) (u2Negc100 x v z rr l) (u2Negc104 x v z rr l) (u2Negc34 x v z rr l) (unit2Neg_d1_identity x v z rr l) j
 rw [unit2Neg_raw_source_row,unit2Neg_Nf_source] at h
 exact h
theorem unit2Neg_D4_source (x v z rr l:R):rowD4 (unit2NegRow x v z rr l)=8*(u2Negc112 x v z rr l):=by
 have h:=unit2Raw_d4_actual (u2Negc1 x v z rr l) (u2Negc3 x v z rr l) (u2Negc74 x v z rr l) (u2Negc75 x v z rr l) (u2Negc69 x v z rr l) (u2Negc38 x v z rr l) (u2Negc71 x v z rr l) (u2Negc100 x v z rr l) (u2Negc104 x v z rr l) (u2Negc34 x v z rr l) (unit2Neg_d1_identity x v z rr l)
 rw [unit2Neg_raw_source_row,←unit2Neg_delta_source] at h
 exact h
theorem unit2Neg_normalized_dvd8 (x v z rr l:R)(j:Fin 5):(8:R)∣normalizedRowSeed (unit2NegRow x v z rr l) (unit2NegNf x v z rr l) (u2Negc112 x v z rr l) j:=by
 apply (modIdeal_exact (8:R) _).1
 unfold normalizedRowSeed
 rw [unit2Neg_RowM_source]
 simp only [unit2NegRow,unit2NegNf]
 simp [map_seed2small, unit2Neg_U_map,unit2Neg_V_map,unit2Neg_t_map,unit2Neg_h_map,unit2Neg_D16_map,unit2Neg_m_map,unit2Neg_delta_map,unit2Neg_fa_map,unit2Neg_fb_map,unit2Neg_fe_map,unit2Neg_ga_map,unit2Neg_gb_map,unit2Neg_ge_map]
 have h8:(8:R⧸Ideal.span {(8:R)})=0:=by simpa only [map_ofNat] using modIdeal_const (8:R)
 have h:=congrFun (unit2SmallNeg_zero h8 (modIdeal (8:R) x) (modIdeal (8:R) v) (modIdeal (8:R) z) (modIdeal (8:R) rr) (modIdeal (8:R) l)) j
 simpa only [Pi.zero_apply] using h
theorem unit2Neg_actual_weighted_seed_dvd19 (lam x v z rr l:R)(sh:Fin 8→R)(k:Fin 5): (2:R)^19∣faceSeedRow (fun j=>u2Weighted lam (unit2NegRow x v z rr l) j+128*sh j) k:=
 normalizedRowSeed_weighted_perturbed lam (unit2NegRow x v z rr l) sh (unit2NegNf x v z rr l) (u2Negc112 x v z rr l) (unit2Neg_face_source x v z rr l) (unit2Neg_D4_source x v z rr l) (unit2Neg_normalized_dvd8 x v z rr l) k
#print axioms unit2Neg_actual_weighted_seed_dvd19
end AtlasD6SevenActual
