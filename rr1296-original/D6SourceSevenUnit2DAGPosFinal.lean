import D6SourceSevenUnit2DAGPosMap
import D6SourceSevenUnit2Perturbed
import D6SourceSevenUnit2RawFaces
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def unit2PosRow (x v z rr l:R):Fin 8→R:=![(u2Posc79 x v z rr l),(u2Posc80 x v z rr l),(u2Posc84 x v z rr l),(u2Posc87 x v z rr l),(u2Posc90 x v z rr l),(u2Posc94 x v z rr l),(u2Posc100 x v z rr l),(u2Posc104 x v z rr l)]
def unit2PosNf (x v z rr l:R):Fin 7→R:=![(u2Posc134 x v z rr l),(u2Posc137 x v z rr l),(u2Posc138 x v z rr l),(u2Posc139 x v z rr l),(u2Posc141 x v z rr l),(u2Posc142 x v z rr l),(u2Posc143 x v z rr l)]
theorem unit2Pos_RowM_source (x v z rr l:R):rowM (unit2PosRow x v z rr l)=(u2Posc109 x v z rr l):=by
 simpa [unit2PosRow,rowM] using (unit2Pos_m_source x v z rr l).symm
theorem unit2Pos_Nf_source (x v z rr l:R):unit2RawNf (u2Posc1 x v z rr l) (u2Posc3 x v z rr l) (u2Posc74 x v z rr l) (u2Posc75 x v z rr l) (u2Posc69 x v z rr l) (u2Posc38 x v z rr l) (u2Posc71 x v z rr l) (u2Posc100 x v z rr l) (u2Posc104 x v z rr l) (u2Posc34 x v z rr l)=unit2PosNf x v z rr l:=by
 unfold unit2RawNf
 dsimp only
 rw [unit2Pos_raw_source_row]
 have hm:rowM (![(u2Posc79 x v z rr l),(u2Posc80 x v z rr l),(u2Posc84 x v z rr l),(u2Posc87 x v z rr l),(u2Posc90 x v z rr l),(u2Posc94 x v z rr l),(u2Posc100 x v z rr l),(u2Posc104 x v z rr l)]:Fin 8→R)=(u2Posc109 x v z rr l):=unit2Pos_RowM_source x v z rr l
 have hd:unit2D16 (u2Posc1 x v z rr l) (u2Posc3 x v z rr l) (u2Posc74 x v z rr l) (u2Posc75 x v z rr l) (u2Posc69 x v z rr l) (u2Posc38 x v z rr l)=(u2Posc134 x v z rr l):=by
  rw [unit2Pos_D16_source,unit2Pos_j_source] <;> rfl
 have hl:unit2L16 (u2Posc1 x v z rr l) (u2Posc3 x v z rr l) (u2Posc74 x v z rr l) (u2Posc75 x v z rr l) (u2Posc38 x v z rr l) (u2Posc71 x v z rr l) (u2Posc112 x v z rr l) (u2Posc109 x v z rr l)=(u2Posc123 x v z rr l):=by
  rw [unit2Pos_L16_source,unit2Pos_j_source] <;> unfold unit2L16 <;> ring
 rw [hd,(unit2Pos_delta_source x v z rr l).symm,hm,hl]
 unfold unit2PosNf
 funext i
 fin_cases i <;> simp [unit2Pos_fa_source,unit2Pos_fb_source,unit2Pos_fe_source,unit2Pos_ga_source,unit2Pos_gb_source,unit2Pos_ge_source]
theorem unit2Pos_face_source (x v z rr l:R)(j:Fin 7):rowFaces (unit2PosRow x v z rr l) j=16*unit2PosNf x v z rr l j:=by
 have h:=unit2Raw_faces_actual (u2Posc1 x v z rr l) (u2Posc3 x v z rr l) (u2Posc74 x v z rr l) (u2Posc75 x v z rr l) (u2Posc69 x v z rr l) (u2Posc38 x v z rr l) (u2Posc71 x v z rr l) (u2Posc100 x v z rr l) (u2Posc104 x v z rr l) (u2Posc34 x v z rr l) (unit2Pos_d1_identity x v z rr l) j
 rw [unit2Pos_raw_source_row,unit2Pos_Nf_source] at h
 exact h
theorem unit2Pos_D4_source (x v z rr l:R):rowD4 (unit2PosRow x v z rr l)=8*(u2Posc112 x v z rr l):=by
 have h:=unit2Raw_d4_actual (u2Posc1 x v z rr l) (u2Posc3 x v z rr l) (u2Posc74 x v z rr l) (u2Posc75 x v z rr l) (u2Posc69 x v z rr l) (u2Posc38 x v z rr l) (u2Posc71 x v z rr l) (u2Posc100 x v z rr l) (u2Posc104 x v z rr l) (u2Posc34 x v z rr l) (unit2Pos_d1_identity x v z rr l)
 rw [unit2Pos_raw_source_row,←unit2Pos_delta_source] at h
 exact h
theorem unit2Pos_normalized_dvd8 (x v z rr l:R)(j:Fin 5):(8:R)∣normalizedRowSeed (unit2PosRow x v z rr l) (unit2PosNf x v z rr l) (u2Posc112 x v z rr l) j:=by
 apply (modIdeal_exact (8:R) _).1
 unfold normalizedRowSeed
 rw [unit2Pos_RowM_source]
 simp only [unit2PosRow,unit2PosNf]
 simp [map_seed2small, unit2Pos_U_map,unit2Pos_V_map,unit2Pos_t_map,unit2Pos_h_map,unit2Pos_D16_map,unit2Pos_m_map,unit2Pos_delta_map,unit2Pos_fa_map,unit2Pos_fb_map,unit2Pos_fe_map,unit2Pos_ga_map,unit2Pos_gb_map,unit2Pos_ge_map]
 have h8:(8:R⧸Ideal.span {(8:R)})=0:=by simpa only [map_ofNat] using modIdeal_const (8:R)
 have h:=congrFun (unit2SmallPos_zero h8 (modIdeal (8:R) x) (modIdeal (8:R) v) (modIdeal (8:R) z) (modIdeal (8:R) rr) (modIdeal (8:R) l)) j
 simpa only [Pi.zero_apply] using h
theorem unit2Pos_actual_weighted_seed_dvd19 (lam x v z rr l:R)(sh:Fin 8→R)(k:Fin 5): (2:R)^19∣faceSeedRow (fun j=>u2Weighted lam (unit2PosRow x v z rr l) j+128*sh j) k:=
 normalizedRowSeed_weighted_perturbed lam (unit2PosRow x v z rr l) sh (unit2PosNf x v z rr l) (u2Posc112 x v z rr l) (unit2Pos_face_source x v z rr l) (unit2Pos_D4_source x v z rr l) (unit2Pos_normalized_dvd8 x v z rr l) k
#print axioms unit2Pos_actual_weighted_seed_dvd19
end AtlasD6SevenActual
