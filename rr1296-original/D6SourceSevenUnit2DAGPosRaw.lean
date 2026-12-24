import D6SourceSevenUnit2DAGPosSource
import D6SourceSevenUnit2DAGPosSeed
import D6SourceSevenUnit2RawNormalize
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem unit2Pos_d1_identity (x v z rr l:R):(u2Posc1 x v z rr l)^6*(u2Posc3 x v z rr l)^3-(u2Posc3 x v z rr l)^3=8*(u2Posc34 x v z rr l):=by
 rw [unit2Pos_d1_source,unit2Pos_S_source,unit2Pos_V0_source]
 ring
theorem unit2Pos_raw_source_row (x v z rr l:R):unit2Raw (u2Posc1 x v z rr l) (u2Posc3 x v z rr l) (u2Posc74 x v z rr l) (u2Posc75 x v z rr l) (u2Posc69 x v z rr l) (u2Posc38 x v z rr l) (u2Posc71 x v z rr l) (u2Posc100 x v z rr l) (u2Posc104 x v z rr l)=![(u2Posc79 x v z rr l),(u2Posc80 x v z rr l),(u2Posc84 x v z rr l),(u2Posc87 x v z rr l),(u2Posc90 x v z rr l),(u2Posc94 x v z rr l),(u2Posc100 x v z rr l),(u2Posc104 x v z rr l)]:=by
 funext k
 fin_cases k <;> simp [unit2Raw,unit2Pos_U_source,unit2Pos_V_source,unit2Pos_a_source,unit2Pos_b_source,unit2Pos_e_source,unit2Pos_s_source,unit2Pos_j_source] <;> ring
theorem unit2Pos_raw_seed (x v z rr l:R):faceSeed (u2Posc79 x v z rr l) (u2Posc80 x v z rr l) (u2Posc84 x v z rr l) (u2Posc87 x v z rr l) (u2Posc90 x v z rr l) (u2Posc94 x v z rr l) (u2Posc100 x v z rr l) (u2Posc104 x v z rr l)=fun k=>16^4*seed2small (u2Posc79 x v z rr l) (u2Posc80 x v z rr l) (u2Posc100 x v z rr l) (u2Posc104 x v z rr l) (u2Posc134 x v z rr l) (u2Posc109 x v z rr l) (u2Posc112 x v z rr l) (u2Posc137 x v z rr l) (u2Posc138 x v z rr l) (u2Posc139 x v z rr l) (u2Posc141 x v z rr l) (u2Posc142 x v z rr l) (u2Posc143 x v z rr l) k:=by
 have h:=unit2Raw_normalized_seed (u2Posc1 x v z rr l) (u2Posc3 x v z rr l) (u2Posc74 x v z rr l) (u2Posc75 x v z rr l) (u2Posc69 x v z rr l) (u2Posc38 x v z rr l) (u2Posc71 x v z rr l) (u2Posc100 x v z rr l) (u2Posc104 x v z rr l) (u2Posc34 x v z rr l) (unit2Pos_d1_identity x v z rr l)
 dsimp only at h
 rw [unit2Pos_raw_source_row] at h
 simp at h
 have hd:unit2D16 (u2Posc1 x v z rr l) (u2Posc3 x v z rr l) (u2Posc74 x v z rr l) (u2Posc75 x v z rr l) (u2Posc69 x v z rr l) (u2Posc38 x v z rr l)=(u2Posc134 x v z rr l):=by
  rw [unit2Pos_D16_source,unit2Pos_j_source] <;> rfl
 have hdelta:(u2Posc34 x v z rr l)*(u2Posc74 x v z rr l)^3=(u2Posc112 x v z rr l):=(unit2Pos_delta_source x v z rr l).symm
 have hm:(u2Posc100 x v z rr l)*(u2Posc100 x v z rr l)+(u2Posc79 x v z rr l)*(u2Posc80 x v z rr l)*(u2Posc104 x v z rr l)*(u2Posc104 x v z rr l)=(u2Posc109 x v z rr l):=(unit2Pos_m_source x v z rr l).symm
 have hl:unit2L16 (u2Posc1 x v z rr l) (u2Posc3 x v z rr l) (u2Posc74 x v z rr l) (u2Posc75 x v z rr l) (u2Posc38 x v z rr l) (u2Posc71 x v z rr l) (u2Posc112 x v z rr l) (u2Posc109 x v z rr l)=(u2Posc123 x v z rr l):=by
  rw [unit2Pos_L16_source,unit2Pos_j_source] <;> unfold unit2L16 <;> ring
 rw [hd,hdelta,hm,hl] at h
 rw [unit2Pos_fa_source,unit2Pos_fb_source,unit2Pos_fe_source,unit2Pos_ga_source,unit2Pos_gb_source,unit2Pos_ge_source]
 simpa only [neg_mul] using h
#print axioms unit2Pos_d1_identity
#print axioms unit2Pos_raw_source_row
#print axioms unit2Pos_raw_seed
end AtlasD6SevenActual



