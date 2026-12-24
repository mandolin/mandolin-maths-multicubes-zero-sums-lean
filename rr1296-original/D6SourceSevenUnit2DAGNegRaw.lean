import D6SourceSevenUnit2DAGNegSource
import D6SourceSevenUnit2DAGNegSeed
import D6SourceSevenUnit2RawNormalize
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem unit2Neg_d1_identity (x v z rr l:R):(u2Negc1 x v z rr l)^6*(u2Negc3 x v z rr l)^3-(u2Negc3 x v z rr l)^3=8*(u2Negc34 x v z rr l):=by
 rw [unit2Neg_d1_source,unit2Neg_S_source,unit2Neg_V0_source]
 ring
theorem unit2Neg_raw_source_row (x v z rr l:R):unit2Raw (u2Negc1 x v z rr l) (u2Negc3 x v z rr l) (u2Negc74 x v z rr l) (u2Negc75 x v z rr l) (u2Negc69 x v z rr l) (u2Negc38 x v z rr l) (u2Negc71 x v z rr l) (u2Negc100 x v z rr l) (u2Negc104 x v z rr l)=![(u2Negc79 x v z rr l),(u2Negc80 x v z rr l),(u2Negc84 x v z rr l),(u2Negc87 x v z rr l),(u2Negc90 x v z rr l),(u2Negc94 x v z rr l),(u2Negc100 x v z rr l),(u2Negc104 x v z rr l)]:=by
 funext k
 fin_cases k <;> simp [unit2Raw,unit2Neg_U_source,unit2Neg_V_source,unit2Neg_a_source,unit2Neg_b_source,unit2Neg_e_source,unit2Neg_s_source,unit2Neg_j_source] <;> ring
theorem unit2Neg_raw_seed (x v z rr l:R):faceSeed (u2Negc79 x v z rr l) (u2Negc80 x v z rr l) (u2Negc84 x v z rr l) (u2Negc87 x v z rr l) (u2Negc90 x v z rr l) (u2Negc94 x v z rr l) (u2Negc100 x v z rr l) (u2Negc104 x v z rr l)=fun k=>16^4*seed2small (u2Negc79 x v z rr l) (u2Negc80 x v z rr l) (u2Negc100 x v z rr l) (u2Negc104 x v z rr l) (u2Negc134 x v z rr l) (u2Negc109 x v z rr l) (u2Negc112 x v z rr l) (u2Negc137 x v z rr l) (u2Negc138 x v z rr l) (u2Negc139 x v z rr l) (u2Negc141 x v z rr l) (u2Negc142 x v z rr l) (u2Negc143 x v z rr l) k:=by
 have h:=unit2Raw_normalized_seed (u2Negc1 x v z rr l) (u2Negc3 x v z rr l) (u2Negc74 x v z rr l) (u2Negc75 x v z rr l) (u2Negc69 x v z rr l) (u2Negc38 x v z rr l) (u2Negc71 x v z rr l) (u2Negc100 x v z rr l) (u2Negc104 x v z rr l) (u2Negc34 x v z rr l) (unit2Neg_d1_identity x v z rr l)
 dsimp only at h
 rw [unit2Neg_raw_source_row] at h
 simp at h
 have hd:unit2D16 (u2Negc1 x v z rr l) (u2Negc3 x v z rr l) (u2Negc74 x v z rr l) (u2Negc75 x v z rr l) (u2Negc69 x v z rr l) (u2Negc38 x v z rr l)=(u2Negc134 x v z rr l):=by
  rw [unit2Neg_D16_source,unit2Neg_j_source] <;> rfl
 have hdelta:(u2Negc34 x v z rr l)*(u2Negc74 x v z rr l)^3=(u2Negc112 x v z rr l):=(unit2Neg_delta_source x v z rr l).symm
 have hm:(u2Negc100 x v z rr l)*(u2Negc100 x v z rr l)+(u2Negc79 x v z rr l)*(u2Negc80 x v z rr l)*(u2Negc104 x v z rr l)*(u2Negc104 x v z rr l)=(u2Negc109 x v z rr l):=(unit2Neg_m_source x v z rr l).symm
 have hl:unit2L16 (u2Negc1 x v z rr l) (u2Negc3 x v z rr l) (u2Negc74 x v z rr l) (u2Negc75 x v z rr l) (u2Negc38 x v z rr l) (u2Negc71 x v z rr l) (u2Negc112 x v z rr l) (u2Negc109 x v z rr l)=(u2Negc123 x v z rr l):=by
  rw [unit2Neg_L16_source,unit2Neg_j_source] <;> unfold unit2L16 <;> ring
 rw [hd,hdelta,hm,hl] at h
 rw [unit2Neg_fa_source,unit2Neg_fb_source,unit2Neg_fe_source,unit2Neg_ga_source,unit2Neg_gb_source,unit2Neg_ge_source]
 simpa only [neg_mul] using h
#print axioms unit2Neg_d1_identity
#print axioms unit2Neg_raw_source_row
#print axioms unit2Neg_raw_seed
end AtlasD6SevenActual



