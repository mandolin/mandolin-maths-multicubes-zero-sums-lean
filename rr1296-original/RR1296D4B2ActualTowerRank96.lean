import RR1296D4B2ActualTowerFourRead
import RR1296D4B2ActualCubicNorm
namespace RR1296D4B2ActualTowerRank96
open RR1296D4B2ActualTowerFourRead RR1296D4B2ActualCubicNorm AtlasD6CubicFirst AtlasD6TowerRecursion AtlasSixBridge D6ActualJbase Module Polynomial AdjoinRoot
noncomputable abbrev T1 (d:Nat→W) := Quad Base (fBase (d 0))
noncomputable abbrev T2 (d:Nat→W) := Quad (T1 d) (f1 d (d 1))
noncomputable abbrev T3 (d:Nat→W) := Quad (T2 d) (f2 d (d 2))
noncomputable abbrev T4 (d:Nat→W) := Quad (T3 d) (f3 d (d 3))
noncomputable def quadLinearQ {A:Type*}[CommRing A][Algebra ℚ A](a:A):Quad A a ≃ₗ[ℚ] A×A where
 toFun x:=(x.re,x.im)
 invFun x:=⟨x.1,x.2⟩
 left_inv x:=by cases x;rfl
 right_inv x:=by cases x;rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma quad_finrankQ {A:Type*}[CommRing A][Algebra ℚ A][Module.Finite ℚ A](a:A):Module.finrank ℚ (Quad A a)=Module.finrank ℚ A*2 := by
 rw [(quadLinearQ a).finrank_eq,Module.finrank_prod];omega
lemma cubic_finrankQ : Module.finrank ℚ Cb0=3 := by
 rw [Module.finrank_eq_card_basis cbasis];simp
lemma base_finrankQ : Module.finrank ℚ Base=6 := by
 letI:=Module.Finite.of_basis cbasis
 change Module.finrank ℚ (Quad Cb0 (-1:Cb0))=6
 rw [quad_finrankQ,cubic_finrankQ] <;> norm_num
lemma tower1_rank (d:Nat→W):Module.finrank ℚ (T1 d)=12 := by
 letI:=Module.finite_of_finrank_pos (R:=ℚ) (M:=Base) (by rw [base_finrankQ];norm_num)
 change Module.finrank ℚ (Quad Base (fBase (d 0)))=12;rw [quad_finrankQ,base_finrankQ] <;> norm_num
lemma tower2_rank (d:Nat→W):Module.finrank ℚ (T2 d)=24 := by
 letI:=Module.finite_of_finrank_pos (R:=ℚ) (M:=(T1 d)) (by rw [tower1_rank d];norm_num)
 change Module.finrank ℚ (Quad (T1 d) (f1 d (d 1)))=24;rw [quad_finrankQ,tower1_rank] <;> norm_num
lemma tower3_rank (d:Nat→W):Module.finrank ℚ (T3 d)=48 := by
 letI:=Module.finite_of_finrank_pos (R:=ℚ) (M:=(T2 d)) (by rw [tower2_rank d];norm_num)
 change Module.finrank ℚ (Quad (T2 d) (f2 d (d 2)))=48;rw [quad_finrankQ,tower2_rank] <;> norm_num
lemma tower4_rank (d:Nat→W):Module.finrank ℚ (T4 d)=96 := by
 letI:=Module.finite_of_finrank_pos (R:=ℚ) (M:=(T3 d)) (by rw [tower3_rank d];norm_num)
 change Module.finrank ℚ (Quad (T3 d) (f3 d (d 3)))=96;rw [quad_finrankQ,tower3_rank] <;> norm_num
#print axioms base_finrankQ
#print axioms tower4_rank
end RR1296D4B2ActualTowerRank96



