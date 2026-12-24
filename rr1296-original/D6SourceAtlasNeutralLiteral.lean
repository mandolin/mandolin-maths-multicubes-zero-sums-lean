import D6SourceAtlasNeutralFull
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6Tag1Ungarded D6ActualAtlasJoin
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
theorem atlasBase_phi_exact : ∀i:Fin 364,327 ≤ i.val → i.val < 360→atlasBase i=(if i.val = 359 then 1 else 0):=by decide +kernel
theorem atlasBase_splice_self (e:ℤ):D6AtlasNeutralActual.splice atlasBase atlasBase e=atlasBase:=by
 funext i
 unfold D6AtlasNeutralActual.splice
 split
 · rename_i hi
   exact (atlasBase_phi_exact i hi.1 hi.2).symm
 · simp
theorem literal_n_one (gamma:Nat→ℤ→Quad ℤ)(select:Nat→ℤ)(acc:Quad ℤ)(tags:List Nat)
 (ha:acc.n=1)(h:∀j,j∈tags→(gamma j (select j)).n=1):
 (literal gamma select acc tags).n=1:=by
 induction tags generalizing acc with
 | nil=>exact ha
 | cons j js ih =>
   apply ih
   · change acc.n*(gamma j (select j)).n=1
     rw [ha,h j (by simp),mul_one]
   · intro k hk; exact h k (by simp [hk])
theorem atlasLiteral_v2_neutral_n {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k)):
 (atlasLiteral_v2 x T L atlasBase).n=1:=by
 unfold atlasLiteral_v2
 apply literal_n_one
 · rfl
 · intro j hj
   have h:j<1296:=List.mem_range.mp hj
   unfold atlasLeaf_v2
   rw [dif_pos h,atlasBase_splice_self,funext neutral_atlas_raw]
   let i:Fin 1296:=⟨j,h⟩
   exact actualGamma364_v2_neutral_n φ U I W hu hi hw hw' (j==0) (x i) (T i) (L i) (fun hz=>basis i (by simpa [i] using hz))
#print axioms atlasBase_splice_self
#print axioms atlasLiteral_v2_neutral_n
end
end AtlasD6SourceMultiCRT

