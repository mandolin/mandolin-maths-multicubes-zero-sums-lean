import D6SourceWindowRem
set_option linter.all false
namespace AtlasD6SourceExactAudit
open Matrix D6FormalActualPorts D6LiteralAdjMV
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K]
noncomputable def sourceMatMul (d:I→A){n:Nat}(M N:Matrix (Fin n) (Fin n) (Port I A)):Matrix (Fin n) (Fin n) (Port I A):=
 let b:=maxMat M
 let h:=maxMat N
 fun i j=>⟨∑ k,flat d (M i k) b*flat d (N k j) h,fun l=>b l+h l⟩
theorem sourceMatMul_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0){n:Nat}
 (M N:Matrix (Fin n) (Fin n) (Port I A)):
 (sourceMatMul d M N).map (value φ d)=M.map (value φ d)*N.map (value φ d):=by
 let b:=maxMat M
 let h:=maxMat N
 ext i j
 change φ (∑k,flat d (M i k) b*flat d (N k j) h)/φ (m d (fun l=>b l+h l))=
  ∑k,value φ d (M i k)*value φ d (N k j)
 rw [map_sum,mon_add,map_mul,div_eq_iff (mul_ne_zero (den_unit φ d hd b) (den_unit φ d hd h)),Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro k _
 rw [map_mul,physical_flat_value φ d _ _ (maxMat_ge M i k) hd,physical_flat_value φ d _ _ (maxMat_ge N k j) hd]
 ring
theorem sourceMatMul_den (d:I→A){n:Nat}(M N:Matrix (Fin n) (Fin n) (Port I A))(i j:Fin n):
 (sourceMatMul d M N i j).den=fun l=>maxMat M l+maxMat N l:=rfl
#print axioms sourceMatMul_read
end AtlasD6SourceExactAudit