import D6CleanPhysicalTau
namespace AtlasD6PhysicalTauBinding
open AtlasD6PhysicalTau D6Tag1DnormActual D6ActualJbase
open GammaActualRawAST.Cof137.Tensor
variable {S:Type*}[CommRing S]
lemma mark_xor_eq (j:Fin 4)(k l:Fin 16):xorMask 4 (mark j) l=k ↔ l=xorAt k (mark j) := by
 revert j k l
 decide +kernel
lemma mark_and_eq (j:Fin 4)(k:Fin 16):andMask 4 (mark j) (xorAt k (mark j))=(if k.val.testBit j.val then 0 else mark j) := by
 revert j k
 decide +kernel
lemma prefix_zero (d:Nat→S):maskPrefix d 4 0=1 := by simp [maskPrefix,List.range_succ]
theorem tau_is_physical (d:Nat→S)(j:Fin 4)(X:Fin 16→S)(k:Fin 16):
 tauTape d j X k = scalarTLanes (fun j=>d j.val) j X k := by
 change (∑ i:Fin 16,∑ l:Fin 16,rootTape j i*X l*mulK d 4 i l k)=_
 rw [Finset.sum_eq_single (mark j)]
 · rw [Finset.sum_eq_single (xorAt k (mark j))]
   · unfold mulK scalarTLanes
     simp only [rootTape,mark_xor_eq,if_true,one_mul]
     change X (xorAt k (mark j)) * maskPrefix d 4 (andMask 4 (mark j) (xorAt k (mark j))).val = _
     rw [mark_and_eq]
     split_ifs <;> simp [prefix_mark,prefix_zero,mul_comm]
   · intro l _ hl
     have hn : xorMask 4 (mark j) l ≠ k := fun h=>hl ((mark_xor_eq j k l).mp h)
     simp [mulK,rootTape,hn]
   · simp
 · intro i _ hi
   apply Finset.sum_eq_zero;intro l _
   simp [mulK,rootTape,hi]
 · simp
#print axioms tau_is_physical
end AtlasD6PhysicalTauBinding