import D6CleanActualSpectrumPair
import D6ActualScalarTLanes
namespace AtlasD6PhysicalTau
open AtlasD6TowerRecursion D6Tag1DnormActual D6ActualJbase AtlasD6NeutralNorm
variable {S B:Type*}[CommRing S][CommRing B]
def rootTape (j:Fin 4):Fin 16→S := fun i=>if i=mark j then 1 else 0
lemma mark_xor_self (j:Fin 4):xorMask 4 (mark j) (mark j)=0 := by revert j;decide +kernel
lemma mark_and_self (j:Fin 4):andMask 4 (mark j) (mark j)=mark j := by revert j;decide +kernel
lemma prefix_mark (d:Nat→S)(j:Fin 4):maskPrefix d 4 (mark j).val=d j.val := by
 fin_cases j <;> simp [mark,maskPrefix,List.range_succ,Nat.testBit] <;> rfl
lemma root_square (d:Nat→S)(j:Fin 4):mulAt d 4 (rootTape j) (rootTape j)=d j.val • unity 4 := by
 funext m
 change (∑ i:Fin 16,∑ l:Fin 16,rootTape j i*rootTape j l*mulK d 4 i l m)=_
 rw [Finset.sum_eq_single (mark j)]
 · rw [Finset.sum_eq_single (mark j)]
   · simp [mulK,rootTape,mark_xor_self,mark_and_self,prefix_mark,unity]
     split_ifs <;> simp_all
   · intro i _ hi
     simp [mulK,rootTape,hi]
   · simp
 · intro i _ hi
   apply Finset.sum_eq_zero;intro l _
   simp [mulK,rootTape,hi]
 · simp
lemma read_root_square {d:Nat→S}{f:S→+*B}(h:TapeHom d 4 f)(hu:h.read (unity 4)=1)(j:Fin 4):
 h.read (rootTape j)*h.read (rootTape j)=f (d j.val) := by
 rw [←h.read_mul,root_square,h.read_smul,hu,mul_one]
def tauTape (d:Nat→S)(j:Fin 4)(X:Fin 16→S):Fin 16→S:=mulAt d 4 (rootTape j) X
lemma read_tau {d:Nat→S}{f:S→+*B}(h:TapeHom d 4 f)(j:Fin 4)(X:Fin 16→S):
 h.read (tauTape d j X)=h.read (rootTape j)*h.read X := h.read_mul _ _
#print axioms root_square
#print axioms read_root_square
#print axioms read_tau
end AtlasD6PhysicalTau