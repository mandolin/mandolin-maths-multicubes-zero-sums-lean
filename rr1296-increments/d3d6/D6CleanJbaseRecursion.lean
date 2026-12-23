import D6CleanTowerRecursion
import D6AtlasJbaseAssembly
namespace AtlasD6TowerRecursion
open D6Tag1DnormActual
variable {S B:Type*}[CommRing S][CommRing B]
lemma read_sub {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(x y:Fin (2^k)→S):
 h.read (x-y)=h.read x-h.read y := by
 rw [sub_eq_add_neg,←neg_one_smul S y,h.read_add,h.read_smul,map_neg,map_one];ring
def stateRead {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(P:JState S k):D6ActualJbase.JState B :=
 ⟨h.read P.U,h.read P.X,h.read P.Y,h.read P.Z,h.read P.W,h.read P.E⟩
theorem read_jDown {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(P:JState S (k+1)):
 stateRead h (jDown d k P)=D6ActualJbase.reduce (stateRead (extendTape h) P) := by
 unfold stateRead jDown D6ActualJbase.reduce
 dsimp only [extendTape,extendRead]
 rw [show normW d k (lower k P.U) (upper k P.U)=sqAt d k (lower k P.U)-d k • sqAt d k (upper k P.U) from rfl]
 simp [jStep,jEStep,jHigh,read_sub,h.read_smul,h.read_mul,sq_is_mul,pow_two,mul_assoc]
theorem read_jIter4 (d:Nat→S)(f:S→+*B)(P:JState S 4):
 stateRead (baseTape d f) (jIter d 4 P)=
 D6ActualJbase.reduce (D6ActualJbase.reduce (D6ActualJbase.reduce (D6ActualJbase.reduce
 (stateRead (extendTape (extendTape (extendTape (extendTape (baseTape d f))))) P)))) := by
 rw [jIter,jIter,jIter,jIter,jIter,read_jDown,read_jDown,read_jDown,read_jDown]
#print axioms read_jDown
#print axioms read_jIter4
end AtlasD6TowerRecursion