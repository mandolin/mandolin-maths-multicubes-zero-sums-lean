import RR1296D4B2ActualCenteredRootRead
import RR1296D4B2ActualCenteredOrderMul
namespace RR1296D4B2ActualCenteredRootSum
open RR1296D4B2ActualCenteredRootRead RR1296D4B2ActualCenteredOrderMul AtlasMaskTensor D6Tag1DnormActual
open scoped BigOperators
variable {S B:Type*}[CommRing S][CommRing B]
lemma centerReadTape_four (f:S→+*B)(z:Nat→B)(A:Fin 16→S):
 centerReadTape f z 4 A=∑ j:Fin 16,f (A j)*centerMon (fun i=>z i.val) j := by
  simp [centerReadTape,lower,upper,centerMon,centerBits,bit,Fin.sum_univ_succ,Fin.prod_univ_succ,Nat.testBit]
  ring
#print axioms centerReadTape_four
end RR1296D4B2ActualCenteredRootSum
