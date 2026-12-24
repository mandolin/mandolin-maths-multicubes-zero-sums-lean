import RR1296D4B2ActualRootEvaluationAdj
import D6AtlasNuCore
namespace RR1296D4B2ActualCenteredRootRead
open RR1296D4B2ActualRootEvaluationAdj AtlasD6TowerRecursion D6Tag1DnormActual
variable {S B:Type*}[CommRing S][CommRing B]
noncomputable def centerReadTape (f:S→+*B) (z:Nat→B) : (k:Nat)→(Fin (2^k)→S)→B
| 0,A=>f (A 0)
| k+1,A=>centerReadTape f z k (lower k A)+z k*centerReadTape f z k (upper k A)
lemma actual_center_root_read {d:Nat→S} {f:S→+*B} (t:Nat→B) (ht:∀k,t k^2=f (d k)) (h:S) (k:Nat) (A:Fin (2^k)→S) :
  (rootEval t ht k).read (centerEmbed h k A)=centerReadTape f (fun j=>(1+t j)*f h) k A := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [rootEval_succ,emb_low,emb_high,centerReadTape]
    let E:=rootEval t ht k
    change E.read (centerEmbed h k (lower k A)+h • centerEmbed h k (upper k A))+t k*E.read (h • centerEmbed h k (upper k A))=_
    rw [E.read_add,E.read_smul]
    change (rootEval t ht k).read (centerEmbed h k (lower k A))+f h*(rootEval t ht k).read (centerEmbed h k (upper k A))+t k*(f h*(rootEval t ht k).read (centerEmbed h k (upper k A)))=_
    rw [ih,ih];ring
#print axioms actual_center_root_read
end RR1296D4B2ActualCenteredRootRead

