import RR1296D4B2ActualTowerAdjProduct
namespace RR1296D4B2ActualRootEvaluationAdj
open AtlasD6TowerRecursion D6Tag1DnormActual D6ActualJbase
variable {S B:Type*}[CommRing S][CommRing B]
noncomputable def rootEval {d:Nat→S} {f:S→+*B}(t:Nat→B)(ht:∀k,t k^2=f (d k)) : (k:Nat)→TapeHom d k f
| 0=>baseTape d f
| k+1=>let h:=rootEval t ht k
  {read:=fun X=>h.read (lower k X)+t k*h.read (upper k X)
   read_add:=by
     intro x y
     change h.read (lower k x+lower k y)+t k*h.read (upper k x+upper k y)=_
     rw [h.read_add,h.read_add];ring
   read_smul:=by
     intro c x
     change h.read (c • lower k x)+t k*h.read (c • upper k x)=_
     rw [h.read_smul,h.read_smul];ring
   read_mul:=by
     intro x y
     simp only [mul_lower,mul_upper,h.read_add,h.read_smul,h.read_mul]
     linear_combination -(h.read (upper k x)*h.read (upper k y))*ht k}
lemma rootEval_succ {d:Nat→S}{f:S→+*B}(t:Nat→B)(ht:∀k,t k^2=f (d k))(k:Nat)(X:Fin (2^(k+1))→S) :
    (rootEval t ht (k+1)).read X=(rootEval t ht k).read (lower k X)+t k*(rootEval t ht k).read (upper k X) := rfl
noncomputable def relativeNormTape (d:Nat→S) : (k:Nat)→(Fin (2^k)→S)→S
| 0=>fun X=>X 0
| k+1=>fun X=>relativeNormTape d k (normW d k (lower k X) (upper k X))
theorem rootEval_actualL_product {d:Nat→S}{f:S→+*B}(t:Nat→B)(ht:∀k,t k^2=f (d k))(k:Nat)(U:Fin (2^k)→S) :
    (rootEval t ht k).read U*(rootEval t ht k).read (actualL d k U)=f (relativeNormTape d k U) := by
  induction k with
  | zero=>simp [rootEval,relativeNormTape,baseTape,actualL]
  | succ k ih=>
    let h:=rootEval t ht k
    let W:=normW d k (lower k U) (upper k U)
    let L:=actualL d k W
    have H: h.read W=(h.read (lower k U))^2-f (d k)*(h.read (upper k U))^2 := by
      unfold W normW
      change h.read (sqAt d k (lower k U)-d k •sqAt d k (upper k U))=_
      rw [sub_eq_add_neg,←neg_one_smul S (d k •sqAt d k (upper k U)),h.read_add,h.read_smul,h.read_smul,sq_is_mul,sq_is_mul,h.read_mul,h.read_mul,map_neg,map_one]
      ring
    rw [rootEval_succ,rootEval_succ,actualL,lower_join,upper_join]
    change (h.read (lower k U)+t k*h.read (upper k U))*(h.read (mulAt d k (lower k U) L)+t k*h.read ((-1:S) • mulAt d k (upper k U) L))=_
    rw [h.read_smul,h.read_mul,h.read_mul,map_neg,map_one]
    have E : (h.read (lower k U)+t k*h.read (upper k U))*(h.read (lower k U)*h.read L+t k*(-1*(h.read (upper k U)*h.read L)))=h.read W*h.read L := by rw [H]; linear_combination -(h.read (upper k U))^2*h.read L*ht k
    rw [E]
    exact ih W
#print axioms rootEval_actualL_product
end RR1296D4B2ActualRootEvaluationAdj



