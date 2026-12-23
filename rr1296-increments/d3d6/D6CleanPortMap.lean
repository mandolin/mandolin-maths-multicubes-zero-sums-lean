import D6CleanAllActualRoots
namespace AtlasD6PortMap
open D6FormalActualPorts D6LiteralAdjMV Matrix
variable {I A B:Type*}[Fintype I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
def portMap (φ:A→+*B)(p:Port I A):Port I B:=⟨φ p.num,p.den⟩
lemma const_map (φ:A→+*B)(a:A):portMap (I:=I) φ (pConst a)=pConst (φ a) := rfl
lemma mul_map (φ:A→+*B)(a b:Port I A):portMap φ (pMul a b)=pMul (portMap φ a) (portMap φ b) := by
 simp [portMap,pMul,map_mul]
lemma neg_map (φ:A→+*B)(a:Port I A):portMap φ (pNeg a)=pNeg (portMap φ a) := by simp [portMap,pNeg,map_neg]
lemma pow_map (φ:A→+*B)(a:Port I A)(n:Nat):portMap φ (pPow a n)=pPow (portMap φ a) n := by simp [portMap,pPow,map_pow]
lemma mon_map (φ:A→+*B)(d:I→A)(n:I→Nat):φ (m d n)=m (φ∘d) n := by simp [m,Function.comp_def]
lemma flat_map (φ:A→+*B)(d:I→A)(p:Port I A)(n:I→Nat):
 φ (flat d p n)=flat (φ∘d) (portMap φ p) n := by
 simp only [flat,map_mul,mon_map,portMap]
lemma add_map (φ:A→+*B)(d:I→A)(a b:Port I A):
 portMap φ (pAdd d a b)=pAdd (φ∘d) (portMap φ a) (portMap φ b) := by
 simp only [pAdd,portMap,map_add,flat_map]
lemma maxMat_map (φ:A→+*B){n:Nat}(M:Matrix (Fin n) (Fin n) (Port I A)):
 maxMat (M.map (portMap φ))=maxMat M := rfl
lemma maxVec_map (φ:A→+*B){n:Nat}(u:Fin n→Port I A):
 maxVec (portMap φ∘u)=maxVec u := rfl
lemma detport_map (φ:A→+*B)(d:I→A){n:Nat}(M:Matrix (Fin n) (Fin n) (Port I A))(u:Fin n→Port I A):
 portMap φ (adjmvPort d M u).1=(adjmvPort (φ∘d) (M.map (portMap φ)) (portMap φ∘u)).1 := by
 rw [actual_det_literal,actual_det_literal,maxMat_map]
 unfold matrixPort
 simp only [portMap]
 congr 1
 calc
  _ = ((M.map (fun t=>flat d t (maxMat M))).map φ).det := φ.map_det _
  _ = _ := by congr 1;ext r c;simp only [Matrix.map_apply,flat_map]
lemma adjport_map (φ:A→+*B)(d:I→A){n:Nat}(M:Matrix (Fin n) (Fin n) (Port I A))(u:Fin n→Port I A)(i:Fin n):
 portMap φ ((adjmvPort d M u).2 i)=(adjmvPort (φ∘d) (M.map (portMap φ)) (portMap φ∘u)).2 i := by
 have hn:0<n:=Nat.zero_lt_of_lt i.isLt
 unfold adjmvPort
 simp only [portMap,maxMat_map,maxVec_map]
 congr 1
 rw [show ((-1:A)^(n-1) • listHorner (M.map (fun p=>flat d p (maxMat M))) (fun r=>flat d (u r) (maxVec u)) 0 (n-1)) =
   (M.map (fun p=>flat d p (maxMat M))).adjugate *ᵥ (fun r=>flat d (u r) (maxVec u)) from actual_list_adj _ _ hn,
   show ((-1:B)^(n-1) • listHorner ((M.map (portMap φ)).map (fun p=>flat (φ∘d) p (maxMat M))) (fun r=>flat (φ∘d) ((portMap φ∘u) r) (maxVec u)) 0 (n-1)) =
   ((M.map (portMap φ)).map (fun p=>flat (φ∘d) p (maxMat M))).adjugate *ᵥ (fun r=>flat (φ∘d) ((portMap φ∘u) r) (maxVec u)) from actual_list_adj _ _ hn]
 rw [Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,map_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw [map_mul,flat_map]
 congr 1
 -- map the adjugate using its determinant/minor definition
 calc
  _ = ((M.map (fun p=>flat d p (maxMat M))).map φ).adjugate i j :=
    congrFun (congrFun (φ.map_adjugate (M.map (fun p=>flat d p (maxMat M)))) i) j
  _ = _ := by congr 2;ext r c;simp only [Matrix.map_apply,flat_map]
#print axioms detport_map
#print axioms adjport_map
end AtlasD6PortMap