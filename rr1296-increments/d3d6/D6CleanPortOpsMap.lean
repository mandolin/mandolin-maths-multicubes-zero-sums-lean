import D6CleanPortMap
namespace AtlasD6PortOpsMap
open AtlasD6PortMap D6FormalActualPorts D6LiteralAdjMV Matrix
variable {I A B:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
lemma unit_map (φ:A→+*B)(j:I):portMap φ (unitPort j)=unitPort j := by
 classical
 simp [portMap,unitPort]
lemma inv_map (φ:A→+*B)(d:I→A)(j:I)(x:Port I A)(η ξ:A):
 (portMap φ (physInv d j x η ξ).1,portMap φ (physInv d j x η ξ).2)=physInv (φ∘d) j (portMap φ x) (φ η) (φ ξ) := by
 simp only [physInv,Prod.fst,Prod.snd,mul_map,const_map,unit_map,map_mul,map_neg,mon_map]
 rfl
lemma center_map (φ:A→+*B)(d:I→A)(j:I)(x:Port I A)(q η ξ v:A):
 (portMap φ (physCenter d j x q η ξ v).1,portMap φ (physCenter d j x q η ξ v).2)=physCenter (φ∘d) j (portMap φ x) (φ q) (φ η) (φ ξ) (φ v) := by
 simp only [physCenter,mul_map,const_map,unit_map,map_mul,add_map,neg_map]
lemma fold_map (φ:A→+*B)(d:I→A)(l:List (Port I A))(a:Port I A):
 portMap φ (l.foldl (pAdd d) a)=(l.map (portMap φ)).foldl (pAdd (φ∘d)) (portMap φ a) := by
 induction l generalizing a with
 | nil=>rfl
 | cons x l ih=>simp only [List.foldl_cons,List.map_cons,ih,add_map]
lemma foldFn_map (φ:A→+*B)(d:I→A){n:Nat}(f:Fin n→Port I A):
 portMap φ ((List.ofFn f).foldl (pAdd d) (pConst 0))=(List.ofFn (portMap φ∘f)).foldl (pAdd (φ∘d)) (pConst 0) := by
 rw [fold_map,List.map_ofFn,const_map,map_zero]
lemma padded_map (φ:A→+*B)(l:List (Port I A))(k:Nat):
 portMap φ (padded l k)=padded (l.map (portMap φ)) k := by
 unfold padded
 by_cases h:k<l.length
 · simp [List.getElem?_eq_getElem,h]
 · simp [List.getElem?_eq_none,h,const_map]
lemma update_map (φ:A→+*B)(d:I→A)(n i k:Nat)(D t:Nat→Port I A):
 portMap φ (updateLow d n i D t k)=updateLow (φ∘d) n i (portMap φ∘D) (portMap φ∘t) k := by
 unfold updateLow
 split <;> simp only [Function.comp_apply,add_map,neg_map,mul_map]
lemma dv_map (φ:A→+*B)(d:I→A)(n l:Nat)(D t:Nat→Port I A)(k:Nat):
 portMap φ (runDV d n D l t k)=runDV (φ∘d) n (portMap φ∘D) l (portMap φ∘t) k := by
 induction l generalizing t with
 | zero=>rfl
 | succ j ih=>
   rw [runDV,runDV,ih]
   congr 1
   funext k
   exact update_map φ d n j k D t
lemma advance_map (φ:A→+*B)(d:I→A){n:Nat}(D T:Fin (n+1)→Port I A)(k:Fin (n+1)):
 portMap φ (advanceCol d D T k)=advanceCol (φ∘d) (portMap φ∘D) (portMap φ∘T) k := by
 by_cases hk:k.val=0 <;> simp [advanceCol,hk,add_map,neg_map,mul_map,const_map,Function.comp_def]
lemma cols_map (φ:A→+*B)(d:I→A){n:Nat}(D T:Fin (n+1)→Port I A)(j:Nat)(k:Fin (n+1)):
 portMap φ (physicalCols d D T j k)=physicalCols (φ∘d) (portMap φ∘D) (portMap φ∘T) j k := by
 induction j generalizing k with
 | zero=>rfl
 | succ j ih=>rw [physicalCols,physicalCols,advance_map];congr 1;exact funext ih
lemma initial_map (φ:A→+*B)(d:I→A)(n:Nat)(D:Nat→Port I A)(l:List (Port I A))(k:Fin n):
 portMap φ (initialRemainder d n D l k)=initialRemainder (φ∘d) n (portMap φ∘D) (l.map (portMap φ)) k := by
 unfold initialRemainder
 rw [dv_map,List.length_map]
 congr 1
 funext j
 exact padded_map φ l j
theorem support_map (φ:A→+*B)(d:I→A)(n:Nat)(D:Nat→Port I A)(H:List (Port I A)):
 portMap φ (actualSupportD d n D H).1=(actualSupportD (φ∘d) n (portMap φ∘D) (H.map (portMap φ))).1 := by
 unfold actualSupportD
 rw [detport_map]
 have he: (fun (r c:Fin (n+1))=>portMap φ (physicalCols d (fun i:Fin (n+1)=>D i.val) (initialRemainder d (n+1) D H) c.val r)) =
  (fun (r c:Fin (n+1))=>physicalCols (φ∘d) (fun i:Fin (n+1)=>portMap φ (D i.val)) (initialRemainder (φ∘d) (n+1) (portMap φ∘D) (H.map (portMap φ))) c.val r) := by
   funext r c
   rw [cols_map]
   congr 1
   funext i;exact initial_map φ d _ D H i
 -- adjmvPort determinant independent of RHS, already mapped
 simp_rw [actual_det_literal]
 have Hm:(actualColsMatrix d n D H).map (portMap φ)=actualColsMatrix (φ∘d) n (portMap φ∘D) (H.map (portMap φ)) := by
   ext r c;exact congrFun (congrFun he r) c
 rw [Hm]
#print axioms inv_map
#print axioms center_map
#print axioms support_map
end AtlasD6PortOpsMap