import D6SourceStableKx
import D6Tag1BasisAndPack
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts D6Tag1ActualBasisPort
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
def ZeroOrLoc (x:C0):Prop:=x=.plain 0∨∃p,x=.localized p
lemma zol_add (d:I→A){x y:C0}(hx:ZeroOrLoc x)(hy:ZeroOrLoc y):ZeroOrLoc (add d x y):=by
 rcases hx with rfl|⟨p,rfl⟩ <;> rcases hy with rfl|⟨q,rfl⟩
 · left;simp [add]
 · exact Or.inr ⟨_,rfl⟩
 · exact Or.inr ⟨_,rfl⟩
 · exact Or.inr ⟨_,rfl⟩
lemma zol_truthful (d:I→A){x y:C0}(hx:ZeroOrLoc x)(hy:ZeroOrLoc y):
 truthful (add d x y)=(truthful x || truthful y):=by
 rcases hx with rfl|⟨p,rfl⟩ <;> rcases hy with rfl|⟨q,rfl⟩ <;> simp [add,truthful]
lemma zol_fold (d:I→A)(L:List C0)(a:C0)(ha:ZeroOrLoc a)(hL:∀x∈L,ZeroOrLoc x):
 ZeroOrLoc (L.foldl (add d) a)∧truthful (L.foldl (add d) a)=(truthful a || L.any truthful):=by
 induction L generalizing a with
 | nil=>simp [ha]
 | cons x L ih=>
   have hx:=hL x (by simp)
   have hl:∀y∈L,ZeroOrLoc y:=fun y hy=>hL y (by simp [hy])
   have h:=ih (add d a x) (zol_add d ha hx) hl
   simpa only [List.foldl_cons,List.any_cons,zol_truthful d ha hx,Bool.or_assoc] using h
lemma cellFold_port (d:I→A)(L:List C0)(x:C0):
 toPort (L.foldl (add d) x)=(L.map toPort).foldl (pAdd d) (toPort x):=by
 induction L generalizing x with
 | nil=>rfl
 | cons a L ih=>simp only [List.foldl_cons,List.map_cons,ih,add_port]
def startCellTerm (t:Int)(x:Port I A):C0:=if t=0 then .plain 0 else .localized (pMul (pConst (t:A)) x)
lemma startCellTerm_zol (t:Int)(x:Port I A):ZeroOrLoc (startCellTerm t x):=by
 by_cases h:t=0
 · left;simp [startCellTerm,h]
 · right;exact ⟨pMul (pConst (t:A)) x,by simp [startCellTerm,h]⟩
lemma startCellTerm_truthful (t:Int)(x:Port I A):truthful (startCellTerm t x)=decide (t≠0):=by
 by_cases h:t=0 <;> simp [startCellTerm,h,truthful]
lemma startCellTerm_port (t:Int)(x:Port I A):
 toPort (startCellTerm t x)=(if t=0 then pConst 0 else pMul (pConst (t:A)) x):=by
 by_cases h:t=0 <;> simp [startCellTerm,h,toPort]
def sourceStartCoeff (d:Fin 364→A)(a:Fin 24→Port (Fin 364) A)(r:Fin 30)(k:Fin 6):Cell (Fin 364) A:=
 cellSum d (List.ofFn fun c:Fin 24=>startCellTerm (D6Tag1ActualBasis.B r c k) (a c))
theorem sourceStartCoeff_port (d:Fin 364→A)(a:Fin 24→Port (Fin 364) A)(r:Fin 30)(k:Fin 6):
 toPort (sourceStartCoeff d a r k)=startCoeff d a r k:=by
 unfold sourceStartCoeff cellSum
 rw [cellFold_port,List.map_ofFn]
 unfold startCoeff
 simp only [Function.comp_def,startCellTerm_port,toPort_plain]
theorem sourceStartCoeff_truthful (d:Fin 364→A)(a:Fin 24→Port (Fin 364) A)(r:Fin 30)(k:Fin 6):
 truthful (sourceStartCoeff d a r k)=coefLive r k:=by
 let L:=List.ofFn fun c:Fin 24=>startCellTerm (D6Tag1ActualBasis.B r c k) (a c)
 have hL:∀x∈L,ZeroOrLoc x:=by
   intro x hx
   obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hx
   exact startCellTerm_zol _ _
 have h:= (zol_fold d L (.plain 0) (Or.inl rfl) hL).2
 change truthful (L.foldl (add d) (.plain 0))=_
 rw [h]
 have h0:truthful (.plain 0:Cell (Fin 364) A)=false:=by simp [truthful]
 rw [h0,Bool.false_or]
 apply Bool.eq_iff_iff.mpr
 rw [List.any_eq_true]
 unfold coefLive
 rw [decide_eq_true_eq]
 constructor
 · intro ⟨x,hx,hv⟩
   obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hx
   exact ⟨c,of_decide_eq_true ((startCellTerm_truthful _ _).symm.trans hv)⟩
 · intro ⟨c,hc⟩
   exact ⟨startCellTerm (D6Tag1ActualBasis.B r c k) (a c),List.mem_ofFn.mpr ⟨c,rfl⟩,(startCellTerm_truthful _ _).trans (decide_eq_true hc)⟩
#print axioms sourceStartCoeff_port
#print axioms sourceStartCoeff_truthful
end AtlasD6SourceCell