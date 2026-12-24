import D6SourceKxLow
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts
variable {I A V:Type*}[Fintype I][CommRing A][DecidableEq A]
def Stable (x:V→Cell I A):Prop:=
 (∃ a:A,∀ v,x v=.plain a) ∨ ∃ p:V→Port I A,∀ v,x v=.localized (p v)
theorem stable_truthful {x:V→Cell I A}(hx:Stable x):∃ b:Bool,∀ v,truthful (x v)=b:=by
 rcases hx with ⟨a,h⟩|⟨p,h⟩
 · exact ⟨decide (a≠0),fun v=>by rw [h v];rfl⟩
 · exact ⟨true,fun v=>by rw [h v];rfl⟩
theorem stable_add (d:V→I→A){x y:V→Cell I A}(hx:Stable x)(hy:Stable y):
 Stable (fun v=>add (d v) (x v) (y v)):=by
 rcases hx with ⟨a,hx⟩|⟨a,hx⟩ <;> rcases hy with ⟨b,hy⟩|⟨b,hy⟩
 · left;exact ⟨a+b,fun v=>by dsimp only; rw [hx v,hy v];rfl⟩
 · right;exact ⟨fun v=>pAdd (d v) (pConst a) (b v),fun v=>by dsimp only; rw [hx v,hy v];rfl⟩
 · right;exact ⟨fun v=>pAdd (d v) (a v) (pConst b),fun v=>by dsimp only; rw [hx v,hy v];rfl⟩
 · right;exact ⟨fun v=>pAdd (d v) (a v) (b v),fun v=>by dsimp only; rw [hx v,hy v];rfl⟩
theorem stable_mul {x y:V→Cell I A}(hx:Stable x)(hy:Stable y):
 Stable (fun v=>mul (x v) (y v)):=by
 rcases hx with ⟨a,hx⟩|⟨a,hx⟩ <;> rcases hy with ⟨b,hy⟩|⟨b,hy⟩
 · left;exact ⟨a*b,fun v=>by dsimp only; rw [hx v,hy v];rfl⟩
 · right;exact ⟨fun v=>pMul (pConst a) (b v),fun v=>by dsimp only; rw [hx v,hy v];rfl⟩
 · right;exact ⟨fun v=>pMul (a v) (pConst b),fun v=>by dsimp only; rw [hx v,hy v];rfl⟩
 · right;exact ⟨fun v=>pMul (a v) (b v),fun v=>by dsimp only; rw [hx v,hy v];rfl⟩
theorem stable_neg {x:V→Cell I A}(hx:Stable x):
 Stable (fun v=>neg (x v)):=by
 rcases hx with ⟨a,hx⟩|⟨a,hx⟩
 · left;exact ⟨-a,fun v=>by dsimp only; rw [hx v];rfl⟩
 · right;exact ⟨fun v=>pNeg (a v),fun v=>by dsimp only; rw [hx v];rfl⟩
theorem stable_leftTerm {x y:V→Cell I A}(hx:Stable x)(hy:Stable y):
 Stable (fun v=>sourceLeftTerm (x v) (y v)):=by
 obtain ⟨b,hb⟩:=stable_truthful hx
 cases b
 · left;exact ⟨0,fun v=>by simp [sourceLeftTerm,hb v]⟩
 · have h: (fun v=>sourceLeftTerm (x v) (y v))=(fun v=>mul (x v) (y v)):=by funext v;simp [sourceLeftTerm,hb v]
   rw [h];exact stable_mul hx hy
theorem stable_fold (d:V→I→A)(L:List (V→Cell I A))(x:V→Cell I A)
 (hx:Stable x)(hL:∀ y∈L,Stable y):Stable (fun v=>(L.map (fun y=>y v)).foldl (add (d v)) (x v)):=by
 induction L generalizing x with
 | nil=>exact hx
 | cons a L ih=>
   have ha:=hL a (by simp)
   have hl:∀ y∈L,Stable y:=fun y hy=>hL y (by simp [hy])
   simpa only [List.map_cons,List.foldl_cons] using ih (fun v=>add (d v) (x v) (a v)) (stable_add d hx ha) hl
#print axioms stable_truthful
#print axioms stable_fold
end AtlasD6SourceCell