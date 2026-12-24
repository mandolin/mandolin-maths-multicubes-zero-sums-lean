import D6SourceStableMul
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts
variable {I A V:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
def StableError (x:V→C0):Prop:=(∀v,x v=.plain 0) ∨ ∃p:V→Port I A,∀v,x v=.localized (p v)
lemma err_stable {x:V→C0}(hx:StableError x):Stable x:=by
 rcases hx with h|h
 · exact Or.inl ⟨0,h⟩
 · exact Or.inr h
lemma err_zero :StableError (fun _:V=>(.plain 0:C0)):=Or.inl (fun _=>rfl)
lemma err_local (p:V→Port I A):StableError (fun v=>(.localized (p v):C0)):=Or.inr ⟨p,fun _=>rfl⟩
lemma err_neg {x:V→C0}(hx:StableError x):StableError (fun v=>neg (x v)):=by
 rcases hx with hx|⟨p,hp⟩
 · left;intro v;dsimp only;rw [hx v];simp [neg]
 · right; exact ⟨fun v=>pNeg (p v),fun v=>by dsimp only;rw [hp v];rfl⟩
lemma err_add (d:V→I→A){x y:V→C0}(hx:StableError x)(hy:StableError y):
 StableError (fun v=>add (d v) (x v) (y v)):=by
 rcases hx with hx|⟨p,hp⟩ <;> rcases hy with hy|⟨q,hq⟩
 · left;intro v;dsimp only;rw [hx v,hy v];simp [add]
 · right;exact ⟨fun v=>pAdd (d v) (pConst 0) (q v),fun v=>by dsimp only;rw [hx v,hq v];rfl⟩
 · right;exact ⟨fun v=>pAdd (d v) (p v) (pConst 0),fun v=>by dsimp only;rw [hp v,hy v];rfl⟩
 · right;exact ⟨fun v=>pAdd (d v) (p v) (q v),fun v=>by dsimp only;rw [hp v,hq v];rfl⟩
lemma err_mul_stable {x y:V→C0}(hx:StableError x)(hy:Stable y):
 StableError (fun v=>mul (x v) (y v)):=by
 rcases hx with hx|⟨p,hp⟩ <;> rcases hy with ⟨a,ha⟩|⟨q,hq⟩
 · left;intro v;dsimp only;rw [hx v,ha v];simp [mul]
 · right;exact ⟨fun v=>pMul (pConst 0) (q v),fun v=>by dsimp only;rw [hx v,hq v];rfl⟩
 · right;exact ⟨fun v=>pMul (p v) (pConst a),fun v=>by dsimp only;rw [hp v,ha v];rfl⟩
 · right;exact ⟨fun v=>pMul (p v) (q v),fun v=>by dsimp only;rw [hp v,hq v];rfl⟩
lemma stable_mul_err {x y:V→C0}(hx:Stable x)(hy:StableError y):
 StableError (fun v=>mul (x v) (y v)):=by
 rcases hx with ⟨a,ha⟩|⟨p,hp⟩ <;> rcases hy with hy|⟨q,hq⟩
 · left;intro v;dsimp only;rw [ha v,hy v];simp [mul]
 · right;exact ⟨fun v=>pMul (pConst a) (q v),fun v=>by dsimp only;rw [ha v,hq v];rfl⟩
 · right;exact ⟨fun v=>pMul (p v) (pConst 0),fun v=>by dsimp only;rw [hp v,hy v];rfl⟩
 · right;exact ⟨fun v=>pMul (p v) (q v),fun v=>by dsimp only;rw [hp v,hq v];rfl⟩
lemma err_qMul (q:V→A){e:V→C0}(he:StableError e):
 StableError (fun v=>mul (.plain (q v)) (e v)):=by
 rcases he with he|⟨p,hp⟩
 · left;intro v;dsimp only;rw [he v];simp [mul]
 · right;exact ⟨fun v=>pMul (pConst (q v)) (p v),fun v=>by dsimp only;rw [hp v];rfl⟩
lemma stable_val_anyq (d:V→I→A)(q:V→A){u i e:V→C0}(hu:Stable u)(hi:Stable i)(he:StableError e)(c:Fin 6→V→C0)(hc:∀j,Stable (c j)):
 Stable (fun v=>sourceKxVal (d v) (u v) (i v) (.plain (q v)) (fun j=>c j v) (e v)):=
 stable_add d (stable_low d hu hi c hc) (err_stable (err_qMul q he))
lemma err_term {x y z:V→C0}(hx:Stable x)(hy:Stable y)(hz:StableError z):
 StableError (fun v=>sourceErrorTerm (x v) (y v) (z v)):=by
 obtain ⟨a,ha⟩:=stable_truthful hx
 obtain ⟨b,hb⟩:=stable_truthful hy
 obtain ⟨c,hc⟩:=stable_truthful (err_stable hz)
 cases h:a&&b&&c
 · left;intro v; simp [sourceErrorTerm,ha v,hb v,hc v,h]
 · have H:(fun v=>sourceErrorTerm (x v) (y v) (z v))=(fun v=>mul (mul (x v) (y v)) (z v)):=by funext v;simp [sourceErrorTerm,ha v,hb v,hc v,h]
   rw [H];exact stable_mul_err (stable_mul hx hy) hz
lemma err_fold (d:V→I→A)(L:List (V→C0))(x:V→C0)(hx:StableError x)(hL:∀ y∈L,StableError y):
 StableError (fun v=>(L.map fun y=>y v).foldl (add (d v)) (x v)):=by
 induction L generalizing x with
 | nil=>exact hx
 | cons a L ih=>
   have ha:=hL a (by simp)
   have hl:∀ y∈L,StableError y:=fun y hy=>hL y (by simp [hy])
   simpa only [List.map_cons,List.foldl_cons] using ih (fun v=>add (d v) (x v) (a v)) (err_add d hx ha) hl
#print axioms err_qMul
#print axioms stable_val_anyq
#print axioms err_fold
end AtlasD6SourceCell