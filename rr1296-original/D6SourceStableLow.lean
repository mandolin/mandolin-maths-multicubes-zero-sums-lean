import D6SourceKxMul
import D6SourceStableCell
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts
variable {I A V:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
lemma stable_plain (a:A):Stable (fun _:V=>(.plain a:C0)):=Or.inl ⟨a,fun _=>rfl⟩
lemma stable_local (p:V→Port I A):Stable (fun v=>(.localized (p v):C0)):=Or.inr ⟨p,fun _=>rfl⟩
lemma stable_sum (d:V→I→A)(L:List (V→C0))(hL:∀ y∈L,Stable y):
 Stable (fun v=>cellSum (d v) (L.map (fun y=>y v))):=stable_fold d L _ (stable_plain 0) hL
lemma stable_finSum {n:Nat}(d:V→I→A)(x:Fin n→V→C0)(hx:∀ j,Stable (x j)):
 Stable (fun v=>cellSum (d v) (List.ofFn fun j:Fin n=>x j v)):=by
 have h:=stable_sum d (List.ofFn x) (by intro y hy; obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hy; exact hx j)
 simpa only [List.map_ofFn,Function.comp_def] using h
lemma stable_mono {u i:V→C0}(hu:Stable u)(hi:Stable i)(j:Fin 6):
 Stable (fun v=>sourceMono (u v) (i v) j):=by
 unfold sourceMono
 split_ifs
 · exact stable_plain 1
 · exact hu
 · exact stable_mul hu hu
 · exact hi
 · exact stable_mul hi hu
 · exact stable_mul (stable_mul hi hu) hu
lemma stable_low (d:V→I→A){u i:V→C0}(hu:Stable u)(hi:Stable i)(c:Fin 6→V→C0)(hc:∀j,Stable (c j)):
 Stable (fun v=>sourceKxLow (d v) (u v) (i v) (fun j=>c j v)):=by
 unfold sourceKxLow
 exact stable_finSum d _ (fun j=>stable_leftTerm (hc j) (stable_mono hu hi j))
lemma stable_val (d:V→I→A){u i q e:V→C0}(hu:Stable u)(hi:Stable i)(hq:Stable q)(he:Stable e)(c:Fin 6→V→C0)(hc:∀j,Stable (c j)):
 Stable (fun v=>sourceKxVal (d v) (u v) (i v) (q v) (fun j=>c j v) (e v)):=by
 unfold sourceKxVal
 exact stable_add d (stable_low d hu hi c hc) (stable_mul hq he)
def sourceRightTerm (x y:C0):C0:=if truthful y then mul x y else .plain 0
lemma stable_rightTerm {x y:V→C0}(hx:Stable x)(hy:Stable y):
 Stable (fun v=>sourceRightTerm (x v) (y v)):=by
 obtain ⟨b,hb⟩:=stable_truthful hy
 cases b
 · left; exact ⟨0,fun v=>by simp [sourceRightTerm,hb v]⟩
 · have h:(fun v=>sourceRightTerm (x v) (y v))=(fun v=>mul (x v) (y v)):=by funext v;simp [sourceRightTerm,hb v]
   rw [h]; exact stable_mul hx hy
lemma stable_project {n:Nat}(d:V→I→A)(x y:Fin n→V→C0)(hx:∀j,Stable (x j))(hy:∀j,Stable (y j)):
 Stable (fun v=>cellSum (d v) (List.ofFn fun j:Fin n=>sourceRightTerm (x j v) (y j v))):=
 stable_finSum d _ (fun j=>stable_rightTerm (hx j) (hy j))
#print axioms stable_low
#print axioms stable_project
end AtlasD6SourceCell