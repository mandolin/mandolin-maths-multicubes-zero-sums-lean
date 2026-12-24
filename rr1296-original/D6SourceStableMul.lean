import D6SourceStableLow
import D6SourceKxWhole
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV
variable {I A V:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
lemma stable_sub (d:V→I→A){x y:V→C0}(hx:Stable x)(hy:Stable y):
 Stable (fun v=>sub (d v) (x v) (y v)):=stable_add d hx (stable_neg hy)
lemma stable_cub (d:V→I→A)(x y:Fin 3→V→C0)(hx:∀j,Stable (x j))(hy:∀j,Stable (y j))(j:Fin 3):
 Stable (fun v=>sourceCub (d v) (fun j=>x j v) (fun j=>y j v) j):=by
 fin_cases j
 · exact stable_add d (stable_mul (hx 0) (hy 0)) (stable_mul (stable_plain 2) (stable_add d (stable_mul (hx 1) (hy 2)) (stable_mul (hx 2) (hy 1))))
 · exact stable_add d (stable_add d (stable_mul (hx 0) (hy 1)) (stable_mul (hx 1) (hy 0))) (stable_mul (stable_mul (stable_plain 2) (hx 2)) (hy 2))
 · exact stable_add d (stable_add d (stable_mul (hx 0) (hy 2)) (stable_mul (hx 1) (hy 1))) (stable_mul (hx 2) (hy 0))
lemma stable_lowMul (d:V→I→A)(x y:Fin 6→V→C0)(hx:∀j,Stable (x j))(hy:∀j,Stable (y j))(j:Fin 6):
 Stable (fun v=>sourceKxLowMul (d v) (fun j=>x j v) (fun j=>y j v) j):=by
 by_cases h:j.val<3
 · simpa only [sourceKxLowMul,h,dif_pos] using stable_sub d (stable_cub d (fun i:Fin 3=>x ⟨i.val,by omega⟩) (fun i:Fin 3=>y ⟨i.val,by omega⟩) (fun i=>hx _) (fun i=>hy _) ⟨j.val,h⟩) (stable_cub d (fun i:Fin 3=>x ⟨i.val+3,by omega⟩) (fun i:Fin 3=>y ⟨i.val+3,by omega⟩) (fun i=>hx _) (fun i=>hy _) ⟨j.val,h⟩)
 · simpa only [sourceKxLowMul,h,dif_neg,dite_false] using stable_add d (stable_cub d (fun i:Fin 3=>x ⟨i.val,by omega⟩) (fun i:Fin 3=>y ⟨i.val+3,by omega⟩) (fun i=>hx _) (fun i=>hy _) ⟨j.val-3,by omega⟩) (stable_cub d (fun i:Fin 3=>x ⟨i.val+3,by omega⟩) (fun i:Fin 3=>y ⟨i.val,by omega⟩) (fun i=>hx _) (fun i=>hy _) ⟨j.val-3,by omega⟩)
lemma stable_pow {x:V→C0}(hx:Stable x)(n:Nat):Stable (fun v=>cellPow (x v) n):=by
 induction n with
 | zero=>exact stable_plain 1
 | succ n ih=>exact stable_mul ih hx
lemma stable_errorCell (d:V→I→A){u i eu ei:V→C0}(hu:Stable u)(hi:Stable i)(heu:Stable eu)(hei:Stable ei)(U J:Nat):
 Stable (fun v=>sourceErrorCell (d v) (u v) (i v) (eu v) (ei v) U J):=by
 by_cases hU:U≥3 <;> by_cases hJ:J≥2
 · simpa only [sourceErrorCell,if_pos hU,if_pos hJ,if_pos (Or.inl hU:U≥3∨J≥2)] using stable_mul (stable_add d (stable_mul heu (stable_pow hi J)) (stable_mul hei (stable_plain 2))) (stable_pow hu (U%3))
 · simpa only [sourceErrorCell,if_pos hU,if_neg hJ,if_pos (Or.inl hU:U≥3∨J≥2)] using stable_mul (stable_mul heu (stable_pow hi J)) (stable_pow hu (U%3))
 · simpa only [sourceErrorCell,if_neg hU,if_pos hJ,if_pos (Or.inr hJ:U≥3∨J≥2)] using stable_mul (stable_add d (stable_plain 0) (stable_mul hei (stable_plain 1))) (stable_pow hu (U%3))
 · simpa only [sourceErrorCell,if_neg hU,if_neg hJ,if_neg (show ¬(U≥3∨J≥2) from fun h=>h.elim hU hJ)] using (stable_plain (V:=V) (I:=I) (A:=A) 0)
lemma stable_errorTerm {x y z:V→C0}(hx:Stable x)(hy:Stable y)(hz:Stable z):
 Stable (fun v=>sourceErrorTerm (x v) (y v) (z v)):=by
 obtain ⟨a,ha⟩:=stable_truthful hx
 obtain ⟨b,hb⟩:=stable_truthful hy
 obtain ⟨c,hc⟩:=stable_truthful hz
 cases h:a&&b&&c
 · left;exact ⟨0,fun v=>by simp [sourceErrorTerm,ha v,hb v,hc v,h]⟩
 · have H:(fun v=>sourceErrorTerm (x v) (y v) (z v))=(fun v=>mul (mul (x v) (y v)) (z v)):=by funext v;simp [sourceErrorTerm,ha v,hb v,hc v,h]
   rw [H];exact stable_mul (stable_mul hx hy) hz
#print axioms stable_lowMul
#print axioms stable_errorCell
#print axioms stable_errorTerm
end AtlasD6SourceCell