import D6Short547SmallB0
import D6Short547SmallB1
import D6Short547SmallB2
import D6Short547SmallB3
import D6Short547SmallExactleft
import D6Short547SmallExactright
namespace D6Short547Small
open D6Short547Anchor D6Short547Coeff D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6RankFourSmallCancel
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem B_exact (r c:Nat)(hr:r<4)(hc:c<4):BR r c=BI r c:=by
 have h:r=0∨r=1∨r=2∨r=3:=by omega
 rcases h with h|h|h|h
 · rw [h];exact B0_exact ⟨c,hc⟩
 · rw [h];exact B1_exact ⟨c,hc⟩
 · rw [h];exact B2_exact ⟨c,hc⟩
 · rw [h];exact B3_exact ⟨c,hc⟩
theorem DB_nonzero:DB≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
def dir (e:Emb Int K)(u i:K)(r j:Nat):K:=if r=0 then v e u i j else if r=1 then w e u i j else if r=2 then x e u i j else y e u i j
def B (e:Emb Int K)(u i:K)(r c:Nat):K:=D6Short547Anchor.ev e u i (BI r c)
def C (e:Emb Int K)(u i:K)(r c:Nat):K:=D6Short547Anchor.ev e u i (CI r c)
theorem eval_dir (e:Emb Int K)(u i:K)(r j:Nat):D6Short547Anchor.ev e u i (dirI r j)=dir e u i r j:=by
 unfold dirI dir
 split <;> (try split) <;> (try split) <;> simp only [ev_v,ev_w,ev_x,ev_y]
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<4)(hc:c<4):
 B e u i r c=(if r=c then d0 e else 0)+VC (List.range 24) (dir e u i r) (oldC e u i) (18+c):=by
 unfold B
 rw [←B_exact r c hr hc]
 unfold BR
 change D6RankTwo538.ev e u i (add6 (scalarI (if r=c then dI else 0)) (dotI (List.range 24) (dirI r) (fun j=>oldCI j (18+c))))=_
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 24) (fun j=>D6RankTwo538.ev e u i (dirI r j)) (fun j=>D6RankTwo538.ev e u i (oldCI j (18+c)))=
    VC (List.range 24) (dir e u i r) (oldC e u i) (18+c):=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact eval_dir e u i r j
   · intro j hj;rfl
 rw [E]
 by_cases h:r=c <;> simp [h,dI,d0,e.zero]
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<4)(hc:c<4):
 dot (List.range 4) (C e u i r) (fun j=>B e u i j c)=e.f DB*δ r c:=by
 have H:=congrArg (D6RankTwo538.ev e u i) (small_left_exact ⟨r,hr⟩ ⟨c,hc⟩)
 rw [ev_dot e u i hu hi,ev_scalar] at H
 change dot (List.range 4) (C e u i r) (fun j=>B e u i j c)=e.f (if (⟨r,hr⟩:Fin 4)=⟨c,hc⟩ then DB else 0) at H
 rw [H]
 unfold δ
 by_cases h:r=c
 · subst c;simp;grind
 · have Hn:(⟨r,hr⟩:Fin 4)≠⟨c,hc⟩:=by intro hh;exact h (congrArg Fin.val hh)
   simp [h,Hn,e.zero];grind
#print axioms B_exact
#print axioms small_left_exact
#print axioms small_right_exact
#print axioms B_eval
#print axioms small_left
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<4)(hc:c<4):
 dot (List.range 4) (B e u i r) (fun j=>C e u i j c)=e.f DB*δ r c:=by
 have H:=congrArg (D6RankTwo538.ev e u i) (small_right_exact ⟨r,hr⟩ ⟨c,hc⟩)
 rw [ev_dot e u i hu hi,ev_scalar] at H
 change dot (List.range 4) (B e u i r) (fun j=>C e u i j c)=e.f (if (⟨r,hr⟩:Fin 4)=⟨c,hc⟩ then DB else 0) at H
 rw [H]
 unfold δ
 by_cases h:r=c
 · subst c;simp;grind
 · have Hn:(⟨r,hr⟩:Fin 4)≠⟨c,hc⟩:=by intro hh;exact h (congrArg Fin.val hh)
   simp [h,Hn,e.zero];grind
#print axioms small_right
end D6Short547Small

