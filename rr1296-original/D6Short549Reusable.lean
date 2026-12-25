import D6RankListInverseCore
import D6Short549Normalized
namespace D6Short549Reusable
open D6Short549Anchor D6Short549Small D6Short549Cancel D6RankListShortCore D6RankListInverseCore D6RankFourCore D6RankTwoCore D6RankTwoKernelCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (ev_dot ev_scalar)
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
def S:List Nat:=[17,18,19,20]
theorem Srange:S=(List.range 4).map (fun p=>17+p):=by decide
theorem Snodup:S.Nodup:=by decide
theorem S_bounds (p:Nat)(hp:p∈S):17≤p∧p<21:=by
 simp [S] at hp
 omega
theorem S_sub (p:Nat)(hp:p∈S):p-17<4:=by have H:=S_bounds p hp;omega
variable {K:Type}[Lean.Grind.CommRing K]
def VS (e:Emb Int K)(u i:K)(p j:Nat):K:=dir e u i (p-17) j
def CS (e:Emb Int K)(u i:K)(p q:Nat):K:=C e u i (p-17) (q-17)
def BS (e:Emb Int K)(u i:K)(p q:Nat):K:=smallB (List.range 21) (oldC e u i) (VS e u i) (d0 e) p q
theorem actual_updateList (e:Emb Int K)(u i:K)(r j:Nat)(hr:r<21):
 newA e u i r j=updateList (oldA e u i) S (VS e u i) r j:=by
 rw [actual_update e u i r j hr]
 unfold updateFour update updateList S VS dir
 simp only [List.map_cons,List.map_nil,sumR]
 grind
theorem BS_eq (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p q:Nat)(hp:p∈S)(hq:q∈S):
 BS e u i p q=B e u i (p-17) (q-17):=by
 rw [B_eval e u i hu hi _ _ (S_sub p hp) (S_sub q hq)]
 have Hq:=S_bounds q hq
 have Hp:=S_bounds p hp
 have Q:q=17+(q-17):=by omega
 have H:p-17=q-17↔p=q:=by omega
 unfold BS smallB VS δ
 rw [←Q]
 by_cases h:p=q
 · subst q;simp;grind
 · have Hn:p-17≠q-17:=by omega
   simp [h,Hn];grind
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
theorem SB_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (BS e u i r) (fun j=>CS e u i j c)=e.f DB*δ r c:=by
 have E:dot S (BS e u i r) (fun j=>CS e u i j c)=
   dot (List.range 4) (B e u i (r-17)) (fun j=>C e u i j (c-17)):=by
   unfold dot
   rw [Srange,List.map_map]
   apply sumR_congr
   intro j hj
   have H:17+j∈S:=by
     rw [Srange]
     exact List.mem_map.mpr ⟨j,hj,rfl⟩
   dsimp [Function.comp_def]
   rw [BS_eq e u i hu hi r (17+j) hr H]
   unfold CS
   rw [show 17+j-17=j by omega]
 rw [E,small_right e u i hu hi _ _ (S_sub r hr) (S_sub c hc)]
 unfold δ
 have Hr:=S_bounds r hr
 have Hc:=S_bounds c hc
 by_cases h:r=c
 · subst c;simp
 · have Hn:r-17≠c-17:=by omega
   simp [h,Hn]
def reusableC (e:Emb Int K)(u i:K)(r c:Nat):K:=
 newInv (List.range 21) S (oldC e u i) (VS e u i) (CS e u i) (e.f DB) r c
def reusableD (e:Emb Int K):K:=d0 e*e.f DB
theorem reusable_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<21)(hc:c<21):
 dot (List.range 21) (newA e u i r) (fun j=>reusableC e u i j c)=reusableD e*δ r c:=by
 have H:=newInv_right (List.range 21) S Snodup (oldA e u i) (oldC e u i) (VS e u i) (CS e u i) (d0 e) (e.f DB)
   (by intro p hp;have H:=S_bounds p hp;exact List.mem_range.mpr (by omega))
   (fun r hr c hc=>old_right e u i hu hi r c hr hc) (fun r hr c hc=>SB_right e u i hu hi r c hr hc)
   r c (List.mem_range.mpr hr) (List.mem_range.mpr hc)
 unfold reusableC reusableD
 rw [←H]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact actual_updateList e u i r j hr
 · intro j hj;rfl
theorem reusable_left {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<21)(hc:c<21):
 dot (List.range 21) (reusableC e u i r) (fun j=>newA e u i j c)=reusableD e*δ r c:=by
 apply inverse_left_of_unique (List.range 21) List.nodup_range (newA e u i) (reusableC e u i) (reusableD e)
   (fun a ha b hb=>reusable_right e u i hu hi a b (List.mem_range.mp ha) (List.mem_range.mp hb))
 · intro Z h a ha;exact actual_new_cancel e u i hu hi Z h a (List.mem_range.mp ha)
 · exact List.mem_range.mpr hr
 · exact List.mem_range.mpr hc
#print axioms actual_updateList
#print axioms BS_eq
#print axioms small_right
#print axioms SB_right
#print axioms reusable_right
#print axioms reusable_left
end D6Short549Reusable
