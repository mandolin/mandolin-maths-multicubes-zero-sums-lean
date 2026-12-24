import D6RankTwoCore
import D6Direct536FieldReference
import D6Direct538Source
namespace D6RankTwo538
open D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def perm (r:Nat):Nat:=if r<10 then r else if r=10 then 11 else if r=11 then 12 else if r=12 then 10 else if r=13 then 26 else if r<27 then r-1 else r
theorem perm_lt (r:Nat)(hr:r<27):perm r<27:=by unfold perm;split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
def invperm (r:Nat):Nat:=if r<10 then r else if r=10 then 12 else if r=11 then 10 else if r=12 then 11 else if r=26 then 13 else if r<27 then r+1 else r
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem perm_inv_fin (r:Fin 27):invperm (perm r.val)=r.val:=by revert r;decide +kernel
theorem perm_left_inv (r:Nat):invperm (perm r)=r:=by
 by_cases h:r<27
 · exact perm_inv_fin ⟨r,h⟩
 · have E:perm r=r:=by simp [perm,h,show ¬r<10 by omega,show r≠10 by omega,show r≠11 by omega,show r≠12 by omega,show r≠13 by omega]
   rw [E]
   simp [invperm,h,show ¬r<10 by omega,show r≠10 by omega,show r≠11 by omega,show r≠12 by omega,show r≠26 by omega]
theorem perm_eq (r c:Nat):(perm r=perm c) ↔ r=c:=by
 constructor
 · intro h
   have H:=congrArg invperm h
   rw [perm_left_inv,perm_left_inv] at H
   exact H
 · intro h;rw [h]
theorem perm_range : ((List.range 27).map perm).Perm (List.range 27):=by decide +kernel
variable {K:Type}[Lean.Grind.CommRing K]
theorem sum_perm {xs ys:List Nat}(h:xs.Perm ys)(f:Nat→K):
 sumR (xs.map f)=sumR (ys.map f):=by
 induction h with
 | nil=>rfl
 | cons x h ih=>simp only [List.map_cons,sumR,ih]
 | swap x y l=>simp only [List.map_cons,sumR];grind
 | trans h1 h2 ih1 ih2=>exact ih1.trans ih2
def ev (e:Emb Int K)(u i:K)(x:Six Int):K:=eval6 u i (map6 e x)
def oldA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct536IntegralPivotData.A (perm r) c)
def oldC (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct536IntegralPivotData.C r (perm c))
def newA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct538Data.rowAt r c)
def v (e:Emb Int K)(u i:K)(c:Nat):K:=newA e u i 12 c-oldA e u i 12 c
def w (e:Emb Int K)(u i:K)(c:Nat):K:=newA e u i 13 c-oldA e u i 13 c
theorem rows_same536 (r:Nat)(hr:r<27)(h:r≠12∧r≠13):
 (D6Direct538Data.rows[r]?.getD [])=(D6Direct536Data.rows[perm r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
theorem same_row (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<27)(h:r≠12∧r≠13):newA e u i r c=oldA e u i r c:=by
 have H:=rows_same536 r hr h
 unfold newA oldA
 rw [D6Direct536IntegralPivotData.A_eq _ _ (perm_lt r hr)]
 unfold D6Direct538Data.rowAt D6Direct536Data.rowAt
 rw [H]
theorem actual_update (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<27):
 newA e u i r c=update (oldA e u i) 12 13 (v e u i) (w e u i) r c:=by
 unfold update δ v w
 by_cases h11:r=12
 · subst r;simp;grind
 · by_cases h12:r=13
   · subst r;simp;grind
   · rw [same_row e u i r c hr ⟨h11,h12⟩]
     simp [h11,h12];grind
theorem old_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 27)(hc:c∈List.range 27):
 dot (List.range 27) (oldA e u i r) (fun j=>oldC e u i j c)=e.f D6Direct536IntegralPivotData.D*δ r c:=by
 have H:=D6Direct536OriginalDense.dense_right e u i hu hi (perm r) (perm c) (perm_lt r (List.mem_range.mp hr)) (perm_lt c (List.mem_range.mp hc))
 unfold dot oldA oldC ev δ
 simp only [D6Direct536IntegralPivotData.oneScale,e.one,Lean.Grind.Semiring.mul_one] at H
 rw [H]
 by_cases h:r=c
 · subst c;simp;grind
 · have Hn:perm r≠perm c:=by intro hh;exact h ((perm_eq r c).mp hh)
   simp [h,Hn];grind
theorem old_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 27)(hc:c∈List.range 27):
 dot (List.range 27) (oldC e u i r) (fun j=>oldA e u i j c)=e.f D6Direct536IntegralPivotData.D*δ r c:=by
 let f:=fun j=>ev e u i (D6Direct536IntegralPivotData.C r j)*ev e u i (D6Direct536IntegralPivotData.A j c)
 have E:dot (List.range 27) (oldC e u i r) (fun j=>oldA e u i j c)=sumR (((List.range 27).map perm).map f):=by
   unfold dot oldC oldA
   rw [List.map_map]
   rfl
 rw [E,sum_perm perm_range f]
 have H:=D6Direct536OriginalDense.dense_left e u i hu hi r c (List.mem_range.mp hr) (List.mem_range.mp hc)
 simp only [D6Direct536IntegralPivotData.oneScale,e.one,Lean.Grind.Semiring.mul_one] at H
 unfold f ev δ
 rw [H]
 by_cases h:r=c <;> simp [h] <;> grind
def det (e:Emb Int K)(u i:K):K:=
 det2 (b11 (List.range 27) (e.f D6Direct536IntegralPivotData.D) (oldC e u i) 12 (v e u i))
      (b12 (List.range 27) (oldC e u i) 13 (v e u i))
      (b21 (List.range 27) (oldC e u i) 12 (w e u i))
      (b22 (List.range 27) (e.f D6Direct536IntegralPivotData.D) (oldC e u i) 13 (w e u i))
def updC (e:Emb Int K)(u i:K)(r c:Nat):K:=
 updateInverse (List.range 27) (oldC e u i) 12 13 (v e u i) (w e u i) (e.f D6Direct536IntegralPivotData.D) r c
theorem actual_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<27)(hc:c<27):
 dot (List.range 27) (updC e u i r) (fun j=>newA e u i j c)
 = (e.f D6Direct536IntegralPivotData.D*det e u i)*δ r c:=by
 have H:=inverse_left (List.range 27) List.nodup_range (oldA e u i) (oldC e u i) (e.f D6Direct536IntegralPivotData.D) (fun a ha b hb=>old_left e u i hu hi a b ha hb) 12 13 (by decide) (by decide) (v e u i) (w e u i) r c (List.mem_range.mpr hr) (List.mem_range.mpr hc)
 unfold updC det
 rw [←H]
 apply dot_congr _ _ _ _ _
 · intro j hj;rfl
 · intro j hj;exact actual_update e u i j c (List.mem_range.mp hj)
theorem actual_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<27)(hc:c<27):
 dot (List.range 27) (newA e u i r) (fun j=>updC e u i j c)
 = (e.f D6Direct536IntegralPivotData.D*det e u i)*δ r c:=by
 have H:=inverse_right (List.range 27) (oldA e u i) (oldC e u i) (e.f D6Direct536IntegralPivotData.D) (fun a ha b hb=>old_right e u i hu hi a b ha hb) 12 13 (by decide) (by decide) (by decide) (v e u i) (w e u i) r c (List.mem_range.mpr hr) (List.mem_range.mpr hc)
 unfold updC det
 rw [←H]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact actual_update e u i r j hr
 · intro j hj;rfl
#print axioms perm_left_inv
#print axioms rows_same536
#print axioms perm_range
#print axioms sum_perm
#print axioms actual_update
#print axioms old_right
#print axioms old_left
#print axioms actual_left
#print axioms actual_right
end D6RankTwo538
