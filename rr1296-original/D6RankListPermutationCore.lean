import D6RankListInverseCore
import D6RankTwo537
namespace D6RankListPermutationCore
open D6RankTwoCore D6DirectListSum RR1296D3DenseCancellation
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def rowPerm (P:Nat→Nat)(A:Nat→Nat→K)(r c:Nat):K:=A (P r) c
def colPerm (P:Nat→Nat)(C:Nat→Nat→K)(r c:Nat):K:=C r (P c)
theorem perm_mem (js:List Nat)(P:Nat→Nat)(hp:(js.map P).Perm js)(r:Nat)(hr:r∈js):P r∈js:=
 hp.mem_iff.mp (List.mem_map.mpr ⟨r,hr,rfl⟩)
theorem perm_right (js:List Nat)(P:Nat→Nat)(hp:(js.map P).Perm js)(hinj:∀r c,P r=P c→r=c)
 (A C:Nat→Nat→K)(d:K)(hAC:∀r∈js,∀c∈js,dot js (A r) (fun j=>C j c)=d*δ r c)
 (r c:Nat)(hr:r∈js)(hc:c∈js):
 dot js (rowPerm P A r) (fun j=>colPerm P C j c)=d*δ r c:=by
 unfold rowPerm colPerm
 rw [hAC (P r) (perm_mem js P hp r hr) (P c) (perm_mem js P hp c hc)]
 unfold δ
 by_cases h:r=c
 · subst c;simp
 · have H:P r≠P c:=by intro h';exact h (hinj r c h')
   simp [h,H]
theorem perm_left (js:List Nat)(P:Nat→Nat)(hp:(js.map P).Perm js)
 (A C:Nat→Nat→K)(d:K)(hCA:∀r∈js,∀c∈js,dot js (C r) (fun j=>A j c)=d*δ r c)
 (r c:Nat)(hr:r∈js)(hc:c∈js):
 dot js (colPerm P C r) (fun j=>rowPerm P A j c)=d*δ r c:=by
 let f:=fun j=>C r j*A j c
 have E:dot js (colPerm P C r) (fun j=>rowPerm P A j c)=sumR ((js.map P).map f):=by
   unfold dot rowPerm colPerm
   rw [List.map_map];rfl
 rw [E,D6RankTwo537.sum_perm hp f]
 exact hCA r hr c hc
def moveEarlier (p q r:Nat):Nat:=if r<p then r else if r=p then q else if r≤q then r-1 else r
def inverseMove (p q r:Nat):Nat:=if r<p then r else if r=q then p else if r<q then r+1 else r
theorem inverse_move (p q r:Nat)(h:p≤q):inverseMove p q (moveEarlier p q r)=r:=by
 unfold moveEarlier inverseMove
 split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem move_injective (p q r c:Nat)(h:p≤q)(H:moveEarlier p q r=moveEarlier p q c):r=c:=by
 have Q:=congrArg (inverseMove p q) H
 rw [inverse_move p q r h,inverse_move p q c h] at Q;exact Q
theorem move_bound (p q r n:Nat)(hp:p≤q)(hq:q<n)(hr:r<n):moveEarlier p q r<n:=by
 unfold moveEarlier
 split <;> (try split) <;> (try split) <;> omega
theorem actual544_perm:((List.range 21).map (moveEarlier 9 20)).Perm (List.range 21):=by decide +kernel
theorem actual544_values:(List.range 21).map (moveEarlier 9 20)=[0,1,2,3,4,5,6,7,8,20,9,10,11,12,13,14,15,16,17,18,19]:=by decide +kernel
#print axioms perm_right
#print axioms perm_left
#print axioms inverse_move
#print axioms move_injective
#print axioms move_bound
#print axioms actual544_perm
#print axioms actual544_values
end D6RankListPermutationCore