import D6RankFourCore
import D6Direct550SourceAll
import D6Direct529OriginalDense
import D6RankTwo537
namespace D6Short550Anchor
open D6RankTwoCore D6RankFourCore D6Direct550Source D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def ev (e:Emb Int K)(u i:K)(x:Six Int):K:=eval6 u i (map6 e x)
def oldA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct529IntegralPivotData.A (perm r) c)
def oldC (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct529IntegralPivotData.C r (perm c))
def newA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct550Data.rowAt r c)
def v (e:Emb Int K)(u i:K)(c:Nat):K:=newA e u i 18 c-oldA e u i 18 c
def w (e:Emb Int K)(u i:K)(c:Nat):K:=newA e u i 19 c-oldA e u i 19 c
def x (e:Emb Int K)(u i:K)(c:Nat):K:=newA e u i 20 c-oldA e u i 20 c
def y (e:Emb Int K)(u i:K)(c:Nat):K:=newA e u i 21 c-oldA e u i 21 c
theorem same_row (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<24)(h:r<18∨22≤r):newA e u i r c=oldA e u i r c:=by
 have H:=rows_old r hr h
 unfold newA oldA
 rw [D6Direct529IntegralPivotData.A_eq _ _ (perm_lt r hr)]
 unfold D6Direct550Data.rowAt D6Direct529Data.rowAt
 rw [H]
theorem actual_update (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<24):
 newA e u i r c=updateFour (oldA e u i) 18 19 20 21 (v e u i) (w e u i) (x e u i) (y e u i) r c:=by
 unfold updateFour update δ v w x y
 by_cases h13:r=18
 · subst r;simp;grind
 · by_cases h14:r=20
   · subst r;simp;grind
   · by_cases h15:r=19
     · subst r;simp;grind
     · by_cases h16:r=21
       · subst r;simp;grind
       · have H:=same_row e u i r c hr (by omega)
         rw [H]
         simp [h13,h14,h15,h16];grind
theorem old_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 24)(hc:c∈List.range 24):
 dot (List.range 24) (oldA e u i r) (fun j=>oldC e u i j c)=e.f D6Direct529IntegralPivotData.D*δ r c:=by
 have H:=D6Direct529OriginalDense.dense_right e u i hu hi (perm r) (perm c) (perm_lt r (List.mem_range.mp hr)) (perm_lt c (List.mem_range.mp hc))
 unfold dot oldA oldC ev δ
 simp only [D6Direct529IntegralPivotData.oneScale,e.one,Lean.Grind.Semiring.mul_one] at H
 rw [H]
 by_cases h:r=c
 · subst c;simp;grind
 · have Hn:perm r≠perm c:=by intro hh;exact h ((perm_eq r c).mp hh)
   simp [h,Hn];grind
theorem old_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 24)(hc:c∈List.range 24):
 dot (List.range 24) (oldC e u i r) (fun j=>oldA e u i j c)=e.f D6Direct529IntegralPivotData.D*δ r c:=by
 let f:=fun j=>ev e u i (D6Direct529IntegralPivotData.C r j)*ev e u i (D6Direct529IntegralPivotData.A j c)
 have E:dot (List.range 24) (oldC e u i r) (fun j=>oldA e u i j c)=sumR (((List.range 24).map perm).map f):=by
   unfold dot oldC oldA
   rw [List.map_map]
   rfl
 rw [E,D6RankTwo537.sum_perm perm_range f]
 have H:=D6Direct529OriginalDense.dense_left e u i hu hi r c (List.mem_range.mp hr) (List.mem_range.mp hc)
 simp only [D6Direct529IntegralPivotData.oneScale,e.one,Lean.Grind.Semiring.mul_one] at H
 unfold f ev δ
 rw [H]
 by_cases h:r=c <;> simp [h] <;> grind
def d0 (e:Emb Int K):K:=e.f D6Direct529IntegralPivotData.D
#print axioms actual_update
#print axioms old_left
#print axioms old_right
end D6Short550Anchor
