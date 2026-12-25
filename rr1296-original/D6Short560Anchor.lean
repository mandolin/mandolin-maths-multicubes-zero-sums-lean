import D6Direct560Source
import D6Short557Anchor
import D6Direct558OriginalDense
namespace D6Short560Anchor
open D6Direct560Source D6RankListShortCore D6RankListPermutationCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6Direct558IntegralPivotData
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def S:List Nat:=[9,10]
variable {K:Type}[Lean.Grind.CommRing K]
def ev (e:Emb Int K)(u i:K)(x:Six Int):K:=eval6 u i (map6 e x)
def oldA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct558IntegralPivotData.A (perm r) c)
def oldC (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct558IntegralPivotData.C r (perm c))
def d0 (e:Emb Int K)(u i:K):K:=e.f D6Direct558IntegralPivotData.D
def newA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct560Data.rowAt r (swapC c))
def V (e:Emb Int K)(u i:K)(p c:Nat):K:=newA e u i p c-oldA e u i p c
theorem same_row (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<27)(hc:c<51)(h:r≠9∧r≠10):newA e u i r c=oldA e u i r c:=by
 unfold newA oldA ev
 rw [D6Direct558IntegralPivotData.A_eq _ _ (perm_lt r hr)]
 rw [D6Direct560Source.rowAt_source r (swapC c) hr (swap_lt c hc),
   D6Direct558OriginalDense.rowAt_source (perm r) (swapC c) (perm_lt r hr) (swap_lt c hc),
   sourceRow_old r (swapC c) hr (by omega)]
theorem actual_update (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<27)(hc:c<51):
 newA e u i r c=updateList (oldA e u i) S (V e u i) r c:=by
 unfold updateList S V
 simp only [List.map_cons,List.map_nil,D6DirectListSum.sumR]
 unfold δ
 by_cases h:r=9
 · subst r;simp;grind
 · by_cases h2:r=10
   · subst r;simp;grind
   · rw [same_row e u i r c hr hc ⟨h,h2⟩]
     simp [h,h2];grind
theorem old_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 27)(hc:c∈List.range 27):
 dot (List.range 27) (oldA e u i r) (fun j=>oldC e u i j c)=d0 e u i*δ r c:=by
 have H:=D6Direct558OriginalDense.dense_right e u i hu hi (perm r) (perm c) (perm_lt r (List.mem_range.mp hr)) (perm_lt c (List.mem_range.mp hc))
 unfold dot oldA oldC ev δ d0
 simp only [D6Direct558IntegralPivotData.oneScale,e.one,Lean.Grind.Semiring.mul_one] at H
 rw [H]
 by_cases h:r=c
 · subst c;simp;grind
 · have Hn:perm r≠perm c:=by intro hh;exact h (perm_inj r c hh)
   simp [h,Hn];grind
theorem old_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 27)(hc:c∈List.range 27):
 dot (List.range 27) (oldC e u i r) (fun j=>oldA e u i j c)=d0 e u i*δ r c:=by
 let f:=fun j=>ev e u i (D6Direct558IntegralPivotData.C r j)*ev e u i (D6Direct558IntegralPivotData.A j c)
 have E:dot (List.range 27) (oldC e u i r) (fun j=>oldA e u i j c)=D6DirectListSum.sumR (((List.range 27).map perm).map f):=by
   unfold dot oldC oldA
   rw [List.map_map]
   rfl
 rw [E,D6RankTwo537.sum_perm perm_range f]
 have H:=D6Direct558OriginalDense.dense_left e u i hu hi r c (List.mem_range.mp hr) (List.mem_range.mp hc)
 simp only [D6Direct558IntegralPivotData.oneScale,e.one,Lean.Grind.Semiring.mul_one] at H
 unfold f ev δ d0
 rw [H]
 by_cases h:r=c <;> simp [h] <;> grind
#print axioms same_row
#print axioms actual_update
#print axioms old_left
#print axioms old_right
end D6Short560Anchor