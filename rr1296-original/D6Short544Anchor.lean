import D6Direct544Source
import D6Short543Cache20
import D6Short543Normalized
namespace D6Short544Anchor
open D6Direct544Source D6RankListShortCore D6RankListPermutationCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def S:List Nat:=[9]
variable {K:Type}[Lean.Grind.CommRing K]
def ev (e:Emb Int K)(u i:K)(x:Six Int):K:=eval6 u i (map6 e x)
def oldA (e:Emb Int K)(u i:K):Nat→Nat→K:=rowPerm perm (D6Short543Anchor.newA e u i)
def oldC (e:Emb Int K)(u i:K):Nat→Nat→K:=colPerm perm (D6Short543Reusable.reusableC e u i)
def d0 (e:Emb Int K):K:=D6Short543Reusable.reusableD e
def newA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct544Data.rowAt r c)
def V (e:Emb Int K)(u i:K)(_ c:Nat):K:=newA e u i 9 c-oldA e u i 9 c
theorem same_row (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<21)(h:r≠9):newA e u i r c=oldA e u i r c:=by
 unfold newA oldA rowPerm D6Short543Anchor.newA ev D6Short543Anchor.ev D6Direct544Data.rowAt D6Direct543Data.rowAt
 rw [rows_old r hr h]
theorem actual_update (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<21):
 newA e u i r c=updateList (oldA e u i) S (V e u i) r c:=by
 unfold updateList S V
 simp only [List.map_cons,List.map_nil,D6DirectListSum.sumR]
 unfold δ
 by_cases h:r=9
 · subst r;simp;grind
 · rw [same_row e u i r c hr h]
   simp [h];grind
theorem old_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 21)(hc:c∈List.range 21):
 dot (List.range 21) (oldA e u i r) (fun j=>oldC e u i j c)=d0 e*δ r c:=by
 exact perm_right (List.range 21) perm perm_range perm_inj (D6Short543Anchor.newA e u i) (D6Short543Reusable.reusableC e u i) (d0 e)
   (fun a ha b hb=>D6Short543Reusable.reusable_right e u i hu hi a b (List.mem_range.mp ha) (List.mem_range.mp hb)) r c hr hc
theorem old_left {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 21)(hc:c∈List.range 21):
 dot (List.range 21) (oldC e u i r) (fun j=>oldA e u i j c)=d0 e*δ r c:=by
 exact perm_left (List.range 21) perm perm_range (D6Short543Anchor.newA e u i) (D6Short543Reusable.reusableC e u i) (d0 e)
   (fun a ha b hb=>D6Short543Reusable.reusable_left e u i hu hi a b (List.mem_range.mp ha) (List.mem_range.mp hb)) r c hr hc
#print axioms same_row
#print axioms actual_update
#print axioms old_right
#print axioms old_left
end D6Short544Anchor
