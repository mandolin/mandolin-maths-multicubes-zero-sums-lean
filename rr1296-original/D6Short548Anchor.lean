import D6Direct548Source
import D6Short547Cache23
import D6Short547Normalized
namespace D6Short548Anchor
open D6Direct548Source D6RankListShortCore D6RankListPermutationCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def S:List Nat:=[10]
variable {K:Type}[Lean.Grind.CommRing K]
def ev (e:Emb Int K)(u i:K)(x:Six Int):K:=eval6 u i (map6 e x)
def oldA (e:Emb Int K)(u i:K):Nat→Nat→K:=rowPerm perm (D6Short547Anchor.newA e u i)
def oldC (e:Emb Int K)(u i:K):Nat→Nat→K:=colPerm perm (D6Short547Reusable.reusableC e u i)
def d0 (e:Emb Int K)(u i:K):K:=D6Short547Reusable.reusableD e
def newA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct548Data.rowAt r c)
def V (e:Emb Int K)(u i:K)(_ c:Nat):K:=newA e u i 10 c-oldA e u i 10 c
theorem same_row (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<24)(hc:c<48)(h:r≠10):newA e u i r c=oldA e u i r c:=by
 unfold newA oldA rowPerm D6Short547Anchor.newA ev D6Short547Anchor.ev
 rw [D6Direct548Source.rowAt_source r c hr hc,D6Direct547SourceAll.rowAt_source (perm r) c (perm_lt r hr) hc,sourceRow_old r c hr h]
theorem actual_update (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<24)(hc:c<48):
 newA e u i r c=updateList (oldA e u i) S (V e u i) r c:=by
 unfold updateList S V
 simp only [List.map_cons,List.map_nil,D6DirectListSum.sumR]
 unfold δ
 by_cases h:r=10
 · subst r;simp;grind
 · rw [same_row e u i r c hr hc h]
   simp [h];grind
theorem old_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 24)(hc:c∈List.range 24):
 dot (List.range 24) (oldA e u i r) (fun j=>oldC e u i j c)=d0 e u i*δ r c:=by
 exact perm_right (List.range 24) perm perm_range perm_inj (D6Short547Anchor.newA e u i) (D6Short547Reusable.reusableC e u i) (d0 e u i)
   (fun a ha b hb=>D6Short547Reusable.reusable_right e u i hu hi a b (List.mem_range.mp ha) (List.mem_range.mp hb)) r c hr hc
theorem old_left {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 24)(hc:c∈List.range 24):
 dot (List.range 24) (oldC e u i r) (fun j=>oldA e u i j c)=d0 e u i*δ r c:=by
 exact perm_left (List.range 24) perm perm_range (D6Short547Anchor.newA e u i) (D6Short547Reusable.reusableC e u i) (d0 e u i)
   (fun a ha b hb=>D6Short547Reusable.reusable_left e u i hu hi a b (List.mem_range.mp ha) (List.mem_range.mp hb)) r c hr hc
#print axioms same_row
#print axioms actual_update
#print axioms old_right
#print axioms old_left
end D6Short548Anchor

