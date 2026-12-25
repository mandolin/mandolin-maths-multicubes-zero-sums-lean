import D6Direct546Source
import D6Short543Cache20
import D6Short543Cache19
import D6Short543Normalized
namespace D6Short546Anchor
open D6Direct546Source D6RankListShortCore D6RankListPermutationCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def S:List Nat:=[11,12]
variable {K:Type}[Lean.Grind.CommRing K]
def ev (e:Emb Int K)(u i:K)(x:Six Int):K:=eval6 u i (map6 e x)
def oldA (e:Emb Int K)(u i:K):Nat→Nat→K:=rowPerm perm (D6Short543Anchor.newA e u i)
def oldC (e:Emb Int K)(u i:K):Nat→Nat→K:=colPerm perm (D6Short543Reusable.reusableC e u i)
def d0 (e:Emb Int K)(u i:K):K:=D6Short543Reusable.reusableD e
def newA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct546Data.rowAt r c)
def V (e:Emb Int K)(u i:K)(p c:Nat):K:=newA e u i p c-oldA e u i p c
theorem same_row (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<21)(hc:c<45)(h:r≠11∧r≠12):newA e u i r c=oldA e u i r c:=by
 unfold newA oldA rowPerm D6Short543Anchor.newA ev D6Short543Anchor.ev
 rw [D6Direct546Source.rowAt_source r c hr hc,D6Direct543Source.rowAt_source (perm r) c (perm_lt r hr) hc,sourceRow_old r c hr h]
theorem actual_update (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<21)(hc:c<45):
 newA e u i r c=updateList (oldA e u i) S (V e u i) r c:=by
 unfold updateList S V
 simp only [List.map_cons,List.map_nil,D6DirectListSum.sumR]
 unfold δ
 by_cases h:r=11
 · subst r;simp;grind
 · by_cases h2:r=12
   · subst r;simp;grind
   · rw [same_row e u i r c hr hc ⟨h,h2⟩]
     simp [h,h2];grind
theorem old_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 21)(hc:c∈List.range 21):
 dot (List.range 21) (oldA e u i r) (fun j=>oldC e u i j c)=d0 e u i*δ r c:=by
 unfold oldA oldC rowPerm colPerm
 rw [D6Short543Reusable.reusable_right e u i hu hi _ _ (perm_lt r (List.mem_range.mp hr)) (perm_lt c (List.mem_range.mp hc))]
 unfold δ d0
 by_cases h:r=c
 · subst c;simp
 · have H:perm r≠perm c:=by intro h2;exact h (perm_inj r c (List.mem_range.mp hr) (List.mem_range.mp hc) h2)
   simp [h,H]
theorem old_left {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 21)(hc:c∈List.range 21):
 dot (List.range 21) (oldC e u i r) (fun j=>oldA e u i j c)=d0 e u i*δ r c:=by
 exact perm_left (List.range 21) perm perm_range (D6Short543Anchor.newA e u i) (D6Short543Reusable.reusableC e u i) (d0 e u i)
   (fun a ha b hb=>D6Short543Reusable.reusable_left e u i hu hi a b (List.mem_range.mp ha) (List.mem_range.mp hb)) r c hr hc
#print axioms same_row
#print axioms actual_update
#print axioms old_right
#print axioms old_left
end D6Short546Anchor

