import RR1296D4B2ActualNeutralWitness
import D6PhysicalTag1FourU
namespace RR1296D4B2ActualSupportNeutralPatch
open D6FormalActualPorts D6LiteralAdjMV RR1296D4B2ActualNeutralWitness

def patchSupport (raw:Fin 364→ℤ)(a b:Fin 4→ℤ)(k:Fin 364):ℤ:=
 if k=207 then a 0 else if k=208 then b 0 else
 if k=209 then a 1 else if k=210 then b 1 else
 if k=211 then a 2 else if k=212 then b 2 else
 if k=213 then a 3 else if k=214 then b 3 else raw k
lemma patch_low (raw:Fin 364→ℤ)(a b:Fin 4→ℤ)(k:Fin 364)(h:k.val<207):patchSupport raw a b k=raw k:=by
 unfold patchSupport
 split_ifs <;> first | rfl | subst k;omega
lemma patch_read (raw:Fin 364→ℤ)(a b:Fin 4→ℤ)(j:Fin 4):
 patchSupport raw a b (supportRead j)=a j ∧ patchSupport raw a b (supportReadNext j)=b j:=by
 fin_cases j <;> simp [patchSupport,supportRead,supportReadNext]
lemma physical_support_neutral_four (raw:Fin 364→ℤ)(q:ℕ)[Fact q.Prime]
 (s:Fin 4→Port (Fin 364) ℤ)(hs:∀j,((s j).num:ZMod q)≠0):
 ∃w:Fin 364→ℤ,(∀k,k.val<207→w k=raw k) ∧
 ∀j:Fin 4,w (supportRead j)*(s j).num+w (supportReadNext j)*(q:ℤ)=1:=by
 classical
 have H (j:Fin 4):( (s j).num:ZMod q)≠0:=by
  exact hs j
 choose a b H using fun j=>neutral_inverse q (s j).num (H j)
 let w:=patchSupport raw a b
 refine ⟨w,fun k h=>patch_low raw a b k h,?_⟩
 intro j
 obtain ⟨h1,h2⟩:=patch_read raw a b j
 change patchSupport raw a b (supportRead j)*(s j).num+patchSupport raw a b (supportReadNext j)*(q:ℤ)=1
 rw [h1,h2];exact H j
#print axioms physical_support_neutral_four
end RR1296D4B2ActualSupportNeutralPatch

