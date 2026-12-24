import RR1296D4B2ActualNeutralWitness
import D6ActualTag1D0E
namespace RR1296D4B2ActualLateInversePatch
open D6FormalActualPorts D6PhysicalActualELiteral RR1296D4B2ActualNeutralWitness
abbrev PT:=Port (Fin 364) ℤ
lemma inverse_pair_patch (raw:Fin 364→ℤ)(r:ℕ)(hr:r+1<364)(q:ℕ)[Fact q.Prime](x:PT)(hx:(x.num:ZMod q)≠0):
 ∃w:Fin 364→ℤ,(∀k,k.val<r→w k=raw k) ∧ w ⟨r,by omega⟩*x.num+w ⟨r+1,hr⟩*(q:ℤ)=1:=by
 obtain ⟨a,b,hab⟩:=neutral_inverse q x.num hx
 let w:Fin 364→ℤ:=fun k=>if k.val=r then a else if k.val=r+1 then b else raw k
 refine ⟨w,?_,?_⟩
 · intro k hk;simp [w,show k.val≠r by omega,show k.val≠r+1 by omega]
 · simpa [w,show r+1≠r by omega] using hab
lemma actual215_inverse_patch (raw:Fin 364→ℤ)(q:ℕ)[Fact q.Prime](G:Fin 10→PT)(hx:((lead215 G).num:ZMod q)≠0):
 ∃w:Fin 364→ℤ,(∀k,k.val<215→w k=raw k) ∧ w 215*(lead215 G).num+w 216*(q:ℤ)=1:=
 inverse_pair_patch raw 215 (by decide) q (lead215 G) hx
lemma actual228_inverse_patch (raw:Fin 364→ℤ)(q:ℕ)[Fact q.Prime](x:PT)(hx:(x.num:ZMod q)≠0):
 ∃w:Fin 364→ℤ,(∀k,k.val<228→w k=raw k) ∧ w 228*x.num+w 229*(q:ℤ)=1:=
 inverse_pair_patch raw 228 (by decide) q x hx
#print axioms actual215_inverse_patch
#print axioms actual228_inverse_patch
end RR1296D4B2ActualLateInversePatch
