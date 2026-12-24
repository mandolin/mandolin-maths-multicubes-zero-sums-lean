import D6SourceMultiCommonUpperLate
import D6SourceRootRelabel
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceRootRelabel Polynomial D6FormalActualPorts
variable {A K:Type*}[CommRing A][Field K][CharZero K]
noncomputable section
abbrev MultiBank (m:Nat):= (Fin m×Fin 364) ⊕ Fin m
def localBankIn {m:Nat}(i:Fin m):Fin 364↪MultiBank m:=
 ⟨fun j=>Sum.inl (i,j),by intro a b h;exact congrArg Prod.snd (Sum.inl.inj h)⟩
def multiBank {m:Nat}(d:Fin m→Fin 364→A)(u:Fin m→A):MultiBank m→A:=
 Sum.elim (fun p=>d p.1 p.2) u
theorem multiBank_local {m:Nat}(d:Fin m→Fin 364→A)(u:Fin m→A)(i:Fin m):
 multiBank d u∘localBankIn i=d i:=rfl
theorem multiBank_shared {m:Nat}(d:Fin m→Fin 364→A)(u:Fin m→A)(i:Fin m):
 multiBank d u (Sum.inr i)=u i:=rfl
theorem multiBank_nonzero {m:Nat}(φ:A→+*K)(d:Fin m→Fin 364→A)(u:Fin m→A)
 (hd:∀i j,φ (d i j)≠0)(hu:∀i,φ (u i)≠0):
 ∀j,φ (multiBank d u j)≠0:=by
 intro j
 cases j with
 | inl p=>exact hd p.1 p.2
 | inr i=>exact hu i
theorem multiBankPoly_read {m n:Nat}(φ:A→+*K)(d:Fin m→Fin 364→A)(u:Fin m→A)(i:Fin m)(t:Fin n→Port (Fin 364) A):
 crtTapePoly φ (multiBank d u) (portRelabel (localBankIn i)∘t)=crtTapePoly φ (d i) t:=by
 unfold crtTapePoly
 congr 1
 funext k
 exact valueRelabel φ (localBankIn i) (multiBank d u) (t k)
#print axioms multiBankPoly_read
#print axioms multiBank_nonzero
end
end AtlasD6SourceMultiCRT
