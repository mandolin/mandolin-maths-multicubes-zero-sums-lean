import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Prime.Lemmas
set_option linter.all false
namespace AtlasD6SevenInterface
variable {A B:Type*}[CommRing A][CommRing B]
noncomputable def induceRelation (f:A→+*B)(r:A)(s:B)(hs:f r=s):
 A⧸Ideal.span {r}→+*B⧸Ideal.span {s}:=
 Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp f) (by
   intro x hx
   rcases Ideal.mem_span_singleton.mp hx with ⟨y,rfl⟩
   rw [RingHom.comp_apply,map_mul,hs,map_mul]
   have hz:Ideal.Quotient.mk (Ideal.span {s}) s=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
   rw [hz,zero_mul])
theorem induceRelation_mk (f:A→+*B)(r:A)(s:B)(hs:f r=s)(x:A):
 induceRelation f r s hs (Ideal.Quotient.mk _ x)=Ideal.Quotient.mk _ (f x):=rfl
theorem induceRelation_kernel (f:A→+*B)(r:A)(s:B)(hs:f r=s)(hf:Function.Surjective f)
 (k:A)(hk:∀x,f x=0↔k∣x)(a:A⧸Ideal.span {r}):
 induceRelation f r s hs a=0↔Ideal.Quotient.mk _ k∣a:=by
 constructor
 · intro h
   obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a
   rw [induceRelation_mk] at h
   obtain ⟨g,hg⟩:=Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
   obtain ⟨g0,hg0⟩:=hf g
   have hz:f (x-r*g0)=0:=by rw [map_sub,map_mul,hs,hg0,hg,sub_self]
   obtain ⟨q,hq⟩:=(hk _).1 hz
   have hx:x=r*g0+k*q:=by rw [sub_eq_iff_eq_add] at hq; exact hq.trans (add_comm _ _)
   have hr:Ideal.Quotient.mk (Ideal.span {r}) r=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
   rw [hx,map_add,map_mul,map_mul,hr,zero_mul,zero_add]
   exact ⟨Ideal.Quotient.mk _ q,rfl⟩
 · rintro ⟨q,rfl⟩
   rw [map_mul,induceRelation_mk,(hk k).2 (dvd_refl k),map_zero,zero_mul]
theorem prime_of_exact_kernel [IsDomain B] (f:A→+*B)(k:A)(hk:∀x,f x=0↔k∣x)(hn:k≠0):Prime k:=by
 refine ⟨hn,?_,?_⟩
 · intro h
   have hu:=h.map f
   rw [(hk k).2 (dvd_refl k)] at hu
   exact not_isUnit_zero hu
 · intro a b h
   have hz:f (a*b)=0:=(hk _).2 h
   rw [map_mul] at hz
   exact (mul_eq_zero.mp hz).imp (hk _).1 (hk _).1
#print axioms induceRelation_kernel
#print axioms prime_of_exact_kernel
end AtlasD6SevenInterface
