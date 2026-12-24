import D5RayActualProduct
namespace D5RayActualGroup
open D5RaySigned D5RayOrbit D5RayActualSignedBinding
variable {E K:Type*}[Field E][Field K][CharZero K][Algebra E K]
abbrev Aut (E K:Type*) [Field E][Field K][Algebra E K] := K≃ₐ[E]K
structure Data (E K:Type*)[Field E][Field K][CharZero K][Algebra E K] where
  tau : Fin 3→K
  rho : Fin 3→K
  tau_inj : Function.Injective tau
  tau_root : ∀i,(tau i)^3= -1/4
  c : E
  s : E
  c_ne : c≠0
  rho_sq : ∀i,(rho i)^2=(algebraMap E K c)*(algebraMap E K s-tau i)
  rho_ne : ∀i,rho i≠0
  prod_fixed : ∀g:Aut E K,g (rho 0*rho 1*rho 2)=rho 0*rho 1*rho 2
noncomputable def encode (D:Data E K)(g:Aut E K):G:=Classical.choose
  (actual_signed_exists D.tau D.rho D.tau_inj D.tau_root D.c D.s D.c_ne D.rho_sq D.rho_ne g (D.prod_fixed g))
theorem encode_spec (D:Data E K)(g:Aut E K)(i:Fin 3):
    g (D.tau i)=D.tau (pos (encode D g) i)∧
      g (D.rho i)=signedValue D.rho (pos (encode D g) i) (sign (encode D g) i):=
  Classical.choose_spec (actual_signed_exists D.tau D.rho D.tau_inj D.tau_root D.c D.s D.c_ne D.rho_sq D.rho_ne g (D.prod_fixed g)) i
theorem sign_unique (x:K)(hx:x≠0)(b c:Bool)
    (h:(if b then -x else x)=(if c then -x else x)):b=c:=by
  cases b <;> cases c <;> simp at h ⊢
  · apply False.elim
    apply hx
    linear_combination h/2
  · apply False.elim
    apply hx
    linear_combination -h/2
theorem encode_unique (D:Data E K)(g:Aut E K)(k:G)
    (H:∀i,g (D.tau i)=D.tau (pos k i)∧g (D.rho i)=signedValue D.rho (pos k i) (sign k i)):
    encode D g=k:=by
  apply physical_injective
  intro i
  have R:=encode_spec D g i
  have hp:pos (encode D g) i=pos k i:=D.tau_inj (R.1.symm.trans (H i).1)
  refine ⟨hp,?_⟩
  have E:=R.2.symm.trans (H i).2
  rw [hp] at E
  exact sign_unique _ (D.rho_ne _) _ _ E
theorem encode_mul (D:Data E K)(g h:Aut E K):
    encode D (g*h)=mul (encode D g) (encode D h):=by
  apply encode_unique
  intro i
  rw [physical_position,physical_sign]
  have H:=encode_spec D h i
  have G:=encode_spec D g (pos (encode D h) i)
  constructor
  · change g (h (D.tau i))=_
    rw [H.1,G.1]
  · change g (h (D.rho i))=_
    rw [H.2]
    cases E:sign (encode D h) i <;> cases F:sign (encode D g) (pos (encode D h) i) <;>
      simp [signedValue,E,F,map_neg,G.2]
theorem encode_one (D:Data E K):encode D (1:Aut E K)=D5RaySigned.one:=by
  apply encode_unique
  have Ho:∀ i:Fin 3,pos D5RaySigned.one i=i∧sign D5RaySigned.one i=false:=by decide
  intro i
  rw [(Ho i).1,(Ho i).2]
  exact ⟨rfl,rfl⟩
theorem table_cancel :∀ a b c:G,mul a b=mul a c→b=c:=by decide
theorem encode_inv (D:Data E K)(g:Aut E K):encode D g⁻¹=inv (encode D g):=by
  apply table_cancel (encode D g)
  rw [←encode_mul,mul_inv_cancel,encode_one,(physical_inverse (encode D g)).1]
theorem transitive_threecycle (D:Data E K)
    (H:∀ i j:Fin 3,∃g:Aut E K,g (D.tau i)=D.tau j):
    ∃g:Aut E K,threeCycle (encode D g):=by
  obtain ⟨a,ha⟩:=H 0 1
  obtain ⟨b,hb⟩:=H 0 2
  have ha':pos (encode D a) 0=1:=D.tau_inj ((encode_spec D a 0).1.symm.trans ha)
  have hb':pos (encode D b) 0=2:=D.tau_inj ((encode_spec D b 0).1.symm.trans hb)
  have H0:∀a b:G,pos a 0=1→pos b 0=2→threeCycle a∨threeCycle b∨threeCycle (mul a b):=by decide
  rcases H0 _ _ ha' hb' with h|h|h
  · exact ⟨a,h⟩
  · exact ⟨b,h⟩
  · exact ⟨a*b,by rw [encode_mul];exact h⟩
def commAuto (g h:Aut E K):Aut E K:=g*h*g⁻¹*h⁻¹
def conjAuto (g h:Aut E K):Aut E K:=g*h*g⁻¹
theorem encode_comm (D:Data E K)(g h:Aut E K):
    encode D (commAuto g h)=comm (encode D g) (encode D h):=by simp [commAuto,D5RaySigned.comm,encode_mul,encode_inv]
theorem encode_conj (D:Data E K)(g h:Aut E K):
    encode D (conjAuto g h)=conjugate (encode D g) (encode D h):=by simp [conjAuto,conjugate,encode_mul,encode_inv]
/-- Actual field automorphism in the same prescribed abelian fiber,
constructed by lifting the two checked commutator correction words.
No need to assume the 24-entry action injective on the full field
automorphism group, and no separate Frobenius chosen for each root. -/
theorem actual_abelian_fiber (D:Data E K)
    {A:Type*}[CommGroup A](f:Aut E K→*A)(g h:Aut E K)
    (hh:threeCycle (encode D h)):
    ∃k:Aut E K,f k=f g∧admissible (encode D k)∧
    (∀ i,iterHom (k.toRingHom) (orbitLen (encode D k) i) (D.rho i)=D.rho i):=by
  have hc(a b:Aut E K):f (commAuto a b)=1:=by simp [commAuto,map_mul,map_inv]
  have hLift:∃k:Aut E K,f k=f g∧admissible (encode D k):=by
    rcases finite_correction (encode D h) (encode D g) hh with H|H|H
    · exact ⟨g,rfl,H⟩
    · refine ⟨g*commAuto h (conjAuto h g),by rw [map_mul,hc,mul_one],?_⟩
      rw [encode_mul,encode_comm,encode_conj]
      exact H
    · refine ⟨g*commAuto h (conjAuto (h*h) g),by rw [map_mul,hc,mul_one],?_⟩
      rw [encode_mul,encode_comm,encode_conj,encode_mul]
      exact H
  obtain ⟨k,hf,hk⟩:=hLift
  exact ⟨k,hf,hk,fun i=>admissible_fixed_root k.toRingHom D.rho _ hk (fun i=>(encode_spec D k i).2) i⟩
#print axioms encode_spec
#print axioms encode_unique
#print axioms encode_mul
#print axioms encode_inv
#print axioms transitive_threecycle
#print axioms actual_abelian_fiber
end D5RayActualGroup



