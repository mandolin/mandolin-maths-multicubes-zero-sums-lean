import D5ActualPadicCRT
import D5RayNormLattice
namespace D5RayIntegerCoset
open D5ActualPadicCRT D5ActualCommonScale D5RayNormLattice
/-- A single modulus divisible by all local requested prime powers and
having no prime factors outside the original finite set S. -/
def modulus (S:Finset ℕ)(e:ℕ→ℕ):ℕ:=∏ p∈S,p^(max (e p) 1)
theorem modulus_ne_zero (S:Finset ℕ)(e:ℕ→ℕ)(hS:∀p∈S,p.Prime):modulus S e≠0:=by
  exact Finset.prod_ne_zero_iff.2 fun p hp=>pow_ne_zero _ (hS p hp).ne_zero
theorem modulus_dvd (S:Finset ℕ)(e:ℕ→ℕ)(p:ℕ)(hp:p∈S):p^e p∣modulus S e:=
  (pow_dvd_pow p (le_max_left _ _)).trans (Finset.dvd_prod_of_mem (fun p=>p^(max (e p) 1)) hp)
theorem modulus_support (S:Finset ℕ)(e:ℕ→ℕ)(hS:∀p∈S,p.Prime)(p:ℕ)(hp:p.Prime)
    (h:p∣modulus S e):p∈S:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [modulus,hp.not_dvd_one] at h
  | @insert q S hq ih=>
    have hqP:=hS q (Finset.mem_insert_self _ _)
    have hSP:∀r∈S,r.Prime:=fun r hr=>hS r (Finset.mem_insert_of_mem hr)
    change p∣∏ r∈insert q S,r^(max (e r) 1) at h
    rw [Finset.prod_insert hq] at h
    rcases hp.dvd_mul.mp h with H|H
    · have heq:p=q:=(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow H)
      rw [heq];exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih hSP H)
/-- Use the previously verified ordinary integer prime-place CRT on the
actual finite set S, for arbitrary signed box residues. -/
theorem integer_boxes (S:Finset ℕ)(e:ℕ→ℕ)(ar br:ℕ→ℤ)(hS:∀p∈S,p.Prime):
    ∃a b:ℤ,(∀p∈S,((p^e p:ℕ):ℤ)∣a-ar p)∧(∀p∈S,((p^e p:ℕ):ℤ)∣b-br p):=by
  classical
  let pp:Finset PrimePlace:=S.attach.image (fun x=>⟨x.1,hS _ x.2⟩)
  let ps:=pp.toList
  have hps:ps.Nodup:=Finset.nodup_toList _
  let e' (p:PrimePlace):=e p.val
  let r (x:ℕ→ℤ)(p:PrimePlace):ℕ:=(x p.val:ZMod (p.val^(e' p))).val
  have H (x:ℕ→ℤ):∃z:ℤ,∀p∈S,((p^e p:ℕ):ℤ)∣z-x p:=by
    obtain ⟨z,hz⟩:=crt_places ps hps e' (r x)
    refine ⟨(z:ℤ),?_⟩
    intro p hp
    let q:PrimePlace:=⟨p,hS p hp⟩
    have hq:q∈ps:=by
      apply Finset.mem_toList.2
      exact Finset.mem_image.2 ⟨⟨p,hp⟩,Finset.mem_attach _ _,rfl⟩
    have H:=hz q hq
    letI : NeZero (p^e p):=⟨pow_ne_zero _ (hS p hp).ne_zero⟩
    have H0:(z:ZMod (p^e p))=(x p:ZMod (p^e p)):=by
      rw [←ZMod.natCast_zmod_val (x p:ZMod (p^e p))]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 H
    have H1:((x p:ℤ):ZMod (p^e p))=(z:ℤ):=by simpa using H0.symm
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 H1
  obtain ⟨a,ha⟩:=H ar
  obtain ⟨b,hb⟩:=H br
  exact ⟨a,b,ha,hb⟩
/-- A nonzero quadratic form with A≠0 cannot vanish at all three
b-values in one nonzero arithmetic progression when a≠0. -/
theorem initial_nonzero (A B C a0 b0 m:ℤ)(hA:A≠0)(hm:m≠0):
    ∃a b:ℤ,m∣a-a0∧m∣b-b0∧a≠0∧G A B C a b≠0:=by
  let a:=if a0=0 then m else a0
  have ha:a≠0:=by unfold a;split <;> assumption
  have ha0:m∣a-a0:=by by_cases h:a0=0 <;> simp [a,h]
  have H: G A B C a b0≠0∨G A B C a (b0+m)≠0∨G A B C a (b0+2*m)≠0:=by
    by_contra! H
    have HC:2*C*m^2=0:=by unfold G at H;linear_combination H.2.2-2*H.2.1+H.1
    have hC:C=0:=(mul_eq_zero.mp ((mul_eq_zero.mp HC).resolve_right (pow_ne_zero _ hm))).resolve_left (by decide)
    rw [hC] at H
    have HB:B*a*m=0:=by unfold G at H;linear_combination H.2.1-H.1
    have hB:B=0:=(mul_eq_zero.mp ((mul_eq_zero.mp HB).resolve_right hm)).resolve_right ha
    have HA:A*a^2=0:=by simpa [G,hB,hC] using H.1
    exact (mul_ne_zero hA (pow_ne_zero _ ha)) HA
  rcases H with h|h|h
  · exact ⟨a,b0,ha0,by simp,ha,h⟩
  · exact ⟨a,b0+m,ha0,by simp,ha,h⟩
  · exact ⟨a,b0+2*m,ha0,⟨2,by ring⟩,ha,h⟩
/-- Actual simultaneous seed integer pair preserving every box and
with nonzero a and G. -/
theorem initial_boxes (A B C:ℤ)(hA:A≠0)(S:Finset ℕ)(e:ℕ→ℕ)(ar br:ℕ→ℤ)(hS:∀p∈S,p.Prime):
    ∃a b:ℤ,a≠0∧G A B C a b≠0∧
      (∀p∈S,((p^e p:ℕ):ℤ)∣a-ar p)∧(∀p∈S,((p^e p:ℕ):ℤ)∣b-br p):=by
  obtain ⟨a0,b0,ha0,hb0⟩:=integer_boxes S e ar br hS
  let m:ℤ:=modulus S e
  obtain ⟨a,b,ha,hb,ha',hG⟩:=initial_nonzero A B C a0 b0 m hA (by dsimp [m];exact_mod_cast modulus_ne_zero S e hS)
  refine ⟨a,b,ha',hG,?_,?_⟩
  · intro p hp
    have hm:((p^e p:ℕ):ℤ)∣m:=by dsimp [m];exact_mod_cast modulus_dvd S e p hp
    have H:=dvd_add (hm.trans ha) (ha0 p hp)
    rwa [sub_add_sub_cancel] at H
  · intro p hp
    have hm:((p^e p:ℕ):ℤ)∣m:=by dsimp [m];exact_mod_cast modulus_dvd S e p hp
    have H:=dvd_add (hm.trans hb) (hb0 p hp)
    rwa [sub_add_sub_cancel] at H
#print axioms modulus_ne_zero
#print axioms modulus_dvd
#print axioms modulus_support
#print axioms integer_boxes
#print axioms initial_nonzero
#print axioms initial_boxes
end D5RayIntegerCoset

