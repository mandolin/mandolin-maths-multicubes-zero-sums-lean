import D5RayRationalCoordinate
namespace D5RaySplitReconstruct
open D5RayNormLattice D5RayOriginalMonic D5RaySelectionInterface D5RayBadRatio D5RayIntegerCoset Polynomial
/-- Two distinct fresh rational primes occur exactly once in the original
form. All other possible prime factors lie in the finite old support. -/
theorem two_prime_norm (N G I J p q:ℕ)(hp:p.Prime)(hq:q.Prime)(hne:p≠q)
    (S:Finset ℕ)(hpS:p∉S)(hqS:q∉S)
    (hI:∀r:ℕ,r.Prime → (r ∣ I) → r∈S)(hJ:∀r:ℕ,r.Prime → (r ∣ J) → r∈S)
    (hNp:¬p∣N)(hNq:¬q∣N)(H:N*G=(I*J)*p*q):
    p∣G∧¬p^2∣G∧q∣G∧¬q^2∣G∧
      (∀r:ℕ,r.Prime → (r ∉ S) → (r ∣ G) → (r = p ∨ r = q)):=by
  have HOld (r:ℕ)(hr:r.Prime)(hS:r∉S):¬r∣I*J:=by
    intro h
    rcases hr.dvd_mul.mp h with h|h
    · exact hS (hI r hr h)
    · exact hS (hJ r hr h)
  have Hp:p∣G:=(hp.dvd_mul.mp (by rw [H];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).resolve_left hNp
  have Hq:q∣G:=(hq.dvd_mul.mp (by rw [H];exact dvd_mul_left _ _)).resolve_left hNq
  have H2p:¬p^2∣G:=by
    intro h
    have H0:p^2∣(I*J*q)*p:=by rw [show (I*J*q)*p=N*G from by rw [H];ac_rfl]; exact dvd_mul_of_dvd_right h _
    rw [pow_two] at H0
    have H1:=Nat.dvd_of_mul_dvd_mul_right hp.pos H0
    rcases hp.dvd_mul.mp H1 with h|h
    · exact HOld p hp hpS h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  have H2q:¬q^2∣G:=by
    intro h
    have H0:q^2∣(I*J*p)*q:=by rw [←H];exact dvd_mul_of_dvd_right h _
    rw [pow_two] at H0
    have H1:=Nat.dvd_of_mul_dvd_mul_right hq.pos H0
    rcases hq.dvd_mul.mp H1 with h|h
    · exact HOld q hq hqS h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  refine ⟨Hp,H2p,Hq,H2q,?_⟩
  intro r hr hrS hrg
  have HH:r∣(I*J)*p*q:=by rw [←H];exact dvd_mul_of_dvd_right hrg _
  rcases hr.dvd_mul.mp HH with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).1 ((hr.dvd_mul.mp h).resolve_left (HOld r hr hrS)))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).1 h)
/-- Actual split discriminant reconstruction: the two independently
corrected integer coordinates share the SAME original 4*A*s*M lattice
modulus, giving one original ordered (a',b'). Its norm and both fresh
prime factors are exact. -/
theorem recover_split (A B C s a b M x y:ℤ)(I J p q:ℕ)(S:Finset ℕ)
    (hD:s^2=B^2-4*A*C)(hx:x≠0)(hy:y≠0)
    (hxBox:4*A*s*M∣x-(2*A*a+(B+s)*b))
    (hyBox:4*A*s*M∣y-(2*A*a+(B-s)*b))
    (hxN:x.natAbs=I*p)(hyN:y.natAbs=J*q)
    (hp:p.Prime)(hq:q.Prime)(hne:p≠q)(hpS:p∉S)(hqS:q∉S)
    (hI:∀r:ℕ,r.Prime → (r ∣ I) → r∈S)(hJ:∀r:ℕ,r.Prime → (r ∣ J) → r∈S)
    (hNp:¬p∣(4*A).natAbs)(hNq:¬q∣(4*A).natAbs):
    ∃a' b':ℤ,M∣a'-a∧M∣b'-b∧
      2*A*a'+(B+s)*b'=x∧2*A*a'+(B-s)*b'=y∧G A B C a' b'≠0∧
      p∣(G A B C a' b').natAbs∧¬p^2∣(G A B C a' b').natAbs∧
      q∣(G A B C a' b').natAbs∧¬q^2∣(G A B C a' b').natAbs∧
      (∀r:ℕ,r.Prime → (r ∉ S) → (r ∣ (G A B C a' b').natAbs) → (r = p ∨ r = q)):=by
  obtain ⟨u,hu⟩:=hxBox
  obtain ⟨v,hv⟩:=hyBox
  obtain ⟨a',b',ha',hb',H1,H2⟩:=split_lattice A B s a b M u v
  have Hx:2*A*a'+(B+s)*b'=x:=by linear_combination H1-hu
  have Hy:2*A*a'+(B-s)*b'=y:=by linear_combination H2-hv
  have H:=split_norm A B C s a' b' hD
  rw [Hx,Hy] at H
  have hG:G A B C a' b'≠0:=by intro h;rw [h,mul_zero] at H;exact (mul_ne_zero hx hy) H
  have HN:(4*A).natAbs*(G A B C a' b').natAbs=(I*J)*p*q:=by
    have HH:=congrArg Int.natAbs H
    rw [Int.natAbs_mul,Int.natAbs_mul,hxN,hyN] at HH
    calc
      _=(I*p)*(J*q):=HH.symm
      _=_:=by ac_rfl
  obtain ⟨hpG,hp2,hqG,hq2,hUnique⟩:=two_prime_norm _ _ I J p q hp hq hne S hpS hqS hI hJ hNp hNq HN
  exact ⟨a',b',ha',hb',Hx,Hy,hG,hpG,hp2,hqG,hq2,hUnique⟩
#print axioms two_prime_norm
#print axioms recover_split
end D5RaySplitReconstruct




