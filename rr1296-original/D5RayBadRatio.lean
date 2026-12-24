import D5RaySelectionInterface
import D5RayFinitePrimeSet
namespace D5RayBadRatio
open D5RayNormLattice D5RaySelectionInterface D5RayFinitePrimeSet
/-- Extra finite primes which may be excluded in Chebotarev without
changing the original S-supported factorization or local boxes. -/
noncomputable def excluded (A B C:ℤ)(bad:Finset ℚ):Finset ℕ:=
  finiteBad (C::bad.toList.flatMap fun r=>[(r.den:ℤ),G A B C (r.den:ℤ) r.num])
theorem div_to_cast_zero (p:ℕ)(n:ℤ)(h:p∣n.natAbs):(n:ZMod p)=0:=
  (ZMod.intCast_zmod_eq_zero_iff_dvd n p).2 (Int.natAbs_dvd_natAbs.mp (by simpa using h))
theorem cast_zero_to_div (p:ℕ)(n:ℤ)(h:(n:ZMod p)=0):p∣n.natAbs:=by
  exact_mod_cast (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 h))
/-- One genuinely new squarefree prime avoids any prescribed finite set
of rational ratios and the point at infinity, by excluding the finite
prime factors of their actual nonzero binary form values. -/
theorem avoids_bad (A B C a b:ℤ)(bad:Finset ℚ)(p:ℕ)(hp:p.Prime)
    (hEx:p∉excluded A B C bad)(hG:G A B C a b≠0)
    (hP:p∣(G A B C a b).natAbs)(hP2:¬p^2∣(G A B C a b).natAbs):
    a≠0∧((b:ℚ)/a)∉bad:=by
  classical
  letI : Fact p.Prime:=⟨hp⟩
  let L:=C::bad.toList.flatMap fun r=>[(r.den:ℤ),G A B C (r.den:ℤ) r.num]
  have hL:p∉finiteBad L:=hEx
  have Hnz:=no_common_center_of_squarefree A B C a b p hP2
  have HG0:((G A B C a b:ℤ):ZMod p)=0:=div_to_cast_zero p _ hP
  have ha:a≠0:=by
    intro h
    have hC:C≠0:=by intro hc;apply hG;simp [G,h,hc]
    have hC0:(C:ZMod p)≠0:=outside_cast_ne L C (by simp [L]) hC p hp hL
    have hb0:(b:ZMod p)≠0:=by simpa [h] using Hnz
    have HH:(C:ZMod p)*(b:ZMod p)^2=0:=by simpa [G,h,Int.cast_mul,Int.cast_add,Int.cast_pow] using HG0
    exact (mul_ne_zero hC0 (pow_ne_zero _ hb0)) HH
  refine ⟨ha,?_⟩
  intro hb
  let r:ℚ:=(b:ℚ)/a
  have hr:r∈bad:=hb
  let d:ℤ:=r.den
  let n:ℤ:=r.num
  have hd:d≠0:=by dsimp [d];exact_mod_cast r.den_nz
  have hdM:d∈L:=by
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨r,by simpa using hr,by simp [d]⟩
  have hGm:G A B C d n∈L:=by
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨r,by simpa using hr,by simp [d,n]⟩
  have Hd:(d:ZMod p)≠0:=outside_cast_ne L d hdM hd p hp hL
  have Hrel:d*b=n*a:=by
    have H:((n:ℚ)/(d:ℚ))=(b:ℚ)/a:=by simpa [d,n,r] using Rat.num_div_den r
    have HQ: (n:ℚ)*a=(b:ℚ)*d:=(div_eq_div_iff (by exact_mod_cast hd) (by exact_mod_cast ha)).1 H
    exact_mod_cast (by linarith : (d:ℚ)*b=(n:ℚ)*a)
  have Hrel2:(d:ZMod p)*(b:ZMod p)=(n:ZMod p)*(a:ZMod p):=by simpa only [Int.cast_mul] using congrArg (fun x:ℤ=>(x:ZMod p)) Hrel
  have ha0:(a:ZMod p)≠0:=by
    intro H
    have Hb0:(b:ZMod p)=0:=by
      rw [H,mul_zero] at Hrel2
      exact (mul_eq_zero.mp Hrel2).resolve_left Hd
    exact Hnz.elim (fun E=>E H) (fun E=>E Hb0)
  have Hscale:d^2*G A B C a b=a^2*G A B C d n:=by
    unfold G
    linear_combination (B*a*d+C*(d*b+n*a))*Hrel
  have hGd:G A B C d n≠0:=by
    intro H
    rw [H,mul_zero] at Hscale
    exact (mul_ne_zero (pow_ne_zero _ hd) hG) Hscale
  have HGd:((G A B C d n:ℤ):ZMod p)≠0:=outside_cast_ne L _ hGm hGd p hp hL
  have H0:=congrArg (Int.castRingHom (ZMod p)) Hscale
  change ((d^2*G A B C a b:ℤ):ZMod p)=((a^2*G A B C d n:ℤ):ZMod p) at H0
  simp only [Int.cast_mul,Int.cast_pow,HG0,mul_zero] at H0
  exact (mul_ne_zero (pow_ne_zero _ ha0) HGd) H0.symm
#print axioms avoids_bad
end D5RayBadRatio


