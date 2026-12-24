import D5AtlasRawGuardJoint
import D5AtlasRawSevenCoprime
namespace D5AtlasRawJointSeven
open D5AtlasRawGuardJoint D5AtlasRawGuardFamily D5AtlasRawIntegralPolys D5AtlasRawEndpointCRT
open D5AtlasRawSevenCoprime D5AtlasRawFiveCoprime
theorem same_modp (p n:ℕ)(hn:1≤n)(x y:ℤ)(H:(x:ZMod (p^n))=(y:ZMod (p^n))):
    (x:ZMod p)=(y:ZMod p):=by
  have HD:((p^n:ℕ):ℤ)∣y-x:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 H
  have Hp:p∣p^n:=dvd_pow_self _ (by omega)
  have Hpi:(p:ℤ)∣((p^n:ℕ):ℤ):=by exact_mod_cast Hp
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_trans Hpi HD)
theorem eval_same_modp (p n:ℕ)(hn:1≤n)(x y:Fin 6→ℤ)(H:∀ i,(x i:ZMod (p^n))=(y i:ZMod (p^n)))
    (f:PZ ℤ):
    ((MvPolynomial.eval x f:ℤ):ZMod p)=((MvPolynomial.eval y f:ℤ):ZMod p):=by
  rw [←eval_cast,←eval_cast]
  have E:(fun i=>(x i:ZMod p))=fun i=>(y i:ZMod p):=funext fun i=>same_modp p n hn (x i) (y i) (H i)
  rw [E]
theorem cast_nonzero_iff (p:ℕ)(x:ℤ):((x:ZMod p)≠0)↔¬p∣x.natAbs:=by
  constructor
  · intro H D
    apply H
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd_natAbs.mp (by exact_mod_cast D))
  · intro H E
    apply H
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp E)
/-- Old five actual moduli and BOTH new actual cleared phase
    coordinate polynomials. The same integral delta preserves the
    old local units on S3 and eliminates their mutual bad
    intersections at every new prime outside S3. -/
theorem joint_seven (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ)
    (S0 S3:Finset ℕ)(hS:∀ p∈S3,p.Prime)(n:ℕ→ℕ)(hn:∀ p∈S3,1≤n p)
    (Hbad:bad d A wr wi er ei≠0)
    (hSbad:∀ p:ℕ,p.Prime→p∣(bad d A wr wi er ei).natAbs→p∈S3)
    (a:Fin 6→ℤ)
    (hm:MvPolynomial.eval a (mP d A er ei)≠0)
    (hD:MvPolynomial.eval a (deltaP d A wr wi er ei)≠0)
    (olds:Fin 5→ℤ)(h5:pairwiseOutside S0 olds)
    (hInc:∀ p:ℕ,p.Prime→p∉S0→(∃ i:Fin 5,p∣(olds i).natAbs)→p∈S3)
    (hOld:∀ p:ℕ,p.Prime→p∉S0→p∈S3→
      ¬p∣(MvPolynomial.eval a (deltaP d A wr wi er ei)).natAbs∧
      ¬p∣(MvPolynomial.eval a (mP d A er ei)).natAbs):
    ∃ x:Fin 6→ℤ, MvPolynomial.eval x (mP d A er ei)≠0∧
      MvPolynomial.eval x (deltaP d A wr wi er ei)≠0∧
      (∀ p∈S3,∀ i,(x i:ZMod (p^n p))=(a i:ZMod (p^n p)))∧
      (∀ p:ℕ,p.Prime→p∉S3→good p (family d A wr wi er ei) (fun i=>(x i:ZMod p)))∧
      pairwiseOutside7 S0 (seven olds (MvPolynomial.eval x (deltaP d A wr wi er ei)) (MvPolynomial.eval x (mP d A er ei))):=by
  obtain ⟨x,hxm,hxD,hCRT,hAll⟩:=joint_integer_delta d A wr wi er ei S3 hS n hn Hbad hSbad a hm hD
  refine ⟨x,hxm,hxD,hCRT,hAll,seven_extend S0 S3 olds _ _ h5 hInc ?_ ?_⟩
  · intro p hp hs hp3
    have HA:=hOld p hp hs hp3
    have E(f:PZ ℤ):((MvPolynomial.eval x f:ℤ):ZMod p)=((MvPolynomial.eval a f:ℤ):ZMod p):=
      eval_same_modp p (n p) (hn p hp3) x a (hCRT p hp3) f
    constructor
    · apply (cast_nonzero_iff _ _).1
      rw [E]
      exact (cast_nonzero_iff _ _).2 HA.1
    · apply (cast_nonzero_iff _ _).1
      rw [E]
      exact (cast_nonzero_iff _ _).2 HA.2
  · intro p hp hs hp3 E
    obtain ⟨_,H,_⟩:=unpack d A wr wi er ei p (fun i=>(x i:ZMod p)) (hAll p hp hp3)
    rw [eval_cast,eval_cast] at H
    rcases H with HM|HD
    · exact ((cast_nonzero_iff _ _).1 HM) E.2
    · exact ((cast_nonzero_iff _ _).1 HD) E.1
#print axioms same_modp
#print axioms eval_same_modp
#print axioms cast_nonzero_iff
#print axioms joint_seven
end D5AtlasRawJointSeven

