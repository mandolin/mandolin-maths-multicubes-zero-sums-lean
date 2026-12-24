import D5AtlasRawLineAuto
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
namespace D5AtlasRawLineBezout
open Polynomial EuclideanDomain
/-- Exact denominator clearing for an arbitrary rational polynomial.
    The output is an integer polynomial and a positive integer scale. -/
theorem clear_poly (f:ℚ[X]):∃ D:ℤ,0<D∧∃ g:ℤ[X],
    map (Int.castRingHom ℚ) g=C (D:ℚ)*f:=by
  induction f using Polynomial.induction_on with
  | C a =>
    refine ⟨(a.den:ℤ),by exact_mod_cast a.den_pos,C a.num,?_⟩
    rw [map_C,←C_mul]
    congr 1
    have H:((a.num:ℤ):ℚ)/(a.den:ℚ)=a:=Rat.num_div_den a
    have hd:(a.den:ℚ)≠0:=by exact_mod_cast a.den_nz
    simpa [Int.cast_natCast,mul_comm] using (div_eq_iff hd).1 H
  | add f h ihf ihh =>
    obtain ⟨D,hD,g,hg⟩:=ihf
    obtain ⟨E,hE,k,hk⟩:=ihh
    refine ⟨D*E,mul_pos hD hE,C E*g+C D*k,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,hg,hk]
    simp only [Int.cast_mul,map_mul]
    change C (E:ℚ)*(C (D:ℚ)*f)+C (D:ℚ)*(C (E:ℚ)*h)=C (D:ℚ)*C (E:ℚ)*(f+h)
    ring
  | monomial n a ih =>
    obtain ⟨D,hD,g,hg⟩:=ih
    refine ⟨D,hD,g*X,?_⟩
    rw [Polynomial.map_mul,map_X,hg,pow_succ]
    ring

/-- A genuine rational Bezout identity for the actual integral line
    polynomials D,M implies a nonzero INTEGRAL Bezout constant,
    with no unbounded denominators left in the CRT argument. -/
theorem rational_to_integer (D M:ℤ[X])
    (h:IsCoprime (map (Int.castRingHom ℚ) D) (map (Int.castRingHom ℚ) M)):
    ∃ gD gM:ℤ[X],∃ R:ℤ,0<R∧gD*D+gM*M=C R:=by
  obtain ⟨a,b,E⟩:=h
  obtain ⟨u,hu,A,hA⟩:=clear_poly a
  obtain ⟨v,hv,B,hB⟩:=clear_poly b
  refine ⟨C v*A,C u*B,u*v,mul_pos hu hv,?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,hA,hB,map_mul]
  change C (v:ℚ)*(C (u:ℚ)*a)*map (Int.castRingHom ℚ) D+C (u:ℚ)*(C (v:ℚ)*b)*map (Int.castRingHom ℚ) M=C (u:ℚ)*C (v:ℚ)
  linear_combination (C (u:ℚ)*C (v:ℚ))*E

/-- No common geometric root of the ACTUAL one-dimensional
    restrictions implies rational coprimality by polynomial gcd
    and algebraic closedness, no geometric enumeration. -/
theorem no_geometric_common_root (D M:ℤ[X])
    (hD:D≠0)
    (h:∀ t:AlgebraicClosure ℚ,
      eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) t D≠0∨
      eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) t M≠0):
    IsCoprime (map (Int.castRingHom ℚ) D) (map (Int.castRingHom ℚ) M):=by
  let f:=map (Int.castRingHom ℚ) D
  let g:=map (Int.castRingHom ℚ) M
  let k:=EuclideanDomain.gcd f g
  have hf:f≠0:= (Polynomial.map_ne_zero_iff Int.cast_injective).2 hD
  have hk:k≠0:=by intro E;exact hf (EuclideanDomain.gcd_eq_zero_iff.mp E).1
  have hkDeg:k.natDegree=0:=by
    by_contra hDeg
    let E:=AlgebraicClosure ℚ
    let i:ℚ→+*E:=algebraMap ℚ E
    have hd:0<(map i k).natDegree:=by rw [natDegree_map_eq_of_injective i.injective];omega
    have hkn:map i k≠0:=(Polynomial.map_ne_zero_iff i.injective).2 hk
    have hdeg:(map i k).degree≠0:=by rw [degree_eq_natDegree hkn];exact_mod_cast hd.ne'
    obtain ⟨t,ht⟩:=IsAlgClosed.exists_root _ hdeg
    obtain ⟨a,ha⟩:=EuclideanDomain.gcd_dvd_left f g
    obtain ⟨b,hb⟩:=EuclideanDomain.gcd_dvd_right f g
    have hF:eval₂ i t f=0:=by rw [ha,eval₂_mul,eval₂_eq_eval_map,ht,zero_mul]
    have hM:eval₂ i t g=0:=by rw [hb,eval₂_mul,eval₂_eq_eval_map,ht,zero_mul]
    have Ei:i.comp (Int.castRingHom ℚ)=Int.castRingHom E:=by
      ext x
      simp [i]
    have H1:eval₂ (Int.castRingHom E) t D=0:=by
      change eval₂ i t (map (Int.castRingHom ℚ) D)=0 at hF
      rw [eval₂_map] at hF
      simpa only [Ei] using hF
    have H2:eval₂ (Int.castRingHom E) t M=0:=by
      change eval₂ i t (map (Int.castRingHom ℚ) M)=0 at hM
      rw [eval₂_map] at hM
      simpa only [Ei] using hM
    exact (h t).elim (fun H=>H H1) (fun H=>H H2)
  have hku:IsUnit k:=by
    rw [eq_C_of_natDegree_eq_zero hkDeg]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by intro E;apply hk;rw [eq_C_of_natDegree_eq_zero hkDeg,E,C_0]))
  exact EuclideanDomain.gcd_isUnit_iff.1 hku
#print axioms clear_poly
#print axioms rational_to_integer
#print axioms no_geometric_common_root
end D5AtlasRawLineBezout
