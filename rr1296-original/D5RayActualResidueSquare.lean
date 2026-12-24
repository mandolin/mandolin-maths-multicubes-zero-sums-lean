import D5RayActualReduction
namespace D5RayActualResidueSquare
open D5RaySigned D5RayOrbit D5RayActualGroup D5RayFullSquareFromFrobenius D5RayActualReduction D5CayleyDegree Polynomial
variable {E L R K F:Type*}[Field E][Field L][CharZero L][Algebra E L]
variable [CommRing R][Field K][Field F][Fintype F]
variable (p:ℕ)[ExpChar K p]
/-- Actual reduction-to-square glue from a single selected Galois element
and a single integral model with one common reduction map. The residue
field base and the three parameters are fixed before interpolation.
Frobenius and residue unit hypotheses must be realized at the same prime. -/
theorem from_integral_model (D:Data E L)(a:Aut E L)(ha:admissible (encode D a))
    (ι:R→+*L)(hι:Function.Injective ι)(res:R→+*K)(φ:F→+*K)(hcard:Fintype.card F=p)
    (t r t' r':Fin 3→R)(ht:∀i,ι (t i)=D.tau i)(hr:∀i,ι (r i)=D.rho i)
    (ht':∀i,ι (t' i)=a (D.tau i))(hr':∀i,ι (r' i)=a (D.rho i))
    (FT:∀i,frobenius K p (res (t i))=res (t' i))
    (FR:∀i,frobenius K p (res (r i))=res (r' i))
    (d c s:R)(hd:ι d= -1/4)(hc:ι c=algebraMap E L D.c)(hs:ι s=algebraMap E L D.s)
    (d0 c0 s0:F)(hD:res d=φ d0)(hC:res c=φ c0)(hS:res s=φ s0)
    (hd0:d0≠0)(hc0:c0≠0)(hN:s0^3≠d0)(h3:(3:K)≠0):
    ∃v:Tri F,IsUnit (D5CayleyActual.mkTri d0 v) ∧
      (D5CayleyActual.mkTri d0 v)^2=AdjoinRoot.mk (D5NormCoeffExact.cubicP d0) (C c0*(C s0-X)):=by
  let τ:Fin 3→K:=fun i=>res (t i)
  let ρ:Fin 3→K:=fun i=>res (r i)
  have Hτ:∀i,τ i^3=φ d0:=by
    intro i
    have H:(t i)^3=d:=by
      apply hι
      rw [map_pow,ht,hd,D.tau_root]
    change (res (t i))^3=φ d0
    rw [←map_pow,H,hD]
  have Hρ:∀i,ρ i^2=φ c0*(φ s0-τ i):=by
    intro i
    have H:(r i)^2=c*(s-t i):=by
      apply hι
      rw [map_pow,hr,D.rho_sq,map_mul,map_sub,hc,hs,ht]
    change (res (r i))^2=φ c0*(φ s0-res (t i))
    rw [←map_pow,H,map_mul,map_sub,hC,hS]
  have HN:∀i,ρ i≠0:=by
    intro i h
    have HH:=Hρ i
    rw [h,zero_pow (by decide:2≠0)] at HH
    have He:φ s0=τ i:=sub_eq_zero.mp ((mul_eq_zero.mp HH.symm).resolve_left ((map_ne_zero φ).2 hc0))
    apply hN
    apply φ.injective
    rw [map_pow,He,Hτ]
  have HI:Function.Injective τ:=factor_distinct (res d) τ (by rw [hD];exact (map_ne_zero φ).2 hd0) h3 (reduce_factor D ι hι res t d hd ht)
  obtain ⟨HT,HR⟩:=reduce_signed p D a ι hι res t r t' r' ht hr ht' hr' FT FR
  exact actual_quotient_square p φ hcard d0 c0 s0 τ ρ HI Hτ Hρ HN (encode D a) ha HT HR
#print axioms from_integral_model
end D5RayActualResidueSquare
