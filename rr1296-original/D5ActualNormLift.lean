import D5ActualPadicNorm
namespace D5ActualNormLift
open Polynomial D5ActualPadicNorm D5PadicResidue D5ResidueCubic

variable {p:ℕ}[Fact p.Prime]

/-- The original §4(i) normalized square polynomial in the original
    p-adic cubic algebra. -/
noncomputable def normPoly (c Z:ℤ_[p])(V:ℤ_[p]ˣ):Polynomial ℤ_[p] :=
  C (((V⁻¹:ℤ_[p]ˣ):ℤ_[p])*c)*(C Z-X)

/-- At p|U (and V a scalar unit), the factorwise square test is
    sufficient to lift for every specified g, not just one lucky g.
    The resulting f keeps the same residue as the chosen square root. -/
theorem actual_U_norm (d U c Z:ℤ_[p])(V:ℤ_[p]ˣ)
    (hU:U∈IsLocalRing.maximalIdeal ℤ_[p])
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)
    (h:∀ q:Polynomial (ZMod p),Irreducible q→q.Monic→q∣cub (PadicInt.toZMod d)→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q ((normPoly c Z V).map PadicInt.toZMod))
    (g:AdjoinRoot (fCube d)):
    ∃ a:AdjoinRoot (fCube d),IsUnit a ∧
      (AdjoinRoot.of (fCube d) (V:ℤ_[p]))*a^2+(AdjoinRoot.of (fCube d) U)*g^2=
        (AdjoinRoot.of (fCube d) c)*(AdjoinRoot.of (fCube d) Z-AdjoinRoot.root (fCube d)) :=by
  let f:=fCube d
  let A:=AdjoinRoot f
  let of:=AdjoinRoot.of f
  let θ:=AdjoinRoot.root f
  let V' : Aˣ:=Units.map of.toMonoidHom V
  have hm:f.Monic:=monic_X_pow_sub_C d (by decide)
  letI:=D5FiniteFreeAdic.padic_adjoinRoot_henselian f hm
  obtain ⟨r,hu,hr⟩:=cubic_factor_square_to_padic d (normPoly c Z V) h2 h3 hd h
  have hr0 : (V':A)*r^2=of c*(of Z-θ):=by
    rw [hr]
    simp only [normPoly,map_mul,map_sub,AdjoinRoot.mk_C]
    change of (V:ℤ_[p]) * ((of ((V⁻¹:ℤ_[p]ˣ):ℤ_[p])*of c) * (of Z-θ))=_
    rw [←mul_assoc,←mul_assoc,←map_mul,Units.mul_inv,map_one,one_mul]
  have hU':of U∈J f:=Ideal.mem_map_of_mem _ hU
  have h0:Ideal.Quotient.mk (J f) ((V':A)*r^2)=
      Ideal.Quotient.mk (J f) (of c*(of Z-θ)):=congrArg (Ideal.Quotient.mk (J f)) hr0
  obtain ⟨a,ha,hres⟩:=D5LocalHensel.actual_norm_U_lift (J f) (of U) (of c) (of Z) θ g r
    V' hU' h0 (quotient_two_unit f h2) (hu.map (Ideal.Quotient.mk (J f)))
  have hua:IsUnit (Ideal.Quotient.mk (J f) a):=by rw [hres]; exact hu.map _
  letI:IsLocalHom (Ideal.Quotient.mk (J f)):=isLocalHom_of_le_jacobson_bot _ (HenselianRing.jac)
  exact ⟨a,hua.of_map (Ideal.Quotient.mk (J f)) a,ha⟩

#print axioms actual_U_norm
end D5ActualNormLift
