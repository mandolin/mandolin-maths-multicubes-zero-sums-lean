import D5NormCoefficient
namespace D5ActualNormDelta
open Polynomial D5ActualNormLift D5PadicResidue D5ActualPadicNorm D5ResidueCubic D5NormCoefficient
variable {p:ℕ}[Fact p.Prime]

/-- Every actual element of the p-adic cubic AdjoinRoot has a genuine
    coefficient triple in the original integral algebra. -/
theorem cubic_repr (d:ℤ_[p])(y:AdjoinRoot (fCube d)):
    ∃ r a e:ℤ_[p], y=AdjoinRoot.mk (fCube d) (C r+C a*X+C e*X^2) := by
  let f:=fCube d
  have hm:f.Monic:=monic_X_pow_sub_C d (by decide)
  have hn:f.natDegree=3:=by unfold f fCube; compute_degree!
  have hne:f≠1:=by
    intro h
    rw [h,natDegree_one] at hn
    omega
  obtain ⟨g,rfl⟩:=AdjoinRoot.mk_surjective y
  let q:=g %ₘ f
  have hd:q.natDegree<3:=by
    rw [←hn]
    exact natDegree_modByMonic_lt g hm hne
  have hq:q=C (q.coeff 0)+C (q.coeff 1)*X+C (q.coeff 2)*X^2:=by
    ext n
    by_cases h0:n=0
    · subst n; simp
    by_cases h1:n=1
    · subst n; simp [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    by_cases h2:n=2
    · subst n; simp [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    have hn:3≤n:=by omega
    have hzero:q.coeff n=0:=coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [hzero,coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X]
    simp [h0,h1,h2,Ne.symm h1,Ne.symm h2]
  refine ⟨q.coeff 0,q.coeff 1,q.coeff 2,?_⟩
  rw [←hq]
  have H:=AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk f g)
  rw [AdjoinRoot.modByMonicHom_mk] at H
  exact H.symm

/-- Actual U branch: choose g=theta (g_1=1,g_2=0). The residue of
    the actual lifted f_2 is nonzero; hence Δ=f_2 is a p-adic unit. -/
theorem actual_U_norm_delta (d U c Z:ℤ_[p])(V:ℤ_[p]ˣ)
    (hU:U∈IsLocalRing.maximalIdeal ℤ_[p])
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)
    (hc:PadicInt.toZMod c≠0)
    (h:∀ q:Polynomial (ZMod p),Irreducible q→q.Monic→q∣cub (PadicInt.toZMod d)→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q ((normPoly c Z V).map PadicInt.toZMod)):
    ∃ r a e:ℤ_[p], PadicInt.toZMod e≠0 ∧
      (AdjoinRoot.of (fCube d) (V:ℤ_[p]))*(AdjoinRoot.mk (fCube d) (C r+C a*X+C e*X^2))^2+
        (AdjoinRoot.of (fCube d) U)*(AdjoinRoot.root (fCube d))^2=
        (AdjoinRoot.of (fCube d) c)*(AdjoinRoot.of (fCube d) Z-AdjoinRoot.root (fCube d)):=by
  let f:=fCube d
  obtain ⟨y,hyunit,hy⟩:=actual_U_norm d U c Z V hU h2 h3 hd h (AdjoinRoot.root f)
  obtain ⟨r,a,e,hyrepr⟩:=cubic_repr d y
  rw [hyrepr] at hy
  refine ⟨r,a,e,?_,hy⟩
  let R:=ZMod p
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  let E:=reduceEquiv f
  let red:AdjoinRoot f→+*AdjoinRoot (f.map bar):=E.toRingHom.comp (Ideal.Quotient.mk (J f))
  have hr (g:Polynomial ℤ_[p]):red (AdjoinRoot.mk f g)=AdjoinRoot.mk (f.map bar) (g.map bar):=
    reduceEquiv_mk f g
  have hu0:bar U=0:=by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod]
    exact hU
  have Hr:=congrArg red hy
  simp only [map_add,map_mul,map_pow,map_sub] at Hr
  change red (AdjoinRoot.mk f (C (V:ℤ_[p]))) * (red (AdjoinRoot.mk f (C r)) + red (AdjoinRoot.mk f (C a))*red (AdjoinRoot.mk f X)+red (AdjoinRoot.mk f (C e))*(red (AdjoinRoot.mk f X))^2)^2+
      red (AdjoinRoot.mk f (C U))*(red (AdjoinRoot.mk f X))^2=
      red (AdjoinRoot.mk f (C c))*(red (AdjoinRoot.mk f (C Z))-red (AdjoinRoot.mk f X)) at Hr
  simp only [hr,map_C,map_add,map_mul,map_X,map_pow,hu0,map_zero,zero_mul,add_zero] at Hr
  have Hv:bar (V:ℤ_[p])≠0:=
    isUnit_iff_ne_zero.mp ((Units.isUnit V).map bar)
  have Hb:bar c/bar (V:ℤ_[p])≠0:=div_ne_zero hc Hv
  have Hf: f.map bar=cub (bar d):=fCube_mod d
  -- Cancel the same scalar V in the original residue quotient.
  have Hsq:(AdjoinRoot.mk (f.map bar) (C (bar r)+C (bar a)*X+C (bar e)*X^2))^2=
      AdjoinRoot.mk (f.map bar) (C (bar c/bar (V:ℤ_[p]))*(C (bar Z)-X)):=by
    have Hu:IsUnit (AdjoinRoot.mk (f.map bar) (C (bar (V:ℤ_[p])))) :=
      (isUnit_iff_ne_zero.mpr Hv).map ((AdjoinRoot.mk (f.map bar)).comp C)
    apply Hu.mul_left_cancel
    have Hrv:AdjoinRoot.mk (f.map bar) (C (bar (V:ℤ_[p]))) *
        (AdjoinRoot.mk (f.map bar) (C (bar r)+C (bar a)*X+C (bar e)*X^2))^2=
        AdjoinRoot.mk (f.map bar) (C (bar c)) *
        (AdjoinRoot.mk (f.map bar) (C (bar Z))-AdjoinRoot.mk (f.map bar) X):=by
      simpa only [map_add,map_mul,map_pow] using Hr
    rw [Hrv]
    have Hpoly:C (bar (V:ℤ_[p]))*(C (bar c/bar (V:ℤ_[p]))*(C (bar Z)-X))=
        C (bar c)*(C (bar Z)-X):=by
      rw [←mul_assoc,←map_mul,mul_div_cancel₀ _ Hv]
    rw [←map_mul (AdjoinRoot.mk (f.map bar)) (C (bar (V:ℤ_[p]))) _,Hpoly,map_mul,map_sub]
  exact actual_root_quadratic_nonzero (bar d) (bar Z) (bar c/bar (V:ℤ_[p])) (bar r) (bar a) (bar e) Hb
    (by rw [Hf] at Hsq; exact Hsq)

#print axioms cubic_repr
#print axioms actual_U_norm_delta
end D5ActualNormDelta
