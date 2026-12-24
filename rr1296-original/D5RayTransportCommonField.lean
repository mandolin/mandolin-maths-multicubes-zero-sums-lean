import D5RayActualCompositum
namespace D5RayTransportCommonField
open D5RayActualGroup D5RaySigned D5RayOrbit
variable {E M L:Type*}[Field E][Field M][Field L][CharZero M][CharZero L]
  [Algebra E M][Algebra E L][Algebra M L][IsScalarTower E M L][Normal E M]
noncomputable def liftedData (D:Data E M):Data E L where
  tau i:=algebraMap M L (D.tau i)
  rho i:=algebraMap M L (D.rho i)
  tau_inj:=(algebraMap M L).injective.comp D.tau_inj
  tau_root:=by
    intro i
    rw [←map_pow,D.tau_root]
    simp [map_neg,map_div₀,map_ofNat]
  c:=D.c
  s:=D.s
  c_ne:=D.c_ne
  rho_sq:=by
    intro i
    rw [←map_pow,D.rho_sq,map_mul,map_sub,←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
  rho_ne:=fun i=>(map_ne_zero _).2 (D.rho_ne i)
  prod_fixed:=by
    intro g
    simp only [←map_mul,←AlgEquiv.restrictNormal_commutes g M]
    exact congrArg (algebraMap M L) (D.prod_fixed (g.restrictNormal M))
/-- The physical signed permutation computed in the common extension
is exactly the one from its restriction to the original root field. -/
theorem lift_encode (D:Data E M)(g:Aut E L):
    encode (liftedData D) g=encode D (g.restrictNormal M):=by
  apply encode_unique
  intro i
  have H:=encode_spec D (g.restrictNormal M) i
  constructor
  · change g (algebraMap M L (D.tau i))=algebraMap M L (D.tau (pos (encode D (g.restrictNormal M)) i))
    rw [←AlgEquiv.restrictNormal_commutes,H.1]
  · change g (algebraMap M L (D.rho i))=signedValue (fun i=>algebraMap M L (D.rho i))
      (pos (encode D (g.restrictNormal M)) i) (sign (encode D (g.restrictNormal M)) i)
    rw [←AlgEquiv.restrictNormal_commutes,H.2]
    cases hs:sign (encode D (g.restrictNormal M)) i <;> simp [signedValue,hs]
#print axioms liftedData
#print axioms lift_encode
end D5RayTransportCommonField
