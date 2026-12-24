import D6SourceCoefficientActualRaw
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis
noncomputable section
def iFact (j:Fin 4):LocalPI×LocalPI×LocalPI:=
 let t:=iEmbed (blockIdx j 0)
 let n:=iEmbed (blockIdx j 1)
 let P:=iEmbed (blockIdx j 2)
 let Y:=iEmbed (blockIdx j 3)
 let Z:=iEmbed (blockIdx j 4)
 let L:=iEmbed (blockIdx j 5)
 let N:=iEmbed (blockIdx j 6)
 let k:LocalPI:=if j=3 then 4 else 16
 let dlt:=t^2+iR*n
 let A:=L^3+k*N^3
 let B:=3*iR*(P*L^2+k*Z*N^2)
 let c:=3*iR^2*dlt*(L*P^2+k*N*Z^2)-Y^2*N
 let d1:=iR^2*dlt*(P^3+k*Z^3)-Y^2*Z
 (c,dlt*B*d1,A*dlt*iR*d1*d1)
theorem coeff_iFact (j:Fin 4):
 localCoeffCast (iFact j).1=liftP (vFact vars pR j).1 ∧
 localCoeffCast (iFact j).2.1=liftP (vFact vars pR j).2.1 ∧
 localCoeffCast (iFact j).2.2=liftP (vFact vars pR j).2.2:=by
 have h (i:Fin 137):liftP (vars i)=pEmbed i:=by simp [AtlasD6GenericStart.vars,liftP]
 unfold iFact vFact vBlock
 dsimp only
 split_ifs <;>
 simp only [map_mul,map_pow,map_sub,map_add,map_ofNat,coeff_iEmbed,coeff_pR_exact,h,and_self]
def specInput :Fin 13→LocalPI:=![iR,(iFact 0).1,(iFact 1).1,(iFact 2).1,(iFact 3).1,
 (iFact 0).2.1,(iFact 1).2.1,(iFact 2).2.1,(iFact 3).2.1,
 (iFact 0).2.2,(iFact 1).2.2,(iFact 2).2.2,(iFact 3).2.2]
def substI :AtlasD6CoefficientSpectrum.R→+*LocalPI:=MvPolynomial.eval₂Hom (MvPolynomial.C:ℤ→+*LocalPI) specInput
def substP :AtlasD6CoefficientSpectrum.P→+*PP:=MvPolynomial.eval₂Hom (MvPolynomial.C:ℚ→+*PP) (localCoeffCast∘specInput)
theorem subst_map_comm :localCoeffCast.comp substI=substP.comp AtlasD6CoefficientSpectrum.castP:=by
 ext j
 · simp [localCoeffCast,substI,substP,AtlasD6CoefficientSpectrum.castP]
 · simp [localCoeffCast,substI,substP,AtlasD6CoefficientSpectrum.castP]
theorem subst_r :substP (AtlasD6CoefficientSpectrum.castP AtlasD6CoefficientSpectrum.rI)=liftP pR:=by
 simp [substP,AtlasD6CoefficientSpectrum.castP,AtlasD6CoefficientSpectrum.rI,specInput,coeff_pR_exact]
theorem subst_c (j:Fin 4):
 substP (AtlasD6CoefficientSpectrum.castP (AtlasD6CoefficientSpectrum.cI j))=liftP (vFact vars pR j).1:=by
 fin_cases j <;> simp [substP,AtlasD6CoefficientSpectrum.castP,AtlasD6CoefficientSpectrum.cI,specInput,coeff_iFact]
theorem subst_b (j:Fin 4):
 substP (AtlasD6CoefficientSpectrum.castP (AtlasD6CoefficientSpectrum.bI j))=liftP (vFact vars pR j).2.1:=by
 fin_cases j <;> simp [substP,AtlasD6CoefficientSpectrum.castP,AtlasD6CoefficientSpectrum.bI,specInput,coeff_iFact]
theorem subst_a (j:Fin 4):
 substP (AtlasD6CoefficientSpectrum.castP (AtlasD6CoefficientSpectrum.aI j))=liftP (vFact vars pR j).2.2:=by
 fin_cases j <;> simp [substP,AtlasD6CoefficientSpectrum.castP,AtlasD6CoefficientSpectrum.aI,specInput,coeff_iFact]
theorem spectral_eval_pair (v:Fin 364→ℤ)(n:Nat):
 AtlasPolynomialLift.pair (ev v) (substP (AtlasD6CoefficientSpectrum.pairP n).1,substP (AtlasD6CoefficientSpectrum.pairP n).2)=
 AtlasPolynomialLift.pair (readEval (embed (v137 v))) (pPair vars pR n):=by
 let g:AtlasD6CoefficientSpectrum.P→+*ℚ:=(ev v).comp substP
 change AtlasPolynomialLift.pair g (AtlasD6CoefficientSpectrum.pairP n)=_
 unfold AtlasD6CoefficientSpectrum.pairP
 rw [AtlasPolynomialLift.physical_pair_map g _ (fun n=>by simp [g,substP,ev])]
 rw [pair_eval]
 have hR:g (AtlasD6CoefficientSpectrum.castP AtlasD6CoefficientSpectrum.rI)=readEval (embed (v137 v)) pR:=by
   change ev v (substP _)=_
   rw [subst_r,liftP_eval]
 rw [hR]
 have hC (j:Fin 4):g ((AtlasD6CoefficientSpectrum.castP∘AtlasD6CoefficientSpectrum.cI) j)=
 (actualFact (embed (v137 v)) (readEval (embed (v137 v)) pR) j).1:=by
   change ev v (substP _)=_
   rw [Function.comp_apply,subst_c,liftP_eval]
   exact congrArg Prod.fst (vFact_eval (embed (v137 v)) pR j)
 have hB (j:Fin 4):g ((AtlasD6CoefficientSpectrum.castP∘AtlasD6CoefficientSpectrum.bI) j)=
 (actualFact (embed (v137 v)) (readEval (embed (v137 v)) pR) j).2.1:=by
   change ev v (substP _)=_
   rw [Function.comp_apply,subst_b,liftP_eval]
   exact congrArg (fun x=>x.2.1) (vFact_eval (embed (v137 v)) pR j)
 have hA (j:Fin 4):g ((AtlasD6CoefficientSpectrum.castP∘AtlasD6CoefficientSpectrum.aI) j)=
 (actualFact (embed (v137 v)) (readEval (embed (v137 v)) pR) j).2.2:=by
   change ev v (substP _)=_
   rw [Function.comp_apply,subst_a,liftP_eval]
   exact congrArg (fun x=>x.2.2) (vFact_eval (embed (v137 v)) pR j)
 rw [show g∘(AtlasD6CoefficientSpectrum.castP∘AtlasD6CoefficientSpectrum.cI)=_ from funext hC,
   show g∘(AtlasD6CoefficientSpectrum.castP∘AtlasD6CoefficientSpectrum.bI)=_ from funext hB,
   show g∘(AtlasD6CoefficientSpectrum.castP∘AtlasD6CoefficientSpectrum.aI)=_ from funext hA]
theorem coeff_pEp (j:Fin 82):hasIntegralCoeffs (liftP (pEp vars pR j)):=by
 obtain ⟨p,hp⟩:=AtlasD6CoefficientSpectrum.pairP_ep_lift_all j.val
 refine ⟨substI p,?_⟩
 have h:=congrArg (fun f:AtlasD6CoefficientSpectrum.R→+*PP=>f p) subst_map_comm
 change localCoeffCast (substI p)=substP (AtlasD6CoefficientSpectrum.castP p) at h
 rw [h,hp]
 apply coeff_eq_of_eval
 intro v
 rw [pEp,liftP_eval]
 exact congrArg Prod.snd (spectral_eval_pair v j.val)
theorem coeff_pE (j:Fin 82):hasIntegralCoeffs (liftP (pE vars pR j)):=by
 obtain ⟨p,hp⟩:=AtlasD6CoefficientSpectrum.pairP_e_lift_all j.val
 refine ⟨substI p,?_⟩
 have h:=congrArg (fun f:AtlasD6CoefficientSpectrum.R→+*PP=>f p) subst_map_comm
 change localCoeffCast (substI p)=substP (AtlasD6CoefficientSpectrum.castP p) at h
 rw [h,hp,map_add,map_mul,subst_r]
 apply coeff_eq_of_eval
 intro v
 rw [map_add,map_mul,liftP_eval,pE,liftP_eval,map_add,map_mul]
 have h1:=congrArg Prod.fst (spectral_eval_pair v j.val)
 have h2:=congrArg Prod.snd (spectral_eval_pair v j.val)
 exact congrArg₂ (fun a b=>a+readEval (embed (v137 v)) pR*b) h1 h2
#print axioms coeff_iFact
#print axioms coeff_pEp
#print axioms coeff_pE
end
end AtlasD6CoefficientActual


