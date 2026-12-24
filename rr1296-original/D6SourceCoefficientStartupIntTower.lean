import D6SourceCoefficientStartupIntModel
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6ActualLowerSession AtlasD6GenericStart AtlasD6PolyQ AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor
noncomputable section
abbrev TapePI:=Fin 16→Fin 6→LocalPI
def iEArray (j:Fin 82):LocalPI:=Classical.choose (coeff_pE j)
def iEpArray (j:Fin 82):LocalPI:=Classical.choose (coeff_pEp j)
theorem ev_iEArray (v:Fin 364→ℤ)(j:Fin 82):MvPolynomial.eval v (iEArray j)=eArray (v137 v) j:=by
 apply (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)
 change ((MvPolynomial.eval v (iEArray j):ℤ):ℚ)=(eArray (v137 v) j:ℚ)
 rw [←ev_cast_local]
 have h:localCoeffCast (iEArray j)=liftP (pE AtlasD6GenericStart.vars pR j):=Classical.choose_spec (coeff_pE j)
 rw [h,liftP_eval,pE_eval,evalR,r_exact]
 exact (eArray_exact (v137 v) j).symm
theorem ev_iEpArray (v:Fin 364→ℤ)(j:Fin 82):MvPolynomial.eval v (iEpArray j)=epArray (v137 v) j:=by
 apply (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)
 change ((MvPolynomial.eval v (iEpArray j):ℤ):ℚ)=(epArray (v137 v) j:ℚ)
 rw [←ev_cast_local]
 have h:localCoeffCast (iEpArray j)=liftP (pEp AtlasD6GenericStart.vars pR j):=Classical.choose_spec (coeff_pEp j)
 rw [h,liftP_eval,pEp_eval,evalR,r_exact]
 exact (epArray_exact (v137 v) j).symm
def centerConvI (s:Fin 4→LocalPI)(x y:TapePI)(q:Fin 16):Fin 6→LocalPI:=
 ∑ a:Fin 16,∑ b:Fin 16,multiC s (bit a) (bit b) (bit q) • newMul (x a) (y b)
def evalTape (v:Fin 364→ℤ)(x:TapePI):TapeInt:=fun j i=>MvPolynomial.eval v (x j i)
theorem ev_multiC (v:Fin 364→ℤ)(s:Fin 4→LocalPI)(a b q:Fin 16):
 MvPolynomial.eval v (multiC s (bit a) (bit b) (bit q))=multiC (MvPolynomial.eval v∘s) (bit a) (bit b) (bit q):=by
 unfold multiC
 rw [map_prod]
 apply Finset.prod_congr rfl
 intro j hj
 unfold AtlasMaskTensor.C
 split_ifs <;> simp
theorem ev_centerConvI (v:Fin 364→ℤ)(s:Fin 4→LocalPI)(x y:TapePI):
 evalTape v (centerConvI s x y)=centerConvInt (MvPolynomial.eval v∘s) (evalTape v x) (evalTape v y):=by
 funext q i
 unfold evalTape centerConvI centerConvInt
 simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,ev_multiC]
 apply Finset.sum_congr rfl
 intro a ha
 apply Finset.sum_congr rfl
 intro b hb
 rw [show MvPolynomial.eval v (newMul (x a) (y b) i)=newMul (MvPolynomial.eval v∘x a) (MvPolynomial.eval v∘y b) i from congrFun (newMul_map (MvPolynomial.eval v) (x a) (y b)) i]
 rfl
def iUnitTape:TapePI:=fun k=>if k=0 then AtlasSix.one6 else 0
def iPowersAux (s:Fin 4→LocalPI)(x:TapePI):Nat→TapePI
 | 0=>iUnitTape
 | n+1=>centerConvI s (iPowersAux s x n) x
theorem ev_iPowersAux (v:Fin 364→ℤ)(s:Fin 4→LocalPI)(x:TapePI)(n:Nat):
 evalTape v (iPowersAux s x n)=powersInt (MvPolynomial.eval v∘s) (evalTape v x) n:=by
 induction n with
 | zero =>
   funext j i
   simp only [iPowersAux,powersInt,iUnitTape,unitInt,evalTape]
   split_ifs
   · exact congrFun (one6_map (MvPolynomial.eval v)) i
   · simp
 | succ n ih=>rw [iPowersAux,powersInt,ev_centerConvI,ih]
def iPowers (j:Fin 82):TapePI:=iPowersAux iSigma (iGamma•iA) j.val
theorem ev_iPowers (v:Fin 364→ℤ)(j:Fin 82):evalTape v (iPowers j)=intPowers (v137 v) j:=by
 unfold iPowers intPowers
 rw [ev_iPowersAux]
 have hs:MvPolynomial.eval v∘iSigma=sigmaInt (v137 v):=funext (ev_iSigma v)
 have hx:evalTape v (iGamma•iA)=gammaInt (v137 v)•newA (v137 v):=by
   funext k i
   simp [evalTape,Pi.smul_apply,smul_eq_mul,ev_iGamma]
   exact Or.inl (ev_iVar v (aIdx k i))
 rw [hs,hx]
def evIntPI (e:Fin 82→LocalPI)(c:LocalPI)(p:Fin 82→TapePI):TapePI:=∑ j:Fin 82,(e j*c^(81-j.val))•p j
theorem ev_evIntPI (v:Fin 364→ℤ)(e:Fin 82→LocalPI)(c:LocalPI)(p:Fin 82→TapePI):
 evalTape v (evIntPI e c p)=evInt (MvPolynomial.eval v∘e) (MvPolynomial.eval v c) (fun j=>evalTape v (p j)):=by
 funext k i
 simp [evIntPI,evInt,evalTape,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,Function.comp_def]
def iU:TapePI:=evIntPI iEArray iC iPowers
def iUt:TapePI:=evIntPI iEpArray iC iPowers
theorem ev_iU (v:Fin 364→ℤ):evalTape v iU=UInteger (v137 v):=by
 unfold iU UInteger
 rw [ev_evIntPI,ev_iC,show MvPolynomial.eval v∘iEArray=eArray (v137 v) from funext (ev_iEArray v)]
 simp_rw [ev_iPowers]
theorem ev_iUt (v:Fin 364→ℤ):evalTape v iUt=UtInteger (v137 v):=by
 unfold iUt UtInteger
 rw [ev_evIntPI,ev_iC,show MvPolynomial.eval v∘iEpArray=epArray (v137 v) from funext (ev_iEpArray v)]
 simp_rw [ev_iPowers]
def iDevUt:Fin 6→LocalPI:=fun i=>∑ j:Fin 16,iAct j*iUt j i
def iH:Fin 6→LocalPI:=iC^80 • (iJ+iVar 136 • iBar)+newMul iBar iDevUt
theorem ev_iDevUt (v:Fin 364→ℤ):MvPolynomial.eval v∘iDevUt=devTapInt (tInput (v137 v)) (UtInteger (v137 v)):=by
 funext i
 unfold iDevUt devTapInt
 simp only [Function.comp_apply,map_sum,map_mul,ev_iAct]
 apply Finset.sum_congr rfl
 intro j hj
 rw [show MvPolynomial.eval v (iUt j i)=UtInteger (v137 v) j i from congrArg (fun W:TapeInt=>W j i) (ev_iUt v)]
theorem ev_iH (v:Fin 364→ℤ):MvPolynomial.eval v∘iH=HInteger (v137 v):=by
 funext i
 unfold iH HInteger
 simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_pow,ev_iC,ev_iVar]
 have hj:=congrFun (ev_iJ v) i
 have hb:=congrFun (ev_iBar v) i
 change MvPolynomial.eval v (iJ i)=_ at hj
 change MvPolynomial.eval v (iBar i)=_ at hb
 rw [hj,hb,show MvPolynomial.eval v (newMul iBar iDevUt i)=newMul (MvPolynomial.eval v∘iBar) (MvPolynomial.eval v∘iDevUt) i from congrFun (newMul_map (MvPolynomial.eval v) iBar iDevUt) i,
   ev_iBar,ev_iDevUt]
#print axioms ev_iPowers
#print axioms ev_iU
#print axioms ev_iUt
#print axioms ev_iH
end
end AtlasD6CoefficientActual


