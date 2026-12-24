import D6SourceCoefficientActualStartupPhys
import D6SourceCoefficientCofSpectrum
set_option linter.all false
namespace AtlasD6CoefficientActual
open D6ActualJbase AtlasD6StartMap AtlasD6ActualSpectrumPair MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyTape AtlasD6PolyW AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6ActualIntegerSpectral AtlasD6PhysicalProduction
noncomputable section
def iWeighted (n:Nat)(co:Fin (n+1)→LocalPI):TapePI:=
 ∑ j:Fin (n+1),(co j*iC^(n-j.val)) • iPowersAux iSigma (iGamma•iA) j.val
theorem ev_iWeighted (v:Fin 364→ℤ)(n:Nat)(co:Fin (n+1)→LocalPI):
 evalTape v (iWeighted n co)=centeredWeight (v137 v) n (MvPolynomial.eval v∘co):=by
 funext k i
 unfold iWeighted centeredWeight evalTape
 simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,map_pow,Function.comp_apply,ev_iC]
 apply Finset.sum_congr rfl
 intro j hj
 congr 1
 have h:=ev_iPowersAux v iSigma (iGamma•iA) j.val
 have hs:MvPolynomial.eval v∘iSigma=sigmaInt (v137 v):=funext (ev_iSigma v)
 have hx:evalTape v (iGamma•iA)=gammaInt (v137 v)•newA (v137 v):=by
   funext k i
   simp [evalTape,Pi.smul_apply,smul_eq_mul,ev_iGamma]
   exact Or.inl (ev_iVar v (aIdx k i))
 rw [hs,hx] at h
 exact congrArg (fun W:TapeInt=>W k i) h
theorem coeff_pTape_center (n:Nat)(co:Fin (n+1)→AtlasD6GenericStart.P)(coI:Fin (n+1)→LocalPI)
 (hc:∀j,localCoeffCast (coI j)=liftP (co j))(m:Fin 16):
 workMap liftP (pTape n co m)=centerEmbed (scalar (MvPolynomial.C (1/2:ℚ):PP)) 4 (fun k=>intEncP (iWeighted n coI k)) m:=by
 apply work_grid_ext
 intro v
 rw [work_lift_eval]
 have h:=congrFun (AtlasD6PolyTape.evalTape (v137 v) n co) m
 change workMap (readEval (embed (v137 v))) (pTape n co m)=_ at h
 rw [h]
 have hc' : readEval (embed (v137 v))∘co=fun j=>((MvPolynomial.eval v (coI j):ℤ):ℚ):=by
   funext j
   change readEval (embed (v137 v)) (co j)=_
   rw [←liftP_eval,←hc,ev_cast_local]
 rw [hc']
 unfold T
 rw [weighted_int,embed_enc]
 have hh:=congrFun (centerEmb_map (workMap (ev v)) (scalar (MvPolynomial.C (1/2:ℚ):PP)) 4 (fun k=>intEncP (iWeighted n coI k))) m
 change workMap (ev v) (centerEmbed (scalar (MvPolynomial.C (1/2:ℚ):PP)) 4 (fun k=>intEncP (iWeighted n coI k)) m)=_ at hh
 rw [hh,work_scalar,halfP_eval]
 have hu:workMap (ev v)∘(fun k=>intEncP (iWeighted n coI k))=fun k=>intEnc (centeredWeight (v137 v) n (MvPolynomial.eval v∘coI) k):=by
   funext k
   rw [Function.comp_apply,eval_intEncP]
   exact congrArg intEnc (congrFun (ev_iWeighted v n coI) k)
 exact congrArg (fun A:Fin 16→W=>centerEmbed (scalar (1/2:ℚ)) 4 A m) hu.symm
def CenteredP (x:Fin 16→WP364):Prop:=∃ a:Fin 16→WP364,(∀j,a j∈intOrderP) ∧ x=centerEmbed (scalar (MvPolynomial.C (1/2:ℚ):PP)) 4 a
theorem coeff_W0_center : CenteredP (workMap liftP∘tapeW0):=by
 refine ⟨fun k=>intEncP (iWeighted 80 iW0 k),fun j=>⟨_,rfl⟩,?_⟩
 funext j
 exact coeff_pTape_center _ _ _ coeff_iW0 j
theorem coeff_W1_center (j:Fin 4):CenteredP (workMap liftP∘tapeW1 j):=by
 refine ⟨fun k=>intEncP (iWeighted 80 (iW1 j) k),fun j=>⟨_,rfl⟩,?_⟩
 funext k
 exact coeff_pTape_center _ _ _ (coeff_iW1 j) k
theorem coeff_W2_center (j:Fin 4):CenteredP (workMap liftP∘tapeW2 j):=by
 refine ⟨fun k=>intEncP (iWeighted 80 (iW2 j) k),fun j=>⟨_,rfl⟩,?_⟩
 funext k
 exact coeff_pTape_center _ _ _ (coeff_iW2 j) k
theorem coeff_W3_center (j:Fin 4):CenteredP (workMap liftP∘tapeW3 j):=by
 refine ⟨fun k=>intEncP (iWeighted 80 (iW3 j) k),fun j=>⟨_,rfl⟩,?_⟩
 funext k
 exact coeff_pTape_center _ _ _ (coeff_iW3 j) k
theorem coeff_S1_center (j:Fin 4):CenteredP (workMap liftP∘tapeS1 j):=by
 refine ⟨fun k=>intEncP (iWeighted 79 (iS1 j) k),fun j=>⟨_,rfl⟩,?_⟩
 funext k
 exact coeff_pTape_center _ _ _ (coeff_iS1 j) k
theorem coeff_S2_center (j:Fin 4):CenteredP (workMap liftP∘tapeS2 j):=by
 refine ⟨fun k=>intEncP (iWeighted 79 (iS2 j) k),fun j=>⟨_,rfl⟩,?_⟩
 funext k
 exact coeff_pTape_center _ _ _ (coeff_iS2 j) k
#print axioms coeff_pTape_center
#print axioms coeff_W0_center
#print axioms coeff_S2_center
end
end AtlasD6CoefficientActual

