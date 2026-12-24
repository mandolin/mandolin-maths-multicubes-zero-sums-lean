import D6SourceSevenGammaModuliActual
import D6SourceSevenGammaWeighted
import D6SourceSevenLocalCompiler
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial AtlasD6SevenInterface
variable {R:Type*}[CommRing R][IsDomain R][UniqueFactorizationMonoid R]
theorem interface_relation (P:R):nGen P*qGen P=baseGen P P:=by
 have he:Ideal.Quotient.mk (Ideal.span {rel P}) (rel P)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
 unfold rel at he
 rw [map_sub,map_mul,sub_eq_zero] at he
 exact he
noncomputable def baseHom (P:R):R→+*ringOf P:=(Ideal.Quotient.mk _).comp (Polynomial.C.comp Polynomial.C)
theorem baseHom_gen (P a:R):baseHom P a=baseGen P a:=rfl
noncomputable local instance sgGammaLocalCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
noncomputable def sgH:SevenGammaR:=baseGen (gammaP (Fin 149) ℤ) (MvPolynomial.X (Sum.inl (0:Fin 3)))
noncomputable def sgS:SevenGammaR:=baseGen (gammaP (Fin 149) ℤ) (MvPolynomial.X (Sum.inl (1:Fin 3)))
noncomputable def sgZ:SevenGammaR:=baseGen (gammaP (Fin 149) ℤ) (MvPolynomial.X (Sum.inl (2:Fin 3)))
theorem map_gammaP_int {T:Type*}[CommRing T](f:MvPolynomial (Fin 3⊕Fin 149) ℤ→+*T):
 f (gammaP (Fin 149) ℤ)=4*(f (MvPolynomial.X (Sum.inl (2:Fin 3))))^3-(f (MvPolynomial.X (Sum.inl (1:Fin 3))))^6+(f (MvPolynomial.X (Sum.inl (0:Fin 3))))^6:=by simp [gammaP,map_ofNat]
theorem sgRelation:4*sgZ^3-sgS^6+sgH^6=sgN*sgQ:=by
 have h:=interface_relation (gammaP (Fin 149) ℤ)
 have hf:=map_gammaP_int (baseHom (gammaP (Fin 149) ℤ))
 change baseGen (gammaP (Fin 149) ℤ) (gammaP (Fin 149) ℤ)=4*sgZ^3-sgS^6+sgH^6 at hf
 rw [hf] at h
 exact h.symm
theorem sgH_nonzero:sgH≠0:=by
 have h:N_eval sgH=1:=by unfold N_eval sgH;rw [interfaceEval_base];simp [N_eval_base,N_eval_val]
 intro hz
 rw [hz,map_zero] at h
 contradiction
def S_eval_val (i:Fin 3⊕Fin 149):ℤ:=if i=Sum.inl (1:Fin 3) then 1 else 0
noncomputable def S_eval_base:MvPolynomial (Fin 3⊕Fin 149) ℤ→+*ℤ:=MvPolynomial.eval S_eval_val
theorem S_eval_base_gammaP:S_eval_base (gammaP (Fin 149) ℤ)= -1:=by simp [S_eval_base,S_eval_val,gammaP]
noncomputable def S_eval:SevenGammaR→+*ℤ:=interfaceEval (gammaP (Fin 149) ℤ) S_eval_base 1 (-1) (by rw [S_eval_base_gammaP];ring)
theorem sgS_nonzero:sgS≠0:=by
 have h:S_eval sgS=1:=by unfold S_eval sgS;rw [interfaceEval_base];simp [S_eval_base,S_eval_val]
 intro hz
 rw [hz,map_zero] at h
 contradiction
noncomputable def sgLamGamma:SevenGammaR:=
 sgTail 126*sgMods 0*(sgMods 1)^2*sgMods 2*sgMods 3*sgMods 4*sgMods 5*128*9
theorem sgLamGamma_eval:N_eval sgLamGamma=1152:=by
 unfold sgLamGamma
 have ht:N_eval (sgTail 126)=1:=by rw [N_eval_tail];decide
 have h128:N_eval (128:SevenGammaR)=128:=N_eval_nat 128
 have h9:N_eval (9:SevenGammaR)=9:=N_eval_nat 9
 simp only [map_mul,map_pow,sgMods_eval,ht,h128,h9]
 norm_num
theorem sgLamGamma_nonzero:sgLamGamma≠0:=by
 intro h
 have hv:=sgLamGamma_eval
 rw [h,map_zero] at hv
 norm_num at hv
theorem sgGammaV_nonzero:sgTail 93≠0:=by
 intro h
 have hv:N_eval (sgTail 93)=1:=by rw [N_eval_tail];decide
 rw [h,map_zero] at hv
 contradiction
noncomputable def gammaActualSeedCoeff {A:Type*}[CommRing A](lam S H Z n Q v0 aa bb ee h:A)(sh:Fin 8→Polynomial A):Fin 5→Polynomial A:=
 let row:=gammaWeightedRow lam S H Z v0 aa bb ee h sh
 let U:=row 0
 let V:=row 1
 let a:=row 2
 let b:=row 3
 let e:=row 4
 let s:=row 5
 let t:=row 6
 let h:=row 7
 let d:=gammaWeightedD4 lam Q n v0 U V
 let D:=faceD U V a b e s
 let m:=t*t+U*V*h*h
 let L:=faceL U V d m e s
 let f0:=faceF0 U V a b e s L
 let g0:=faceG0 U V a b e s L
 seedFace U V t h d m D f0 (D*a) (D*e) g0 (D*b) (D*s)
noncomputable def sgGammaLocalSeed(sh:Fin 8→SevenGammaR[X]):Fin 5→SevenGammaR[X]:=
 gammaActualSeedCoeff sgLamGamma sgS sgH sgZ sgN sgQ (sgTail 93) (sgTail 94) (sgTail 95) (sgTail 96) (sgTail 97) sh
theorem sgGammaSeed_X2 (sh:Fin 8→SevenGammaR[X])(j:Fin 5):X^2∣sgGammaLocalSeed sh j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 have hv:sgLamGamma*sgH^2*sgTail 93≠0:=mul_ne_zero (mul_ne_zero sgLamGamma_nonzero (pow_ne_zero _ sgH_nonzero)) sgGammaV_nonzero
 have hj:sgLamGamma*sgS*sgH*sgTail 93≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero sgLamGamma_nonzero sgS_nonzero) sgH_nonzero) sgGammaV_nonzero
 exact gammaWeighted_seed_order2 sgLamGamma sgS sgH sgZ sgN sgQ (sgTail 93) (sgTail 94) (sgTail 95) (sgTail 96) (sgTail 97) sh sgRelation hv hj j
theorem sgGamma_local_order16 (sh:Fin 8→SevenGammaR[X])(A L1 L2:Fin 5→SevenGammaR[X])(j:Fin 5):
 X^16∣secTriple A L1 L2 (sgGammaLocalSeed sh) j:=by
 classical
 choose q hq using sgGammaSeed_X2 sh
 rw [local_seed_cut A L1 L2 (sgGammaLocalSeed sh) q X 2 (funext hq)]
 exact ⟨secTriple A L1 L2 q j,rfl⟩
#print axioms sgRelation
#print axioms sgH_nonzero
#print axioms sgS_nonzero
#print axioms sgLamGamma_eval
#print axioms sgGammaSeed_X2
#print axioms sgGamma_local_order16
end AtlasD6SevenActual

