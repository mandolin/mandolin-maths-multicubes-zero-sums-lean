import D6SourceSevenGammaInterfaceGauss
import D6SourceE17Forward
import D6SourceSevenNlocalContact
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface
abbrev SevenGammaR:=GammaInterface (Fin 149) ℤ
noncomputable def sgTail (i:Fin 149):SevenGammaR:=baseGen (gammaP (Fin 149) ℤ) (MvPolynomial.X (Sum.inr i))
noncomputable def sgN:SevenGammaR:=nGen (gammaP (Fin 149) ℤ)
noncomputable def sgQ:SevenGammaR:=qGen (gammaP (Fin 149) ℤ)
def sourceModulusE17 {R:Type*}[CommRing R](t:Fin 149→R)(off:Nat):R:=
 let p:Nat→R:=fun i=>t (Fin.ofNat 149 (off+i))
 (AtlasD6E17.actual (p 0,p 1,p 2) (p 3) (p 4) (fun i=>p (5+i.val)) (p 10) (p 11) (p 12) (p 13) (p 14) (p 15) (p 16)).1
theorem eval_sourceModulusE17 {R T:Type*}[CommRing R][CommRing T](f:R→+*T)(t:Fin 149→R)(off:Nat)
 (hq:f (t (Fin.ofNat 149 (off+10)))=1)(hb:f (t (Fin.ofNat 149 (off+11)))=0)(hc:f (t (Fin.ofNat 149 (off+12)))=1):
 f (sourceModulusE17 t off)=1:=by
 unfold sourceModulusE17 AtlasD6E17.actual AtlasD6E17.rawM
 dsimp only
 simp only [map_add,map_mul,map_sub,map_ofNat,hq,hb,hc,mul_zero,zero_mul,one_mul,sub_zero]
def N_actual_mask_prod {R:Type*}[CommRing R](t:Fin 149→R)(n:R):R:=
 t 121*sourceModulusE17 t 0*sourceModulusE17 t 17*t 46*t 47*t 48*n*128*9
noncomputable def N_actual_generic_scalar:SevenGammaR:=
 NlocalScalar (N_actual_mask_prod sgTail sgN) (sgTail 57) (sgTail 58) (sgTail 60) (sgTail 62) (sgTail 64) (sgTail 69)
def N_eval_val (i:Fin 3⊕Fin 149):ℤ:=match i with
 | Sum.inl j=>if j=0 then 1 else 0
 | Sum.inr j=>if j=11 ∨ j=28 then 0 else 1
noncomputable def N_eval_base:MvPolynomial (Fin 3⊕Fin 149) ℤ→+*ℤ:=MvPolynomial.eval N_eval_val
theorem N_eval_base_gammaP:N_eval_base (gammaP (Fin 149) ℤ)=1:=by simp [N_eval_base,N_eval_val,gammaP]
noncomputable def N_eval:SevenGammaR→+*ℤ:=interfaceEval (gammaP (Fin 149) ℤ) N_eval_base 1 1 (by rw [N_eval_base_gammaP];ring)
theorem N_eval_tail (j:Fin 149):N_eval (sgTail j)=if j=11∨j=28 then 0 else 1:=by
 unfold N_eval sgTail
 rw [interfaceEval_base]
 simp [N_eval_base,N_eval_val]
theorem N_eval_n:N_eval sgN=1:=interfaceEval_n _ _ _ _ _
theorem N_eval_nat (n:Nat):N_eval (n:SevenGammaR)=(n:ℤ):=map_natCast (R:=SevenGammaR) N_eval n
theorem N_eval_lambda:N_eval (N_actual_mask_prod sgTail sgN)=1152:=by
 unfold N_actual_mask_prod
 rw [map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul]
 rw [eval_sourceModulusE17 N_eval sgTail 0,eval_sourceModulusE17 N_eval sgTail 17]
 all_goals simp [N_eval_tail,N_eval_n,map_ofNat,N_eval_nat] <;> norm_num
 have h128:N_eval (128:SevenGammaR)=128:=N_eval_nat 128
 have h9:N_eval (9:SevenGammaR)=9:=N_eval_nat 9
 rw [h128,h9] <;> norm_num
theorem N_eval_scalar_nonzero:N_actual_generic_scalar≠0:=by
 have he:N_eval N_actual_generic_scalar≠0:=by
   unfold N_actual_generic_scalar NlocalScalar NstripD0
   have h57:N_eval (sgTail 57)=1:=by rw [N_eval_tail];decide
   have h58:N_eval (sgTail 58)=1:=by rw [N_eval_tail];decide
   have h60:N_eval (sgTail 60)=1:=by rw [N_eval_tail];decide
   have h62:N_eval (sgTail 62)=1:=by rw [N_eval_tail];decide
   have h64:N_eval (sgTail 64)=1:=by rw [N_eval_tail];decide
   have h69:N_eval (sgTail 69)=1:=by rw [N_eval_tail];decide
   have h10368:N_eval (10368:SevenGammaR)=10368:=N_eval_nat 10368
   have h96:N_eval (96:SevenGammaR)=96:=N_eval_nat 96
   have h2:N_eval (2:SevenGammaR)=2:=N_eval_nat 2
   have h4:N_eval (4:SevenGammaR)=4:=N_eval_nat 4
   simp only [map_mul,map_pow,map_neg,map_add,N_eval_lambda,h57,h58,h60,h62,h64,h69,h10368,h96,h2,h4]
   norm_num
 intro h
 exact he (by rw [h,map_zero])
theorem charZero_of_int_eval {R:Type*}[CommRing R](f:R→+*ℤ):CharZero R:=by
 constructor
 intro m n h
 have hz:=congrArg f h
 simp only [map_natCast] at hz
 exact_mod_cast hz
theorem SevenGammaCharZero:CharZero SevenGammaR:=charZero_of_int_eval (R:=SevenGammaR) N_eval
#print axioms eval_sourceModulusE17
#print axioms N_eval_lambda
#print axioms N_eval_scalar_nonzero
#print axioms SevenGammaCharZero
end AtlasD6SevenActual



