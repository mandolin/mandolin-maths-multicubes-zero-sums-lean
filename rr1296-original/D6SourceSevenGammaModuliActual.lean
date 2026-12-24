import D6SourceSevenGammaNScalarActual
import D6SourceSevenUnit3WeightedActual
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface
noncomputable local instance sgRCR : CommRing SevenGammaR := Ideal.Quotient.commRing _
noncomputable def sgMods:Fin 7→SevenGammaR:=
 ![sourceModulusE17 sgTail 0,sgTail 45,sourceModulusE17 sgTail 17,sgTail 46,sgTail 47,sgTail 48,sgN]
theorem sgMods_eval (i:Fin 7):N_eval (sgMods i)=1:=by
 fin_cases i <;> simp [sgMods,N_eval_n,N_eval_tail] <;>
 (apply eval_sourceModulusE17 <;> simp [N_eval_tail])
theorem eval_int_nondvd {A:Type*}[CommRing A](f:A→+*ℤ)(p:Nat)(a:A)(h:¬(p:ℤ)∣f a):¬(p:A)∣a:=by
 rintro ⟨q,rfl⟩
 apply h
 exact ⟨f q,by rw [map_mul,map_natCast]⟩
theorem sgMods_prime_nonzero (p:Nat)[Fact p.Prime](i:Fin 7):
 gammaReduce (Fin 149) p (sgMods i)≠0:=by
 intro h
 have hp:p.Prime:=Fact.out
 have hd:¬(p:ℤ)∣N_eval (sgMods i):=by
   rw [sgMods_eval]
   intro h1
   have hh:p∣1:=by exact_mod_cast h1
   exact hp.not_dvd_one hh
 exact eval_int_nondvd (A:=SevenGammaR) N_eval p _ hd ((gammaReduce_kernel (Fin 149) p _).1 h)
noncomputable def sgLam3:SevenGammaR:=
 sgTail 128*sgMods 0*(sgMods 1)^2*sgMods 2*sgMods 3*sgMods 4*sgMods 5*sgMods 6*128
theorem sgLam3_eval:N_eval sgLam3=128:=by
 unfold sgLam3
 have h128:N_eval (128:SevenGammaR)=128:=N_eval_nat 128
 have ht128:N_eval (sgTail 128)=1:=by rw [N_eval_tail];decide
 simp only [map_mul,map_pow,sgMods_eval,ht128,h128]
 norm_num
theorem N_eval_Unit3_factor:N_eval ((sgTail 112)*(sgLam3*unit3ActualD (sgTail 111) (sgTail 112) (sgTail 114)))=262144:=by
 unfold unit3ActualD unit3A unit3W
 have h111:N_eval (sgTail 111)=1:=by rw [N_eval_tail];decide
 have h112:N_eval (sgTail 112)=1:=by rw [N_eval_tail];decide
 have h114:N_eval (sgTail 114)=1:=by rw [N_eval_tail];decide
 have h16:N_eval (16:SevenGammaR)=16:=N_eval_nat 16
 have h64:N_eval (64:SevenGammaR)=64:=N_eval_nat 64
 have h2:N_eval (2:SevenGammaR)=2:=N_eval_nat 2
 have h1:N_eval (1:SevenGammaR)=1:=N_eval_nat 1
 simp only [map_mul,map_pow,map_sub,map_add,sgLam3_eval,h111,h112,h114,h16,h64,h2,h1]
 norm_num
theorem sgUnit3_factor_nonzero:
 gammaReduce (Fin 149) 3 ((sgTail 112)*(sgLam3*unit3ActualD (sgTail 111) (sgTail 112) (sgTail 114)))≠0:=by
 intro h
 have hd:¬(3:ℤ)∣N_eval ((sgTail 112)*(sgLam3*unit3ActualD (sgTail 111) (sgTail 112) (sgTail 114))):=by rw [N_eval_Unit3_factor];norm_num
 apply eval_int_nondvd (A:=SevenGammaR) N_eval 3 _ hd
 exact (gammaReduce_kernel (Fin 149) 3 _).1 h
theorem sgUnit3_actual_seed_dvd5 (sh:Fin 8→SevenGammaR)(k:Fin 5):
 (3:SevenGammaR)^5∣faceSeedRow (fun j=>u2Weighted sgLam3 (unit3row (sgTail 111) (sgTail 112) (sgTail 113) (sgTail 114) (sgTail 115) (unit3ActualD (sgTail 111) (sgTail 112) (sgTail 114))) j+9*sh j) k:=by
 letI : Fact (Nat.Prime 3):=⟨by decide⟩
 letI : IsDomain (GammaInterface (Fin 149) (ZMod 3)):=primeResidueInterface_domain _ 3
 letI : CharP (GammaInterface (Fin 149) (ZMod 3)) 3:=gammaReduce_residue_char _ 3
 exact unit3Actual_weighted_dvd5_source (R:=SevenGammaR) (T:=GammaInterface (Fin 149) (ZMod 3))
  (gammaReduce _ 3) (gammaReduce_kernel _ 3) sgLam3 (sgTail 111) (sgTail 112) (sgTail 113) (sgTail 114) (sgTail 115) sh sgUnit3_factor_nonzero k
#print axioms sgMods_eval
#print axioms sgMods_prime_nonzero
#print axioms sgUnit3_factor_nonzero
#print axioms sgUnit3_actual_seed_dvd5
end AtlasD6SevenActual


