import D6SourceSevenGammaModuliActual
import D6SourceSevenUnit2DAGPosFinal
import D6SourceSevenUnit2DAGNegFinal
import D6SourceSevenLocalCompiler
import D6SourceSevenCRTCommon
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface
variable {R:Type*}[CommRing R]
theorem secTriple_dvd_scale (s:R)(A L1 L2 W:Fin 5→R)(hw:∀j,s∣W j)(j:Fin 5):s^8∣secTriple A L1 L2 W j:=by
 classical
 choose q hq using hw
 have he:W=fun j=>s*q j:=funext hq
 rw [he,secTriple_scale]
 exact ⟨secTriple A L1 L2 q j,rfl⟩
theorem intK_dvd_of_prime_powers (g:R)(h2:(2:R)^152∣g)(h3:(3:R)^40∣g):
 (2:R)^152*3^40∣g:=by
 have hc:IsCoprime (2:R) 3:=⟨-1,1,by ring⟩
 exact hc.pow_left.pow_right.mul_dvd h2 h3
theorem rawK_from_seed_div (A L1 L2 W:Fin 5→R)(h2:∀j,(2:R)^19∣W j)(h3:∀j,(3:R)^5∣W j)(j:Fin 5):
 ((2:R)^152*3^40)∣secTriple A L1 L2 W j:=by
 apply intK_dvd_of_prime_powers
 · simpa only [←pow_mul] using secTriple_dvd_scale ((2:R)^19) A L1 L2 W h2 j
 · simpa only [←pow_mul] using secTriple_dvd_scale ((3:R)^5) A L1 L2 W h3 j
noncomputable local instance sgFixedCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
theorem sgFixedK_cancel (i:Fin 7)(e:Nat)(g:SevenGammaR)(h:(2:SevenGammaR)^152*3^40∣(sgMods i)^e*g):
 (2:SevenGammaR)^152*3^40∣g:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : Fact (Nat.Prime 2):=⟨by decide⟩
 letI : Fact (Nat.Prime 3):=⟨by decide⟩
 letI : IsDomain (GammaInterface (Fin 149) (ZMod 2)):=primeResidueInterface_domain _ 2
 letI : IsDomain (GammaInterface (Fin 149) (ZMod 3)):=primeResidueInterface_domain _ 3
 have hn2:gammaReduce (Fin 149) 2 ((sgMods i)^e)≠0:=by
   rw [map_pow]
   exact pow_ne_zero (a:=gammaReduce (Fin 149) 2 (sgMods i)) e (sgMods_prime_nonzero 2 i)
 have hn3:gammaReduce (Fin 149) 3 ((sgMods i)^e)≠0:=by
   rw [map_pow]
   exact pow_ne_zero (a:=gammaReduce (Fin 149) 3 (sgMods i)) e (sgMods_prime_nonzero 3 i)
 have h2:(2:SevenGammaR)^152∣(sgMods i)^e*g:=dvd_trans (dvd_mul_right _ _) h
 have h3:(3:SevenGammaR)^40∣(sgMods i)^e*g:=dvd_trans (dvd_mul_left _ _) h
 have ha:=interface_gauss_cancel (Fin 149) 2 152 ((sgMods i)^e) g hn2 h2
 have hb:=interface_gauss_cancel (Fin 149) 3 40 ((sgMods i)^e) g hn3 h3
 exact intK_dvd_of_prime_powers g ha hb
theorem sgLocalFixedK (i:Fin 7)(e:Nat)(localQ raw:SevenGammaR)
 (hq:(sgMods i)^e*localQ=raw)(hraw:(2:SevenGammaR)^152*3^40∣raw):
 (2:SevenGammaR)^152*3^40∣localQ:=by
 apply sgFixedK_cancel i e
 rw [hq]
 exact hraw
#print axioms secTriple_dvd_scale
#print axioms rawK_from_seed_div
#print axioms sgFixedK_cancel
#print axioms sgLocalFixedK
end AtlasD6SevenActual

