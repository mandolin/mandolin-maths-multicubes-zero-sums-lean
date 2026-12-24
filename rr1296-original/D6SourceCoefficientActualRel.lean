import D6SourceCoefficientActualNorm
import D6SourceCoefficientPhysicalBar
import D6CleanPolyNu
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyNu AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap AtlasD6DnormMap D6ActualJbase AtlasD6RelativeMap
noncomputable section
def rationalWP:ℚ→+*WP364:=scalarHom.comp MvPolynomial.C
theorem natP_mem (n:Nat):(n:WP364)∈intOrderP:=by
 induction n with
 | zero=>rw [Nat.cast_zero];exact intOrderP.zero_mem
 | succ n ih=>rw [Nat.cast_succ];exact intOrderP.add_mem ih intOrderP.one_mem
theorem scaledProductP_generic (C Z:Fin 16→WP364)
 (hc:allMem intOrderP 4 C)(hz:allMem intOrderP 4 Z):
 16*mulAt (fun j=>4*dCenterP j+1) 4
  (centerEmbed (scalar (MvPolynomial.C (1/2:ℚ):PP)) 4 C)
  (centerEmbed (scalar (MvPolynomial.C (1/2:ℚ):PP)) 4 Z) 0∈intOrderP:=by
 rw [mul_transport _ halfWP_eq]
 change 16*centerEmbed (rationalWP (1/2)) 4 (centerMul dCenterP 4 C Z) 0∈intOrderP
 rw [centerZero16 rationalWP]
 apply intOrderP.sum_mem
 intro j _
 let s:Nat→WP364:=fun i=>if i<4 then dCenterP i else 0
 have hs:∀i,s i∈intOrderP:=by intro i;unfold s;split_ifs with h;exact dCenterP_mem i h;exact intOrderP.zero_mem
 rw [centerMul_congr dCenterP s 4 (fun i hi=>by simp [s,hi])]
 exact intOrderP.mul_mem (natP_mem _) (centerMul_mem intOrderP s hs 4 C Z hc hz j)
theorem actualRelP_center :workMap liftP∘pRel=
 centerEmbed (scalar (MvPolynomial.C (1/2:ℚ):PP)) 4
   (centerL dCenterP 4 (fun k=>intEncP (iU k))):=by
 unfold pRel
 rw [L_map]
 have hd:workMap liftP∘pD=fun i=>4*dCenterP i+1:=by
   funext i;simp only [Function.comp_apply,pD,work_scalar,scalarDelta_source]
 have hu:workMap liftP∘pUP=centerEmbed (scalar (MvPolynomial.C (1/2:ℚ):PP)) 4 (fun k=>intEncP (iU k)):=funext coeff_pU_phys
 rw [hd,hu,actualL_center _ halfWP_eq]
theorem actualBarNormP_mem:enc (AtlasSix.barOf (vecMap liftP AtlasD6PolyNu.pNorm))∈intOrderP:=by
 unfold AtlasD6PolyNu.pNorm
 rw [←work_decode]
 exact barP_mem _ actualNO_coeff_mem.1
#print axioms scaledProductP_generic
#print axioms actualRelP_center
#print axioms actualBarNormP_mem
end
end AtlasD6CoefficientActual


