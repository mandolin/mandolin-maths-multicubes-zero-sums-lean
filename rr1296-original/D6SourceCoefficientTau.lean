import D6SourceCoefficientActual3B
import D6CleanActualIntegerTau
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyNu AtlasD6PolyJ AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap D6ActualJbase AtlasD6RelativeMap AtlasD6PolyCof AtlasD6PolyTape AtlasD6PhysicalTau AtlasD6ActualIntegerTau
noncomputable section
theorem coeff_root_mem (j:Fin 4)(i:Fin 16):rationalWP (rootC j i:ℚ)∈intOrderP:=by
 have h:rationalWP (rootC j i:ℚ)=scalar (localCoeffCast (MvPolynomial.C (rootC j i))) :=by
   simp [rationalWP,localCoeffCast,scalar_eq_hom]
 rw [h]
 exact scalarP_mem _
theorem centeredP_root (j:Fin 4):CenteredP (rootTape (S:=WP364) j):=by
 refine ⟨fun i=>rationalWP (rootC j i:ℚ),coeff_root_mem j,?_⟩
 funext i
 change (if i=mark j then 1 else 0)=centerEmbed (rationalWP (1/2)) 4 (fun k=>rationalWP (rootC j k:ℚ)) i
 rw [center_array16 rationalWP]
 simp_rw [←map_mul,←map_sum]
 rw [rootC_check]
 split_ifs <;> simp
theorem centeredP_mul (X Y:Fin 16→WP364)(hx:CenteredP X)(hy:CenteredP Y):CenteredP (mulAt (fun j=>4*dCenterP j+1) 4 X Y):=by
 obtain ⟨a,ha,rfl⟩:=hx
 obtain ⟨b,hb,rfl⟩:=hy
 let s:Nat→WP364:=fun i=>if i<4 then dCenterP i else 0
 have hs:∀ i,s i∈intOrderP:=by intro i;unfold s;split_ifs with h;exact dCenterP_mem i h;exact intOrderP.zero_mem
 refine ⟨centerMul dCenterP 4 a b,?_,?_⟩
 · intro j
   rw [centerMul_congr dCenterP s 4 (fun i hi=>by simp [s,hi])]
   exact centerMul_mem intOrderP s hs 4 a b ha hb j
 · rw [mul_transport _ halfWP_eq]
theorem coeff_tt (j:Fin 4)(X:Fin 16→AtlasD6PolyNu.WP)(h:CenteredP (workMap liftP∘X)):CenteredP (workMap liftP∘ptt j X):=by
 unfold ptt tauTape
 rw [mulAt_map]
 have hd:workMap liftP∘pD=fun i=>4*dCenterP i+1:=by
   funext i;simp only [Function.comp_apply,pD,work_scalar,scalarDelta_source]
 rw [hd,show workMap liftP∘rootTape (S:=AtlasD6PolyNu.WP) j=rootTape (S:=WP364) j from funext (fun i=>by simp [Function.comp_def,rootTape])]
 exact centeredP_mul _ _ (centeredP_root j) h
theorem coeff_ss (j:Fin 4)(X:Fin 16→AtlasD6PolyNu.WP)(h:CenteredP (workMap liftP∘X)):CenteredP (workMap liftP∘pss j X):=by
 unfold pss
 apply coeff_liftSmul _ _ _ h
 unfold pD
 rw [work_scalar,scalarDelta_source]
 exact intOrderP.add_mem (intOrderP.mul_mem (natP_mem 4) (dCenterP_mem j.val j.isLt)) intOrderP.one_mem
#print axioms centeredP_root
#print axioms coeff_tt
#print axioms coeff_ss
end
end AtlasD6CoefficientActual

