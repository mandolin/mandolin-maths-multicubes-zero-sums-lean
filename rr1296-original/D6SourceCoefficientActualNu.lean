import D6SourceCoefficientActualRel
import D6SourceCoefficientCofTapes
set_option linter.all false
namespace AtlasD6CoefficientActual
open AtlasD6NuCombine AtlasD6PhysicalPairLaw MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyNu AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap AtlasD6DnormMap D6ActualJbase AtlasD6RelativeMap AtlasD6NuRead AtlasD6ActualIntegerNu AtlasD6PolyCof
noncomputable section
theorem centeredP_smul (c:WP364)(hc:c∈intOrderP)(a:Fin 16→WP364)(ha:CenteredP a):CenteredP (c•a):=by
 obtain ⟨b,hb,rfl⟩:=ha
 refine ⟨c•b,fun j=>intOrderP.mul_mem hc (hb j),?_⟩
 exact (emb_smul _ c 4 b).symm
theorem actualRelP_mem:CenteredP (workMap liftP∘pRel):=by
 refine ⟨centerL dCenterP 4 (fun k=>intEncP (iU k)),?_,actualRelP_center⟩
 exact centerL_mem_lt intOrderP dCenterP 4 dCenterP_mem _ (fun i=>⟨_,rfl⟩)
theorem actualCCP_center:CenteredP (workMap liftP∘pCC):=by
 unfold pCC
 rw [AtlasD6RelativeMap.smul_map,work_enc,bar_map]
 exact centeredP_smul _ actualBarNormP_mem _ actualRelP_mem
theorem pNu_physical_relation (X:Fin 16→AtlasD6PolyNu.WP):
 liftP (16*pNu X)=decode (16*mulAt (fun j=>4*dCenterP j+1) 4 (workMap liftP∘pCC) (workMap liftP∘X) 0) 0:=by
 apply coeff_eq_of_eval
 intro v
 rw [liftP_eval,map_mul,map_ofNat,evalNu]
 have hD:workMap (ev v)∘(fun j=>4*dCenterP j+1)=(normInputs (embed (v137 v))).2.1:=by
   funext j
   rw [Function.comp_apply,←scalarDelta_source,←work_scalar,work_lift_eval]
   exact congrFun (evalD (v137 v)) j
 have hC:workMap (ev v)∘(workMap liftP∘pCC)=Cphysical (v137 v):=by
   funext j
   rw [Function.comp_apply,Function.comp_apply,work_lift_eval]
   exact congrFun (evalCC (v137 v)) j
 have hX:workMap (ev v)∘(workMap liftP∘X)=workMap (readEval (embed (v137 v)))∘X:=by
   funext j
   exact work_lift_eval v (X j)
 rw [show ev v (decode (16*mulAt (fun j=>4*dCenterP j+1) 4 (workMap liftP∘pCC) (workMap liftP∘X) 0) 0)=
    decode (workMap (ev v) (16*mulAt (fun j=>4*dCenterP j+1) 4 (workMap liftP∘pCC) (workMap liftP∘X) 0)) 0 from (congrFun (work_decode _ _) 0).symm,
   map_mul,map_ofNat,show workMap (ev v) (mulAt (fun j=>4*dCenterP j+1) 4 (workMap liftP∘pCC) (workMap liftP∘X) 0)=_ from congrFun (mulAt_map (workMap (ev v)) (fun j=>4*dCenterP j+1) 4 (workMap liftP∘pCC) (workMap liftP∘X)) 0,
   hD,hC,hX,decode_num16]
 unfold Nu
 rw [nu_read]
 rfl
theorem coeff_scaledNu (X:Fin 16→AtlasD6PolyNu.WP)(h:CenteredP (workMap liftP∘X)):hasIntegralCoeffs (liftP (16*pNu X)):=by
 obtain ⟨a,ha,hA⟩:=h
 obtain ⟨c,hc,hC⟩:=actualCCP_center
 rw [pNu_physical_relation,hA,hC]
 exact decodeP0_mem _ (scaledProductP_generic c a hc ha)
#print axioms actualCCP_center
#print axioms pNu_physical_relation
#print axioms coeff_scaledNu
end
end AtlasD6CoefficientActual

