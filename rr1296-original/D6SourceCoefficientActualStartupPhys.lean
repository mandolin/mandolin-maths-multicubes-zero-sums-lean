import D6SourceCoefficientPhysicalLattice
import D6SourceCoefficientStartupIntTower
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap D6ActualJbase
noncomputable section
theorem vec_lift_eval (v:Fin 364→ℤ)(x:Fin 6→AtlasD6GenericStart.P):
 vecMap (ev v) (vecMap liftP x)=vecMap (readEval (embed (v137 v))) x:=by
 funext i
 exact liftP_eval v (x i)
theorem work_lift_eval (v:Fin 364→ℤ)(x:WorkSix AtlasD6GenericStart.P):
 workMap (ev v) (workMap liftP x)=workMap (readEval (embed (v137 v))) x:=by
 change enc (vecMap (ev v) (decode (enc (vecMap liftP (decode x)))))=enc (vecMap (readEval (embed (v137 v))) (decode x))
 rw [decode_enc,vec_lift_eval]
theorem coeff_pBar_phys:
 workMap liftP (enc (AtlasSix.barOf pX))=intEncP iBar:=by
 apply work_grid_ext
 intro v
 rw [work_lift_eval,eval_intEncP,work_enc,bar_map,evalX,bar_exact,ev_iBar]
 rfl
theorem coeff_pH_phys:workMap liftP (enc pH0)=intEncP iH:=by
 apply work_grid_ext
 intro v
 rw [work_lift_eval,eval_intEncP,work_enc,evalH0,H_exact,ev_iH]
 rfl
theorem halfP_eval (v:Fin 364→ℤ):ev v (C (1/2:ℚ))=1/2:=by simp [ev]
theorem halfWP_eq:2*scalar (C (1/2:ℚ):PP)=1:=by
 apply work_grid_ext
 intro v
 rw [map_mul,map_ofNat,work_scalar,halfP_eval,map_one]
 change 2*scalarHom (1/2:ℚ)=1
 simpa only [map_mul,map_ofNat,map_one] using congrArg (scalarHom:ℚ→+*W) (show (2:ℚ)*(1/2)=1 by norm_num)
theorem coeff_pU_phys (j:Fin 16):
 workMap liftP (enc (pU j))=centerEmbed (scalar (C (1/2:ℚ):PP)) 4 (fun k=>intEncP (iU k)) j:=by
 apply work_grid_ext
 intro v
 rw [work_lift_eval,work_enc,show vecMap (readEval (embed (v137 v))) (pU j)=(exactStart (embed (v137 v))).U j from congrFun (evalU (embed (v137 v))) j,encodeU_center]
 have h:=congrFun (centerEmb_map (workMap (ev v)) (scalar (C (1/2:ℚ):PP)) 4 (fun k=>intEncP (iU k))) j
 change workMap (ev v) (centerEmbed (scalar (C (1/2:ℚ):PP)) 4 (fun k=>intEncP (iU k)) j)=_ at h
 rw [h,work_scalar,halfP_eval]
 have hu:workMap (ev v)∘(fun k=>intEncP (iU k))=fun k=>intEnc (UInteger (v137 v) k):=by
   funext k
   rw [Function.comp_apply,eval_intEncP]
   exact congrArg intEnc (congrFun (ev_iU v) k)
 exact congrArg (fun A:Fin 16→W=>centerEmbed (scalar (1/2:ℚ)) 4 A j) hu.symm
theorem coeff_pT_phys (j:Fin 4):liftP (pT j.val)=2*localCoeffCast (iT j)-1:=by
 apply coeff_eq_of_eval
 intro v
 rw [map_sub,map_mul,map_ofNat,map_one,ev_cast_local,ev_iT,liftP_eval]
 have h:=congrFun (evalT (embed (v137 v))) j.val
 change readEval (embed (v137 v)) (pT j.val)=rawT (embed (v137 v)) j.val at h
 rw [h]
 unfold rawT
 simp only [j.isLt,↓reduceDIte,embed_block,blockInt,if_true,tInput,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
 norm_num
theorem coeff_pN_phys (j:Fin 4):liftP (pN j.val)=4*localCoeffCast (iVar (blockIdx j 1)):=by
 apply coeff_eq_of_eval
 intro v
 rw [map_mul,map_ofNat,ev_cast_local,ev_iVar,liftP_eval]
 have h:=congrFun (evalN (embed (v137 v))) j.val
 change readEval (embed (v137 v)) (pN j.val)=rawN (embed (v137 v)) j.val at h
 rw [h]
 unfold rawN
 simp only [j.isLt,↓reduceDIte,embed_block,blockInt,show (1:Fin 7)≠0 by decide,if_false,if_true,Int.cast_mul,Int.cast_ofNat]
theorem coeff_pDelta_phys (j:Fin 4):liftP (pDelta j.val)=4*localCoeffCast (iSigma j)+1:=by
 unfold pDelta iSigma
 rw [map_add,map_pow,map_mul,coeff_pT_phys,coeff_pN_phys,←coeff_pR_exact]
 simp only [map_add,map_sub,map_mul,map_pow]
 ring
#print axioms coeff_pBar_phys
#print axioms coeff_pH_phys
#print axioms coeff_pU_phys
#print axioms coeff_pDelta_phys
end
end AtlasD6CoefficientActual


