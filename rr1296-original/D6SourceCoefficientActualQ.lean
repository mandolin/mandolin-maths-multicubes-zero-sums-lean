import D6SourceCoefficientActualNu
import D6SourceCoefficientFinalRaw
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyNu AtlasD6PolyJ AtlasD6JMap AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap AtlasD6DnormMap D6ActualJbase AtlasD6RelativeMap AtlasJbaseFinal AtlasD6PolyCof
noncomputable section
theorem decode_scalar_mulP (a:PP)(w:WP364):decode (scalar a*w)=a•decode w:=by
 apply enc_inj
 rw [enc_decode,enc_smul,enc_decode]
theorem decode_nat_mulP (n:Nat)(w:WP364):decode ((n:WP364)*w)=(n:PP)•decode w:=by
 have h:scalarHom (n:PP)=(n:WP364):=map_natCast _ _
 rw [←h]
 exact decode_scalar_mulP _ _
theorem finalRaw_scaleP (U E X Y Z W:Fin 6→PP)(s:PP):
 finalRaw U (s^2•E) (s•X) (s•Y) (s•Z) (s•W)=s^2*finalRaw U E X Y Z W:=by
 unfold finalRaw
 have h1:=linRaw_scale U E (1:PP) (s^2)
 have h2:=bilinRaw_scale U X Y (1:PP) s s
 have h3:=bilinRaw_scale U Z W (1:PP) s s
 simp only [one_smul,one_pow,one_mul] at h1 h2 h3
 rw [h1,h2,h3]
 ring
def pJFinal (R:JState WP364 0):PP:=finalRaw (decode (R.U 0)) (decode (R.E 0)) (decode (R.X 0)) (decode (R.Y 0)) (decode (R.Z 0)) (decode (R.W 0))
theorem JFinalP_scaled (P Q:JState WP364 4)
 (hp:JRel (scalar (MvPolynomial.C (1/2:ℚ):PP)) 1 4 P Q)(hq:JMem intOrderP 4 Q):
 hasIntegralCoeffs (256*pJFinal (jIter (fun j=>4*dCenterP j+1) 4 P)):=by
 let R:=jIter (fun j=>4*dCenterP j+1) 4 P
 let T:=centerIter dCenterP 4 Q
 have H:=iter_rel (scalar (MvPolynomial.C (1/2:ℚ):PP)) halfWP_eq dCenterP 4 1 P Q hp
 have Hm:=centerIter_mem_lt intOrderP dCenterP 4 dCenterP_mem Q hq
 have hr:JRel (scalar (MvPolynomial.C (1/2:ℚ):PP)) (16:WP364) 0 R T:=by
   unfold R T
   simpa only [one_mul,mul_one,show (2:WP364)^4=16 by norm_num] using H
 have Hu:R.U 0∈intOrderP:=by
   have h:=congrFun hr.hU 0
   change R.U 0=T.U 0 at h
   rw [h];exact Hm.hU 0
 have He:256*R.E 0∈intOrderP:=by
   have h:=congrFun hr.hE 0
   change (16:WP364)^2*R.E 0=T.E 0 at h
   rw [show (16:WP364)^2=256 by norm_num] at h
   rw [h];exact Hm.hE 0
 have Hx:16*R.X 0∈intOrderP:=by
   have h:=congrFun hr.hX 0
   change 16*R.X 0=T.X 0 at h
   rw [h];exact Hm.hX 0
 have Hy:16*R.Y 0∈intOrderP:=by
   have h:=congrFun hr.hY 0
   change 16*R.Y 0=T.Y 0 at h
   rw [h];exact Hm.hY 0
 have Hz:16*R.Z 0∈intOrderP:=by
   have h:=congrFun hr.hZ 0
   change 16*R.Z 0=T.Z 0 at h
   rw [h];exact Hm.hZ 0
 have Hw:16*R.W 0∈intOrderP:=by
   have h:=congrFun hr.hW 0
   change 16*R.W 0=T.W 0 at h
   rw [h];exact Hm.hW 0
 have hh:=finalRawP_mem _ _ _ _ _ _ Hu He Hx Hy Hz Hw
 have h16:decode (16*R.X 0)=(16:PP)•decode (R.X 0):=decode_nat_mulP 16 _
 have h256:decode (256*R.E 0)=(256:PP)•decode (R.E 0):=decode_nat_mulP 256 _
 have hy:decode (16*R.Y 0)=(16:PP)•decode (R.Y 0):=decode_nat_mulP 16 _
 have hz:decode (16*R.Z 0)=(16:PP)•decode (R.Z 0):=decode_nat_mulP 16 _
 have hw:decode (16*R.W 0)=(16:PP)•decode (R.W 0):=decode_nat_mulP 16 _
 rw [h16,h256,hy,hz,hw,←show (16:PP)^2=256 by norm_num,finalRaw_scaleP] at hh
 rw [show (16:PP)^2=256 by norm_num] at hh
 change hasIntegralCoeffs (256*pJFinal R)
 exact hh
theorem pJ_source_eval (X Y Z V E:Fin 16→AtlasD6PolyNu.WP):
 liftP (pJ X Y Z V E)=pJFinal (jIter (fun j=>4*dCenterP j+1) 4
 ⟨workMap liftP∘pUP,workMap liftP∘E,workMap liftP∘X,workMap liftP∘Y,workMap liftP∘Z,workMap liftP∘V⟩):=by
 unfold pJ pJFinal
 rw [final_map]
 have h (x:AtlasD6PolyNu.WP):liftP∘decode x=decode (workMap liftP x):=(work_decode _ _).symm
 simp only [h]
 let J:=jIter pD 4 ⟨pUP,E,X,Y,Z,V⟩
 change finalRaw (decode ((stateMap (workMap liftP) J).U 0)) (decode ((stateMap (workMap liftP) J).E 0)) (decode ((stateMap (workMap liftP) J).X 0)) (decode ((stateMap (workMap liftP) J).Y 0)) (decode ((stateMap (workMap liftP) J).Z 0)) (decode ((stateMap (workMap liftP) J).W 0))=_
 unfold J
 rw [iter_map,show workMap liftP∘pD=fun j=>4*dCenterP j+1 from funext (fun j=>by simp only [Function.comp_apply,pD,work_scalar,scalarDelta_source])]
 rfl
theorem coeff_scaledQval (X Y Z V E:Fin 16→AtlasD6PolyNu.WP)
 (hx:CenteredP (workMap liftP∘X))(hy:CenteredP (workMap liftP∘Y))(hz:CenteredP (workMap liftP∘Z))(hv:CenteredP (workMap liftP∘V))(he:CenteredP (workMap liftP∘E)):
 hasIntegralCoeffs (liftP (256*pQval X Y Z V E)):=by
 obtain ⟨x,hx,ex⟩:=hx
 obtain ⟨y,hy,ey⟩:=hy
 obtain ⟨z,hz,ez⟩:=hz
 obtain ⟨w,hw,ew⟩:=hv
 obtain ⟨e,he,ee⟩:=he
 let P:JState WP364 4:=⟨workMap liftP∘pUP,workMap liftP∘E,workMap liftP∘X,workMap liftP∘Y,workMap liftP∘Z,workMap liftP∘V⟩
 let Q:JState WP364 4:=⟨fun j=>intEncP (iU j),e,x,y,z,w⟩
 have hp:JRel (scalar (MvPolynomial.C (1/2:ℚ):PP)) 1 4 P Q:=by
   constructor
   · exact funext coeff_pU_phys
   · simpa only [P,Q,one_pow,one_smul] using ee
   · simpa only [P,Q,one_smul] using ex
   · simpa only [P,Q,one_smul] using ey
   · simpa only [P,Q,one_smul] using ez
   · simpa only [P,Q,one_smul] using ew
 have hq:JMem intOrderP 4 Q:=⟨fun j=>⟨_,rfl⟩,he,hx,hy,hz,hw⟩
 have hj:=JFinalP_scaled P Q hp hq
 unfold pQval
 rw [map_mul,map_mul,map_ofNat,pJ_source_eval]
 change hasIntegralCoeffs (256*(liftP pR*pJFinal (jIter (fun j=>4*dCenterP j+1) 4 P)))
 rw [show 256*(liftP pR*pJFinal (jIter (fun j=>4*dCenterP j+1) 4 P))=liftP pR*(256*pJFinal (jIter (fun j=>4*dCenterP j+1) 4 P)) by ac_rfl]
 exact hasIntegral_mul coeff_pR hj
#print axioms JFinalP_scaled
#print axioms pJ_source_eval
#print axioms coeff_scaledQval
end
end AtlasD6CoefficientActual


