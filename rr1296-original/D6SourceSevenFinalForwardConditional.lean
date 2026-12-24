import D6SourceSevenActualPhysicalRows
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface
noncomputable local instance sgFinalCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
noncomputable def sgBez:Fin 7→SevenGammaR:=fun i=>sgTail (Fin.ofNat 149 (141+i.val))
noncomputable def sgScale:SevenGammaR:=sgTail 148
noncomputable def sgK:SevenGammaR:=(2:SevenGammaR)^152*3^40
theorem sgA0_valid (i:Fin 16):cube (sgA0 i)=0:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 exact A0_valid _ _ _ _
theorem sgL1_valid (i:Fin 16)(pos:Bool):cube (sgL1 i pos)=0:=by
 unfold sgL1 cube
 simp [Fin.sum_univ_succ]
 ring
theorem sgL2_valid (i:Fin 16)(pos:Bool):cube (sgL2 i pos)=0:=by
 unfold sgL2 cube
 simp [Fin.sum_univ_succ]
 ring
theorem sgRaw5_valid (i:Fin 16)(pos:Bool):cube (sgRaw5 i pos)=0:=by
 unfold sgRaw5 secTriple
 exact sec_valid _ _ (sgA0_valid i) (sec_valid _ _ (sgL1_valid i pos) (sec_valid _ _ (sgL2_valid i pos) (faceSeed_valid _ _ _ _ _ _ _ _)))
theorem sgMod_nonzero (i:Fin 7):sgMods i≠0:=by
 intro h
 have h0:=sgMods_eval i
 rw [h,map_zero] at h0
 contradiction
theorem sgProd_nonzero:sevenProd sgMods≠0:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 unfold sevenProd
 exact Finset.prod_ne_zero_iff.2 (fun i hi=>pow_ne_zero _ (sgMod_nonzero i))
theorem sgK_nonzero:sgK≠0:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 unfold sgK
 exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
theorem weighted_exactMul {R:Type*}[CommRing R](K l:R)(u:Fin 7→R)(a q:Fin 7→Fin 5→R)
 (hq:∀s j,a s j=K*q s j)(j:Fin 5):
 K*(l*weighted u q j)=l*weighted u a j:=by
 unfold weighted
 calc
  _=l*(K*(∑ s,u s*q s j)):=by ring
  _=l*(∑ s,u s*(K*q s j)):=by
    rw [Finset.mul_sum]
    apply congrArg (fun x:R=>l*x)
    apply Finset.sum_congr rfl
    intro s hs
    ring
  _=l*(∑ s,u s*a s j):=by
    apply congrArg (fun x:R=>l*x)
    apply Finset.sum_congr rfl
    intro s hs
    exact congrArg (fun x=>u s*x) (hq s j).symm
theorem sgFinalForward_exists (i:Fin 16)(pos:Bool)(localQ:Fin 7→Fin 5→SevenGammaR)
 (hlocal:∀s j,(sgMods s)^sevenPowers s*localQ s j=sgRaw5 i pos j):
 ∃out:Fin 5→SevenGammaR,cube out=0 ∧ ∀j,sgK*out j=sgScale*weighted sgBez localQ j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 classical
 have hd:∀s j,sgK∣localQ s j:=by
   intro s j
   exact sgLocalFixedK s (sevenPowers s) (localQ s j) (sgRaw5 i pos j) (hlocal s j) (sgRaw5_fixedK i pos j)
 choose q hq using hd
 let out:Fin 5→SevenGammaR:=fun j=>sgScale*weighted sgBez q j
 have hout:∀j,sgK*out j=sgScale*weighted sgBez localQ j:=
   weighted_exactMul sgK sgScale sgBez localQ q hq
 exact ⟨out,seven_scaled_zero sgMods sgBez localQ (sgRaw5 i pos) out sgK sgScale sgProd_nonzero sgK_nonzero (sgRaw5_valid i pos) hlocal hout,hout⟩
#print axioms sgRaw5_valid
#print axioms sgFinalForward_exists
end AtlasD6SevenActual
