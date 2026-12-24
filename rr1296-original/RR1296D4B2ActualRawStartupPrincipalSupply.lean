import RR1296D4B2ActualRawLastSlot
namespace RR1296D4B2ActualRawStartupPrincipalSupply
open AtlasCofSpectral AtlasEmbed AtlasRaw137 AtlasIntegralBasis RR1296D4B2ActualPiOrderBasis RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiPrincipalRow RR1296D4B2ActualScalarEll RR1296D4B2ActualRawWitnessCompleteStart RR1296D4B2ActualRaw137FourBlocks RR1296D4B2ActualRawPrincipalStartup RR1296D4B2ActualRawLowerUpperEval RR1296D4B2ActualRawLastSlot RR1296D4B2ActualSpecialURead RR1296D4B2ActualCenteredOrderMul D6Tag1DnormActual GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness Module Matrix
variable {O T:Type*}[CommRing O][CommRing T]
lemma actual_raw_startup_principal_supply (v:Fin 137→ℤ)(r:ℕ)[NeZero r](B:Basis (Fin 6) ℤ O)(p:O)(hB:∀i,B i=p^i.val)(hp:p^6+2*p^3+2=0)
 (hr:rInt v=(r:ℤ))(hr0:rInt v≠0)(hg:gammaInt v=1)(ev:O→+*ZMod r)
 (hker:∀z,ev z=0→∃y,z=piEval p (newX v)*y)
 (P:T)(z:Fin 4→T)(evU:T→+*ZMod r)(hpU:P^6+2*P^3+2=0)(hzU:∀j,z j^2=z j+sigmaInt v j)
 (hpeq:ev p=evU P)(hzeq:∀j,evU (z j)=(tInput v j:ZMod r))
 (hc:∀j,actualRawC (rInt v) v j=1)(hd:∀j,actualRawD1 (rInt v) v j=0)
 (β:T)(hβ:β=1+centerEval P z (newA v))(hβr:evU β=0):
 ∃ w:Fin 137→ℤ,(∀k:Fin 137,k.val<136→w k=v k) ∧ rInt w=(r:ℤ) ∧ gammaInt w=1 ∧ rhoInt w=rInt w*w 136 ∧
 rawF (embed w) (exactStart (embed w)).r=fs ∧ centerEval P z (UInteger w)=β := by
 have he1:e1Int v=1 := by unfold e1Int; simp_rw [actual_raw_c_int,hc];norm_num
 have hZ:ev (piEval p (zInt v))=0:=by rw [actual_raw_z_upper_read v p P z ev evU hpeq hzeq he1,←hβ,hβr]
 obtain ⟨l,hl⟩:=actual_raw_start_lower_eval v r B p hB hp hr hg ev hker hZ
 rw [←hr] at hl
 let w:=lastSlot v l
 have hrw:rInt w=(r:ℤ):=(lastSlot_r v l).trans hr
 have hgw:gammaInt w=1:=(lastSlot_gamma v l).trans hg
 have hlw:rhoInt w=rInt w*w 136:=lastSlot_center v l hl
 have hfw:rawF (embed w) (exactStart (embed w)).r=fs := by
  apply actual_source_factors w (by rw [hrw];exact_mod_cast (NeZero.ne r))
  · intro j; exact (lastSlot_rawC v l j).trans (hc j)
  · intro j; exact (lastSlot_rawD v l j).trans (hd j)
 have hsz:∀j,sigmaInt w j=sigmaInt v j:=by intro j;unfold w sigmaInt;simp [lastSlot_t,lastSlot_r,lastSlot_block]
 have hzw:∀j,z j^2=z j+sigmaInt w j:=by intro j;rw [hsz];exact hzU j
 refine ⟨w,fun k hk=>lastSlot_other v l k hk,hrw,hgw,hlw,hfw,?_⟩
 rw [actual_UInteger_eval w hgw hlw hfw P hpU z hzw];unfold w;rw [lastSlot_a,←hβ]
#print axioms actual_raw_startup_principal_supply
end RR1296D4B2ActualRawStartupPrincipalSupply

