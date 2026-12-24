import RR1296D4B2ActualStartNineGRoots
namespace RR1296D4B2ActualTopGuardFromNorm
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualNeutralNormModq RR1296D4B2ActualStageRawLocality
set_option maxHeartbeats 1000000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma polyOf_degree_bound {K:Type*}[Field K]{n:ℕ}(a:Fin n→K)(hn:0<n):
 (polyOf a).natDegree≤n-1:=by
 by_contra H
 have hh:¬(polyOf a).natDegree<n:=by omega
 have hz:(polyOf a).coeff (polyOf a).natDegree=0:=by rw [polyOf_coeff,dif_neg hh]
 have h0:polyOf a≠0:=by intro e;rw [e,natDegree_zero] at H;omega
 exact (leadingCoeff_ne_zero.mpr h0) hz
lemma actual_top_guard_from_norm (p:ℕ)[Fact p.Prime](h6:(6:ZMod p)≠0)(s:Start ℤ)(hqs:s.q=p)
 (hN:residual φ one s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ one (aPack s one)) (pol φ one (bPack s one)) (pol φ one (cPack s one))) (S4 s one))
 (h33:let ψ:=Int.castRingHom (ZMod p);(GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol ψ one (aPack s one)) (pol ψ one (bPack s one)) (pol ψ one (cPack s one))).coeff 33≠0):
 ((lead215 (g4 s one)).num:ZMod p)≠0:=by
 let ψ:=Int.castRingHom (ZMod p)
 let N:=GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol ψ one (aPack s one)) (pol ψ one (bPack s one)) (pol ψ one (cPack s one))
 let H:=pol ψ one (S4 s one).H
 let G:=pol ψ one (g4 s one)
 have hN0:=neutral_residual_modq p s.q (S4 s one) (aPack s one) (bPack s one) (cPack s one) hN
 unfold D6Tag1PhysicalOrchestration.residual at hN0
 dsimp only at hN0
 rw [hqs,show (Int.castRingHom (ZMod p)) (p:ℤ)=0 by simp,map_zero,zero_mul,add_zero,stageG_eq_g4] at hN0
 have HE:N=H*G:=hN0
 have hHd:H.natDegree≤24:=polyOf_degree_bound _ (by decide)
 have hGd:G.natDegree≤9:=polyOf_degree_bound _ (by decide)
 have hn:N.natDegree≥33:=le_natDegree_of_ne_zero h33
 have hg:G.natDegree=9:=by
  have h:=natDegree_mul_le (p:=H) (q:=G)
  rw [HE] at hn
  omega
 have hg0:G≠0:=by intro e;rw [e,natDegree_zero] at hg;omega
 have hc:G.coeff 9≠0:=by rw [←hg,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hg0
 have Hc:G.coeff 9=((g4 s one 9).num:ZMod p):=by
  unfold G pol
  rw [polyOf_coeff,dif_pos (by decide)]
  simp [Function.comp_apply,value,m,ψ]
 have hh:((g4 s one 9).num:ZMod p)≠0:=by rwa [Hc] at hc
 simpa [lead215,pMul,pConst,Int.cast_mul] using mul_ne_zero h6 hh
#print axioms actual_top_guard_from_norm
end RR1296D4B2ActualTopGuardFromNorm

