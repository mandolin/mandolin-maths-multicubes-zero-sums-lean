import RR1296D4B2ActualNormIntegralTransfer
import RR1296D4B2ActualTowerAbsoluteNorm
import RR1296D4B2PrincipalIndexNoDedekind
namespace RR1296D4B2ActualPrincipalQExact
open RR1296D4B2PrincipalIndexNoDedekind RR1296D4B2ActualCenteredOrderMul AtlasSixBridge AtlasEmbed AtlasD6PhysicalPairLaw AtlasD6ActualNorm Module
variable {O:Type*}[CommRing O]
lemma two_prime_norm_index (B:Basis (Fin 16×Fin 6) ℤ O)(q r:ℕ)(Q R:Ideal O)(hq:(q:O)∈Q)(hr:(r:O)∈R)(hcr:IsCoprime (q:ℤ) (r:ℤ))
 (hQ:Nat.card (O⧸Q)=q)(hR:Nat.card (O⧸R)=r)(β:O)(hprincipal:Q*R=Ideal.span ({β}:Set O))(hinj:Function.Injective (fun b:O=>β*b)):
 (Algebra.norm ℤ β).natAbs=q*r := by
 letI:=Module.Free.of_basis B
 letI:=Module.Finite.of_basis B
 obtain ⟨a,b,hab⟩:=hcr
 have hc:IsCoprime Q R := by
   apply Ideal.isCoprime_iff_exists.mpr
   refine ⟨(a:O)*(q:O),Q.mul_mem_left _ hq,(b:O)*(r:O),R.mul_mem_left _ hr,?_⟩
   simpa only [Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_natCast] using congrArg (fun x:ℤ=>(x:O)) hab
 have H:Nat.card (O⧸Q*R)=q*r := by
   rw [Ideal.mul_eq_inf_of_isCoprime hc,Nat.card_congr (Ideal.quotientInfEquivQuotientProd Q R hc).toEquiv,Nat.card_prod,hQ,hR]
 rw [hprincipal,principal_ideal_index_eq_norm O β hinj] at H
 exact H
lemma actual_q_from_norm_index (v:Fin 137→ℤ)(q r:ℕ)(hr:rInt v=(r:ℤ))(hr0:0<r)(β:O)
 (hN:((Algebra.norm ℤ β:ℤ):ℚ)=(AtlasRaw137.exactStart (embed v)).r*AtlasSix.rOf (actualOut (embed v)))
 (hi:(Algebra.norm ℤ β).natAbs=q*r): qphys v=(q:ℚ) := by
 have H0:0≤(Algebra.norm ℤ β:ℤ) := by
   have HN:=actual_norm_N (embed v)
   rw [←HN] at hN
   have hn:0≤AtlasSix.rOf (actualN (embed v)) := by unfold AtlasSix.rOf AtlasSix.norm; positivity
   have hnn:0≤((Algebra.norm ℤ β:ℤ):ℚ) := by rw [hN];exact hn
   exact_mod_cast hnn
 have H1:=congrArg (fun n:ℕ=>(n:ℤ)) hi
 rw [Int.natAbs_of_nonneg H0] at H1
 rw [H1,r_exact,hr] at hN
 simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul] at hN
 unfold qphys
 have hrQ:(r:ℚ)≠0:=by exact_mod_cast hr0.ne'
 apply mul_left_cancel₀ hrQ
 linear_combination -hN
#print axioms two_prime_norm_index
#print axioms actual_q_from_norm_index
end RR1296D4B2ActualPrincipalQExact


