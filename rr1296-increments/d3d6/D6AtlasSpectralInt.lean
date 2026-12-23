import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import D6AtlasRawStartIntegrated
import D6ActualNewton81
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
open Polynomial
namespace AtlasCubicRoot
variable {R L : Type*} [CommRing R] [Field L] [Algebra R L] [IsAlgClosed L]
lemma roots3 (p : Polynomial R) (hm : p.Monic) (hd : p.natDegree=3) :
    ∃ x y z : L, (p.map (algebraMap R L))=(X-C x)*(X-C y)*(X-C z)
      ∧ IsIntegral R x ∧ IsIntegral R y ∧ IsIntegral R z := by
  let q := p.map (algebraMap R L)
  have hq : q.Monic := hm.map _
  have hcard : q.roots.card=3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree,show q.natDegree=p.natDegree from hm.natDegree_map _,hd]
  obtain ⟨x,y,z,hxyz⟩ := Multiset.card_eq_three.mp hcard
  have hprod := (IsAlgClosed.splits q).eq_prod_roots_of_monic hq
  rw [hxyz] at hprod
  have hfact : q=(X-C x)*(X-C y)*(X-C z) := by
    simpa [mul_assoc] using hprod
  have hin : ∀ a ∈ q.roots, IsIntegral R a := by
    intro a ha
    refine ⟨p,hm,?_⟩
    have hr := (mem_roots hq.ne_zero).mp ha
    rw [Polynomial.eval₂_eq_eval_map]
    exact hr
  exact ⟨x,y,z,hfact,hin x (by rw [hxyz]; simp),hin y (by rw [hxyz]; simp),hin z (by rw [hxyz]; simp)⟩
noncomputable def cubic (r c b a : R) : Polynomial R := X^3-C c*X^2+C (r*b)*X-C (r*a)
lemma cubic_degree [Nontrivial R] (r c b a : R) : (cubic r c b a).natDegree=3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp [cubic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,show n≠3 by omega,show n≠2 by omega,show n≠1 by omega,show n≠0 by omega,show 3≠n by omega,show 2≠n by omega,show 1≠n by omega,show 0≠n by omega]
    rw [mul_assoc,coeff_C_mul,coeff_C_mul,coeff_X]
    simp [show 1≠n by omega]
  · simp [cubic,coeff_C_mul,coeff_X_pow]
lemma cubic_monic [Nontrivial R] (r c b a : R) : (cubic r c b a).Monic := by
  unfold Monic leadingCoeff
  rw [cubic_degree]
  simp [cubic,coeff_C_mul,coeff_X_pow]
lemma cubic_vieta [Nontrivial R] (r c b a : R) :
  ∃ x y z : L, algebraMap R L c=x+y+z ∧
    algebraMap R L (r*b)=x*y+x*z+y*z ∧ algebraMap R L (r*a)=x*y*z ∧
    IsIntegral R x ∧ IsIntegral R y ∧ IsIntegral R z := by
  obtain ⟨x,y,z,hf,hx,hy,hz⟩ := roots3 (L:=L) (cubic r c b a) (cubic_monic r c b a) (cubic_degree r c b a)
  have he : (X-C x)*(X-C y)*(X-C z)=X^3-C (x+y+z)*X^2+C (x*y+x*z+y*z)*X-C (x*y*z) := by
    simp only [map_add,map_mul]
    ring
  rw [he] at hf
  have h2:= congrArg (fun p : Polynomial L => p.coeff 2) hf
  have h1:= congrArg (fun p : Polynomial L => p.coeff 1) hf
  have h0:= congrArg (fun p : Polynomial L => p.coeff 0) hf
  simp [cubic, coeff_C_mul,coeff_X_pow] at h2 h1 h0
  rw [←map_add,←map_add,coeff_C_mul,coeff_X_pow] at h2 h1
  norm_num at h2 h1
  exact ⟨x,y,z,h2,by simpa using h1,by simpa using h0,hx,hy,hz⟩
end AtlasCubicRoot
namespace AtlasSpectral
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
def mapPair (f : K→+*L) (p:K×K) : L×L := (f p.1,f p.2)
lemma mapPmul (f:K→+*L) (r:K) (p q:K×K) : mapPair f (pmul r p q)=pmul (f r) (mapPair f p) (mapPair f q) := by
  simp [mapPair,pmul]
lemma mapTot (f:K→+*L) (r:K) (p:K×K) : f (tot r p)=tot (f r) (mapPair f p) := by
  simp [tot,mapPair]
lemma mapTrace (f:K→+*L) (r c b a:K) (n:Nat) : mapPair f (trace r c b a n)=trace (f r) (f c) (f b) (f a) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _|_|_|n := n
    · have h3 : f (3:K)=(3:L) := map_natCast f 3
      simp [trace,mapPair,h3]
    · simp [trace,mapPair]
    · have h2 : f (2:K)=(2:L) := map_natCast f 2
      simp [trace,mapPair,h2]
    · have h0:=ih n (by omega)
      have h1:=ih (n+1) (by omega)
      have h2:=ih (n+2) (by omega)
      rw [trace,trace]
      simp only [mapPair,Prod.fst,Prod.snd,map_mul,map_sub,map_add]
      rw [mapTot,mapTot, h0,h1]
      have Hf := congrArg Prod.fst h2
      have Hs := congrArg Prod.snd h2
      simp only [mapPair] at Hf Hs
      rw [Hf,Hs]
lemma mapTr4 (f:K→+*L) (r:K) (c b a:Fin 4→K) (n:Nat) :
    mapPair f (tr4 r c b a n)=tr4 (f r) (f∘c) (f∘b) (f∘a) n := by
  simp only [tr4,mapPmul,mapTrace,Function.comp_apply]
  simp [mapPair]
lemma mapNewton (f:K→+*L) (r:K) (tr:Nat→K×K) (n:Nat) :
    mapPair f (newton r tr n)=newton (f r) (mapPair f∘tr) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn:n=0
    · subst n; simp [newton,mapPair]
    · rw [newton,newton]
      simp only [hn,↓reduceDIte,mapPair,Prod.fst,Prod.snd,map_div₀,map_sum,map_mul,map_pow,map_neg,map_one,map_natCast]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have H := congrArg Prod.fst (ih (n-(j.val+1)) (by omega))
        simp only [mapPair] at H
        rw [H]
        rfl
      · congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have H := ih (n-(j.val+1)) (by omega)
        have P := congrArg Prod.snd (mapPmul f r (newton r tr (n-(j.val+1))) (tr (j.val+1)))
        simp only [mapPair] at P
        rw [P]
        -- pair map definition expanded in goal
        have HH := congrArg Prod.fst H
        have HH' := congrArg Prod.snd H
        simp only [mapPair] at HH HH'
        simp [pmul,mapPair] at *
        rw [HH,HH']
lemma mapActualE (f:K→+*L) (r:K) (c b a:Fin 4→K) (n:Nat) :
    f (actualE r c b a n)=actualE (f r) (f∘c) (f∘b) (f∘a) n := by
  unfold actualE
  rw [mapTot,mapNewton]
  congr 1
  congr 1
  funext k
  exact mapTr4 f r c b a k
end AtlasSpectral
namespace AtlasSpectral
variable {K : Type*} [Field K] [CharZero K]
open Polynomial
lemma tot_pmul (r:K) (p q:K×K) : tot r (pmul r p q)=tot r p*tot r q := by
  unfold tot pmul
  ring
lemma tot_newton_step (r:K) (tr:Nat→K×K) (n : Nat) (hn:n≠0) :
    tot r (newton r tr n)= (∑ j:Fin n, tot r (newton r tr (n-(j.val+1)))*(tot r (tr (j.val+1)))*(-1:K)^j.val)/(n:K) := by
  rw [newton]
  simp only [hn,↓reduceDIte,tot]
  rw [←mul_div_assoc,←add_div,Finset.mul_sum,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  unfold pmul
  ring
lemma newton_product (r:K) (tr:Nat→K×K) {I:Type*} [Fintype I] [DecidableEq I] (z:I→K)
    (htr : ∀ n,tot r (tr n)=∑ i,z i^n) (n:Nat) :
    tot r (newton r tr n)=(D6ActualJbase.newtonProduct z).coeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [newton]; simp [tot,D6ActualJbase.newtonProduct_zero]
    | succ n =>
      rw [tot_newton_step _ _ _ (by omega)]
      have e (j : Fin (n+1)) : tot r (newton r tr (n+1-(j.val+1)))=(D6ActualJbase.newtonProduct z).coeff (n-j.val) := by
        rw [ih _ (by omega)]
        congr 1
        omega
      simp only [e,htr]
      rw [←D6ActualJbase.newtonProduct_coeff_step]
      have hn : ((n+1 : Nat):K) ≠ 0 := by exact_mod_cast (show n+1≠0 by omega)
      exact mul_div_cancel_right₀ _ hn
lemma trace_step (r c b a:K) (n:Nat) :
    tot r (trace r c b a (n+3))=c*tot r (trace r c b a (n+2))-r*b*tot r (trace r c b a (n+1))+r*a*tot r (trace r c b a n) := by
  rw [trace]
  unfold tot
  ring
lemma trace_roots (r c b a x y z:K) (hc:c=x+y+z) (hb:r*b=x*y+x*z+y*z) (ha:r*a=x*y*z) (n:Nat) :
    tot r (trace r c b a n)=x^n+y^n+z^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _|_|_|n := n
    · norm_num [tot,trace]
    · simp [tot,trace,hc]
    · unfold trace tot
      simp
      rw [show -(r*(2*b))=(-2)*(r*b) by ring, hc,hb]
      ring
    · change tot r (trace r c b a (n+3))=_
      rw [trace_step,ih (n+2) (by omega), ih (n+1) (by omega), ih n (by omega),hc,hb,ha]
      ring
lemma trace4_roots (r:K) (c b a:Fin 4→K) (z:Fin 4→Fin 3→K)
    (hc:∀ j,c j=z j 0+z j 1+z j 2) (hb:∀ j,r*b j=z j 0*z j 1+z j 0*z j 2+z j 1*z j 2)
    (ha:∀ j,r*a j=z j 0*z j 1*z j 2) (n:Nat) :
    tot r (tr4 r c b a n)=∑ i : (Fin 4→Fin 3), (∏ j, z j (i j))^n := by
  unfold tr4
  simp only [tot_pmul,trace_roots _ _ _ _ _ _ _ (hc _) (hb _) (ha _)]
  have he : (∑ i : (Fin 4→Fin 3), (∏ j,z j (i j))^n)=∏ j : Fin 4, ∑ k : Fin 3,z j k^n := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.prod_pow _ _ _).symm
  rw [he]
  simp [Fin.prod_univ_succ,Fin.sum_univ_succ,tot]
  ring
lemma actualE_roots (r:K) (c b a:Fin 4→K) (z:Fin 4→Fin 3→K)
    (hc:∀ j,c j=z j 0+z j 1+z j 2) (hb:∀ j,r*b j=z j 0*z j 1+z j 0*z j 2+z j 1*z j 2)
    (ha:∀ j,r*a j=z j 0*z j 1*z j 2) (n:Nat) :
    actualE r c b a n=(D6ActualJbase.jointE z).coeff n :=
  newton_product r _ _ (trace4_roots r c b a z hc hb ha) n
end AtlasSpectral
namespace AtlasSpectral
open Polynomial
open GammaActualRawAST.Cof137.Spectrum
variable {R K:Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
lemma actualE_integral (L:Type*) [Field L] [CharZero L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsAlgClosed L] (r:R) (c b a:Fin 4→R) (n:Nat) :
    ∃ p:R, algebraMap R K p = actualE (algebraMap R K r) (algebraMap R K∘c) (algebraMap R K∘b) (algebraMap R K∘a) n := by
  let f:=algebraMap R K
  let g:=algebraMap K L
  let h:=algebraMap R L
  have hv (j:Fin 4) := AtlasCubicRoot.cubic_vieta (L:=L) r (c j) (b j) (a j)
  choose x y z hc hb ha hx hy hz using hv
  let t : Fin 4→Fin 3→L := fun j => ![x j,y j,z j]
  have hc' : ∀ j,h (c j)=t j 0+t j 1+t j 2 := by intro j; exact hc j
  have hb' : ∀ j,h r*h (b j)=t j 0*t j 1+t j 0*t j 2+t j 1*t j 2 := by
    intro j; simpa [h,t] using hb j
  have ha' : ∀ j,h r*h (a j)=t j 0*t j 1*t j 2 := by
    intro j; simpa [h,t] using ha j
  have ht (j:Fin 4) (k:Fin 3) : IsIntegral R (t j k) := by
    fin_cases k <;> first | exact hx j | exact hy j | exact hz j
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  apply (isIntegral_algebraMap_iff (R:=R) (RingHom.injective g)).1
  change IsIntegral R (g (actualE (f r) (f∘c) (f∘b) (f∘a) n))
  rw [mapActualE]
  have hh (u:R):g (f u)=h u := IsScalarTower.algebraMap_apply R K L u |>.symm
  simp only [Function.comp_def,hh]
  rw [actualE_roots _ _ _ _ t hc' hb' ha']
  unfold D6ActualJbase.jointE D6ActualJbase.newtonProduct D6ActualJbase.allFactors
  apply Polynomial.isIntegral_coeff_prod
  intro i _ j
  have hprod : IsIntegral R (∏ k, t k (i k)) := IsIntegral.prod _ (fun k _=>ht k _)
  unfold D6ActualJbase.linearRev
  simp only [coeff_sub,coeff_one,coeff_C_mul,coeff_X]
  by_cases hj:j=0
  · subst j; simp [isIntegral_one]
  by_cases hj1:j=1
  · subst j; simp [hprod]
  simp [hj,Ne.symm hj1,isIntegral_zero]
end AtlasSpectral

namespace AtlasPolynomialLift
variable {S : Type*} [CommRing S]
def pmul (r:S)(p q:S×S):S×S := (p.1*q.1,p.2*q.1+p.1*q.2+r*p.2*q.2)
def total (r:S)(p:S×S):S:=p.1+r*p.2
def trace (r c b a:S):Nat→S×S
 | 0 => (3,0)
 | 1 => (c,0)
 | 2 => (c*c,-2*b)
 | n+3 => (c*(trace r c b a (n+2)).1,c*(trace r c b a (n+2)).2-b*total r (trace r c b a (n+1))+a*total r (trace r c b a n))
def tr4 (r:S)(c b a:Fin 4→S)(n:Nat):S×S :=
 pmul r (pmul r (pmul r (pmul r (1,0) (trace r (c 0) (b 0) (a 0) n))
 (trace r (c 1) (b 1) (a 1) n)) (trace r (c 2) (b 2) (a 2) n)) (trace r (c 3) (b 3) (a 3) n)
def newt (v : Nat→S) (r:S)(tr:Nat→S×S)(n:Nat):S×S :=
 if h:n=0 then (1,0) else
 ((∑ j:Fin n,(newt v r tr (n-(j.val+1))).1*(tr (j.val+1)).1*(-1:S)^j.val)*v n,
 (∑ j:Fin n,(pmul r (newt v r tr (n-(j.val+1))) (tr (j.val+1))).2*(-1:S)^j.val)*v n)
termination_by n
decreasing_by all_goals omega
variable {K:Type*} [Field K] [CharZero K]
def pair (f:S→+*K)(p:S×S):K×K :=(f p.1,f p.2)
lemma pmul_map (f:S→+*K)(r:S)(p q:S×S):
 pair f (pmul r p q)=AtlasSpectral.pmul (f r) (pair f p) (pair f q) := by simp [pair,pmul,AtlasSpectral.pmul]
lemma total_map (f:S→+*K)(r:S)(p:S×S):
 f (total r p)=AtlasSpectral.tot (f r) (pair f p) := by simp [pair,total,AtlasSpectral.tot]
lemma trace_map (f:S→+*K)(r c b a:S)(n:Nat):
 pair f (trace r c b a n)=AtlasSpectral.trace (f r) (f c) (f b) (f a) n := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   obtain _|_|_|n:=n
   · have h3 : f (3:S)=(3:K) := map_natCast f 3
     simp [pair,trace,AtlasSpectral.trace,h3]
   · simp [pair,trace,AtlasSpectral.trace]
   · have h2 : f (2:S)=(2:K) := map_natCast f 2
     simp [pair,trace,AtlasSpectral.trace,h2]
   · have h0:=ih n (by omega)
     have h1:=ih (n+1) (by omega)
     have h2:=ih (n+2) (by omega)
     rw [trace,AtlasSpectral.trace]
     simp only [pair,map_add,map_sub,map_mul]
     rw [total_map,total_map,h0,h1]
     have Hf:=congrArg Prod.fst h2
     have Hs:=congrArg Prod.snd h2
     simp only [pair] at Hf Hs
     rw [Hf,Hs]
lemma tr4_map (f:S→+*K)(r:S)(c b a:Fin 4→S)(n:Nat):
 pair f (tr4 r c b a n)=AtlasSpectral.tr4 (f r) (f∘c) (f∘b) (f∘a) n := by
 simp only [tr4,AtlasSpectral.tr4,pmul_map,trace_map,Function.comp_apply]
 simp [pair]
lemma newt_map (f:S→+*K)(v:Nat→S)(hv:∀ n,f (v n)=((n:K)⁻¹))(r:S)(tr:Nat→S×S)(n:Nat):
 pair f (newt v r tr n)=AtlasSpectral.newton (f r) (pair f∘tr) n := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn:n=0
   · subst n; simp [newt,AtlasSpectral.newton,pair]
   · rw [newt,AtlasSpectral.newton]
     simp only [hn,↓reduceDIte,pair,map_mul,map_sum,map_pow,map_neg,map_one,hv,div_eq_mul_inv]
     congr 1
     · congr 1
       apply Finset.sum_congr rfl
       intro j hj
       have H:=congrArg Prod.fst (ih (n-(j.val+1)) (by omega))
       simp only [pair] at H
       rw [H]
       rfl
     · congr 1
       apply Finset.sum_congr rfl
       intro j hj
       have H:=ih (n-(j.val+1)) (by omega)
       have P:=congrArg Prod.snd (pmul_map f r (newt v r tr (n-(j.val+1))) (tr (j.val+1)))
       simp only [pair] at P
       rw [P]
       have HH:=congrArg Prod.fst H
       have HH':=congrArg Prod.snd H
       simp only [pair] at HH HH'
       simp [AtlasSpectral.pmul,pair] at *
       rw [HH,HH']
lemma physical_pair_map (f:S→+*K)(v:Nat→S)(hv:∀ n,f (v n)=((n:K)⁻¹))(r:S)(c b a:Fin 4→S)(n:Nat):
 pair f (newt v r (tr4 r c b a) n)=AtlasSpectral.newton (f r) (AtlasSpectral.tr4 (f r) (f∘c) (f∘b) (f∘a)) n := by
 rw [newt_map f v hv]
 congr 1
 funext k
 exact tr4_map f r c b a k
end AtlasPolynomialLift
open Polynomial
namespace AtlasFormalR
abbrev A:=Polynomial ℤ
abbrev K:=FractionRing A
local instance : CharZero K where
  cast_injective := by
    intro m n h
    apply (Nat.cast_injective (R:=A))
    apply IsFractionRing.injective A K
    simpa using h
noncomputable def f : Polynomial ℚ→+*K :=
  Polynomial.eval₂RingHom (Rat.castHom K) (algebraMap A K X)
lemma f_map (p:A) : f (p.map (algebraMap ℤ ℚ)) = algebraMap A K p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial]
    simp [f,Polynomial.eval₂RingHom]
    rw [←C_eq_intCast,eval₂_C]
    simp
lemma f_inj : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro p hp
  obtain ⟨b,hb,hbp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  let q : A := IsLocalization.integerNormalization (nonZeroDivisors ℤ) p
  have hq : q.map (algebraMap ℤ ℚ)=b • p := hbp
  have hq0 : f (q.map (algebraMap ℤ ℚ))=0 := by
    rw [hq,Algebra.smul_def,map_mul,hp,mul_zero]
  rw [f_map] at hq0
  have h0 : q=0 := by
    apply IsFractionRing.injective A K
    simpa using hq0
  rw [h0,Polynomial.map_zero,Algebra.smul_def] at hq
  have hb0 : (algebraMap ℤ (Polynomial ℚ)) b ≠ 0 := by
    intro hn
    apply (nonZeroDivisors.ne_zero hb)
    have h0 := congrArg (fun p : Polynomial ℚ=>p.coeff 0) hn
    simpa using h0
  exact (mul_eq_zero.mp hq.symm).resolve_left hb0
end AtlasFormalR
namespace AtlasFormalR
open Polynomial
local instance : CharZero K where
  cast_injective := by
    intro m n h
    apply (Nat.cast_injective (R:=A))
    apply IsFractionRing.injective A K
    simpa using h
noncomputable def Qv (n:Nat):Polynomial ℚ := C ((n:ℚ)⁻¹)
noncomputable def qc (u:Fin 4→ℤ) : Fin 4→Polynomial ℚ := fun j=>C (u j : ℚ)
noncomputable def polyPair (c b a:Fin 4→ℤ)(n:Nat) : Polynomial ℚ×Polynomial ℚ :=
  AtlasPolynomialLift.newt Qv X (AtlasPolynomialLift.tr4 X (qc c) (qc b) (qc a)) n
lemma f_Qv (n:Nat) : f (Qv n)=((n:K)⁻¹) := by
  simp [f,Qv,Polynomial.eval₂RingHom]
lemma f_qc (u:Fin 4→ℤ)(j:Fin 4) : f (qc u j)=algebraMap A K (C (u j)) := by
  simp [f,qc,Polynomial.eval₂RingHom]
lemma f_X : f (X:Polynomial ℚ)=algebraMap A K X := by simp [f,Polynomial.eval₂RingHom]
lemma form_pair (c b a:Fin 4→ℤ)(n:Nat):
  AtlasPolynomialLift.pair f (polyPair c b a n)=AtlasSpectral.newton (algebraMap A K X)
    (AtlasSpectral.tr4 (algebraMap A K X) (fun j=>algebraMap A K (C (c j))) (fun j=>algebraMap A K (C (b j))) (fun j=>algebraMap A K (C (a j)))) n := by
  unfold polyPair
  rw [AtlasPolynomialLift.physical_pair_map f Qv f_Qv, f_X]
  simp only [Function.comp_def,f_qc]
lemma ep_poly (L:Type*) [Field L] [CharZero L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsAlgClosed L] (c b a:Fin 4→ℤ)(n:Nat)(hn:2≤n) :
    ∃ q:A,q.map (algebraMap ℤ ℚ)=(polyPair c b a n).2 := by
  obtain ⟨p,hp⟩ := AtlasSpectral.actualE_integral (K:=K) L (X:A) (fun j=>C (c j)) (fun j=>C (b j)) (fun j=>C (a j)) n
  have hpair := form_pair c b a n
  have h1 := congrArg Prod.fst hpair
  have h2 := congrArg Prod.snd hpair
  simp only [AtlasPolynomialLift.pair] at h1 h2
  rw [AtlasSpectral.newton_lo _ _ _ (AtlasSpectral.tr4_lo _ _ _ _)] at h1
  simp [show n≠0 by omega,show n≠1 by omega] at h1
  have hlo : (polyPair c b a n).1=0 := by
    apply f_inj
    simpa using h1
  have hpm : p.map (algebraMap ℤ ℚ)= X*(polyPair c b a n).2 := by
    apply f_inj
    rw [f_map,map_mul,f_X,h2]
    rw [hp,AtlasSpectral.split_high _ _ _ _ _ hn]
    rfl
  have hzero : p.coeff 0=0 := by
    have he := congrArg (fun p:Polynomial ℚ=>p.coeff 0) hpm
    simp at he
    exact_mod_cast he
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr hzero
  refine ⟨q,?_⟩
  rw [hq,Polynomial.map_mul,Polynomial.map_X] at hpm
  exact mul_left_cancel₀ X_ne_zero hpm
lemma eval_pair (r:ℤ)(c b a:Fin 4→ℤ)(n:Nat) :
    (polyPair c b a n).2.eval (r:ℚ)=AtlasSpectral.actualEp (r:ℚ) (fun j=>(c j:ℚ)) (fun j=>(b j:ℚ)) (fun j=>(a j:ℚ)) n := by
  have h := AtlasPolynomialLift.physical_pair_map (Polynomial.evalRingHom (r:ℚ)) Qv
    (fun j=>by simp [Qv]) X (qc c) (qc b) (qc a) n
  exact congrArg Prod.snd (show AtlasPolynomialLift.pair (Polynomial.evalRingHom (r:ℚ)) (polyPair c b a n)=
    AtlasSpectral.newton (r:ℚ) (AtlasSpectral.tr4 (r:ℚ) (fun j=>(c j:ℚ)) (fun j=>(b j:ℚ)) (fun j=>(a j:ℚ))) n by
    simpa [polyPair,qc,Function.comp_def] using h)
lemma ep_integer_from_poly (L:Type*) [Field L] [CharZero L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsAlgClosed L]
  (r:ℤ)(c b a:Fin 4→ℤ)(n:Nat)(hn:2≤n) :
  ∃ y:ℤ, (y:ℚ)=AtlasSpectral.actualEp (r:ℚ) (fun j=>(c j:ℚ)) (fun j=>(b j:ℚ)) (fun j=>(a j:ℚ)) n := by
  obtain ⟨q,hq⟩ := ep_poly L c b a n hn
  refine ⟨q.eval r,?_⟩
  rw [←eval_pair,←hq]
  simp [Polynomial.eval_map]
lemma ep_integer_all (r:ℤ)(c b a:Fin 4→ℤ)(n:Nat) :
  ∃ y:ℤ, (y:ℚ)=AtlasSpectral.actualEp (r:ℚ) (fun j=>(c j:ℚ)) (fun j=>(b j:ℚ)) (fun j=>(a j:ℚ)) n := by
  by_cases hn:2≤n
  · exact ep_integer_from_poly (AlgebraicClosure K) r c b a n hn
  · have h:n=0∨n=1 := by omega
    rcases h with rfl|rfl
    · exact ⟨0,by rw [AtlasSpectral.ep0]; simp⟩
    · exact ⟨0,by rw [AtlasSpectral.ep1]; simp⟩
lemma e_integer_all (r:ℤ)(c b a:Fin 4→ℤ)(n:Nat) :
  ∃ y:ℤ, (y:ℚ)=AtlasSpectral.actualE (r:ℚ) (fun j=>(c j:ℚ)) (fun j=>(b j:ℚ)) (fun j=>(a j:ℚ)) n := by
  by_cases hn:2≤n
  · obtain ⟨y,hy⟩ := ep_integer_all r c b a n
    exact ⟨r*y,by rw [AtlasSpectral.split_high _ _ _ _ _ hn]; simp [hy]⟩
  · have h:n=0∨n=1 := by omega
    rcases h with rfl|rfl
    · exact ⟨1,by rw [AtlasSpectral.e0]; simp⟩
    · refine ⟨c 0*c 1*c 2*c 3,?_⟩
      unfold AtlasSpectral.actualE AtlasSpectral.tot
      have he := AtlasSpectral.ep1 (r:ℚ) (fun j=>(c j:ℚ)) (fun j=>(b j:ℚ)) (fun j=>(a j:ℚ))
      unfold AtlasSpectral.actualEp at he
      rw [AtlasSpectral.newton_lo _ _ _ (AtlasSpectral.tr4_lo _ _ _ _),he]
      simp
#print axioms ep_integer_all
#print axioms e_integer_all
#print axioms ep_poly
#print axioms ep_integer_from_poly
end AtlasFormalR

namespace AtlasRaw137
def actualFactInt (raw:Fin 137→Int)(r:Int)(j:Fin 4) : Int×Int×Int :=
  let t:=raw (blockIdx j 0)
  let n:=raw (blockIdx j 1)
  let P:=raw (blockIdx j 2)
  let Y:=raw (blockIdx j 3)
  let Z:=raw (blockIdx j 4)
  let L:=raw (blockIdx j 5)
  let N:=raw (blockIdx j 6)
  let k:Int:=if j=3 then 4 else 16
  let dlt:=t^2+r*n
  let a:=L^3+k*N^3
  let b:=3*r*(P*L^2+k*Z*N^2)
  let c:=3*r^2*dlt*(L*P^2+k*N*Z^2)-Y^2*N
  let d1:=r^2*dlt*(P^3+k*Z^3)-Y^2*Z
  (c,dlt*b*d1,a*dlt*r*d1*d1)
lemma actualFact_cast (raw:Fin 137→Int)(r:Int)(j:Fin 4) :
  actualFact raw (r:ℚ) j=(((actualFactInt raw r j).1:ℚ),((actualFactInt raw r j).2.1:ℚ),((actualFactInt raw r j).2.2:ℚ)) := by
  unfold actualFact actualFactInt readBlock
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  split_ifs <;> norm_num
lemma srcE_int (raw:Fin 137→Int)(r:Int)(j:Fin 82):∃ e:Int,(e:ℚ)=srcE raw (r:ℚ) j := by
  unfold srcE
  simp only [actualFact_cast]
  exact AtlasFormalR.e_integer_all r _ _ _ j.val
lemma srcEp_int (raw:Fin 137→Int)(r:Int)(j:Fin 82):∃ e:Int,(e:ℚ)=srcEp raw (r:ℚ) j := by
  unfold srcEp
  simp only [actualFact_cast]
  exact AtlasFormalR.ep_integer_all r _ _ _ j.val
#print axioms actualFact_cast
#print axioms srcE_int
#print axioms srcEp_int
end AtlasRaw137

