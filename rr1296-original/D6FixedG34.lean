import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Coprime.Lemmas

namespace GammaActualTwoPulledBack
open Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
def mon (s u : R) (a b : ℕ) := s^a*(s*u)^b
def oldMono (u : R) (a b : ℕ) := 2^((a+b)/3)*u^(3*((a+b)/3)+b)
theorem actual_reduce_mon (s u : R) (a b : ℕ) (h : s^3=2*u^3) :
    mon s u a b=s^((a+b)%3)*oldMono u a b := by
  unfold mon oldMono
  have hd : (a+b)%3+3*((a+b)/3)=a+b := Nat.mod_add_div _ _
  calc
    s^a*(s*u)^b = s^(a+b)*u^b := by rw [mul_pow,pow_add];ring
    _=s^((a+b)%3+3*((a+b)/3))*u^b := by rw [hd]
    _=s^((a+b)%3)*(2^((a+b)/3)*u^(3*((a+b)/3)+b)) := by simp only [pow_add,pow_mul,h,mul_pow];ring
def old_group (u : R) (ab : ι→ℕ×ℕ) (val : ι→R) (t : Fin 3) : R :=
    ∑ i, if ((ab i).1+(ab i).2)%3=t.val then val i*oldMono u (ab i).1 (ab i).2 else 0
theorem actual_group_sum (s u : R) (h : s^3=2*u^3) (ab : ι→ℕ×ℕ) (val : ι→R) :
    (∑ i, val i*mon s u (ab i).1 (ab i).2)=
      ∑ t:Fin 3, s^t.val*old_group u ab val t := by
  simp only [old_group,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_reduce_mon s u _ _ h]
  simp only [mul_ite,mul_zero]
  let it : Fin 3 := ⟨((ab i).1+(ab i).2)%3,Nat.mod_lt _ (by decide)⟩
  have h_eq (j : Fin 3) : (((ab i).1+(ab i).2)%3=j.val) ↔ it=j := by
    change it.val=j.val ↔ it=j
    exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  simp only [h_eq,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  dsimp only [it]
  ring
theorem actual_g34_monomial_rows_zero (s u : R) (h : s^3=2*u^3)
    (ab : ι→ℕ×ℕ) (val : ι→R) (hz : ∀ t:Fin 3,old_group u ab val t=0) :
    ∑ i, val i*mon s u (ab i).1 (ab i).2=0 := by
  rw [actual_group_sum s u h]
  simp [hz]
#print axioms GammaActualTwoPulledBack.actual_g34_monomial_rows_zero

section Quad
variable {S : Type*} [CommRing S] [Nontrivial S]
noncomputable def pairPoly (a : S) : S[X] := X^2+C a*X+C (a^2)
theorem pairPolyMonic (a : S) : (pairPoly a).Monic := by
  unfold pairPoly
  have hh : (X^2 + (C a*X+C (a^2)) : S[X]).Monic := by
    apply Monic.add_of_left (monic_X_pow _)
    have hh : (C a*X+C (a^2) : S[X]).natDegree≤1 :=
      le_trans (natDegree_add_le ..) (max_le (le_trans (natDegree_mul_le ..) (by simp only [natDegree_C,natDegree_X,zero_add,le_refl]))
        (by simp only [natDegree_C,Nat.zero_le]))
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hh (by decide)))
  simpa only [add_assoc] using hh
theorem pairRoot_relation (a : S) :
    let p := pairPoly a
    let z := AdjoinRoot.root p
    let aa := AdjoinRoot.of p a
    z^2+aa*z+aa^2=0 := by
  dsimp only
  have h : AdjoinRoot.mk (pairPoly a) (pairPoly a)=0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk (pairPoly a) (X^2+C a*X+C (a^2))=0 at h
  simpa only [map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X] using h
theorem pairRoot_cube (a : S) :
    let p := pairPoly a
    (AdjoinRoot.root p)^3=(AdjoinRoot.of p a)^3 := by
  dsimp only
  have h := pairRoot_relation a
  linear_combination ((AdjoinRoot.root (pairPoly a))-(AdjoinRoot.of (pairPoly a) a))*h
theorem pair_value_has_two_coefficients (a A B Cc t : S)
    (h : let p := pairPoly a
         let z := AdjoinRoot.root p
         let w := AdjoinRoot.of p t * z
         AdjoinRoot.of p A+w*AdjoinRoot.of p B+w^2*AdjoinRoot.of p Cc=0) :
    A-(t*a)^2*Cc=0 ∧ t*B-t^2*a*Cc=0 := by
  let p := pairPoly a
  let f : S[X] := C (t*B-t^2*a*Cc)*X+C (A-(t*a)^2*Cc)
  have hv : AdjoinRoot.mk p f=0 := by
    dsimp only [f]
    simp only [map_add,map_mul,map_pow,map_sub,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
    change AdjoinRoot.of p A + (AdjoinRoot.of p t*AdjoinRoot.root p)*AdjoinRoot.of p B+
      (AdjoinRoot.of p t*AdjoinRoot.root p)^2*AdjoinRoot.of p Cc=0 at h
    have hh := pairRoot_relation a
    dsimp only at hh
    linear_combination h-(AdjoinRoot.of p t)^2*AdjoinRoot.of p Cc*hh
  have hD : p∣f := AdjoinRoot.mk_eq_zero.mp hv
  have hf : f.natDegree≤1 := le_trans (natDegree_add_le ..)
    (max_le (le_trans (natDegree_mul_le ..) (by simp only [natDegree_C,natDegree_X,zero_add,le_refl]))
      (by simp only [natDegree_C,Nat.zero_le]))
  have hp : p.natDegree=2 := by
    unfold p pairPoly
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow _
    · have H : (C a*X+C (a^2) : S[X]).natDegree≤1 :=
        le_trans (natDegree_add_le ..) (max_le (le_trans (natDegree_mul_le ..) (by simp only [natDegree_C,natDegree_X,zero_add,le_refl]))
      (by simp only [natDegree_C,Nat.zero_le]))
      simpa only [natDegree_X_pow] using lt_of_le_of_lt H (by decide : 1<2)
  have hdeg : f.degree<p.degree := by
    rw [degree_eq_natDegree (pairPolyMonic a).ne_zero,hp]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hf (by decide)))
  have hzero : f=0 := by
    have hm := (modByMonic_eq_zero_iff_dvd (pairPolyMonic a)).2 hD
    rw [(modByMonic_eq_self_iff (pairPolyMonic a)).2 hdeg] at hm
    exact hm
  have h0 := congrArg (fun g : S[X] => g.coeff 0) hzero
  have h1 := congrArg (fun g : S[X] => g.coeff 1) hzero
  exact ⟨by simpa only [f,coeff_add,coeff_C_mul,coeff_X_zero,mul_zero,zero_add,coeff_C_zero,coeff_zero] using h0,
    by simpa only [f,coeff_add,coeff_C_mul,coeff_X_one,mul_one,coeff_C_ne_zero (by decide : (1:ℕ)≠0),add_zero,coeff_zero] using h1⟩
#print axioms GammaActualTwoPulledBack.pair_value_has_two_coefficients

variable {T : Type*} [CommRing T]
theorem old_group_map (σ : R→+*T) (u : R) (ab : ι→ℕ×ℕ) (val : ι→R) (k : Fin 3) :
    σ (old_group u ab val k)=old_group (σ u) ab (σ ∘ val) k := by
  classical
  unfold old_group
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [Function.comp_apply,oldMono,map_ofNat, *]

end Quad

namespace Source
open AdjoinRoot
variable {L : Type*} [Field L] [CharZero L]
noncomputable def a0 (u i : L) := u^2*i/2
noncomputable def slide (i : L) : L[X] := X^3+C (8*i)
noncomputable def branch (u i : L) : L[X] := C (8*u^2*i)*X
noncomputable def oldPair (a : L) : L[X] := X^2-C (a^2)
noncomputable def ss (i : L) : AdjoinRoot (slide i) :=
    of (slide i) ((2:L)⁻¹)*root (slide i)
theorem a0_cube (u i : L) (hu : u^3=2) (hi : i^2= -1) :
    a0 u i ^3= -i/2 := by
  unfold a0
  field_simp
  linear_combination i^3*((u^3+2)*hu)+4*i*hi
theorem slide_root_cube (i : L) : (root (slide i))^3= -of (slide i) (8*i) := by
  have h : mk (slide i) (slide i)=0 := mk_self
  change mk (slide i) (X^3+C (8*i))=0 at h
  simp only [map_add,map_pow,mk_X,mk_C] at h
  linear_combination h
theorem ss_cube (u i : L) (hu : u^3=2) (hi : i^2= -1) :
    (ss i)^3=2*(of (slide i) (a0 u i))^3 := by
  unfold ss
  rw [mul_pow,slide_root_cube,←map_pow,←map_pow,a0_cube u i hu hi,←map_neg,←map_mul,
    ←map_ofNat (of (slide i)) 2,←map_mul]
  congr 1
  ring
theorem scale_ss (i : L) : (2:AdjoinRoot (slide i))*ss i=root (slide i) := by
  unfold ss
  rw [←mul_assoc,←map_ofNat (of (slide i)) 2,←map_mul,
    mul_inv_cancel₀ (by norm_num : (2:L)≠0),map_one,one_mul]
theorem scale_branch (u i : L) :
    32*(ss i*of (slide i) (a0 u i))=mk (slide i) (branch u i) := by
  unfold ss branch
  rw [map_mul,mk_C,mk_X]
  have h : (32:AdjoinRoot (slide i))*of (slide i) ((2:L)⁻¹)*of (slide i) (a0 u i)=
      of (slide i) (8*u^2*i) := by
    rw [←map_ofNat (of (slide i)) 32,←map_mul,←map_mul]
    congr 1
    unfold a0
    ring
  linear_combination root (slide i)*h

noncomputable def oldWeights (P0 : L[X]) (ab : ι→ℕ×ℕ) (c : ι→L) (j : ι) :
    AdjoinRoot P0 := of P0 (c j*((2:L)^(ab j).1*32^(ab j).2))
noncomputable def mkTrip (ab : ι→ℕ×ℕ) (c : ι→L) (k : ℕ) : L[X] :=
    ∑ j, if (ab j).2=k then C (c j)*X^(ab j).1 else 0
theorem actual_pack_values (ab : ι→ℕ×ℕ) (c : ι→L) (Z : L[X]) (h : ∀j,(ab j).2≤2) :
    mkTrip ab c 0 + mkTrip ab c 1*Z + mkTrip ab c 2*Z^2 =
      ∑ j,C (c j)*X^(ab j).1*Z^(ab j).2 := by
  simp only [mkTrip,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h0 := h j
  interval_cases hh : (ab j).2 <;> simp [hh] <;> ring

theorem actual_single_from_old (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (ab : ι→ℕ×ℕ) (c : ι→L) (hb : ∀j,(ab j).2≤2)
    (h : ∀t,old_group (root (oldPair (a0 u i))) ab (oldWeights (oldPair (a0 u i)) ab c) t=0) :
    slide i ∣ mkTrip ab c 0+mkTrip ab c 1*branch u i+mkTrip ab c 2*(branch u i)^2 := by
  let D := slide i
  let a := a0 u i
  let P0 := oldPair a
  let z := of D a
  let σ : AdjoinRoot P0→+*AdjoinRoot D := lift (of D) z (by simp [P0,oldPair,z])
  have hz : σ (root P0)=z := lift_root _
  have hφ (j : ι) : σ (oldWeights P0 ab c j)= of D (c j*((2:L)^(ab j).1*32^(ab j).2)) := lift_of _
  have hRows : ∀t,old_group z ab (σ ∘ oldWeights P0 ab c) t=0 := by
    intro t
    have hh := congrArg σ (h t)
    rw [map_zero,old_group_map σ, hz] at hh
    exact hh
  have zz := actual_g34_monomial_rows_zero (ss i) z (ss_cube u i hu hi) ab _ hRows
  rw [actual_pack_values ab c _ hb,←mk_eq_zero,map_sum]
  have hv (j : ι) : mk D (C (c j)*X^(ab j).1*(branch u i)^(ab j).2)=
       (σ ∘ oldWeights P0 ab c) j * mon (ss i) z (ab j).1 (ab j).2 := by
    rw [Function.comp_apply,hφ,map_mul,map_mul,map_pow,map_pow,mk_X,mk_C,
      ←scale_ss i,←scale_branch u i]
    unfold mon
    simp only [map_mul,map_pow,map_ofNat,mul_pow]
    ring
  exact (Finset.sum_congr rfl (fun j _=>hv j)).trans zz

#print axioms GammaActualTwoPulledBack.Source.actual_single_from_old

theorem actual_complement_from_old (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (ab : ι→ℕ×ℕ) (c : ι→L) (hb : ∀j,(ab j).2≤2)
    (h : ∀t,old_group (root (pairPoly (a0 u i))) ab (oldWeights (pairPoly (a0 u i)) ab c) t=0) :
    slide i ∣ (mkTrip ab c 0-(branch u i)^2*mkTrip ab c 2) ∧
    slide i ∣ (branch u i*mkTrip ab c 1-(branch u i)^2*mkTrip ab c 2) := by
  let D := slide i
  let a := a0 u i
  let P0 := pairPoly a
  let F := AdjoinRoot D
  have hDegConst : (C (8*i):L[X]).degree < (X^3:L[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by decide)
  have hD : D.Monic := (monic_X_pow 3).add_of_left hDegConst
  have hDF : D.degree≠0 := by
    have H : D.degree=(3:WithBot ℕ) := by
      unfold D slide
      rw [degree_add_eq_left_of_degree_lt hDegConst,degree_X_pow]
      rfl
    rw [H]; decide
  letI : Nontrivial F := (of.injective_of_degree_ne_zero hDF).nontrivial
  let aa := of D a
  let p := pairPoly aa
  let s := of p (ss i)
  let U := root p
  let ψ : L→+*AdjoinRoot p := (of p).comp (of D)
  let σ : AdjoinRoot P0→+*AdjoinRoot p := lift ψ U (by
    have hv := pairRoot_relation aa
    simp only [P0,pairPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      RingHom.comp_apply,map_pow,ψ]
    simpa only [p,U,aa] using hv)
  have hU : σ (root P0)=U := lift_root _
  have hφ (j : ι) : σ (oldWeights P0 ab c j)= ψ (c j*((2:L)^(ab j).1*32^(ab j).2)) := lift_of _
  have hs : s^3=2*U^3 := by
    have h0 := congrArg (of p) (ss_cube u i hu hi)
    simp only [map_pow,map_mul,map_ofNat] at h0
    rw [pairRoot_cube aa]
    exact h0
  have hRows : ∀t,old_group U ab (σ ∘ oldWeights P0 ab c) t=0 := by
    intro t
    have hh := congrArg σ (h t)
    rw [map_zero,old_group_map σ,hU] at hh
    exact hh
  have z0 := actual_g34_monomial_rows_zero s U hs ab _ hRows
  let F0 := mk D (mkTrip ab c 0)
  let F1 := mk D (mkTrip ab c 1)
  let F2 := mk D (mkTrip ab c 2)
  let t := 32*ss i
  let w := of p t*U
  have hx : (of p) (root D)=2*s := by
    rw [←scale_ss i]
    simp [s,map_ofNat]
  have hw : w=32*(s*U) := by
    simp only [w,t,s,map_mul,map_ofNat]
    ring
  have hh : of p F0+w*of p F1+w^2*of p F2=0 := by
    have j' (j : ι) : of p (of D (c j))*(of p (root D))^(ab j).1*w^(ab j).2 =
       (σ ∘ oldWeights P0 ab c) j * mon s U (ab j).1 (ab j).2 := by
      rw [Function.comp_apply,hφ,hx,hw]
      unfold mon ψ
      simp only [RingHom.comp_apply, map_mul,map_pow,map_ofNat,mul_pow]
      ring
    have hpack (k : ℕ) : of p (mk D (mkTrip ab c k)) =
        ∑ j, if (ab j).2=k then of p (of D (c j))*(of p (root D))^(ab j).1 else 0 := by
      unfold mkTrip
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp [mk_C,mk_X, *]
    unfold F0 F1 F2
    rw [hpack,hpack,hpack]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) z0
    intro j _
    rw [←j']
    have H := hb j
    interval_cases e : (ab j).2 <;> simp [e] <;> ring
  obtain ⟨hA,hB⟩ := pair_value_has_two_coefficients aa F0 F1 F2 t hh
  have hy : t*aa=mk D (branch u i) := by
    exact (by simpa only [t,aa,mul_assoc] using (scale_branch u i))
  have hB' : t*aa*F1-(t*aa)^2*F2=0 := by linear_combination aa*hB
  rw [hy] at hA hB'
  constructor
  · apply mk_eq_zero.mp
    simpa only [map_pow,map_mul,map_sub,F0,F2] using hA
  · apply mk_eq_zero.mp
    simpa only [map_pow,map_mul,map_sub,F1,F2] using hB'

#print axioms GammaActualTwoPulledBack.Source.actual_complement_from_old

noncomputable def masterEntry (P0 : L[X]) (ab : ι→ℕ×ℕ) (t : Fin 3) (b : Fin 2) (j : ι) : L :=
  let ex := (ab j).1+(ab j).2
  if ex%3=t.val then 2^(ex/3)*((X^(3*(ex/3)+(ab j).2))%ₘ P0).coeff b.val else 0

theorem source_master_row_coeff (P0 : L[X]) (hm : P0.Monic) (hd : P0.natDegree=2)
    (ab : ι→ℕ×ℕ) (c : ι→L) (t : Fin 3) (b : Fin 2) :
    (modByMonicHom hm (old_group (root P0) ab (oldWeights P0 ab c) t)).coeff b.val =
      ∑ j, masterEntry P0 ab t b j*(c j*((2:L)^(ab j).1*32^(ab j).2)) := by
  classical
  have hLane (v : L) (n : ℕ) :
      modByMonicHom hm (of P0 v*root P0^n) = v • ((X^n)%ₘ P0) := by
    change modByMonicHom hm ((algebraMap L (AdjoinRoot P0)) v * root P0^n) = _
    rw [←Algebra.smul_def,map_smul,←mk_X,←map_pow,modByMonicHom_mk]
  unfold old_group
  simp only [map_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [masterEntry,oldWeights,oldMono]
  split
  · rename_i hj
    rw [←map_ofNat (of P0) 2, ←map_pow,←mul_assoc,←map_mul,hLane,coeff_smul]
    simp only [smul_eq_mul]
    ring
  · rename_i hj
    simp [hj]

theorem source_master_rows_give_old_zero (P0 : L[X]) (hm : P0.Monic) (hd : P0.natDegree=2)
    (ab : ι→ℕ×ℕ) (c : ι→L)
    (H : ∀t b,∑ j, masterEntry P0 ab t b j*(c j*((2:L)^(ab j).1*32^(ab j).2))=0) :
    ∀t,old_group (root P0) ab (oldWeights P0 ab c) t=0 := by
  intro t
  apply (powerBasisAux' hm).repr.injective
  ext b
  rw [map_zero,Finsupp.zero_apply,powerBasisAux'_repr_apply_to_fun]
  let i : Fin 2 := ⟨b.val,hd▸b.isLt⟩
  exact Eq.trans (source_master_row_coeff P0 hm hd ab c t i) (H t i)
#print axioms GammaActualTwoPulledBack.Source.source_master_rows_give_old_zero
end Source
end GammaActualTwoPulledBack


namespace GammaActualG3G4
open Polynomial
variable {K : Type*} [CommRing K]
noncomputable def norm3 (P A B Cc : K[X]) := A^3+P*(B^3+P*Cc^3)-C 3*P*A*B*Cc
theorem singleton (P z D A B Cc : K[X])
    (hP : D ∣ P-z^3) (hF : D ∣ A+z*B+z^2*Cc) :
    D ∣ norm3 P A B Cc := by
  rcases hP with ⟨p,hp⟩
  rcases hF with ⟨v,hv⟩
  refine ⟨v*(A^2+(z*B)^2+(z^2*Cc)^2-A*(z*B)-A*(z^2*Cc)-(z*B)*(z^2*Cc))+
      p*(B^3+(P+z^3)*Cc^3-3*A*B*Cc),?_⟩
  unfold norm3
  rw [map_ofNat]
  linear_combination (A^2+(z*B)^2+(z^2*Cc)^2-A*(z*B)-A*(z^2*Cc)-(z*B)*(z^2*Cc))*hv+
      (B^3+(P+z^3)*Cc^3-3*A*B*Cc)*hp

theorem complement (P z D A B Cc : K[X])
    (hP : D^2 ∣ P-z^3) (hA : D ∣ A-z^2*Cc) (hB : D ∣ z*B-z^2*Cc) :
    D^2 ∣ norm3 P A B Cc := by
  rcases hP with ⟨p,hp⟩
  rcases hA with ⟨a,ha⟩
  rcases hB with ⟨b,hb⟩
  refine ⟨(a+b)*(D*(a^2-a*b+b^2)) +
      (3*z^2*Cc)*(a^2-a*b+b^2)+p*(B^3+(P+z^3)*Cc^3-3*A*B*Cc),?_⟩
  unfold norm3
  rw [map_ofNat]
  let Y := z^2*Cc
  have hAa : A=Y+D*a := by dsimp [Y]; linear_combination ha
  have hBb : z*B=Y+D*b := by dsimp [Y];linear_combination hb
  have e₀ : A^3+(z*B)^3+Y^3-3*A*(z*B)*Y=
      D^2*((a+b)*(D*(a^2-a*b+b^2)) + (3*Y)*(a^2-a*b+b^2)) := by
    rw [hAa,hBb]
    ring
  dsimp only [Y] at e₀
  linear_combination e₀ + (B^3+(P+z^3)*Cc^3-3*A*B*Cc)*hp

theorem overlap (P z D A B Cc : K[X])
    (hZ : IsCoprime D z) (h3 : IsCoprime D (3:K[X]))
    (hF : D ∣ A+z*B+z^2*Cc) (hA : D ∣ A-z^2*Cc) (hB : D ∣ z*B-z^2*Cc) :
    D^3 ∣ norm3 P A B Cc := by
  rcases hF with ⟨t,ht⟩
  rcases hA with ⟨a,ha⟩
  rcases hB with ⟨b,hb⟩
  have hc0 : D ∣ 3*z^2*Cc := ⟨t-a-b,by linear_combination ht-ha-hb⟩
  obtain ⟨c,hc⟩ := (h3.mul_right (hZ.pow_right (n:=2))).dvd_of_dvd_mul_left hc0
  have hA' : D ∣ A := ⟨a+z^2*c,by linear_combination ha+z^2*hc⟩
  have hB' : D ∣ B := hZ.dvd_of_dvd_mul_left ⟨b+z^2*c,by linear_combination hb+z^2*hc⟩
  obtain ⟨a',ha'⟩ := hA'
  obtain ⟨b',hb'⟩ := hB'
  refine ⟨norm3 P a' b' c,?_⟩
  unfold norm3
  rw [ha',hb',hc]
  ring
#print axioms GammaActualG3G4.singleton
#print axioms GammaActualG3G4.complement
#print axioms GammaActualG3G4.overlap

section Actual
variable {L : Type*} [Field L] [CharZero L]
noncomputable def sourceP : L[X] := 128*X^6-8192
noncomputable def support (i : L) : L[X] := X^3 + C (8*i)
noncomputable def branch (u i : L) : L[X] := C (8*u^2*i)*X
theorem support_eq (i : L) (hi : i^2= -1) :
    support i * support (-i) = X^6+(64:L[X]) := by
  have h := congrArg (C : L→+*L[X]) hi
  simp only [map_pow,map_neg,map_one] at h
  unfold support
  simp only [map_neg,map_mul,map_ofNat]
  linear_combination -64*h

theorem sourceP_diff (u i : L) (hu : u^3=2) (hi : i^2= -1) :
    sourceP-(branch u i)^3=128*(support i)^2 := by
  have h := congrArg (C : L→+*L[X]) hi
  have g := congrArg (C : L→+*L[X]) hu
  simp only [map_pow,map_neg,map_one,map_ofNat] at h g
  unfold sourceP branch support
  simp only [map_pow,map_mul,map_ofNat]
  linear_combination
    -(512*X^3*(C i)^3*((C u)^3+2))*g+
    (-2048*X^3*C i-8192)*h

theorem support_branch_coprime (u i : L) (hu : u^3=2) (hi : i^2= -1) :
    IsCoprime (support i) (branch u i) := by
  have hi0 : i≠0 := by intro h; rw [h] at hi; norm_num at hi
  have hu0 : u≠0 := by intro h; rw [h] at hu; norm_num at hu
  have h₁ : 8*i ≠ 0 := mul_ne_zero (by norm_num) hi0
  have h₂ : 8*u^2*i ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hu0)) hi0
  refine ⟨C ((8*i)⁻¹), -C ((8*i)⁻¹)*C ((8*u^2*i)⁻¹)*X^2,?_⟩
  have a : C ((8*i)⁻¹)*C (8*i)=(1:L[X]) := by rw [←map_mul, inv_mul_cancel₀ h₁,map_one]
  have b : C ((8*u^2*i)⁻¹)*C (8*u^2*i)=(1:L[X]) := by rw [←map_mul, inv_mul_cancel₀ h₂,map_one]
  unfold support branch
  linear_combination a - C ((8*i)⁻¹)*X^3*b

theorem conjugate_support_coprime (i : L) (hi : i^2= -1) :
    IsCoprime (support i) (support (-i)) := by
  have hi0 : i≠0 := by intro h; rw [h] at hi; norm_num at hi
  have h₀ : (16:L)*i≠0 := mul_ne_zero (by norm_num) hi0
  let g : L[X] := C ((16*i)⁻¹)
  refine ⟨g,-g,?_⟩
  have h : g*C (16*i)=1 := by
    unfold g
    rw [←map_mul,inv_mul_cancel₀ h₀,map_one]
  unfold support
  simp only [map_mul,map_neg,map_ofNat] at h ⊢
  linear_combination h

theorem actual_g34_overlap (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (A B Cc : L[X])
    (hF : support i ∣ A+branch u i*B+(branch u i)^2*Cc)
    (hF' : support (-i) ∣ A+branch u (-i)*B+(branch u (-i))^2*Cc)
    (hA : support i ∣ A-(branch u i)^2*Cc)
    (hB : support i ∣ branch u i*B-(branch u i)^2*Cc) :
    (X^6+64)*(support i)^2 ∣ norm3 sourceP A B Cc := by
  have hi' : (-i)^2= -1 := by simpa using hi
  have h3 : IsCoprime (support i) (3:L[X]) := by
    refine ⟨0,C ((3:L)⁻¹),?_⟩
    rw [zero_mul,zero_add,←map_ofNat (C : L→+* L[X]) 3,←map_mul,
      inv_mul_cancel₀ (by norm_num : (3:L)≠0),map_one]
  have hm : support (-i) ∣ norm3 sourceP A B Cc := by
    exact singleton _ _ _ _ _ _ ⟨128*support (-i),by rw [sourceP_diff u (-i) hu hi'];ring⟩ hF'
  have hp := overlap sourceP (branch u i) (support i) A B Cc
    (support_branch_coprime u i hu hi) h3 hF hA hB
  have h := ((conjugate_support_coprime i hi).pow_left (m:=3)).mul_dvd hp hm
  rw [← support_eq i hi]
  convert h using 1
  ring
#print axioms GammaActualG3G4.actual_g34_overlap

theorem actual_g34_all_flags (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (A B Cc : L[X]) (g3 g4 : Bool)
    (hF : g3=true → support i ∣ A+branch u i*B+(branch u i)^2*Cc)
    (hF' : g3=true → support (-i) ∣ A+branch u (-i)*B+(branch u (-i))^2*Cc)
    (hA : g4=true → support i ∣ A-(branch u i)^2*Cc)
    (hB : g4=true → support i ∣ branch u i*B-(branch u i)^2*Cc) :
    (X^6+64)^(if g3 then 1 else 0)*(support i)^(if g4 then 2 else 0) ∣ norm3 sourceP A B Cc := by
  have hi' : (-i)^2= -1 := by simpa using hi
  have hpp : (support i)^2 ∣ sourceP-(branch u i)^3 :=
    ⟨128,by rw [sourceP_diff u i hu hi];ring⟩
  cases g3 <;> cases g4
  · simpa only [Bool.false_eq_true,ite_false,pow_zero,one_mul] using (one_dvd (norm3 sourceP A B Cc))
  · simp only [Bool.false_eq_true,if_false,if_true,pow_zero,one_mul]
    exact complement _ _ _ _ _ _ hpp (hA rfl) (hB rfl)
  · simp only [if_true,Bool.false_eq_true,if_false,pow_one,pow_zero,mul_one]
    rw [← support_eq i hi]
    have hp := singleton sourceP (branch u i) (support i) A B Cc
      (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) hpp) (hF rfl)
    have hm := singleton sourceP (branch u (-i)) (support (-i)) A B Cc
      ⟨128*support (-i),by rw [sourceP_diff u (-i) hu hi'];ring⟩ (hF' rfl)
    exact (conjugate_support_coprime i hi).mul_dvd hp hm
  · simpa only [if_true,pow_one] using actual_g34_overlap u i hu hi A B Cc (hF rfl) (hF' rfl) (hA rfl) (hB rfl)
#print axioms GammaActualG3G4.actual_g34_all_flags
end Actual
end GammaActualG3G4

namespace GammaActualG34Frozen
open Polynomial AdjoinRoot GammaActualTwoPulledBack GammaActualTwoPulledBack.Source
variable {ι : Type*} [Fintype ι] {L : Type*} [Field L] [CharZero L]
theorem reflect_in_g3_same (u i : L) : oldPair (a0 u (-i))=oldPair (a0 u i) := by
  unfold oldPair a0
  congr 2
  ring
theorem actual_G34_from_old_group (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (ab : ι→ℕ×ℕ) (c : ι→L) (hb : ∀j,(ab j).2≤2) (g3 g4 : Bool)
    (h3 : g3=true → ∀t,old_group (root (oldPair (a0 u i))) ab (oldWeights (oldPair (a0 u i)) ab c) t=0)
    (h4 : g4=true → ∀t,old_group (root (pairPoly (a0 u i))) ab (oldWeights (pairPoly (a0 u i)) ab c) t=0) :
    (X^6+64)^(if g3 then 1 else 0)*(slide i)^(if g4 then 2 else 0) ∣
      GammaActualG3G4.norm3 GammaActualG3G4.sourceP (mkTrip ab c 0) (mkTrip ab c 1) (mkTrip ab c 2) := by
  have hi' : (-i)^2= -1 := by simpa using hi
  exact GammaActualG3G4.actual_g34_all_flags u i hu hi _ _ _ g3 g4
    (fun h => by simpa only [mul_comm, slide, GammaActualTwoPulledBack.Source.branch, GammaActualG3G4.support, GammaActualG3G4.branch] using actual_single_from_old u i hu hi ab c hb (h3 h))
    (fun h => by simpa only [mul_comm, slide, GammaActualTwoPulledBack.Source.branch, GammaActualG3G4.support, GammaActualG3G4.branch] using actual_single_from_old u (-i) hu hi' ab c hb (by rw [reflect_in_g3_same];exact h3 h))
    (fun h => (actual_complement_from_old u i hu hi ab c hb (h4 h)).1)
    (fun h => (actual_complement_from_old u i hu hi ab c hb (h4 h)).2)

theorem oldPair_monic (a : L) : (oldPair a).Monic := by
  unfold oldPair
  rw [sub_eq_add_neg]
  refine (monic_X_pow 2).add_of_left ?_
  rw [degree_neg,degree_X_pow]
  exact lt_of_le_of_lt degree_C_le (by decide)
theorem oldPair_degree (a : L) : (oldPair a).natDegree=2 := by
  unfold oldPair
  rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · simp only [natDegree_neg,natDegree_C,natDegree_X_pow]
    decide
theorem pairPoly_degree (a : L) : (pairPoly a).natDegree=2 := by
  unfold pairPoly
  rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · have hh : (C a*X+C (a^2) : L[X]).natDegree≤1 :=
      le_trans (natDegree_add_le ..)
       (max_le (le_trans (natDegree_mul_le ..) (by simp only [natDegree_C,natDegree_X,zero_add,le_refl]))
        (by simp only [natDegree_C,Nat.zero_le]))
    simpa only [natDegree_X_pow] using lt_of_le_of_lt hh (by decide : 1<2)

theorem actual_G34_master_flags (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (ab : ι→ℕ×ℕ) (c : ι→L) (hb : ∀j,(ab j).2≤2) (g3 g4 : Bool)
    (h3 : g3=true → ∀t b,∑ j,masterEntry (oldPair (a0 u i)) ab t b j*(c j*((2:L)^(ab j).1*32^(ab j).2))=0)
    (h4 : g4=true → ∀t b,∑ j,masterEntry (pairPoly (a0 u i)) ab t b j*(c j*((2:L)^(ab j).1*32^(ab j).2))=0) :
    (X^6+64)^(if g3 then 1 else 0)*(slide i)^(if g4 then 2 else 0) ∣
      GammaActualG3G4.norm3 GammaActualG3G4.sourceP (mkTrip ab c 0) (mkTrip ab c 1) (mkTrip ab c 2) :=
  actual_G34_from_old_group u i hu hi ab c hb g3 g4
    (fun h => source_master_rows_give_old_zero _ (oldPair_monic _) (oldPair_degree _) ab c (h3 h))
    (fun h => source_master_rows_give_old_zero _ (pairPolyMonic _) (pairPoly_degree _) ab c (h4 h))
#print axioms GammaActualG34Frozen.actual_G34_master_flags
end GammaActualG34Frozen
