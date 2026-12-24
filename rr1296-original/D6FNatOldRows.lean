import D6FixedStart
import D6FixedG78Monic
import D6FixedSmall
import D6FixedInfinity


namespace GammaActualQuarticOrders
open Polynomial AdjoinRoot GammaIntegralJetRows GammaFixedSupportLift GammaActualG7G8
open GammaActualQuarticChartFixed
variable {L : Type*} [Field L] [CharZero L] {ι : Type*} [Fintype ι]

theorem norm_from_first (P A B Q Z D : L[X]) (hp : D∣P-Z^3) (hf : D∣f A B Q Z) :
    D∣norm3 P A B Q := by
  rcases hp with ⟨E,hE⟩
  rcases hf with ⟨V,hF⟩
  refine ⟨V*(A^2+(B*Z)^2+(Q*Z^2)^2-A*(B*Z)-A*(Q*Z^2)-(B*Z)*(Q*Z^2))+
      E*(B^3+(P+Z^3)*Q^3-3*A*B*Q),?_⟩
  unfold f at hF
  unfold norm3
  rw [map_ofNat]
  linear_combination (A^2+(B*Z)^2+(Q*Z^2)^2-A*(B*Z)-A*(Q*Z^2)-(B*Z)*(Q*Z^2))*hF+
      (B^3+(P+Z^3)*Q^3-3*A*B*Q)*hE

theorem value_prefix_gives_eval (D0 Z0 : L[X]) (hm : (oldD D0).Monic)
    (ab : ι→ℕ×ℕ) (c : ι→L) (hb : ∀j,(ab j).2≤2)
    (hV : ∀r,∑j,(c j*((2:L)^(ab j).1*32^(ab j).2))*trueMasterValue D0 Z0 hm ab r j=0) :
    D0∣f (pack ab c 0) (pack ab c 1) (pack ab c 2) Z0 :=
by
  let V := fun j=>oldValue (AdjoinRoot.root (oldD D0))
    (AdjoinRoot.mk (oldD D0) (oldZ Z0)) (ab j).1 (ab j).2
  have hz : ∑j,oldWeight (oldD D0) ab c j*V j=0 := by
    apply (AdjoinRoot.powerBasisAux' hm).repr.injective
    ext r
    rw [map_zero,Finsupp.zero_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
    simp_rw [oldWeight_exact, ← show ∀(k:L)(y:AdjoinRoot (oldD D0)),
      k • y = AdjoinRoot.of (oldD D0) k*y from fun k y => Algebra.smul_def k y]
    simp only [map_sum,map_smul,finsetSum_coeff,coeff_smul,smul_eq_mul]
    exact hV r
  let σ := scaleMap D0
  have hx : σ (AdjoinRoot.root (oldD D0))=oldCoordinate D0 := AdjoinRoot.lift_root _
  have hy : σ (AdjoinRoot.mk (oldD D0) (oldZ Z0))=oldW D0 Z0 := scaleMap_Z D0 Z0
  have hc (j : ι) : σ (oldWeight (oldD D0) ab c j)=oldWeight D0 ab c j := by
    rw [oldWeight_exact,oldWeight_exact]
    exact AdjoinRoot.lift_of _
  have hv : ∑j,oldWeight D0 ab c j*
      oldValue (oldCoordinate D0) (oldW D0 Z0) (ab j).1 (ab j).2=0 := by
    simpa only [map_sum,map_mul,map_zero,hc,V,oldValue,map_pow,hx,hy] using congrArg σ hz
  unfold f
  rw [actual_eval_pack ab c Z0 hb,←AdjoinRoot.mk_eq_zero,map_sum]
  have hval (j : ι) :
      AdjoinRoot.mk D0 (C (c j)*oldValue (X:L[X]) Z0 (ab j).1 (ab j).2) =
      oldWeight D0 ab c j*oldValue (oldCoordinate D0) (oldW D0 Z0) (ab j).1 (ab j).2 := by
    unfold oldValue
    rw [map_mul,map_mul,map_pow,map_pow,oldCoordinate_exact D0,oldW_exact D0 Z0]
    have h := actual_value_scaled (oldCoordinate D0) (oldW D0 Z0) (ab j).1 (ab j).2
    unfold oldValue at h
    rw [h,←mul_assoc]
    rfl
  simpa only [hval] using hv

theorem power_of_prefix {M : Type*} [CommMonoid M] (D N : M) (k : Nat) (hk : k≤2)
    (h1 : 1≤k→D∣N) (h2 : 2≤k→D^2∣N) : D^k∣N := by
  have H : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases H with H|H|H
  · simp [H]
  · rw [H,pow_one]
    exact h1 (by omega)
  · rw [H]
    exact h2 (by omega)
set_option maxHeartbeats 800000 in
theorem actual_order_upto_two (u : L) (hu : u^3=2) (r : Bool) (k : Nat) (hk : k≤2)
    (ab : ι→ℕ×ℕ) (c : ι→L) (hb : ∀j,(ab j).2≤2)
    (hm : (oldD (if r then reflectX (D (C u)) else D (C u))).Monic)
    (hV : 1≤k →
      let Dt := if r then reflectX (D (C u)) else D (C u)
      let Zt := if r then reflectX (Z (C u)) else Z (C u)
      ∀i,∑j,(c j*((2:L)^(ab j).1*32^(ab j).2))*trueMasterValue Dt Zt hm ab i j=0)
    (hT : 2≤k →
      let Dt := if r then reflectX (D (C u)) else D (C u)
      let Zt := if r then reflectX (Z (C u)) else Z (C u)
      ∀i,∑j,(c j*((2:L)^(ab j).1*32^(ab j).2))*trueMasterTangent Dt Zt hm ab i j=0) :
    (if r then reflectX (D (C u)) else D (C u))^k ∣
       norm3 P (pack ab c 0) (pack ab c 1) (pack ab c 2) := by
  let Dt := if r then reflectX (D (C u)) else D (C u)
  let Zt := if r then reflectX (Z (C u)) else Z (C u)
  change Dt^k ∣ norm3 P (pack ab c 0) (pack ab c 1) (pack ab c 2)
  have hU : (C u:L[X])^3=2 := by rw [←map_pow,hu,map_ofNat]
  have hE : (D (C u))∣P-(Z (C u))^3 := ⟨_,E_exact _ hU⟩
  have hE' : (reflectX (D (C u)))∣P-(reflectX (Z (C u)))^3 := by
    obtain ⟨E,hE⟩ := hE
    refine ⟨reflectX E,?_⟩
    have h := congrArg reflectX hE
    simpa only [map_sub,map_pow,map_mul,reflectX_P] using h
  apply power_of_prefix _ _ _ hk
  · intro h1
    have he : Dt ∣ P-Zt^3 := by
      cases r
      · exact hE
      · exact hE'
    have hf : Dt ∣ f (pack ab c 0) (pack ab c 1) (pack ab c 2) Zt :=
      @value_prefix_gives_eval L _ _ ι _ Dt Zt hm ab c hb (hV h1)
    exact norm_from_first P (pack ab c 0) (pack ab c 1) (pack ab c 2) Zt Dt he hf
  · intro h2
    exact actual_quartic_master_flags u hu r ab c hb hm (hV (by omega)) (hT h2)


#print axioms GammaActualQuarticOrders.actual_order_upto_two
end GammaActualQuarticOrders






namespace GammaActualAllFixedNat
open Polynomial GammaIntegralJetRows GammaActualFixedStartJoined
open GammaActualSmallMasterFibres GammaActualFixedInfinityRows
variable {L : Type*} [Field L] [CharZero L] {ι : Type*} [Fintype ι]
set_option maxHeartbeats 500000 in
theorem actual_local_fixed_H_nat (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (A B Q : L[X]) (f1 f3 f4 : Bool) (k7 k8 k5 k6 k9 : ℕ)
    (h5 : k5≤2) (h6 : k6≤2) (h9 : k9≤2)
    (g1 : f1=true → (X:L[X])^3∣ A+C (-16*u)*B+C (-16*u)^2*Q)
    (g34 : GammaFixedSupportCoprime.midB^(if f3 then 1 else 0)*
      (GammaFixedSupportCoprime.g4 i)^(if f4 then 2 else 0) ∣
      GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q)
    (g5a : 1≤k5 → GammaFixedSupportCoprime.g5 ∣ A)
    (g5b : 2≤k5 → GammaFixedSupportCoprime.g5 ∣ B)
    (g6a : 1≤k6 → GammaFixedSupportCoprime.g6 ∣ A)
    (g6b : 2≤k6 → GammaFixedSupportCoprime.g6 ∣ B)
    (g9a : 1≤k9 → GammaFixedSupportCoprime.g9 ∣ A)
    (g9b : 2≤k9 → GammaFixedSupportCoprime.g9 ∣ B)
    (g7 : (GammaActualG7G8.D (C u))^k7 ∣ GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q)
    (g8 : (GammaActualG7G8.reflectX (GammaActualG7G8.D (C u)))^k8 ∣
      GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q) :
    actualH u i (if f1 then 1 else 0) (if f3 then 1 else 0) (if f4 then 1 else 0)
      k5 k6 k7 k8 k9 ∣
      GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q := by
  let N := GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q
  have H1 : (X:L[X])^(3*(if f1 then 1 else 0))∣N := by
    cases f1
    · simp
    · simpa only [if_true,mul_one,N] using GammaFixedActualG2.actual_fixed_G1 A B Q u hu (g1 rfl)
  have H34 : GammaFixedSupportCoprime.midB^(if f3 then 1 else 0)*
      (GammaFixedSupportCoprime.g4 i)^(2*(if f4 then 1 else 0))∣N := by
    cases f4 <;> simpa only [if_false,if_true,Bool.false_eq_true,mul_zero,mul_one] using g34
  have Heq : N = GammaFixedRamifiedActual.cubicNorm (GammaFixedRamifiedActual.integralP : L[X]) A B Q := rfl
  obtain ⟨hP5,hP6,hP9⟩ := GammaFixedRamifiedActual.integralP_ramified (R:=L)
  have H5 : (GammaFixedSupportCoprime.g5:L[X])^k5∣N := by
    rw [Heq]
    exact GammaFixedRamifiedActual.ramified_g5_g6_g9 _ A B Q _ k5 h5 hP5 g5a g5b
  have H6 : (GammaFixedSupportCoprime.g6:L[X])^k6∣N := by
    rw [Heq]
    exact GammaFixedRamifiedActual.ramified_g5_g6_g9 _ A B Q _ k6 h6 hP6 g6a g6b
  have H9 : (GammaFixedSupportCoprime.g9:L[X])^k9∣N := by
    rw [Heq]
    exact GammaFixedRamifiedActual.ramified_g5_g6_g9 _ A B Q _ k9 h9 hP9 g9a g9b
  have H7 : (GammaFixedSupportCoprime.D (C u))^k7∣N := g7
  have H8 : (GammaFixedSupportCoprime.Dr (C u))^k8∣N := by
    rw [GammaFixedSupportCoprime.Dr_actual]
    exact g8
  exact GammaFixedSupportCoprime.actual_fixed_H_assembled u i hu hi N _ _ _ _ _ _ _ _ H1 H34 H5 H6 H7 H8 H9

def flag (b : Bool) : ℕ := if b then 1 else 0
structure Tag where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : ℕ
  b5 : ℕ
  b6 : Nat
  b7 : Nat
def Tag.d (x : Tag) : ℕ :=
  labelD (flag x.b0) (flag x.b1) (flag x.b2) (flag x.b3) x.b4 x.b5 x.b6 x.b7
def Tag.n (x : Tag) : ℕ := labelh x.d+6
def Tag.l (x : Tag) : ℕ := labell x.d
def Tag.dH (x : Tag) : ℕ :=
  3*flag x.b0+6*flag x.b2+6*flag x.b3+x.b4+2*x.b5+4*x.b6+4*x.b7+x.l
noncomputable def Tag.H (x : Tag) (u i : L) : L[X] :=
  actualH u i (flag x.b0) (flag x.b2) (flag x.b3)
    x.b4 x.b5 x.b6 x.b7 x.l
noncomputable def masterQuarticD (u : L) (r : Bool) :=
  if r then GammaActualG7G8.reflectX (GammaActualG7G8.D (C u)) else GammaActualG7G8.D (C u)
noncomputable def masterQuarticZ (u : L) (r : Bool) :=
  if r then GammaActualG7G8.reflectX (GammaActualG7G8.Z (C u)) else GammaActualG7G8.Z (C u)
theorem masterQuarticMonic (u : L) (r : Bool) :
    (GammaActualQuarticChartFixed.oldD (masterQuarticD u r)).Monic :=
  (GammaActualQuarticDMonic.actual_old_quartics_monic u r).1
noncomputable def masterQuarticValues (u : L) (r : Bool) (ab : ι→ℕ×ℕ)
    (i : Fin (GammaActualQuarticChartFixed.oldD (masterQuarticD u r)).natDegree) (j : ι) : L :=
  GammaActualQuarticChartFixed.trueMasterValue (masterQuarticD u r) (masterQuarticZ u r)
    (masterQuarticMonic u r) ab i j
noncomputable def masterQuarticTangents (u : L) (r : Bool) (ab : ι→ℕ×ℕ)
    (i : Fin (GammaActualQuarticChartFixed.oldD (masterQuarticD u r)).natDegree) (j : ι) : L :=
  GammaActualQuarticChartFixed.trueMasterTangent (masterQuarticD u r) (masterQuarticZ u r)
    (masterQuarticMonic u r) ab i j

structure OldRows (u i : L) (x : Tag) (ab : ι→ℕ×ℕ) (c : ι→L) where
  small : x.n ≤ 23
  b5ok : x.b4≤2
  b6ok : x.b5≤2
  quartic7 : x.b6≤2
  quartic8 : x.b7≤2
  power : ∀j,(ab j).2≤2
  order : ∀j,(ab j).1+2*(ab j).2≤x.n
  G1 : x.b0=true → ∀k<3, (∑j,if (ab j).1=k then legacyWeight ab c j*(-u/2)^(ab j).2 else 0)=0
  G2 : x.b1=true → ∀k<3, (∑j,if 23-((ab j).1+(23-x.n))-2*(ab j).2=k then
      legacyWeight ab c j*(u/2)^(ab j).2 else 0)=0
  G3 : x.b2=true → ∀t b, ∑ j, GammaActualTwoPulledBack.Source.masterEntry
      (GammaActualTwoPulledBack.Source.oldPair (GammaActualTwoPulledBack.Source.a0 u i)) ab t b j*
      legacyWeight ab c j=0
  G4 : x.b3=true → ∀t b, ∑ j, GammaActualTwoPulledBack.Source.masterEntry
      (GammaActualTwoPulledBack.pairPoly (GammaActualTwoPulledBack.Source.a0 u i)) ab t b j*
      legacyWeight ab c j=0
  G5 : ∀b<x.b4, (∑j, if (ab j).2=b then legacyWeight ab c j*(-1:L)^(ab j).1 else 0)=0
  G6A : ∀b<x.b5, (∑j, if (ab j).2=b then legacyWeight ab c j*ramA (ab j).1 else 0)=0
  G6B : ∀b<x.b5, (∑j, if (ab j).2=b then legacyWeight ab c j*ramB (ab j).1 else 0)=0
  G7V : 1≤x.b6 → ∀i,∑j, legacyWeight ab c j*masterQuarticValues u false ab i j=0
  G7T : 2≤x.b6 → ∀i,∑j, legacyWeight ab c j*masterQuarticTangents u false ab i j=0
  G8V : 1≤x.b7 → ∀i,∑j, legacyWeight ab c j*masterQuarticValues u true ab i j=0
  G8T : 2≤x.b7 → ∀i,∑j, legacyWeight ab c j*masterQuarticTangents u true ab i j=0
  G9 : ∀b<x.l, (∑j, if (ab j).2=b then legacyWeight ab c j else 0)=0

theorem OldRows.norm_H (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (x : Tag) (ab : ι→ℕ×ℕ) (c : ι→L) (old : OldRows u i x ab c) :
    x.H u i∣GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP (pack ab c 0) (pack ab c 1) (pack ab c 2) := by
  have G1 (h : x.b0=true) := actual_G1_master_rows u ab c old.power (old.G1 h)
  have G34 := GammaActualG34Frozen.actual_G34_master_flags u i hu hi ab c old.power x.b2 x.b3 old.G3 old.G4
  have pack_eq (k : ℕ) : GammaActualTwoPulledBack.Source.mkTrip ab c k=pack ab c k := rfl
  rw [pack_eq,pack_eq,pack_eq] at G34
  have G5 (b : ℕ) (h : b<x.b4) : (GammaFixedSupportCoprime.g5:L[X])∣pack ab c b := by
    simpa only [GammaFixedSupportCoprime.g5,map_ofNat,map_neg,sub_neg_eq_add] using
      legacy_branch_point_fixed ab c b (-2) (-1) (by norm_num) (old.G5 b h)
  have G6 (b : ℕ) (h : b<x.b5) : (GammaFixedSupportCoprime.g6:L[X])∣pack ab c b :=
    actual_ramified_g6_rows ab c b (old.G6A b h) (old.G6B b h)
  have G9 (b : ℕ) (h : b<x.l) : (GammaFixedSupportCoprime.g9:L[X])∣pack ab c b := by
    simpa only [GammaFixedSupportCoprime.g9,map_ofNat] using
      legacy_branch_point_fixed ab c b 2 1 (by norm_num) (by simpa only [one_pow,mul_one] using old.G9 b h)
  have G7 := GammaActualQuarticOrders.actual_order_upto_two u hu false x.b6 old.quartic7 ab c old.power
     (masterQuarticMonic u false) old.G7V old.G7T
  have G8 := GammaActualQuarticOrders.actual_order_upto_two u hu true x.b7 old.quartic8 ab c old.power
     (masterQuarticMonic u true) old.G8V old.G8T
  have ⟨hn,hl0,hl2,hcut⟩ :=
    actual_label_cutoff_arithmetic (flag x.b0) (flag x.b1) (flag x.b2) (flag x.b3) x.b4 x.b5 x.b6 x.b7
  have H := actual_local_fixed_H_nat u i hu hi (pack ab c 0) (pack ab c 1) (pack ab c 2)
    x.b0 x.b2 x.b3 x.b6 x.b7 x.b4 x.b5 x.l old.b5ok old.b6ok hl2 G1 G34
    (fun h=>G5 0 (by omega)) (fun h=>G5 1 (by omega))
    (fun h=>G6 0 (by omega)) (fun h=>G6 1 (by omega))
    (fun h=>G9 0 (by omega)) (fun h=>G9 1 (by omega))
    G7 G8
  exact H


theorem actual_Fixed_start_from_master {R : Type*} [CommRing R] (lo : R→+*L) (N H : R[X]) (hm : H.Monic)
    (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (x : Tag) (ab : ι→ℕ×ℕ) (c : ι→L) (old : OldRows u i x ab c)
    (hN : N.map lo=GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP (pack ab c 0) (pack ab c 1) (pack ab c 2))
    (hH : H.map lo=x.H u i) :
    map lo ((GammaFixedActualG2.trim N (x.dH+28))%ₘ H)=0 ∧
    map lo (N-GammaFixedActualG2.trim N (x.dH+28))=0 := by
  have ⟨hn,_,_,hcut⟩ :=
    actual_label_cutoff_arithmetic (flag x.b0) (flag x.b1) (flag x.b2) (flag x.b3) x.b4 x.b5 x.b6 x.b7
  have hB : flag x.b1≤1 := by cases x.b1 <;> decide
  have hInf (h : flag x.b1=1) (j : ℕ) (hj : j<3) :
      GammaFixedActualG2.oldIntegralRow x.n j u (((pack ab c 0).reflect x.n).coeff j)
      (((pack ab c 1).reflect (x.n-2)).coeff j) (((pack ab c 2).reflect (x.n-4)).coeff j)=0 := by
    rw [actual_old_infinity_row ab c u x.n j hn old.small hj old.order old.power]
    have e : x.b1=true := by cases hB : x.b1 <;> simp [hB,flag] at h ⊢
    exact old.G2 e j hj
  exact actual_fixed_start_low lo N H hm _ _ _ u hu x.n (flag x.b1) x.dH hn hB hcut
     (by simpa using manifest_pack_degree ab c x.n 0 old.order)
     (by simpa using manifest_pack_degree ab c x.n 1 old.order)
     (by simpa using manifest_pack_degree ab c x.n 2 old.order)
     hInf hN (by rw [hH];exact old.norm_H u i hu hi x ab c)
#print axioms GammaActualAllFixedNat.OldRows.norm_H
#print axioms GammaActualAllFixedNat.actual_Fixed_start_from_master
end GammaActualAllFixedNat
