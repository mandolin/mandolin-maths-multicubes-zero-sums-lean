import D6AtlasRawStartIntegrated
open BigOperators
namespace AtlasDyadic
def bitCount (j : Fin 16) : Nat :=
  ∑ i : Fin 4, if j.val.testBit i.val then 1 else 0
def subset (k j : Fin 16) : Bool := decide (k.val &&& j.val = k.val)
def tau (t : Fin 4→ℚ) (k : Fin 16) : ℚ :=
  ∏ i : Fin 4, if k.val.testBit i.val then 2*t i-1 else 1
def act (t : Fin 4→ℚ) (j : Fin 16) : ℚ :=
  ∏ i : Fin 4, if j.val.testBit i.val then t i else 1
def bits (j : Fin 16) : Finset (Fin 4) := Finset.univ.filter fun i => j.val.testBit i.val
lemma bits_inj : ∀ j k : Fin 16, bits j=bits k→j=k := by decide
lemma bits_surj : ∀ s : Finset (Fin 4), ∃ j : Fin 16, bits j=s := by decide
lemma bits_subset : ∀ j k : Fin 16, subset k j=true ↔ bits k⊆bits j := by decide
lemma bits_card : ∀ j : Fin 16, bitCount j=(bits j).card := by decide
lemma tau_bits (t : Fin 4→ℚ) (k : Fin 16) : tau t k=∏ i ∈ bits k, (2*t i-1) := by
  simp [tau,bits,Finset.prod_filter]
lemma act_bits (t : Fin 4→ℚ) (k : Fin 16) : act t k=∏ i ∈ bits k, t i := by
  simp [act,bits,Finset.prod_filter]
lemma mask_sum (t : Fin 4→ℚ) (j : Fin 16) :
    (∑ k : Fin 16, if subset k j then tau t k else 0) =
      (2:ℚ)^bitCount j*act t j := by
  calc
    _ = ∑ k ∈ Finset.univ.filter (fun k=>subset k j=true), ∏ i ∈ bits k, (2*t i-1) := by
      rw [Finset.sum_filter]
      simp_rw [tau_bits]
    _ = ∑ s ∈ (bits j).powerset, ∏ i ∈ s,(2*t i-1) := by
      apply Finset.sum_bij (fun k _=>bits k)
      · intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        exact Finset.mem_powerset.mpr ((bits_subset j k).mp hk')
      · intro a ha b hb hab
        exact bits_inj a b hab
      · intro s hs
        obtain ⟨k,hk⟩ := bits_surj s
        refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hk⟩
        exact (bits_subset j k).mpr (hk ▸ Finset.mem_powerset.mp hs)
      · intro k hk
        rfl
    _ = ∏ i ∈ bits j, (2*t i-1+1) := (Finset.prod_add_one _).symm
    _ = (2:ℚ)^bitCount j*act t j := by
      simp [bits_card,act_bits,Finset.prod_mul_distrib,Finset.prod_const]
lemma DA_divisible (j : Fin 16) :
  (AtlasRaw137.DA / 2^(bitCount j+1))*2^(bitCount j+1)=AtlasRaw137.DA := by
  fin_cases j <;> decide
lemma coeff_scale (j : Fin 16) :
    ((AtlasRaw137.DA / 2^(bitCount j+1):Nat):ℚ)/(AtlasRaw137.DA:ℚ) =
      1/(2:ℚ)^(bitCount j+1) := by
  have h : ((AtlasRaw137.DA / 2^(bitCount j+1):Nat):ℚ)*(2:ℚ)^(bitCount j+1)=(AtlasRaw137.DA:ℚ) := by
    exact_mod_cast DA_divisible j
  apply (div_eq_div_iff (by norm_num [AtlasRaw137.DA]) (pow_ne_zero _ (by norm_num))).mpr
  simpa using h
lemma mask_cancel (t : Fin 4→ℚ) (j : Fin 16) :
    (∑ k : Fin 16, (if subset k j then tau t k else 0)/(2:ℚ)^bitCount j)
      = act t j := by
  simp_rw [div_eq_mul_inv,←Finset.sum_mul]
  rw [mask_sum, mul_comm ((2:ℚ)^bitCount j) (act t j),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)),mul_one]
#print axioms mask_sum
#print axioms DA_divisible
#print axioms coeff_scale
#print axioms mask_cancel
end AtlasDyadic
namespace AtlasDyadic
variable {R : Type*} [CommRing R]
def k2 (x : Fin 6→R) : Fin 6→R :=
  ![2*(x 0-x 3),-2*x 5,x 1-2*x 4,2*x 3,2*(x 2-x 5),x 1]
def oldInput (x : Fin 6→ℚ) : Fin 6→ℚ := fun i=>k2 x i/2
def rawEmbeddedA (v : Fin 16→Fin 6→Int) (k : Fin 16) (i : Fin 6) : Int :=
    ∑ j : Fin 16, if subset k j then k2 (v j) i * (AtlasRaw137.DA / 2^(bitCount j+1):Nat) else 0
def readEmbeddedA (v : Fin 16→Fin 6→Int) (k : Fin 16) (i : Fin 6) : ℚ :=
    (rawEmbeddedA v k i:ℚ)/(AtlasRaw137.DA:ℚ)
lemma k2_cast (x : Fin 6→Int) (i : Fin 6) :
    (k2 (R:=Int) x i:ℚ)=k2 (fun a=>(x a:ℚ)) i := by
  fin_cases i <;> simp [k2]
lemma readEmbeddedA_exact (v : Fin 16→Fin 6→Int) (k : Fin 16) (i : Fin 6) :
    readEmbeddedA v k i =
      ∑ j : Fin 16, if subset k j then oldInput (fun a=>(v j a:ℚ)) i/(2:ℚ)^bitCount j else 0 := by
  unfold readEmbeddedA rawEmbeddedA
  rw [Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h:subset k j=true
  · simp only [h,if_true,Int.cast_mul,Int.cast_natCast,k2_cast,oldInput]
    rw [mul_assoc,←div_eq_mul_inv,coeff_scale,pow_succ]
    ring
  · simp [h]
lemma eval_embeddedA (v : Fin 16→Fin 6→Int) (t : Fin 4→ℚ) (i : Fin 6) :
    (∑ k : Fin 16, tau t k*readEmbeddedA v k i) =
      ∑ j : Fin 16, act t j*oldInput (fun a=>(v j a:ℚ)) i := by
  simp_rw [readEmbeddedA_exact,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have H : (∑ k : Fin 16, tau t k*
      (if subset k j then oldInput (fun a=>(v j a:ℚ)) i/(2:ℚ)^bitCount j else 0)) =
      oldInput (fun a=>(v j a:ℚ)) i*
        ∑ k : Fin 16, (if subset k j then tau t k else 0)/(2:ℚ)^bitCount j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h:subset k j=true <;> simp [h] <;> ring
  rw [H,mask_cancel,mul_comm]
def actInt (t : Fin 4→Int) (j : Fin 16) : Int :=
  ∏ i : Fin 4, if j.val.testBit i.val then t i else 1
lemma act_cast (t : Fin 4→Int) (j : Fin 16) : (actInt t j : ℚ)=act (fun i=>(t i:ℚ)) j := by
  unfold actInt act
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs <;> simp
def oldAdd : (Fin 6→ℚ) →+ (Fin 6→ℚ) where
  toFun := oldInput
  map_zero' := by funext i; fin_cases i <;> simp [oldInput,k2]
  map_add' := by intro x y; funext i; fin_cases i <;> simp [oldInput,k2,Pi.add_apply] <;> ring
lemma old_scale (s : ℚ) (x : Fin 6→ℚ) : oldInput (s • x)=s • oldInput x := by
  funext i
  fin_cases i <;> simp [oldInput,k2,Pi.smul_apply,smul_eq_mul] <;> ring
lemma actualA_integral (v : Fin 16→Fin 6→Int) (t : Fin 4→Int) :
    (fun i=>∑ k : Fin 16, tau (fun a=>(t a:ℚ)) k*readEmbeddedA v k i) =
      oldInput (fun i=>((∑ j : Fin 16, actInt t j*v j i : Int):ℚ)) := by
  funext i
  rw [eval_embeddedA]
  have hv : (fun i=>((∑ j : Fin 16, actInt t j*v j i:Int):ℚ))=
      ∑ j : Fin 16, (act (fun a=>(t a:ℚ)) j) • (fun a=>(v j a:ℚ)) := by
    funext a
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,act_cast]
  rw [hv]
  have h := map_sum oldAdd (fun j : Fin 16 => (act (fun a=>(t a:ℚ)) j) • (fun a=>(v j a:ℚ))) Finset.univ
  change oldInput (∑ j : Fin 16, act (fun a=>(t a:ℚ)) j • (fun a=>(v j a:ℚ))) =
      ∑ j : Fin 16, oldInput (act (fun a=>(t a:ℚ)) j • (fun a=>(v j a:ℚ))) at h
  rw [h]
  simp [old_scale,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
#print axioms readEmbeddedA_exact
#print axioms eval_embeddedA
#print axioms actualA_integral
end AtlasDyadic
