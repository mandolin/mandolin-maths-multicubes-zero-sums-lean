import Lean
namespace D5LcmFinsetBridge
theorem fold_lcm_dvd {α:Type}(xs:List α)(f:α→Nat)(a d:Nat) :
  (xs.foldl (fun z x=>Nat.lcm z (f x)) a)∣d ↔
   a∣d ∧ ∀x∈xs,f x∣d := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.lcm_dvd_iff]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨ha,hx⟩,ht⟩
      refine ⟨ha,?_⟩
      intro y hy
      rcases hy with rfl|hy
      · exact hx
      · exact ht y hy
    · rintro ⟨ha,h⟩
      exact ⟨⟨ha,h x (Or.inl rfl)⟩, fun y hy=>h y (Or.inr hy)⟩
theorem fold_lcm_two_dvd {α β:Type}(xs:List α)(ys:List β)(f:α→β→Nat)(a d:Nat) :
  (xs.foldl (fun z x=>ys.foldl (fun q y=>Nat.lcm q (f x y)) z) a)∣d ↔
   a∣d ∧ ∀x∈xs,∀y∈ys,f x y∣d := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, fold_lcm_dvd]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨ha,hx⟩,ht⟩
      refine ⟨ha,?_⟩
      intro y hy z hz
      rcases hy with rfl|hy
      · exact hx z hz
      · exact ht y hy z hz
    · rintro ⟨ha,h⟩
      exact ⟨⟨ha,h x (Or.inl rfl)⟩, fun y hy=>h y (Or.inr hy)⟩
theorem source_lcm_equiv (n:Nat)(f:Nat→Nat→Nat)(L:Nat)(h:
  (List.range n).foldl (fun z x=>(List.range 6).foldl (fun q y=>Nat.lcm q (f x y)) z) 1=L)
   (m:Nat):
  L∣m ↔ ∀j<n,∀k<6,f j k∣m := by
  rw [←h,fold_lcm_two_dvd]
  simp [List.mem_range]
theorem sparse_lcm_sufficient (n:Nat)(f:Nat→Nat→Nat)(L:Nat)
    (sel:List (Nat×Nat))
    (hs:∀x∈sel,x.1<n ∧ x.2<6)
    (hd:∀j<n,∀h<6,f j h∣L)
    (heq:sel.foldl (fun a p=>Nat.lcm a (f p.1 p.2)) 1=L):
   (List.range n).foldl (fun a j=>(List.range 6).foldl (fun b h=>Nat.lcm b (f j h)) a) 1=L := by
  let full:Nat := (List.range n).foldl (fun a j=>(List.range 6).foldl (fun b h=>Nat.lcm b (f j h)) a) 1
  change full=L
  have H : ∀d:Nat,full∣d ↔ ∀j<n,∀h<6,f j h∣d :=
    source_lcm_equiv n f full rfl
  apply Nat.dvd_antisymm
  · exact (H L).mpr hd
  · rw [←heq,fold_lcm_dvd]
    refine ⟨Nat.one_dvd _,?_⟩
    intro p hp
    have J:=hs p hp
    exact (H full).mp (Nat.dvd_refl _) p.1 J.1 p.2 J.2
theorem ratioDen_dvd (T:Int)(L:Nat):L/Nat.gcd L T.natAbs∣L :=
 Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
end D5LcmFinsetBridge

namespace D5FixedCoreBridge
 theorem rat_mul_left_comm (a b c:Rat) : a*(b*c)=b*(a*c) := by rw [←Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]
theorem ratio_cancel (t:Int)(w L:Nat)(hw:w≠0) :
    ((t:Rat)*(w:Rat)/(L:Rat))/(w:Rat) = (t:Rat)/(L:Rat) := by
  calc
    _ = ((t:Rat)/(L:Rat))*(w:Rat)/(w:Rat) := by
      simp [Rat.div_def, Rat.mul_assoc, rat_mul_left_comm, Rat.mul_comm]
    _ = _ := Rat.mul_div_cancel (by simpa using hw)
theorem ratio_den (t:Int)(w L:Nat)(hw:w≠0)(hL:L≠0) :
  (((t:Rat)*(w:Rat)/(L:Rat))/(w:Rat)).den = L/Nat.gcd L t.natAbs := by
  rw [ratio_cancel t w L hw, ← Rat.mkRat_eq_div, Rat.den_mkRat, if_neg hL]
theorem raw_scale_recovers (t:Int)(w L:Nat)(hw:w≠0)(hL:L≠0) :
  ((((t:Rat)*(w:Rat)/(L:Rat))/(w:Rat))*(L:Rat)).num = t := by
  rw [ratio_cancel t w L hw, Rat.div_mul_cancel (by simpa using hL), Rat.num_intCast]
theorem term_eq (f t fac:Int)(w d L:Nat):
   (((f:Rat)/(d:Rat))*((t:Rat)*(w:Rat)/(L:Rat)))*(fac:Rat) =
      ((f*w*t*fac:Int):Rat)/((d*L:Nat):Rat) := by
  calc
    _ = (Rat.divInt f (d:Int))*(Rat.divInt (t*w:Int) (L:Int))*(Rat.divInt fac 1) := by
      have H : (1:Rat)⁻¹=1 := Rat.inv_eq_of_mul_eq_one (by simp)
      simp [Rat.divInt_eq_div, Rat.intCast_mul, Rat.intCast_natCast, Rat.div_def,H]
    _ = Rat.divInt (f*(t*w)*fac:Int) (d*L*1:Int) := by
      rw [Rat.divInt_mul_divInt, Rat.divInt_mul_divInt]
    _ = _ := by
      rw [Rat.divInt_eq_div]
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Rat.intCast_natCast]
theorem foldl_int_sum {α:Type}(xs:List α)(v:α→Int)(a:Int) :
  xs.foldl (fun z x=>z+v x) a = a + (xs.map v).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.add_assoc]
theorem foldl_rat_sum {α:Type}(xs:List α)(v:α→Rat)(a:Rat) :
  xs.foldl (fun z x=>z+v x) a = a + (xs.map v).sum := by
  induction xs generalizing a with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Rat.add_assoc]
theorem sum_rat_div {α:Type}(xs:List α)(v:α→Int)(d:Rat) :
  (xs.map (fun x=>(v x:Rat)/d)).sum = (((xs.map v).sum:Int):Rat)/d := by
  induction xs with
  | nil => simp [Rat.div_def]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [Rat.intCast_add, Rat.div_def, Rat.add_mul]
theorem foldl_rat_from_int {α:Type}(xs:List α)(v:α→Int)(y:α→Rat)(d:Rat)
   (hy:∀x,y x=(v x:Rat)/d)(h:xs.foldl (fun z x=>z+v x) 0=0):
   xs.foldl (fun z x=>z+y x) 0=0 := by
  rw [foldl_int_sum] at h
  simp only [Int.zero_add] at h
  rw [foldl_rat_sum]
  have E : y = (fun x=>(v x:Rat)/d) := funext hy
  rw [E,sum_rat_div,h]
  simp [Rat.div_def, Rat.zero_add]
theorem foldl_lcm_congr {α:Type}(xs:List α)(f g:α→Nat)(a:Nat)(h:∀x∈xs,f x=g x):
 xs.foldl (fun z x=>Nat.lcm z (f x)) a =
 xs.foldl (fun z x=>Nat.lcm z (g x)) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    apply ih
    intro y hy
    exact h y (by simp [hy])
theorem foldl_lcm_two_congr {α β:Type}(xs:List α)(ys:List β)(f g:α→β→Nat)(a:Nat)
    (h:∀x∈xs,∀y∈ys,f x y=g x y):
  xs.foldl (fun z x=>ys.foldl (fun q y=>Nat.lcm q (f x y)) z) a =
  xs.foldl (fun z x=>ys.foldl (fun q y=>Nat.lcm q (g x y)) z) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [foldl_lcm_congr ys (f x) (g x) a (h x (by simp))]
    apply ih
    intro y hy z hz
    exact h y (by simp [hy]) z hz
theorem foldl_rat_filter_zero {α:Type}(xs:List α)(p:α→Bool)(v:α→Rat)(a:Rat)
    (hz:∀x,p x=false→v x=0):
  (xs.filter p).foldl (fun z x=>z+v x) a = xs.foldl (fun z x=>z+v x) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases H:p x
    · simp only [List.filter_cons, H, Bool.false_eq_true, if_false, List.foldl_cons]
      rw [hz x H, Rat.add_zero]
      exact ih a
    · simp only [List.filter_cons, H, if_true, List.foldl_cons]
      exact ih (a+v x)
end D5FixedCoreBridge

#print axioms D5LcmFinsetBridge.fold_lcm_dvd
#print axioms D5LcmFinsetBridge.fold_lcm_two_dvd
#print axioms D5LcmFinsetBridge.source_lcm_equiv
#print axioms D5LcmFinsetBridge.sparse_lcm_sufficient
#print axioms D5LcmFinsetBridge.ratioDen_dvd
#print axioms D5FixedCoreBridge.foldl_int_sum
#print axioms D5FixedCoreBridge.foldl_rat_sum
#print axioms D5FixedCoreBridge.sum_rat_div
#print axioms D5FixedCoreBridge.foldl_rat_from_int
#print axioms D5FixedCoreBridge.foldl_lcm_congr
#print axioms D5FixedCoreBridge.rat_mul_left_comm
#print axioms D5FixedCoreBridge.ratio_cancel
#print axioms D5FixedCoreBridge.ratio_den
#print axioms D5FixedCoreBridge.raw_scale_recovers
#print axioms D5FixedCoreBridge.term_eq
#print axioms D5FixedCoreBridge.foldl_lcm_two_congr
#print axioms D5FixedCoreBridge.foldl_rat_filter_zero
