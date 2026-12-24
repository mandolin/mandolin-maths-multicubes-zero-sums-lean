import Lean
namespace D6NewtonCore
variable {R : Type} [Lean.Grind.CommRing R]
def mulFactor (x : R) (E : Nat → R) : Nat → R
  | 0 => E 0
  | n+1 => E (n+1)+x*E n
def signedPower (x : R) : Nat → R
  | 0 => x
  | i+1 => -x*signedPower x i
def conv (S E : Nat → R) (off : Nat) : Nat → R
  | 0 => S off*E 0
  | n+1 => S off*E (n+1)+conv S E (off+1) n
theorem conv_add (S T E : Nat → R) (off n : Nat) :
  conv (fun i => S i+T i) E off n = conv S E off n+conv T E off n := by
  induction n generalizing off with
  | zero => simp only [conv]; grind
  | succ n ih => simp only [conv, ih]; grind
theorem conv_factor_zero (x : R) (S E : Nat → R) (off : Nat) :
  conv S (mulFactor x E) off 0 = conv S E off 0 := by rfl
theorem conv_factor (x : R) (S E : Nat → R) (off n : Nat) :
  conv S (mulFactor x E) off (n+1) = conv S E off (n+1)+x*conv S E off n := by
  induction n generalizing off with
  | zero => simp only [conv, mulFactor]; grind
  | succ n ih =>
    simp only [conv, mulFactor]
    have h := ih (off+1)
    simp only [conv, mulFactor] at h
    grind
theorem conv_cancel (x : R) (E : Nat → R) (off n : Nat) :
  conv (signedPower x) (mulFactor x E) off n = signedPower x off*E n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [conv, mulFactor, ih, signedPower]
    grind
def esym : List R → Nat → R
  | [] => fun n => if n=0 then 1 else 0
  | x::xs => mulFactor x (esym xs)
def signedSum : List R → Nat → R
  | [] => fun _ => 0
  | x::xs => fun i => signedPower x i+signedSum xs i
theorem esym_zero (xs : List R) : esym xs 0=1 := by
  induction xs with
  | nil => simp [esym]
  | cons x xs ih => simpa [esym,mulFactor] using ih
theorem conv_zero (E : Nat → R) (off n : Nat) :
  conv (fun _ => 0) E off n=0 := by
  induction n generalizing off with
  | zero => simp only [conv]; grind
  | succ n ih => simp only [conv,ih]; grind
theorem newton (xs : List R) (n : Nat) :
  (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1)) * esym xs (n+1) =
    conv (signedSum xs) (esym xs) 0 n := by
  induction xs generalizing n with
  | nil => simp only [esym,signedSum, Nat.succ_ne_zero, if_false,conv_zero]; grind
  | cons x xs ih =>
    cases n with
    | zero =>
      simp only [esym,signedSum,mulFactor,conv,signedPower]
      have h := ih 0
      simp only [conv] at h
      have ez := esym_zero xs
      grind
    | succ n =>
      simp only [esym,signedSum,mulFactor]
      rw [conv_add,conv_cancel,conv_factor]
      have h₁ := ih (n+1)
      have h₂ := ih n
      rw [← h₁,← h₂]
      simp only [signedPower]
      grind
#print axioms conv_add
#print axioms conv_factor
#print axioms conv_cancel
#print axioms newton
theorem conv_prefix_congr (S E F : Nat → R) (off n : Nat)
    (h : ∀ i, i ≤ n → E i = F i) :
  conv S E off n = conv S F off n := by
  induction n generalizing off with
  | zero => simp only [conv, h 0 (Nat.le_refl 0)]
  | succ n ih =>
    simp only [conv,h (n+1) (Nat.le_refl _)]
    rw [ih (off+1) (fun i hi => h i (Nat.le_trans hi (Nat.le_succ _)))]
theorem newton_unique (xs : List R) (E : Nat → R)
    (cancel : ∀ n : Nat, ∀ a b : R,
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*a =
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*b → a=b)
    (e0 : E 0=1)
    (rec : ∀ n : Nat, (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*E (n+1) =
       conv (signedSum xs) E 0 n) :
    ∀ n : Nat, E n = esym xs n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [e0,esym_zero]
    | succ n =>
      apply cancel n
      rw [rec, newton]
      apply conv_prefix_congr
      intro i hi
      exact ih i (Nat.lt_succ_of_le hi)
#print axioms conv_prefix_congr
#print axioms newton_unique
def pwr (x : R) : Nat → R
  | 0 => 1
  | n+1 => x*pwr x n
def signs : Nat → R
  | 0 => 1
  | n+1 => -signs n
theorem pwr_mul (x y : R) (n : Nat) : pwr (x*y) n = pwr x n*pwr y n := by
  induction n with
  | zero => simp only [pwr]; grind
  | succ n ih => simp only [pwr,ih]; grind
theorem signedPower_eq (x : R) (n : Nat) :
  signedPower x n = signs n * pwr x (n+1) := by
  induction n with
  | zero => simp only [signedPower,signs,pwr]; grind
  | succ n ih => simp only [signedPower,signs,pwr,ih]; grind
def powers : List R → Nat → R
  | [] => fun _=>0
  | x::xs => fun n=>pwr x n+powers xs n
theorem signedSum_eq (xs : List R) (n : Nat) :
  signedSum xs n = signs n * powers xs (n+1) := by
  induction xs with
  | nil => simp only [signedSum,powers]; grind
  | cons x xs ih => simp only [signedSum,powers,signedPower_eq,ih]; grind
theorem powers_append (xs ys : List R) (n : Nat) :
  powers (xs++ys) n = powers xs n + powers ys n := by
  induction xs with
  | nil => simp only [List.nil_append,powers]; grind
  | cons x xs ih => simp only [List.cons_append,powers,ih]; grind
theorem powers_map_mul (x : R) (ys : List R) (n : Nat) :
  powers (ys.map (fun y => x*y)) n = pwr x n * powers ys n := by
  induction ys with
  | nil => simp only [List.map_nil,powers]; grind
  | cons y ys ih => simp only [List.map_cons,powers,pwr_mul,ih]; grind
def cross (xs ys : List R) : List R :=
  xs.flatMap (fun x => ys.map (fun y=>x*y))
theorem powers_cross (xs ys : List R) (n : Nat) :
  powers (cross xs ys) n = powers xs n * powers ys n := by
  induction xs with
  | nil => simp only [cross,List.flatMap_nil,powers]; grind
  | cons x xs ih =>
    unfold cross
    simp only [List.flatMap_cons,powers_append,powers_map_mul]
    unfold cross at ih
    rw [ih]
    simp only [powers]
    grind
def fourRoots (A B C D : List R) : List R :=
  cross A (cross B (cross C D))
theorem signedSum_four (A B C D : List R) (n : Nat) :
  signedSum (fourRoots A B C D) n =
    signs n * (powers A (n+1)*powers B (n+1)*powers C (n+1)*powers D (n+1)) := by
  unfold fourRoots
  rw [signedSum_eq]
  simp only [powers_cross]
  grind
#print axioms signedPower_eq
#print axioms signedSum_eq
#print axioms powers_cross
#print axioms signedSum_four
theorem newton_unique_through (xs : List R) (E : Nat → R) (limit : Nat)
    (cancel : ∀ n : Nat, ∀ a b : R,
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*a =
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*b → a=b)
    (e0 : E 0=1)
    (rec : ∀ n : Nat, n<limit →
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*E (n+1) =
       conv (signedSum xs) E 0 n) :
    ∀ n : Nat, n≤limit → E n = esym xs n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases n with
    | zero => rw [e0,esym_zero]
    | succ n =>
      apply cancel n
      rw [rec n (Nat.lt_of_succ_le hn), newton]
      apply conv_prefix_congr
      intro i hi
      exact ih i (Nat.lt_succ_of_le hi) (Nat.le_trans (Nat.le_trans hi (Nat.le_succ _)) hn)
def tripleList (v : R × R × R) : List R := [v.1,v.2.1,v.2.2]
def actual81 (A B C D : R × R × R) : List R :=
  fourRoots (tripleList A) (tripleList B) (tripleList C) (tripleList D)
theorem actual81_length (A B C D : R × R × R) : (actual81 A B C D).length=81 := by
  simp [actual81,fourRoots,cross,tripleList]
def srcSigned (TA TB TC TD : Nat→R) (n : Nat) : R :=
  signs n * (TA (n+1)*TB (n+1)*TC (n+1)*TD (n+1))
theorem actual81_signed (A B C D : R × R × R)
    (TA TB TC TD : Nat→R)
    (ha : ∀ n, TA n=powers (tripleList A) n)
    (hb : ∀ n, TB n=powers (tripleList B) n)
    (hc : ∀ n, TC n=powers (tripleList C) n)
    (hd : ∀ n, TD n=powers (tripleList D) n) :
  srcSigned TA TB TC TD = signedSum (actual81 A B C D) := by
  funext n
  unfold srcSigned actual81
  rw [signedSum_four,ha,hb,hc,hd]
theorem actual81_source_unique (A B C D : R × R × R)
    (TA TB TC TD E : Nat→R)
    (ha : ∀ n, TA n=powers (tripleList A) n)
    (hb : ∀ n, TB n=powers (tripleList B) n)
    (hc : ∀ n, TC n=powers (tripleList C) n)
    (hd : ∀ n, TD n=powers (tripleList D) n)
    (cancel : ∀ n : Nat, ∀ a b : R,
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*a =
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*b → a=b)
    (e0 : E 0=1)
    (rec : ∀ n : Nat, n<81 →
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*E (n+1) =
       conv (srcSigned TA TB TC TD) E 0 n) :
    ∀ n : Nat, n≤81 → E n = esym (actual81 A B C D) n := by
  have h := actual81_signed A B C D TA TB TC TD ha hb hc hd
  rw [h] at rec
  exact newton_unique_through (actual81 A B C D) E 81 cancel e0 rec
#print axioms newton_unique_through
#print axioms actual81_length
#print axioms actual81_signed
#print axioms actual81_source_unique
def evalThrough (E : Nat→R) (t : R) : Nat → R
  | 0 => E 0
  | n+1 => evalThrough E t n + E (n+1)*pwr t (n+1)
theorem evalThrough_factor (x t : R) (E : Nat→R) (n : Nat) :
   evalThrough (mulFactor x E) t (n+1) =
      evalThrough E t (n+1)+x*t*evalThrough E t n := by
  induction n with
  | zero => simp only [evalThrough,mulFactor,pwr];grind
  | succ n ih =>
    simp only [evalThrough,mulFactor,pwr]
    simp only [evalThrough,mulFactor,pwr] at ih
    grind
theorem esym_above (xs : List R) (n : Nat) (h : xs.length < n) :
    esym xs n=0 := by
  induction xs generalizing n with
  | nil =>
    simp only [List.length_nil] at h
    simp [esym,Nat.ne_of_gt h]
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.length_cons] at h
      have h1 : xs.length < n := Nat.lt_of_succ_lt_succ h
      have h2 : xs.length < n+1 := Nat.lt_trans h1 (Nat.lt_succ_self _)
      simp only [esym,mulFactor,ih n h1,ih (n+1) h2]
      grind
def rootProduct (t : R) : List R → R
  | [] => 1
  | x::xs => (1+t*x)*rootProduct t xs
theorem eval_esym (xs : List R) (t : R) :
  evalThrough (esym xs) t xs.length = rootProduct t xs := by
  induction xs with
  | nil => simp [evalThrough,esym,rootProduct]
  | cons x xs ih =>
    simp only [List.length_cons,esym,rootProduct]
    rw [evalThrough_factor]
    have h := esym_above xs (xs.length+1) (Nat.lt_succ_self _)
    simp only [evalThrough,h,ih]
    grind
#print axioms evalThrough_factor
#print axioms esym_above
#print axioms eval_esym
theorem rootProduct_append (t : R) (xs ys : List R) :
    rootProduct t (xs++ys)=rootProduct t xs*rootProduct t ys := by
  induction xs with
  | nil => simp only [List.nil_append,rootProduct]; grind
  | cons x xs ih => simp only [List.cons_append,rootProduct,ih]; grind
theorem rootProduct_map_mul (t x : R) (ys : List R) :
    rootProduct t (ys.map (fun y=>x*y))=rootProduct (t*x) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,rootProduct,ih]; grind
def normOnRoots (A : List R) (P : R→R) (t : R) : R :=
  match A with
  | [] => 1
  | x::xs => P (t*x)*normOnRoots xs P t
theorem rootProduct_cross (t : R) (xs ys : List R) :
    rootProduct t (cross xs ys)=normOnRoots xs (fun u=>rootProduct u ys) t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      unfold cross
      simp only [List.flatMap_cons,rootProduct_append,rootProduct_map_mul]
      unfold cross at ih
      rw [ih]
      rfl
theorem rootProduct_as_norm (t : R) (xs : List R) :
    rootProduct t xs=normOnRoots xs (fun u=>1+u) t := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [rootProduct,normOnRoots,ih]
theorem normOnRoots_congr (A : List R) {P Q : R→R}
    (h : ∀ u, P u=Q u) (t : R) :
    normOnRoots A P t=normOnRoots A Q t := by
  induction A with
  | nil => rfl
  | cons x xs ih => simp only [normOnRoots,h,ih]
theorem rootProduct_four_norm (A B C D : List R) (t : R) :
    rootProduct t (fourRoots A B C D) =
    normOnRoots A (normOnRoots B (normOnRoots C (normOnRoots D (fun u=>1+u)))) t := by
  unfold fourRoots
  rw [rootProduct_cross]
  apply normOnRoots_congr
  intro u
  rw [rootProduct_cross]
  apply normOnRoots_congr
  intro v
  rw [rootProduct_cross]
  apply normOnRoots_congr
  intro w
  exact rootProduct_as_norm w D
theorem actual81_eval (A B C D : R × R × R) (t : R) :
    evalThrough (esym (actual81 A B C D)) t 81 =
    normOnRoots (tripleList A)
      (normOnRoots (tripleList B) (normOnRoots (tripleList C)
        (normOnRoots (tripleList D) (fun u=>1+u)))) t := by
  rw [←actual81_length A B C D,eval_esym]
  exact rootProduct_four_norm _ _ _ _ _
#print axioms rootProduct_cross
#print axioms rootProduct_four_norm
#print axioms actual81_eval
theorem evalThrough_congr (E F : Nat → R) (t : R) (n : Nat)
    (h : ∀ i, i ≤ n → E i=F i) :
  evalThrough E t n=evalThrough F t n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    simp only [evalThrough,h (n+1) (Nat.le_refl _)]
    rw [ih (fun i hi=>h i (Nat.le_trans hi (Nat.le_succ _)))]
theorem normOnRoots_triple (A : R × R × R) (P : R→R) (t : R) :
    normOnRoots (tripleList A) P t =
      P (t*A.1)*P (t*A.2.1)*P (t*A.2.2) := by
  simp only [tripleList,normOnRoots]
  grind
theorem actual81_source_eval (A B C D : R × R × R)
    (TA TB TC TD E : Nat→R) (t : R)
    (ha : ∀ n, TA n=powers (tripleList A) n)
    (hb : ∀ n, TB n=powers (tripleList B) n)
    (hc : ∀ n, TC n=powers (tripleList C) n)
    (hd : ∀ n, TD n=powers (tripleList D) n)
    (cancel : ∀ n : Nat, ∀ a b : R,
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*a =
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*b → a=b)
    (e0 : E 0=1)
    (rec : ∀ n : Nat, n<81 →
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*E (n+1) =
       conv (srcSigned TA TB TC TD) E 0 n) :
    evalThrough E t 81 =
    normOnRoots (tripleList A)
      (normOnRoots (tripleList B) (normOnRoots (tripleList C)
        (normOnRoots (tripleList D) (fun u=>1+u)))) t := by
  rw [evalThrough_congr E (esym (actual81 A B C D)) t 81
     (actual81_source_unique A B C D TA TB TC TD E ha hb hc hd cancel e0 rec)]
  exact actual81_eval A B C D t
#print axioms evalThrough_congr
#print axioms normOnRoots_triple
#print axioms actual81_source_eval
end D6NewtonCore
