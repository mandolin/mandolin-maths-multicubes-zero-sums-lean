import Lean
namespace D6SplitCubic
variable {R : Type} [Lean.Grind.CommRing R]
structure Cube (c b a : R) where
  lo : R
  mid : R
  hi : R
def scalar (c b a : R) (x : R) : Cube c b a := ⟨x,0,0⟩
def add {c b a : R} (x y : Cube c b a) : Cube c b a :=
  ⟨x.lo+y.lo,x.mid+y.mid,x.hi+y.hi⟩
def neg {c b a : R} (x : Cube c b a) : Cube c b a :=
  ⟨-x.lo,-x.mid,-x.hi⟩
def sub {c b a : R} (x y : Cube c b a) : Cube c b a :=
  ⟨x.lo-y.lo,x.mid-y.mid,x.hi-y.hi⟩
def mul {c b a : R} (x y : Cube c b a) : Cube c b a :=
  let d3 := x.mid*y.hi+x.hi*y.mid
  let d4 := x.hi*y.hi
  ⟨x.lo*y.lo+a*d3+c*a*d4,
   x.lo*y.mid+x.mid*y.lo-b*d3+(a-c*b)*d4,
   x.lo*y.hi+x.mid*y.mid+x.hi*y.lo+c*d3+(c*c-b)*d4⟩
def pow {c b a : R} (x : Cube c b a) : Nat→Cube c b a
 | 0 => scalar c b a 1
 | n+1 => mul (pow x n) x
instance (c b a : R) : Lean.Grind.CommRing (Cube c b a) where
  add := add
  mul := mul
  neg := neg
  sub := sub
  natCast := ⟨fun n => scalar c b a (@NatCast.natCast R Lean.Grind.Semiring.natCast n)⟩
  ofNat n := ⟨scalar c b a (@OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n))⟩
  nsmul := ⟨fun n x => mul (scalar c b a (@NatCast.natCast R Lean.Grind.Semiring.natCast n)) x⟩
  npow := ⟨pow⟩
  intCast := ⟨fun n => scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast n)⟩
  zsmul := ⟨fun n x => mul (scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast n)) x⟩
  add_zero := by intro x; change add x (scalar c b a 0)=x; cases x; unfold add scalar; congr 1 <;> grind
  add_comm := by intro x y; change add x y=add y x; cases x; cases y; unfold add; congr 1 <;> grind
  add_assoc := by intro x y z; change add (add x y) z=add x (add y z); cases x; cases y; cases z; unfold add; dsimp; congr 1 <;> grind
  mul_assoc := by intro x y z; change mul (mul x y) z=mul x (mul y z); cases x; cases y; cases z; unfold mul; dsimp; congr 1 <;> grind
  mul_one := by intro x; change mul x (scalar c b a 1)=x; cases x; unfold mul scalar; dsimp; congr 1 <;> grind
  one_mul := by intro x; change mul (scalar c b a 1) x=x; cases x; unfold mul scalar; dsimp; congr 1 <;> grind
  mul_comm := by intro x y; change mul x y=mul y x; cases x; cases y; unfold mul; dsimp; congr 1 <;> grind
  left_distrib := by intro x y z; change mul x (add y z)=add (mul x y) (mul x z); cases x; cases y; cases z; unfold mul add; dsimp; congr 1 <;> grind
  right_distrib := by intro x y z; change mul (add x y) z=add (mul x z) (mul y z); cases x; cases y; cases z; unfold mul add; dsimp; congr 1 <;> grind
  zero_mul := by intro x; change mul (scalar c b a 0) x=scalar c b a 0; cases x; unfold mul scalar; dsimp; congr 1 <;> grind
  mul_zero := by intro x; change mul x (scalar c b a 0)=scalar c b a 0; cases x; unfold mul scalar; dsimp; congr 1 <;> grind
  pow_zero := by intros; rfl
  pow_succ := by intros; rfl
  ofNat_succ := by
    intro n
    change scalar c b a (@OfNat.ofNat R (n+1) (Lean.Grind.Semiring.ofNat (n+1)))=add (scalar c b a (@OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n))) (scalar c b a 1)
    rw [Lean.Grind.Semiring.ofNat_succ]
    unfold scalar add
    dsimp
    congr 1 <;> grind
  ofNat_eq_natCast := by intro n; simp [scalar]; congr 1; exact Lean.Grind.Semiring.ofNat_eq_natCast _
  nsmul_eq_natCast_mul := by intros; rfl
  neg_add_cancel := by intro x; change add (neg x) x=scalar c b a 0; cases x; unfold neg add scalar; dsimp; congr 1 <;> grind
  sub_eq_add_neg := by intro x y; change sub x y=add x (neg y); cases x; cases y; unfold sub add neg; dsimp; congr 1 <;> grind
  neg_zsmul := by
    intro n x
    change mul (scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast (-n))) x = neg (mul (scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast n)) x)
    have hc : @IntCast.intCast R Lean.Grind.Ring.intCast (-n) = -(@IntCast.intCast R Lean.Grind.Ring.intCast n) := Lean.Grind.Ring.intCast_neg n
    rw [hc]
    cases x
    unfold mul scalar neg
    dsimp
    congr 1 <;> grind
  zsmul_natCast_eq_nsmul := by
    intro n x
    change mul (scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast (Int.ofNat n))) x = mul (scalar c b a (@NatCast.natCast R Lean.Grind.Semiring.natCast n)) x
    have hc : @IntCast.intCast R Lean.Grind.Ring.intCast (Int.ofNat n) = @OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n) := Lean.Grind.Ring.intCast_ofNat n
    rw [hc, Lean.Grind.Semiring.ofNat_eq_natCast]
  intCast_ofNat := by
    intro n
    change scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast (Int.ofNat n)) = scalar c b a (@OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n))
    have hc : @IntCast.intCast R Lean.Grind.Ring.intCast (Int.ofNat n) = @OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n) := Lean.Grind.Ring.intCast_ofNat n
    rw [hc]
  intCast_neg := by
    intro n
    change scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast (-n)) = neg (scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast n))
    have hc : @IntCast.intCast R Lean.Grind.Ring.intCast (-n) = -(@IntCast.intCast R Lean.Grind.Ring.intCast n) := Lean.Grind.Ring.intCast_neg n
    rw [hc]
    unfold scalar neg
    dsimp
    congr 1 <;> grind
theorem scalar_injective (c b a : R) (x y : R)
    (h : scalar c b a x = scalar c b a y) : x=y := congrArg Cube.lo h
theorem scalar_add (c b a x y : R) :
    scalar c b a (x+y)=scalar c b a x+scalar c b a y := by
  change scalar c b a (x+y)=add (scalar c b a x) (scalar c b a y)
  unfold scalar add
  dsimp
  congr 1 <;> grind
theorem scalar_mul (c b a x y : R) :
    scalar c b a (x*y)=scalar c b a x*scalar c b a y := by
  change scalar c b a (x*y)=mul (scalar c b a x) (scalar c b a y)
  unfold scalar mul
  dsimp
  congr 1 <;> grind
theorem scalar_neg (c b a x : R) :
    scalar c b a (-x)= -(scalar c b a x) := by
  change scalar c b a (-x)=neg (scalar c b a x)
  unfold scalar neg
  dsimp
  congr 1 <;> grind
def root (c b a : R) : Cube c b a := ⟨0,1,0⟩
theorem root_cubic (c b a : R) :
    root c b a*root c b a*root c b a =
      scalar c b a c*root c b a*root c b a -
      scalar c b a b*root c b a + scalar c b a a := by
  change mul (mul (root c b a) (root c b a)) (root c b a) =
    add (sub (mul (mul (scalar c b a c) (root c b a)) (root c b a))
      (mul (scalar c b a b) (root c b a))) (scalar c b a a)
  unfold root mul scalar add sub
  dsimp
  congr 1 <;> grind
#print axioms scalar_injective
#print axioms scalar_add
#print axioms scalar_mul
#print axioms scalar_neg
#print axioms root_cubic
end D6SplitCubic
namespace D6SplitQuad
variable {R : Type} [Lean.Grind.CommRing R]
structure Quad (c b a : R) where
  lo : R
  mid : R
def scalar (c b a : R) (x : R) : Quad c b a := ⟨x,0⟩
def add {c b a : R} (x y : Quad c b a) : Quad c b a :=
  ⟨x.lo+y.lo,x.mid+y.mid⟩
def neg {c b a : R} (x : Quad c b a) : Quad c b a :=
  ⟨-x.lo,-x.mid⟩
def sub {c b a : R} (x y : Quad c b a) : Quad c b a :=
  ⟨x.lo-y.lo,x.mid-y.mid⟩
def mul {c b a : R} (x y : Quad c b a) : Quad c b a :=
  ⟨x.lo*y.lo-b*x.mid*y.mid,
   x.lo*y.mid+x.mid*y.lo+c*x.mid*y.mid⟩
def pow {c b a : R} (x : Quad c b a) : Nat→Quad c b a
 | 0 => scalar c b a 1
 | n+1 => mul (pow x n) x
instance (c b a : R) : Lean.Grind.CommRing (Quad c b a) where
  add := add
  mul := mul
  neg := neg
  sub := sub
  natCast := ⟨fun n => scalar c b a (@NatCast.natCast R Lean.Grind.Semiring.natCast n)⟩
  ofNat n := ⟨scalar c b a (@OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n))⟩
  nsmul := ⟨fun n x => mul (scalar c b a (@NatCast.natCast R Lean.Grind.Semiring.natCast n)) x⟩
  npow := ⟨pow⟩
  intCast := ⟨fun n => scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast n)⟩
  zsmul := ⟨fun n x => mul (scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast n)) x⟩
  add_zero := by intro x; change add x (scalar c b a 0)=x; cases x; unfold add scalar; congr 1 <;> grind
  add_comm := by intro x y; change add x y=add y x; cases x; cases y; unfold add; congr 1 <;> grind
  add_assoc := by intro x y z; change add (add x y) z=add x (add y z); cases x; cases y; cases z; unfold add; dsimp; congr 1 <;> grind
  mul_assoc := by intro x y z; change mul (mul x y) z=mul x (mul y z); cases x; cases y; cases z; unfold mul; dsimp; congr 1 <;> grind
  mul_one := by intro x; change mul x (scalar c b a 1)=x; cases x; unfold mul scalar; dsimp; congr 1 <;> grind
  one_mul := by intro x; change mul (scalar c b a 1) x=x; cases x; unfold mul scalar; dsimp; congr 1 <;> grind
  mul_comm := by intro x y; change mul x y=mul y x; cases x; cases y; unfold mul; dsimp; congr 1 <;> grind
  left_distrib := by intro x y z; change mul x (add y z)=add (mul x y) (mul x z); cases x; cases y; cases z; unfold mul add; dsimp; congr 1 <;> grind
  right_distrib := by intro x y z; change mul (add x y) z=add (mul x z) (mul y z); cases x; cases y; cases z; unfold mul add; dsimp; congr 1 <;> grind
  zero_mul := by intro x; change mul (scalar c b a 0) x=scalar c b a 0; cases x; unfold mul scalar; dsimp; congr 1 <;> grind
  mul_zero := by intro x; change mul x (scalar c b a 0)=scalar c b a 0; cases x; unfold mul scalar; dsimp; congr 1 <;> grind
  pow_zero := by intros; rfl
  pow_succ := by intros; rfl
  ofNat_succ := by
    intro n
    change scalar c b a (@OfNat.ofNat R (n+1) (Lean.Grind.Semiring.ofNat (n+1)))=add (scalar c b a (@OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n))) (scalar c b a 1)
    rw [Lean.Grind.Semiring.ofNat_succ]
    unfold scalar add
    dsimp
    congr 1 <;> grind
  ofNat_eq_natCast := by intro n; simp [scalar]; congr 1; exact Lean.Grind.Semiring.ofNat_eq_natCast _
  nsmul_eq_natCast_mul := by intros; rfl
  neg_add_cancel := by intro x; change add (neg x) x=scalar c b a 0; cases x; unfold neg add scalar; dsimp; congr 1 <;> grind
  sub_eq_add_neg := by intro x y; change sub x y=add x (neg y); cases x; cases y; unfold sub add neg; dsimp; congr 1 <;> grind
  neg_zsmul := by
    intro n x
    change mul (scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast (-n))) x = neg (mul (scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast n)) x)
    have hc : @IntCast.intCast R Lean.Grind.Ring.intCast (-n) = -(@IntCast.intCast R Lean.Grind.Ring.intCast n) := Lean.Grind.Ring.intCast_neg n
    rw [hc]
    cases x
    unfold mul scalar neg
    dsimp
    congr 1 <;> grind
  zsmul_natCast_eq_nsmul := by
    intro n x
    change mul (scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast (Int.ofNat n))) x = mul (scalar c b a (@NatCast.natCast R Lean.Grind.Semiring.natCast n)) x
    have hc : @IntCast.intCast R Lean.Grind.Ring.intCast (Int.ofNat n) = @OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n) := Lean.Grind.Ring.intCast_ofNat n
    rw [hc, Lean.Grind.Semiring.ofNat_eq_natCast]
  intCast_ofNat := by
    intro n
    change scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast (Int.ofNat n)) = scalar c b a (@OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n))
    have hc : @IntCast.intCast R Lean.Grind.Ring.intCast (Int.ofNat n) = @OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n) := Lean.Grind.Ring.intCast_ofNat n
    rw [hc]
  intCast_neg := by
    intro n
    change scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast (-n)) = neg (scalar c b a (@IntCast.intCast R Lean.Grind.Ring.intCast n))
    have hc : @IntCast.intCast R Lean.Grind.Ring.intCast (-n) = -(@IntCast.intCast R Lean.Grind.Ring.intCast n) := Lean.Grind.Ring.intCast_neg n
    rw [hc]
    unfold scalar neg
    dsimp
    congr 1 <;> grind
theorem scalar_injective (c b a : R) (x y : R)
    (h : scalar c b a x = scalar c b a y) : x=y := congrArg Quad.lo h
theorem scalar_add (c b a x y : R) :
    scalar c b a (x+y)=scalar c b a x+scalar c b a y := by
  change scalar c b a (x+y)=add (scalar c b a x) (scalar c b a y)
  unfold scalar add
  dsimp
  congr 1 <;> grind
theorem scalar_mul (c b a x y : R) :
    scalar c b a (x*y)=scalar c b a x*scalar c b a y := by
  change scalar c b a (x*y)=mul (scalar c b a x) (scalar c b a y)
  unfold scalar mul
  dsimp
  congr 1 <;> grind
theorem scalar_neg (c b a x : R) :
    scalar c b a (-x)= -(scalar c b a x) := by
  change scalar c b a (-x)=neg (scalar c b a x)
  unfold scalar neg
  dsimp
  congr 1 <;> grind
def root (c b a : R) : Quad c b a := ⟨0,1⟩
theorem root_quad (c b a : R) :
    root c b a*root c b a = scalar c b a c*root c b a-scalar c b a b := by
  change mul (root c b a) (root c b a) =
    sub (mul (scalar c b a c) (root c b a)) (scalar c b a b)
  unfold root mul scalar sub
  dsimp
  congr 1 <;> grind
#print axioms scalar_injective
#print axioms scalar_add
#print axioms scalar_mul
#print axioms scalar_neg
#print axioms root_quad
end D6SplitQuad
namespace D6ActualSplit
variable {R : Type} [Lean.Grind.CommRing R]
open D6SplitCubic D6SplitQuad
def restS (c b a : R) : D6SplitCubic.Cube c b a :=
  D6SplitCubic.scalar c b a c-D6SplitCubic.root c b a
def restP (c b a : R) : D6SplitCubic.Cube c b a :=
  D6SplitCubic.scalar c b a b-D6SplitCubic.root c b a*restS c b a
abbrev Ext (c b a : R) := D6SplitQuad.Quad (restS c b a) (restP c b a) 0
def lift (c b a : R) (v : D6SplitCubic.Cube c b a) : Ext c b a :=
  D6SplitQuad.scalar (restS c b a) (restP c b a) 0 v
def embed (c b a x : R) : Ext c b a :=
  lift c b a (D6SplitCubic.scalar c b a x)
def p (c b a : R) : Ext c b a := lift c b a (D6SplitCubic.root c b a)
def q (c b a : R) : Ext c b a :=
  D6SplitQuad.root (restS c b a) (restP c b a) 0
def r (c b a : R) : Ext c b a :=
  lift c b a (restS c b a)-q c b a
theorem lift_add (c b a : R) (x y : D6SplitCubic.Cube c b a) :
    lift c b a (x+y)=lift c b a x+lift c b a y :=
  D6SplitQuad.scalar_add _ _ _ _ _
theorem lift_mul (c b a : R) (x y : D6SplitCubic.Cube c b a) :
    lift c b a (x*y)=lift c b a x*lift c b a y :=
  D6SplitQuad.scalar_mul _ _ _ _ _
theorem lift_neg (c b a : R) (x : D6SplitCubic.Cube c b a) :
    lift c b a (-x)= -(lift c b a x) :=
  D6SplitQuad.scalar_neg _ _ _ _
theorem lift_sub (c b a : R) (x y : D6SplitCubic.Cube c b a) :
    lift c b a (x-y)=lift c b a x-lift c b a y := by
  rw [Lean.Grind.Ring.sub_eq_add_neg, lift_add, lift_neg, ←Lean.Grind.Ring.sub_eq_add_neg]
theorem restPS (c b a : R) :
    D6SplitCubic.root c b a*restP c b a = D6SplitCubic.scalar c b a a := by
  unfold restP restS
  have h := D6SplitCubic.root_cubic c b a
  grind
theorem q_r_sum (c b a : R) : q c b a+r c b a=lift c b a (restS c b a) := by
  unfold r
  grind
theorem q_r_mul (c b a : R) : q c b a*r c b a=lift c b a (restP c b a) := by
  unfold r
  have h : q c b a*q c b a=lift c b a (restS c b a)*q c b a-lift c b a (restP c b a) :=
    D6SplitQuad.root_quad _ _ _
  grind
theorem e1 (c b a : R) : p c b a+q c b a+r c b a=embed c b a c := by
  have hs := q_r_sum c b a
  have he : lift c b a (restS c b a)=embed c b a c-p c b a := by
    unfold restS
    rw [lift_sub]
    rfl
  grind
theorem e2 (c b a : R) :
    p c b a*q c b a+p c b a*r c b a+q c b a*r c b a=embed c b a b := by
  have hs := q_r_sum c b a
  have hm := q_r_mul c b a
  have he : lift c b a (restP c b a)=embed c b a b-p c b a*lift c b a (restS c b a) := by
    unfold restP
    rw [lift_sub,lift_mul]
    rfl
  grind
theorem e3 (c b a : R) : p c b a*q c b a*r c b a=embed c b a a := by
  have hm := q_r_mul c b a
  have hp : p c b a*lift c b a (restP c b a)=embed c b a a := by
    unfold p embed
    rw [←lift_mul,restPS]
  grind
theorem embed_injective (c b a x y : R) (h : embed c b a x=embed c b a y) : x=y := by
  unfold embed lift at h
  exact D6SplitCubic.scalar_injective _ _ _ _ _ (D6SplitQuad.scalar_injective _ _ _ _ _ h)
#print axioms restPS
#print axioms e1
#print axioms e2
#print axioms e3
#print axioms embed_injective
end D6ActualSplit

namespace D6InjectiveRing
variable {R S T : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing S] [Lean.Grind.CommRing T]
structure Emb (R S : Type) [Lean.Grind.CommRing R] [Lean.Grind.CommRing S] where
  f : R → S
  add : ∀ x y, f (x+y)=f x+f y
  mul : ∀ x y, f (x*y)=f x*f y
  neg : ∀ x, f (-x)= -(f x)
  zero : f 0=0
  one : f 1=1
  castNat : ∀ n, f (@NatCast.natCast R Lean.Grind.Semiring.natCast n)=@NatCast.natCast S Lean.Grind.Semiring.natCast n
  inject : ∀ x y, f x=f y → x=y
def idEmb (R : Type) [Lean.Grind.CommRing R] : Emb R R where
  f := id
  add := by intros; rfl
  mul := by intros; rfl
  neg := by intros; rfl
  zero := rfl
  one := rfl
  castNat := by intros; rfl
  inject := by intro x y h; exact h
def comp (e : Emb R S) (j : Emb S T) : Emb R T where
  f := fun x => j.f (e.f x)
  add := by intros; rw [e.add,j.add]
  mul := by intros; rw [e.mul,j.mul]
  neg := by intros; rw [e.neg,j.neg]
  zero := by rw [e.zero,j.zero]
  one := by rw [e.one,j.one]
  castNat := by intros; rw [e.castNat,j.castNat]
  inject := by intro x y h; exact e.inject x y (j.inject _ _ h)
theorem map_sub (e : Emb R S) (x y : R) : e.f (x-y)=e.f x-e.f y := by
  rw [Lean.Grind.Ring.sub_eq_add_neg,e.add,e.neg,←Lean.Grind.Ring.sub_eq_add_neg]
def cubeEmb (c b a : R) : Emb R (D6SplitCubic.Cube c b a) where
  f := D6SplitCubic.scalar c b a
  add := D6SplitCubic.scalar_add c b a
  mul := D6SplitCubic.scalar_mul c b a
  neg := D6SplitCubic.scalar_neg c b a
  zero := rfl
  one := rfl
  castNat := by intros; rfl
  inject := D6SplitCubic.scalar_injective c b a
def quadEmb (c b a : R) : Emb R (D6SplitQuad.Quad c b a) where
  f := D6SplitQuad.scalar c b a
  add := D6SplitQuad.scalar_add c b a
  mul := D6SplitQuad.scalar_mul c b a
  neg := D6SplitQuad.scalar_neg c b a
  zero := rfl
  one := rfl
  castNat := by intros; rfl
  inject := D6SplitQuad.scalar_injective c b a
def splitEmb (c b a : R) : Emb R (D6ActualSplit.Ext c b a) :=
  comp (cubeEmb c b a) (quadEmb (D6ActualSplit.restS c b a) (D6ActualSplit.restP c b a) 0)
structure HasRoots (e : Emb R S) (coeff : R×R×R) : Prop where
  exists_roots : ∃ p q r : S, p+q+r=e.f coeff.1 ∧ p*q+p*r+q*r=e.f coeff.2.1 ∧ p*q*r=e.f coeff.2.2
theorem split_has (c b a : R) : HasRoots (splitEmb c b a) (c,b,a) :=
  ⟨D6ActualSplit.p c b a,D6ActualSplit.q c b a,D6ActualSplit.r c b a,
    D6ActualSplit.e1 c b a,D6ActualSplit.e2 c b a,D6ActualSplit.e3 c b a⟩
theorem has_map (e : Emb R S) (j : Emb S T) (coeff : R×R×R)
    (h : HasRoots e coeff) : HasRoots (comp e j) coeff := by
  obtain ⟨p,q,r,h1,h2,h3⟩ := h.exists_roots
  refine ⟨j.f p,j.f q,j.f r,?_,?_,?_⟩
  · change j.f p+j.f q+j.f r=j.f (e.f coeff.1)
    rw [←j.add,←j.add,h1]
  · change j.f p*j.f q+j.f p*j.f r+j.f q*j.f r=j.f (e.f coeff.2.1)
    rw [←j.mul,←j.mul,←j.mul,←j.add,←j.add,h2]
  · change j.f p*j.f q*j.f r=j.f (e.f coeff.2.2)
    rw [←j.mul,←j.mul,h3]
theorem split_other (e : Emb R S) (coeff : R×R×R) :
    HasRoots (comp e (splitEmb (e.f coeff.1) (e.f coeff.2.1) (e.f coeff.2.2))) coeff := by
  refine ⟨?_⟩
  exact (split_has (e.f coeff.1) (e.f coeff.2.1) (e.f coeff.2.2)).exists_roots
theorem simultaneous (xs : List (R×R×R)) :
    ∃ (A : Type) (i : Lean.Grind.CommRing A),
      letI := i
      ∃ e : Emb R A, ∀ coeff ∈ xs, HasRoots e coeff := by
  induction xs with
  | nil => exact ⟨R,_,idEmb R,by simp⟩
  | cons x xs ih =>
    obtain ⟨A,i,e,he⟩ := ih
    letI := i
    let cc := e.f x.1
    let bb := e.f x.2.1
    let aa := e.f x.2.2
    let E := D6ActualSplit.Ext cc bb aa
    let j := splitEmb cc bb aa
    refine ⟨E,inferInstance,comp e j,?_⟩
    intro coeff h
    have h' := List.mem_cons.mp h
    rcases h' with h' | h'
    · subst coeff
      exact split_other e x
    · exact has_map e j coeff (he coeff h')
#print axioms split_has
#print axioms has_map
#print axioms simultaneous
def CancelNat (R : Type) [Lean.Grind.CommRing R] : Prop :=
  ∀ n : Nat, ∀ x y : R,
  (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*x =
  (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*y → x=y
theorem cube_scalar_mul_coords (c b a u : R) (v : D6SplitCubic.Cube c b a) :
    D6SplitCubic.mul (D6SplitCubic.scalar c b a u) v =
      ⟨u*v.lo,u*v.mid,u*v.hi⟩ := by
  cases v
  unfold D6SplitCubic.mul D6SplitCubic.scalar
  dsimp
  congr 1 <;> grind
theorem quad_scalar_mul_coords (c b a u : R) (v : D6SplitQuad.Quad c b a) :
    D6SplitQuad.mul (D6SplitQuad.scalar c b a u) v =
      ⟨u*v.lo,u*v.mid⟩ := by
  cases v
  unfold D6SplitQuad.mul D6SplitQuad.scalar
  dsimp
  congr 1 <;> grind
theorem cube_cancel (c b a : R) (h : CancelNat R) : CancelNat (D6SplitCubic.Cube c b a) := by
  intro n x y he
  change D6SplitCubic.mul (D6SplitCubic.scalar c b a (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))) x =
    D6SplitCubic.mul (D6SplitCubic.scalar c b a (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))) y at he
  rw [cube_scalar_mul_coords,cube_scalar_mul_coords] at he
  have h1 := h n x.lo y.lo (congrArg D6SplitCubic.Cube.lo he)
  have h2 := h n x.mid y.mid (congrArg D6SplitCubic.Cube.mid he)
  have h3 := h n x.hi y.hi (congrArg D6SplitCubic.Cube.hi he)
  cases x; cases y; dsimp at *
  congr 1
theorem quad_cancel (c b a : R) (h : CancelNat R) : CancelNat (D6SplitQuad.Quad c b a) := by
  intro n x y he
  change D6SplitQuad.mul (D6SplitQuad.scalar c b a (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))) x =
    D6SplitQuad.mul (D6SplitQuad.scalar c b a (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))) y at he
  rw [quad_scalar_mul_coords,quad_scalar_mul_coords] at he
  have h1 := h n x.lo y.lo (congrArg D6SplitQuad.Quad.lo he)
  have h2 := h n x.mid y.mid (congrArg D6SplitQuad.Quad.mid he)
  cases x; cases y; dsimp at *
  congr 1
theorem split_cancel (c b a : R) (h : CancelNat R) :
    CancelNat (D6ActualSplit.Ext c b a) :=
  quad_cancel _ _ _ (cube_cancel c b a h)
theorem simultaneous_cancel (xs : List (R×R×R)) (hR : CancelNat R) :
    ∃ (A : Type) (i : Lean.Grind.CommRing A),
      letI := i
      CancelNat A ∧ ∃ e : Emb R A, ∀ coeff ∈ xs, HasRoots e coeff := by
  induction xs with
  | nil => exact ⟨R,_,hR,idEmb R,by simp⟩
  | cons x xs ih =>
    obtain ⟨A,i,hA,e,he⟩ := ih
    letI := i
    let cc := e.f x.1
    let bb := e.f x.2.1
    let aa := e.f x.2.2
    let E := D6ActualSplit.Ext cc bb aa
    let j := splitEmb cc bb aa
    refine ⟨E,inferInstance,split_cancel cc bb aa hA,comp e j,?_⟩
    intro coeff h
    rcases List.mem_cons.mp h with h' | h'
    · subst coeff
      exact split_other e x
    · exact has_map e j coeff (he coeff h')
#print axioms cube_cancel
#print axioms quad_cancel
#print axioms split_cancel
#print axioms simultaneous_cancel
inductive Expr where
  | var : Nat → Expr
  | constant : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | neg : Expr → Expr
def ev {R : Type} [Lean.Grind.CommRing R] (rho : Nat→R) : Expr→R
  | .var i => rho i
  | .constant n => @NatCast.natCast R Lean.Grind.Semiring.natCast n
  | .add x y => ev rho x+ev rho y
  | .mul x y => ev rho x*ev rho y
  | .neg x => -(ev rho x)
theorem ev_map (e : Emb R S) (rho : Nat→R) (P : Expr) :
    e.f (ev rho P)=ev (fun i=>e.f (rho i)) P := by
  induction P with
  | var i => rfl
  | constant n => exact e.castNat n
  | add p q hp hq => simp only [ev,e.add,hp,hq]
  | mul p q hp hq => simp only [ev,e.mul,hp,hq]
  | neg p hp => simp only [ev,e.neg,hp]
theorem split_descent (xs : List (R×R×R)) (rho : Nat→R) (P Q : Expr)
    (h : ∀ (A : Type) (i : Lean.Grind.CommRing A),
       letI := i
       ∀ e : Emb R A, (∀ coeff ∈ xs, HasRoots e coeff) →
          ev (fun j=>e.f (rho j)) P=ev (fun j=>e.f (rho j)) Q) :
    ev rho P=ev rho Q := by
  obtain ⟨A,i,e,he⟩ := simultaneous xs
  letI := i
  apply e.inject
  rw [ev_map,ev_map]
  exact h A i e he
theorem split_descent_cancel (xs : List (R×R×R)) (rho : Nat→R) (P Q : Expr)
    (hR : CancelNat R)
    (h : ∀ (A : Type) (i : Lean.Grind.CommRing A),
       letI := i
       CancelNat A → ∀ e : Emb R A, (∀ coeff ∈ xs, HasRoots e coeff) →
          ev (fun j=>e.f (rho j)) P=ev (fun j=>e.f (rho j)) Q) :
    ev rho P=ev rho Q := by
  obtain ⟨A,i,hA,e,he⟩ := simultaneous_cancel xs hR
  letI := i
  apply e.inject
  rw [ev_map,ev_map]
  exact h A i hA e he
abbrev PairAlg (r : R) := D6SplitQuad.Quad r 0 0
def eps (r : R) : PairAlg r := D6SplitQuad.root r 0 0
theorem physical_pair_mul (r : R) (x y : PairAlg r) :
    x*y = ⟨x.lo*y.lo,x.lo*y.mid+x.mid*y.lo+r*x.mid*y.mid⟩ := by
  change D6SplitQuad.mul x y = _
  unfold D6SplitQuad.mul
  congr 1 <;> grind
theorem eps_relation (r : R) : eps r*eps r = (quadEmb r 0 0).f r*eps r := by
  have he := D6SplitQuad.root_quad r 0 0
  change eps r*eps r=(quadEmb r 0 0).f r*eps r-0 at he
  grind
theorem pair_cancel (r : R) (hR : CancelNat R) : CancelNat (PairAlg r) :=
  quad_cancel r 0 0 hR
#print axioms ev_map
#print axioms split_descent
#print axioms split_descent_cancel
#print axioms physical_pair_mul
#print axioms eps_relation
#print axioms pair_cancel
end D6InjectiveRing
