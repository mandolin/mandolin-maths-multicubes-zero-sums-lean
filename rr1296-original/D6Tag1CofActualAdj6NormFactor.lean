import D6ActualJbaseCompleteQ
set_option linter.all false
namespace D6ActualJbase
variable {R : Type*} [CommRing R]
abbrev Gauss6 (R : Type*) := Cub (QPair R)
def gadd (u v : QPair R) : QPair R := ⟨u.lo+v.lo,u.hi+v.hi⟩
def gsub (u v : QPair R) : QPair R := ⟨u.lo-v.lo,u.hi-v.hi⟩
def gsc (k : R) (u : QPair R) : QPair R := ⟨k*u.lo,k*u.hi⟩
def gmul (u v : QPair R) : QPair R := qmul (-1) u v
def adjBar6 (x : Gauss6 R) : Gauss6 R :=
  ⟨gsub (gmul x.c0 x.c0) (gsc 2 (gmul x.c1 x.c2)),
   gsub (gsc 2 (gmul x.c2 x.c2)) (gmul x.c0 x.c1),
   gsub (gmul x.c1 x.c1) (gmul x.c0 x.c2)⟩
def mul6 (x y : Gauss6 R) : Gauss6 R :=
  ⟨gadd (gmul x.c0 y.c0) (gsc 2 (gadd (gmul x.c1 y.c2) (gmul x.c2 y.c1))),
   gadd (gadd (gmul x.c0 y.c1) (gmul x.c1 y.c0)) (gsc 2 (gmul x.c2 y.c2)),
   gadd (gadd (gmul x.c0 y.c2) (gmul x.c1 y.c1)) (gmul x.c2 y.c0)⟩
def norm6 (x : Gauss6 R) : R :=
  let t:=(mul6 x (adjBar6 x)).c0
  t.lo^2+t.hi^2
abbrev G (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0
def toG (p : QPair R) : G R := ⟨p.lo,p.hi⟩
def toC (p : Gauss6 R) : Cub (G R) := ⟨toG p.c0,toG p.c1,toG p.c2⟩
theorem toG_gmul (a b : QPair R) : toG (gmul a b)=toG a*toG b := by
  apply QuadraticAlgebra.ext <;> simp [gmul,qmul,toG,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
theorem toG_gadd (a b : QPair R) : toG (gadd a b)=toG a+toG b := rfl
theorem toG_gsub (a b : QPair R) : toG (gsub a b)=toG a-toG b := rfl
theorem toG_gsc2 (a : QPair R) : toG (gsc 2 a)=2*toG a := by
  rw [show (2 : G R)=1+1 by norm_num]
  simp only [add_mul,one_mul]
  apply QuadraticAlgebra.ext <;> simp [gsc,toG,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add] <;> ring
theorem toC_mul (x y : Gauss6 R) : toC (mul6 x y)=cmul (toC x) (toC y) := by
  simp [toC,mul6,cmul,toG_gadd,toG_gmul,toG_gsc2] <;> ring
theorem low_adj_literal (x : Gauss6 R) :
    toG (mul6 x (adjBar6 x)).c0=cnorm (toC x) := by
  simp [toC,adjBar6,mul6,cnorm,toG_gadd,toG_gsub,toG_gsc2,toG_gmul]
  ring
theorem generic_cnorm_mul (x y : Cub R) : cnorm (cmul x y)=cnorm x*cnorm y := by
  simp only [cnorm,cmul]
  ring
theorem adj6_cubic_lane (x y : Gauss6 R) :
    (mul6 (mul6 x y) (adjBar6 (mul6 x y))).c0 =
      gmul (mul6 x (adjBar6 x)).c0 (mul6 y (adjBar6 y)).c0 := by
  have h := calc
    toG (mul6 (mul6 x y) (adjBar6 (mul6 x y))).c0
       = cnorm (cmul (toC x) (toC y)) := by rw [low_adj_literal,toC_mul]
    _ = toG (gmul (mul6 x (adjBar6 x)).c0 (mul6 y (adjBar6 y)).c0) := by
      rw [generic_cnorm_mul, toG_gmul,low_adj_literal,low_adj_literal]
  exact congrArg (fun a : G R => (⟨a.re,a.im⟩ : QPair R)) h
theorem norm6_mul (x y : Gauss6 R) : norm6 (mul6 x y)=norm6 x*norm6 y := by
  unfold norm6
  rw [adj6_cubic_lane]
  simp [gmul,qmul]
  ring
#print axioms norm6_mul
end D6ActualJbase



