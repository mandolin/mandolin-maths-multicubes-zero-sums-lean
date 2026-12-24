import D6Tag1DnormAdjScale
set_option linter.all false
namespace D6ActualJbase
variable {R : Type*} [CommRing R]
def cubMap {R T : Type*} (f : R→T) (x : Cub R) : Cub T :=
  ⟨f x.c0,f x.c1,f x.c2⟩
theorem cubMap_cnorm {T : Type*} [CommRing T] (f : R→+*T) (x : Cub R) :
    cnorm (cubMap f x)=f (cnorm x) := by
  simp [cnorm,cubMap,map_pow,map_ofNat]
def gConj : G R →+* G R where
  toFun a := ⟨a.re,-a.im⟩
  map_zero' := by
    apply QuadraticAlgebra.ext
    · rfl
    · change -(0:R)=0
      simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · rfl
    · change -(0:R)=0
      simp
  map_add' a b := by
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add] <;> ring
  map_mul' a b := by
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
def gReal : R →+* G R where
  toFun a := ⟨a,0⟩
  map_zero' := by rfl
  map_one' := by rfl
  map_add' a b := by
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add] <;> ring
  map_mul' a b := by
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
def conjProduct (x : Cub (G R)) : Cub (G R) := cmul x (cubMap gConj x)
def prodReal (x : Gauss6 R) : Cub R := cubMap QuadraticAlgebra.re (conjProduct (toC x))
theorem prod_real_aux (x : Cub (G R)) :
    conjProduct x = cubMap gReal (cubMap QuadraticAlgebra.re (conjProduct x)) := by
  have extc (u v : Cub (G R)) (e0 : u.c0=v.c0) (e1 : u.c1=v.c1) (e2 : u.c2=v.c2) : u=v := by
    cases u
    cases v
    congr
  have hi : (2 : G R)=1+1 := by norm_num
  apply extc <;> apply QuadraticAlgebra.ext <;>
    simp [conjProduct,cmul,cubMap,gReal,gConj,hi,add_mul,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
theorem norm6_complex_first (x : Gauss6 R) : norm6 x=cnorm (prodReal x) := by
  have hg (a : G R) : (a*gConj a).re = a.re^2+a.im^2 := by
    simp [gConj,QuadraticAlgebra.re_mul]
    ring
  unfold norm6
  rw [←show (toG (mul6 x (adjBar6 x)).c0).re^2+(toG (mul6 x (adjBar6 x)).c0).im^2 =
    ((mul6 x (adjBar6 x)).c0).lo^2+((mul6 x (adjBar6 x)).c0).hi^2 from rfl]
  rw [low_adj_literal,←hg]
  have hh := cubMap_cnorm (gConj (R:=R)) (toC x)
  rw [←hh,←generic_cnorm_mul]
  change (cnorm (conjProduct (toC x))).re = _
  rw [prod_real_aux,cubMap_cnorm]
  rfl
#print axioms norm6_complex_first
end D6ActualJbase

