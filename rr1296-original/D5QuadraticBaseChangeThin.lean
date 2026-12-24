import D5HasseThin
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Norm.Basic
namespace D5QuadraticBaseChangeThin
open scoped TensorProduct QuadraticAlgebra
open Polynomial QuadraticAlgebra Algebra.TensorProduct
noncomputable section
variable {K E:Type*}[Field K][Field E][Algebra K E]
variable (a:K)
local notation "Q" => QuadraticAlgebra K a 0
local notation "QE" => QuadraticAlgebra E (algebraMap K E a) 0
local notation "T" => E ⊗[K] Q

/-- Actual base scalar map on both coordinates, preserving omega. -/
def quadMap : Q→ₐ[K]QE where
  toFun z:=⟨algebraMap K E z.re,algebraMap K E z.im⟩
  map_zero':=by ext <;> simp
  map_one':=by ext <;> simp
  map_add' x y:=by ext <;> simp
  map_mul' x y:=by ext <;> simp [re_mul,im_mul]
  commutes' r:=by
    ext
    · rfl
    · change algebraMap K E 0=0
      exact map_zero _

/-- The actual tensor-product universal map, no field hypothesis on
the local quadratic algebra (it may split). -/
def forward:T→ₐ[E]QE :=
  Algebra.TensorProduct.lift (Algebra.ofId E QE) (quadMap (E:=E) a) (fun _ _=>Commute.all _ _)

def backward:QE→ₐ[E]T := by
  let j:Q→ₐ[K]T:=Algebra.TensorProduct.includeRight
  have H:j (ω:Q)*j (ω:Q)=algebraMap K T a:=by
    rw [←map_mul,omega_mul_omega_eq_algebraMap]
    simp
  refine (QuadraticAlgebra.lift (R:=E) (a:=algebraMap K E a) (b:=0) (A:=T)) ⟨j (ω:Q),?_⟩
  rw [H,zero_smul,add_zero,←Algebra.algebraMap_eq_smul_one,←IsScalarTower.algebraMap_apply K E T]

theorem forward_omega : forward (K:=K) (E:=E) a (1⊗ₜ[K](ω:Q))=(ω:QE):=by
  simp [forward,quadMap,QuadraticAlgebra.omega]

theorem backward_omega:backward (K:=K) (E:=E) a (ω:QE)=1⊗ₜ[K](ω:Q):=by
  change (0:E) • (1:T)+(1:E) • ((Algebra.TensorProduct.includeRight:Q→ₐ[K]T) (ω:Q))=_
  simp

theorem forward_backward :
    (forward (K:=K) (E:=E) a).comp (backward a)=AlgHom.id E QE:=by
  apply QuadraticAlgebra.algHom_ext
  change forward a (backward a (ω:QE))=(ω:QE)
  rw [backward_omega,forward_omega]

theorem backward_forward :
    (backward (K:=K) (E:=E) a).comp (forward a)=AlgHom.id E T:=by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro r
    change backward a (forward a (r⊗ₜ[K](1:Q)))=r⊗ₜ[K](1:Q)
    simp [forward,Algebra.ofId]
  · apply QuadraticAlgebra.algHom_ext
    change backward a (forward a (1⊗ₜ[K](ω:Q)))=1⊗ₜ[K](ω:Q)
    rw [forward_omega,backward_omega]

/-- Literal base-change algebra equivalence. -/
def baseChange : T≃ₐ[E]QE :=
  AlgEquiv.ofAlgHom (forward a) (backward a) (forward_backward a) (backward_forward a)

theorem relative_norm (x:QE):
    Algebra.norm E ((baseChange (K:=K) (E:=E) a).symm x)=x.norm:=by
  rw [Algebra.norm_eq_of_algEquiv,Algebra.norm_apply]
  exact QuadraticAlgebra.det_toLinearMap_eq_norm x

/-- Actual tensor-extension norm preimage from its true two coordinates. -/
theorem tensor_norm_of_coords (x y z:E)
    (h:x^2-algebraMap K E a*y^2=z):
    ∃ t:T,Algebra.norm E t=z:=by
  refine ⟨(baseChange (K:=K) (E:=E) a).symm ⟨x,y⟩,?_⟩
  rw [relative_norm]
  change x*x+0*x*y-(algebraMap K E a)*y*y=z
  linear_combination h

#print axioms quadMap
#print axioms forward
#print axioms backward
#print axioms forward_omega
#print axioms backward_omega
#print axioms forward_backward
#print axioms backward_forward
#print axioms baseChange
#print axioms relative_norm
#print axioms tensor_norm_of_coords
end
end D5QuadraticBaseChangeThin

