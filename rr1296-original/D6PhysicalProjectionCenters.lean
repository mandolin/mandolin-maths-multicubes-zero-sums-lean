import D6ActualMovingTwo
set_option linter.all false
namespace D6PhysicalProjectionCenters
open Polynomial D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Field K]
local notation "PT" => Port (Fin 364) A
def at230 (k : Fin 9) : Fin 364 := ⟨232+k.val,by omega⟩
def at241 (k : Fin 9) : Fin 364 := ⟨243+k.val,by omega⟩
def at252 (k : Fin 9) : Fin 364 := ⟨254+k.val,by omega⟩
def centerZ (d raw : Fin 364→A) (q : A) (k : Fin 9) (z0 : PT) :=
  physCenter d 230 z0 q (raw 230) (raw 231) (raw (at230 k))
def centerD (d raw : Fin 364→A) (q : A) (k : Fin 9) (d0 : PT) :=
  physCenter d 241 d0 q (raw 241) (raw 242) (raw (at241 k))
def centerY (d raw : Fin 364→A) (q : A) (k : Fin 9) (y0 : PT) :=
  physCenter d 252 y0 q (raw 252) (raw 253) (raw (at252 k))
theorem actual_projection_center_ports
    (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀ i,φ (d i)≠0) (q : A)
    (hz : d 230=raw 230+raw 231*q)
    (hx : d 241=raw 241+raw 242*q)
    (hy : d 252=raw 252+raw 253*q)
    (z0 d0 y0 : Fin 9→PT) (k : Fin 9) :
    let z := centerZ d raw q k (z0 k)
    let x := centerD d raw q k (d0 k)
    let y := centerY d raw q k (y0 k)
    value φ d z.1=value φ d (z0 k)+φ q*value φ d z.2 ∧
    value φ d x.1=value φ d (d0 k)+φ q*value φ d x.2 ∧
    value φ d y.1=value φ d (y0 k)+φ q*value φ d y.2 :=
  ⟨physical_session_center φ d hd 230 _ q _ _ _ hz,
   physical_session_center φ d hd 241 _ q _ _ _ hx,
   physical_session_center φ d hd 252 _ q _ _ _ hy⟩
#print axioms actual_projection_center_ports
end D6PhysicalProjectionCenters

namespace D6PhysicalProjectionCenters
open Polynomial D6LiteralTapes D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def tap (φ : A→+*K) (d : Fin 364→A) (a : Fin 9→PT) :=
  polyOf (value φ d ∘ a)
theorem tap_center (φ : A→+*K) (d : Fin 364→A) (q : A)
    (x y z : Fin 9→PT)
    (hx : ∀k,value φ d (x k)=value φ d (y k)+φ q*value φ d (z k)) :
    tap φ d x=tap φ d y+C (φ q)*tap φ d z := by
  ext k
  simp only [tap,polyOf_coeff,coeff_add,coeff_C_mul]
  by_cases h:k<9 <;> simp [h,hx]
theorem actual_projection_polynomial_centers
    (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀ i,φ (d i)≠0) (q : A)
    (hz : d 230=raw 230+raw 231*q)
    (hx : d 241=raw 241+raw 242*q)
    (hy : d 252=raw 252+raw 253*q)
    (z0 d0 y0 : Fin 9→PT) :
    let z := fun k=>centerZ d raw q k (z0 k)
    let x := fun k=>centerD d raw q k (d0 k)
    let y := fun k=>centerY d raw q k (y0 k)
    tap φ d (fun k=>(z k).1)=tap φ d z0+C (φ q)*tap φ d (fun k=>(z k).2) ∧
    tap φ d (fun k=>(x k).1)+X^9=(tap φ d d0+X^9)+C (φ q)*tap φ d (fun k=>(x k).2) ∧
    tap φ d (fun k=>(y k).1)=tap φ d y0+C (φ q)*tap φ d (fun k=>(y k).2) := by
  dsimp only
  have H := actual_projection_center_ports φ d raw hd q hz hx hy z0 d0 y0
  refine ⟨tap_center φ d q _ _ _ (fun k=>(H k).1),?_,
    tap_center φ d q _ _ _ (fun k=>(H k).2.2)⟩
  rw [tap_center φ d q _ _ _ (fun k=>(H k).2.1)]
  ac_rfl
#print axioms actual_projection_polynomial_centers
end D6PhysicalProjectionCenters

