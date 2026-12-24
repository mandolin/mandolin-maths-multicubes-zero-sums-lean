import D6Tag1PhysicalInitResidual
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open D6FormalActualPorts D6PhysicalH0Exact
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
theorem centered_fixed_errors (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q b bU bI : A) (h137 : d 137=raw 137*b+raw 138*q) (h139 : d 139=raw 139+raw 140*q)
    (eU eI : A)
    (hu : bU^3-2*b^3=q*eU) (hi : bI^2+b^2=q*eI) :
    let rr := fixedLead137 d raw q b
    let a := value φ d rr.1
    let t := value φ d rr.2
    let U := pMul rr.1 (pConst bU)
    let I := pMul rr.1 (pConst bI)
    let u := value φ d U
    let i := value φ d I
    let du := value φ d (physCenter d 139 U q (raw 139) (raw 140) (raw 141)).2
    let di := value φ d (physCenter d 139 I q (raw 139) (raw 140) (raw 142)).2
    let eu := a^3*φ eU+2*t*(3+φ q*t*(3+φ q*t))+du*(3*u^2+φ q*du*(3*u+φ q*du))
    let ei := a^2*φ eI-t*(2+φ q*t)+di*(2*i+φ q*di)
    (value φ d (actual_u_from_lower d raw q b bU))^3=2+φ q*eu ∧
      (value φ d (actual_i_from_lower d raw q b bI))^2= -1+φ q*ei := by
  let rr := fixedLead137 d raw q b
  let U := pMul rr.1 (pConst bU)
  let I := pMul rr.1 (pConst bI)
  have hv : value φ d rr.1*φ b=1+φ q*value φ d rr.2 := by
    have hh := physical_session_inverse φ d hd 137 (pConst b) q (raw 137) (raw 138) h137
    simpa [rr,fixedLead137,value_const] using hh
  have huc := physical_session_center φ d hd 139 U q (raw 139) (raw 140) (raw 141) h139
  have hic := physical_session_center φ d hd 139 I q (raw 139) (raw 140) (raw 142) h139
  have hu' := congrArg φ hu
  have hi' := congrArg φ hi
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] at hu' hi'
  dsimp only
  rw [show actual_u_from_lower d raw q b bU=(physCenter d 139 U q (raw 139) (raw 140) (raw 141)).1 by rfl,huc]
  rw [show actual_i_from_lower d raw q b bI=(physCenter d 139 I q (raw 139) (raw 140) (raw 142)).1 by rfl,hic]
  simp only [value_mul,value_const,U,I,rr]
  constructor
  · linear_combination (value φ d rr.1)^3*hu' +
      2*((value φ d rr.1*φ b)^2+(value φ d rr.1*φ b)*(1+φ q*value φ d rr.2)+(1+φ q*value φ d rr.2)^2)*hv
  · linear_combination (value φ d rr.1)^2*hi' -
      ((value φ d rr.1*φ b)+(1+φ q*value φ d rr.2))*hv
#print axioms centered_fixed_errors
end D6Tag1ActualUpperPorts


