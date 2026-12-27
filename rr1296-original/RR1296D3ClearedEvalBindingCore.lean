import Lean

namespace RR1296D3ClearedEvalBindingCore
open Lean.Grind

/-- Original clearedActive literal evaluation, with no divided coefficients. -/
def cleared {R:Type} [CommRing R] (y:Nat→R) (g:Nat) (s:R) : R :=
 if g=0 then s^3+y 0
 else if g=1 then y 1*s^3+1
 else if g=2 then s^6+(2*y 2)*s^3+1
 else (2+y 3)*s^6+(2-y 3)

/-- Exact shape used by the independently compiled elimination certificate. -/
def coreD {R:Type} [CommRing R] (y:Nat→R) (g:Nat) (s:R) : R :=
 let z:=s^3
 match g with
 |0=>z+y 0
 |1=>y 1*z+1
 |2=>z^2+2*y 2*z+1
 |3=>(2+y 3)*z^2+(2-y 3)
 |_=>0

theorem cleared_eq_coreD {R:Type}[CommRing R](y:Nat→R)(g:Nat)(hg:g<4)(s:R):
 cleared y g s=coreD y g s:=by
 have H:g=0∨g=1∨g=2∨g=3:=by omega
 rcases H with H|H|H|H <;> subst g <;> simp [cleared,coreD] <;> grind

/-- Original monic root equations with inverse factors explicit. -/
def monic {R:Type}[CommRing R](y:Nat→R)(inv1 inv3:R)(g:Nat)(s:R):R :=
 match g with
 |0=>s^3+y 0
 |1=>s^3+inv1
 |2=>s^6+2*y 2*s^3+1
 |3=>s^6+(2-y 3)*inv3
 |_=>0

def scale {R:Type}[CommRing R](y:Nat→R)(g:Nat):R :=
 match g with
 |1=>y 1
 |3=>2+y 3
 |_=>1

def invScale {R:Type}[CommRing R](inv1 inv3:R)(g:Nat):R :=
 match g with
 |1=>inv1
 |3=>inv3
 |_=>1

theorem scale_unit {R:Type}[CommRing R](y:Nat→R)(inv1 inv3:R)
 (h1:y 1*inv1=1)(h3:(2+y 3)*inv3=1)(g:Nat)(hg:g<4):
 scale y g*invScale inv1 inv3 g=1:=by
 have H:g=0∨g=1∨g=2∨g=3:=by omega
 rcases H with H|H|H|H <;> subst g <;> simp [scale,invScale] <;> grind

theorem coreD_scaled_monic {R:Type}[CommRing R](y:Nat→R)(inv1 inv3:R)
 (h1:y 1*inv1=1)(h3:(2+y 3)*inv3=1)(g:Nat)(hg:g<4)(s:R):
 coreD y g s=scale y g*monic y inv1 inv3 g s:=by
 have H:g=0∨g=1∨g=2∨g=3:=by omega
 rcases H with H|H|H|H <;> subst g <;> simp [coreD,scale,monic] <;> grind

theorem coreD_zero_iff_monic {R:Type}[CommRing R](y:Nat→R)(inv1 inv3:R)
 (h1:y 1*inv1=1)(h3:(2+y 3)*inv3=1)(g:Nat)(hg:g<4)(s:R):
 coreD y g s=0 ↔ monic y inv1 inv3 g s=0:=by
 rw [coreD_scaled_monic y inv1 inv3 h1 h3 g hg s]
 have hu:=scale_unit y inv1 inv3 h1 h3 g hg
 constructor
 · intro h
   have H:=congrArg (fun v=>invScale inv1 inv3 g*v) h
   grind
 · intro h; grind

def nativeQ {R:Type}[CommRing R](u m half s:R):R :=
 s^4+m^3*(u+u^2)*s^3+
 m^2*(2+u+half*u^2)*s^2+
 m*(1+u+half*u^2)*s+half*u^2

def coreQ2 {R:Type}[CommRing R](u m s:R):R :=
 2*s^4+2*m^3*(u+u^2)*s^3+m^2*(4+2*u+u^2)*s^2+
 m*(2+2*u+u^2)*s+u^2

theorem coreQ2_eq_double {R:Type}[CommRing R](u m half s:R)(hh:2*half=1):
 coreQ2 u m s=2*nativeQ u m half s:=by
 unfold coreQ2 nativeQ
 grind

theorem coreQ2_zero_iff_nativeQ {R:Type}[CommRing R](u m half s:R)(hh:2*half=1):
 coreQ2 u m s=0 ↔ nativeQ u m half s=0:=by
 rw [coreQ2_eq_double u m half s hh]
 constructor
 · intro h
   have H:=congrArg (fun v=>half*v) h
   grind
 · intro h;grind

#print axioms cleared_eq_coreD
#print axioms scale_unit
#print axioms coreD_scaled_monic
#print axioms coreD_zero_iff_monic
#print axioms coreQ2_eq_double
#print axioms coreQ2_zero_iff_nativeQ
end RR1296D3ClearedEvalBindingCore
