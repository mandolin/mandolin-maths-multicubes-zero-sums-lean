import Lean

namespace RR1296D3SixthAvoidanceCore
open Lean.Grind

def d {R:Type}[CommRing R](y:Nat→R)(g:Nat)(s:R):R :=
 let z:=s^3
 match g with
 |0=>z+y 0
 |1=>y 1*z+1
 |2=>z^2+2*y 2*z+1
 |3=>(2+y 3)*z^2+(2-y 3)
 |_=>0

def negativeGuard {R:Type}[CommRing R](y:Nat→R)(g:Nat):R :=
 match g with
 |0=>y 0^2+1
 |1=>y 1^2+1
 |2=>y 2
 |3=>y 3
 |_=>0

def positiveGuard {R:Type}[CommRing R](y:Nat→R)(g:Nat):R :=
 match g with
 |0=>y 0^2-1
 |1=>y 1^2-1
 |2=>y 2^2-1
 |3=>4
 |_=>0

/-- At a common root of a cleared active divisor and the fixed sixth
    negative-one locus, the corresponding original branchGuard vanishes.
    Only invertibility of 2 is needed, not a field or geometric witness. -/
theorem negative_guard_zero {R:Type}[CommRing R](y:Nat→R)(half:R)(hh:2*half=1)
 (g:Nat)(hg:g<4)(s:R)(hd:d y g s=0)(hs:s^6= -1):
 negativeGuard y g=0:=by
 have H:g=0∨g=1∨g=2∨g=3:=by omega
 rcases H with H|H|H|H <;> subst g <;>
   simp only [d,negativeGuard] at hd ⊢
 · grind
 · grind
 · have E:2*y 2*s^3=0:=by grind
   have E':y 2*s^3=0:=by
     have A:=congrArg (fun x:R=>half*x) E
     grind
   have A:=congrArg (fun x:R=>s^3*x) E'
   grind
 · have E:2*y 3=0:=by grind
   have A:=congrArg (fun x:R=>half*x) E
   grind

theorem positive_guard_zero {R:Type}[CommRing R](y:Nat→R)(half:R)(hh:2*half=1)
 (g:Nat)(hg:g<4)(s:R)(hd:d y g s=0)(hs:s^6=1):
 positiveGuard y g=0:=by
 have H:g=0∨g=1∨g=2∨g=3:=by omega
 rcases H with H|H|H|H <;> subst g <;>
   simp only [d,positiveGuard] at hd ⊢
 · grind
 · grind
 · have H0:2*(1+y 2*s^3)=0:=by grind
   have H1:1+y 2*s^3=0:=by
     have A:=congrArg (fun x:R=>half*x) H0
     grind
   grind
 · grind

theorem avoids_negative {R:Type}[CommRing R](y:Nat→R)(half:R)(hh:2*half=1)
 (g:Nat)(hg:g<4)(hG:negativeGuard y g≠0)(s:R)(hd:d y g s=0):
 s^6≠ -1:=by
 intro hs
 exact hG (negative_guard_zero y half hh g hg s hd hs)

theorem avoids_positive {R:Type}[CommRing R](y:Nat→R)(half:R)(hh:2*half=1)
 (g:Nat)(hg:g<4)(hG:positiveGuard y g≠0)(s:R)(hd:d y g s=0):
 s^6≠1:=by
 intro hs
 exact hG (positive_guard_zero y half hh g hg s hd hs)

/-- Both fixed sixth-loci are avoided on any single active parameter
    tuple satisfying the eight corresponding scalar guards. -/
theorem avoids_both {R:Type}[CommRing R](y:Nat→R)(half:R)(hh:2*half=1)
 (hN:∀g,g<4→negativeGuard y g≠0)(hP:∀g,g<4→positiveGuard y g≠0)
 (g:Nat)(hg:g<4)(s:R)(hd:d y g s=0):
 s^6≠ -1∧s^6≠1:=
 ⟨avoids_negative y half hh g hg (hN g hg) s hd,
  avoids_positive y half hh g hg (hP g hg) s hd⟩

#print axioms negative_guard_zero
#print axioms positive_guard_zero
#print axioms avoids_negative
#print axioms avoids_positive
#print axioms avoids_both
end RR1296D3SixthAvoidanceCore
