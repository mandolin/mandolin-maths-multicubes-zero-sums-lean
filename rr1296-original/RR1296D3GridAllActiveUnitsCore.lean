import Lean
namespace RR1296D3GridAllActiveUnitsCore
open Lean.Grind
variable {R:Type}[Field R]

def ci (n:Int):R:=@IntCast.intCast R Ring.intCast n

theorem ci_nonzero (hcast:Function.Injective (ci (R:=R)))(n:Int)(hn:n≠0):
 (ci n:R)≠0:=by
 intro h
 have H:(ci (0:Int):R)=0:=Ring.intCast_zero
 exact hn (hcast (h.trans H.symm))

theorem ci_square (n:Int):(ci (n*n):R)=ci n*ci n:=Ring.intCast_mul n n
theorem ci_sub (m n:Int):(ci (m-n):R)=ci m-ci n:=Ring.intCast_sub m n
theorem ci_add (m n:Int):(ci (m+n):R)=ci m+ci n:=Ring.intCast_add m n
theorem ci_one:(ci (1:Int):R)=1:=Ring.intCast_ofNat 1
theorem ci_two:(ci (2:Int):R)=2:=Ring.intCast_ofNat 2
theorem ci_four:(ci (4:Int):R)=4:=Ring.intCast_ofNat 4

theorem large_sq (b:Int)(h:3≤b∨b≤ -3):4<b*b:=by
 rcases h with h|h
 · have hp:0<(b-2)*(b+2):=Int.mul_pos (by omega) (by omega)
   have E:(b-2)*(b+2)=b*b-4:=by grind
   omega
 · have hp:0<(-b-2)*(-b+2):=Int.mul_pos (by omega) (by omega)
   have E:(-b-2)*(-b+2)=b*b-4:=by grind
   omega

theorem large_units (hcast:Function.Injective (ci (R:=R)))(b:Int)(hb:3≤b∨b≤ -3):
 (ci b:R)≠0 ∧ (ci b:R)^2+1≠0 ∧ (ci b:R)^2-1≠0 ∧
 (ci b:R)^2-4≠0 ∧ (2:R)+ci b≠0 ∧ (2:R)-ci b≠0:=by
 have H:=large_sq b hb
 refine ⟨ci_nonzero hcast b (by omega),?_,?_,?_,?_,?_⟩
 · have E:(ci (b*b+1):R)=ci b*ci b+1:=by rw [ci_add,ci_square,ci_one]
   have N:=ci_nonzero (R:=R) hcast (b*b+1) (by omega)
   intro hz; apply N; rw [E];grind
 · have E:(ci (b*b-1):R)=ci b*ci b-1:=by rw [ci_sub,ci_square,ci_one]
   have N:=ci_nonzero (R:=R) hcast (b*b-1) (by omega)
   intro hz;apply N;rw [E];grind
 · have E:(ci (b*b-4):R)=ci b*ci b-4:=by rw [ci_sub,ci_square,ci_four]
   have N:=ci_nonzero (R:=R) hcast (b*b-4) (by omega)
   intro hz;apply N;rw [E];grind
 · rw [←ci_two,←ci_add]
   exact ci_nonzero hcast _ (by omega)
 · rw [←ci_two,←ci_sub]
   exact ci_nonzero hcast _ (by omega)

def X (a:Fin 4→R)(j:Fin 4):R:=if j.val<3 then a j*(2:R)⁻¹ else a j
def Y (b:Fin 4→Int)(j:Fin 4):R:=ci (b j)

/-- Exact shift of the original 5 radicals: a(j) is old a(j.succ).
    No assumption of an independent elliptic witness. -/
def RadEq (a:Fin 4→R)(b:Fin 4→Int):Prop:=
 ∀ j:Fin 4,(a j)^3=(if j.val<3 then 2*((Y (R:=R) b j)^2-1)
    else (Y (R:=R) b j)^2-4)

theorem all_active_grid_conditions (a:Fin 4→R)(b:Fin 4→Int)
 (hcast:Function.Injective (ci (R:=R)))(hb:∀ j,3≤b j∨b j≤ -3)
 (ha:RadEq a b):
 (∀ j:Fin 4,X a j≠0) ∧
 (∀ j:Fin 4,Y (R:=R) b j≠0) ∧
 (∀ j:Fin 4,Y (R:=R) b j^2+1≠0) ∧
 (∀ j:Fin 3,Y (R:=R) b j.castSucc^2=4*(X a j.castSucc)^3+1) ∧
 Y (R:=R) b 3^2=(X a 3)^3+4 ∧
 (2:R)+Y (R:=R) b 3≠0 ∧ (2:R)-Y (R:=R) b 3≠0:=by
 have H2:(2:R)≠0:=by rw [←ci_two];exact ci_nonzero hcast 2 (by decide)
 have I2:(2:R)*(2:R)⁻¹=1:=Field.mul_inv_cancel H2
 have N (j:Fin 4):a j≠0:=by
   have U:=large_units (R:=R) hcast (b j) (hb j)
   have E:=ha j
   intro hz
   rw [hz] at E
   by_cases h:j.val<3
   · simp only [if_pos h] at E
     exact U.2.2.1 (by unfold Y at E;grind)
   · simp only [if_neg h] at E
     exact U.2.2.2.1 (by unfold Y at E;grind)
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 · intro j;have hj:=N j
   unfold X
   split
   · intro h;grind
   · exact hj
 · intro j;exact (large_units hcast (b j) (hb j)).1
 · intro j;exact (large_units hcast (b j) (hb j)).2.1
 · intro j
   have E:=ha j.castSucc
   have H:j.castSucc.val<3:=j.isLt
   simp only [if_pos H] at E
   have Hx:2*X a j.castSucc=a j.castSucc:=by
     unfold X;rw [if_pos H];grind
   grind
 · have E:=ha 3
   change (a 3)^3=(Y (R:=R) b 3)^2-4 at E
   change (Y (R:=R) b 3)^2=(a 3)^3+4
   grind
 · exact (large_units hcast (b 3) (hb 3)).2.2.2.2.1
 · exact (large_units hcast (b 3) (hb 3)).2.2.2.2.2

#print axioms ci_nonzero
#print axioms large_sq
#print axioms large_units
#print axioms all_active_grid_conditions

/-- These are literally RR1296D3YGridCore's four seed constants and
    original common step; no fresh unrelated geometric point. -/
def literalGrid (t:Nat→Int)(j:Fin 4):Int :=
 let seed:Int:=match j.val with
 |0=>55426 |1=>36591 |2=>33476 |_=>848
 seed+6048901458645703645312*t j.val

def literalRad (t:Nat→Int)(j:Fin 4):Int :=
 let b:=literalGrid t j
 if j.val<3 then 2*(b*b-1) else b*b-4

theorem literalGrid_large (t:Nat→Int)(j:Fin 4):
 3≤literalGrid t j∨literalGrid t j≤ -3:=by
 have J:j.val=0∨j.val=1∨j.val=2∨j.val=3:=by omega
 rcases J with J|J|J|J <;> simp only [literalGrid,J] <;> omega

theorem literalRad_eq (t:Nat→Int)(j:Fin 4):
 (ci (literalRad t j):R)=
 (if j.val<3 then 2*((Y (R:=R) (literalGrid t) j)^2-1)
  else (Y (R:=R) (literalGrid t) j)^2-4):=by
 unfold literalRad
 split
 · rw [show (ci (2*(literalGrid t j*literalGrid t j-1)):R)=
     ci 2*ci (literalGrid t j*literalGrid t j-1) from Ring.intCast_mul _ _,
     ci_sub,ci_square,ci_two,ci_one]
   unfold Y
   grind
 · rw [ci_sub,ci_square,ci_four]
   unfold Y
   grind

/-- Simultaneously the exact original graded elliptic loci, all four
    x-units, all four y-units, both fixed Weierstrass avoidance guards
    and the last active denominators. a j is actual original root j+1. -/
theorem literalGrid_all_active (t:Nat→Int)(a:Fin 4→R)
 (hcast:Function.Injective (ci (R:=R)))
 (ha:∀ j,(a j)^3=ci (literalRad t j)):
 (∀ j:Fin 4,X a j≠0) ∧
 (∀ j:Fin 4,Y (R:=R) (literalGrid t) j≠0) ∧
 (∀ j:Fin 4,Y (R:=R) (literalGrid t) j^2+1≠0) ∧
 (∀ j:Fin 3,Y (R:=R) (literalGrid t) j.castSucc^2=4*(X a j.castSucc)^3+1) ∧
 Y (R:=R) (literalGrid t) 3^2=(X a 3)^3+4 ∧
 (2:R)+Y (R:=R) (literalGrid t) 3≠0 ∧ (2:R)-Y (R:=R) (literalGrid t) 3≠0:=by
 exact all_active_grid_conditions a (literalGrid t) hcast (literalGrid_large t)
   (fun j=>(ha j).trans (literalRad_eq t j))

#print axioms literalGrid_large
#print axioms literalRad_eq
#print axioms literalGrid_all_active
end RR1296D3GridAllActiveUnitsCore
