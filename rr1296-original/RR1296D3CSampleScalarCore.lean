import Lean
namespace RR1296D3CSampleScalarCore
open Lean.Grind

def ci {R:Type}[CommRing R](n:Int):R:=@IntCast.intCast R Ring.intCast n
def xC (j:Nat):Int:=
 match j with |0=>17361 |1=>18572 |2=>16047 |3=>32783 |_=>0
def yC (j:Nat):Int:=
 match j with |0=>55426 |1=>36591 |2=>33476 |3=>848 |_=>0
def aD3 (j:Nat):Int:=
 match j with |0=>42704 |1=>34722 |2=>37144 |3=>32094 |4=>32783 |_=>0

/-- Exact source coordinate reduction, not an independent elliptic point. -/
theorem sample_shifted_x_int (j:Nat)(hj:j<4):
 aD3 (j+1) = (if j<3 then 2 else 1)*xC j:=by
 have H:j=0∨j=1∨j=2∨j=3:=by omega
 rcases H with H|H|H|H <;> subst j <;> decide

theorem sample_shifted_x {R:Type}[CommRing R](j:Nat)(hj:j<4)(half:R)(hh:2*half=1):
 (if j<3 then ci (aD3 (j+1))*half else ci (aD3 (j+1)))=(ci (xC j):R):=by
 have H:=sample_shifted_x_int j hj
 rw [H]
 split
 · rename_i h
   rw [show (ci (2*xC j):R)=ci 2*ci (xC j) from Ring.intCast_mul _ _]
   rw [show (ci (2:Int):R)=2 from Ring.intCast_ofNat 2]
   grind
 · rename_i h
   rw [Int.one_mul]

def unitN (j:Nat):Int:=
 match j with
 |0=>2 |1=>4 |2=>17361 |3=>18572 |4=>16047 |5=>32783
 |6=>55426 |7=>36591 |8=>33476 |9=>848 |10=>850 |11=> -846 |_=>0
def unitInv (j:Nat):Int:=
 match j with
 |0=>50025 |1=>75037 |2=>15237 |3=>40053 |4=>4701 |5=>26307
 |6=>2269 |7=>71662 |8=>57284 |9=>86717 |10=>82511 |11=>28974 |_=>0
def unitK (j:Nat):Int:=
 match j with
 |0=>1 |1=>3 |2=>2644 |3=>7435 |4=>754 |5=>8620
 |6=>1257 |7=>26209 |8=>19167 |9=>735 |10=>701 |11=> -245 |_=>0

theorem units_int (j:Nat)(hj:j<12):
 unitN j*unitInv j=1+100049*unitK j:=by
 have H:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8∨j=9∨j=10∨j=11:=by omega
 rcases H with H|H|H|H|H|H|H|H|H|H|H|H <;> subst j <;> decide

theorem unit_from_int {R:Type}[CommRing R](hchar:(ci (100049:Int):R)=0)
    (a b k:Int)(h:a*b=1+100049*k):
 (ci a:R)*ci b=1:=by
 have H:=congrArg (ci (R:=R)) h
 rw [show (ci (a*b):R)=ci a*ci b from Ring.intCast_mul _ _,
     show (ci (1+100049*k):R)=ci 1+ci (100049*k) from Ring.intCast_add _ _,
     show (ci (100049*k):R)=ci (100049:Int)*ci k from Ring.intCast_mul _ _,
     show (ci (1:Int):R)=1 from Ring.intCast_one,hchar] at H
 grind

theorem all_sample_units {R:Type}[CommRing R](hchar:(ci (100049:Int):R)=0)
 (j:Nat)(hj:j<12):
 (ci (unitN j):R)*ci (unitInv j)=1:=
 unit_from_int hchar _ _ _ (units_int j hj)

theorem all_sample_nonzero {R:Type}[CommRing R](hchar:(ci (100049:Int):R)=0)
 (hnontriv:(0:R)≠1)(j:Nat)(hj:j<12):
 (ci (unitN j):R)≠0:=by
 intro h
 have H:=all_sample_units hchar j hj
 rw [h] at H
 grind

theorem sample_axes_nonzero {R:Type}[CommRing R](hchar:(ci (100049:Int):R)=0)
 (hnontriv:(0:R)≠1):
 (∀j,j<4→(ci (xC j):R)≠0) ∧
 (∀j,j<4→(ci (yC j):R)≠0):=by
 constructor <;> intro j hj
 · have H:j=0∨j=1∨j=2∨j=3:=by omega
   rcases H with H|H|H|H <;> subst j
   · exact all_sample_nonzero hchar hnontriv 2 (by decide)
   · exact all_sample_nonzero hchar hnontriv 3 (by decide)
   · exact all_sample_nonzero hchar hnontriv 4 (by decide)
   · exact all_sample_nonzero hchar hnontriv 5 (by decide)
 · have H:j=0∨j=1∨j=2∨j=3:=by omega
   rcases H with H|H|H|H <;> subst j
   · exact all_sample_nonzero hchar hnontriv 6 (by decide)
   · exact all_sample_nonzero hchar hnontriv 7 (by decide)
   · exact all_sample_nonzero hchar hnontriv 8 (by decide)
   · exact all_sample_nonzero hchar hnontriv 9 (by decide)

theorem sample_c_denominators_nonzero {R:Type}[CommRing R](hchar:(ci (100049:Int):R)=0)
 (hnontriv:(0:R)≠1):
 (2:R)≠0∧(4:R)≠0∧(ci (yC 1):R)≠0∧(ci (xC 2):R)≠0∧
 (2:R)+ci (yC 3)≠0∧(2:R)-ci (yC 3)≠0:=by
 have h2:(ci (2:Int):R)=2:=Ring.intCast_ofNat 2
 have h4:(ci (4:Int):R)=4:=Ring.intCast_ofNat 4
 have Hplus:(ci (unitN 10):R)=2+ci (yC 3):=by
   change (ci (2+848):R)=2+ci 848
   rw [show (ci (2+848):R)=ci 2+ci 848 from Ring.intCast_add _ _,h2]
 have Hminus:(ci (unitN 11):R)=2-ci (yC 3):=by
   change (ci (2-848):R)=2-ci 848
   rw [show (ci (2-848):R)=ci 2-ci 848 from Ring.intCast_sub _ _,h2]
 refine ⟨?_,?_,all_sample_nonzero hchar hnontriv 7 (by decide),
    all_sample_nonzero hchar hnontriv 4 (by decide),?_,?_⟩
 · rw [←h2];exact all_sample_nonzero hchar hnontriv 0 (by decide)
 · rw [←h4];exact all_sample_nonzero hchar hnontriv 1 (by decide)
 · rw [←Hplus];exact all_sample_nonzero hchar hnontriv 10 (by decide)
 · rw [←Hminus];exact all_sample_nonzero hchar hnontriv 11 (by decide)

#print axioms sample_shifted_x_int
#print axioms sample_shifted_x
#print axioms units_int
#print axioms unit_from_int
#print axioms all_sample_units
#print axioms all_sample_nonzero
#print axioms sample_axes_nonzero
#print axioms sample_c_denominators_nonzero
end RR1296D3CSampleScalarCore
