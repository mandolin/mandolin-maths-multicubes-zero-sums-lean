import RR1296D4B2ActualGeneralLabelShape
import D6SourceGeneralVmat
namespace RR1296D4B2GeneralMonomialOrder
open Multicubes AtlasD6SourceCell RR1296D4B2ActualGeneralLabelShape
set_option maxHeartbeats 1000000
lemma range_pair_ofFn (n b:Nat):
 List.ofFn (fun j:Fin n=>(j.val,b))=(List.range n).map (fun a=>(a,b)):=by
 apply List.ext_getElem
 · simp
 · intro i hi hj
   simp
lemma actual_generalMon_list (r:Nat)(hr:1≤r):
 List.ofFn (fun j:Fin ((r+4)+(r+2)+r)=>((generalMon r j).1,(generalMon r j).2.val))=rrMonomials (r+3):=by
 rw [rrMonomials_append r hr,List.ofFn_add,List.ofFn_add]
 have HA:(fun j:Fin (r+4)=>((generalMon r ((j.castLE (Nat.le_add_right (r+4) (r+2))).castLE (Nat.le_add_right ((r+4)+(r+2)) r))).1,
   (generalMon r ((j.castLE (Nat.le_add_right (r+4) (r+2))).castLE (Nat.le_add_right ((r+4)+(r+2)) r))).2.val))=(fun j=>(j.val,0)):=by
  funext j
  change ((generalMon r ⟨j.val,by omega⟩).1,(generalMon r ⟨j.val,by omega⟩).2.val)=_
  rw [generalMon_A]
  rfl
 have HB:(fun j:Fin (r+2)=>((generalMon r ((j.natAdd (r+4)).castLE (Nat.le_add_right ((r+4)+(r+2)) r))).1,
   (generalMon r ((j.natAdd (r+4)).castLE (Nat.le_add_right ((r+4)+(r+2)) r))).2.val))=(fun j=>(j.val,1)):=by
  funext j
  change ((generalMon r ⟨r+4+j.val,by omega⟩).1,(generalMon r ⟨r+4+j.val,by omega⟩).2.val)=_
  rw [generalMon_B];rfl
 have HC:(fun j:Fin r=>((generalMon r (j.natAdd ((r+4)+(r+2)))).1,
   (generalMon r (j.natAdd ((r+4)+(r+2)))).2.val))=(fun j=>(j.val,2)):=by
  funext j
  change ((generalMon r ⟨r+4+(r+2)+j.val,by omega⟩).1,(generalMon r ⟨r+4+(r+2)+j.val,by omega⟩).2.val)=_
  rw [generalMon_C];rfl
 rw [HA,HB,HC,range_pair_ofFn,range_pair_ofFn,range_pair_ofFn]
lemma actual_generalMon_get (r:Nat)(hr:1≤r)(j:Fin ((r+4)+(r+2)+r)):
 (rrMonomials (r+3)).getD j.val (0,0)=((generalMon r j).1,(generalMon r j).2.val):=by
 rw [←actual_generalMon_list r hr]
 simp
#print axioms actual_generalMon_list
#print axioms actual_generalMon_get
end RR1296D4B2GeneralMonomialOrder

