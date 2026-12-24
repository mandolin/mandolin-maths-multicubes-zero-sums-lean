import RR1296D4B2GeneralMonomialOrder
import D6SourceGeneralAB
namespace RR1296D4B2GeneralABMonomialOrder
open Multicubes AtlasD6SourceCell RR1296D4B2GeneralMonomialOrder
set_option maxHeartbeats 1000000
lemma generalAB_eq_Mon (r:Nat)(j:Fin ((r+4)+(r+2)+r)):
 generalAB r j=((generalMon r j).1,(generalMon r j).2.val):=by
 by_cases h:j.val<r+4
 · let k:Fin (r+4):=⟨j.val,h⟩
   have H:(⟨k.val,by omega⟩:Fin ((r+4)+(r+2)+r))=j:=Fin.ext rfl
   rw [←H,generalAB_A,generalMon_A];rfl
 · by_cases hh:j.val<r+4+(r+2)
   · let k:Fin (r+2):=⟨j.val-(r+4),by omega⟩
     have H:(⟨r+4+k.val,by omega⟩:Fin ((r+4)+(r+2)+r))=j:=by
      apply Fin.ext;simp [k];omega
     rw [←H,generalAB_B,generalMon_B];rfl
   · let k:Fin r:=⟨j.val-(r+4+(r+2)),by omega⟩
     have H:(⟨r+4+(r+2)+k.val,by omega⟩:Fin ((r+4)+(r+2)+r))=j:=by
      apply Fin.ext;simp [k];omega
     rw [←H,generalAB_C,generalMon_C];rfl
lemma actual_generalAB_get (r:Nat)(hr:1≤r)(j:Fin ((r+4)+(r+2)+r)):
 (rrMonomials (r+3)).getD j.val (0,0)=generalAB r j:=by
 rw [actual_generalMon_get r hr,generalAB_eq_Mon]
#print axioms generalAB_eq_Mon
#print axioms actual_generalAB_get
end RR1296D4B2GeneralABMonomialOrder
