import RR1296D4B2MasterModSample
import RR1296D4B2MasterFrozenGroup4
namespace RR1296D4B2MasterModGroup4
open RR1296D4B2MasterModSample RR1296D4B2MasterRawSimple RR1296D4B2MasterFrozenGroup4 Multicubes
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
lemma actual_mod_sample : ∀h:Fin 2,∀j:Fin 66,
 modRaw (raw h j)=rrFixedComputable (42704:Sample) 17682 4 h.val (masterMon j).1 (masterMon j).2:=by decide +kernel
lemma actual_mod_jet (h:Fin 2)(j:Fin 66):
 modRaw (raw h j)=rrFixedJet (42704:Sample) 17682 4 h.val (masterMon j).1 (masterMon j).2:=by
 rw [rrFixedComputable_eq _ _ _ _ _ _ (by omega)]
 exact actual_mod_sample h j
#print axioms actual_mod_sample
#print axioms actual_mod_jet
end RR1296D4B2MasterModGroup4
