import RR1296D4B2ActualStartupRawLocality
import D6CleanTag1IntegerAllInputs
namespace RR1296D4B2ActualStartPreservation
open D6FormalActualPorts D6Tag1ActualUpperPorts AtlasD6UniversalStart AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerSession AtlasD6ActualStartupValues AtlasD6ActualCofWitness AtlasD6ActualIntStart
set_option maxHeartbeats 1200000
lemma v137_agree (raw w:Fin 364→ℤ)(h:∀k,k.val<137→w k=raw k):v137 w=v137 raw:=by
 funext k;unfold v137;apply h;simpa using k.isLt
lemma cofactorP_agree137 (raw w:Fin 364→ℤ)(h:∀k,k.val<137→w k=raw k):P w=P raw:=by
 unfold P
 rw [v137_agree raw w h]
 have H:raw137Of364 (rawQ w)=raw137Of364 (rawQ raw):=by
  funext k;unfold raw137Of364 rawQ;rw [h ⟨k.val,by omega⟩ (by simpa using k.isLt)]
 unfold raw364CofactorPoints;rw [H]
lemma Qstart_update_prefix137 (raw w:Fin 364→ℤ)(h:∀k,k.val<137→w k=raw k):Qstart w={Qstart raw with raw:=rawQ w}:=by
 unfold Qstart q
 rw [v137_agree raw w h,cofactorP_agree137 raw w h]
lemma Start_update_prefix137 (s:Start ℤ)(w:Fin 364→ℤ)(hs:mapStart (Int.castRingHom ℚ) s=Qstart s.raw)(h:∀k,k.val<137→w k=s.raw k):
 mapStart (Int.castRingHom ℚ) {s with raw:=w}=Qstart w:=by
 have E:mapStart (Int.castRingHom ℚ) {s with raw:=w}={mapStart (Int.castRingHom ℚ) s with raw:=(Int.castRingHom ℚ)∘w}:=rfl
 rw [E,hs,Qstart_update_prefix137 s.raw w h]
 have H:((Int.castRingHom ℚ)∘w:Fin 364→ℚ)=rawQ w:=by funext k; rfl
 rw [H]
#print axioms Start_update_prefix137
end RR1296D4B2ActualStartPreservation

