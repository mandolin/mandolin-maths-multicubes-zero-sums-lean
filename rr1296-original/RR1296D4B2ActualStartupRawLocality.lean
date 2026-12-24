import RR1296D4B2ActualEarlyRawLocality
import D6CleanUniversalStart
namespace RR1296D4B2ActualStartupRawLocality
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualProjective D6PhysicalH0Exact AtlasD6UniversalStart AtlasD6ActualLowerBank RR1296D4B2ActualEarlyRawLocality
set_option maxHeartbeats 2000000
lemma raw137_agree (raw w:Fin 364→ℤ)(h:∀k,k.val<175→w k=raw k):raw137Of364 w=raw137Of364 raw:=by
 funext k;unfold raw137Of364;apply h;simp;omega
lemma cofactorPts_agree (raw w:Fin 364→ℤ)(c:CofInputScalars ℤ)(h:∀k,k.val<175→w k=raw k):
 raw364CofactorPoints w c=raw364CofactorPoints raw c:=by unfold raw364CofactorPoints;rw [raw137_agree raw w h]
lemma startup_ui_agree175 (d raw w:Fin 364→ℤ)(q b bU bI:ℤ)(h:∀k,k.val<175→w k=raw k):
 actual_u_from_lower d w q b bU=actual_u_from_lower d raw q b bU ∧ actual_i_from_lower d w q b bI=actual_i_from_lower d raw q b bI:=by
 simp [actual_u_from_lower,actual_i_from_lower,fixedCenterU,fixedCenterI,fixedLead137,h 137 (by decide),h 138 (by decide),h 139 (by decide),h 140 (by decide),h 141 (by decide),h 142 (by decide)]
lemma early_bank_agree (base raw w:Fin 364→ℤ)(q:ℤ)(z:Fin 4→ℤ)(h:∀k,k.val<175→w k=raw k):early base w q z=early base raw q z:=by
 funext k
 simp [early,h 143 (by decide),h 144 (by decide),h 145 (by decide),h 146 (by decide),h 149 (by decide),h 150 (by decide),h 151 (by decide),h 152 (by decide),h 155 (by decide),h 156 (by decide),h 157 (by decide),h 158 (by decide),h 161 (by decide),h 162 (by decide),h 163 (by decide),h 164 (by decide)]
lemma pn_raw_agree (d raw w:Fin 364→ℤ)(q x:ℤ)(j:Fin 4)(isy:Bool)(h:∀k,k.val<175→w k=raw k):pn d w q x j isy=pn d raw q x j isy:=by
 unfold pn
 rw [h (cRead j) (by unfold cRead;simp;omega),h (iRead j) (by unfold iRead;simp;omega),h (if isy then ryRead j else rxRead j) (by cases isy <;> simp [ryRead,rxRead] <;> omega)]
lemma a171_raw_agree (d raw w:Fin 364→ℤ)(q y:ℤ)(h:∀k,k.val<175→w k=raw k):a171 d w q y=a171 d raw q y:=by
 unfold a171;rw [h 171 (by decide),h 172 (by decide),pn_raw_agree d raw w q y 3 true h]
lemma lower_bank_agree (base raw w:Fin 364→ℤ)(q:ℤ)(x y z:Fin 4→ℤ)(h:∀k,k.val<175→w k=raw k):lower base w q x y z=lower base raw q x y z:=by
 funext k
 unfold lower
 rw [early_bank_agree base raw w q z h]
 dsimp only
 rw [pn_raw_agree _ raw w q _ _ _ h,pn_raw_agree _ raw w q _ _ _ h,a171_raw_agree _ raw w q _ h]
 simp [h 167 (by decide),h 168 (by decide),h 169 (by decide),h 170 (by decide),h 171 (by decide),h 173 (by decide),h 174 (by decide)]
lemma dbank_agree207 (s:Start ℤ)(w base:Fin 364→ℤ)(h:∀k,k.val<207→w k=s.raw k):
 dbank {s with raw:=w} base=dbank s base:=by
 have h0:∀k:Fin 364,k.val<175→w k=s.raw k:=fun k hk=>h k (by omega)
 unfold dbank
 dsimp only
 have H1:b137 {s with raw:=w} base=b137 s base:=by funext k;simp [b137,h 137 (by decide),h 138 (by decide),h 139 (by decide),h 140 (by decide)]
 rw [H1]
 have H2:b181 {s with raw:=w} (b137 s base)=b181 s (b137 s base):=by funext k;simp [b181,h 181 (by decide),h 182 (by decide)]
 rw [H2,lower_bank_agree _ s.raw w _ _ _ _ h0]
#print axioms cofactorPts_agree
#print axioms dbank_agree207
end RR1296D4B2ActualStartupRawLocality

