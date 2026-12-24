import RR1296D4B2ActualDpFullNeutral
namespace RR1296D4B2ActualDpFullRawLocality
open D6FormalActualPorts AtlasD6UniversalStart RR1296D4B2ActualSupportSameRaw RR1296D4B2ActualStartupRawLocality
set_option maxHeartbeats 900000
lemma allSupport_agree215 (s:Start ℤ)(w base:Fin 364→ℤ)(h:∀k,k.val<215→w k=s.raw k):allSupport {s with raw:=w} base=allSupport s base:=by
 have HD:=dbank_agree207 s w base (fun k hk=>h k (by omega))
 have HS (j:Fin 4):sup {s with raw:=w} j (dbank s base)=sup s j (dbank s base):=sup_agree175 s w _ (fun k hk=>h k (by omega)) j
 funext i
 unfold allSupport
 rw [HD]
 simp only [HS,h 207 (by decide),h 208 (by decide),h 209 (by decide),h 210 (by decide),h 211 (by decide),h 212 (by decide),h 213 (by decide),h 214 (by decide)]
lemma dpFull_agree215 (s:Start ℤ)(w base:Fin 364→ℤ)(h:∀k,k.val<215→w k=s.raw k):dpFull {s with raw:=w} base=dpFull s base:=by
 unfold dpFull
 rw [allSupport_agree215 s w base h,dbank_agree207 s w _ (fun k hk=>h k (by omega))]
#print axioms dpFull_agree215
end RR1296D4B2ActualDpFullRawLocality
