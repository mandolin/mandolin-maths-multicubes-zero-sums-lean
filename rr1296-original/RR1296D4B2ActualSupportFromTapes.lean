import RR1296D4B2ActualSupportCoprimePhysical
import D6CleanUniversalStart
namespace RR1296D4B2ActualSupportFromTapes
open Polynomial D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV D6PhysicalActualELiteral D6PhysicalMovingInputs AtlasD6UniversalStart RR1296D4B2ActualSupportCoprimePhysical
set_option maxHeartbeats 1500000
lemma support_from_tapes (q n k h:ℕ)[Fact q.Prime](D:Fin k→PT)(H:Fin h→PT)
 (hm:(pol (Int.castRingHom (ZMod q)) (fun _=>1) D).Monic)(hd:(pol (Int.castRingHom (ZMod q)) (fun _=>1) D).natDegree=n+1)
 (hh:n+1≤h)(hc:IsCoprime (pol (Int.castRingHom (ZMod q)) (fun _=>1) H) (pol (Int.castRingHom (ZMod q)) (fun _=>1) D)):
 (((actualSupportD (fun _=>1) n (padded (List.ofFn D)) (List.ofFn H)).1.num:ℤ):ZMod q)≠0:=by
 let φ:=Int.castRingHom (ZMod q)
 let d:Fin 364→ℤ:=fun _=>1
 let DP:=pol φ d D
 let HP:=pol φ d H
 have Hre:DP=pref DP.coeff (n+1)+X^(n+1):=monic_rejoin DP _ hm hd
 have Hpad:∀k,value φ d (padded (List.ofFn D) k)=DP.coeff k:=value_padded_polyOf φ d D
 have Hpref:pref (value φ d ∘ padded (List.ofFn H)) (n+1+((List.ofFn H).length-(n+1)))=HP:=by
  have H:=D6ActualMovingTwo.pref_tape φ d H (n+1+((List.ofFn H).length-(n+1))) (by simpa using (show h≤n+1+(h-(n+1)) by omega))
  exact H
 exact physical_coprime_support_unit q n DP HP hm hd Hre hc _ _ Hpad Hpref
lemma four_support_coprime_units (s:Start ℤ)(q:ℕ)[Fact q.Prime]
 (hm:∀j,(pol (Int.castRingHom (ZMod q)) (fun _=>1) (dX s (fun _=>1) j)).Monic)
 (hd:∀j,(pol (Int.castRingHom (ZMod q)) (fun _=>1) (dX s (fun _=>1) j)).natDegree=D6ActualVmat.width j)
 (hc0:IsCoprime (pol (Int.castRingHom (ZMod q)) (fun _=>1) (h0 s (fun _=>1))) (pol (Int.castRingHom (ZMod q)) (fun _=>1) (dX s (fun _=>1) 0)))
 (hc1:IsCoprime (pol (Int.castRingHom (ZMod q)) (fun _=>1) (h1 s (fun _=>1))) (pol (Int.castRingHom (ZMod q)) (fun _=>1) (dX s (fun _=>1) 1)))
 (hc2:IsCoprime (pol (Int.castRingHom (ZMod q)) (fun _=>1) (h2 s (fun _=>1))) (pol (Int.castRingHom (ZMod q)) (fun _=>1) (dX s (fun _=>1) 2)))
 (hc3:IsCoprime (pol (Int.castRingHom (ZMod q)) (fun _=>1) (h3 s (fun _=>1))) (pol (Int.castRingHom (ZMod q)) (fun _=>1) (dX s (fun _=>1) 3))):
 ∀j:Fin 4,((sup s j (fun _=>1)).num:ZMod q)≠0:=by
 intro j;fin_cases j
 · exact support_from_tapes q 2 _ _ _ _ (hm 0) (hd 0) (by decide) hc0
 · exact support_from_tapes q 2 _ _ _ _ (hm 1) (hd 1) (by decide) hc1
 · exact support_from_tapes q 5 _ _ _ _ (hm 2) (hd 2) (by decide) hc2
 · exact support_from_tapes q 5 _ _ _ _ (hm 3) (hd 3) (by decide) hc3
#print axioms four_support_coprime_units
end RR1296D4B2ActualSupportFromTapes

