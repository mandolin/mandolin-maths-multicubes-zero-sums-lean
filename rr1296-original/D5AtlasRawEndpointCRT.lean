import D5AtlasRawArbitraryCRT
import D5AtlasRawLineBezout
import Mathlib.Data.Nat.Factors
namespace D5AtlasRawEndpointCRT
open MvPolynomial D5ActualCommonScale D5ActualPadicCRT D5AtlasRawArbitraryCRT
variable {n j k:ℕ}
def good (p:ℕ)(f:Fin j→Fin k→MvPolynomial (Fin n) ℤ)(a:Fin n→ZMod p):Prop:=
  ∀ l:Fin j,∃ i:Fin k,MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) a (f l i)≠0
theorem eval_cast (p:ℕ)(f:MvPolynomial (Fin n) ℤ)(a:Fin n→ℤ):
    MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) (fun i=>(a i:ZMod p)) f=(MvPolynomial.eval a f:ZMod p):=by
  have E:=MvPolynomial.eval₂_comp_left (Int.castRingHom (ZMod p)) (RingHom.id ℤ) a f
  exact E.symm
/-- Actual direction choice for ALL finite lists simultaneously:
    original a is char0 good; every outside-S prime has one common
    finite-field good vector. Only the finitely many primes dividing
    a's actual bad-coordinate product need a repaired second endpoint.
    The same integer h also avoids the stipulated nonzero char0
    direction polynomial and preserves every old p^e box. -/
theorem endpoints (S:Finset ℕ)(hS:∀ p∈S,p.Prime)(e0:ℕ→ℕ)
    (a:Fin n→ℤ)(f:Fin j→Fin k→MvPolynomial (Fin n) ℤ)
    (hA:∀ l:Fin j,∃ i:Fin k,MvPolynomial.eval a (f l i)≠0)
    (hGood:∀ p:ℕ,p.Prime→p∉S→∃ z:Fin n→ZMod p,good p f z)
    (F:MvPolynomial (Fin n) ℚ)(hF:F≠0):
    ∃ h:Fin n→ℤ,
      MvPolynomial.eval (fun i=>(h i:ℚ)) F≠0∧
      (∀ p∈S,∀ i,(h i:ZMod (p^e0 p))=0)∧
      ∀ p:ℕ,p.Prime→p∉S→
        good p f (fun i=>(a i:ZMod p))∨good p f (fun i=>((a i+h i:ℤ):ZMod p)):=by
  classical
  choose w hw using hA
  let R:ℤ:=∏ l:Fin j,MvPolynomial.eval a (f l (w l))
  have hR:R≠0:=Finset.prod_ne_zero_iff.mpr (fun l _=>hw l)
  let T:Finset ℕ:=S∪R.natAbs.primeFactors
  let ps:List PrimePlace:=(T.subtype Nat.Prime).toList
  have hps:ps.Nodup:=Finset.nodup_toList _
  have hmem (p:PrimePlace):p∈ps↔p.val∈T:=by simp [ps]
  have Hchoose:∀ p:PrimePlace,∃ z:Fin n→ZMod p.val,p.val∉S→good p.val f z:=by
    intro p
    by_cases H:p.val∈S
    · exact ⟨fun _=>0,fun hh=>(hh H).elim⟩
    · obtain ⟨z,hz⟩:=hGood p.val p.property H
      exact ⟨z,fun _=>hz⟩
  choose z hz using Hchoose
  let e(p:PrimePlace):ℕ:=if p.val∈S then e0 p.val else 1
  let loc(p:PrimePlace)(i:Fin n):ℤ_[p.val]:=
    if p.val∈S then 0 else ((z p i-(a i:ZMod p.val)).val:ℕ)
  obtain ⟨h,hh,hCRT⟩:=actual_n_CRT_avoid n ps hps e loc F hF
  refine ⟨h,hh,?_,?_⟩
  · intro p hp i
    let pp:PrimePlace:=⟨p,hS p hp⟩
    have H:pp∈ps:=(hmem pp).mpr (Finset.mem_union_left _ hp)
    have E:=hCRT pp H i
    have Ee:e pp=e0 p:=if_pos hp
    rw [Ee] at E
    simpa only [map_intCast,loc,pp,hp,if_true,map_zero] using E
  · intro p hp hs
    letI : NeZero p := ⟨hp.ne_zero⟩
    let pp:PrimePlace:=⟨p,hp⟩
    by_cases H:p∣R.natAbs
    · right
      have Hm:pp∈ps:=(hmem pp).mpr (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,H,Int.natAbs_ne_zero.mpr hR⟩))
      have HE(i:Fin n):((h i:ℤ):ZMod p)=(z pp i-(a i:ZMod p)):=by
        have E:=hCRT pp Hm i
        have Ee:e pp=1:=if_neg hs
        rw [Ee] at E
        have Hn:(((h i:ℤ):ZMod (p^1)))=(((z pp i-(a i:ZMod p)).val:ℕ):ZMod (p^1)):=by
          simpa only [map_intCast,map_natCast,loc,pp,hs,if_false] using E
        let zz:ZMod p:=z pp i-(a i:ZMod p)
        have HnI:((h i:ℤ):ZMod (p^1))=((zz.val:ℤ):ZMod (p^1)):=by simpa only [zz,Int.cast_natCast] using Hn
        have HD:((p^1:ℕ):ℤ)∣(zz.val:ℤ)-h i:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 HnI
        rw [pow_one] at HD
        have C:((h i:ℤ):ZMod p)=((zz.val:ℤ):ZMod p):=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 HD
        rw [Int.cast_natCast,ZMod.natCast_zmod_val] at C
        exact C
      have EA:(fun i=>((a i+h i:ℤ):ZMod p))=z pp:=by
        funext i
        rw [Int.cast_add,HE]
        ring
      rw [EA]
      exact hz pp hs
    · left
      have HR:(R:ZMod p)≠0:=by
        intro E
        apply H
        exact_mod_cast Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp E)
      intro l
      refine ⟨w l,?_⟩
      rw [eval_cast]
      intro E
      apply HR
      change ((∏ l:Fin j,MvPolynomial.eval a (f l (w l)):ℤ):ZMod p)=0
      rw [Int.cast_prod,Finset.prod_eq_zero (Finset.mem_univ l) E]
#print axioms eval_cast
#print axioms endpoints
end D5AtlasRawEndpointCRT

