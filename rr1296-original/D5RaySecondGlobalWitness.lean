import D5RayFirstGlobalWitness
import D5RayFinalSameTarget
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace D5RaySecondGlobalWitness
open D5RayMove D5RayFirstResidue D5RaySecondResidue D5RaySecondReady D5RayFinalSameTarget

theorem second_map {R S:Type*}[CommRing R][CommRing S](i:R→+*S)(Q:Fin 5→R)(a k:R):
    (fun j=>i (secondW Q a k j))=secondW (fun j=>i (Q j)) (i a) (i k):=by
  funext j
  fin_cases j <;> simp [secondW,map_add,map_sub,map_mul,map_pow]

/-- True second S-ray choices give one residue box per prime on same
    Q, after b=Bk divided framework. Integer representatives use
    exact first digit; no independent higher order target. -/
theorem second_box_actual (Q:Fin 5→ℤ)(p:ℕ)(hp:p.Prime)(h5:5≤p)
    (hQ:letI:Fact p.Prime:=⟨hp⟩
       FirstAt (fun i=>(Q i:ZMod p))):
    letI:Fact p.Prime:=⟨hp⟩
    ∃ a k:ZMod p,∀ a' k':ℤ,
      (a':ZMod p)=a→(k':ZMod p)=k→
      SecondAt (fun i=>((secondW Q a' k' i:ℤ):ZMod p)):=by
  letI:Fact p.Prime:=⟨hp⟩
  have Hcard:4<Fintype.card (ZMod p):=by rw [ZMod.card];omega
  obtain ⟨a,k,H⟩:=second_S_residue (fun i=>(Q i:ZMod p)) hQ Hcard
  refine ⟨a,k,?_⟩
  intro a' k' ha hk
  have E:=second_map (Int.castRingHom (ZMod p)) Q a' k'
  change (fun j=>((secondW Q a' k' j:ℤ):ZMod p))=secondW (fun j=>(Q j:ZMod p)) (a':ZMod p) (k':ZMod p) at E
  rw [E,ha,hk]
  exact H

/-- The same final primitive W, chosen second center, and valid
    inside/outside-S raw residue receipts yield all genuine final
    residue conditions. Since one pair sum is nonzero at all p≥5,
    primitive normalization is only one common unit. -/
theorem second_selected_all (Q W:Fin 5→ℤ)(a k d:ℤ)
    (hW:∀ i,secondW Q a k i=d*W i)
    (hAt:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→SecondAt (fun i=>((secondW Q a k i:ℤ):ZMod p))):
    ∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→SecondAt (fun i=>(W i:ZMod p)):=by
  intro p hp
  letI:Fact p.Prime:=⟨hp⟩
  intro h5
  have H:=hAt p hp h5
  have hCast (i:Fin 5):((secondW Q a k i:ℤ):ZMod p)=(d:ZMod p)*(W i:ZMod p):=by
    have E:=congrArg (Int.castRingHom (ZMod p)) (hW i)
    rw [map_mul] at E
    exact E
  have hd:(d:ZMod p)≠0:=by
    intro E
    have H0 (i:Fin 5):((secondW Q a k i:ℤ):ZMod p)=0:=by rw [hCast,E,zero_mul]
    rcases H with H|H|H
    · apply H.1
      dsimp;rw [H0,H0,zero_add]
    · apply H.2.1
      dsimp;rw [H0,H0,zero_add]
    · apply H.1
      dsimp;rw [H0,H0,zero_add]
  exact second_scale (fun i=>((secondW Q a k i:ℤ):ZMod p)) (fun i=>(W i:ZMod p)) (d:ZMod p) hd hCast H
#print axioms second_map
#print axioms second_box_actual
#print axioms second_selected_all
end D5RaySecondGlobalWitness
