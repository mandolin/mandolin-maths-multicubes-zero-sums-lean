import D5AtlasRawFiveCoprime
namespace D5AtlasRawSevenCoprime
open D5AtlasRawFiveCoprime
def seven (d:Fin 5→ℤ)(Delta m:ℤ):Fin 7→ℤ:=fun i=>
  if hi:i.val<5 then d ⟨i.val,hi⟩ else if i.val=5 then Delta else m
def pairwiseOutside7 (S0:Finset ℕ)(v:Fin 7→ℤ):Prop:=
  ∀ p:ℕ,p.Prime→p∉S0→∀ i j:Fin 7,i≠j→¬(p∣(v i).natAbs∧p∣(v j).natAbs)

/-- Upgrade an ACTUAL five-modulus vector after choosing one common
    Delta,m. The finite old-prime list must include every prime of the
    five actual moduli. No pairwise/same-target assertion is hidden. -/
theorem seven_extend (S0 S3:Finset ℕ)(d:Fin 5→ℤ)(Delta m:ℤ)
    (h5:pairwiseOutside S0 d)
    (hInc:∀ p:ℕ,p.Prime→p∉S0→(∃ i:Fin 5,p∣(d i).natAbs)→p∈S3)
    (hOld:∀ p:ℕ,p.Prime→p∉S0→p∈S3→¬p∣Delta.natAbs∧¬p∣m.natAbs)
    (hNew:∀ p:ℕ,p.Prime→p∉S0→p∉S3→¬(p∣Delta.natAbs∧p∣m.natAbs)):
    pairwiseOutside7 S0 (seven d Delta m):=by
  intro p hp hs i j hij H
  by_cases hi:i.val<5
  · by_cases hj:j.val<5
    · have Hne:(⟨i.val,hi⟩:Fin 5)≠⟨j.val,hj⟩:=by
        intro E;apply hij;apply Fin.ext;exact congrArg (fun x:Fin 5=>x.val) E
      exact h5 p hp hs _ _ Hne (by simpa [seven,hi,hj] using H)
    · have Hd:p∣(d ⟨i.val,hi⟩).natAbs:=by simpa [seven,hi] using H.1
      have HO:=hOld p hp hs (hInc p hp hs ⟨_,Hd⟩)
      by_cases hJ:j.val=5
      · exact HO.1 (by simpa [seven,hj,hJ] using H.2)
      · exact HO.2 (by simpa [seven,hj,hJ] using H.2)
  · by_cases hj:j.val<5
    · have Hd:p∣(d ⟨j.val,hj⟩).natAbs:=by simpa [seven,hj] using H.2
      have HO:=hOld p hp hs (hInc p hp hs ⟨_,Hd⟩)
      by_cases hI:i.val=5
      · exact HO.1 (by simpa [seven,hi,hI] using H.1)
      · exact HO.2 (by simpa [seven,hi,hI] using H.1)
    · have Hnew:¬(p∣Delta.natAbs∧p∣m.natAbs):=by
        by_cases h:p∈S3
        · exact fun E=>(hOld p hp hs h).1 E.1
        · exact hNew p hp hs h
      by_cases hI:i.val=5
      · have hJ:j.val≠5:=fun E=>hij (Fin.ext (hI.trans E.symm))
        exact Hnew (by simpa [seven,hi,hj,hI,hJ] using H)
      · have hJ:j.val=5:=by
          by_contra E
          apply hij;apply Fin.ext
          have :=i.isLt;have :=j.isLt;omega
        apply Hnew
        simpa [seven,hi,hj,hI,hJ] using H.symm
#print axioms seven_extend
end D5AtlasRawSevenCoprime


