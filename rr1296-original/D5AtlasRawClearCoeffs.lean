import D5AtlasRawJointSeven
namespace D5AtlasRawClearCoeffs
/-- Canonical common denominator, product of the ACTUAL denominators.
    No extraneous prime factors are introduced. -/
def denProd {k:ℕ}(q:Fin k→ℚ):ℕ:=∏ i,(q i).den
def cleared {k:ℕ}(q:Fin k→ℚ)(i:Fin k):ℤ:=
  (∏ j∈Finset.univ.erase i,((q j).den:ℤ))*(q i).num
theorem denPos {k:ℕ}(q:Fin k→ℚ):0<denProd q:=Finset.prod_pos (fun i _=>(q i).den_pos)
theorem exact_clear {k:ℕ}(q:Fin k→ℚ)(i:Fin k):
    (cleared q i:ℚ)=(denProd q:ℚ)*q i:=by
  classical
  have H:(∏ j∈Finset.univ.erase i,(q j).den)*(q i).den=denProd q:=Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have Eq:(denProd q:ℚ)=((∏ j∈Finset.univ.erase i,(q j).den:ℕ):ℚ)*((q i).den:ℚ):=by exact_mod_cast H.symm
  have Hn:((q i).num:ℚ)/(q i).den=q i:=Rat.num_div_den (q i)
  have hd:((q i).den:ℚ)≠0:=by exact_mod_cast (q i).den_nz
  have E:((q i).num:ℚ)=q i*(q i).den:=(div_eq_iff hd).mp Hn
  unfold cleared
  rw [Int.cast_mul,Int.cast_prod,Eq,E]
  simp only [Int.cast_natCast,Nat.cast_prod]
  ring
theorem den_prime {k:ℕ}(q:Fin k→ℚ)(p:ℕ)(hp:p.Prime)(H:p∣denProd q):
    ∃ i,p∣(q i).den:=by
  classical
  have Hs:∀ s:Finset (Fin k),p∣∏ i∈s,(q i).den→∃ i∈s,p∣(q i).den:=by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      intro H
      rcases hp.dvd_mul.mp H with E|E
      · exact ⟨i,Finset.mem_insert_self _ _,E⟩
      · obtain ⟨j,hj,Hj⟩:=ih E
        exact ⟨j,Finset.mem_insert_of_mem hj,Hj⟩
  obtain ⟨i,_,Hi⟩:=Hs Finset.univ H
  exact ⟨i,Hi⟩
#print axioms denPos
#print axioms exact_clear
#print axioms den_prime
end D5AtlasRawClearCoeffs

