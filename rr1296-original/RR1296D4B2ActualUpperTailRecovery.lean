import RR1296D4B2ActualSourceUpperReverse
namespace RR1296D4B2ActualUpperTailRecovery
open Polynomial GammaActualUpperCRT
lemma exact_q_short_poly (q:ℕ)(P:ℤ[X])(hP:P.natDegree<9)(h0:P.map (Int.castRingHom (ZMod q))=0):∃ T:ℤ[X],T.natDegree<9 ∧ P=C (q:ℤ)*T := by
 classical
 have hd (i:Fin 9):(q:ℤ)∣P.coeff i.val:=by
  apply (CharP.intCast_eq_zero_iff (ZMod q) q _).mp
  have e:=congrArg (fun p:(ZMod q)[X]=>p.coeff i.val) h0
  simpa only [Polynomial.coeff_map,coeff_zero,Int.coe_castRingHom] using e
 choose c hc using hd
 let T:ℤ[X]:=∑ i:Fin 9,monomial i.val (c i)
 have hT:∀i:Fin 9,T.coeff i.val=c i := by
  intro i
  unfold T
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · simp [coeff_monomial]
  · intro j _ hj; have H:j.val≠i.val:=fun e=>hj (Fin.ext e);simp [coeff_monomial,H]
  · simp
 have hT0 (i:Nat)(hi : 9 ≤ i):T.coeff i=0:=by
  unfold T;rw [finsetSum_coeff];apply Finset.sum_eq_zero;intro j _;simp [coeff_monomial,show j.val≠i by omega]
 have ht:T.natDegree<9:=Nat.lt_succ_iff.mpr (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi=>hT0 i (by omega)))
 refine ⟨T,ht,?_⟩
 ext i
 rw [coeff_C_mul]
 by_cases hi:i<9
 · let j:Fin 9:=⟨i,hi⟩
   rw [show i=j.val from rfl,hT j,←hc j]
 · rw [hT0 i (by omega),mul_zero,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
lemma q_short_remainder (q:ℕ)(D P:ℤ[X])(hD:D.Monic)(hD9:D.natDegree=9)
 (h0:(P%ₘ D).map (Int.castRingHom (ZMod q))=0):∃ T:ℤ[X],T.natDegree<9 ∧ P%ₘ D=C (q:ℤ)*T := by
 apply exact_q_short_poly q (P%ₘ D) _ h0
 rw [←hD9]
 exact natDegree_modByMonic_lt P hD (by intro H;rw [H,natDegree_one] at hD9;omega)
lemma actual_upper_tails (q:ℕ)(D Y g a:ℤ[X])(hD:D.Monic)(hD9:D.natDegree=9)
 (hg:((Y-g)%ₘ D).map (Int.castRingHom (ZMod q))=0)(ha:(a%ₘ D).map (Int.castRingHom (ZMod q))=0):
 ∃ Tg Ta:ℤ[X],Tg.natDegree<9 ∧ Ta.natDegree<9 ∧
 g+(Y-g)%ₘ D+C (q:ℤ)*Tg=g ∧ a-a%ₘ D+C (q:ℤ)*Ta=a ∧ a%ₘ D=C (q:ℤ)*Ta := by
 obtain ⟨T,hT,hg'⟩:=q_short_remainder q D (Y-g) hD hD9 hg
 obtain ⟨Ta,haT,ha'⟩:=q_short_remainder q D a hD hD9 ha
 refine ⟨-T,Ta,by simpa using hT,haT,?_,?_,ha'⟩
 · rw [hg'];ring
 · rw [ha'];ring
#print axioms actual_upper_tails
end RR1296D4B2ActualUpperTailRecovery


