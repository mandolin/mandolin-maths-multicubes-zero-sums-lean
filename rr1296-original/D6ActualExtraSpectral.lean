import D6ActualExtraSources
set_option linter.all false
namespace D6ActualJbase
variable {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
def omitOne (f : I → S) (i : I) : S := ∏ k ∈ Finset.univ.erase i, f k
def omit2 (f : I → S) (i j : I) : S := ∏ k ∈ (Finset.univ.erase i).erase j, f k
def allFactors (f : I → S) : S := ∏ k, f k
theorem offdiag (f : I → S) (i j : I) (h : i ≠ j) :
    omitOne f i * omitOne f j = allFactors f * omit2 f i j := by
  have p : omit2 f i j*f j=omitOne f i := Finset.prod_erase_mul _ f (by simp [Ne.symm h])
  have q : omitOne f j*f j=allFactors f := Finset.prod_erase_mul _ f (by simp)
  calc
    _ = omit2 f i j * (omitOne f j*f j) := by rw [←p]; ring
    _ = _ := by rw [q]; ring
def spectralWeighted (f w : I→S) : S := ∑ i, w i * omitOne f i
def spectralWitness (f a b c d : I→S) : S :=
  ∑ i, ∑ j, if i=j then 0 else (a i*b j-c i*d j)*omit2 f i j
theorem spectral_exact (f a b c d : I→S) (diag : ∀ i, a i*b i=c i*d i) :
    spectralWeighted f a * spectralWeighted f b - spectralWeighted f c * spectralWeighted f d =
    allFactors f * spectralWitness f a b c d := by
  unfold spectralWeighted spectralWitness
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,mul_zero]
    linear_combination (omitOne f i)^2 * diag i
  · rw [if_neg h]
    have e := offdiag f i j h
    linear_combination (a i*b j-c i*d j)*e
theorem two_extra_exact (f w t : I→S) :
    let v := fun i=>w i*t i
    let v2 := fun i=>w i*t i^2
    let v3 := fun i=>w i*t i^3
    (spectralWeighted f v^2-spectralWeighted f w*spectralWeighted f v2=
      allFactors f*spectralWitness f v v w v2) ∧
    (spectralWeighted f v*spectralWeighted f v2-spectralWeighted f w*spectralWeighted f v3=
      allFactors f*spectralWitness f v v2 w v3) := by
  dsimp only
  rw [pow_two]
  exact ⟨spectral_exact _ _ _ _ _ (by intro; ring),spectral_exact _ _ _ _ _ (by intro; ring)⟩
#print axioms offdiag
#print axioms two_extra_exact
end D6ActualJbase


