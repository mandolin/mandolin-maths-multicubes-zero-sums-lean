import D6Tag1DnormXorColumns
import D6Tag1DnormBoundedMask
namespace D6Tag1DnormActual
open scoped BigOperators
variable {S : Type*} [CommRing S]
def devAt (t : Nat→S) (k : Nat) (a : Fin (2^k)→S) : S :=
  ∑ i, a i*maskPrefix t k i.val
def sqAt (δ : Nat→S) (k : Nat) (a : Fin (2^k)→S) : Fin (2^k)→S :=
  xorSlots (andMask k) (xorMask k) (fun i => maskPrefix δ k i.val) a a
def errAt (t δ n : Nat→S) (k : Nat) (a : Fin (2^k)→S) : S :=
  ∑ i, ∑ j, if (andMask k i j).val=0 then 0 else
    a i*a j*(maskErr t δ n k (andMask k i j).val*maskPrefix t k (xorMask k i j).val)
theorem square_at (t δ n : Nat→S) (r : S) (k : Nat) (A : Fin (2^k)→S)
    (hδ : ∀ i, δ i=t i^2+r*n i) :
    devAt t k (sqAt δ k A) = (devAt t k A)^2+r*errAt t δ n k A := by
  unfold devAt sqAt errAt
  have he := xorSlots_actual_square (andMask k) (xorMask k)
    (⟨0, Nat.two_pow_pos k⟩ : Fin (2^k)) (fun i=>maskPrefix δ k i.val) (fun i=>maskPrefix t k i.val)
    (fun i=>maskErr t δ n k i.val) A r (maskErr_zero t δ n k)
    (fun i j=>maskErr_replay t δ n r hδ k (andMask k i j).val)
    (field_taumu t k)
  simpa only [Fin.ext_iff] using he
def normW (δ : Nat→S) (k : Nat) (A B : Fin (2^k)→S) : Fin (2^k)→S :=
  fun i => sqAt δ k A i - δ k*sqAt δ k B i
def normNextH (t δ n : Nat→S) (k : Nat) (A B : Fin (2^k)→S) (H bar : S) : S :=
  hnext (devAt t k A) (devAt t k B) (t k) H bar
    (extra (errAt t δ n k A) (errAt t δ n k B) (δ k) (devAt t k B) (n k))
theorem norm_stage_actual (t δ n : Nat→S) (x bar r H : S) (k : Nat)
    (A B : Fin (2^k)→S) (hδ : ∀ i, δ i=t i^2+r*n i) (hx : x*bar=r)
    (hAB : devAt t k A+devAt t k B*t k=x*H) :
    devAt t k (normW δ k A B)=x*normNextH t δ n k A B H bar := by
  have hW : devAt t k (normW δ k A B) = devAt t k (sqAt δ k A)-δ k*devAt t k (sqAt δ k B) := by
    simp only [devAt,normW,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [hW]
  exact source_step x H bar _ _ _ r _ _ _ _ _ _ hx hAB
    (by simpa only [pow_two] using hδ k)
    (by simpa only [pow_two] using square_at t δ n r k A hδ)
    (by simpa only [pow_two] using square_at t δ n r k B hδ)
#print axioms square_at
#print axioms norm_stage_actual
end D6Tag1DnormActual

