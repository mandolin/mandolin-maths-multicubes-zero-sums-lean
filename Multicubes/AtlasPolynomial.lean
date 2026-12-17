import Multicubes.AtlasRecovery
namespace Multicubes

structure RingAtlas (R : Type*) where
  modulus : R
  h : R
  s : R
  z : R
  q : R

namespace RingAtlas
variable {R : Type*} [CommRing R]

def defect (a : RingAtlas R) : R :=
  4*a.z^3-a.s^6+a.h^6-a.modulus*a.q

def mixedQuot (m n H G : R) : R :=
  6*m^4*H^5*G + 15*m^3*n*H^4*G^2 +
  20*m^2*n^2*H^3*G^3 + 15*m*n^3*H^2*G^4 +
  6*n^4*H*G^5

def join (a b : RingAtlas R) : RingAtlas R :=
  let n := a.modulus
  let m := b.modulus
  ⟨n*m, m*a.h+n*b.h, m*a.s+n*b.s, m^2*a.z+n^2*b.z,
   m^5*a.q+n^5*b.q+12*m^3*n*a.z^2*b.z+12*m*n^3*a.z*b.z^2
    -mixedQuot m n a.s b.s+mixedQuot m n a.h b.h⟩

theorem join_defect (a b : RingAtlas R) :
    (a.join b).defect = b.modulus^6*a.defect+a.modulus^6*b.defect := by
  simp only [join, defect, mixedQuot]
  ring

theorem join_valid (a b : RingAtlas R) (ha : a.defect = 0)
    (hb : b.defect = 0) : (a.join b).defect = 0 := by
  rw [join_defect, ha, hb]
  ring

def unit : RingAtlas R := ⟨1,0,0,0,0⟩

theorem unit_valid : (unit : RingAtlas R).defect = 0 := by
  simp [unit, defect]

theorem fold_valid (xs : List (RingAtlas R)) (a : RingAtlas R)
    (ha : a.defect = 0) (hx : ∀ b ∈ xs, b.defect = 0) :
    (xs.foldl join a).defect = 0 := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    apply ih (a.join b)
    · exact join_valid a b ha (hx b (by simp))
    · intro c hc
      exact hx c (by simp [hc])

end RingAtlas
end Multicubes
