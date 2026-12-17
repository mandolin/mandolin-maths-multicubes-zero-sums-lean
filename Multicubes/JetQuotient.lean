import Multicubes.SevenStageTemplates
namespace Multicubes
variable {R : Type*} [CommRing R]

structure Jet2 (R : Type*) where
  c : R
  l : R
  q : R

def Jet2.value (t : R) (a : Jet2 R) : R :=
  a.c + t*a.l + t^2*a.q

def Jet2.add (a b : Jet2 R) : Jet2 R :=
  ⟨a.c+b.c,a.l+b.l,a.q+b.q⟩

def Jet2.mul (t : R) (a b : Jet2 R) : Jet2 R :=
  ⟨a.c*b.c,a.c*b.l+a.l*b.c,
    a.c*b.q+a.l*b.l+a.q*b.c+t*(a.l*b.q+a.q*b.l)+t^2*a.q*b.q⟩

theorem jet_add_value (t : R) (a b : Jet2 R) :
    (a.add b).value t = a.value t+b.value t := by
  simp only [Jet2.add, Jet2.value]
  ring

theorem jet_mul_value (t : R) (a b : Jet2 R) :
    (a.mul t b).value t = a.value t*b.value t := by
  simp only [Jet2.mul, Jet2.value]
  ring

def Jet2.pow (t : R) (a : Jet2 R) : ℕ → Jet2 R
  | 0 => ⟨1,0,0⟩
  | n+1 => (a.pow t n).mul t a

theorem jet_pow_value (t : R) (a : Jet2 R) (n : ℕ) :
    (a.pow t n).value t = a.value t ^ n := by
  induction n with
  | zero => simp [Jet2.pow, Jet2.value]
  | succ n ih => rw [Jet2.pow, jet_mul_value, ih, pow_succ]

theorem jet_exact_quotient (t : R) (a : Jet2 R)
    (hc : a.c = 0) (hl : a.l = 0) :
    a.value t = t^2*a.q := by
  simp [Jet2.value, hc, hl]

end Multicubes
