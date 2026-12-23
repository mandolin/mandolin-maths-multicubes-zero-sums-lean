import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Hom.Basic
namespace D5RaySigned
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

abbrev G := Fin 24
def f3 (n : Nat) : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
def f24 (n : Nat) : G := ⟨n%24,Nat.mod_lt _ (by decide)⟩
def perm : Array (Array Nat) := #[#[0,1,2],#[0,2,1],#[1,0,2],#[1,2,0],#[2,0,1],#[2,1,0]]
def mask : Array Nat := #[0,3,5,6]
def pos (g:G) (i:Fin 3) : Fin 3 := f3 ((perm[g.val/4]!)[i.val]!)
def sign (g:G) (i:Fin 3) : Bool := ((mask[g.val%4]! / (2^i.val))%2)==1
def table : Array (Array Nat) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],
  #[1,0,3,2,6,7,4,5,9,8,11,10,14,15,12,13,19,18,17,16,23,22,21,20],
  #[2,3,0,1,5,4,7,6,11,10,9,8,15,14,13,12,17,16,19,18,22,23,20,21],
  #[3,2,1,0,7,6,5,4,10,11,8,9,13,12,15,14,18,19,16,17,21,20,23,22],
  #[4,5,6,7,0,1,2,3,16,17,18,19,20,21,22,23,8,9,10,11,12,13,14,15],
  #[5,4,7,6,2,3,0,1,17,16,19,18,22,23,20,21,11,10,9,8,15,14,13,12],
  #[6,7,4,5,1,0,3,2,19,18,17,16,23,22,21,20,9,8,11,10,14,15,12,13],
  #[7,6,5,4,3,2,1,0,18,19,16,17,21,20,23,22,10,11,8,9,13,12,15,14],
  #[8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,20,21,22,23,16,17,18,19],
  #[9,8,11,10,14,15,12,13,1,0,3,2,6,7,4,5,23,22,21,20,19,18,17,16],
  #[10,11,8,9,13,12,15,14,3,2,1,0,7,6,5,4,21,20,23,22,18,19,16,17],
  #[11,10,9,8,15,14,13,12,2,3,0,1,5,4,7,6,22,23,20,21,17,16,19,18],
  #[12,13,14,15,8,9,10,11,20,21,22,23,16,17,18,19,0,1,2,3,4,5,6,7],
  #[13,12,15,14,10,11,8,9,21,20,23,22,18,19,16,17,3,2,1,0,7,6,5,4],
  #[14,15,12,13,9,8,11,10,23,22,21,20,19,18,17,16,1,0,3,2,6,7,4,5],
  #[15,14,13,12,11,10,9,8,22,23,20,21,17,16,19,18,2,3,0,1,5,4,7,6],
  #[16,17,18,19,20,21,22,23,4,5,6,7,0,1,2,3,12,13,14,15,8,9,10,11],
  #[17,16,19,18,22,23,20,21,5,4,7,6,2,3,0,1,15,14,13,12,11,10,9,8],
  #[18,19,16,17,21,20,23,22,7,6,5,4,3,2,1,0,13,12,15,14,10,11,8,9],
  #[19,18,17,16,23,22,21,20,6,7,4,5,1,0,3,2,14,15,12,13,9,8,11,10],
  #[20,21,22,23,16,17,18,19,12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3],
  #[21,20,23,22,18,19,16,17,13,12,15,14,10,11,8,9,7,6,5,4,3,2,1,0],
  #[22,23,20,21,17,16,19,18,15,14,13,12,11,10,9,8,5,4,7,6,2,3,0,1],
  #[23,22,21,20,19,18,17,16,14,15,12,13,9,8,11,10,6,7,4,5,1,0,3,2]]
def inverse : Array Nat := #[0,1,2,3,4,6,5,7,8,9,11,10,16,19,17,18,12,14,15,13,20,23,22,21]
def mul (g h : G) : G := f24 ((table[g.val]!)[h.val]!)
def inv (g : G) : G := f24 (inverse[g.val]!)
def one : G := 0
def comm (a b : G) : G := mul (mul (mul a b) (inv a)) (inv b)
def conjugate (h g : G) : G := mul (mul h g) (inv h)
def option1 (h g : G) : G := mul g (comm h (conjugate h g))
def option2 (h g : G) : G := mul g (comm h (conjugate (mul h h) g))

/-- Physical group composition: permutation of positions and XOR
    of the signs of the input and its image. -/
theorem physical_position : ∀ g h : G, ∀ i:Fin 3,
    pos (mul g h) i=pos g (pos h i) := by decide
theorem physical_sign : ∀ g h : G, ∀ i:Fin 3,
    sign (mul g h) i=Bool.xor (sign h i) (sign g (pos h i)) := by decide
theorem physical_inverse : ∀ g:G, mul g (inv g)=one ∧ mul (inv g) g=one := by decide
theorem even_sign : ∀ g:G,
    Bool.xor (Bool.xor (sign g 0) (sign g 1)) (sign g 2)=false := by decide

/-- The physical representation distinguishes all 24 table entries. -/
theorem physical_injective : ∀ a b : G,
    (∀ i:Fin 3, pos a i=pos b i ∧ sign a i=sign b i) → a=b := by decide

/-- Every permutation and every even sign vector has an entry.
    This makes the finite table a complete physical signed-permutation
    model, not just a list of some admissible examples. -/
theorem physical_complete :
    ∀ (p : Fin 3 → Fin 3) (s : Fin 3 → Bool),
      (∀ i j : Fin 3, p i=p j → i=j) →
      Bool.xor (Bool.xor (s 0) (s 1)) (s 2)=false →
      ∃ a : G, ∀ i:Fin 3, pos a i=p i ∧ sign a i=s i := by decide

/-- With even total sign, admissibility is equivalent to signs
    positive on fixed points and equal on a transposed pair.
    A 3-cycle already has even sign by even_sign. -/
def admissible (g:G) : Prop :=
  ∀ i:Fin 3,
    (pos g i=i → sign g i=false) ∧
    (pos g (pos g i)=i → pos g i≠i → sign g i=sign g (pos g i))

def threeCycle (h:G) : Prop := ∀ i:Fin 3, pos h i≠i

instance (g:G) : Decidable (admissible g) := by unfold admissible; infer_instance
instance (h:G) : Decidable (threeCycle h) := by unfold threeCycle; infer_instance

/-- Exact 192-pair finite correction. This is stronger than
    classifying H: each correction lies in <h,g> and is one commutator. -/
theorem finite_correction : ∀ h g:G, threeCycle h →
    admissible g ∨ admissible (option1 h g) ∨ admissible (option2 h g) := by decide

/-- The correction does not change an abelian quotient image.
    Closure/inverse hypotheses describe the ambient actual subgroup.
    f is required to multiply and invert only *inside that subgroup*,
    since the ray class matching uses a quotient of Gal(M/E), not a
    quotient necessarily defined on all 24 signed permutations. -/
theorem abelian_ray_fiber {A : Type*} [CommGroup A]
    (H : G → Prop) (f : G → A)
    (hM : ∀ a b, H a → H b → H (mul a b))
    (hI : ∀ a, H a → H (inv a))
    (hfM : ∀ a b, H a → H b → f (mul a b)=f a*f b)
    (hfI : ∀ a, H a → f (inv a)=(f a)⁻¹)
    (h g : G) (hh : H h) (hg : H g) (h3 : threeCycle h) :
    ∃ k:G, H k ∧ admissible k ∧ f k=f g := by
  have hc (a b : G) (ha : H a) (hb : H b) : H (comm a b) :=
    hM _ _ (hM _ _ (hM _ _ ha hb) (hI _ ha)) (hI _ hb)
  have hcF (a b : G) (ha : H a) (hb : H b) : f (comm a b)=1 := by
    unfold comm
    rw [hfM _ _ (hM _ _ (hM _ _ ha hb) (hI _ ha)) (hI _ hb),
      hfM _ _ (hM _ _ ha hb) (hI _ ha), hfM _ _ ha hb, hfI _ ha,hfI _ hb]
    calc
      f a*f b*(f a)⁻¹*(f b)⁻¹ = (f a*(f a)⁻¹)*(f b*(f b)⁻¹) := by ac_rfl
      _ = 1 := by rw [mul_inv_cancel,mul_inv_cancel,mul_one]
  have hgConj (a:G) (ha : H a) : H (conjugate a g) :=
    hM _ _ (hM _ _ ha hg) (hI _ ha)
  have hopt (a:G) (ha:H a) :
      H (mul g (comm h (conjugate a g))) ∧
      f (mul g (comm h (conjugate a g)))=f g := by
    have hb := hgConj a ha
    refine ⟨hM _ _ hg (hc h _ hh hb),?_⟩
    rw [hfM _ _ hg (hc h _ hh hb),hcF h _ hh hb,mul_one]
  rcases finite_correction h g h3 with H0 | H1 | H2
  · exact ⟨g,hg,H0,rfl⟩
  · exact ⟨option1 h g,(hopt h hh).1,H1,(hopt h hh).2⟩
  · exact ⟨option2 h g,(hopt (mul h h) (hM _ _ hh hh)).1,H2,
      (hopt (mul h h) (hM _ _ hh hh)).2⟩

#print axioms physical_injective
#print axioms physical_complete
#print axioms physical_position
#print axioms physical_sign
#print axioms physical_inverse
#print axioms even_sign
#print axioms finite_correction
#print axioms abelian_ray_fiber
end D5RaySigned
namespace D5RayOrbit
open D5RaySigned

def orbitLen (g:G)(i:Fin 3):Nat :=
  if pos g i=i then 1 else if pos g (pos g i)=i then 2 else 3

def iterPos (g:G)(i:Fin 3):Nat→Fin 3
  | 0=>i
  | n+1=>pos g (iterPos g i n)
def iterSign (g:G)(i:Fin 3):Nat→Bool
  | 0=>false
  | n+1=>Bool.xor (iterSign g i n) (sign g (iterPos g i n))

/-- The finite table correction is exactly a return without a sign
    flip on each ordinary root orbit. -/
theorem orbit_return : ∀g:G,∀i:Fin 3,iterPos g i (orbitLen g i)=i := by decide
theorem admissible_no_flip : ∀g:G,admissible g↔∀i:Fin 3,iterSign g i (orbitLen g i)=false := by decide

variable {K:Type*} [Field K]
def signedValue (b:Fin 3→K)(i:Fin 3)(s:Bool):K := if s then -b i else b i
def iterHom (σ:K→+*K):Nat→K→+*K
  | 0=>RingHom.id K
  | n+1=>σ.comp (iterHom σ n)

theorem iter_signed_action (σ:K→+*K)(b:Fin 3→K)(g:G)
    (h:∀i,σ (b i)=signedValue b (pos g i) (sign g i))
    (i:Fin 3)(n:Nat) :
    iterHom σ n (b i)=signedValue b (iterPos g i n) (iterSign g i n) := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    simp only [iterHom,RingHom.comp_apply,ih,iterPos,iterSign]
    cases hs:iterSign g i n <;> cases ht:sign g (iterPos g i n) <;>
      simp [signedValue,hs,ht,h,map_neg]

theorem admissible_fixed_root (σ:K→+*K)(b:Fin 3→K)(g:G)
    (hg:admissible g)
    (h:∀i,σ (b i)=signedValue b (pos g i) (sign g i))
    (i:Fin 3) :
    iterHom σ (orbitLen g i) (b i)=b i := by
  rw [iter_signed_action σ b g h,orbit_return g i,(admissible_no_flip g).mp hg i]
  rfl

/-- Concrete field-theoretic payload: a root square lifts without
    enlarging its Frobenius orbit if the signed permutation is admissible.
    The choice of a Frobenius element via Chebotarev and the identification
    of its fixed field are independent number-theoretic premises. -/
theorem admissible_square_same_orbit (σ:K→+*K)(a b:Fin 3→K)(g:G)
    (hg:admissible g)
    (hb:∀i,(b i)^2=a i)
    (h:∀i,σ (b i)=signedValue b (pos g i) (sign g i))
    (i:Fin 3) :
    ∃x:K,x^2=a i ∧ iterHom σ (orbitLen g i) x=x :=
  ⟨b i,hb i,admissible_fixed_root σ b g hg h i⟩

#print axioms orbit_return
#print axioms admissible_no_flip
#print axioms iter_signed_action
#print axioms admissible_fixed_root
#print axioms admissible_square_same_orbit
end D5RayOrbit
