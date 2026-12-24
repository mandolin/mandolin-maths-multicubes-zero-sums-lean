import RR1296PortableCoreBridge
namespace RR1296PortableCodec
open RR1296Portable
universe u

-- Algebraic representation interface: the real old ZMod instantiation must
-- prove each field from its actual definitions and named Mathlib laws.
structure ScalarCodec (R:Type u) where
  enc : R→Int
  dec : Int→R
  zero : R
  one : R
  encDec : ∀ a:Int,enc (dec a)=a%100049
  decEnc : ∀ a:R,dec (enc a)=a
  encZero : enc zero=0
  encOne : enc one=1

variable {R:Type u} (C:ScalarCodec R)

theorem enc_inj {a b:R}(h:C.enc a=C.enc b) : a=b := by
  simpa only [C.decEnc] using congrArg C.dec h

theorem enc_eq_iff (a b:R) : C.enc a=C.enc b ↔ a=b :=
  ⟨enc_inj C,fun h=>congrArg C.enc h⟩

theorem enc_canonical (a:R) : C.enc a%100049=C.enc a := by
  have H:=C.encDec (C.enc a)
  rw [C.decEnc] at H
  exact H.symm

theorem dec_eq_iff (a b:Int) : C.dec a=C.dec b ↔ a%100049=b%100049 := by
  constructor
  · intro h
    simpa only [C.encDec] using congrArg C.enc h
  · intro h
    apply enc_inj C
    simpa only [C.encDec] using h

theorem enc_zero_iff (a:R) : C.enc a=0 ↔ a=C.zero := by
  rw [←C.encZero,enc_eq_iff]

theorem enc_one_iff (a:R) : C.enc a=1 ↔ a=C.one := by
  rw [←C.encOne,enc_eq_iff]

structure Six (R:Type u) where
  p : R
  m : R
  x : R
  y : R
  z : R
  w : R
  deriving Inhabited

def pack (a:Six R) : Pack := ⟨C.enc a.p,C.enc a.m,C.enc a.x,C.enc a.y,C.enc a.z,C.enc a.w⟩
def unpack (a:Pack) : Six R := ⟨C.dec a.p,C.dec a.m,C.dec a.x,C.dec a.y,C.dec a.z,C.dec a.w⟩
def zeroSix : Six R := ⟨C.zero,C.zero,C.zero,C.zero,C.zero,C.zero⟩
def oneSix : Six R := ⟨C.one,C.one,C.one,C.zero,C.one,C.zero⟩
def unitsSix [DecidableEq R] (a:Six R) : Bool :=
  decide (a.p≠C.zero ∧ (a.x≠C.zero∨a.y≠C.zero) ∧
    a.m≠C.zero ∧ (a.z≠C.zero∨a.w≠C.zero))

theorem pack_unpack (a:Pack) : pack C (unpack C a)=residue a := by
  cases a
  simp [pack,unpack,residue,C.encDec]

theorem unpack_pack (a:Six R) : unpack C (pack C a)=a := by
  cases a
  simp [pack,unpack,C.decEnc]

theorem pack_inj {a b:Six R}(h:pack C a=pack C b) : a=b := by
  simpa only [unpack_pack] using congrArg (unpack C) h

theorem pack_eq_iff (a b:Six R) : pack C a=pack C b ↔ a=b :=
  ⟨pack_inj C,fun h=>congrArg (pack C) h⟩

theorem unpack_eq_iff (a b:Pack) : unpack C a=unpack C b ↔ residue a=residue b := by
  constructor
  · intro h
    simpa only [pack_unpack] using congrArg (pack C) h
  · intro h
    apply pack_inj C
    simpa only [pack_unpack] using h

theorem pack_canonical (a:Six R) : residue (pack C a)=pack C a := by
  have H:=pack_unpack C (pack C a)
  rw [unpack_pack] at H
  exact H.symm

theorem pack_zero : pack C (zeroSix C)=zeroP := by simp [pack,zeroSix,zeroP,C.encZero]
theorem pack_one : pack C (oneSix C)=oneP := by simp [pack,oneSix,oneP,C.encZero,C.encOne]
theorem pack_zero_iff (a:Six R) : pack C a=zeroP ↔ a=zeroSix C := by
  rw [←pack_zero C,pack_eq_iff]
theorem pack_one_iff (a:Six R) : pack C a=oneP ↔ a=oneSix C := by
  rw [←pack_one C,pack_eq_iff]
theorem pack_plus_zero (a:Six R) : (pack C a).p=0 ↔ a.p=C.zero := by
  exact enc_zero_iff C a.p

theorem pack_units [DecidableEq R] (a:Six R) : allUnits (pack C a)=unitsSix C a := by
  simp [allUnits,pack,unitsSix,enc_zero_iff]

-- A native mathematical representation of the exact same signed residue domain.
-- This is NOT an assertion that the old Mathlib ZMod module has been imported.
def Canonical := {a:Int // 0≤a ∧ a<100049}
def canonicalDec (a:Int) : Canonical :=
  ⟨a%100049,Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
def canonicalZero : Canonical := ⟨0,by decide⟩
def canonicalOne : Canonical := ⟨1,by decide⟩
def canonicalCodec : ScalarCodec Canonical where
  enc := Subtype.val
  dec := canonicalDec
  zero := canonicalZero
  one := canonicalOne
  encDec := by intro a; rfl
  decEnc := by intro a; apply Subtype.ext; exact Int.emod_eq_of_lt a.property.1 a.property.2
  encZero := rfl
  encOne := rfl

theorem canonical_dec_eq_iff (a b:Int) : canonicalDec a=canonicalDec b ↔ a%100049=b%100049 :=
  dec_eq_iff canonicalCodec a b

theorem canonical_unique (a:Canonical) : canonicalDec a.val=a := canonicalCodec.decEnc a

theorem canonical_pack_eq_iff (a b:Pack) :
    unpack canonicalCodec a=unpack canonicalCodec b ↔ residue a=residue b :=
  unpack_eq_iff canonicalCodec a b

#print axioms enc_inj
#print axioms enc_canonical
#print axioms dec_eq_iff
#print axioms enc_zero_iff
#print axioms pack_unpack
#print axioms unpack_pack
#print axioms unpack_eq_iff
#print axioms pack_canonical
#print axioms pack_zero_iff
#print axioms pack_one_iff
#print axioms pack_plus_zero
#print axioms pack_units
#print axioms canonicalCodec
#print axioms canonical_dec_eq_iff
#print axioms canonical_unique
#print axioms canonical_pack_eq_iff
end RR1296PortableCodec