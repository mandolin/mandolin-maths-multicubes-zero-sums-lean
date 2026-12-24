import D6SourceCoefficientKaratsubaMask
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasD6RingMap AtlasSixBridge D6Tag1DnormActual D6ActualJbase
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def dsFour (d:Nat→B)(i:Nat):B:=if i<16 then maskPrefix d 4 i else 0
theorem encoded_mulAt_dmul (d:Nat→B)(A C:Fin 16→Fin 6→B)(m:Fin 16):
 mulAt (fun i=>scalar (d i)) 4 (fun j=>enc (A j)) (fun j=>enc (C j)) m=
 enc (AtlasXorPower.dmul AtlasSix.mul (dsFour d) A C m):=by
 unfold mulAt
 have h:AtlasXorPower.dmul AtlasSix.mul (dsFour d) A C m=
  ∑ i:Fin 16,∑ j:Fin 16,if i.val ^^^ j.val=m.val then dsFour d (i.val&&&j.val) • AtlasSix.mul (A i) (C j) else 0:=by
   funext k
   simp only [AtlasXorPower.dmul,Finset.sum_apply]
   apply Finset.sum_congr rfl;intro i _
   apply Finset.sum_congr rfl;intro j _
   split_ifs <;> simp [Pi.smul_apply,smul_eq_mul]
 rw [h,enc_sum]
 apply Finset.sum_congr rfl;intro i _
 rw [enc_sum]
 apply Finset.sum_congr rfl;intro j _
 unfold mulK
 have he:xorMask 4 i j=m ↔ i.val^^^j.val=m.val:=by constructor <;> intro h; exact congrArg Fin.val h;exact Fin.ext h
 by_cases h':i.val^^^j.val=m.val
 · simp only [he,h',if_true]
   rw [enc_smul,enc_mul]
   have ha:i.val&&&j.val<16:=by exact Nat.and_lt_two_pow _ j.isLt
   rw [dsFour,if_pos ha]
   rw [scalar_mask]
   ring
 · simp [he,h',enc_zero]
def karaDmul (d:Nat→B)(A C:Fin 16→Fin 6→B):Fin 16→Fin 6→B:=
 fun m=>decode (karaMul (fun i=>scalar (d i)) 4 (fun j=>enc (A j)) (fun j=>enc (C j)) m)
theorem karaDmul_eq (d:Nat→B)(A C:Fin 16→Fin 6→B):
 karaDmul d A C=AtlasXorPower.dmul AtlasSix.mul (dsFour d) A C:=by
 funext m
 rw [karaDmul,karaMul_eq,encoded_mulAt_dmul,decode_enc]
theorem actualKaratsubaDmul_eq (f:P→+*B)(A C:Fin 16→Fin 6→B):
 karaDmul (deltaAST f) A C=AtlasXorPower.dmul AtlasSix.mul (dsAST f) A C:=by
 rw [karaDmul_eq]
 rfl
def karaPowerTape (d:Nat→B)(K:Fin 16→Fin 6→B):Nat→Fin 16→Fin 6→B
 | 0=>AtlasXorPower.unitTape
 | n+1=>karaDmul d (karaPowerTape d K n) K
theorem karaPowerTape_eq (d:Nat→B)(K:Fin 16→Fin 6→B)(n:Nat):
 karaPowerTape d K n=AtlasXorPower.powerTape AtlasSix.mul (dsFour d) K n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [karaPowerTape,karaDmul_eq,ih,AtlasXorPower.powerTape]
#print axioms encoded_mulAt_dmul
#print axioms actualKaratsubaDmul_eq
#print axioms karaPowerTape_eq
end
end D6RationalStartupAST

