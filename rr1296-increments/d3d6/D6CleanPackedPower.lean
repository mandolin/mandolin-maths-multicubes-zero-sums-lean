import D6CleanPackedRead
namespace AtlasD6PackedPower
open AtlasD6TowerRecursion AtlasD6PackedRead AtlasD6NeutralNorm AtlasD6PhysicalTapeEncoded AtlasSixBridge AtlasRaw137 D6ActualJbase D6Tag1DnormActual AtlasD6CubicFirst
lemma unit_encoded : (fun i:Fin 16=>enc ((AtlasXorPower.unitTape:Fin 16→Fin 6→ℚ) i))=unity 4 := by
 funext i
 unfold AtlasXorPower.unitTape unity
 by_cases h:i=0
 · subst i; simp only [Fin.isValue,if_true]; change enc (AtlasSix.one6:Fin 6→ℚ)=1; exact enc_one
 · have h' : i.val≠0 := by intro e; apply h; exact Fin.ext e
   simp [h,h',enc_zero]
noncomputable def packedRead (raw:Fin 137→ℤ)(X:Fin 16→Fin 6→ℚ) :=
 (packFour (normInputs raw).2.1 fBase).read (fun i=>enc (X i))
variable {B:Type*}[CommRing B]
theorem read_power (raw:Fin 137→ℤ)(X:Fin 16→Fin 6→ℚ)(n:Nat)(f:AtlasSixBridge.W→+*B)
 (h:TapeHom (normInputs raw).2.1 4 f)(hu:h.read (unity 4)=1):
 h.read (fun i=>enc (AtlasXorPower.powerTape AtlasSix.mul (srcDs raw (exactStart raw).r) X n i)) =
 (h.read (fun i=>enc (X i)))^n := by
 induction n with
 | zero =>
   rw [AtlasXorPower.powerTape,pow_zero]
   exact (congrArg h.read unit_encoded).trans hu
 | succ n ih =>
   rw [AtlasXorPower.powerTape]
   have H:=congrArg h.read (encode_dmul raw (AtlasXorPower.powerTape AtlasSix.mul (srcDs raw (exactStart raw).r) X n) X)
   exact H.trans ((h.read_mul _ _).trans ((congrArg (fun z=>z*h.read (fun i=>enc (X i))) ih).trans (pow_succ _ _).symm))
noncomputable def packed_power (raw:Fin 137→ℤ)(X:Fin 16→Fin 6→ℚ)(n:Nat) :=
 read_power raw X n _ (packFour (normInputs raw).2.1 fBase) (unit_four (normInputs raw).2.1 fBase)
#print axioms unit_encoded
#print axioms read_power
#print axioms packed_power
end AtlasD6PackedPower
