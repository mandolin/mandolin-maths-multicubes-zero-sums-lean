import D6CleanActualIntegerNu
namespace RR1296D4B2ActualNuRow
open AtlasD6ActualIntegerNu AtlasD6NuRead AtlasD6NuCombine AtlasSixBridge AtlasEmbed AtlasMaskTensor AtlasRaw137 AtlasIntegralBasis D6Tag1DnormActual D6ActualJbase
open scoped BigOperators
def chi16 (a:TapeInt):ℤ :=∑ j:Fin 16,(w16 j:ℤ)*(a j 0-a j 3)
lemma center_read_exact (a:TapeInt) :
   16*decode (centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (a j)) 0) 0=(chi16 a:ℚ) := by
  change ((16:ℚ) • decode (centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (a j)) 0)) 0=_
  rw [←decode_num16]
  change decode (16*centerEmbed (scalarHom (1/2:ℚ)) 4 (fun j=>intEnc (a j)) 0) 0=_
  rw [centerZero16 scalarHom]
  have he : ∑ j:Fin 16,(w16 j:W)*intEnc (a j)=enc (∑j:Fin 16,(w16 j:ℚ) • old (castVec (a j))) := by
    rw [enc_sum]
    apply Finset.sum_congr rfl;intro j _
    rw [enc_smul]
    change (w16 j:W)*enc (old (castVec (a j)))=scalarHom (w16 j:ℚ)*enc (old (castVec (a j)))
    rw [map_natCast]
  rw [he,AtlasD6RingMap.decode_enc]
  simp [chi16,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,old,AtlasIntegralBasis.k2,castVec]
lemma actual_nu_row (v:Fin 137→ℤ)(X:Fin 16→W)(a:TapeInt)
 (h:mulAt (normInputs (embed v)).2.1 4 (Cphysical v) X=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (a j))) :
    16*AtlasD6PhysicalPairLaw.Nu v X=(chi16 a:ℚ) := by
  unfold AtlasD6PhysicalPairLaw.Nu
  rw [nu_read,h]
  exact center_read_exact a
#print axioms center_read_exact
#print axioms actual_nu_row
end RR1296D4B2ActualNuRow


