import RR1296OriginalLabelExtract
import RR1296OriginalArrayBridge
namespace RR1296OriginalLabelInverse
open RR1296OriginalLabelExtract RR1296OriginalArrayBridge RR1296PortableCodec
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

theorem binaryCode_bound (a:Fin 4→Fin 2) : binaryCode a < 16 := by
  have h0 := (a 0).isLt
  have h1 := (a 1).isLt
  have h2 := (a 2).isLt
  have h3 := (a 3).isLt
  unfold binaryCode
  omega

theorem tritCode_bound (a:Fin 4→Fin 3) : tritCode a < 81 := by
  have h0 := (a 0).isLt
  have h1 := (a 1).isLt
  have h2 := (a 2).isLt
  have h3 := (a 3).isLt
  unfold tritCode
  omega

theorem fin4_cases (j:Fin 4) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by
  have h : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases h with h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

theorem binaryCode_digit (a:Fin 4→Fin 2) (j:Fin 4) :
    binaryCode a / 2^j.val % 2 = (a j).val := by
  have h0 := (a 0).isLt
  have h1 := (a 1).isLt
  have h2 := (a 2).isLt
  have h3 := (a 3).isLt
  rcases fin4_cases j with h|h|h|h
  · subst j
    change binaryCode a / 1 % 2 = (a 0).val
    unfold binaryCode
    omega
  · subst j
    change binaryCode a / 2 % 2 = (a 1).val
    unfold binaryCode
    omega
  · subst j
    change binaryCode a / 4 % 2 = (a 2).val
    unfold binaryCode
    omega
  · subst j
    change binaryCode a / 8 % 2 = (a 3).val
    unfold binaryCode
    omega

theorem tritCode_digit (a:Fin 4→Fin 3) (j:Fin 4) :
    tritCode a / 3^j.val % 3 = (a j).val := by
  have h0 := (a 0).isLt
  have h1 := (a 1).isLt
  have h2 := (a 2).isLt
  have h3 := (a 3).isLt
  rcases fin4_cases j with h|h|h|h
  · subst j
    change tritCode a / 1 % 3 = (a 0).val
    unfold tritCode
    omega
  · subst j
    change tritCode a / 3 % 3 = (a 1).val
    unfold tritCode
    omega
  · subst j
    change tritCode a / 9 % 3 = (a 2).val
    unfold tritCode
    omega
  · subst j
    change tritCode a / 27 % 3 = (a 3).val
    unfold tritCode
    omega

def code (b:RRLabel) : Fin 1296 :=
  ⟨81*binaryCode b.1 + tritCode b.2, by
    have h := binaryCode_bound b.1
    have h' := tritCode_bound b.2
    omega⟩

theorem code_m (b:RRLabel) : (code b).val/81=binaryCode b.1 := by
  have h:=tritCode_bound b.2
  change (81*binaryCode b.1+tritCode b.2)/81=_
  omega

theorem code_t (b:RRLabel) : (code b).val%81=tritCode b.2 := by
  have h:=tritCode_bound b.2
  change (81*binaryCode b.1+tritCode b.2)%81=_
  omega

theorem labelLinear_code (b:RRLabel) : labelLinear (code b)=b := by
  apply Prod.ext
  · funext j
    apply Fin.ext
    change (code b).val/81/2^j.val%2=_
    rw [code_m,binaryCode_digit]
  · funext j
    apply Fin.ext
    change (code b).val%81/3^j.val%3=_
    rw [code_t,tritCode_digit]

theorem all_labels (b:RRLabel) : ∃ k:Fin 1296,labelLinear k=b :=
  ⟨code b, labelLinear_code b⟩

theorem source_width (b:RRLabel) :
    RR1296Portable.rankWidth (code b).val=rrColumnCount (rrN b) := by
  rw [width_eq,labelLinear_code]

theorem source_nfix (b:RRLabel) :
    RR1296Portable.nfix (code b).val=nfixSource b := by
  rw [nfix_eq,labelLinear_code]

theorem source_desc (b:RRLabel) (r:Fin (nfixSource b)) :
    RR1296Portable.desc (code b).val r.val=fdesc b r := by
  unfold RR1296Portable.desc fdesc
  rw [descriptors_eq,labelLinear_code]
  rfl

theorem source_index (b:RRLabel) (g:Fin 9) (c:Fin (rrColumnCount (rrN b))) :
    RR1296Portable.masterIndex (code b).val g.val c.val=rawFastIndex b g c := by
  unfold RR1296Portable.masterIndex rawFastIndex RR1296Portable.adjustedMonomial adjustedSource pickedMonomial
  rw [monomials_eq,n_eq,labelLinear_code,monomials_eq]
  rfl

-- Actual label-rank dependent indices use the same Nat values. The old
-- embedded production cCol takes these via finCongr (actual...count).
theorem all_source_matrix (C:ScalarCodec R) (b:RRLabel) (r:Fin (nfixSource b))
    (c:Fin (rrColumnCount (rrN b))) (g:Fin 9) (hg:g.val=(fdesc b r).1) :
    pack C (oldNative C g.val (fdesc b r).2 (rawFastIndex b g c)) =
      RR1296Portable.matrixPack (code b).val r.val c.val := by
  rw [←source_index b g c, hg,←source_desc b r]
  exact packed_matrix_binding C _ _ _

#print axioms binaryCode_bound
#print axioms tritCode_bound
#print axioms fin4_cases
#print axioms binaryCode_digit
#print axioms tritCode_digit
#print axioms code_m
#print axioms code_t
#print axioms labelLinear_code
#print axioms all_labels
#print axioms source_width
#print axioms source_nfix
#print axioms source_desc
#print axioms source_index
#print axioms all_source_matrix
end RR1296OriginalLabelInverse
