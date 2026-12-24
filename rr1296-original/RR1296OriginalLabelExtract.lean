import RR1296PortableProjectionCore
namespace RR1296OriginalLabelExtract
open RR1296Portable
open RR1296PortableCoreBridge
set_option maxRecDepth 10000

-- Literal source forms adapted only by replacing Mathlib's finite sum / vector
-- notation with the corresponding four explicit terms / list index.
abbrev RRLabel := (Fin 4 → Fin 2) × (Fin 4 → Fin 3)
def labelAt (m : Fin 16) (t : Fin 81) : RRLabel :=
  (fun j => ⟨m.val / 2^j.val % 2, by omega⟩,
   fun j => ⟨t.val / 3^j.val % 3, by omega⟩)
def labelLinear (k : Fin 1296) : RRLabel :=
  labelAt ⟨k.val/81, by have h := k.isLt; omega⟩ ⟨k.val%81, by omega⟩
def binaryCode (a:Fin 4→Fin 2) : Nat :=
  (a 0).val+2*(a 1).val+4*(a 2).val+8*(a 3).val
def tritCode (a:Fin 4→Fin 3) : Nat :=
  (a 0).val+3*(a 1).val+9*(a 2).val+27*(a 3).val

def rrWeight (b:RRLabel) : Nat :=
  3*(b.1 0).val+3*(b.1 1).val+6*(b.1 2).val+6*(b.1 3).val+
  (b.2 0).val+2*(b.2 1).val+4*(b.2 2).val+4*(b.2 3).val
def rrH (b:RRLabel) : Nat := (11+rrWeight b)/3
def rrN (b:RRLabel) : Nat := 6+(11+rrWeight b)/3
def rrL (b:RRLabel) : Nat := 3*rrH b-9-rrWeight b
def rrFixedSteps (g:Fin 9) : Nat :=
  ([3,3,6,6,1,2,4,4,1] : List Nat)[g.val]?.getD 0

def rrSelectedRows (b:RRLabel) (g:Fin 9) : Nat :=
  if h:g.val<4 then rrFixedSteps g*(b.1 ⟨g.val,h⟩).val
  else if h:g.val<8 then rrFixedSteps g*(b.2 ⟨g.val-4,by omega⟩).val
  else rrL b

def fixedDescriptors (b:RRLabel) : List (Nat×Nat) :=
  (List.finRange 9).flatMap fun g => (List.range (rrSelectedRows b g)).map fun h => (g.val,h)
def nfixSource (b:RRLabel) : Nat := (fixedDescriptors b).length
def rrColumnCount (n:Nat) : Nat := 3*n-3
def rrMonomials (n:Nat) : List (Nat×Nat) :=
  (List.range 3).flatMap fun b => (List.range (n-2*b+1)).map fun a => (a,b)
def fdesc (b:RRLabel) (r:Fin (nfixSource b)) : Nat×Nat :=
  (fixedDescriptors b).getD r.val (0,0)
def pickedMonomial (b:RRLabel) (c:Fin (rrColumnCount (rrN b))) : Nat×Nat :=
  (rrMonomials (rrN b)).getD c.val (0,0)
def adjustedSource (b:RRLabel) (g:Fin 9) (c:Fin (rrColumnCount (rrN b))) : Nat×Nat :=
  let m := pickedMonomial b c
  (if g.val=1 then m.1+23-rrN b else m.1,m.2)
def rawFastIndex (b:RRLabel) (g:Fin 9) (c:Fin (rrColumnCount (rrN b))) : Nat :=
  (rrMonomials 23).idxOf (adjustedSource b g c)

theorem flag_eq (k:Fin 1296) (j:Fin 4) : flag k.val j.val=((labelLinear k).1 j).val := rfl
theorem trit_eq (k:Fin 1296) (j:Fin 4) : trit k.val j.val=((labelLinear k).2 j).val := rfl
theorem weight_eq (k:Fin 1296) : weight k.val=rrWeight (labelLinear k) := rfl
theorem h_eq (k:Fin 1296) : tagH k.val=rrH (labelLinear k) := rfl
theorem n_eq (k:Fin 1296) : tagN k.val=rrN (labelLinear k) := rfl
theorem l_eq (k:Fin 1296) : tagL k.val=rrL (labelLinear k) := rfl

theorem selected_eq (k:Fin 1296) (g:Fin 9) :
    selectedRows k.val g.val=rrSelectedRows (labelLinear k) g := by
  by_cases h : g.val < 4
  · simp [selectedRows, rrSelectedRows, rrFixedSteps, h, flag, labelLinear, labelAt]
  · by_cases h2 : g.val < 8
    · simp [selectedRows, rrSelectedRows, rrFixedSteps, h, h2, trit, labelLinear, labelAt]
    · simp [selectedRows, rrSelectedRows, rrFixedSteps, h, h2, l_eq]

theorem descriptors_eq (k:Fin 1296) :
    descriptors k.val=fixedDescriptors (labelLinear k) := by
  unfold descriptors fixedDescriptors
  rw [range9_finRange,List.flatMap_map]
  have H : (fun g:Fin 9 => (List.range (selectedRows k.val g.val)).map (fun h => (g.val,h))) =
      (fun g:Fin 9 => (List.range (rrSelectedRows (labelLinear k) g)).map (fun h => (g.val,h))) := by
    funext g
    rw [selected_eq]
  rw [H]

theorem nfix_eq (k:Fin 1296) : nfix k.val=nfixSource (labelLinear k) := by
  unfold nfix nfixSource
  rw [descriptors_eq]

theorem width_eq (k:Fin 1296) : rankWidth k.val=rrColumnCount (rrN (labelLinear k)) := rfl

theorem descriptor_read (k:Fin 1296) (r:Fin (nfixSource (labelLinear k))) :
    desc k.val r.val=fdesc (labelLinear k) r := by
  unfold desc fdesc
  rw [descriptors_eq]
  rfl

theorem monomials_eq (n:Nat) : monomials n=rrMonomials n := rfl

theorem adjusted_eq (k:Fin 1296) (g:Fin 9) (c:Fin (rrColumnCount (rrN (labelLinear k)))) :
    adjustedMonomial k.val g.val c.val=adjustedSource (labelLinear k) g c := rfl

theorem index_eq (k:Fin 1296) (g:Fin 9) (c:Fin (rrColumnCount (rrN (labelLinear k)))) :
    masterIndex k.val g.val c.val=rawFastIndex (labelLinear k) g c := rfl

#print axioms flag_eq
#print axioms trit_eq
#print axioms weight_eq
#print axioms h_eq
#print axioms n_eq
#print axioms l_eq
#print axioms selected_eq
#print axioms descriptors_eq
#print axioms nfix_eq
#print axioms width_eq
#print axioms descriptor_read
#print axioms monomials_eq
#print axioms adjusted_eq
#print axioms index_eq
end RR1296OriginalLabelExtract
