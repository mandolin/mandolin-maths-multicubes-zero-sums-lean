import Lean
namespace RR1296D3CRowBoundsCore
abbrev Label := (Fin 4 → Fin 2) × (Fin 4 → Fin 3)

def weight (b:Label):Nat :=
  3*(b.1 0).val+3*(b.1 1).val+6*(b.1 2).val+6*(b.1 3).val+
  (b.2 0).val+2*(b.2 1).val+4*(b.2 2).val+4*(b.2 3).val
def h (b:Label):Nat := (11+weight b)/3
def ell (b:Label):Nat := 3*h b-9-weight b
def step (g:Fin 9):Nat := ([3,3,6,6,1,2,4,4,1]:List Nat).getD g.val 0
def limit (g:Fin 9):Nat := ([3,3,6,6,2,4,8,8,2]:List Nat).getD g.val 0
def active (g:Fin 4):Nat := ([3,3,6,6]:List Nat).getD g.val 0
def selected (b:Label)(g:Fin 9):Nat :=
  if q:g.val<4 then step g*(b.1 ⟨g.val,q⟩).val
  else if q:g.val<8 then step g*(b.2 ⟨g.val-4,by omega⟩).val
  else ell b

theorem ell_scaled (b:Label) : 9+weight b ≤ 3*h b ∧ 3*h b ≤ 11+weight b := by
  unfold h
  omega
theorem ell_bound (b:Label) : ell b ≤ 2 := by
  have H := ell_scaled b
  unfold ell
  omega

theorem selected_bound (b:Label)(g:Fin 9): selected b g ≤ limit g := by
 have h0 := (b.1 0).isLt
 have h1 := (b.1 1).isLt
 have h2 := (b.1 2).isLt
 have h3 := (b.1 3).isLt
 have h4 := (b.2 0).isLt
 have h5 := (b.2 1).isLt
 have h6 := (b.2 2).isLt
 have h7 := (b.2 3).isLt
 have he := ell_bound b
 have C : g.val=0∨g.val=1∨g.val=2∨g.val=3∨g.val=4∨g.val=5∨g.val=6∨g.val=7∨g.val=8 := by omega
 rcases C with C|C|C|C|C|C|C|C|C <;> simp [selected,step,limit,C] <;> omega

theorem limit_bound (g:Fin 9):limit g ≤ 8 := by
 have C : g.val=0∨g.val=1∨g.val=2∨g.val=3∨g.val=4∨g.val=5∨g.val=6∨g.val=7∨g.val=8 := by omega
 rcases C with C|C|C|C|C|C|C|C|C <;> simp [limit,C]
theorem selected_width (b:Label)(g:Fin 9):selected b g ≤ 8 :=
  Nat.le_trans (selected_bound b g) (limit_bound g)
theorem active_width (g:Fin 4):active g ≤ 6 := by
 have C:g.val=0∨g.val=1∨g.val=2∨g.val=3:=by omega
 rcases C with C|C|C|C <;> simp [active,C]

theorem row_descriptor_bound (b:Label)(g r:Nat)
 (hr:(∃j:Fin 9,g=j.val ∧ r<selected b j) ∨
     (∃j:Fin 4,g=9+j.val ∧ r<active j)) :
 (g<9→r<8) ∧ (9≤g→r<6) := by
 rcases hr with ⟨j,rfl,hj⟩|⟨j,rfl,hj⟩
 · have h1:=selected_width b j
   omega
 · have h1:=active_width j
   omega
#print axioms ell_scaled
#print axioms ell_bound
#print axioms selected_bound
#print axioms limit_bound
#print axioms selected_width
#print axioms active_width
#print axioms row_descriptor_bound
end RR1296D3CRowBoundsCore
