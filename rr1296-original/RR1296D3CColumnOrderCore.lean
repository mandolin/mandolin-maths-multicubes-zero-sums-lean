import Lean
namespace RR1296D3CColumnOrderCore
def cols (n:Nat):List (Nat×Nat) :=
 (List.range 3).flatMap fun b => (List.range (n-2*b+1)).map fun a => (a,b)
def row (n b:Nat):List (Nat×Nat) :=
 (List.range (n-2*b+1)).map fun a => (a,b)
def idx (n a b:Nat):Nat :=
 if b=0 then a else if b=1 then n+1+a else 2*n+a

theorem cols_eq (n:Nat): cols n = row n 0 ++ (row n 1 ++ row n 2) := by
  simp [cols,row,List.range_succ,List.append_assoc]

theorem length_row (n b:Nat) : (row n b).length = n-2*b+1 := by simp [row]
theorem row_get (n a b:Nat) (h:a<n-2*b+1) : (row n b)[a]? = some (a,b) := by
  simp [row,List.getElem?_map,List.getElem?_range h]

theorem col_index_bound (n a b:Nat)(hn:4≤n)(hb:b<3)(ha:a+2*b≤n):
    idx n a b < 3*n-3 := by
  have h : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases h with h|h|h <;> simp [idx,h] <;> omega

theorem col_get (n a b:Nat)(hn:4≤n)(hb:b<3)(ha:a+2*b≤n):
    (cols n)[idx n a b]? = some (a,b) := by
  rw [cols_eq]
  have h : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases h with h|h|h
  · subst b
    have h0:a<(row n 0).length := by rw [length_row]; omega
    rw [show idx n a 0=a by rfl,List.getElem?_append_left h0]
    exact row_get _ _ _ (by omega)
  · subst b
    rw [show idx n a 1=n+1+a by rfl]
    rw [List.getElem?_append_right (show (row n 0).length≤n+1+a by rw [length_row]; omega)]
    rw [show n+1+a-(row n 0).length=a by rw [length_row]; omega]
    rw [List.getElem?_append_left (show a<(row n 1).length by rw [length_row]; omega)]
    exact row_get _ _ _ (by omega)
  · subst b
    rw [show idx n a 2=2*n+a by rfl]
    rw [List.getElem?_append_right (show (row n 0).length≤2*n+a by rw [length_row]; omega)]
    rw [List.getElem?_append_right (show (row n 1).length≤2*n+a-(row n 0).length by rw [length_row,length_row]; omega)]
    rw [show 2*n+a-(row n 0).length-(row n 1).length=a by rw [length_row,length_row]; omega]
    exact row_get _ _ _ (by omega)
theorem col_getD (n a b:Nat)(hn:4≤n)(hb:b<3)(ha:a+2*b≤n):
    (cols n).getD (idx n a b) (0,0)=(a,b) := by
  change ((cols n)[idx n a b]?).getD (0,0)=(a,b)
  rw [col_get n a b hn hb ha]
  rfl
theorem index_inj (n a b c d:Nat)(hn:4≤n)(hb:b<3)(hd:d<3)
    (ha:a+2*b≤n)(hc:c+2*d≤n) (h:idx n a b=idx n c d): a=c ∧ b=d := by
  have h1:=col_get n a b hn hb ha
  have h2:=col_get n c d hn hd hc
  rw [h] at h1
  rw [h2] at h1
  exact (Prod.mk.injEq _ _ _ _).mp (Option.some.inj h1).symm
def decode (n j:Nat):Nat×Nat :=
 if j<n+1 then (j,0) else if j<2*n then (j-(n+1),1) else (j-2*n,2)

theorem decode_valid (n j:Nat)(hn:4≤n)(hj:j<3*n-3) :
    (decode n j).2<3 ∧ (decode n j).1+2*(decode n j).2≤n := by
  unfold decode
  split <;> try omega
  split <;> omega

theorem idx_decode (n j:Nat)(hn:4≤n)(hj:j<3*n-3):
    idx n (decode n j).1 (decode n j).2=j := by
  unfold decode
  split <;> rename_i h
  · simp [idx]
  · split <;> simp [idx] <;> omega

theorem decode_col_get (n j:Nat)(hn:4≤n)(hj:j<3*n-3):
    (cols n).getD j (0,0)=decode n j := by
  have h:=decode_valid n j hn hj
  have H:=col_getD n (decode n j).1 (decode n j).2 hn h.1 h.2
  rw [idx_decode n j hn hj] at H
  exact H

def finiteMaster (n j:Nat):Nat :=
 idx 23 (decode n j).1 (decode n j).2
def infinityMaster (n j:Nat):Nat :=
 idx 23 ((decode n j).1+23-n) (decode n j).2

theorem finite_master_exact (n j:Nat)(hn:4≤n)(hmax:n≤23)(hj:j<3*n-3):
    finiteMaster n j<66 ∧ (cols 23).getD (finiteMaster n j) (0,0)=(cols n).getD j (0,0) := by
  have h:=decode_valid n j hn hj
  unfold finiteMaster
  rw [decode_col_get n j hn hj]
  constructor
  · exact col_index_bound 23 _ _ (by decide) h.1 (by omega)
  · exact col_getD 23 _ _ (by decide) h.1 (by omega)

theorem infinity_master_exact (n j:Nat)(hn:4≤n)(hmax:n≤23)(hj:j<3*n-3):
    infinityMaster n j<66 ∧ (cols 23).getD (infinityMaster n j) (0,0)=
      ((decode n j).1+23-n,(decode n j).2) := by
  have h:=decode_valid n j hn hj
  unfold infinityMaster
  constructor
  · exact col_index_bound 23 _ _ (by decide) h.1 (by omega)
  · exact col_getD 23 _ _ (by decide) h.1 (by omega)

theorem finiteMaster_formula (n j:Nat)(hn:4≤n)(hmax:n≤23)(hj:j<3*n-3):
    finiteMaster n j = j+(23-n)*(decode n j).2 := by
  unfold finiteMaster decode
  split
  · simp [idx]
  · split <;> simp [idx,Nat.mul_two] <;> omega

theorem infinityMaster_formula (n j:Nat)(hn:4≤n)(hmax:n≤23)(hj:j<3*n-3):
    infinityMaster n j=finiteMaster n j+23-n := by
  unfold infinityMaster finiteMaster decode
  split
  · simp [idx]
  · split <;> simp [idx] <;> omega

theorem finiteMaster_injective (n i j:Nat)(hn:4≤n)(hmax:n≤23)
    (hi:i<3*n-3)(hj:j<3*n-3)(he:finiteMaster n i=finiteMaster n j):i=j := by
  have h1:=(finite_master_exact n i hn hmax hi).2
  have h2:=(finite_master_exact n j hn hmax hj).2
  rw [he,h2,decode_col_get n i hn hi,decode_col_get n j hn hj] at h1
  rw [←idx_decode n i hn hi,←idx_decode n j hn hj,h1]

theorem infinityMaster_injective (n i j:Nat)(hn:4≤n)(hmax:n≤23)
    (hi:i<3*n-3)(hj:j<3*n-3)(he:infinityMaster n i=infinityMaster n j):i=j := by
  rw [infinityMaster_formula n i hn hmax hi,infinityMaster_formula n j hn hmax hj] at he
  exact finiteMaster_injective n i j hn hmax hi hj (by omega)

#print axioms finiteMaster_formula
#print axioms infinityMaster_formula
#print axioms finiteMaster_injective
#print axioms infinityMaster_injective
#print axioms decode_valid
#print axioms idx_decode
#print axioms decode_col_get
#print axioms finite_master_exact
#print axioms infinity_master_exact
#print axioms cols_eq
#print axioms length_row
#print axioms row_get
#print axioms col_index_bound
#print axioms col_get
#print axioms col_getD
#print axioms index_inj
end RR1296D3CColumnOrderCore
