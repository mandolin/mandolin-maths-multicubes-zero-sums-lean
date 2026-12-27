import Lean
namespace RR1296D3AllJetDispatchCore
open Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast
variable {R S : Type}[CommRing R][CommRing S]

/-- All polynomial-remainder leaves, with the actual original index order. -/
structure Leaves (R:Type) where
  simple : Nat→Nat→Nat→Nat→R
  weier : Nat→Nat→Nat→R
  quartic : Nat→Nat→Nat→Nat→R
  active : Nat→Nat→Nat→Nat→R

def fixed (L:Leaves R)(g h a b:Nat):R :=
  if g=2 ∨ g=3 then
    if h/2=(a+b)%3 then 2^((a+b)/3)*L.weier g (h%2) (3*((a+b)/3)+b) else 0
  else if g=6 ∨ g=7 then
    if h<4 then L.quartic g h a b
    else (2*(a:R))*L.quartic g (h-4) (a-1) (b+2)
      +(b:R)*L.quartic g (h-4) (a+5) (b-1)
  else L.simple g h a b

def actualFixed (L:Leaves R)(n g h a b:Nat):R :=
 fixed L g h (if g=1 then a+23-n else a) b

def entry (L:Leaves R)(n g h a b:Nat):R :=
 if g<9 then actualFixed L n g h a b
 else if g-9<4 then L.active (g-9) h a b
 else 0

structure Hom (R S:Type)[CommRing R][CommRing S] where
  f:R→S
  zero:f 0=0
  two:f 2=2
  nat:∀n:Nat,f (n:R)=(n:S)
  add:∀a b,f (a+b)=f a+f b
  mul:∀a b,f (a*b)=f a*f b
  pow:∀a (n:Nat),f (a^n)=(f a)^n

def Leaves.map (L:Leaves R)(f:R→S):Leaves S :=
 ⟨fun g h a b=>f (L.simple g h a b),
  fun g h a=>f (L.weier g h a),
  fun g h a b=>f (L.quartic g h a b),
  fun g h a b=>f (L.active g h a b)⟩

theorem map_fixed (f:Hom R S)(L:Leaves R)(g h a b:Nat):
    f.f (fixed L g h a b)=fixed (L.map f.f) g h a b:=by
  have h2:f.f (2:R)=2:=f.two
  by_cases H:g=2∨g=3
  · by_cases E:h/2=(a+b)%3 <;> simp [fixed,H,E,Leaves.map,f.zero,f.mul,f.pow,h2]
  · by_cases U:g=6∨g=7
    · by_cases Hh:h<4 <;> simp [fixed,H,U,Hh,Leaves.map,f.add,f.mul,f.nat,h2]
    · simp [fixed,H,U,Leaves.map]

theorem map_actualFixed (f:Hom R S)(L:Leaves R)(n g h a b:Nat):
    f.f (actualFixed L n g h a b)=actualFixed (L.map f.f) n g h a b:=by
  unfold actualFixed
  exact map_fixed f L _ _ _ _

theorem map_entry (f:Hom R S)(L:Leaves R)(n g h a b:Nat):
    f.f (entry L n g h a b)=entry (L.map f.f) n g h a b:=by
  by_cases H:g<9
  · simp [entry,H,map_actualFixed]
  · by_cases E:g-9<4 <;> simp [entry,H,E,Leaves.map,f.zero]

theorem fixed_entry (L:Leaves R)(n g h a b:Nat)(hg:g<9):
    entry L n g h a b=fixed L g h (if g=1 then a+23-n else a) b:=by
  simp [entry,actualFixed,hg]

theorem active_entry (L:Leaves R)(n g h a b:Nat)(hg:g<4):
    entry L n (9+g) h a b=L.active g h a b:=by
  have H:¬9+g<9:=by omega
  have E:9+g-9=g:=by omega
  simp [entry,H,E,hg]

theorem invalid_entry (L:Leaves R)(n g h a b:Nat)(hg:13≤g):
    entry L n g h a b=0:=by
  have H:¬g<9:=by omega
  have E:¬g-9<4:=by omega
  simp [entry,H,E]

/-- Conjugation/characteristic transfer uses only the equality of all four
    underlying leaf functions, never an equality of tested sample matrices. -/
theorem map_entry_of_leaves (f:Hom R S)(L:Leaves R)(M:Leaves S)
    (hs:∀g h a b,f.f (L.simple g h a b)=M.simple g h a b)
    (hw:∀g h a,f.f (L.weier g h a)=M.weier g h a)
    (hq:∀g h a b,f.f (L.quartic g h a b)=M.quartic g h a b)
    (ha:∀g h a b,f.f (L.active g h a b)=M.active g h a b)
    (n g h a b:Nat):
    f.f (entry L n g h a b)=entry M n g h a b:=by
  have H:L.map f.f=M:=by
    cases L with
    | mk lS lW lQ lA =>
      cases M with
      | mk mS mW mQ mA =>
        have E1:(fun g h a b=>f.f (lS g h a b))=mS:=by funext g h a b;exact hs g h a b
        have E2:(fun g h a=>f.f (lW g h a))=mW:=by funext g h a;exact hw g h a
        have E3:(fun g h a b=>f.f (lQ g h a b))=mQ:=by funext g h a b;exact hq g h a b
        have E4:(fun g h a b=>f.f (lA g h a b))=mA:=by funext g h a b;exact ha g h a b
        simp [Leaves.map,E1,E2,E3,E4]
  rw [map_entry,H]

#print axioms map_fixed
#print axioms map_actualFixed
#print axioms map_entry
#print axioms fixed_entry
#print axioms active_entry
#print axioms invalid_entry
#print axioms map_entry_of_leaves
end RR1296D3AllJetDispatchCore
