import RR1296D3KummerListCoeffShapes
namespace RR1296D3KummerBezout
open Polynomial

-- Only exact Nat arithmetic; no decision procedure over F or polynomial ring.
theorem d_numeric_coeffs :
 (2:F)*(33476:F)=66952 ∧ (2:F)+(848:F)=850 ∧ (2:F)-(848:F)=99203 := by
 have hprodN : (2*33476:Nat)=66952 := by decide
 have hplusN : (2+848:Nat)=850 := by decide
 have hminusN : (99203+848:Nat)=100049+2 := by decide
 have hp : ((100049:Nat):F)=0 := ZMod.natCast_self 100049
 have hprod := congrArg (fun x:Nat => (x:F)) hprodN
 have hplus := congrArg (fun x:Nat => (x:F)) hplusN
 have hm := congrArg (fun x:Nat => (x:F)) hminusN
 rw [Nat.cast_mul] at hprod
 rw [Nat.cast_add] at hplus
 simp only [Nat.cast_add,hp,zero_add] at hm
 exact ⟨hprod,hplus,(sub_eq_iff_eq_add.mpr hm.symm)⟩

theorem d_literal_four :
 dLiteral (R:=F) 0=listPoly [55426,0,0,1] ∧
 dLiteral (R:=F) 1=listPoly [1,0,0,36591] ∧
 dLiteral (R:=F) 2=listPoly [1,0,0,66952,0,0,1] ∧
 dLiteral (R:=F) 3=listPoly [99203,0,0,0,0,0,850] := by
 obtain ⟨hprod,hplus,hminus⟩ := d_numeric_coeffs
 refine ⟨?_,?_,?_,?_⟩
 · rw [list4]
   change X^3+C (55426:F)=C ((1:Nat):F)*X^3+C ((55426:Nat):F)
   rw [Nat.cast_one, map_one,one_mul]; simp only [Nat.cast_ofNat]
 · rw [list4]
   change C (36591:F)*X^3+1=C ((36591:Nat):F)*X^3+C ((1:Nat):F)
   rw [Nat.cast_one,map_one]; simp only [Nat.cast_ofNat]
 · rw [list7]
   change X^6+C ((2:F)*33476)*X^3+1=C ((1:Nat):F)*X^6+C ((66952:Nat):F)*X^3+C ((1:Nat):F)
   rw [hprod,Nat.cast_one,map_one,one_mul]; simp only [Nat.cast_ofNat]
 · rw [list7]
   change C ((2:F)+848)*X^6+C ((2:F)-848)=C ((850:Nat):F)*X^6+C ((0:Nat):F)*X^3+C ((99203:Nat):F)
   rw [hplus,hminus,Nat.cast_zero,map_zero,zero_mul,add_zero]; simp only [Nat.cast_ofNat]

theorem sample_d_literal (i:Nat)(hi:i<8):
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 dLiteral (R:=F) c.fibre=listPoly c.d := by
 obtain ⟨p0,p1,p2,p3⟩ := d_literal_four
 have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
 rcases h with h|h|h|h|h|h|h|h
 · subst i; exact p0
 · subst i; exact p0
 · subst i; exact p1
 · subst i; exact p1
 · subst i; exact p2
 · subst i; exact p2
 · subst i; exact p3
 · subst i; exact p3
#print axioms d_numeric_coeffs
#print axioms d_literal_four
#print axioms sample_d_literal
end RR1296D3KummerBezout

