-- Coefficient route: no polynomial ring/AC reflection.
import RR1296D3KummerLiteralMaps2
namespace RR1296D3KummerBezout
open Polynomial

theorem list4 {R:Type*}[CommRing R] (a b:Nat):
 listPoly (R:=R) [a,0,0,b] = C (b:R)*X^3+C (a:R) := by
 ext n
 rw [coeff_listPoly,coeff_add,coeff_C_mul_X_pow,coeff_C]
 have hn : n=0∨n=1∨n=2∨n=3∨4≤n := by omega
 rcases hn with h|h|h|h|h <;> try (subst n; simp [coef])
 have hlen : ([a,0,0,b]:List Nat).length≤n := by simpa using h
 simp [coef,List.getElem?_eq_none hlen,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,show n≠3 by omega]

theorem list7 {R:Type*}[CommRing R] (a b c:Nat):
 listPoly (R:=R) [a,0,0,b,0,0,c] =
 C (c:R)*X^6+C (b:R)*X^3+C (a:R) := by
 ext n
 rw [coeff_listPoly]
 simp only [coeff_add,coeff_C_mul_X_pow,coeff_C]
 have hn : n=0∨n=1∨n=2∨n=3∨n=4∨n=5∨n=6∨7≤n := by omega
 rcases hn with h|h|h|h|h|h|h|h <;> try (subst n; simp [coef])
 have hlen : ([a,0,0,b,0,0,c]:List Nat).length≤n := by simpa using h
 simp [coef,List.getElem?_eq_none hlen,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,show n≠3 by omega,show n≠4 by omega,show n≠5 by omega,show n≠6 by omega]

theorem list5 {R:Type*}[CommRing R] (a b c d e:Nat):
 listPoly (R:=R) [a,b,c,d,e] = C (e:R)*X^4+C (d:R)*X^3+
 C (c:R)*X^2+C (b:R)*X+C (a:R) := by
 ext n
 rw [coeff_listPoly]
 simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
 have hn : n=0∨n=1∨n=2∨n=3∨n=4∨5≤n := by omega
 rcases hn with h|h|h|h|h|h <;> try (subst n; simp [coef])
 have hlen : ([a,b,c,d,e]:List Nat).length≤n := by simpa using h
 simp [coef,List.getElem?_eq_none hlen,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,show n≠3 by omega,show n≠4 by omega]
#print axioms list4
#print axioms list7
#print axioms list5
end RR1296D3KummerBezout

