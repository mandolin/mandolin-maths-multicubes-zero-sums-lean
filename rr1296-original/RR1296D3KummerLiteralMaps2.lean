import RR1296D3KummerResultantTransport
namespace RR1296D3KummerBezout
open Polynomial

noncomputable def dLiteral {R:Type*}[CommRing R] (j:Nat): R[X] :=
 if j=0 then X^3+C (55426:R)
 else if j=1 then C (36591:R)*X^3+1
 else if j=2 then X^6+C (2*(33476:R))*X^3+1
 else C (2+(848:R))*X^6+C (2-(848:R))

noncomputable def q2Literal {R:Type*}[CommRing R](u:R)(q:Nat):R[X] :=
 let m:R:=if q=6 then 1 else -1
 C 2*X^4+C (2*m^3*(u+u^2))*X^3+
 C (m^2*(4+2*u+u^2))*X^2+C (m*(2+2*u+u^2))*X+C (u^2)

theorem dLiteral_map {R S:Type*}[CommRing R][CommRing S] (f:R→+*S)(j:Nat) :
 (dLiteral (R:=R) j).map f=dLiteral (R:=S) j := by
 unfold dLiteral
 split
 · simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Polynomial.map_ofNat,Polynomial.map_one,Polynomial.map_sub,Polynomial.map_neg,map_ofNat]
 · split
   · simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Polynomial.map_one,Polynomial.map_ofNat,Polynomial.map_sub,Polynomial.map_neg,map_ofNat]
   · split <;> simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Polynomial.map_one,Polynomial.map_ofNat,Polynomial.map_sub,Polynomial.map_neg,map_ofNat,map_add,map_mul,map_sub]

theorem q2Literal_map {R S:Type*}[CommRing R][CommRing S] (f:R→+*S)(u:R)(q:Nat) :
 (q2Literal u q).map f=q2Literal (f u) q := by
 unfold q2Literal
 split <;> simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Polynomial.map_ofNat,Polynomial.map_one,Polynomial.map_sub,Polynomial.map_neg,map_ofNat,map_add,map_mul,map_pow,map_neg,map_one]

#print axioms dLiteral_map
#print axioms q2Literal_map
end RR1296D3KummerBezout

