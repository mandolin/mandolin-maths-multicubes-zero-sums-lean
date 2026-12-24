import RR1296D4B2ActualEarlyGeometryDZ
import RR1296D4B2ActualSupportProductEval
namespace RR1296D4B2ActualGeometrySupportH
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6PhysicalH0Exact D6Tag1KxLiteralTrace D6Tag1ActualUpperPorts AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualEarlyGeometryDZ RR1296D4B2ActualSupportProductEval
set_option maxHeartbeats 1300000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
noncomputable def geometryH0 {K:Type*}[Field K](u:K):K[X]:=
 (X^4+C (-2*u-2*u^2)*X^3+C (8+4*u+2*u^2)*X^2+C (-8-8*u-4*u^2)*X+C (8*u^2))*(X-2)^2
lemma neutral_H0_geometry (p:ℕ)[Fact p.Prime](s:Start ℤ)(u0:ZMod p)(hu:((u s one).num:ZMod p)=u0):
 pol (Int.castRingHom (ZMod p)) one (h0 s one)=geometryH0 u0:=by
 let φ:=Int.castRingHom (ZMod p)
 let U:=u s one
 have H (j:Fin 6):
   let a:=((state2[j.val]?).getD D6Tag1KxLiteralTrace.zero).c
   value φ one (actualH0 one U s.q ⟨j.val,by omega⟩)=(a.c0:ZMod p)+(a.c1:ZMod p)*u0+(a.c2:ZMod p)*u0^2:=by
  dsimp only
  have N:=actual_H0_first_six_nums one U s.q j
  dsimp only at N
  have E (a:Port (Fin 364) ℤ):value φ one a=(a.num:ZMod p):=by simp [value,m,φ]
  rw [E,N]
  simp only [m,one_pow,Finset.prod_const_one,mul_one,one_pow,mul_one,Int.cast_add,Int.cast_mul,Int.cast_pow]
  change ((U.num:ℤ):ZMod p)=u0 at hu
  rw [hu]
  simp
 have HL:value φ one (actualH0 one U s.q 6)=1:=by simp [value,m,φ,actual_H0_final_num]
 change polyOf (value φ one ∘ actualH0 one U s.q)=geometryH0 u0
 have HL':∀j:Fin 7,value φ one (actualH0 one U s.q j)=
   (![32*u0^2,-32-32*u0-48*u0^2,64+48*u0+32*u0^2,-40-32*u0-20*u0^2,12+12*u0+10*u0^2,-4-2*u0-2*u0^2,1]:Fin 7→ZMod p) j:=by
  intro j;fin_cases j
  · simpa [physical_H0_final.1,sub_eq_add_neg] using H 0
  · simpa [physical_H0_final.1,sub_eq_add_neg] using H 1
  · simpa [physical_H0_final.1,sub_eq_add_neg] using H 2
  · simpa [physical_H0_final.1,sub_eq_add_neg] using H 3
  · simpa [physical_H0_final.1,sub_eq_add_neg] using H 4
  · simpa [physical_H0_final.1,sub_eq_add_neg] using H 5
  · exact HL
 rw [show (value φ one ∘ actualH0 one U s.q)=_ from funext HL']
 unfold geometryH0 polyOf
 simp [Fin.sum_univ_succ,Fin.sum_univ_zero,C_add,C_sub,C_mul,C_neg,C_ofNat,C_pow]
 ring
#print axioms neutral_H0_geometry
end RR1296D4B2ActualGeometrySupportH

