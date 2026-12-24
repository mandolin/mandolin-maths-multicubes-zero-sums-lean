import D6SourceSevenUnit3ActualRow
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def small3 (U V a b e s t h m3:R):Fin 5→R:=
 let d:=-U^3-V^3
 let P:=faceP U V a b
 let L3:=16*m3-d*(V*e*e+U*s*s)
 let D3:=8*U*V*(e*b-s*a)
 let f0:=U*(-4*P*b-s*L3)
 let g0:=V*(e*L3+4*a*P)
 seed3_small U V t h D3 m3
   (seedR U V d f0 (D3*a) (D3*e) g0 (D3*b) (D3*s))
   (seedI U V d f0 (D3*a) (D3*e) g0 (D3*b) (D3*s))
   (seedJ U V d f0 (D3*a) (D3*e) g0 (D3*b) (D3*s))
theorem faceSeed_3small (U V a b e s t h m3:R)(hm:t*t+U*V*h*h=3*m3):
 faceSeed U V a b e s t h=fun j=>3^4*small3 U V a b e s t h m3 j:=by
 unfold faceSeed small3
 dsimp only
 rw [hm]
 have hD:faceD U V a b e s=3*(8*U*V*(e*b-s*a)):=by unfold faceD;ring
 have hL:faceL U V (-U^3-V^3) (3*m3) e s=3*(16*m3-(-U^3-V^3)*(V*e*e+U*s*s)):=by unfold faceL;ring
 rw [hD,hL]
 have hf:faceF0 U V a b e s (3*(16*m3-(-U^3-V^3)*(V*e*e+U*s*s)))=
    3*(U*(-4*faceP U V a b*b-s*(16*m3-(-U^3-V^3)*(V*e*e+U*s*s)))):=by unfold faceF0;ring
 have hg:faceG0 U V a b e s (3*(16*m3-(-U^3-V^3)*(V*e*e+U*s*s)))=
    3*(V*(e*(16*m3-(-U^3-V^3)*(V*e*e+U*s*s))+4*a*faceP U V a b)):=by unfold faceG0;ring
 rw [hf,hg]
 simp only [mul_assoc]
 -- seed3_factor4 is exactly this normalized face after re-association
 simpa only [mul_assoc] using
   (seed3_factor4 U V t h (8*U*V*(e*b-s*a)) m3 (-U^3-V^3)
     (U*(-4*faceP U V a b*b-s*(16*m3-(-U^3-V^3)*(V*e*e+U*s*s))))
     (8*U*V*(e*b-s*a)*a) (8*U*V*(e*b-s*a)*e)
     (V*(e*(16*m3-(-U^3-V^3)*(V*e*e+U*s*s))+4*a*faceP U V a b))
     (8*U*V*(e*b-s*a)*b) (8*U*V*(e*b-s*a)*s))
theorem unit3_small3_zero [IsDomain R][CharP R 3] (S V z r u D:R)(hV:V*D≠0):
 let row:=unit3row S V z r u D
 small3 (row 0) (row 1) (row 2) (row 3) (row 4) (row 5) (row 6) (row 7) (unit3M3 S V r u D)=0:=by
 dsimp only
 let row:=unit3row S V z r u D
 let j:=S*V*D
 let Z:=unit3Z S V z
 let θ:=Z*D
 have hd: -(row 0)^3-(row 1)^3=θ^3:=by
   unfold row unit3row θ
   simp [Matrix.cons_val_zero,Matrix.cons_val_succ]
   rw [show -(-(S*S*V*D))^3-(V*D)^3=((S^6-1)*V^3)*D^3 by ring,unit3_ZCube]
   ring
 have hj:(row 0)*(row 1)= -j^2:=by
   unfold row unit3row j
   simp [Matrix.cons_val_zero,Matrix.cons_val_succ]
   ring
 have ht:row 6=j*row 7:=by
   unfold row unit3row j
   simp [Matrix.cons_val_zero,Matrix.cons_val_succ]
   have h3:(3:R)=0:=CharP.cast_eq_zero R 3
   rw [h3]
   ring
 have hs:row 1≠0:=by simpa [row,unit3row] using hV
 change small3 (row 0) (row 1) (row 2) (row 3) (row 4) (row 5) (row 6) (row 7) _=0
 unfold small3
 dsimp only
 rw [hd]
 apply seed3_small_zero (j:=j) (θ:=θ) (hV:=hs) (hj:=hj) (ht:=ht)
 -- actual low gate root expression E, with m3 exact and d4=theta^3
 have hE:=unit3_E_actual_mod3 (-S*S*V) V (S*V) D (u*unit3W V r) Z (by ring)
 rcases unit3ABC_mod3 S V z with ⟨hA,hB,hL⟩
 unfold row unit3row unit3M3 j θ
 simp [Matrix.cons_val_zero,Matrix.cons_val_succ]
 rw [hA,hB,hL]
 unfold unit3_gate_E at hE
 dsimp only at hE
 -- all gate scaling identities are literal ring associations
 unfold faceP at hE ⊢
 dsimp only [Z] at hE ⊢
 linear_combination hE
#print axioms faceSeed_3small
#print axioms unit3_small3_zero
end AtlasD6SevenActual



