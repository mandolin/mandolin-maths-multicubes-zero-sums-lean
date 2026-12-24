import D6SourceSevenUnit3Root
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def unit3_gate_E (U0 V0 j D w B A L Z:R):R:=
 let U:=U0*D
 let V:=V0*D
 let a:=-w*B*D*j
 let b:=w*B*D*V0
 let e:=w*(A+L)*j
 let s:=w*(A-L)*V0
 let m3:=4*w^2*V0^2*j^2*D^4*A^2
 let d:=Z^3*D^3
 let P:=faceP U V a b
 let L3:=16*m3-d*(V*e*e+U*s*s)
 let D3:=8*U*V*(e*b-s*a)
 let f0:=U*(-4*P*b-s*L3)
 let g0:=V*(e*L3+4*a*P)
 V*f0-(j*D)*g0+(Z*D)*(V*(D3*a)-(j*D)*(D3*b))+(Z*D)^2*(V*(D3*e)-(j*D)*(D3*s))
theorem unit3_E_fact (U0 V0 j D w B A L Z:R)(h:U0*V0= -j^2):
 unit3_gate_E U0 V0 j D w B A L Z=
 (-8)*w^3*V0^2*j^4*D^6*A*(16*V0*A*L-Z^3*L^2-4*Z*B^2+4*Z^2*B*L):=by
 unfold unit3_gate_E
 dsimp only
 have hp:faceP (U0*D) (V0*D) (-w*B*D*j) (w*B*D*V0)=0:=by
   unfold faceP
   linear_combination w^2*B^2*D^3*V0*h
 rw [hp]
 have hQ:(V0*D)*(w*(A+L)*j)*(w*(A+L)*j)+(U0*D)*(w*(A-L)*V0)*(w*(A-L)*V0)=
   4*V0*D*w^2*j^2*A*L:=by
   linear_combination D*w^2*V0*(A-L)^2*h
 rw [hQ]
 have hD:8*(U0*D)*(V0*D)*(w*(A+L)*j*(w*B*D*V0)-w*(A-L)*V0*(-w*B*D*j))=
   -16*j^3*D^3*w^2*B*V0*A:=by
   linear_combination 16*D^3*w^2*B*V0*A*j*h
 rw [hD]
 have hUV:(V0*D)*(U0*D)= -(j*D)^2:=by linear_combination D^2*h
 -- factor the only remaining U0 occurrence using hUV
 try simp only [zero_mul,add_zero,zero_sub]
 rw [←mul_assoc (V0*D) (U0*D),hUV]
 ring
theorem unit3_E_actual_mod3 [CharP R 3] (U0 V0 j D w Z:R)(h:U0*V0= -j^2):
 unit3_gate_E U0 V0 j D w (V0*(Z^4-1)) (1+Z^6) (V0*(Z+Z^3)) Z=0:=by
 rw [unit3_E_fact _ _ _ _ _ _ _ _ _ h]
 have he:=p3_gate_bracket V0 Z
 dsimp only at he
 rw [he,mul_zero]
#print axioms unit3_E_fact
#print axioms unit3_E_actual_mod3
end AtlasD6SevenActual

