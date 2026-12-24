import D6SourceE17NormBridge
set_option linter.all false
namespace AtlasD6E17
variable {R:Type*}[CommRing R]
def rawM (β:C3 R)(DB z q b c:R)(V:C3 R):R:=q*c*c-2*c*b*r0 β DB z-DB*b*b*n1 β DB z q V
def rawA (β:C3 R)(DB z q b c:R):R:=q*c-b*r0 β DB z
lemma rawM_identity (β:C3 R)(DB z q b c:R)(V:C3 R):
 (rawA β DB z q b c)^2=dd β DB z q V*b*b+q*rawM β DB z q b c V:=by
 unfold rawA dd rawM
 ring
def H0 (DB q s b v:R):R:=12*b*DB*q*s*v
def B0 (A DB b v:R):R:= -12*A*b*b*DB*v^2
def T0 (J a b DB v:R):R:= -324*J*a*b*b*DB*v^3
def Q0 (J b DB v q:R):R:=20736*81*J^2*b^4*DB^2*v^6*q
theorem base_identity (A DB J q s b v a D m:R)
 (hm:a*a=D*b*b+q*m)
 (hA:A^3*DB=81*D*J^2+432*DB^4*q^6*s^6):
 3*(H0 DB q s b v)^6+12*(B0 A DB b v)^3+16*(T0 J a b DB v)^2=m*(Q0 J b DB v q):=by
 unfold H0 B0 T0 Q0
 linear_combination 1679616*J^2*b^4*DB^2*v^6*hm - 20736*DB^2*b^6*v^6*hA
def inc6 (x m t:R):R:=6*x^5*t+15*x^4*m*t^2+20*x^3*m^2*t^3+15*x^2*m^3*t^4+6*x*m^4*t^5+m^5*t^6
def inc3 (x m t:R):R:=3*x^2*t+3*x*m*t^2+m^2*t^3
def inc2 (x m t:R):R:=2*x*t+m*t^2
theorem actual_increment (H B T m Q h b t:R)
 (h0:3*H^6+12*B^3+16*T^2=m*Q):
 3*(H+m*h)^6+12*(B+m*b)^3+16*(T+m*t)^2=m*(Q+3*inc6 H m h+12*inc3 B m b+16*inc2 T m t):=by
 unfold inc6 inc3 inc2
 linear_combination h0
def actual (β:C3 R)(s z:R)(w:Fin 5→R)(q b c v h1 b1 t1:R):R×R×R×R×R:=
 let V:=outV β q s w
 let DB:=outDB β q s w
 let t:=outt β q s w
 let m:=rawM β DB z q b c V
 let A:=astar β DB z q s t
 let a:=rawA β DB z q b c
 let J:=norm β
 let H:=H0 DB q s b v
 let B:=B0 A DB b v
 let T:=T0 J a b DB v
 let Q:=Q0 J b DB v q
 (m,H+m*h1,B+m*b1,T+m*t1,Q+3*inc6 H m h1+12*inc3 B m b1+16*inc2 T m t1)
theorem actual_valid (β:C3 R)(s z:R)(w:Fin 5→R)(q b c v h1 b1 t1:R):
 let o:=actual β s z w q b c v h1 b1 t1
 3*o.2.1^6+12*o.2.2.1^3+16*o.2.2.2.1^2=o.1*o.2.2.2.2:=by
 unfold actual
 dsimp only
 apply actual_increment
 apply base_identity (D:=dd β (outDB β q s w) z q (outV β q s w))
 · simpa only [pow_two] using rawM_identity β (outDB β q s w) z q b c (outV β q s w)
 · exact actual_norm_bridge β (outDB β q s w) z q s (outt β q s w) (outV β q s w) (actual_kernel β q s w)
theorem actual_modulus_unit_witness (β:C3 R)(s z:R)(w:Fin 5→R)(v h1 b1 t1:R):
 (actual β s z w 1 0 1 v h1 b1 t1).1=1:=by simp [actual,rawM]
#print axioms rawM_identity
#print axioms actual_valid
#print axioms actual_modulus_unit_witness
end AtlasD6E17
