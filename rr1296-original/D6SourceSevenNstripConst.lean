import D6SourceSevenNslot
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def NstripD0 (u V z b s:R):R:=-96*(96*V*V*z*u)*V*z*(2*b+4*s*V)
theorem NstripF0 (u V z b s:R):
 let U1:=96*V*V*z*u
 let P:=16*V^3*z*z
 let L:=192*V^4*z*z
 U1*(-12*P*(2*b)-(4*s)*L)=NstripD0 u V z b s*(2*V^2*z):=by
 dsimp only
 unfold NstripD0
 ring
theorem Nstrip_seed_const (D rho b s z g k l:R):
 let V:=rho*l
 let t:=3*V*V*z
 let h:=N_h0 rho b s z k l
 let d:=-V^3
 let r:=seedR 0 V d (D*(2*V^2*z)) (D*(4*V*z)) (D*(-4*z)) (D*g) (D*(2*b)) (D*(4*s))
 let i:=seedI 0 V d (D*(2*V^2*z)) (D*(4*V*z)) (D*(-4*z)) (D*g) (D*(2*b)) (D*(4*s))
 let J:=seedJ 0 V d (D*(2*V^2*z)) (D*(4*V*z)) (D*(-4*z)) (D*g) (D*(2*b)) (D*(4*s))
 coreSeed 0 V t h D (t*t) r i J = fun j => (10368*D^3*V^8*z^4*rho)*(![k,l,-k,0,-l]:Fin 5→R) j := by
 dsimp only
 funext j
 fin_cases j <;> simp [coreSeed,seedR,seedI,seedJ,N,psi,N_h0] <;> ring
#print axioms NstripF0
#print axioms Nstrip_seed_const
end AtlasD6SevenActual
