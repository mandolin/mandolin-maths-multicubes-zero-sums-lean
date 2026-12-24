import D6SourceSevenSplitActualProportional
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def splitSourceRow (W:Fin 5→R)(c rho ell r:R):Fin 8→R:=
 let x:=W 0*rho
 let y:=W 1*rho
 let z:=W 2*rho
 let w:=W 3*rho
 let B:=W 4*rho
 let U:=x+z
 let V:=y+w
 let X:=x-z
 let Y:=y-w
 let j:=c*V
 let d:=-U^3-V^3
 let J:=3*(16+d*d*ell^3)
 let G:=64*V*(V*Y+j*X)
 let R0:=-16*V*(B*d*ell^2-4)
 let T:=-16*V*(-4*B*ell-d*ell^2)
 ![U,V,j*G*R0*r,-V*G*R0*r,j*G*(J*ell+T)*r,V*G*(J*ell-T)*r,-V*j*(J*J+G*G)*r,-V*(J*J-G*G)*r]
theorem splitSourceRow_eq_actual (W:Fin 5→R)(c rho ell r:R)
 (hU:W 0+W 2= -c^2*(W 1+W 3)):
 splitSourceRow W c rho ell r=splitActualRow c ((W 1*rho)+(W 3*rho)) ((W 0*rho)-(W 2*rho)) ((W 1*rho)-(W 3*rho)) (W 4*rho) ell r:=by
 let U:=W 0*rho+W 2*rho
 let V:=W 1*rho+W 3*rho
 let X:=W 0*rho-W 2*rho
 let Y:=W 1*rho-W 3*rho
 let B:=W 4*rho
 have hU':U= -c^2*V:=by dsimp [U,V];linear_combination rho*hU
 unfold splitSourceRow
 dsimp only
 change (let j:=c*V;let d:=-U^3-V^3;let J:=3*(16+d*d*ell^3);let G:=64*V*(V*Y+j*X);let R0:=-16*V*(B*d*ell^2-4);let T:=-16*V*(-4*B*ell-d*ell^2);![U,V,j*G*R0*r,-V*G*R0*r,j*G*(J*ell+T)*r,V*G*(J*ell-T)*r,-V*j*(J*J+G*G)*r,-V*(J*J-G*G)*r])=splitActualRow c V X Y B ell r
 rw [hU']
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let G:=splitG0 c V X Y
 have hr:-16*V*(B*d*ell^2-4)=splitR0 d ell V B:=by unfold splitR0;ring
 have ht:-16*V*(-4*B*ell-d*ell^2)=ell*splitT0 d ell V B:=by unfold splitT0;ring
 change (let j:=c*V;let R0:=-16*V*(B*d*ell^2-4);let T:=-16*V*(-4*B*ell-d*ell^2);![-c^2*V,V,j*G*R0*r,-V*G*R0*r,j*G*(J*ell+T)*r,V*G*(J*ell-T)*r,-V*j*(J*J+G*G)*r,-V*(J*J-G*G)*r])=splitActualRow c V X Y B ell r
 dsimp only
 rw [hr,ht]
 rfl
#print axioms splitSourceRow_eq_actual
end AtlasD6SevenActual

