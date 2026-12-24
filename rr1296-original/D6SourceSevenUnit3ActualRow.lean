import D6SourceSevenUnit3Seed
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def unit3A (S V:R):R:=16+((S^6-1)*V^3)^2
def unit3W (V r:R):R:=64*V^3*r
def unit3Z (S V z:R):R:=(S^2-1)*V+3*z
def unit3B (S V z:R):R:=16*V*(unit3Z S V z*((S^6-1)*V^3)-4)
def unit3L (S V z:R):R:=16*V*(4*unit3Z S V z+(S^6-1)*V^3)
def unit3row (S V z r u D:R):Fin 8→R:=
 let j:=S*V
 let A:=unit3A S V
 let W:=unit3W V r
 let B:=unit3B S V z
 let L:=unit3L S V z
 let T:=A*A+3*W*W
 let H:=A*A-3*W*W
 ![-S*S*V*D,V*D,-u*B*W*j*D,u*B*W*V*D,u*(A+L)*W*j,u*(A-L)*W*V,-u*T*V*j*D^2,-u*H*V*D]
def unit3M3 (S V r u D:R):R:=
 4*(u*unit3W V r)^2*V^2*(S*V)^2*D^4*(unit3A S V)^2
theorem unit3_m_actual (S V z r u D:R):
 let row:=unit3row S V z r u D
 row 6^2+row 0*row 1*(row 7)^2=3*unit3M3 S V r u D:=by
 dsimp only
 unfold unit3row unit3M3
 simp [Matrix.cons_val_zero,Matrix.cons_val_succ]
 -- A/W stay opaque to avoid huge expansions
 ring
theorem unit3_ZCube [CharP R 3] (S V z:R): (S^6-1)*V^3=(unit3Z S V z)^3:=by
 unfold unit3Z
 rw [show (3:R)=0 from CharP.cast_eq_zero R 3]
 simp only [zero_mul,add_zero]
 have h3:(3:R)=0:=CharP.cast_eq_zero R 3
 linear_combination ((S^4-S^2)*V^3)*h3
theorem unit3ABC_mod3 [CharP R 3] (S V z:R):
 unit3A S V=1+(unit3Z S V z)^6 ∧ unit3B S V z=V*((unit3Z S V z)^4-1) ∧
 unit3L S V z=V*(unit3Z S V z+(unit3Z S V z)^3):=by
 have h3:(3:R)=0:=CharP.cast_eq_zero R 3
 have hd:=unit3_ZCube S V z
 unfold unit3A unit3B unit3L
 rw [hd]
 constructor
 · linear_combination 5*h3
 constructor
 · linear_combination (5*V*(unit3Z S V z)^4-21*V)*h3
 · linear_combination (21*V*unit3Z S V z+5*V*(unit3Z S V z)^3)*h3
#print axioms unit3_m_actual
#print axioms unit3ABC_mod3
end AtlasD6SevenActual

