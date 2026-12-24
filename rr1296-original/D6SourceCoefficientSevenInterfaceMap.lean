import D6SourceSevenActual149Forward
set_option linter.all false
namespace AtlasD6SevenInterface
open Polynomial
variable {R A B:Type*}[CommRing R][IsDomain R][UniqueFactorizationMonoid R][CommRing A][CommRing B]
theorem eval₂RingHom_comp_map (f:R→+*A)(g:A→+*B)(x:A):
 g.comp (Polynomial.eval₂RingHom f x)=Polynomial.eval₂RingHom (g.comp f) (g x):=by
 apply Polynomial.ringHom_ext
 · intro a;simp
 · simp
theorem evalRQ_comp_map (f:R→+*A)(g:A→+*B)(n q:A):
 g.comp (evalRQ f n q)=evalRQ (g.comp f) (g n) (g q):=by
 unfold evalRQ
 rw [eval₂RingHom_comp_map,eval₂RingHom_comp_map]
theorem interfaceEval_comp_map (P:R)(f:R→+*A)(g:A→+*B)(n q:A)
 (h:n*q=f P)(h':g n*g q=(g.comp f) P):
 g.comp (interfaceEval P f n q h)=interfaceEval P (g.comp f) (g n) (g q) h':=by
 apply RingHom.ext
 intro a
 obtain ⟨z,rfl⟩:=Ideal.Quotient.mk_surjective a
 have hh:=congrArg (fun F:R[X][X]→+*B=>F z) (evalRQ_comp_map f g n q)
 simpa only [RingHom.comp_apply,interfaceEval,Ideal.Quotient.lift_mk] using hh
#print axioms evalRQ_comp_map
#print axioms interfaceEval_comp_map
end AtlasD6SevenInterface
