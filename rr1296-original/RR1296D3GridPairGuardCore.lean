import Lean
namespace RR1296D3GridPairGuardCore
open Lean.Grind
inductive Expr where
 | c (n:Int)
 | y (j:Fin 4)
 | add (a b:Expr)
 | sub (a b:Expr)
 | mul (a b:Expr)

def ev (y:Fin 4→Int):Expr→Int
 | .c n=>n
 | .y j=>y j
 | .add a b=>ev y a+ev y b
 | .sub a b=>ev y a-ev y b
 | .mul a b=>ev y a*ev y b

theorem ev_mod (m:Int)(y z:Fin 4→Int)(h:∀ j,y j%m=z j%m)(e:Expr):
 ev y e%m=ev z e%m:=by
 induction e with
 | c n=>rfl
 | y j=>exact h j
 | add a b ha hb=>simp only [ev];rw [Int.add_emod,Int.add_emod (ev z a) (ev z b),ha,hb]
 | sub a b ha hb=>simp only [ev];rw [Int.sub_emod,Int.sub_emod (ev z a) (ev z b),ha,hb]
 | mul a b ha hb=>simp only [ev];rw [Int.mul_emod,Int.mul_emod (ev z a) (ev z b),ha,hb]

def sq (a:Expr):Expr:=.mul a a
def guard : Fin 6→Expr:=fun j=>
 let a:=Expr.y 0
 let b:=Expr.y 1
 let c:=Expr.y 2
 let d:=Expr.y 3
 let two:=Expr.c 2
 let one:=Expr.c 1
 let p:=Expr.add two d
 let q:=Expr.sub two d
 match j.val with
 |0=>.sub (.mul a b) one
 |1=>.add (.sub (sq a) (.mul (.mul two c) a)) one
 |2=>.add (.mul p (sq a)) q
 |3=>.add (.sub one (.mul (.mul two c) b)) (sq b)
 |4=>.add p (.mul q (sq b))
 |_=>.add (sq (.mul (.c (-2)) d)) (.mul (.mul (.mul (.c 4) q) p) (sq c))

def seed (j:Fin 4):Int :=
 match j.val with
 |0=>55426 |1=>36591 |2=>33476 |_=>848
def grid (t:Nat→Int)(j:Fin 4):Int:=seed j+6048901458645703645312*t j.val

theorem grid_mod (t:Nat→Int)(j:Fin 4):
 grid t j%100049=seed j%100049:=by
 unfold grid
 have H:(6048901458645703645312:Int)%100049=0:=by decide
 rw [Int.add_emod,Int.mul_emod,H]
 simp

theorem seed_nonzero (j:Fin 6):ev seed (guard j)%100049≠0:=by
 have J:j.val=0∨j.val=1∨j.val=2∨j.val=3∨j.val=4∨j.val=5:=by omega
 rcases J with h|h|h|h|h|h
 · have E:j=(0:Fin 6):=Fin.ext h
   subst j;decide
 · have E:j=(1:Fin 6):=Fin.ext h
   subst j;decide
 · have E:j=(2:Fin 6):=Fin.ext h
   subst j;decide
 · have E:j=(3:Fin 6):=Fin.ext h
   subst j;decide
 · have E:j=(4:Fin 6):=Fin.ext h
   subst j;decide
 · have E:j=(5:Fin 6):=Fin.ext h
   subst j;decide

theorem all_grid_guard_nonzero (t:Nat→Int)(j:Fin 6):ev (grid t) (guard j)≠0:=by
 intro hz
 have E:=ev_mod 100049 (grid t) seed (grid_mod t) (guard j)
 rw [hz] at E
 have N:=seed_nonzero j
 exact N (by simpa using E.symm)

/-- Actual native pair-guard formula, coefficientwise no residue shortcut. -/
def nativeGuard (y:Fin 4→Int)(j:Fin 6):Int:=
 match j.val with
 |0=>y 0*y 1-1
 |1=>y 0^2-2*y 2*y 0+1
 |2=>(2+y 3)*y 0^2+(2-y 3)
 |3=>1-2*y 2*y 1+y 1^2
 |4=>(2+y 3)+(2-y 3)*y 1^2
 |_ => (-2*y 3)^2+4*(2-y 3)*(2+y 3)*y 2^2

theorem guard_exact (y:Fin 4→Int)(j:Fin 6):
 ev y (guard j)=nativeGuard y j:=by
 have J:j.val=0∨j.val=1∨j.val=2∨j.val=3∨j.val=4∨j.val=5:=by omega
 rcases J with h|h|h|h|h|h <;> simp [guard,nativeGuard,sq,ev,h] <;> grind

theorem native_grid_nonzero (t:Nat→Int)(j:Fin 6):
 nativeGuard (grid t) j≠0:=by
 rw [←guard_exact];exact all_grid_guard_nonzero t j

#print axioms ev_mod
#print axioms grid_mod
#print axioms seed_nonzero
#print axioms all_grid_guard_nonzero
#print axioms guard_exact
#print axioms native_grid_nonzero

variable {R:Type}[CommRing R]
def ci (n:Int):R:=@IntCast.intCast R Ring.intCast n
def evR (y:Fin 4→R):Expr→R
 | .c n=>ci n
 | .y j=>y j
 | .add a b=>evR y a+evR y b
 | .sub a b=>evR y a-evR y b
 | .mul a b=>evR y a*evR y b
theorem ev_cast (y:Fin 4→Int)(e:Expr):
 (ci (ev y e):R)=evR (fun j=>ci (y j)) e:=by
 induction e with
 | c n=>rfl
 | y j=>rfl
 | add a b ha hb=>
   change ci (ev y a+ev y b)=_
   rw [show (ci (ev y a+ev y b):R)=ci (ev y a)+ci (ev y b) from Ring.intCast_add _ _,ha,hb]
   rfl
 | sub a b ha hb=>
   change ci (ev y a-ev y b)=_
   rw [show (ci (ev y a-ev y b):R)=ci (ev y a)-ci (ev y b) from Ring.intCast_sub _ _,ha,hb]
   rfl
 | mul a b ha hb=>
   change ci (ev y a*ev y b)=_
   rw [show (ci (ev y a*ev y b):R)=ci (ev y a)*ci (ev y b) from Ring.intCast_mul _ _,ha,hb]
   rfl

def fieldGuard (y:Fin 4→R)(j:Fin 6):R:=
 match j.val with
 |0=>y 0*y 1-1
 |1=>y 0^2-2*y 2*y 0+1
 |2=>(2+y 3)*y 0^2+(2-y 3)
 |3=>1-2*y 2*y 1+y 1^2
 |4=>(2+y 3)+(2-y 3)*y 1^2
 |_ => (-2*y 3)^2+4*(2-y 3)*(2+y 3)*y 2^2

theorem guard_field_exact (y:Fin 4→R)(j:Fin 6):
 evR y (guard j)=fieldGuard y j:=by
 have H1:(ci (1:Int):R)=1:=Ring.intCast_ofNat 1
 have H2:(ci (2:Int):R)=2:=Ring.intCast_ofNat 2
 have H4:(ci (4:Int):R)=4:=Ring.intCast_ofNat 4
 have Hm:(ci (-2:Int):R)= -2:=by
   change @IntCast.intCast R Ring.intCast (-(2:Int))=_
   exact (Ring.intCast_neg (α:=R) (2:Int)).trans (congrArg Neg.neg H2)
 have J:j.val=0∨j.val=1∨j.val=2∨j.val=3∨j.val=4∨j.val=5:=by omega
 rcases J with h|h|h|h|h|h <;> simp [guard,fieldGuard,sq,evR,h,H1,H2,H4,Hm] <;> grind

theorem all_grid_field_guards (hinj:Function.Injective (ci (R:=R)))(t:Nat→Int)(j:Fin 6):
 fieldGuard (R:=R) (fun k=>ci (grid t k)) j≠0:=by
 intro hz
 have H:=ev_cast (R:=R) (grid t) (guard j)
 rw [guard_field_exact] at H
 have H0:=H.trans hz
 have E:(ci (0:Int):R)=0:=Ring.intCast_zero
 have N:=hinj (H0.trans E.symm)
 exact all_grid_guard_nonzero t j N

#print axioms ev_cast
#print axioms guard_field_exact
#print axioms all_grid_field_guards
end RR1296D3GridPairGuardCore
