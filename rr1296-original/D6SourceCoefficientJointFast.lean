import D6SourceCoefficientBalancedJoint
namespace D6ActualAtlasJoin
variable {R:Type}[CommRing R]
def crossFast (p sum prod:R):R:=
 let s2:=sum*sum
 let r:=p*prod
 prod*(s2*(6*s2-9*r)+2*r*r)
def jointFast (x y:Quad R):Quad R:=
 let n:=x.n;let m:=y.n
 let p:=n*m
 let n2:=n*n;let m2:=m*m
 let h:=m*x.h+n*y.h
 let s:=m*x.s+n*y.s
 let z:=m2*x.z+n2*y.z
 let q:=m2*m2*m*x.q+n2*n2*n*y.q+12*p*x.z*y.z*z+
   crossFast p h (x.h*y.h)-crossFast p s (x.s*y.s)
 ⟨p,h,s,z,q⟩
theorem jointFast_eq (x y:Quad R):jointFast x y=joint x y:=by
 cases x;cases y
 simp only [jointFast,joint,Quad.mk.injEq,crossFast]
 constructor
 · trivial
 constructor
 · trivial
 constructor
 · trivial
 constructor
 · trivial
 · ring
def pairRoundFast : List (Quad R)→ List (Quad R)
 | x::y::xs=>jointFast x y::pairRoundFast xs
 | xs=>xs
theorem pairRoundFast_eq (xs:List (Quad R)):pairRoundFast xs=pairRound xs:=by
 induction xs using pairRoundFast.induct with
 | case1 x y xs ih=>simp only [pairRoundFast,pairRound,ih,jointFast_eq]
 | case2 xs h=>
   cases xs with
   | nil=>rfl
   | cons x xs=>cases xs with
     | nil=>rfl
     | cons y ys=>exact False.elim (h x y ys rfl)
def pairRoundsFast : Nat→List (Quad R)→List (Quad R)
 | 0,xs=>xs
 | k+1,xs=>pairRoundsFast k (pairRoundFast xs)
theorem pairRoundsFast_eq (k:Nat)(xs:List (Quad R)):
 pairRoundsFast k xs=pairRounds k xs:=by
 induction k generalizing xs with
 | zero=>rfl
 | succ k ih=>rw [pairRoundsFast,pairRounds,ih,pairRoundFast_eq]
def balancedFast (xs:List (Quad R)):Quad R:=
 let r:=pairRoundsFast 11 xs
 r.headD neutral
theorem balancedFast_eq (xs:List (Quad R))(h:xs.length=1296):
 balancedFast xs=xs.foldl joint neutral:=by
 unfold balancedFast
 rw [pairRoundsFast_eq]
 have hh:=balanced_length1296 xs h
 have he:=pairRounds_fold 11 xs (neutral:Quad R)
 cases hc:pairRounds 11 xs with
 | nil=>simp [hc] at hh
 | cons x xs'=>
    have hx:xs'=[]:=by simpa [hc] using hh
    subst xs'
    simpa [hc,actual_joint_neutral_left] using he
#print axioms jointFast_eq
#print axioms pairRoundFast_eq
#print axioms pairRoundsFast_eq
#print axioms balancedFast_eq
end D6ActualAtlasJoin




