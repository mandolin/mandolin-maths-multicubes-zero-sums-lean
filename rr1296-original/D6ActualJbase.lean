import D6Tag1CofactorPoint
set_option linter.all false
namespace D6ActualJbase
variable {K : Type*} [CommRing K]
structure QPair (K : Type*) where
  lo : K
  hi : K
def qmul (δ : K) (x y : QPair K) : QPair K :=
  ⟨x.lo*y.lo+δ*x.hi*y.hi,x.lo*y.hi+x.hi*y.lo⟩
def step (δ : K) (U x : QPair K) : K := U.lo*x.lo-δ*U.hi*x.hi
def qnorm (δ : K) (U : QPair K) : K := U.lo^2-δ*U.hi^2
def errStep (δ : K) (U X Y Z W E : QPair K) : K :=
  U.lo*E.lo-δ*(X.hi*Y.hi-Z.hi*W.hi)
theorem actual_jbase_phase_step (δ : K) (U X Y Z W E : QPair K)
    (h : (qmul δ X Y).lo-(qmul δ Z W).lo=(qmul δ U E).lo)
    (hx : (qmul δ X Y).hi-(qmul δ Z W).hi=(qmul δ U E).hi) :
    step δ U X*step δ U Y-step δ U Z*step δ U W=qnorm δ U*errStep δ U X Y Z W E := by
  unfold qmul at h hx
  dsimp only at h hx
  unfold step qnorm errStep
  linear_combination U.lo^2*h-δ*U.lo*U.hi*hx
theorem actual_jbase_complex_step (U X Y Z W E : QPair K)
    (h0 : (qmul (-1) X Y).lo-(qmul (-1) Z W).lo=(qmul (-1) U E).lo)
    (h1 : (qmul (-1) X Y).hi-(qmul (-1) Z W).hi=(qmul (-1) U E).hi) :
    (U.lo*X.lo+U.hi*X.hi)*(U.lo*Y.lo+U.hi*Y.hi)-
      (U.lo*Z.lo+U.hi*Z.hi)*(U.lo*W.lo+U.hi*W.hi)=
      (U.lo^2+U.hi^2)*(U.lo*E.lo+X.hi*Y.hi-Z.hi*W.hi) := by
  have H := actual_jbase_phase_step (-1) U X Y Z W E h0 h1
  unfold step qnorm errStep at H
  linear_combination H
structure Cub (K : Type*) where
  c0 : K
  c1 : K
  c2 : K
def cmul (x y : Cub K) : Cub K :=
  ⟨x.c0*y.c0+2*(x.c1*y.c2+x.c2*y.c1),x.c0*y.c1+x.c1*y.c0+2*x.c2*y.c2,
    x.c0*y.c2+x.c1*y.c1+x.c2*y.c0⟩
def cnorm (N : Cub K) : K := N.c0^3+2*N.c1^3+4*N.c2^3-6*N.c0*N.c1*N.c2
def cAdj0 (N : Cub K) := N.c0^2-2*N.c1*N.c2
def cAdj1 (N : Cub K) := 2*N.c2^2-N.c0*N.c1
def cAdj2 (N : Cub K) := N.c1^2-N.c0*N.c2
def cNu (N x : Cub K) : K := cAdj0 N*x.c0+2*cAdj2 N*x.c1+2*cAdj1 N*x.c2
def quad (N x y : Cub K) : K :=
  2*N.c1*x.c1*y.c1-2*N.c0*(x.c1*y.c2+x.c2*y.c1)+4*N.c2*x.c2*y.c2
def cJbase (N X Y Z W E : Cub K) : K := cAdj0 N*E.c0+quad N X Y-quad N Z W
set_option maxHeartbeats 500000 in
theorem actual_jbase_cubic_end (N X Y Z W E : Cub K)
    (h0 : (cmul X Y).c0-(cmul Z W).c0=(cmul N E).c0)
    (h1 : (cmul X Y).c1-(cmul Z W).c1=(cmul N E).c1)
    (h2 : (cmul X Y).c2-(cmul Z W).c2=(cmul N E).c2) :
    cNu N X*cNu N Y-cNu N Z*cNu N W=cnorm N*cJbase N X Y Z W E := by
  unfold cmul at h0 h1 h2
  dsimp only at h0 h1 h2
  unfold cNu cnorm cJbase quad cAdj0 cAdj1 cAdj2
  linear_combination (N.c0^2-2*N.c1*N.c2)^2*h0+
    2*(N.c0^2-2*N.c1*N.c2)*(N.c1^2-N.c0*N.c2)*h1+
    2*(N.c0^2-2*N.c1*N.c2)*(2*N.c2^2-N.c0*N.c1)*h2
theorem actual_Q_no_div (r q : K) (N X Y Z W E : Cub K)
    (hr : cnorm N=r*q)
    (h0 : (cmul X Y).c0-(cmul Z W).c0=(cmul N E).c0)
    (h1 : (cmul X Y).c1-(cmul Z W).c1=(cmul N E).c1)
    (h2 : (cmul X Y).c2-(cmul Z W).c2=(cmul N E).c2) :
    cNu N X*cNu N Y-cNu N Z*cNu N W=q*(r*cJbase N X Y Z W E) := by
  rw [actual_jbase_cubic_end N X Y Z W E h0 h1 h2,hr]
  ring
#print axioms actual_jbase_phase_step
#print axioms actual_jbase_complex_step
#print axioms actual_Q_no_div
end D6ActualJbase
