import Lean
namespace D6CubicDetCore
variable {R : Type} [Lean.Grind.CommRing R]
def step (c b a x y z : R) : R × R × R :=
  (a*z,x-b*z,y+c*z)
def detG (c b a x y z : R) : R :=
  let (u,v,w) := step c b a x y z
  let (j,k,l) := step c b a u v w
  x*(v*l-k*w)-u*(y*l-k*z)+j*(y*w-v*z)
theorem det_split (p q r x y z : R) :
    detG (p+q+r) (p*q+p*r+q*r) (p*q*r) x y z =
      (x+y*p+z*p*p)*(x+y*q+z*q*q)*(x+y*r+z*r*r) := by
  unfold detG step
  dsimp
  grind
#print axioms det_split
def evaluate (p : R) (v : R × R × R) : R :=
  v.1+v.2.1*p+v.2.2*p*p
def xstep (c b a : R) (v : R × R × R) : R × R × R :=
  step c b a v.1 v.2.1 v.2.2
theorem xstep_eval (p q r : R) (v : R × R × R) :
    evaluate p (xstep (p+q+r) (p*q+p*r+q*r) (p*q*r) v) =
      p * evaluate p v := by
  unfold evaluate xstep step
  dsimp
  grind
def reduced (c b a t : R) : List R → R × R × R
  | [] => (0,0,0)
  | k::ks =>
    let v := xstep c b a (reduced c b a t ks)
    (k+t*v.1,t*v.2.1,t*v.2.2)
def horner (p t : R) : List R → R
  | [] => 0
  | k::ks => k + (t*p)*horner p t ks
theorem reduced_eval (p q r t : R) (ks : List R) :
  evaluate p (reduced (p+q+r) (p*q+p*r+q*r) (p*q*r) t ks) =
    horner p t ks := by
  induction ks with
  | nil => simp [reduced, evaluate, horner]; grind
  | cons k ks ih =>
      simp only [reduced, horner]
      have h := xstep_eval p q r (reduced (p+q+r) (p*q+p*r+q*r) (p*q*r) t ks)
      unfold evaluate at *
      dsimp at *
      grind
#print axioms xstep_eval
#print axioms reduced_eval
def normPoly (c b a t : R) (ks : List R) : R :=
  let v := reduced c b a t ks
  detG c b a v.1 v.2.1 v.2.2
theorem norm_horner (p q r t : R) (ks : List R) :
  normPoly (p+q+r) (p*q+p*r+q*r) (p*q*r) t ks =
    horner p t ks * horner q t ks * horner r t ks := by
  unfold normPoly
  rw [det_split]
  change evaluate p _ * evaluate q _ * evaluate r _ = _
  rw [reduced_eval]
  have h1 : p+q+r=q+p+r := by grind
  have h2 : p*q+p*r+q*r=q*p+q*r+p*r := by grind
  have h3 : p*q*r=q*p*r := by grind
  have h4 : p+q+r=r+p+q := by grind
  have h5 : p*q+p*r+q*r=r*p+r*q+p*q := by grind
  have h6 : p*q*r=r*p*q := by grind
  have hq := reduced_eval q p r t ks
  rw [← h1, ← h2, ← h3] at hq
  have hr := reduced_eval r p q t ks
  rw [← h4, ← h5, ← h6] at hr
  rw [hq,hr]
#print axioms norm_horner
def rp (x : R) : Nat → R
  | 0 => 1
  | n+1 => x * rp x n
def powerSum3 (p q r : R) (n : Nat) : R :=
  rp p n + rp q n + rp r n
def traceStep (c b a : R) (v : R × R × R) : R × R × R :=
  (v.2.1,v.2.2,c*v.2.2-b*v.2.1+a*v.1)
def traceState (c b a : R) : Nat → R × R × R
  | 0 => (3,c,c*c-2*b)
  | n+1 => traceStep c b a (traceState c b a n)
theorem traceState_split (p q r : R) (n : Nat) :
  traceState (p+q+r) (p*q+p*r+q*r) (p*q*r) n =
    (powerSum3 p q r n,powerSum3 p q r (n+1),powerSum3 p q r (n+2)) := by
  induction n with
  | zero =>
    unfold traceState powerSum3
    simp only [rp]
    congr 1
    · grind
    · congr 1 <;> grind
  | succ n ih =>
    simp only [traceState, ih, traceStep]
    congr 1
    congr 1
    unfold powerSum3
    simp only [rp]
    grind
#print axioms traceState_split
def padd (u v : R × R) : R × R := (u.1+v.1,u.2+v.2)
def psub (u v : R × R) : R × R := (u.1-v.1,u.2-v.2)
def pmul (r : R) (u v : R × R) : R × R :=
  (u.1*v.1,u.1*v.2+u.2*v.1+r*u.2*v.2)
def total (r : R) (u : R × R) : R := u.1+r*u.2
def pairTraceNext (r c B a : R) (u v w : R × R) : R × R :=
   (c*w.1,c*w.2-B*total r v+a*total r u)
theorem sourcePairTraceNext_eq (r c B a : R) (u v w : R × R) :
  pairTraceNext r c B a u v w =
  padd (psub (pmul r (c,0) w) (pmul r (0,B) v)) (pmul r (0,a) u) := by
  unfold pairTraceNext padd psub pmul total
  dsimp
  congr 1 <;> grind
theorem sourcePairSeed2_eq (r c B : R) :
  ((c*c,-2*B) : R × R) =
  psub (pmul r (c,0) (c,0)) (pmul r (2,0) (0,B)) := by
  unfold psub pmul
  dsimp
  congr 1 <;> grind
theorem pair_mul_assoc (r : R) (u v w : R × R) :
  pmul r (pmul r u v) w=pmul r u (pmul r v w) := by
  unfold pmul
  dsimp
  congr 1 <;> grind
theorem pair_total_mul (r : R) (u v : R × R) :
  total r (pmul r u v) = total r u*total r v := by
  unfold total pmul
  dsimp
  grind
theorem pair_left_distrib (r : R) (u v w : R × R) :
  pmul r u (padd v w) = padd (pmul r u v) (pmul r u w) := by
  unfold pmul padd
  dsimp
  congr 1 <;> grind
#print axioms sourcePairTraceNext_eq
#print axioms sourcePairSeed2_eq
#print axioms pair_mul_assoc
#print axioms pair_total_mul
#print axioms pair_left_distrib
end D6CubicDetCore
