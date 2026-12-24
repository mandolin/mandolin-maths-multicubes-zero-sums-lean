import D5AtlasRawJointSeed
import D5AtlasRawSecondPrepare
namespace D5AtlasRawCubicChain
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawLocalTwo D5AtlasRawJointSeed D5RayMove
variable {R:Type*}[CommRing R]
/-- Universal integral cubic identity for a homogeneous affine line. -/
theorem cubic_expand (A P:Fin 5→R)(d q:R):
    cube (fun i=>d*P i-q*A i)=d^3*cube P-3*d^2*q*polar P A+3*d*q^2*polar A P-q^3*cube A:=by
  unfold cube polar
  ring
def L1 (a b:R):Fin 5→R:=![a,-a,b,-b,0]
def L2 (B a k:R):Fin 5→R:=![a,B*k,-a,0,-(B*k)]
theorem L1_cube (a b:R):cube (L1 a b)=0:=by simp [cube,L1];ring
theorem L2_cube (B a k:R):cube (L2 B a k)=0:=by simp [cube,L2];ring
theorem first_matches (P:Fin 5→R)(a b:R):rawFirst P a b=secant (L1 a b) P:=by
  funext i;fin_cases i <;> simp [rawFirst,D5RayFirstGCDBox.Yscaled,L1,secant,polar] <;> ring
theorem first_true (P:Fin 5→R)(a b:R)(hP:cube P=0):cube (rawFirst P a b)=0:=by
  rw [first_matches]
  exact secant_cubic _ _ (L1_cube a b) hP
def D2 (Q:Fin 5→R)(a k:R):R:=a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2
def J2 (Q:Fin 5→R)(a k:R):R:=(Q 0-Q 2)*a+(Q 1+Q 4)*(Q 1-Q 4)*k
theorem second_line (Q:Fin 5→R)(a k:R):
    secondW Q a k=fun i=>D2 Q a k*Q i-J2 Q a k*L2 (Q 0+Q 2) a k i:=by
  funext i;fin_cases i <;> simp [D2,J2,L2,secondW]
theorem second_polarD (Q:Fin 5→R)(a k:R):
    polar (L2 (Q 0+Q 2) a k) Q=(Q 0+Q 2)*D2 Q a k:=by
  simp [polar,L2,D2];ring
theorem second_polarJ (Q:Fin 5→R)(a k:R):
    polar Q (L2 (Q 0+Q 2) a k)=(Q 0+Q 2)*J2 Q a k:=by
  simp [polar,L2,J2];ring
/-- The actual divided second formula is polynomial and works even B=0.
    No cancellation of an unverified nonzero divisor. -/
theorem second_identity (Q:Fin 5→R)(a k:R):
    cube (secondW Q a k)=D2 Q a k^3*cube Q:=by
  rw [second_line,cubic_expand,second_polarD,second_polarJ,L2_cube]
  ring
theorem two_true (P:Fin 5→R)(a b a2 k2:R)(hP:cube P=0):cube (rawTwo P a b a2 k2)=0:=by
  unfold rawTwo
  rw [second_identity,first_true P a b hP,mul_zero]
theorem seed_two_true (P:Fin 5→R)(c r w a b a2 k2:R)(hP:cube P=0):cube (seedTwo P c r w a b a2 k2)=0:=by
  unfold seedTwo
  exact two_true _ _ _ _ _ (seed_secant_cubic _ _ _ _ hP)
#print axioms cubic_expand
#print axioms first_matches
#print axioms first_true
#print axioms second_identity
#print axioms two_true
#print axioms seed_two_true
end D5AtlasRawCubicChain

