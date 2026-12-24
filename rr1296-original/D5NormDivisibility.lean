import D5NormUnitH
namespace D5NormDivisibility
variable {R:Type*}[CommRing R]

def N (d a b c:R):R:=a^3+d*b^3+d^2*c^3-3*d*a*b*c

/-- Two normalized actual components of N_theta(Vf+jg). -/
def NR (U V d r a e g b s:R):R:=
  V*N d r a e-3*U*(r*g^2+d*a*b^2+d^2*e*s^2-d*(r*b*s+a*g*s+e*g*b))
def NI (U V d r a e g b s:R):R:=
  3*V*(r^2*g+d*a^2*b+d^2*e^2*s-d*(g*a*e+r*b*e+r*a*s))-U*N d g b s

/-- Original §3 cubic norm numerator has real coefficient divisible
    by V² and j coefficient divisible by V, as polynomial identities. -/
theorem actual_norm_V_factors (U V d r a e g b s j:R)(hj:j^2= -U*V):
    N d (V*r+j*g) (V*a+j*b) (V*e+j*s)=
      V^2*NR U V d r a e g b s+j*V*NI U V d r a e g b s:=by
  unfold N NR NI
  simp only [N]
  linear_combination
    (3*V*(r*g^2+d*a*b^2+d^2*e*s^2-d*(r*b*s+a*g*s+e*g*b))+
      j*(g^3+d*b^3+d^2*s^3-3*d*g*b*s)) * hj

/-- Dividing by cVH in the original formula does not require V²
    as a new denominator once the fixed polynomial factors are exposed. -/
theorem phase_cross_factor (U V d r a e g b s j c H t h:R)(hj:j^2= -U*V)
    (hcross:(V*NR U V d r a e g b s+j*NI U V d r a e g b s)=c*H*(t+j*h)):
    N d (V*r+j*g) (V*a+j*b) (V*e+j*s)=c*V*H*(t+j*h):=by
  rw [actual_norm_V_factors U V d r a e g b s j hj]
  linear_combination V*hcross

#print axioms actual_norm_V_factors
#print axioms phase_cross_factor
end D5NormDivisibility
