import D6Tag1BasisAndPack
import D6FCofRaw
set_option linter.all false
namespace D6Tag1CofactorPoint
open GammaActualRawAST.Cof137
variable {K : Type*} [CommRing K]
def actualErr (r d δ k P Y Z L M mu sig lam b c B A Q1 Q2 Q3 Q4 Q5 Q6 : K) : K :=
  let aa := (r*P)^3+k*(r*Z)^3
  let ab := -3*d*r*r*(P*P*L+k*Z*Z*M)
  let ac := 3*d*d*r*(P*L*L+k*Z*M*M)
  let ad := -d^3*(L^3+k*M^3)
  (aa*mu+ab*sig)*Q1+ac*sig*Q2+ad*sig*Q3+
    d*((lam-c*b)*Q4+b*Q5+(r*B*b-c*lam)*Q6)
set_option maxHeartbeats 700000 in
theorem actual_point_ideal_residual
    (r q δ k P Y Z L M mu sig lam b t2 t3 Q1 Q2 Q3 Q4 Q5 Q6 : K)
    (h1 : mu^2-δ*lam^2=q*Q1) (h2 : mu*sig-δ*lam*b=q*Q2) (h3 : sig^2-δ*b^2=q*Q3)
    (h4 : lam*mu-b*t2=q*Q4) (h5 : lam*t2-b*t3=q*Q5) (h6 : lam*sig-b*mu=q*Q6)
    (ht3 : let d1:=r^2*δ*(P^3+k*Z^3)-Y^2*Z
           let c:=3*r^2*δ*(L*P^2+k*M*Z^2)-Y^2*M
           let B:=δ*(3*r*(P*L^2+k*Z*M^2))*d1
           let A:=(L^3+k*M^3)*δ*r*d1*d1
           t3=c*t2-r*B*mu+r*A*sig) :
    let d1:=r^2*δ*(P^3+k*Z^3)-Y^2*Z
    let d:=r*d1
    let c:=3*r^2*δ*(L*P^2+k*M*Z^2)-Y^2*M
    let B:=δ*(3*r*(P*L^2+k*Z*M^2))*d1
    let A:=(L^3+k*M^3)*δ*r*d1*d1
    (r*P*mu-d*L*sig)^3+k*(r*Z*mu-d*M*sig)^3-(Y*lam)^2*(r*Z*mu-d*M*sig)=
      q*actualErr r d δ k P Y Z L M mu sig lam b c B A Q1 Q2 Q3 Q4 Q5 Q6 := by
  dsimp only at *
  let d1:=r^2*δ*(P^3+k*Z^3)-Y^2*Z
  let d:=r*d1
  let c:=3*r^2*δ*(L*P^2+k*M*Z^2)-Y^2*M
  let B:=δ*(3*r*(P*L^2+k*Z*M^2))*d1
  let A:=(L^3+k*M^3)*δ*r*d1*d1
  change t3=c*t2-r*B*mu+r*A*sig at ht3
  change (r*P*mu-d*L*sig)^3+k*(r*Z*mu-d*M*sig)^3-(Y*lam)^2*(r*Z*mu-d*M*sig)=
      q*actualErr r d δ k P Y Z L M mu sig lam b c B A Q1 Q2 Q3 Q4 Q5 Q6
  unfold actualErr
  linear_combination
      ((r*P)^3+k*(r*Z)^3)*mu*h1+(-3*d*r*r*(P*P*L+k*Z*Z*M))*sig*h1+
      (3*d*d*r*(P*L*L+k*Z*M*M))*sig*h2+(-d^3*(L^3+k*M^3))*sig*h3+
      d*(lam-c*b)*h4+d*b*h5+d*(r*B*b-c*lam)*h6+
      d*b^2*ht3
theorem integral_tower_scaling (q k x y z E : K)
    (h : x^3+k*z^3-y*y*z=q*E) :
    (16*x)^3+k*(16*z)^3-(16*y)^2*(16*z)=q*(16^3*E) := by
  linear_combination 4096*h
#print axioms integral_tower_scaling
#print axioms actual_point_ideal_residual
end D6Tag1CofactorPoint

