
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace GammaActualActiveFloor
open Polynomial
variable {K : Type*} [CommRing K]
noncomputable def norm3 (P A B Cc : K[X]) := A^3+P*(B^3+P*Cc^3)-3*P*A*B*Cc
noncomputable def cubeErr {S : Type*} [CommRing S] (x dy q : S) :=
    3*x^2*dy+3*q*x*dy^2+q^2*dy^3
theorem cube_center {S : Type*} [CommRing S] (x dy q : S) :
    (x+q*dy)^3=x^3+q*cubeErr x dy q := by unfold cubeErr; ring
theorem remMk (D p : K[X]) (hD : D.Monic) :
    AdjoinRoot.mk D (p%ₘD)=AdjoinRoot.mk D p :=
  AdjoinRoot.mk_leftInverse hD (AdjoinRoot.mk D p)
theorem remC (D p : K[X]) (hD : D.Monic) (q : K) :
    (C q*p)%ₘD=C q*(p%ₘ D) := by
  let r := AdjoinRoot.mk D
  let m := AdjoinRoot.modByMonicHom hD
  change m (r (C q*p))= C q * m (r p)
  rw [map_mul,AdjoinRoot.mk_C]
  have h : AdjoinRoot.of D q * r p = q • r p := by
    rw [Algebra.smul_def]
    rfl
  rw [h,m.map_smul,Polynomial.smul_eq_C_mul]
theorem remEqual (D p q : K[X]) (hD : D.Monic) (h : AdjoinRoot.mk D p=AdjoinRoot.mk D q) :
    p%ₘ D=q%ₘ D := by
  simpa only [AdjoinRoot.modByMonicHom_mk] using congrArg (AdjoinRoot.modByMonicHom hD) h
theorem actual_onfiber_N (P A B Cc D z u v : K[X]) (hD : D.Monic) (q : K)
    (hz : (z^3-P)%ₘ D=C q*v)
    (hu : (A+B*z+Cc*z^2)%ₘ D=C q*u) :
    let E := (u*((A+B*z+Cc*z^2)^2-3*(A*B*z+A*Cc*z^2+B*Cc*z^3))
          -v*(B^3+(z^3+P)*Cc^3-3*A*B*Cc))%ₘ D
    (norm3 P A B Cc)%ₘ D=C q*E := by
  dsimp only
  let φ := AdjoinRoot.mk D
  have hh := congrArg φ hz
  rw [remMk D _ hD,map_sub,map_pow,map_mul] at hh
  have gg := congrArg φ hu
  rw [remMk D _ hD] at gg
  simp only [map_add,map_mul,map_pow] at gg
  have hg : φ (norm3 P A B Cc) = φ (C q*(u*((A+B*z+Cc*z^2)^2-3*(A*B*z+A*Cc*z^2+B*Cc*z^3))
          -v*(B^3+(z^3+P)*Cc^3-3*A*B*Cc))) := by
    unfold norm3
    simp only [map_add,map_mul,map_pow,map_sub,map_ofNat]
    linear_combination
      ((φ A+φ B*φ z+φ Cc*φ z^2)^2-3*(φ A*φ B*φ z+φ A*φ Cc*φ z^2+φ B*φ Cc*φ z^3))*gg-
      ((φ B)^3+((φ z)^3+φ P)*(φ Cc)^3-3*φ A*φ B*φ Cc)*hh
  rw [remEqual D _ _ hD hg,remC D _ hD]

theorem actual_remove_fibre (D H G N err target inv e : K[X]) (hD : D.Monic) (q : K)
    (hN : N=H*G+C q*err) (hT : N%ₘD=C q*target)
    (hI : (inv*H)%ₘD=(1+C q*e)%ₘD) :
    let E := (inv*(target-err)-G*e)%ₘ D
    let Q := G/ₘ D
    (G%ₘ D=C q*E) ∧ N=(H*D)*Q+C q*(err+H*E) := by
  dsimp only
  let φ := AdjoinRoot.mk D
  have ht := congrArg φ hT
  rw [remMk D _ hD,hN,map_add,map_mul,map_mul,map_mul] at ht
  have hi := congrArg φ hI
  rw [remMk D _ hD,remMk D _ hD,map_mul,map_add,map_one,map_mul] at hi
  have h : φ G=φ (C q*(inv*(target-err)-G*e)) := by
    simp only [map_mul,map_sub]
    linear_combination φ inv*ht-φ G*hi
  have hrem := remEqual D _ _ hD h
  rw [remC D _ hD] at hrem
  refine ⟨hrem,?_⟩
  have hG := modByMonic_add_div G D
  rw [hrem] at hG
  linear_combination -H*hG + hN

theorem map_cubeErr {S T : Type*} [CommRing S] [CommRing T] (e : S→+*T) (x d q : S) :
    e (cubeErr x d q)=cubeErr (e x) (e d) (e q) := by
  simp only [cubeErr,map_add,map_mul,map_pow,map_ofNat]
theorem actual_project_Z (D P A B Cc E inv e dy : K[X]) (hD : D.Monic) (q : K)
    (hN : (norm3 P A B Cc)%ₘ D=C q*E)
    (hI : (inv*(B^2-A*Cc))%ₘD=(1+C q*e)%ₘD) :
    let Z0 := (inv*(P*Cc^2-A*B))%ₘ D
    let Z := Z0+C q*dy
    let Er := (inv^3*(P*Cc^3-B^3)*E+P*cubeErr 1 e (C q)+cubeErr Z0 dy (C q))%ₘ D
    (Z^3-P)%ₘD=C q*Er := by
  dsimp only
  let φ := AdjoinRoot.mk D
  let p := φ P
  let a := φ A
  let b := φ B
  let c := φ Cc
  let inv0 := φ inv
  let t := φ (C q)
  let ee := φ e
  let d := φ dy
  let z := inv0*(p*c^2-a*b)
  have h0 := congrArg φ hN
  rw [remMk D _ hD] at h0
  unfold norm3 at h0
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat] at h0
  change a^3+p*(b^3+p*c^3)-3*p*a*b*c=t*φ E at h0
  have hi := congrArg φ hI
  rw [remMk D _ hD,remMk D _ hD,map_mul,map_add,map_one,map_mul,map_sub,map_pow] at hi
  change inv0*(b^2-a*c)=1+t*ee at hi
  have hz : (z+t*d)^3-p=t*(inv0^3*(p*c^3-b^3)*φ E+p*cubeErr 1 ee t+cubeErr z d t) := by
    rw [cube_center]
    unfold z cubeErr
    linear_combination (inv0^3*(p*c^3-b^3))*h0 +
      p*((inv0*(b^2-a*c))^2+(inv0*(b^2-a*c))*(1+t*ee)+(1+t*ee)^2)*hi

  let Z0 := (inv*(P*Cc^2-A*B)) %ₘ D
  have hZ0 : φ Z0 = z := by
    change φ ((inv*(P*Cc^2-A*B)) %ₘ D)=_
    rw [remMk D _ hD,map_mul,map_sub,map_mul,map_pow,map_mul]
  have hg : φ ((Z0+C q*dy)^3-P)=
      φ (C q*(inv^3*(P*Cc^3-B^3)*E+P*cubeErr 1 e (C q)+cubeErr Z0 dy (C q))) := by
    simp only [map_sub,map_pow,map_add,map_mul,map_cubeErr,map_one,hZ0]
    exact hz
  rw [remEqual D _ _ hD hg,remC D _ hD]
#print axioms GammaActualActiveFloor.actual_onfiber_N
#print axioms GammaActualActiveFloor.actual_remove_fibre
#print axioms GammaActualActiveFloor.actual_project_Z

structure Active (K : Type*) [CommRing K] where
  D : K[X]
  z : K[X]
  u : K[X]
  v : K[X]
  inv : K[X]
  e : K[X]
structure State (K : Type*) [CommRing K] where
  H : K[X]
  G : K[X]
  err : K[X]
noncomputable def target (P A B Cc : K[X]) (s : Active K) : K[X] :=
  (s.u*((A+B*s.z+Cc*s.z^2)^2-3*(A*B*s.z+A*Cc*s.z^2+B*Cc*s.z^3))-
   s.v*(B^3+(s.z^3+P)*Cc^3-3*A*B*Cc))%ₘ s.D
noncomputable def activeStep (P A B Cc : K[X]) (s : Active K) (st : State K) : State K :=
   let E := (s.inv*(target P A B Cc s-st.err)-st.G*s.e)%ₘ s.D
   ⟨st.H*s.D,st.G/ₘ s.D,st.err+st.H*E⟩
noncomputable def activeFold (P A B Cc : K[X]) (ls : List (Active K)) (st : State K) : State K :=
   ls.foldl (fun a s => activeStep P A B Cc s a) st
def legal (P A B Cc : K[X]) (q : K) (st : State K) : List (Active K)→Prop
  | [] => True
  | s::ls =>
      s.D.Monic ∧ (s.z^3-P)%ₘ s.D=C q*s.v ∧
      (A+B*s.z+Cc*s.z^2)%ₘ s.D=C q*s.u ∧
      (s.inv*st.H)%ₘ s.D=(1+C q*s.e)%ₘ s.D ∧ legal P A B Cc q (activeStep P A B Cc s st) ls
theorem actual_active_fold (P A B Cc : K[X]) (q : K) (st : State K) (ls : List (Active K))
    (h0 : norm3 P A B Cc=st.H*st.G+C q*st.err) (hL : legal P A B Cc q st ls) :
    let out := activeFold P A B Cc ls st
    norm3 P A B Cc=out.H*out.G+C q*out.err := by
  dsimp only
  induction ls generalizing st with
  | nil => exact h0
  | cons s ls ih =>
    change norm3 P A B Cc=(activeFold P A B Cc ls (activeStep P A B Cc s st)).H*
      (activeFold P A B Cc ls (activeStep P A B Cc s st)).G+
      C q*(activeFold P A B Cc ls (activeStep P A B Cc s st)).err
    obtain ⟨hm,hz,hu,hI,hnext⟩ := hL
    have hT := actual_onfiber_N P A B Cc s.D s.z s.u s.v hm q hz hu
    have h1 := actual_remove_fibre s.D st.H st.G (norm3 P A B Cc) st.err
      (target P A B Cc s) s.inv s.e hm q h0 hT hI
    exact ih _ (h1.2) hnext
#print axioms GammaActualActiveFloor.actual_active_fold
end GammaActualActiveFloor
