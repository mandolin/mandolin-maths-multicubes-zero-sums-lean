
import D6ActualActive
import D6ActualLowerTerminal
namespace GammaActualLowerPortalJoined
open Polynomial GammaActualActiveFloor GammaActualLowerTerminal
variable {K : Type*} [CommRing K]
noncomputable def monicDen (a q : K) (G ζ : K[X]) := C a*G+C q*ζ
noncomputable def denErr (t ell : K) (H G ζ err : K[X]) :=
    err-H*(C t*G+C ell*ζ)
theorem actual_prescale_from_active (H G ζ err N : K[X]) (q a ell t : K)
    (h0 : N=H*G+C q*err) (ht : a*ell=1+q*t)
    (hm : (monicDen a q G ζ).Monic) :
    N%ₘ(monicDen a q G ζ)=C q*((denErr t ell H G ζ err)%ₘ(monicDen a q G ζ)) := by
  let D := monicDen a q G ζ
  have h1 : C a*C ell=1+C q*C t := by
    simpa only [map_mul,map_add,map_one] using congrArg (C:K→+*K[X]) ht
  have hN : N=(H*C ell)*D+C q*denErr t ell H G ζ err := by
    unfold D monicDen denErr
    linear_combination h0-H*G*h1
  have h : AdjoinRoot.mk D N=AdjoinRoot.mk D (C q*denErr t ell H G ζ err) := by
    rw [hN]
    simp
  rw [remEqual D _ _ hm h,remC D _ hm]

theorem actual_terminal_rescale_and_center (D Z E dx dy : K[X]) (q eps h t : K)
    (hm : D.Monic) (heps : eps^6=1) (hh : 6*h=1+q*t)
    (h0 : (Z^3-P)%ₘD=C q*E)
    (hF : (C h^18*(change36 eps D-36^9*X^9)+X^9).Monic)
    (hDD : (C h^18*(change36 eps D-36^9*X^9)+X^9+C q*dx).Monic) :
    let Q := C q
    let H := C h
    let T := C t
    let DXL := change36 eps D-36^9*X^9
    let ZX := change36 eps Z
    let RX := change36 eps ((Z^3-P)/ₘ D)
    let EX := change36 eps E
    let Zf := (81*H^5)*ZX
    let Df := H^18*DXL+X^9
    let Ef := ((81*H^5)^3*(EX-(T*geom (1+Q*T) 18)*DXL*RX) +
       Pe eps*GammaActualLowerTerminal.cubeErr 1 (T*geom (1+Q*T) 5) Q)%ₘ Df
    let DD := Df+Q*dx
    let Y := Zf+Q*dy
    let Enew := (Ef+GammaActualLowerTerminal.cubeErr Zf dy Q-dx*((Zf^3-Pe eps)/ₘDf))%ₘ DD
    (Y^3-Pe eps)%ₘDD=C q*Enew := by
  dsimp only
  let Q := C q
  let H := C h
  let T := C t
  let DXL := change36 eps D-(36^9)*X^9
  let ZX := change36 eps Z
  let RX := change36 eps ((Z^3-P)/ₘD)
  let EX := change36 eps E
  let Zf := (81*H^5)*ZX
  let Df := H^18*DXL+X^9
  let Ef := (81*H^5)^3*(EX-(T*geom (1+Q*T) 18)*DXL*RX)+
    Pe eps*GammaActualLowerTerminal.cubeErr 1 (T*geom (1+Q*T) 5) Q
  have eqR : Zf^3-Pe eps = Df*(36^9*(81*H^5)^3*RX)+Q*Ef :=
    actual_rescale_portal D Z E q eps h t hm heps hh h0
  have he : AdjoinRoot.mk Df (Zf^3-Pe eps)=AdjoinRoot.mk Df (Q*Ef) := by
    rw [eqR,map_add,map_mul,AdjoinRoot.mk_self,zero_mul,zero_add]
  have hR := remEqual Df _ _ hF he
  rw [remC Df _ hF] at hR
  exact actual_centered_portal Df Zf (Ef%ₘDf) dx dy (Pe eps) q hF hR hDD
#print axioms GammaActualLowerPortalJoined.actual_prescale_from_active
#print axioms GammaActualLowerPortalJoined.actual_terminal_rescale_and_center

structure Controls (K : Type*) [CommRing K] where
  q : K
  a : K
  ell : K
  t : K
  zeta : K[X]
  inv : K[X]
  ei : K[X]
  dy0 : K[X]
  h : K
  tau : K
  eps : K
  dx1 : K[X]
  dy1 : K[X]

noncomputable def actualD0 (st : State K) (u : Controls K) : K[X] :=
  monicDen u.a u.q st.G u.zeta
noncomputable def actualE0 (st : State K) (u : Controls K) : K[X] :=
  (denErr u.t u.ell st.H st.G u.zeta st.err)%ₘ actualD0 st u
noncomputable def actualZ0 (A B Cc : K[X]) (st : State K) (u : Controls K) : K[X] :=
  (u.inv*(P*Cc^2-A*B))%ₘ actualD0 st u
noncomputable def actualZ (A B Cc : K[X]) (st : State K) (u : Controls K) : K[X] :=
  actualZ0 A B Cc st u+C u.q*u.dy0
noncomputable def actualE_Z (A B Cc : K[X]) (st : State K) (u : Controls K) : K[X] :=
  (u.inv^3*(P*Cc^3-B^3)*actualE0 st u+P*GammaActualActiveFloor.cubeErr 1 u.ei (C u.q)+
    GammaActualActiveFloor.cubeErr (actualZ0 A B Cc st u) u.dy0 (C u.q))%ₘ actualD0 st u
noncomputable def DXL (st : State K) (u : Controls K) :=
  change36 u.eps (actualD0 st u)-36^9*X^9
noncomputable def Df (st : State K) (u : Controls K) :=
  (C u.h)^18*DXL st u+X^9
noncomputable def sx (u : Controls K) : K[X] := 81*(C u.h)^5
noncomputable def Zf (A B Cc : K[X]) (st : State K) (u : Controls K) :=
  sx u*change36 u.eps (actualZ A B Cc st u)
noncomputable def Ef (A B Cc : K[X]) (st : State K) (u : Controls K) :=
  ((sx u)^3*(change36 u.eps (actualE_Z A B Cc st u)
    -(C u.tau*geom (1+C u.q*C u.tau) 18)*DXL st u*
       change36 u.eps (((actualZ A B Cc st u)^3-P)/ₘ actualD0 st u))+
     Pe u.eps*GammaActualLowerTerminal.cubeErr 1 (C u.tau*geom (1+C u.q*C u.tau) 5) (C u.q))%ₘ Df st u
noncomputable def DD (st : State K) (u : Controls K) :=
  Df st u+C u.q*u.dx1
noncomputable def Y (A B Cc : K[X]) (st : State K) (u : Controls K) :=
  Zf A B Cc st u+C u.q*u.dy1
noncomputable def Eout (A B Cc : K[X]) (st : State K) (u : Controls K) :=
  (Ef A B Cc st u+GammaActualLowerTerminal.cubeErr (Zf A B Cc st u) u.dy1 (C u.q)-
    u.dx1*(((Zf A B Cc st u)^3-Pe u.eps)/ₘ Df st u))%ₘ DD st u

theorem actual_full_lower_portal (A B Cc : K[X]) (st : State K) (ls : List (Active K)) (u : Controls K)
    (h0 : norm3 P A B Cc=st.H*st.G+C u.q*st.err)
    (hL : legal P A B Cc u.q st ls)
    (ha : u.a*u.ell=1+u.q*u.t) (hh : 6*u.h=1+u.q*u.tau) (heps : u.eps^6=1)
    (hum : let out := activeFold P A B Cc ls st
      ((u.inv*(B^2-A*Cc))%ₘ actualD0 out u)=(1+C u.q*u.ei)%ₘ actualD0 out u)
    (hm0 : (actualD0 (activeFold P A B Cc ls st) u).Monic)
    (hm1 : (Df (activeFold P A B Cc ls st) u).Monic)
    (hm2 : (DD (activeFold P A B Cc ls st) u).Monic) :
    let out := activeFold P A B Cc ls st
    ((Y A B Cc out u)^3-Pe u.eps)%ₘ DD out u=C u.q*Eout A B Cc out u := by
  dsimp only at hum ⊢
  let out := activeFold P A B Cc ls st
  have ht := actual_active_fold P A B Cc u.q st ls h0 hL
  have hn : norm3 P A B Cc%ₘ(actualD0 out u)=C u.q*actualE0 out u :=
    actual_prescale_from_active out.H out.G u.zeta out.err _ u.q u.a u.ell u.t ht ha hm0
  have hz : ((actualZ A B Cc out u)^3-P)%ₘ(actualD0 out u)=C u.q*actualE_Z A B Cc out u :=
    actual_project_Z _ P A B Cc _ u.inv u.ei u.dy0 hm0 u.q hn hum
  exact actual_terminal_rescale_and_center _ _ _ u.dx1 u.dy1 u.q u.eps u.h u.tau hm0 heps hh hz hm1 hm2
#print axioms GammaActualLowerPortalJoined.actual_full_lower_portal
end GammaActualLowerPortalJoined
