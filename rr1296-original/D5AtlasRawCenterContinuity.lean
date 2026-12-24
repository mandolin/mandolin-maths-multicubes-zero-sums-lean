import D5AtlasRawPadicNear
import D5AtlasRawPreparedCoprime
namespace D5AtlasRawCenterContinuity
set_option maxHeartbeats 500000
open D5AtlasRawAxes D5AtlasRawNormReady D5AtlasRawInitialActual D5AtlasRawJointSeed D5AtlasRawLocalTwo
open D5AtlasRawCubicChain D5AtlasRawGuardGrid D5AtlasRawCenterGuards D5AtlasRawHdGuard D5RayMove
variable {K:Type*}[NontriviallyNormedField K][CharZero K]
abbrev Input (K:Type*):=(Fin 5→K)×(Fin 7→K)
def seed (x:Input K):Fin 5→K:=Araw (x.2 0) (x.2 1) (x.2 2)
def p0 (x:Input K):Fin 5→K:=secant (seed x) x.1
def midQ (x:Input K):Fin 5→K:=rawFirst (p0 x) (x.2 3) (x.2 4)
def target (x:Input K):Fin 5→K:=secondW (midQ x) (x.2 5) (x.2 6)
def fiveRaw (x:Input K):Fin 5→K:=
  ![polar (seed x) x.1,rawD (p0 x) (x.2 3) (x.2 4),midQ x 0+midQ x 2,
    D5AtlasRawCubicChain.D2 (midQ x) (x.2 5) (x.2 6),V (target x)]
def guards (x:Input K):Fin 3→K:=
  ![scalarGuard x.1 (x.2 0) (x.2 1) (x.2 2),
    firstG (p0 x) (x.2 3) (x.2 4),strongG (midQ x) (x.2 5) (x.2 6)]
theorem target_cubic (x:Input K)(H:cube x.1=0):cube (target x)=0:=
  seed_two_true _ _ _ _ _ _ _ _ H
theorem seed_cont :Continuous (seed (K:=K)):=by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [seed,Araw,Sraw] <;> fun_prop
theorem sec_cont :Continuous (fun x:(Fin 5→K)×(Fin 5→K)=>secant x.1 x.2):=by
  apply continuous_pi
  intro i
  unfold secant polar
  fun_prop
theorem p0_cont :Continuous (p0 (K:=K)):=by
  have H:Continuous (fun x:Input K=>(seed x,x.1)):=seed_cont.prodMk continuous_fst
  change Continuous ((fun z:(Fin 5→K)×(Fin 5→K)=>secant z.1 z.2) ∘ (fun x:Input K=>(seed x,x.1)))
  exact (sec_cont (K:=K)).comp H
theorem first_cont :Continuous (fun x:(Fin 5→K)×K×K=>rawFirst x.1 x.2.1 x.2.2):=by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [rawFirst,D5RayFirstGCDBox.Yscaled] <;> fun_prop
theorem mid_cont :Continuous (midQ (K:=K)):=first_cont.comp
  (p0_cont.prodMk (((continuous_apply (3:Fin 7)).comp continuous_snd).prodMk ((continuous_apply (4:Fin 7)).comp continuous_snd)))
theorem second_cont :Continuous (fun x:(Fin 5→K)×K×K=>secondW x.1 x.2.1 x.2.2):=by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [secondW] <;> fun_prop
theorem target_cont :Continuous (target (K:=K)):=second_cont.comp
  (mid_cont.prodMk (((continuous_apply (5:Fin 7)).comp continuous_snd).prodMk ((continuous_apply (6:Fin 7)).comp continuous_snd)))
theorem five_cont :Continuous (fiveRaw (K:=K)):=by
  have H0(i:Fin 5):Continuous (fun x:Input K=>seed x i):=(continuous_apply i).comp seed_cont
  have H1(i:Fin 5):Continuous (fun x:Input K=>p0 x i):=(continuous_apply i).comp p0_cont
  have H2(i:Fin 5):Continuous (fun x:Input K=>midQ x i):=(continuous_apply i).comp mid_cont
  have HT(i:Fin 5):Continuous (fun x:Input K=>target x i):=(continuous_apply i).comp target_cont
  apply continuous_pi
  intro i
  fin_cases i <;> simp [fiveRaw,polar,rawD,D5AtlasRawCubicChain.D2,V] <;> fun_prop
theorem guards_cont :Continuous (guards (K:=K)):=by
  have H0(i:Fin 5):Continuous (fun x:Input K=>seed x i):=(continuous_apply i).comp seed_cont
  have H1(i:Fin 5):Continuous (fun x:Input K=>p0 x i):=(continuous_apply i).comp p0_cont
  have H2(i:Fin 5):Continuous (fun x:Input K=>midQ x i):=(continuous_apply i).comp mid_cont
  have HT(i:Fin 5):Continuous (fun x:Input K=>target x i):=(continuous_apply i).comp target_cont
  have H5:Continuous (fun x:Input K=>polar (seed x) x.1):=by unfold polar;fun_prop
  have H6:Continuous (fun x:Input K=>polar x.1 (seed x)):=by unfold polar;fun_prop
  have H7:Continuous (fun x:Input K=>rawD (p0 x) (x.2 3) (x.2 4)):=by unfold rawD;fun_prop
  have H8:Continuous (fun x:Input K=>D5AtlasRawCenterGuards.D2 (midQ x) (x.2 5) (x.2 6)):=by unfold D5AtlasRawCenterGuards.D2;fun_prop
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x:Input K=>scalarGuard x.1 (x.2 0) (x.2 1) (x.2 2))
    unfold scalarGuard
    change Continuous (fun x:Input K=>polar (seed x) x.1*polar x.1 (seed x)*x.2 0*x.2 1*
      (p0 x 0+p0 x 1)*(p0 x 2+p0 x 3)*((p0 x 0+p0 x 1)+(p0 x 2+p0 x 3))*
      ((p0 x 0+p0 x 1)*(p0 x 0-p0 x 1)^2+(p0 x 2+p0 x 3)*(p0 x 2-p0 x 3)^2)*
      (p0 x 1+p0 x 2)*(((p0 x 0+p0 x 1)+(p0 x 2+p0 x 3))^3+4*p0 x 4^3)*p0 x 4)
    fun_prop
  · change Continuous (fun x:Input K=>firstG (p0 x) (x.2 3) (x.2 4))
    unfold firstG D5AtlasRawCenterGuards.mid
    change Continuous (fun x:Input K=>rawD (p0 x) (x.2 3) (x.2 4)*midQ x 4*
      ((midQ x 0+midQ x 2)*(midQ x 1+midQ x 3)*(midQ x 1+midQ x 4)*
      ((midQ x 0+midQ x 2)*(midQ x 0-midQ x 2)^2+(midQ x 1+midQ x 4)*(midQ x 1-midQ x 4)^2)*
      (midQ x 1+midQ x 4-midQ x 3)))
    fun_prop
  · change Continuous (fun x:Input K=>strongG (midQ x) (x.2 5) (x.2 6))
    unfold strongG secondG hdG D5AtlasRawCenterGuards.last
    change Continuous (fun x:Input K=>
      D5AtlasRawCenterGuards.D2 (midQ x) (x.2 5) (x.2 6)*V (target x)*Z (target x)*
      ((U (target x)+V (target x))*((U (target x))^3+(V (target x))^3+4*(Z (target x))^3))*
      ((U (target x))^3+(V (target x))^3))
    unfold U V Z
    fun_prop
theorem five_nonzero (x:Input K)(h:∀ i,guards x i≠0):∀ i,fiveRaw x i≠0:=by
  have H0:=h 0
  have H1:=h 1
  have H2:=h 2
  change scalarGuard x.1 (x.2 0) (x.2 1) (x.2 2)≠0 at H0
  change firstG (p0 x) (x.2 3) (x.2 4)≠0 at H1
  change strongG (midQ x) (x.2 5) (x.2 6)≠0 at H2
  have E0:= (D5AtlasRawLocalPointwise.seed_unpack x.1 (x.2 0) (x.2 1) (x.2 2) H0).1
  have E1:= D5AtlasRawPickCenterBox.first_unpack (p0 x) (x.2 3) (x.2 4) H1
  have E2:= (mul_ne_zero_iff.mp H2).1
  unfold secondG at E2
  simp only [mul_ne_zero_iff] at E2
  intro i
  fin_cases i
  · exact E0
  · exact E1.1
  · exact E1.2.2.1
  · exact E2.1.1.1
  · exact E2.1.1.2
#print axioms target_cubic
#print axioms target_cont
#print axioms five_cont
#print axioms guards_cont
#print axioms five_nonzero
end D5AtlasRawCenterContinuity


