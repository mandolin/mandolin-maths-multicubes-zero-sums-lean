import D5AtlasRawPhaseActual
namespace D5AtlasRawPhaseMaps
open D5AtlasRawCubicRatio D5AtlasRawAxes D5AtlasRawNormReady D5AtlasRawPhaseActual
open D5AtlasRawPhaseContinuity D5AtlasRawPhaseIFT D5SixNormBridge D5PhasePolynomial D5PhaseReplay
open D5ActualGuard D5NormDivisibility QuadraticAlgebra Filter
open scoped Topology
variable {K:Type*}[NontriviallyNormedField K]
def qcoords {A:K}(q:Q A):Fin 2→K:=![q.re,q.im]
theorem qcoords_inj (A:K)(q r:Q A)(H:qcoords q=qcoords r):q=r:=by
  ext
  · exact congrFun H 0
  · exact congrFun H 1
def scMap (x:K×(Fin 2→K)×V6 K):V6 K:=scalarCoords x.1 ⟨x.2.1 0,x.2.1 1⟩ x.2.2
theorem scMap_cont :Continuous (scMap (K:=K)):=by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [scMap,scalarCoords,triCoords,triScale,inputTri,re_mul,im_mul] <;> fun_prop
def nMap (x:K×K×V6 K):Fin 2→K:=qcoords (triNorm x.1 x.2.1 (inputTri x.2.1 x.2.2))
theorem normMap_cont :Continuous (nMap (K:=K)):=by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [nMap,qcoords,triNorm,N,inputTri,re_mul,im_mul,re_add,im_add,re_sub,im_sub,pow_succ] <;> fun_prop
def hMap (T:Fin 5→K):Fin 2→K:=qcoords (Hraw T)
theorem hMap_cont :Continuous (hMap (K:=K)):=by
  apply continuous_pi
  intro i
  fin_cases i
  · have E:(fun x:Fin 5→K=>hMap x 0)=fun x=>(-4/3)*V x*(V x*Y x):=by
      funext x
      change (Hraw x).re=_
      unfold Hraw
      simp only [re_mul,re_C,im_C,zero_mul,mul_zero,add_zero,sub_zero]
    change Continuous (fun x:Fin 5→K=>hMap x 0)
    rw [E]
    unfold V Y
    fun_prop
  · have E:(fun x:Fin 5→K=>hMap x 1)=fun x=>(-4/3)*V x*X x:=by
      funext x
      change (Hraw x).im=_
      unfold Hraw
      simp only [im_mul,re_C,im_C,zero_mul,mul_zero,add_zero,zero_add]
    change Continuous (fun x:Fin 5→K=>hMap x 1)
    rw [E]
    unfold X V
    fun_prop
/-- Actual variable cubic norm and raw H0 enter the fixed-coordinate
Hilbert90 phase map, with no choice of a second local target. -/
noncomputable def phaseInput (T:Fin 5→K)(s:V6 K)(l0:Fin 2→K):Fin 7→K:=
  let N:=sixNorm (dRaw T) (U T*V T) (mkSix (dRaw T) (U T*V T) s)
  let H:=Hraw T
  ![U T*V T,N.re,N.im,H.re,H.im,l0 0,l0 1]
theorem phaseInput_cont (l0:Fin 2→K):Continuous (fun x:(Fin 5→K)×V6 K=>phaseInput x.1 x.2 l0):=by
  have HN:Continuous (fun x:(Fin 5→K)×V6 K=>nMap (dRaw x.1,U x.1*V x.1,x.2)):=by
    apply normMap_cont.comp
    apply Continuous.prodMk <;> try fun_prop
    · simp [dRaw,U,V];fun_prop
    · apply Continuous.prodMk
      · simp [U,V];fun_prop
      · exact continuous_snd
  have HH:Continuous (hMap (K:=K) ∘ fun x:(Fin 5→K)×V6 K=>x.1):=hMap_cont.comp continuous_fst
  apply continuous_pi
  intro i
  fin_cases i
  · simp [phaseInput,U,V];fun_prop
  · convert (continuous_apply (0:Fin 2)).comp HN using 1
    funext x;simp [phaseInput,nMap,qcoords,phase_norm]
  · convert (continuous_apply (1:Fin 2)).comp HN using 1
    funext x;simp [phaseInput,nMap,qcoords,phase_norm]
  · convert (continuous_apply (0:Fin 2)).comp HH using 1
    funext x;simp [phaseInput,hMap,qcoords]
  · convert (continuous_apply (1:Fin 2)).comp HH using 1
    funext x;simp [phaseInput,hMap,qcoords]
  · simp [phaseInput];fun_prop
  · simp [phaseInput];fun_prop
theorem actual_phaseMap (T:Fin 5→K)(s:V6 K)(l0:Fin 2→K):
    phaseCoords (phaseInput T s l0)=qcoords (adjusted (U T*V T)
      (sixNorm (dRaw T) (U T*V T) (mkSix (dRaw T) (U T*V T) s)) (Hraw T) ⟨l0 0,l0 1⟩):=by
  unfold phaseCoords phaseInput qcoords
  congr 1
#print axioms scMap_cont
#print axioms normMap_cont
#print axioms hMap_cont
#print axioms phaseInput_cont
#print axioms actual_phaseMap
end D5AtlasRawPhaseMaps






