import D5AtlasRawCubicIFT
import D5AtlasRawCubicRatio
namespace D5AtlasRawNormIFT
open D5AtlasRawCubicIFT D5AtlasRawCubicRatio Filter
open scoped Topology
variable {K:Type*}[NontriviallyNormedField K][CompleteSpace K]
abbrev Par (K:Type*):=K×K×V3 K
def ratio (w:V6 K)(x:Par K):V3 K:=
  mulV x.1 (invV x.1 (normV x.1 x.2.1 w)) x.2.2-oneV
theorem ratio_zero (d A:K)(w:V6 K)(hd:detV d (normV d A w)≠0):
    ratio w (d,A,normV d A w)=0:=by
  unfold ratio
  rw [mul_commV,mul_invV d _ hd,sub_self]
theorem det_continuous (w:V6 K):Continuous (fun x:Par K=>detV x.1 (normV x.1 x.2.1 w)):=by
  unfold detV normV mulV rV iV
  simp
  fun_prop
theorem ratio_continuousAt (w:V6 K)(x:Par K)(hd:detV x.1 (normV x.1 x.2.1 w)≠0):
    ContinuousAt (ratio w) x:=by
  apply continuousAt_pi.2
  intro i
  fin_cases i <;> simp [ratio,invV,detV,adjV,mulV,normV,rV,iV,oneV] at hd ⊢ <;> fun_prop
theorem scale_continuous (w:V6 K):Continuous (fun x:K×V3 K=>scaleV x.1 x.2 w):=by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [scaleV,mulV,rV,iV] <;> fun_prop
theorem correction_sq (d:K)(b h:V3 K)(H:correction ((d,b),h)=0):
    mulV d (oneV+h) (oneV+h)=oneV+b:=by
  funext i
  have E:=congrFun H i
  fin_cases i <;> simp [correction] at E <;> simp [mulV,oneV] <;> linear_combination E
/-- Actual simultaneous continuous norm solving for a varying cubic
d, quadratic A, and desired real cubic norm coefficients β. The initial
six coefficients remain the same base witness. All nearby parameters,
not just those already known to have solutions, get a continuous witness.
The only conditions at the base are 2≠0 and nonzero determinant of β. -/
theorem norm_near (d A:K)(w:V6 K)(h2:(2:K)≠0)(hd:detV d (normV d A w)≠0):
    ∃ W:Par K→V6 K,
      Tendsto W (𝓝 (d,A,normV d A w)) (𝓝 w)∧
      ∀ᶠ x in 𝓝 (d,A,normV d A w),normV x.1 x.2.1 (W x)=x.2.2:=by
  let u:Par K:=(d,A,normV d A w)
  let f:Par K→Param K:=fun x=>(x.1,ratio w x)
  have HF:Tendsto f (𝓝 u) (𝓝 (d,0)):=by
    have E:ContinuousAt f u:=continuousAt_fst.prodMk (ratio_continuousAt w u hd)
    simpa [f,u,ratio_zero d A w hd] using E.tendsto
  obtain ⟨h,hT,hCorr⟩:=square_near_one d h2
  let c:Par K→V3 K:=fun x=>oneV+h (f x)
  have HC:Tendsto c (𝓝 u) (𝓝 oneV):=by
    simpa [c] using (tendsto_const_nhds.add (hT.comp HF))
  let W:Par K→V6 K:=fun x=>scaleV x.1 (c x) w
  have HW:Tendsto W (𝓝 u) (𝓝 w):=by
    have E:Tendsto (fun x:Par K=>(x.1,c x)) (𝓝 u) (𝓝 (d,oneV)):=continuousAt_fst.tendsto.prodMk_nhds HC
    simpa [W,scale_oneV,Function.comp_def] using (scale_continuous w).continuousAt.tendsto.comp E
  refine ⟨W,HW,?_⟩
  have Hdet:∀ᶠ x in 𝓝 u,detV x.1 (normV x.1 x.2.1 w)≠0:=
    (det_continuous w).continuousAt.eventually_ne hd
  filter_upwards [HF.eventually hCorr,Hdet] with x Hx hdx
  have Hsq:=correction_sq x.1 (ratio w x) (h (f x)) Hx
  change mulV x.1 (c x) (c x)=oneV+ratio w x at Hsq
  change normV x.1 x.2.1 (scaleV x.1 (c x) w)=x.2.2
  rw [norm_scaleV,Hsq,ratio]
  have Hsum:oneV+(mulV x.1 (invV x.1 (normV x.1 x.2.1 w)) x.2.2-oneV)=mulV x.1 (invV x.1 (normV x.1 x.2.1 w)) x.2.2:=by abel
  rw [Hsum,←mul_assocV,mul_invV _ _ hdx,one_mulV]
#print axioms ratio_zero
#print axioms det_continuous
#print axioms ratio_continuousAt
#print axioms scale_continuous
#print axioms correction_sq
#print axioms norm_near
end D5AtlasRawNormIFT


