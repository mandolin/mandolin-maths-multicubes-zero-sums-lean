import D5TriRootEval
import D5CayleyTarget
namespace D5CayleyGlue
open D5CayleyDegree D5TriRootEval D5CayleyTarget
variable {K:Type*}[Field K]

/-- The actual cubic norm is multiplicative in these exact triples. -/
theorem tri_norm_mul (d:K)(v w:Tri K):
    D5CayleyDegree.norm d v*D5CayleyDegree.norm d w=D5CayleyDegree.norm d (mul d v w):=
  D5QuadraticCubicNorm.N_mul d v.r v.a v.e w.r w.a w.e

/-- At three distinct cubic roots, a triple is invertible exactly when
    all its evaluations are nonzero. This direction uses interpolation
    of an actual inverse and actual regular determinant multiplicativity. -/
theorem norm_nonzero_of_evals (d:K)(root:Fin 3→K)(hinj:Function.Injective root)
    (hc:∀ i,(root i)^3=d)(v:Tri K)(hv:∀ i,atRoot v (root i)≠0):
    D5CayleyDegree.norm d v≠0:=by
  have h01:root 0≠root 1:=fun h=> (by decide: (0:Fin 3)≠1) (hinj h)
  have h02:root 0≠root 2:=fun h=> (by decide: (0:Fin 3)≠2) (hinj h)
  have h12:root 1≠root 2:=fun h=> (by decide: (1:Fin 3)≠2) (hinj h)
  obtain ⟨w,H0,H1,H2⟩:=interpolate (root 0) (root 1) (root 2)
    (atRoot v (root 0))⁻¹ (atRoot v (root 1))⁻¹ (atRoot v (root 2))⁻¹ h01 h02 h12
  have H:∀ i,atRoot w (root i)=(atRoot v (root i))⁻¹:=by intro i;fin_cases i <;> assumption
  have Hmul:∀ i,atRoot (mul d v w) (root i)=atRoot one (root i):=by
    intro i
    rw [eval_mul d _ v w (hc i),H,eval_one,mul_inv_cancel₀ (hv i)]
  have Hmul':mul d v w=one:=three_eval_inj _ _ _ h01 h02 h12 _ _ (Hmul 0) (Hmul 1) (Hmul 2)
  have HN:=tri_norm_mul d v w
  rw [Hmul'] at HN
  have H1:D5CayleyDegree.norm d (one:Tri K)=1:=by simp [D5CayleyDegree.norm,one,D5NormDivisibility.N]
  rw [H1] at HN
  intro h
  rw [h,zero_mul] at HN
  exact zero_ne_one HN

/-- The actual polynomial certificate has a nonzero evaluation as soon
    as a target triple is given which has nonzero Delta and compatible
    scalar Cayley fibers at the same three roots. Includes the one bad
    root where both original and target coordinates are zero. -/
theorem actual_cayley_good_from_target (d A j:K)(root:Fin 3→K)(hinj:Function.Injective root)
    (hc:∀ i,(root i)^3=d)(h2:(2:K)≠0)(hj:j^2= -A)(hj0:j≠0)
    (r s r' s':Tri K)(hDelta:delta r' s'≠0)
    (hcond:∀ i,
      (atRoot r (root i)=0 ∧ atRoot s (root i)=0 ∧
        atRoot r' (root i)=0 ∧ atRoot s' (root i)=0) ∨
      (atRoot r (root i)^2+A*atRoot s (root i)^2=
        atRoot r' (root i)^2+A*atRoot s' (root i)^2 ∧
       atRoot r (root i)^2+A*atRoot s (root i)^2≠0 ∧
       atRoot r' (root i)+j*atRoot s' (root i)+(atRoot r (root i)+j*atRoot s (root i))≠0)):
    ∃ L:Tri K,bad d A r s L≠0:=by
  classical
  have hloc:∀ i:Fin 3,∃ L_i:K,1+A*L_i^2≠0 ∧
      (1-A*L_i^2)*atRoot r (root i)-2*A*L_i*atRoot s (root i)=
        (1+A*L_i^2)*atRoot r' (root i) ∧
      (1-A*L_i^2)*atRoot s (root i)+2*L_i*atRoot r (root i)=
        (1+A*L_i^2)*atRoot s' (root i):=by
    intro i
    rcases hcond i with ⟨hr,hs,hr',hs'⟩|⟨hn,hb,hplus⟩
    · refine ⟨0,by simp,?_ ,?_⟩ <;> simp [hr,hs,hr',hs']
    · exact cayley_target A j (atRoot r (root i)) (atRoot s (root i)) (atRoot r' (root i)) (atRoot s' (root i)) h2 hj hj0 hn hb hplus
  choose Lv hD hR hS using hloc
  have h01:root 0≠root 1:=fun h=> (by decide: (0:Fin 3)≠1) (hinj h)
  have h02:root 0≠root 2:=fun h=> (by decide: (0:Fin 3)≠2) (hinj h)
  have h12:root 1≠root 2:=fun h=> (by decide: (1:Fin 3)≠2) (hinj h)
  obtain ⟨L,H0,H1,H2⟩:=interpolate (root 0) (root 1) (root 2) (Lv 0) (Lv 1) (Lv 2) h01 h02 h12
  have HL:∀ i,atRoot L (root i)=Lv i:=by intro i;fin_cases i <;> assumption
  let D:=Dpoly d A L
  let R:=Rnum d A r s L
  let S:=Snum d A r s L
  have HD (i:Fin 3):atRoot D (root i)=1+A*(Lv i)^2:=by
    simp only [D,Dpoly,eval_add,eval_scale,eval_one,eval_mul d _ _ _ (hc i),HL,pow_two]
  have HR (i:Fin 3):atRoot R (root i)=atRoot D (root i)*atRoot r' (root i):=by
    simp only [R,Rnum,eval_sub,eval_scale,eval_one,eval_mul d _ _ _ (hc i),HL,HD,←pow_two]
    simpa only [mul_assoc] using hR i
  have HS (i:Fin 3):atRoot S (root i)=atRoot D (root i)*atRoot s' (root i):=by
    simp only [S,Snum,eval_add,eval_sub,eval_scale,eval_one,eval_mul d _ _ _ (hc i),HL,HD,←pow_two]
    simpa only [mul_assoc] using hS i
  have hND:D5CayleyDegree.norm d D≠0:=norm_nonzero_of_evals d root hinj hc D (fun i=>by rw [HD]; exact hD i)
  have HRT (i:Fin 3):atRoot (mul d R (adj d D)) (root i)=atRoot (scale (D5CayleyDegree.norm d D) r') (root i):=by
    rw [eval_mul d _ _ _ (hc i),HR,eval_scale]
    have H:=eval_adj d (root i) D (hc i)
    linear_combination (atRoot r' (root i))*H
  have HST (i:Fin 3):atRoot (mul d S (adj d D)) (root i)=atRoot (scale (D5CayleyDegree.norm d D) s') (root i):=by
    rw [eval_mul d _ _ _ (hc i),HS,eval_scale]
    have H:=eval_adj d (root i) D (hc i)
    linear_combination (atRoot s' (root i))*H
  have HRT':mul d R (adj d D)=scale (D5CayleyDegree.norm d D) r':=three_eval_inj _ _ _ h01 h02 h12 _ _ (HRT 0) (HRT 1) (HRT 2)
  have HST':mul d S (adj d D)=scale (D5CayleyDegree.norm d D) s':=three_eval_inj _ _ _ h01 h02 h12 _ _ (HST 0) (HST 1) (HST 2)
  refine ⟨L,?_⟩
  change D5CayleyDegree.norm d D*delta (mul d R (adj d D)) (mul d S (adj d D))≠0
  rw [HRT',HST']
  have Hdel:delta (scale (D5CayleyDegree.norm d D) r') (scale (D5CayleyDegree.norm d D) s')=
      (D5CayleyDegree.norm d D)^2*delta r' s':=by unfold delta scale;ring
  rw [Hdel]
  exact mul_ne_zero hND (mul_ne_zero (pow_ne_zero _ hND) hDelta)

#print axioms tri_norm_mul
#print axioms norm_nonzero_of_evals
#print axioms actual_cayley_good_from_target
end D5CayleyGlue
