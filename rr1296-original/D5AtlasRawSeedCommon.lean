import D5AtlasRawSeedPolar
namespace D5AtlasRawSeedCommon
set_option maxHeartbeats 1000000
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawSeedQuadratic D5AtlasRawSeedLinear D5AtlasRawSeedPolar
open D5AtlasRawGuardGrid
variable {R:Type*}[CommRing R]
def post (Q:Fin 5→R):R:=
  let u:=Q 0+Q 1
  let v:=Q 2+Q 3
  let S:=u+v
  u*v*S*(u*(Q 0-Q 1)^2+v*(Q 2-Q 3)^2)*(Q 1+Q 2)*(S^3+4*Q 4^3)*Q 4
def factors (P Q:Fin 5→R):Fin 6→R:=
  let A:=secant Q P
  ![polar Q P,polar P Q,A 1+A 2,A 0+A 3,A 2-A 1,post Q]
theorem factors_map {T:Type*}[CommRing T](f:R→+*T)(P Q:Fin 5→R)(i:Fin 6):
    f (factors P Q i)=factors (fun i=>f (P i)) (fun i=>f (Q i)) i:=by
  fin_cases i <;> simp [factors,post,secant,polar_map,map_mul,map_add,map_sub,map_pow,map_ofNat]
theorem S_map {T:Type*}[CommRing T](f:R→+*T)(c r w:R):
    (fun i=>f (Sraw c r w i))=Sraw (f c) (f r) (f w):=by
  funext i;fin_cases i <;> simp [Sraw,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat]
theorem post_scale (Q:Fin 5→R)(s:R):
    post (fun i=>s*Q i)=s^11*post Q:=by simp [post];ring
-- degree: u,v,S=3; K=3; Q1+Q2=1; S³+4Q4³=3; Q4=1 => 11
variable {K:Type*}[Field K][CharZero K]
theorem post_seed :post (Sraw (2:K) 1 1)≠0:=by simp [post,Sraw] <;> norm_num
theorem factor_exists (P:Fin 5→K)(hP:∃ k,P k≠0)(i:Fin 6):∃ c r w:K,factors P (Sraw c r w) i≠0:=by
  obtain ⟨h1,h2,h3⟩:=chart_uvx P hP
  fin_cases i
  · exact polar_d_exists P hP
  · exact polar_q_exists P hP
  · exact h1
  · exact h2
  · exact h3
  · exact ⟨2,1,1,post_seed⟩
noncomputable def factorPoly (P:Fin 5→K)(i:Fin 6):MvPolynomial (Fin 3) K:=
    factors (fun k=>MvPolynomial.C (P k)) (Sraw (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) i
theorem factor_eval (P:Fin 5→K)(i:Fin 6)(a:Fin 3→K):
    MvPolynomial.eval a (factorPoly P i)=factors P (Sraw (a 0) (a 1) (a 2)) i:=by
  unfold factorPoly
  rw [factors_map,S_map]
  simp
theorem factor_nonzero (P:Fin 5→K)(hP:∃ k,P k≠0)(i:Fin 6):factorPoly P i≠0:=by
  obtain ⟨c,r,w,H⟩:=factor_exists P hP i
  intro E
  have F:=factor_eval P i (![c,r,w]:Fin 3→K)
  rw [E,map_zero] at F
  exact H (by simpa using F.symm)
theorem common_seed (P:Fin 5→K)(hP:∃ k,P k≠0):
    ∃ c r w:ℤ,∀ i:Fin 6,factors P (Sraw (c:K) (r:K) (w:K)) i≠0:=by
  let F:=∏ i:Fin 6,factorPoly P i
  have HF:F≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>factor_nonzero P hP i)
  obtain ⟨a,ha⟩:=D5ActualPadicAvoid.integer_grid_nonzero 3 F HF (fun _ x=>(x:K)) (fun _=>Int.cast_injective)
  refine ⟨a 0,a 1,a 2,?_⟩
  unfold F at ha
  rw [map_prod] at ha
  intro i H
  apply ha
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rwa [factor_eval]
#print axioms factors_map
#print axioms post_scale
#print axioms post_seed
#print axioms factor_exists
#print axioms factor_eval
#print axioms factor_nonzero
#print axioms common_seed
end D5AtlasRawSeedCommon




