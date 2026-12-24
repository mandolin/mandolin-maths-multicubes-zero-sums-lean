import D5ActualPadicCRT
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
namespace D5ActualPadicAvoid
open D5ActualCommonScale D5ActualPadicCRT MvPolynomial

variable {K:Type*}[Field K]

theorem integer_grid_nonzero (n:ℕ)(p:MvPolynomial (Fin n) K)(hp:p≠0)
    (f:Fin n→ℤ→K)(hf:∀ i,Function.Injective (f i)):
    ∃ y:Fin n→ℤ,MvPolynomial.eval (fun i=>f i (y i)) p≠0:=by
  induction n with
  | zero =>
    have HT:=p.eq_C_of_isEmpty
    refine ⟨fun _=>0,?_⟩
    rw [HT,eval_C]
    exact C_ne_zero.mp (HT ▸ hp)
  | succ n ih =>
    let q:=finSuccEquiv K n p
    have hq:q≠0:=EmbeddingLike.map_ne_zero_iff.2 hp
    let k:=q.natDegree
    let c:=q.leadingCoeff
    have hc:c≠0:=Polynomial.leadingCoeff_ne_zero.mpr hq
    obtain ⟨y,hy⟩:=ih c hc (fun i=>f i.succ) (fun i=>hf i.succ)
    let v:Fin n→K:=fun i=>f i.succ (y i)
    let qv:=q.map (MvPolynomial.eval v)
    have hqv:qv≠0:=by
      intro h
      have Hc:=congrArg (fun q:Polynomial K=>q.coeff k) h
      simp only [qv,Polynomial.coeff_map,Polynomial.coeff_zero] at Hc
      exact hy Hc
    have hx:∃ x:ℤ,Polynomial.eval (f 0 x) qv≠0:=by
      by_contra! H
      apply hqv
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective (hf 0)).mono
      intro x hx
      obtain ⟨a,rfl⟩:=hx
      exact H a
    obtain ⟨x,hx⟩:=hx
    let z:Fin (n+1)→ℤ:=Fin.cons x y
    refine ⟨z,?_⟩
    have HE:(fun i=>f i (z i))=Fin.cons (f 0 x) v:=by
      funext i
      exact Fin.cases (by simp [z]) (fun j=>by simp [v,z]) i
    rw [HE,eval_eq_eval_mv_eval']
    exact hx

/-- One point in the original same-target CRT lattice can avoid any
    prescribed nonzero rational polynomial. Its factors may represent
    actual norm and denominator guards; only their proven nonzeroness
    is needed here. -/
theorem actual_six_CRT_avoid (ps:List PrimePlace)(hn:ps.Nodup)(e:PrimePlace→ℕ)
    (d:∀ p,Fin 6→ℤ_[p.val])(P:MvPolynomial (Fin 6) ℚ)(hP:P≠0):
    ∃ x:Fin 6→ℤ,
      MvPolynomial.eval (fun i=>(x i:ℚ)) P≠0 ∧
      ∀ p,p∈ps→∀ i:Fin 6,
        PadicInt.toZModPow (e p) ((x i:ℤ):ℤ_[p.val]) =
        PadicInt.toZModPow (e p) (d p i):=by
  obtain ⟨a,ha⟩:=actual_six_ET_CRT ps hn e d
  let M:ℕ:=(ps.map (fun q=>q.val^e q)).prod
  have hm:∀ l:List PrimePlace,(l.map (fun q=>q.val^e q)).prod≠0:=by
    intro l
    induction l with
    | nil=>simp
    | cons q l ih=>
      simp only [List.map_cons,List.prod_cons]
      exact mul_ne_zero (pow_ne_zero _ q.property.ne_zero) ih
  have hM:M≠0:=hm ps
  let f:Fin 6→ℤ→ℚ:=fun i z=>(a i:ℚ)+(M:ℚ)*(z:ℚ)
  have hf:∀ i,Function.Injective (f i):=by
    intro i x y h
    have hM':(M:ℚ)≠0:=by exact_mod_cast hM
    have H:(M:ℚ)*(x:ℚ)=(M:ℚ)*(y:ℚ):=add_left_cancel h
    exact_mod_cast mul_left_cancel₀ hM' H
  obtain ⟨y,hy⟩:=integer_grid_nonzero 6 P hP f hf
  refine ⟨fun i=>a i+(M:ℤ)*y i,?_,?_⟩
  · simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using hy
  · exact ha y

#print axioms integer_grid_nonzero
#print axioms actual_six_CRT_avoid
end D5ActualPadicAvoid
