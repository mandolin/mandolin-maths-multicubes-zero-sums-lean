import D5AtlasInitialBoundary
namespace D5AtlasInitialBadPolynomial
open D5AtlasInitialBadShape D5AtlasInitialBoundary D5AtlasRawInitialActual D5AtlasRawJointSeed
open Polynomial
variable {R:Type*}[CommRing R]
def lists (Q:Fin 5→R)(l:Fin 3):Fin 3→R:=
  let u:=Q 0+Q 1
  let v:=Q 2+Q 3
  let p:=Q 0-Q 1
  let q:=Q 2-Q 3
  (![![u,v,0],![u*(Q 1+Q 2),u*p+v*q,v*(Q 0+Q 3)],![u*p,v*q,0]]:Fin 3→Fin 3→R) l
theorem lists_map {S:Type*}[CommRing S](f:R→+*S)(Q:Fin 5→R)(l i:Fin 3):
    f (lists Q l i)=lists (fun j=>f (Q j)) l i:=by
  fin_cases l <;> fin_cases i <;> simp [lists,map_add,map_sub,map_mul]
variable {K:Type*}[Field K][CharZero K]
theorem bad_iff (Q:Fin 5→K):(E1 Q∨E2 Q∨E3 Q)↔∃ l:Fin 3,∀ i:Fin 3,lists Q l i=0:=by
  constructor
  · intro H
    rcases H with H|H|H
    · exact ⟨0,by intro i;fin_cases i <;> simp [lists,E1] at * <;> tauto⟩
    · exact ⟨1,by intro i;fin_cases i <;> simp [lists,E2] at * <;> tauto⟩
    · exact ⟨2,by intro i;fin_cases i <;> simp [lists,E3] at * <;> tauto⟩
  · rintro ⟨l,H⟩
    fin_cases l
    · exact Or.inl ⟨H 0,H 1⟩
    · exact Or.inr (Or.inl ⟨H 0,H 1,H 2⟩)
    · exact Or.inr (Or.inr ⟨H 0,H 1⟩)
noncomputable def rowP:Fin 5→ℚ[X]:=![X,1,-1,-X,0]
noncomputable def secP (P:Fin 5→ℚ):Fin 5→ℚ[X]:=secant rowP (fun i=>C (P i))
theorem rowP_eval (c:K):(fun i=>aeval c (rowP i))=row c:=by
  funext i;fin_cases i <;> simp [rowP,row]
theorem secP_eval (P:Fin 5→ℚ)(c:K):(fun i=>aeval c (secP P i))=secant (row c) (fun i=>algebraMap ℚ K (P i)):=by
  have H:=sec_map (aeval c).toRingHom rowP (fun i=>C (P i))
  change (fun i=>aeval c (secant rowP (fun i=>C (P i)) i))=secant (fun i=>aeval c (rowP i)) (fun i=>aeval c (C (P i))) at H
  unfold secP
  rw [rowP_eval] at H
  simpa using H
theorem listP_eval (P:Fin 5→ℚ)(c:K)(l i:Fin 3):
    aeval c (lists (secP P) l i)=lists (secant (row c) (fun i=>algebraMap ℚ K (P i))) l i:=by
  have H:=lists_map (aeval c).toRingHom (secP P) l i
  change aeval c (lists (secP P) l i)=lists (fun j=>aeval c (secP P j)) l i at H
  rw [secP_eval] at H
  exact H
/-- A forbidden point along the literal row(c) boundary forces c
algebraic over Q. No genericity assumption on the actual P beyond the
paper's preprocessing. -/
theorem rowbad_algebraic (P:Fin 5→ℚ)(c:K)
    (h01:(fun i=>algebraMap ℚ K (P i)) 0≠(fun i=>algebraMap ℚ K (P i)) 1)
    (h02:(fun i=>algebraMap ℚ K (P i)) 0≠(fun i=>algebraMap ℚ K (P i)) 2)
    (hOpp:∀ i j:Fin 5,i≠j→algebraMap ℚ K (P i)+algebraMap ℚ K (P j)≠0)
    (h:E1 (secant (row c) (fun i=>algebraMap ℚ K (P i)))∨E2 (secant (row c) (fun i=>algebraMap ℚ K (P i)))∨E3 (secant (row c) (fun i=>algebraMap ℚ K (P i)))):
    IsAlgebraic ℚ c:=by
  by_contra hn
  obtain ⟨l,hl⟩:=(bad_iff _).mp h
  have H(i:Fin 3):lists (secP P) l i=0:=by
    by_contra E
    apply hn
    exact ⟨_,E,by rw [listP_eval];exact hl i⟩
  apply rowzero_not_bad (fun i=>algebraMap ℚ K (P i)) h01 h02 hOpp
  apply (bad_iff _).mpr
  refine ⟨l,?_⟩
  intro i
  rw [←listP_eval,H,map_zero]
#print axioms lists_map
#print axioms bad_iff
#print axioms secP_eval
#print axioms listP_eval
#print axioms rowbad_algebraic
end D5AtlasInitialBadPolynomial

