import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
namespace D5AtlasRawSmallCompact
open Set
variable {p:ℕ}[Fact p.Prime]
abbrev Target:=Fin 5→ℤ_[p]
def primitive (P:Target (p:=p)):Prop:=∃ i:Fin 5,‖P i‖=1
noncomputable def cubic (P:Target (p:=p)):ℤ_[p]:=∑ i,P i^3
def targets:Set (Target (p:=p)):={P|cubic P=0∧primitive P}

theorem targets_compact :IsCompact (targets (p:=p)):=by
  have hC:Continuous (cubic (p:=p)):=by
    unfold cubic
    exact continuous_finset_sum _ (fun i _=>(continuous_apply i).pow 3)
  have hZ:IsClosed {P:Target (p:=p)|cubic P=0}:=isClosed_eq hC continuous_const
  have hU:IsClosed (⋃ i:Fin 5,{P:Target (p:=p)|‖P i‖=1}):=
    isClosed_iUnion_of_finite (fun i=>isClosed_eq ((continuous_apply i).norm) continuous_const)
  have E:targets (p:=p)={P:Target (p:=p)|cubic P=0}∩⋃ i:Fin 5,{P:Target (p:=p)|‖P i‖=1}:=by
    ext P;simp [targets,primitive]
  rw [E]
  exact (hZ.inter hU).isCompact

/-- Actual fixed-p compact target; a pointwise local OPEN witness
    bound yields one target-independent finite upper bound. This
    theorem does not silently assume pointwise local existence. -/
theorem uniform_bound (good:Target (p:=p)→ℕ→Prop)
    (mono:∀ P n m,n≤m→good P n→good P m)
    (hLocal:∀ P∈targets (p:=p),∃ U:Set (Target (p:=p)),IsOpen U∧P∈U∧
      ∃ n:ℕ,∀ Q∈U, Q∈targets (p:=p)→good Q n):
    ∃ N:ℕ,∀ P∈targets (p:=p),good P N:=by
  classical
  have H:∀ P:targets (p:=p),∃ U:Set (Target (p:=p)),IsOpen U∧P.val∈U∧
       ∃ n:ℕ,∀ Q∈U,Q∈targets (p:=p)→good Q n:=fun P=>hLocal P.val P.property
  choose U HU HP n Hn using H
  have hc:targets (p:=p)⊆⋃ i,U i:=by
    intro P hP
    exact Set.mem_iUnion.mpr ⟨⟨P,hP⟩,HP ⟨P,hP⟩⟩
  obtain ⟨T,hT⟩:=(targets_compact (p:=p)).elim_finite_subcover U HU hc
  refine ⟨T.sup n,?_⟩
  intro P hP
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp (hT hP)
  obtain ⟨hit,hPi⟩:=Set.mem_iUnion.mp hi
  exact mono P (n i) (T.sup n) (Finset.le_sup hit) (Hn i P hPi hP)
#print axioms targets_compact
#print axioms uniform_bound
end D5AtlasRawSmallCompact

