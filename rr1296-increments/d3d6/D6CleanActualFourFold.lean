import D6CleanAllSupportRoots
import D6Tag1MaterializedFoldClear
namespace AtlasD6ActualFourFold
open AtlasD6AllSupportRoots AtlasD6ActualInitialResidual AtlasD6ActualFibreInputs AtlasD6ActualStartupSession AtlasD6ActualLowerSession D6Tag1ActualUpperPorts D6FormalActualPorts
noncomputable def B (base:Fin 364→ℚ)(v:Fin 364→ℤ):=baseAllSupport base v
noncomputable def d (base:Fin 364→ℚ)(v:Fin 364→ℤ):=dbank (B base v) v
noncomputable def A0 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=abc (B base v) v
noncomputable def S0 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=actualInit (B base v) v
noncomputable def f0 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=fibre (B base v) v 0
noncomputable def f1 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=fibre (B base v) v 1
noncomputable def f2 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=fibre (B base v) v 2
noncomputable def f3 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=fibre (B base v) v 3
noncomputable def S1 (base:Fin 364→ℚ)(v:Fin 364→ℤ) :=
 physicalFibreStep (d base v) (rawQ v) 0 (S0 base v) (A0 base v).a (A0 base v).b (A0 base v).c (f0 base v)
noncomputable def S2 (base:Fin 364→ℚ)(v:Fin 364→ℤ) :=
 physicalFibreStep (d base v) (rawQ v) 1 (S1 base v) (A0 base v).a (A0 base v).b (A0 base v).c (f1 base v)
noncomputable def S3 (base:Fin 364→ℚ)(v:Fin 364→ℤ) :=
 physicalFibreStep (d base v) (rawQ v) 2 (S2 base v) (A0 base v).a (A0 base v).b (A0 base v).c (f2 base v)
noncomputable def S4 (base:Fin 364→ℚ)(v:Fin 364→ℤ) :=
 physicalFibreStep (d base v) (rawQ v) 3 (S3 base v) (A0 base v).a (A0 base v).b (A0 base v).c (f3 base v)
noncomputable def spec0 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0) :=
 actual_fibre_specs φ (B base v) v hd 0 (S0 base v).H (all_support_roots base v 0)
theorem step_H {A:Type*}[CommRing A][Nontrivial A](d raw:Fin 364→A)(j:Fin 4){n h l m:Nat}
 (st:D6Tag1PhysicalOrchestration.Stage A h l m)
 (a:Fin 12→Port (Fin 364) A)(b:Fin 10→Port (Fin 364) A)(c:Fin 8→Port (Fin 364) A)(f:D6Tag1PhysicalOrchestration.RawFibre A n):
 (physicalFibreStep d raw j st a b c f).H=D6Tag1PhysicalOrchestration.removeH d st.H f.D := rfl
lemma S0H (base:Fin 364→ℚ)(v:Fin 364→ℤ):(S0 base v).H=AtlasD6FirstSupportRoot.H0 v (d base v) := rfl
lemma S1H (base:Fin 364→ℚ)(v:Fin 364→ℤ):(S1 base v).H=H1 v (d base v) := by
 unfold S1
 rw [step_H,S0H]
 rfl
lemma S2H (base:Fin 364→ℚ)(v:Fin 364→ℤ):(S2 base v).H=H2 v (d base v) := by
 unfold S2
 rw [step_H,S1H]
 rfl
lemma S3H (base:Fin 364→ℚ)(v:Fin 364→ℤ):(S3 base v).H=H3 v (d base v) := by
 unfold S3
 rw [step_H,S2H]
 rfl
noncomputable def spec1 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0) :=
 actual_fibre_specs φ (B base v) v hd 1 (S1 base v).H (by rw [S1H];exact all_support_roots base v 1)
noncomputable def spec2 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0) :=
 actual_fibre_specs φ (B base v) v hd 2 (S2 base v).H (by rw [S2H];exact all_support_roots base v 2)
noncomputable def spec3 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0) :=
 actual_fibre_specs φ (B base v) v hd 3 (S3 base v).H (by rw [S3H];exact all_support_roots base v 3)
#print axioms spec0
#print axioms spec1
#print axioms spec2
#print axioms spec3
end AtlasD6ActualFourFold