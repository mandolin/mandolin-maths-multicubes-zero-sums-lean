import D6Tag1SameRawFourProduct
set_option linter.all false
set_option maxHeartbeats 580000
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6LiteralAdjMV
open D6Tag1PhysicalOrchestration D6ActualVmat D6ActualProjectedTagOne
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable def realPackedFibre (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) (u i : PT) (j : Fin 4) :
    RawFibre A (width j-1) :=
  let src := fourStage d raw q P j
  let Cc := realFourCoeffs d raw q P u i
  ⟨src.D, (fun k=>Cc.u j (Fin.cast (by have := width_pos_tag1 j; omega) k)),src.z,src.v⟩
theorem pol_fin_cast_read (φ : A→+*K) (d : Fin 364→A) {n m : Nat} (h : n=m) (v : Fin m→PT) :
    pol φ d (fun k : Fin n=>v (Fin.cast h k))=pol φ d v := by subst m; rfl
theorem realPackedFibre_reads (φ : A→+*K) (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) (u i : PT) (j : Fin 4) :
    let f := realPackedFibre d raw q P u i j
    pol φ d f.D=pol φ d (fourStageD d raw q P j) ∧
    pol φ d f.z=pol φ d (fourStageZ d raw q P j) ∧
    pol φ d f.v=pol φ d (fourStageV d raw q P j) ∧
    pol φ d f.u=pol φ d ((realFourCoeffs d raw q P u i).u j) := by
  let f := fourStage d raw q P j
  let c := realFourCoeffs d raw q P u i
  have h1 : width j+1=width j-1+2 := by have := width_pos_tag1 j; omega
  have h2 : width j=width j-1+1 := by have := width_pos_tag1 j; omega
  dsimp only [realPackedFibre, fourStageD, fourStageZ, fourStageV]
  exact ⟨(pol_fin_cast_read φ d h1 f.D).symm,(pol_fin_cast_read φ d h2 f.z).symm,
    (pol_fin_cast_read φ d h2 f.v).symm,pol_fin_cast_read φ d h2.symm (c.u j)⟩
attribute [local irreducible] realFourCoeffs realPackedFibre fourStageD fourStageZ fourStageV pol
theorem realPackedFibre_inputSpecs (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (P : FourLowerPorts A) (u i : PT) (h : FourLowerSession φ d raw q P)
    (h181 : d 181=raw 181+raw 182*q) (j : Fin 4) {n : Nat} (H : Fin n→PT)
    (root : let f := realPackedFibre d raw q P u i j
       d (supportRead j)=raw (supportRead j)*
         (actualSupportD d (width j-1) (padded (List.ofFn f.D)) (List.ofFn H)).1.num+raw (supportReadNext j)*q) :
    let A0 := realFourCoeffs d raw q P u i
    FibreInputSpecs φ d raw q j A0.a A0.b A0.c H (realPackedFibre d raw q P u i j) := by
  let f := realPackedFibre d raw q P u i j
  let A0 := realFourCoeffs d raw q P u i
  have hn := fourStage_regular_norm φ d raw hd q P h j
  have hp := realFourCoeffs_product φ d raw hd q P u i h h181 j
  obtain ⟨dEq,zEq,vEq,uEq⟩ := realPackedFibre_reads φ d raw q P u i j
  have hwidth : width j-1+1=width j := by have := width_pos_tag1 j; omega
  refine ⟨?_,?_,?_,?_,root⟩
  · rw [dEq]; exact hn.1
  · rw [dEq,hwidth]; exact hn.2.1
  · rw [dEq,zEq,vEq]; exact hn.2.2
  · rw [dEq,zEq,uEq]; exact hp
#print axioms realPackedFibre_inputSpecs
end D6Tag1ActualUpperPorts


