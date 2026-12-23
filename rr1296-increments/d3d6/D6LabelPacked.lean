import D6LabelRootSame
set_option linter.all false
namespace AtlasD6LabelPacked
open Polynomial Matrix D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral D6Tag1CenteredPhysical D6Tag1PhysicalVmat D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6Tag1ActualProjective
open AtlasD6GenericLabelRows AtlasD6GenericLabelBasis AtlasD6GenericLabelPacks AtlasD6GenericLabelABC AtlasD6GenericLabelFold AtlasD6LabelMaps AtlasD6LabelRootSupport AtlasD6LabelRootBank AtlasD6UniversalStart GammaActualAllFixedNat
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable section
def label_U (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(d raw:Fin 364→A)(q:A)
 (D:(j:Fin 4)→Fin (width j+1)→PT)(z:(j:Fin 4)→Fin (width j)→PT)(u i:PT)(j:Fin 4)(k:Fin (width j)):PT:=
 let V:=sparseProject d (labelVmat (mono n) d D z) (basisEval B d u i) (basisKeep B)
 uLane d raw q (projectedLeft V) (projectedRight V) (row j k)
def labelPackedFibre (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(d raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(u i:PT)(j:Fin 4):RawFibre A (width j-1):=
 let src:=fourStage d raw q P j
 let U:=label_U n B d raw q (fourStageD d raw q P) (fourStageZ d raw q P) u i j
 ⟨src.D,(fun k=>U (Fin.cast (by have:=width_pos_tag1 j;omega) k)),src.z,src.v⟩
theorem labelPacked_reads (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(u i:PT)(j:Fin 4):
 let f:=labelPackedFibre n B d raw q P u i j
 pol φ d f.D=pol φ d (fourStageD d raw q P j) ∧
 pol φ d f.z=pol φ d (fourStageZ d raw q P j) ∧
 pol φ d f.v=pol φ d (fourStageV d raw q P j) ∧
 pol φ d f.u=pol φ d (label_U n B d raw q (fourStageD d raw q P) (fourStageZ d raw q P) u i j):=by
 let f:=fourStage d raw q P j
 have h1:width j+1=width j-1+2:=by have:=width_pos_tag1 j;omega
 have h2:width j=width j-1+1:=by have:=width_pos_tag1 j;omega
 dsimp only [labelPackedFibre,fourStageD,fourStageZ,fourStageV]
 exact ⟨(pol_fin_cast_read φ d h1 f.D).symm,(pol_fin_cast_read φ d h2 f.z).symm,
   (pol_fin_cast_read φ d h2 f.v).symm,pol_fin_cast_read φ d h2.symm _⟩
attribute [local irreducible] labelPackedFibre fourStageD fourStageZ fourStageV
theorem labelPacked_specs (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(P:FourLowerPorts A)(u i:PT)
 (h:FourLowerSession φ d raw q P)(h181:d 181=raw 181+raw 182*q)(j:Fin 4){l:Nat}(H:Fin l→PT)
 (root:d (supportRead j)=raw (supportRead j)*(D6LiteralAdjMV.actualSupportD d (width j-1) (padded (List.ofFn (labelPackedFibre n B d raw q P u i j).D)) (List.ofFn H)).1.num+raw (supportReadNext j)*q):
 let aa:=label_aa n B d raw q (fourStageD d raw q P) (fourStageZ d raw q P) u i
 LabelSpecs φ d raw q j (label_A_pack n B d u i aa) (label_B_pack n B d u i aa) (label_C_pack n B d u i aa) H (labelPackedFibre n B d raw q P u i j):=by
 have hn:=fourStage_regular_norm φ d raw hd q P h j
 have hm:∀j,(pol φ d (fourStageD d raw q P j)).Monic:=fun j=>(fourStage_regular_norm φ d raw hd q P h j).1
 have hdeg:∀j,(pol φ d (fourStageD d raw q P j)).natDegree=width j:=fun j=>(fourStage_regular_norm φ d raw hd q P h j).2.1
 have hp:=label_actual_ABC_with_U n B φ d raw hd q (fourStageD d raw q P) (fourStageZ d raw q P) hm hdeg u i h181 j
 change (pol φ d (label_A_pack n B d u i (label_aa n B d raw q (fourStageD d raw q P) (fourStageZ d raw q P) u i))+
    pol φ d (label_B_pack n B d u i (label_aa n B d raw q (fourStageD d raw q P) (fourStageZ d raw q P) u i))*pol φ d (fourStageZ d raw q P j)+
    pol φ d (label_C_pack n B d u i (label_aa n B d raw q (fourStageD d raw q P) (fourStageZ d raw q P) u i))*(pol φ d (fourStageZ d raw q P j))^2)%ₘ(pol φ d (fourStageD d raw q P j))=
    C (φ q)*pol φ d (label_U n B d raw q (fourStageD d raw q P) (fourStageZ d raw q P) u i j) at hp
 obtain ⟨dEq,zEq,vEq,uEq⟩:=labelPacked_reads n B φ d raw q P u i j
 have hwidth:width j-1+1=width j:=by have:=width_pos_tag1 j;omega
 refine ⟨?_,?_,?_,?_,root⟩
 · rw [dEq];exact hn.1
 · rw [dEq,hwidth];exact hn.2.1
 · rw [dEq,zEq,vEq];exact hn.2.2
 · rw [dEq,zEq,uEq];exact hp
#print axioms labelPacked_reads
#print axioms labelPacked_specs
end
end AtlasD6LabelPacked