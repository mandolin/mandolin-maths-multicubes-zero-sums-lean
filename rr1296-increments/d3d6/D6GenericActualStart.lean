import D6GenericLabelHN
import D6GenericLabelInit
set_option linter.all false
namespace AtlasD6GenericActualStart
open Polynomial Matrix GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualAllFixedNat GammaActualActiveFloor GammaActualLowerTerminal GammaActualFixedInfinityRows GammaIntegralJetRows
open D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1FixedDV D6Tag1PhysicalOrchestration
open AtlasD6GenericLabelPacks AtlasD6GenericLabelBasis AtlasD6GenericLabelABC AtlasD6GenericLabelHN AtlasD6GenericLabelDV AtlasD6GenericLabelInit
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
def labAB (n:Nat)(r:Fin (msize n)):Nat×Nat:=((mono n r).1,(mono n r).2.val)
theorem labAB_A (n:Nat)(c:Fin (msize n)→K):
 pack (labAB n) c 0=polyOf (fun j=>c (ixA n j)):=by
 unfold pack msize
 rw [Fin.sum_univ_add,Fin.sum_univ_add]
 simp [labAB,mono,ixA,ixB,ixC,polyOf]
theorem labAB_B (n:Nat)(c:Fin (msize n)→K):
 pack (labAB n) c 1=polyOf (fun j=>c (ixB n j)):=by
 unfold pack msize
 rw [Fin.sum_univ_add,Fin.sum_univ_add]
 simp [labAB,mono,ixA,ixB,ixC,polyOf]
theorem labAB_C (n:Nat)(c:Fin (msize n)→K):
 pack (labAB n) c 2=polyOf (fun j=>c (ixC n j)):=by
 unfold pack msize
 rw [Fin.sum_univ_add,Fin.sum_univ_add]
 simp [labAB,mono,ixA,ixB,ixC,polyOf]
theorem label_norm_packs (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i:PT)(a:Fin 24→PT):
 let c:=fixedStart (value φ d u) (value φ d i) (basisData B) (value φ d∘a)
 norm3 P (pol φ d (label_A_pack n B d u i a)) (pol φ d (label_B_pack n B d u i a)) (pol φ d (label_C_pack n B d u i a))=normP (labAB n) c:=by
 let c:=fixedStart (value φ d u) (value φ d i) (basisData B) (value φ d∘a)
 have hA:pol φ d (label_A_pack n B d u i a)=pack (labAB n) c 0:=by
   rw [labAB_A]
   unfold pol polyOf
   simp [Function.comp_def,label_A_pack,startRead_value B φ d hd,c]
 have hB:pol φ d (label_B_pack n B d u i a)=pack (labAB n) c 1:=by
   rw [labAB_B]
   unfold pol polyOf
   simp [Function.comp_def,label_B_pack,startRead_value B φ d hd,c]
 have hC:pol φ d (label_C_pack n B d u i a)=pack (labAB n) c 2:=by
   rw [labAB_C]
   unfold pol polyOf
   simp [Function.comp_def,label_C_pack,startRead_value B φ d hd,c]
 dsimp only
 rw [hA,hB,hC]
 unfold normP norm3 GammaFixedActualG2.sourceNorm
 simp only [P,GammaFixedActualG2.sourceP,map_ofNat] <;> ring
noncomputable def label_stage0 (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(x:Tag)(d:Fin 364→A)(u i q eu ei:PT)(a:Fin 24→PT)(tail:Nat):Stage A (x.dH+1) 28 (x.dH+28+tail):=
 let H:=labelH x d u i q eu ei
 let N:=labelN (labAB n) B d u i q eu ei a
 let t:=labelStartupLift d u i q eu ei x.dH tail H N
 ⟨fun j=>kxVal d u i q (H j.val),t.1,t.2⟩
set_option maxHeartbeats 600000 in
theorem label_stage0_residual (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(x:Tag)(d:Fin 364→A)(φ:A→+*K)(hd:∀i,φ (d i)≠0)(u i eu ei:PT)(q:A)(a:Fin 24→PT)(tail:Nat)
 (U I W:K)(hU:value φ d u^3=2+φ q*value φ d eu)(hI:value φ d i^2= -1+φ q*value φ d ei)
 (hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (hOld:∀ s t:K,(s=U ∨ s=U*W ∨ s=U*W^2)→(t=I ∨ t= -I)→
   OldRows s t x (labAB n) (fixedStart s t (basisData B) (value φ d∘a)))
 (hdeg:(normP (labAB n) (fixedStart (value φ d u) (value φ d i) (basisData B) (value φ d∘a))).natDegree<x.dH+28+tail):
 D6Tag1PhysicalOrchestration.residual φ d q (norm3 P (pol φ d (label_A_pack n B d u i a)) (pol φ d (label_B_pack n B d u i a)) (pol φ d (label_C_pack n B d u i a)))
    (label_stage0 n B x d u i (pConst q) eu ei a tail):=by
 let Q:PT:=pConst q
 have hq:value φ d Q=φ q:=value_const φ d q
 have hU':value φ d u^3=2+value φ d Q*value φ d eu:=by simpa only [hq] using hU
 have hI':value φ d i^2= -1+value φ d Q*value φ d ei:=by simpa only [hq] using hI
 have h:=label_initial_residual φ d hd u i Q eu ei x tail (labelH x d u i Q eu ei) (labelN (labAB n) B d u i Q eu ei a) (labAB n) (basisData B) (value φ d∘a)
   U I W hU' hI' hu hi hw hw' hOld (labelH_value x φ d hd u i Q eu ei hU' hI')
   (labelN_value (labAB n) B φ d hd u i Q eu ei a hU' hI')
   (fun k _=>labelH_read x φ d hd u i Q eu ei k) (labelN_read (labAB n) B φ d hd u i Q eu ei a) hdeg
 have hH:pol φ d (fun j:Fin (x.dH+1)=>kxVal d u i Q (labelH x d u i Q eu ei j.val))=prodH x (value φ d u) (value φ d i):=by
   ext k
   rw [pol,polyOf_coeff]
   by_cases hk:k<x.dH+1
   · simp only [dif_pos hk,Function.comp_apply]
     exact labelH_value x φ d hd u i Q eu ei hU' hI' k
   · rw [dif_neg hk]
     symm
     exact coeff_eq_zero_of_natDegree_lt (by rw [(prodH_sized x (value φ d u) (value φ d i)).2];omega)
 unfold D6Tag1PhysicalOrchestration.residual label_stage0
 rw [label_norm_packs n B φ d hd,hH]
 simpa only [Q,value_const] using h
#print axioms label_norm_packs
#print axioms label_stage0_residual
end AtlasD6GenericActualStart