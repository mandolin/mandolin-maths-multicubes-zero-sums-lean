
import D5PinnedSourceBindingCore
namespace D5PinnedSourceCloseCore
open D5PinnedSourceBindingCore
open D5FixedCoreBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def ratio1 (j c h:Nat):Rat := D5FullFixedLabel1.b j c h/(srcW 1 j:Rat)
def lcm1 (c:Nat):Nat :=
 (List.range 27).foldl (fun a j=>(List.range 6).foldl (fun q h=>Nat.lcm q (ratio1 j c h).den) a) 1
theorem ratio_eq1 (j c h:Nat)(hj:j<27):ratio1 j c h=D5FullFixedLabel1.ratio j c h := by
 unfold ratio1 D5FullFixedLabel1.ratio
 rw [srcW_eq1 j hj]
theorem actual_pinned_lcm1 (c:Nat)(hc:c<24):lcm1 c=D5FullFixedLabel1.L c := by
 unfold lcm1
 rw [foldl_lcm_two_congr (List.range 27) (List.range 6)
   (fun j h=>(ratio1 j c h).den) (fun j h=>(D5FullFixedLabel1.ratio j c h).den) 1]
 · exact D5FullFixedLabel1.actual_lcmRat c hc
 · intro j hj h hh
   rw [ratio_eq1 j c h (List.mem_range.mp hj)]
theorem actual_pinned_minimal1 (c:Nat)(hc:c<24)(m:Nat):
 D5FullFixedLabel1.L c∣m ↔ ∀j<27,∀h<6,(ratio1 j c h).den∣m :=
 D5LcmFinsetBridge.source_lcm_equiv 27 (fun j h=>(ratio1 j c h).den)
   (D5FullFixedLabel1.L c) (actual_pinned_lcm1 c hc) m
theorem actual_pinned_T1 (j c h:Nat)(hj:j<27)(hc:c<24):
 (ratio1 j c h*(lcm1 c:Rat)).num=D5FullFixedLabel1.t j c h := by
 rw [ratio_eq1 j c h hj,actual_pinned_lcm1 c hc,←D5FullFixedLabel1.actual_lcmRat c hc]
 exact D5FullFixedLabel1.actual_sourceT_all j c h hj hc
def pinnedTerm1 (r c h j i v:Nat):Rat :=
 if D5FullFixedLabel1.lane i v=h then srcRaw 1 r j i*D5FullFixedLabel1.b j c v*(D5FullFixedLabel1.fac i v:Rat) else 0
def pinnedKernel1 (r c h:Nat):Rat :=
 D5FullFixedLabel1.densePairs.foldl (fun z p=>z+(List.range 6).foldl
   (fun y v=>y+pinnedTerm1 r c h p.1 p.2 v) 0) 0
theorem pinned_term_eq1 (r c h j i v:Nat)(hr:r<3)(hj:j<27)(hi:i<6):
 pinnedTerm1 r c h j i v=D5FullFixedLabel1.fullTerm r c h j i v := by
 unfold pinnedTerm1 D5FullFixedLabel1.fullTerm
 rw [srcRaw_eq1 r j i hr hj hi]
theorem pinned_full_kernel1 (r c h:Nat)(hr:r<3)(hc:c<24)(hh:h<6):
 pinnedKernel1 r c h=0 := by
 unfold pinnedKernel1
 rw [D5FullFixedLabel1.foldl_step_congr D5FullFixedLabel1.densePairs
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+pinnedTerm1 r c h p.1 p.2 v) 0)
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+D5FullFixedLabel1.fullTerm r c h p.1 p.2 v) 0) 0]
 · exact D5FullFixedLabel1.actual_rawmul_kernel r c h hr hc hh
 · intro p hp a
   rcases p with ⟨j,i⟩
   unfold D5FullFixedLabel1.densePairs at hp
   obtain ⟨j0,hj0,hm⟩ := List.mem_flatMap.mp hp
   obtain ⟨i0,hi0,he⟩ := List.mem_map.mp hm
   have HJ : j0=j := congrArg Prod.fst he
   have HI : i0=i := congrArg Prod.snd he
   have hj:j<27 := by rw [←HJ];exact List.mem_range.mp hj0
   have hi:i<6 := by rw [←HI];exact List.mem_range.mp hi0
   congr 1
   apply D5FullFixedLabel1.foldl_step_congr
   intro v hv y
   rw [pinned_term_eq1 r c h j i v hr hj hi]
#print axioms ratio_eq1
#print axioms actual_pinned_lcm1
#print axioms actual_pinned_minimal1
#print axioms actual_pinned_T1
#print axioms pinned_term_eq1
#print axioms pinned_full_kernel1

def ratio2 (j c h:Nat):Rat := D5FullFixedLabel2.b j c h/(srcW 2 j:Rat)
def lcm2 (c:Nat):Nat :=
 (List.range 27).foldl (fun a j=>(List.range 6).foldl (fun q h=>Nat.lcm q (ratio2 j c h).den) a) 1
theorem ratio_eq2 (j c h:Nat)(hj:j<27):ratio2 j c h=D5FullFixedLabel2.ratio j c h := by
 unfold ratio2 D5FullFixedLabel2.ratio
 rw [srcW_eq2 j hj]
theorem actual_pinned_lcm2 (c:Nat)(hc:c<24):lcm2 c=D5FullFixedLabel2.L c := by
 unfold lcm2
 rw [foldl_lcm_two_congr (List.range 27) (List.range 6)
   (fun j h=>(ratio2 j c h).den) (fun j h=>(D5FullFixedLabel2.ratio j c h).den) 1]
 · exact D5FullFixedLabel2.actual_lcmRat c hc
 · intro j hj h hh
   rw [ratio_eq2 j c h (List.mem_range.mp hj)]
theorem actual_pinned_minimal2 (c:Nat)(hc:c<24)(m:Nat):
 D5FullFixedLabel2.L c∣m ↔ ∀j<27,∀h<6,(ratio2 j c h).den∣m :=
 D5LcmFinsetBridge.source_lcm_equiv 27 (fun j h=>(ratio2 j c h).den)
   (D5FullFixedLabel2.L c) (actual_pinned_lcm2 c hc) m
theorem actual_pinned_T2 (j c h:Nat)(hj:j<27)(hc:c<24):
 (ratio2 j c h*(lcm2 c:Rat)).num=D5FullFixedLabel2.t j c h := by
 rw [ratio_eq2 j c h hj,actual_pinned_lcm2 c hc,←D5FullFixedLabel2.actual_lcmRat c hc]
 exact D5FullFixedLabel2.actual_sourceT_all j c h hj hc
def pinnedTerm2 (r c h j i v:Nat):Rat :=
 if D5FullFixedLabel2.lane i v=h then srcRaw 2 r j i*D5FullFixedLabel2.b j c v*(D5FullFixedLabel2.fac i v:Rat) else 0
def pinnedKernel2 (r c h:Nat):Rat :=
 D5FullFixedLabel2.densePairs.foldl (fun z p=>z+(List.range 6).foldl
   (fun y v=>y+pinnedTerm2 r c h p.1 p.2 v) 0) 0
theorem pinned_term_eq2 (r c h j i v:Nat)(hr:r<3)(hj:j<27)(hi:i<6):
 pinnedTerm2 r c h j i v=D5FullFixedLabel2.fullTerm r c h j i v := by
 unfold pinnedTerm2 D5FullFixedLabel2.fullTerm
 rw [srcRaw_eq2 r j i hr hj hi]
theorem pinned_full_kernel2 (r c h:Nat)(hr:r<3)(hc:c<24)(hh:h<6):
 pinnedKernel2 r c h=0 := by
 unfold pinnedKernel2
 rw [D5FullFixedLabel2.foldl_step_congr D5FullFixedLabel2.densePairs
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+pinnedTerm2 r c h p.1 p.2 v) 0)
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+D5FullFixedLabel2.fullTerm r c h p.1 p.2 v) 0) 0]
 · exact D5FullFixedLabel2.actual_rawmul_kernel r c h hr hc hh
 · intro p hp a
   rcases p with ⟨j,i⟩
   unfold D5FullFixedLabel2.densePairs at hp
   obtain ⟨j0,hj0,hm⟩ := List.mem_flatMap.mp hp
   obtain ⟨i0,hi0,he⟩ := List.mem_map.mp hm
   have HJ : j0=j := congrArg Prod.fst he
   have HI : i0=i := congrArg Prod.snd he
   have hj:j<27 := by rw [←HJ];exact List.mem_range.mp hj0
   have hi:i<6 := by rw [←HI];exact List.mem_range.mp hi0
   congr 1
   apply D5FullFixedLabel2.foldl_step_congr
   intro v hv y
   rw [pinned_term_eq2 r c h j i v hr hj hi]
#print axioms ratio_eq2
#print axioms actual_pinned_lcm2
#print axioms actual_pinned_minimal2
#print axioms actual_pinned_T2
#print axioms pinned_term_eq2
#print axioms pinned_full_kernel2
end D5PinnedSourceCloseCore
