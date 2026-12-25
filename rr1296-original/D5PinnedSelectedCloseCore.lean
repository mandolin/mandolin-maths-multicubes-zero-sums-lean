import D5PinnedSelectedBindingCore
import D5PinnedFinKernelCore
namespace D5PinnedSelectedCloseCore
open D5PinnedSourceBindingCore D5PinnedSelectedBindingCore D5FixedCoreBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def ratio3 (j c h:Nat):Rat := D5FullFixedLabel3.b j c h/(srcW 3 j:Rat)
def lcm3 (c:Nat):Nat :=
 (List.range 27).foldl (fun a j=>(List.range 6).foldl (fun q h=>Nat.lcm q (ratio3 j c h).den) a) 1
theorem ratio_eq3 (j c h:Nat)(hj:j<27):ratio3 j c h=D5FullFixedLabel3.ratio j c h := by
 unfold ratio3 D5FullFixedLabel3.ratio
 rw [srcW_eq3 j hj]
theorem actual_pinned_lcm3 (c:Nat)(hc:c<24):lcm3 c=D5FullFixedLabel3.L c := by
 unfold lcm3
 rw [foldl_lcm_two_congr (List.range 27) (List.range 6)
   (fun j h=>(ratio3 j c h).den) (fun j h=>(D5FullFixedLabel3.ratio j c h).den) 1]
 · exact D5FullFixedLabel3.actual_lcmRat c hc
 · intro j hj h hh
   rw [ratio_eq3 j c h (List.mem_range.mp hj)]
theorem actual_pinned_minimal3 (c:Nat)(hc:c<24)(m:Nat):
 D5FullFixedLabel3.L c∣m ↔ ∀j<27,∀h<6,(ratio3 j c h).den∣m :=
 D5LcmFinsetBridge.source_lcm_equiv 27 (fun j h=>(ratio3 j c h).den)
   (D5FullFixedLabel3.L c) (actual_pinned_lcm3 c hc) m
theorem actual_pinned_T3 (j c h:Nat)(hj:j<27)(hc:c<24):
 (ratio3 j c h*(lcm3 c:Rat)).num=D5FullFixedLabel3.t j c h := by
 rw [ratio_eq3 j c h hj,actual_pinned_lcm3 c hc,←D5FullFixedLabel3.actual_lcmRat c hc]
 exact D5FullFixedLabel3.actual_sourceT_all j c h hj hc
def pinnedTerm3 (r c h j i v:Nat):Rat :=
 if D5FullFixedLabel3.lane i v=h then D5PinnedSelectedBindingCore.srcRaw 3 r j i*D5FullFixedLabel3.b j c v*(D5FullFixedLabel3.fac i v:Rat) else 0
def pinnedKernel3 (r c h:Nat):Rat :=
 D5FullFixedLabel3.densePairs.foldl (fun z p=>z+(List.range 6).foldl
   (fun y v=>y+pinnedTerm3 r c h p.1 p.2 v) 0) 0
theorem pinned_term_eq3 (r c h j i v:Nat)(hr:r<3)(hj:j<27)(hi:i<6):
 pinnedTerm3 r c h j i v=D5FullFixedLabel3.fullTerm r c h j i v := by
 unfold pinnedTerm3 D5FullFixedLabel3.fullTerm
 rw [srcRaw_eq3 r j i hr hj hi]
theorem pinned_full_kernel3 (r c h:Nat)(hr:r<3)(hc:c<24)(hh:h<6):
 pinnedKernel3 r c h=0 := by
 unfold pinnedKernel3
 rw [D5FullFixedLabel3.foldl_step_congr D5FullFixedLabel3.densePairs
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+pinnedTerm3 r c h p.1 p.2 v) 0)
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+D5FullFixedLabel3.fullTerm r c h p.1 p.2 v) 0) 0]
 · exact D5FullFixedLabel3.actual_rawmul_kernel r c h hr hc hh
 · intro p hp a
   rcases p with ⟨j,i⟩
   unfold D5FullFixedLabel3.densePairs at hp
   obtain ⟨j0,hj0,hm⟩ := List.mem_flatMap.mp hp
   obtain ⟨i0,hi0,he⟩ := List.mem_map.mp hm
   have HJ : j0=j := congrArg Prod.fst he
   have HI : i0=i := congrArg Prod.snd he
   have hj:j<27 := by rw [←HJ];exact List.mem_range.mp hj0
   have hi:i<6 := by rw [←HI];exact List.mem_range.mp hi0
   congr 1
   apply D5FullFixedLabel3.foldl_step_congr
   intro v hv y
   rw [pinned_term_eq3 r c h j i v hr hj hi]
def rawKernelFin3 (r:Fin 3)(c:Fin 24)(h:Fin 6):Rat :=
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
      z+pinnedTerm3 r.val c.val h.val j.val i.val v.val) 0) 0) 0
theorem actual_fin_kernel3 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 rawKernelFin3 r c h=0 := by
 unfold rawKernelFin3
 rw [D5PinnedFinKernelCore.triple_fin_dense]
 exact pinned_full_kernel3 r.val c.val h.val r.isLt c.isLt h.isLt
theorem actual_index_eq3 (a b h:Fin 6):
 D5PinnedFinKernelCore.pinnedRawIndex a b=h ↔ D5FullFixedLabel3.lane a.val b.val=h.val := by
 exact D5PinnedFinKernelCore.actual_index_eq1 a b h
theorem actual_factor_eq3 (a b:Fin 6):
 D5PinnedFinKernelCore.pinnedRawFactor a b=(D5FullFixedLabel3.fac a.val b.val:Rat) := by
 exact D5PinnedFinKernelCore.actual_factor_eq1 a b
#print axioms ratio_eq3
#print axioms actual_pinned_lcm3
#print axioms actual_pinned_minimal3
#print axioms actual_pinned_T3
#print axioms pinned_term_eq3
#print axioms pinned_full_kernel3
#print axioms actual_fin_kernel3
#print axioms actual_index_eq3
#print axioms actual_factor_eq3

def ratio4 (j c h:Nat):Rat := D5FullFixedLabel4.b j c h/(srcW 4 j:Rat)
def lcm4 (c:Nat):Nat :=
 (List.range 27).foldl (fun a j=>(List.range 6).foldl (fun q h=>Nat.lcm q (ratio4 j c h).den) a) 1
theorem ratio_eq4 (j c h:Nat)(hj:j<27):ratio4 j c h=D5FullFixedLabel4.ratio j c h := by
 unfold ratio4 D5FullFixedLabel4.ratio
 rw [srcW_eq4 j hj]
theorem actual_pinned_lcm4 (c:Nat)(hc:c<24):lcm4 c=D5FullFixedLabel4.L c := by
 unfold lcm4
 rw [foldl_lcm_two_congr (List.range 27) (List.range 6)
   (fun j h=>(ratio4 j c h).den) (fun j h=>(D5FullFixedLabel4.ratio j c h).den) 1]
 · exact D5FullFixedLabel4.actual_lcmRat c hc
 · intro j hj h hh
   rw [ratio_eq4 j c h (List.mem_range.mp hj)]
theorem actual_pinned_minimal4 (c:Nat)(hc:c<24)(m:Nat):
 D5FullFixedLabel4.L c∣m ↔ ∀j<27,∀h<6,(ratio4 j c h).den∣m :=
 D5LcmFinsetBridge.source_lcm_equiv 27 (fun j h=>(ratio4 j c h).den)
   (D5FullFixedLabel4.L c) (actual_pinned_lcm4 c hc) m
theorem actual_pinned_T4 (j c h:Nat)(hj:j<27)(hc:c<24):
 (ratio4 j c h*(lcm4 c:Rat)).num=D5FullFixedLabel4.t j c h := by
 rw [ratio_eq4 j c h hj,actual_pinned_lcm4 c hc,←D5FullFixedLabel4.actual_lcmRat c hc]
 exact D5FullFixedLabel4.actual_sourceT_all j c h hj hc
def pinnedTerm4 (r c h j i v:Nat):Rat :=
 if D5FullFixedLabel4.lane i v=h then D5PinnedSelectedBindingCore.srcRaw 4 r j i*D5FullFixedLabel4.b j c v*(D5FullFixedLabel4.fac i v:Rat) else 0
def pinnedKernel4 (r c h:Nat):Rat :=
 D5FullFixedLabel4.densePairs.foldl (fun z p=>z+(List.range 6).foldl
   (fun y v=>y+pinnedTerm4 r c h p.1 p.2 v) 0) 0
theorem pinned_term_eq4 (r c h j i v:Nat)(hr:r<3)(hj:j<27)(hi:i<6):
 pinnedTerm4 r c h j i v=D5FullFixedLabel4.fullTerm r c h j i v := by
 unfold pinnedTerm4 D5FullFixedLabel4.fullTerm
 rw [srcRaw_eq4 r j i hr hj hi]
theorem pinned_full_kernel4 (r c h:Nat)(hr:r<3)(hc:c<24)(hh:h<6):
 pinnedKernel4 r c h=0 := by
 unfold pinnedKernel4
 rw [D5FullFixedLabel4.foldl_step_congr D5FullFixedLabel4.densePairs
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+pinnedTerm4 r c h p.1 p.2 v) 0)
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+D5FullFixedLabel4.fullTerm r c h p.1 p.2 v) 0) 0]
 · exact D5FullFixedLabel4.actual_rawmul_kernel r c h hr hc hh
 · intro p hp a
   rcases p with ⟨j,i⟩
   unfold D5FullFixedLabel4.densePairs at hp
   obtain ⟨j0,hj0,hm⟩ := List.mem_flatMap.mp hp
   obtain ⟨i0,hi0,he⟩ := List.mem_map.mp hm
   have HJ : j0=j := congrArg Prod.fst he
   have HI : i0=i := congrArg Prod.snd he
   have hj:j<27 := by rw [←HJ];exact List.mem_range.mp hj0
   have hi:i<6 := by rw [←HI];exact List.mem_range.mp hi0
   congr 1
   apply D5FullFixedLabel4.foldl_step_congr
   intro v hv y
   rw [pinned_term_eq4 r c h j i v hr hj hi]
def rawKernelFin4 (r:Fin 3)(c:Fin 24)(h:Fin 6):Rat :=
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
      z+pinnedTerm4 r.val c.val h.val j.val i.val v.val) 0) 0) 0
theorem actual_fin_kernel4 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 rawKernelFin4 r c h=0 := by
 unfold rawKernelFin4
 rw [D5PinnedFinKernelCore.triple_fin_dense]
 exact pinned_full_kernel4 r.val c.val h.val r.isLt c.isLt h.isLt
theorem actual_index_eq4 (a b h:Fin 6):
 D5PinnedFinKernelCore.pinnedRawIndex a b=h ↔ D5FullFixedLabel4.lane a.val b.val=h.val := by
 exact D5PinnedFinKernelCore.actual_index_eq1 a b h
theorem actual_factor_eq4 (a b:Fin 6):
 D5PinnedFinKernelCore.pinnedRawFactor a b=(D5FullFixedLabel4.fac a.val b.val:Rat) := by
 exact D5PinnedFinKernelCore.actual_factor_eq1 a b
#print axioms ratio_eq4
#print axioms actual_pinned_lcm4
#print axioms actual_pinned_minimal4
#print axioms actual_pinned_T4
#print axioms pinned_term_eq4
#print axioms pinned_full_kernel4
#print axioms actual_fin_kernel4
#print axioms actual_index_eq4
#print axioms actual_factor_eq4

def ratio5 (j c h:Nat):Rat := D5FullFixedLabel5.b j c h/(srcW 5 j:Rat)
def lcm5 (c:Nat):Nat :=
 (List.range 30).foldl (fun a j=>(List.range 6).foldl (fun q h=>Nat.lcm q (ratio5 j c h).den) a) 1
theorem ratio_eq5 (j c h:Nat)(hj:j<30):ratio5 j c h=D5FullFixedLabel5.ratio j c h := by
 unfold ratio5 D5FullFixedLabel5.ratio
 rw [srcW_eq5 j hj]
theorem actual_pinned_lcm5 (c:Nat)(hc:c<24):lcm5 c=D5FullFixedLabel5.L c := by
 unfold lcm5
 rw [foldl_lcm_two_congr (List.range 30) (List.range 6)
   (fun j h=>(ratio5 j c h).den) (fun j h=>(D5FullFixedLabel5.ratio j c h).den) 1]
 · exact D5FullFixedLabel5.actual_lcmRat c hc
 · intro j hj h hh
   rw [ratio_eq5 j c h (List.mem_range.mp hj)]
theorem actual_pinned_minimal5 (c:Nat)(hc:c<24)(m:Nat):
 D5FullFixedLabel5.L c∣m ↔ ∀j<30,∀h<6,(ratio5 j c h).den∣m :=
 D5LcmFinsetBridge.source_lcm_equiv 30 (fun j h=>(ratio5 j c h).den)
   (D5FullFixedLabel5.L c) (actual_pinned_lcm5 c hc) m
theorem actual_pinned_T5 (j c h:Nat)(hj:j<30)(hc:c<24):
 (ratio5 j c h*(lcm5 c:Rat)).num=D5FullFixedLabel5.t j c h := by
 rw [ratio_eq5 j c h hj,actual_pinned_lcm5 c hc,←D5FullFixedLabel5.actual_lcmRat c hc]
 exact D5FullFixedLabel5.actual_sourceT_all j c h hj hc
def pinnedTerm5 (r c h j i v:Nat):Rat :=
 if D5FullFixedLabel5.lane i v=h then D5PinnedSelectedBindingCore.srcRaw 5 r j i*D5FullFixedLabel5.b j c v*(D5FullFixedLabel5.fac i v:Rat) else 0
def pinnedKernel5 (r c h:Nat):Rat :=
 D5FullFixedLabel5.densePairs.foldl (fun z p=>z+(List.range 6).foldl
   (fun y v=>y+pinnedTerm5 r c h p.1 p.2 v) 0) 0
theorem pinned_term_eq5 (r c h j i v:Nat)(hr:r<6)(hj:j<30)(hi:i<6):
 pinnedTerm5 r c h j i v=D5FullFixedLabel5.fullTerm r c h j i v := by
 unfold pinnedTerm5 D5FullFixedLabel5.fullTerm
 rw [srcRaw_eq5 r j i hr hj hi]
theorem pinned_full_kernel5 (r c h:Nat)(hr:r<6)(hc:c<24)(hh:h<6):
 pinnedKernel5 r c h=0 := by
 unfold pinnedKernel5
 rw [D5FullFixedLabel5.foldl_step_congr D5FullFixedLabel5.densePairs
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+pinnedTerm5 r c h p.1 p.2 v) 0)
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+D5FullFixedLabel5.fullTerm r c h p.1 p.2 v) 0) 0]
 · exact D5FullFixedLabel5.actual_rawmul_kernel r c h hr hc hh
 · intro p hp a
   rcases p with ⟨j,i⟩
   unfold D5FullFixedLabel5.densePairs at hp
   obtain ⟨j0,hj0,hm⟩ := List.mem_flatMap.mp hp
   obtain ⟨i0,hi0,he⟩ := List.mem_map.mp hm
   have HJ : j0=j := congrArg Prod.fst he
   have HI : i0=i := congrArg Prod.snd he
   have hj:j<30 := by rw [←HJ];exact List.mem_range.mp hj0
   have hi:i<6 := by rw [←HI];exact List.mem_range.mp hi0
   congr 1
   apply D5FullFixedLabel5.foldl_step_congr
   intro v hv y
   rw [pinned_term_eq5 r c h j i v hr hj hi]
def rawKernelFin5 (r:Fin 6)(c:Fin 24)(h:Fin 6):Rat :=
 (List.finRange 30).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
      z+pinnedTerm5 r.val c.val h.val j.val i.val v.val) 0) 0) 0
theorem actual_fin_kernel5 (r:Fin 6)(c:Fin 24)(h:Fin 6):
 rawKernelFin5 r c h=0 := by
 unfold rawKernelFin5
 rw [D5PinnedFinKernelCore.triple_fin_dense]
 exact pinned_full_kernel5 r.val c.val h.val r.isLt c.isLt h.isLt
theorem actual_index_eq5 (a b h:Fin 6):
 D5PinnedFinKernelCore.pinnedRawIndex a b=h ↔ D5FullFixedLabel5.lane a.val b.val=h.val := by
 exact D5PinnedFinKernelCore.actual_index_eq1 a b h
theorem actual_factor_eq5 (a b:Fin 6):
 D5PinnedFinKernelCore.pinnedRawFactor a b=(D5FullFixedLabel5.fac a.val b.val:Rat) := by
 exact D5PinnedFinKernelCore.actual_factor_eq1 a b
#print axioms ratio_eq5
#print axioms actual_pinned_lcm5
#print axioms actual_pinned_minimal5
#print axioms actual_pinned_T5
#print axioms pinned_term_eq5
#print axioms pinned_full_kernel5
#print axioms actual_fin_kernel5
#print axioms actual_index_eq5
#print axioms actual_factor_eq5

def ratio81 (j c h:Nat):Rat := D5FullFixedLabel81.b j c h/(srcW 81 j:Rat)
def lcm81 (c:Nat):Nat :=
 (List.range 27).foldl (fun a j=>(List.range 6).foldl (fun q h=>Nat.lcm q (ratio81 j c h).den) a) 1
theorem ratio_eq81 (j c h:Nat)(hj:j<27):ratio81 j c h=D5FullFixedLabel81.ratio j c h := by
 unfold ratio81 D5FullFixedLabel81.ratio
 rw [srcW_eq81 j hj]
theorem actual_pinned_lcm81 (c:Nat)(hc:c<24):lcm81 c=D5FullFixedLabel81.L c := by
 unfold lcm81
 rw [foldl_lcm_two_congr (List.range 27) (List.range 6)
   (fun j h=>(ratio81 j c h).den) (fun j h=>(D5FullFixedLabel81.ratio j c h).den) 1]
 · exact D5FullFixedLabel81.actual_lcmRat c hc
 · intro j hj h hh
   rw [ratio_eq81 j c h (List.mem_range.mp hj)]
theorem actual_pinned_minimal81 (c:Nat)(hc:c<24)(m:Nat):
 D5FullFixedLabel81.L c∣m ↔ ∀j<27,∀h<6,(ratio81 j c h).den∣m :=
 D5LcmFinsetBridge.source_lcm_equiv 27 (fun j h=>(ratio81 j c h).den)
   (D5FullFixedLabel81.L c) (actual_pinned_lcm81 c hc) m
theorem actual_pinned_T81 (j c h:Nat)(hj:j<27)(hc:c<24):
 (ratio81 j c h*(lcm81 c:Rat)).num=D5FullFixedLabel81.t j c h := by
 rw [ratio_eq81 j c h hj,actual_pinned_lcm81 c hc,←D5FullFixedLabel81.actual_lcmRat c hc]
 exact D5FullFixedLabel81.actual_sourceT_all j c h hj hc
def pinnedTerm81 (r c h j i v:Nat):Rat :=
 if D5FullFixedLabel81.lane i v=h then D5PinnedSelectedBindingCore.srcRaw 81 r j i*D5FullFixedLabel81.b j c v*(D5FullFixedLabel81.fac i v:Rat) else 0
def pinnedKernel81 (r c h:Nat):Rat :=
 D5FullFixedLabel81.densePairs.foldl (fun z p=>z+(List.range 6).foldl
   (fun y v=>y+pinnedTerm81 r c h p.1 p.2 v) 0) 0
theorem pinned_term_eq81 (r c h j i v:Nat)(hr:r<3)(hj:j<27)(hi:i<6):
 pinnedTerm81 r c h j i v=D5FullFixedLabel81.fullTerm r c h j i v := by
 unfold pinnedTerm81 D5FullFixedLabel81.fullTerm
 rw [srcRaw_eq81 r j i hr hj hi]
theorem pinned_full_kernel81 (r c h:Nat)(hr:r<3)(hc:c<24)(hh:h<6):
 pinnedKernel81 r c h=0 := by
 unfold pinnedKernel81
 rw [D5FullFixedLabel81.foldl_step_congr D5FullFixedLabel81.densePairs
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+pinnedTerm81 r c h p.1 p.2 v) 0)
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+D5FullFixedLabel81.fullTerm r c h p.1 p.2 v) 0) 0]
 · exact D5FullFixedLabel81.actual_rawmul_kernel r c h hr hc hh
 · intro p hp a
   rcases p with ⟨j,i⟩
   unfold D5FullFixedLabel81.densePairs at hp
   obtain ⟨j0,hj0,hm⟩ := List.mem_flatMap.mp hp
   obtain ⟨i0,hi0,he⟩ := List.mem_map.mp hm
   have HJ : j0=j := congrArg Prod.fst he
   have HI : i0=i := congrArg Prod.snd he
   have hj:j<27 := by rw [←HJ];exact List.mem_range.mp hj0
   have hi:i<6 := by rw [←HI];exact List.mem_range.mp hi0
   congr 1
   apply D5FullFixedLabel81.foldl_step_congr
   intro v hv y
   rw [pinned_term_eq81 r c h j i v hr hj hi]
def rawKernelFin81 (r:Fin 3)(c:Fin 24)(h:Fin 6):Rat :=
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
      z+pinnedTerm81 r.val c.val h.val j.val i.val v.val) 0) 0) 0
theorem actual_fin_kernel81 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 rawKernelFin81 r c h=0 := by
 unfold rawKernelFin81
 rw [D5PinnedFinKernelCore.triple_fin_dense]
 exact pinned_full_kernel81 r.val c.val h.val r.isLt c.isLt h.isLt
theorem actual_index_eq81 (a b h:Fin 6):
 D5PinnedFinKernelCore.pinnedRawIndex a b=h ↔ D5FullFixedLabel81.lane a.val b.val=h.val := by
 exact D5PinnedFinKernelCore.actual_index_eq1 a b h
theorem actual_factor_eq81 (a b:Fin 6):
 D5PinnedFinKernelCore.pinnedRawFactor a b=(D5FullFixedLabel81.fac a.val b.val:Rat) := by
 exact D5PinnedFinKernelCore.actual_factor_eq1 a b
#print axioms ratio_eq81
#print axioms actual_pinned_lcm81
#print axioms actual_pinned_minimal81
#print axioms actual_pinned_T81
#print axioms pinned_term_eq81
#print axioms pinned_full_kernel81
#print axioms actual_fin_kernel81
#print axioms actual_index_eq81
#print axioms actual_factor_eq81

def ratio162 (j c h:Nat):Rat := D5FullFixedLabel162.b j c h/(srcW 162 j:Rat)
def lcm162 (c:Nat):Nat :=
 (List.range 27).foldl (fun a j=>(List.range 6).foldl (fun q h=>Nat.lcm q (ratio162 j c h).den) a) 1
theorem ratio_eq162 (j c h:Nat)(hj:j<27):ratio162 j c h=D5FullFixedLabel162.ratio j c h := by
 unfold ratio162 D5FullFixedLabel162.ratio
 rw [srcW_eq162 j hj]
theorem actual_pinned_lcm162 (c:Nat)(hc:c<24):lcm162 c=D5FullFixedLabel162.L c := by
 unfold lcm162
 rw [foldl_lcm_two_congr (List.range 27) (List.range 6)
   (fun j h=>(ratio162 j c h).den) (fun j h=>(D5FullFixedLabel162.ratio j c h).den) 1]
 · exact D5FullFixedLabel162.actual_lcmRat c hc
 · intro j hj h hh
   rw [ratio_eq162 j c h (List.mem_range.mp hj)]
theorem actual_pinned_minimal162 (c:Nat)(hc:c<24)(m:Nat):
 D5FullFixedLabel162.L c∣m ↔ ∀j<27,∀h<6,(ratio162 j c h).den∣m :=
 D5LcmFinsetBridge.source_lcm_equiv 27 (fun j h=>(ratio162 j c h).den)
   (D5FullFixedLabel162.L c) (actual_pinned_lcm162 c hc) m
theorem actual_pinned_T162 (j c h:Nat)(hj:j<27)(hc:c<24):
 (ratio162 j c h*(lcm162 c:Rat)).num=D5FullFixedLabel162.t j c h := by
 rw [ratio_eq162 j c h hj,actual_pinned_lcm162 c hc,←D5FullFixedLabel162.actual_lcmRat c hc]
 exact D5FullFixedLabel162.actual_sourceT_all j c h hj hc
def pinnedTerm162 (r c h j i v:Nat):Rat :=
 if D5FullFixedLabel162.lane i v=h then D5PinnedSelectedBindingCore.srcRaw 162 r j i*D5FullFixedLabel162.b j c v*(D5FullFixedLabel162.fac i v:Rat) else 0
def pinnedKernel162 (r c h:Nat):Rat :=
 D5FullFixedLabel162.densePairs.foldl (fun z p=>z+(List.range 6).foldl
   (fun y v=>y+pinnedTerm162 r c h p.1 p.2 v) 0) 0
theorem pinned_term_eq162 (r c h j i v:Nat)(hr:r<3)(hj:j<27)(hi:i<6):
 pinnedTerm162 r c h j i v=D5FullFixedLabel162.fullTerm r c h j i v := by
 unfold pinnedTerm162 D5FullFixedLabel162.fullTerm
 rw [srcRaw_eq162 r j i hr hj hi]
theorem pinned_full_kernel162 (r c h:Nat)(hr:r<3)(hc:c<24)(hh:h<6):
 pinnedKernel162 r c h=0 := by
 unfold pinnedKernel162
 rw [D5FullFixedLabel162.foldl_step_congr D5FullFixedLabel162.densePairs
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+pinnedTerm162 r c h p.1 p.2 v) 0)
       (fun z p=>z+(List.range 6).foldl (fun y v=>y+D5FullFixedLabel162.fullTerm r c h p.1 p.2 v) 0) 0]
 · exact D5FullFixedLabel162.actual_rawmul_kernel r c h hr hc hh
 · intro p hp a
   rcases p with ⟨j,i⟩
   unfold D5FullFixedLabel162.densePairs at hp
   obtain ⟨j0,hj0,hm⟩ := List.mem_flatMap.mp hp
   obtain ⟨i0,hi0,he⟩ := List.mem_map.mp hm
   have HJ : j0=j := congrArg Prod.fst he
   have HI : i0=i := congrArg Prod.snd he
   have hj:j<27 := by rw [←HJ];exact List.mem_range.mp hj0
   have hi:i<6 := by rw [←HI];exact List.mem_range.mp hi0
   congr 1
   apply D5FullFixedLabel162.foldl_step_congr
   intro v hv y
   rw [pinned_term_eq162 r c h j i v hr hj hi]
def rawKernelFin162 (r:Fin 3)(c:Fin 24)(h:Fin 6):Rat :=
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
      z+pinnedTerm162 r.val c.val h.val j.val i.val v.val) 0) 0) 0
theorem actual_fin_kernel162 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 rawKernelFin162 r c h=0 := by
 unfold rawKernelFin162
 rw [D5PinnedFinKernelCore.triple_fin_dense]
 exact pinned_full_kernel162 r.val c.val h.val r.isLt c.isLt h.isLt
theorem actual_index_eq162 (a b h:Fin 6):
 D5PinnedFinKernelCore.pinnedRawIndex a b=h ↔ D5FullFixedLabel162.lane a.val b.val=h.val := by
 exact D5PinnedFinKernelCore.actual_index_eq1 a b h
theorem actual_factor_eq162 (a b:Fin 6):
 D5PinnedFinKernelCore.pinnedRawFactor a b=(D5FullFixedLabel162.fac a.val b.val:Rat) := by
 exact D5PinnedFinKernelCore.actual_factor_eq1 a b
#print axioms ratio_eq162
#print axioms actual_pinned_lcm162
#print axioms actual_pinned_minimal162
#print axioms actual_pinned_T162
#print axioms pinned_term_eq162
#print axioms pinned_full_kernel162
#print axioms actual_fin_kernel162
#print axioms actual_index_eq162
#print axioms actual_factor_eq162
end D5PinnedSelectedCloseCore
