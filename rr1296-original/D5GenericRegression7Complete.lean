import D5GenericFixedCore
namespace D5GenericRegression7Complete
open D5GenericFixedCore
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
def adj1:Array (Array (Array Int)) := #[#[#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[(-1),0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[2,0,0,0,0,0]]]
def sparse1Literal : Array (List (Nat×Nat)) := #[[(2,0)],[(1,0),(3,0)],[(4,0)],[(1,0),(5,0)],[(6,0)],[(1,0),(7,0)],[(8,0)],[(1,0),(9,0)],[(10,0)],[(11,0),(12,0)],[(11,0),(13,0)],[(11,0),(14,0)],[(11,0),(15,0)],[(11,0),(16,0)],[(11,0),(17,0)],[(11,0),(18,0)],[(11,0),(19,0)],[(20,0)],[(21,0)],[(22,0)],[(23,0)],[(24,0)],[(25,0)],[(26,0)]]
def sparse1At (c:Nat):List (Nat×Nat) := D5FullFixedLabel1.get sparse1Literal c
def t1:Table := ⟨D5FullFixedLabel1.N,D5FullFixedLabel1.M,D5FullFixedLabel1.f,D5FullFixedLabel1.den,D5FullFixedLabel1.w,D5FullFixedLabel1.L,D5FullFixedLabel1.t,D5FullFixedLabel1.get D5FullFixedLabel1.piv,D5FullFixedLabel1.get D5FullFixedLabel1.kept,(fun j c h=>D5FullFixedLabel1.get (D5FullFixedLabel1.get (D5FullFixedLabel1.get adj1 j) c) h),2,sparse1At,D5FullFixedLabel1.rowNonzero⟩
theorem sparse1:(List.range 24).all (checkSparse t1)=true := by decide
theorem inv1:(List.range 3).all (checkInvRow t1)=true := by decide
theorem checked1:Checked t1 := by
 refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,by decide,by decide⟩
 · intro c hc; exact (List.all_eq_true.mp sparse1) c (List.mem_range.mpr hc)
 · intro r hr; unfold checkSupport; change (D5FullFixedLabel1.rowNonzero r == D5FullFixedLabel1.rowNonzero r) = true; simp
 · intro r hr; exact D5FullFixedLabel1.allKernel r hr
 · intro r hr; exact (List.all_eq_true.mp inv1) r (List.mem_range.mpr hr)
theorem transfer_kernel1 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
 (fun b i=>b+(List.finRange 6).foldl (fun z v=>z+D5FullFixedLabel1.fullTerm r.val c.val h.val j.val i.val v.val) 0) 0) 0=0 :=
 kernel_fin t1 checked1 r c h
#print axioms sparse1
#print axioms inv1
#print axioms checked1
#print axioms transfer_kernel1
def adj2:Array (Array (Array Int)) := #[#[#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0]],#[#[(-1),0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[2,0,0,0,0,0],#[0,0,0,0,0,0]]]
def t2:Table := ⟨D5FullFixedLabel2.N,D5FullFixedLabel2.M,D5FullFixedLabel2.f,D5FullFixedLabel2.den,D5FullFixedLabel2.w,D5FullFixedLabel2.L,D5FullFixedLabel2.t,D5FullFixedLabel2.get D5FullFixedLabel2.piv,D5FullFixedLabel2.get D5FullFixedLabel2.kept,(fun j c h=>D5FullFixedLabel2.get (D5FullFixedLabel2.get (D5FullFixedLabel2.get adj2 j) c) h),2,D5FullFixedLabel2.sparsePairs,D5FullFixedLabel2.rowNonzero⟩
theorem sparse2:(List.range 24).all (checkSparse t2)=true := by decide
theorem inv2:(List.range 3).all (checkInvRow t2)=true := by decide
theorem checked2:Checked t2 := by
 refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,by decide,by decide⟩
 · intro c hc; exact (List.all_eq_true.mp sparse2) c (List.mem_range.mpr hc)
 · intro r hr; unfold checkSupport; change (D5FullFixedLabel2.rowNonzero r == D5FullFixedLabel2.rowNonzero r) = true; simp
 · intro r hr; exact D5FullFixedLabel2.allKernel r hr
 · intro r hr; exact (List.all_eq_true.mp inv2) r (List.mem_range.mpr hr)
theorem transfer_kernel2 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
 (fun b i=>b+(List.finRange 6).foldl (fun z v=>z+D5FullFixedLabel2.fullTerm r.val c.val h.val j.val i.val v.val) 0) 0) 0=0 :=
 kernel_fin t2 checked2 r c h
#print axioms sparse2
#print axioms inv2
#print axioms checked2
#print axioms transfer_kernel2
def adj3:Array (Array (Array Int)) := #[#[#[2,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0]],#[#[(-1),0,0,0,0,0],#[2,0,0,0,0,0],#[1,0,0,0,0,0]],#[#[(-1),0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0]]]
def t3:Table := ⟨D5FullFixedLabel3.N,D5FullFixedLabel3.M,D5FullFixedLabel3.f,D5FullFixedLabel3.den,D5FullFixedLabel3.w,D5FullFixedLabel3.L,D5FullFixedLabel3.t,D5FullFixedLabel3.get D5FullFixedLabel3.piv,D5FullFixedLabel3.get D5FullFixedLabel3.kept,(fun j c h=>D5FullFixedLabel3.get (D5FullFixedLabel3.get (D5FullFixedLabel3.get adj3 j) c) h),3,D5FullFixedLabel3.sparsePairs,D5FullFixedLabel3.rowNonzero⟩
theorem sparse3:(List.range 24).all (checkSparse t3)=true := by decide
theorem inv3:(List.range 3).all (checkInvRow t3)=true := by decide
theorem checked3:Checked t3 := by
 refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,by decide,by decide⟩
 · intro c hc; exact (List.all_eq_true.mp sparse3) c (List.mem_range.mpr hc)
 · intro r hr; unfold checkSupport; change (D5FullFixedLabel3.rowNonzero r == D5FullFixedLabel3.rowNonzero r) = true; simp
 · intro r hr; exact D5FullFixedLabel3.allKernel r hr
 · intro r hr; exact (List.all_eq_true.mp inv3) r (List.mem_range.mpr hr)
theorem transfer_kernel3 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
 (fun b i=>b+(List.finRange 6).foldl (fun z v=>z+D5FullFixedLabel3.fullTerm r.val c.val h.val j.val i.val v.val) 0) 0) 0=0 :=
 kernel_fin t3 checked3 r c h
#print axioms sparse3
#print axioms inv3
#print axioms checked3
#print axioms transfer_kernel3
def adj4:Array (Array (Array Int)) := #[#[#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0]],#[#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[2,0,0,0,0,0]],#[#[1,0,0,0,0,0],#[(-1),0,0,0,0,0],#[1,0,0,0,0,0]]]
def t4:Table := ⟨D5FullFixedLabel4.N,D5FullFixedLabel4.M,D5FullFixedLabel4.f,D5FullFixedLabel4.den,D5FullFixedLabel4.w,D5FullFixedLabel4.L,D5FullFixedLabel4.t,D5FullFixedLabel4.get D5FullFixedLabel4.piv,D5FullFixedLabel4.get D5FullFixedLabel4.kept,(fun j c h=>D5FullFixedLabel4.get (D5FullFixedLabel4.get (D5FullFixedLabel4.get adj4 j) c) h),1,D5FullFixedLabel4.sparsePairs,D5FullFixedLabel4.rowNonzero⟩
theorem sparse4:(List.range 24).all (checkSparse t4)=true := by decide
theorem inv4:(List.range 3).all (checkInvRow t4)=true := by decide
theorem checked4:Checked t4 := by
 refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,by decide,by decide⟩
 · intro c hc; exact (List.all_eq_true.mp sparse4) c (List.mem_range.mpr hc)
 · intro r hr; unfold checkSupport; change (D5FullFixedLabel4.rowNonzero r == D5FullFixedLabel4.rowNonzero r) = true; simp
 · intro r hr; exact D5FullFixedLabel4.allKernel r hr
 · intro r hr; exact (List.all_eq_true.mp inv4) r (List.mem_range.mpr hr)
theorem transfer_kernel4 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
 (fun b i=>b+(List.finRange 6).foldl (fun z v=>z+D5FullFixedLabel4.fullTerm r.val c.val h.val j.val i.val v.val) 0) 0) 0=0 :=
 kernel_fin t4 checked4 r c h
#print axioms sparse4
#print axioms inv4
#print axioms checked4
#print axioms transfer_kernel4
def adj5:Array (Array (Array Int)) := #[#[#[3,0,0,0,0,0],#[0,0,0,0,0,0],#[2,0,0,0,0,0],#[2,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[(-2),0,0,0,0,0],#[4,0,0,0,0,0],#[2,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[(-2),0,0,0,0,0],#[(-2),0,0,0,0,0],#[2,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[(-3),0,0,0,0,0],#[0,0,0,0,0,0],#[2,0,0,0,0,0],#[(-4),0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[3,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[3,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[(-3),0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[3,0,0,0,0,0]]]
def t5:Table := ⟨D5FullFixedLabel5.N,D5FullFixedLabel5.M,D5FullFixedLabel5.f,D5FullFixedLabel5.den,D5FullFixedLabel5.w,D5FullFixedLabel5.L,D5FullFixedLabel5.t,D5FullFixedLabel5.get D5FullFixedLabel5.piv,D5FullFixedLabel5.get D5FullFixedLabel5.kept,(fun j c h=>D5FullFixedLabel5.get (D5FullFixedLabel5.get (D5FullFixedLabel5.get adj5 j) c) h),6,D5FullFixedLabel5.sparsePairs,D5FullFixedLabel5.rowNonzero⟩
theorem sparse5:(List.range 24).all (checkSparse t5)=true := by decide
theorem inv5:(List.range 6).all (checkInvRow t5)=true := by decide
theorem checked5:Checked t5 := by
 refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,by decide,by decide⟩
 · intro c hc; exact (List.all_eq_true.mp sparse5) c (List.mem_range.mpr hc)
 · intro r hr; unfold checkSupport; change (D5FullFixedLabel5.rowNonzero r == D5FullFixedLabel5.rowNonzero r) = true; simp
 · intro r hr; exact D5FullFixedLabel5.allKernel r hr
 · intro r hr; exact (List.all_eq_true.mp inv5) r (List.mem_range.mpr hr)
theorem transfer_kernel5 (r:Fin 6)(c:Fin 24)(h:Fin 6):
 (List.finRange 30).foldl (fun a j=>a+(List.finRange 6).foldl
 (fun b i=>b+(List.finRange 6).foldl (fun z v=>z+D5FullFixedLabel5.fullTerm r.val c.val h.val j.val i.val v.val) 0) 0) 0=0 :=
 kernel_fin t5 checked5 r c h
#print axioms sparse5
#print axioms inv5
#print axioms checked5
#print axioms transfer_kernel5
def adj81:Array (Array (Array Int)) := #[#[#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0]]]
def t81:Table := ⟨D5FullFixedLabel81.N,D5FullFixedLabel81.M,D5FullFixedLabel81.f,D5FullFixedLabel81.den,D5FullFixedLabel81.w,D5FullFixedLabel81.L,D5FullFixedLabel81.t,D5FullFixedLabel81.get D5FullFixedLabel81.piv,D5FullFixedLabel81.get D5FullFixedLabel81.kept,(fun j c h=>D5FullFixedLabel81.get (D5FullFixedLabel81.get (D5FullFixedLabel81.get adj81 j) c) h),4,D5FullFixedLabel81.sparsePairs,D5FullFixedLabel81.rowNonzero⟩
theorem sparse81:(List.range 24).all (checkSparse t81)=true := by decide
theorem inv81:(List.range 3).all (checkInvRow t81)=true := by decide
theorem checked81:Checked t81 := by
 refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,by decide,by decide⟩
 · intro c hc; exact (List.all_eq_true.mp sparse81) c (List.mem_range.mpr hc)
 · intro r hr; unfold checkSupport; change (D5FullFixedLabel81.rowNonzero r == D5FullFixedLabel81.rowNonzero r) = true; simp
 · intro r hr; exact D5FullFixedLabel81.allKernel r hr
 · intro r hr; exact (List.all_eq_true.mp inv81) r (List.mem_range.mpr hr)
theorem transfer_kernel81 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
 (fun b i=>b+(List.finRange 6).foldl (fun z v=>z+D5FullFixedLabel81.fullTerm r.val c.val h.val j.val i.val v.val) 0) 0) 0=0 :=
 kernel_fin t81 checked81 r c h
#print axioms sparse81
#print axioms inv81
#print axioms checked81
#print axioms transfer_kernel81
def adj162:Array (Array (Array Int)) := #[#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0]],#[#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0]],#[#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]]]
def t162:Table := ⟨D5FullFixedLabel162.N,D5FullFixedLabel162.M,D5FullFixedLabel162.f,D5FullFixedLabel162.den,D5FullFixedLabel162.w,D5FullFixedLabel162.L,D5FullFixedLabel162.t,D5FullFixedLabel162.get D5FullFixedLabel162.piv,D5FullFixedLabel162.get D5FullFixedLabel162.kept,(fun j c h=>D5FullFixedLabel162.get (D5FullFixedLabel162.get (D5FullFixedLabel162.get adj162 j) c) h),4,D5FullFixedLabel162.sparsePairs,D5FullFixedLabel162.rowNonzero⟩
theorem sparse162:(List.range 24).all (checkSparse t162)=true := by decide
theorem inv162:(List.range 3).all (checkInvRow t162)=true := by decide
theorem checked162:Checked t162 := by
 refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,by decide,by decide⟩
 · intro c hc; exact (List.all_eq_true.mp sparse162) c (List.mem_range.mpr hc)
 · intro r hr; unfold checkSupport; change (D5FullFixedLabel162.rowNonzero r == D5FullFixedLabel162.rowNonzero r) = true; simp
 · intro r hr; exact D5FullFixedLabel162.allKernel r hr
 · intro r hr; exact (List.all_eq_true.mp inv162) r (List.mem_range.mpr hr)
theorem transfer_kernel162 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
 (fun b i=>b+(List.finRange 6).foldl (fun z v=>z+D5FullFixedLabel162.fullTerm r.val c.val h.val j.val i.val v.val) 0) 0) 0=0 :=
 kernel_fin t162 checked162 r c h
#print axioms sparse162
#print axioms inv162
#print axioms checked162
#print axioms transfer_kernel162
end D5GenericRegression7Complete
