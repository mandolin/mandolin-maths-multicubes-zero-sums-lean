import D6FRawAdj
namespace GammaActualRawAST.Cof137
namespace Spectrum
variable {A : Type*}
structure Pair (A : Type*) where
  lo : A
  hi : A
def tot [CommRing A] (R : A) (p : Pair A) : A := p.lo+R*p.hi
def sumP [CommRing A] {ι : Type*} [Fintype ι] (f : ι→Pair A) : Pair A :=
  ⟨∑i,(f i).lo,∑i,(f i).hi⟩
def scale [CommRing A] (p : Pair A) (x : A) : Pair A := ⟨p.lo*x,p.hi*x⟩
def mul [CommRing A] (R : A) (a b : Pair A) : Pair A :=
  ⟨a.lo*b.lo,a.hi*b.lo+a.lo*b.hi+R*a.hi*b.hi⟩

@[simp] theorem tot_mul [CommRing A] (R : A) (a b : Pair A) :
    tot R (mul R a b)=tot R a*tot R b := by
  simp [mul,tot]; ring
@[simp] theorem tot_scale [CommRing A] (R : A) (a : Pair A) (x : A) :
    tot R (scale a x)=tot R a*x := by simp [scale,tot]; ring
@[simp] theorem tot_sum [CommRing A] {ι : Type*} [Fintype ι] (R : A) (f : ι→Pair A) :
    tot R (sumP f)=∑i,tot R (f i) := by simp [sumP,tot,Finset.sum_add_distrib,Finset.mul_sum]

def trStep [CommRing A] (R : A) (f : Fact A) (a b c : Pair A) : Pair A :=
  ⟨f.c*c.lo,f.c*c.hi-f.B*tot R b+f.a*tot R a⟩

def trReg [CommRing A] (R : A) (f : Fact A) : Nat→Pair A×Pair A×Pair A
  | 0 => (⟨3,0⟩,⟨f.c,0⟩,⟨f.c*f.c,-2*f.B⟩)
  | i+1 => let t:=trReg R f i; (t.2.1,t.2.2,trStep R f t.1 t.2.1 t.2.2)

def scalarReg [CommRing A] (R : A) (f : Fact A) : Nat→A×A×A
  | 0 => (3,f.c,f.c^2-2*R*f.B)
  | i+1 => let t:=scalarReg R f i; (t.2.1,t.2.2,f.c*t.2.2-R*f.B*t.2.1+R*f.a*t.1)

theorem tot_trStep [CommRing A] (R : A) (f : Fact A) (a b c : Pair A) :
    tot R (trStep R f a b c)=f.c*tot R c-R*f.B*tot R b+R*f.a*tot R a := by
  simp only [trStep,tot]; ring

theorem actual_trace_register [CommRing A] (R : A) (f : Fact A) (n : Nat) :
    let p:=trReg R f n
    (tot R p.1,tot R p.2.1,tot R p.2.2)=scalarReg R f n := by
  induction n with
  | zero =>
    simp [trReg,scalarReg,tot]; ring
  | succ n ih =>
    have h1:=congrArg Prod.fst ih
    have h2:=congrArg (fun p=>p.2.1) ih
    have h3:=congrArg (fun p=>p.2.2) ih
    dsimp only at h1 h2 h3
    simp only [trReg,scalarReg,tot_trStep,h1,h2,h3]

def traceAt [CommRing A] (R : A) (f : Fact A) (i : Nat) : Pair A :=
  if i=0 then ⟨3,0⟩ else if i=1 then ⟨f.c,0⟩ else (trReg R f (i-2)).2.2

def trace4 [CommRing A] (R : A) (fs : Fin 4→Fact A) (i : Nat) : Pair A :=
  mul R (mul R (mul R (mul R ⟨1,0⟩ (traceAt R (fs 0) i))
      (traceAt R (fs 1) i)) (traceAt R (fs 2) i)) (traceAt R (fs 3) i)

theorem actual_trace4 [CommRing A] (R : A) (fs : Fin 4→Fact A) (i : Nat) :
    tot R (trace4 R fs i)=tot R (traceAt R (fs 0) i)*tot R (traceAt R (fs 1) i)*
       tot R (traceAt R (fs 2) i)*tot R (traceAt R (fs 3) i) := by
  simp [trace4,tot_mul,show tot R (⟨1,0⟩ : Pair A)=1 by simp [tot]]

def divP [Field A] (p : Pair A) (i : Nat) : Pair A := ⟨p.lo/(i:A),p.hi/(i:A)⟩
@[simp] theorem tot_divP [Field A] (R : A) (p : Pair A) (i : Nat) :
    tot R (divP p i)=tot R p/(i:A) := by
  simp [tot,divP,div_eq_mul_inv]; ring

def newtonSum [Field A] (R : A) (tr E : Nat→Pair A) (i : Nat) : Pair A :=
  divP (sumP (fun k : Fin i =>
    let j:=k.val+1
    scale (mul R (E (i-j)) (tr j)) ((-1:A)^k.val))) i
theorem actual_paired_newton_step [Field A] (R : A) (tr E : Nat→Pair A) (i : Nat) :
    tot R (newtonSum R tr E i) =
      (∑ k : Fin i,tot R (E (i-(k.val+1)))*tot R (tr (k.val+1))*(-1:A)^k.val)/(i:A) := by
  simp [newtonSum]

def newtonReg [Field A] (R : A) (tr : Nat→Pair A) (i : Nat) : Pair A :=
  if hi : i=0 then ⟨1,0⟩ else
    divP (sumP (fun k : Fin i =>
      let j:=k.val+1
      have decreasing : i - j < i := by omega
      scale (mul R (newtonReg R tr (i-j)) (tr j)) ((-1:A)^k.val))) i
termination_by i

abbrev SpectralW (A : Type*) := Fin 5→Fin 81→A
def momAt [CommRing A] (R : A) (f : Fact A) (n : Nat) : A :=
  if n=0 then 0 else if n=1 then 1 else (momentState R f (n-2)).2.2
def momProduct [CommRing A] (R : A) (fs : Fin 4→Fact A) (which : Fin 5) (i : Nat) : A :=
  (-1:A)^i*∏s:Fin 4,momAt R (fs s) (i+if s.val+1=which.val then 1 else 0)
def physicalW [Field A] (R : A) (fs : Fin 4→Fact A) : SpectralW A :=
  fun k t=>∑ j : Fin (t.val+1),momProduct R fs k j.val*
    tot R (newtonReg R (trace4 R fs) (t.val-j.val))

theorem physical_W_block_order [Field A] (R : A) (fs : Fin 4→Fact A) (k : Fin 4) (i : Nat) :
    momProduct R fs k.succ i=(-1:A)^i*∏s:Fin 4,momAt R (fs s) (i+if s=k then 1 else 0) := by
  unfold momProduct
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have e : (j.val+1=k.succ.val) ↔ j=k := by
    simp [Fin.ext_iff]
  simp only [e]

theorem actual_newtonReg_read [Field A] (R : A) (tr : Nat→Pair A) (i : Nat) (h : i≠0) :
    newtonReg R tr i = newtonSum R tr (newtonReg R tr) i := by
  rw [newtonReg]
  simp [h,newtonSum]

#print axioms actual_trace_register
#print axioms actual_paired_newton_step
#print axioms physical_W_block_order
#print axioms actual_newtonReg_read

def slotViaPhysicalSpectrum [Field A] (x : Fin 137→A)
    (ds : Fin 16→A) (L : Fin 16→Six A) (n out : Six A)
    (kp : Fin 81→Fin 16→Six A) (c : A) (j : Fin 4) : A×A×A×A :=
  let R := actualProdR x
  let fs := fun j=>valFactor R (factorK j) (readBlock x j)
  slotComputed x R ds L n out kp c (physicalW R fs) j
theorem actual_slotViaSpectrum_keeps_q [Field A] (x : Fin 137→A)
    (ds : Fin 16→A) (L : Fin 16→Six A) (n out : Six A)
    (kp : Fin 81→Fin 16→Six A) (c : A) (j : Fin 4) :
    (slotViaPhysicalSpectrum x ds L n out kp c j).1=(oldAdj out).1 := rfl
#print axioms actual_slotViaSpectrum_keeps_q
end Spectrum
end GammaActualRawAST.Cof137
