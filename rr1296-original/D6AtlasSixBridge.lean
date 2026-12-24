import D6Tag1DnormAdjScale
import D6AtlasRawStartIntegrated
open D6ActualJbase Polynomial AdjoinRoot
namespace AtlasSixBridge
variable {R : Type*} [CommRing R] [Nontrivial R]
def pack (x : Fin 6→R) : Gauss6 R := ⟨⟨x 0,x 3⟩,⟨x 1,x 4⟩,⟨x 2,x 5⟩⟩
def unpack (x : Gauss6 R) : Fin 6→R :=
  ![x.c0.lo,x.c1.lo,x.c2.lo,x.c0.hi,x.c1.hi,x.c2.hi]
lemma unpack_pack (x : Fin 6→R) : unpack (pack x)=x := by
  funext i; fin_cases i <;> simp [unpack,pack]
lemma pack_inj : Function.Injective (pack (R:=R)) := by
  intro x y h; simpa [unpack_pack] using congrArg unpack h
lemma pack_mul (x y : Fin 6→R) :
  pack (AtlasSix.mul x y)=mul6 (pack x) (pack y) := by
  have hq (a b : QPair R) (h0:a.lo=b.lo) (h1:a.hi=b.hi) : a=b := by cases a; cases b; congr
  have hc (a b : Gauss6 R) (h0:a.c0=b.c0) (h1:a.c1=b.c1) (h2:a.c2=b.c2) : a=b := by cases a; cases b; congr
  apply hc <;> apply hq <;> simp [pack,AtlasSix.mul,mul6,gadd,gsc,gmul,qmul] <;> ring
noncomputable def enc (x : Fin 6→R) : WorkSix R := sixEncode (pack x)
lemma enc_mul (x y : Fin 6→R) : enc (AtlasSix.mul x y)=enc x*enc y := by
  rw [enc,pack_mul,sixEncode_mul]; rfl
lemma enc_inj : Function.Injective (enc (R:=R)) := fun _ _ h=>pack_inj (sixEncode_inj h)
lemma enc_add (x y : Fin 6→R) : enc (x+y)=enc x+enc y := by
  unfold enc sixEncode cubEncode cubPoly toC pack toG
  have hp (a b c d : R) : (⟨a+c,b+d⟩ : G R)=(⟨a,b⟩ : G R)+(⟨c,d⟩ : G R) := rfl
  simp only [Pi.add_apply,hp,map_add,map_mul,map_pow]
  ring
lemma enc_zero : enc (0:Fin 6→R)=0 := by
  unfold enc sixEncode cubEncode cubPoly toC pack toG
  simp [show (⟨0,0⟩ : G R)=0 from rfl]
lemma enc_one : enc (AtlasSix.one6:Fin 6→R)=1 := by
  unfold enc sixEncode cubEncode cubPoly toC pack toG AtlasSix.one6
  simp [show (⟨0,0⟩ : G R)=0 from rfl,show (⟨1,0⟩ : G R)=1 from rfl]
noncomputable def decode (y : WorkSix R) : Fin 6→R :=
  let p := cubDecode y
  ![p.c0.re,p.c1.re,p.c2.re,p.c0.im,p.c1.im,p.c2.im]
lemma enc_decode (y : WorkSix R) : enc (decode y)=y := by
  unfold enc sixEncode
  have h : toC (pack (decode y)) = cubDecode y := by
    unfold decode toC pack toG
    simp
  rw [h,cubEncode_decode]
noncomputable def encAdd : (Fin 6→R) →+ WorkSix R where
  toFun := enc
  map_zero' := enc_zero
  map_add' := enc_add
lemma enc_sum {ι : Type*} [Fintype ι] (v : ι→Fin 6→R) :
    enc (∑ i,v i)=∑ i,enc (v i) := map_sum encAdd _ _
noncomputable def scalar (s : R) : WorkSix R := enc (s • AtlasSix.one6)
lemma enc_smul (s : R) (x : Fin 6→R) : enc (s • x)=scalar s*enc x := by
  unfold scalar
  rw [←enc_mul]
  have h : AtlasSix.mul (s • AtlasSix.one6) x=s • x := by
    rw [AtlasSix.mat_commute,AtlasSix.mul_smul_right,AtlasSix.mat_commute,AtlasSix.mul_one_actual]
  rw [h]
lemma scalar_add (s t : R) : scalar (s+t)=scalar s+scalar t := by
  unfold scalar
  rw [add_smul,enc_add]
lemma scalar_mul (s t : R) : scalar (s*t)=scalar s*scalar t := by
  unfold scalar
  rw [mul_smul,enc_smul]; rfl
lemma scalar_zero : scalar (0:R)=0 := by simp [scalar,enc_zero]
lemma scalar_one : scalar (1:R)=1 := by simp [scalar,enc_one]
noncomputable def scalarHom : R→+*WorkSix R where
  toFun := scalar
  map_zero' := scalar_zero
  map_one' := scalar_one
  map_add' := scalar_add
  map_mul' := scalar_mul
#print axioms enc_mul
#print axioms enc_inj
#print axioms enc_decode
#print axioms enc_sum
#print axioms scalarHom
end AtlasSixBridge
namespace AtlasSixBridge
open AtlasRaw137 D6Tag1DnormActual
def rawT (raw : Fin 137→Int) (i : Nat) : ℚ := if h:i<4 then readBlock raw ⟨i,h⟩ 0 else 0
def rawN (raw : Fin 137→Int) (i : Nat) : ℚ := if h:i<4 then readBlock raw ⟨i,h⟩ 1 else 0
lemma raw_tau_mask (raw : Fin 137→Int) (i : Fin 16) :
    rawTau raw i=maskPrefix (rawT raw) 4 i.val := by
  fin_cases i <;> rfl
lemma scalar_mask {R : Type*} [CommRing R] [Nontrivial R] (t : Nat→R) (k m : Nat) :
    maskPrefix (fun i=>scalar (t i)) k m=scalar (maskPrefix t k m) := by
  induction k with
  | zero => simp [maskPrefix,scalar_one]
  | succ k ih =>
    rw [prefix_next,prefix_next,ih]
    by_cases h:m.testBit k=true <;> simp [h,scalar_mul]
lemma encode_dev {R : Type*} [CommRing R] [Nontrivial R] (U : Fin 16→Fin 6→R) (tau : Fin 16→R) :
    enc (AtlasSix.dev U tau)=∑ i, enc (U i)*scalar (tau i) := by
  have he : AtlasSix.dev U tau=∑ i, tau i • U i := by
    funext k
    simp [AtlasSix.dev,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he,enc_sum]
  simp_rw [enc_smul,mul_comm]
noncomputable def normInputs (raw : Fin 137→Int) : (Nat→WorkSix ℚ) × (Nat→WorkSix ℚ) × (Nat→WorkSix ℚ) :=
  let r := (exactStart raw).r
  (fun i=>scalar (rawT raw i),fun i=>scalar ((rawT raw i)^2+r*rawN raw i),fun i=>scalar (rawN raw i))
lemma actual_dev_encoded (raw : Fin 137→Int) :
    devAt (normInputs raw).1 4 (fun i=>enc ((exactStart raw).U i)) =
      enc (AtlasSix.dev (exactStart raw).U (exactStart raw).tau) := by
  rw [encode_dev]
  unfold devAt
  apply Finset.sum_congr rfl
  intro i hi
  change enc ((exactStart raw).U i)*maskPrefix (fun j=>scalar (rawT raw j)) 4 i.val =
    enc ((exactStart raw).U i)*scalar (rawTau raw i)
  rw [scalar_mask,raw_tau_mask]
noncomputable def actualNO (raw : Fin 137→Int) : WorkSix ℚ × WorkSix ℚ :=
  let s:=exactStart raw
  let f:=normInputs raw
  actualDnormNO f.1 f.2.1 f.2.2 (enc (AtlasSix.barOf s.x)) 4 (fun i=>enc (s.U i)) (enc s.H0)
lemma actual_no_encoded (raw : Fin 137→Int) :
    (actualNO raw).1=enc (exactStart raw).x*(actualNO raw).2 := by
  let s := exactStart raw
  let f := normInputs raw
  have hδ : ∀ i, f.2.1 i=(f.1 i)^2+scalar s.r*f.2.2 i := by
    intro i
    change scalar ((rawT raw i)^2+(exactStart raw).r*rawN raw i)=
      scalar (rawT raw i)^2+scalar s.r*scalar (rawN raw i)
    change scalarHom (((rawT raw i)^2+(exactStart raw).r*rawN raw i):ℚ)=
      (scalarHom (rawT raw i))^2+scalarHom s.r*scalarHom (rawN raw i)
    simp [s]
  have hx : enc s.x*enc (AtlasSix.barOf s.x)=scalar s.r := by
    rw [←enc_mul,AtlasSix.bar_product,enc_smul,enc_one,mul_one]
    rfl
  have hV : devAt f.1 4 (fun i=>enc (s.U i))=enc s.x*enc s.H0 := by
    rw [actual_dev_encoded,raw_exact_start,enc_mul]
  exact actualDnormNO_invariant f.1 f.2.1 f.2.2 (enc s.x) (enc (AtlasSix.barOf s.x)) (scalar s.r) hδ hx 4 _ _ hV
noncomputable def actualN (raw : Fin 137→Int) : Fin 6→ℚ := decode (actualNO raw).1
noncomputable def actualOut (raw : Fin 137→Int) : Fin 6→ℚ := decode (actualNO raw).2
lemma actual_n_eq_x_out (raw : Fin 137→Int) :
    actualN raw=AtlasSix.mul (exactStart raw).x (actualOut raw) := by
  apply enc_inj
  rw [enc_mul,actualN,actualOut,enc_decode,enc_decode,actual_no_encoded]
#print axioms raw_tau_mask
#print axioms actual_dev_encoded
#print axioms actual_n_eq_x_out
end AtlasSixBridge
