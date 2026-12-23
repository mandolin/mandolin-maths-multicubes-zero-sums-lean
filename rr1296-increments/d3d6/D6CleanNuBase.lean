import D6CleanQBase
import D6AtlasWCore
namespace AtlasD6NuRead
open AtlasEmbed AtlasMaskTensor AtlasRaw137 AtlasIntegralBasis D6Tag1DnormActual D6ActualJbase AtlasSixBridge
lemma mulAt_zero (d:Nat→W)(C X:Fin 16→W):
 mulAt d 4 C X 0=∑ i:Fin 16,C i*X i*maskPrefix d 4 i.val := by
 unfold mulAt mulK
 apply Finset.sum_congr rfl
 intro i _
 have he (j:Fin 16):(xorMask 4 i j=0) ↔ i=j := by
   revert i j
   decide +kernel
 simp_rw [he]
 rw [Finset.sum_eq_single i]
 · have h : i.val &&& i.val=i.val := Nat.and_self _
   simp [h]
 · intro j _ hj; simp [Ne.symm hj]
 · simp
lemma actualDs_prefix (raw:Fin 137→Int)(i:Fin 16):
   srcDs raw (exactStart raw).r i=maskPrefix (fun j=>(rawT raw j)^2+(exactStart raw).r*rawN raw j) 4 i.val := by
 fin_cases i <;> rfl

noncomputable def actualNu (v:Fin 137→Int)(C X:Fin 16→W):ℚ :=
 ∑ i:Fin 16,srcDs (embed v) (exactStart (embed v)).r i*decode (C i*X i) 0

lemma nu_read (v:Fin 137→Int)(C X:Fin 16→W):
 actualNu v C X=decode (mulAt (normInputs (embed v)).2.1 4 C X 0) 0 := by
 let s:Fin 16→Fin 6→ℚ := fun i=>srcDs (embed v) (exactStart (embed v)).r i • decode (C i*X i)
 have hs:enc (∑ i:Fin 16,s i)=mulAt (normInputs (embed v)).2.1 4 C X 0 := by
    rw [enc_sum,mulAt_zero]
    apply Finset.sum_congr rfl; intro i _
    unfold s
    rw [enc_smul,enc_decode,mul_comm]
    change C i*X i*scalar (srcDs (embed v) (exactStart (embed v)).r i)=_
    rw [actualDs_prefix]
    change _=C i*X i*maskPrefix (fun j=>scalar ((rawT (embed v) j)^2+(exactStart (embed v)).r*rawN (embed v) j)) 4 i.val
    rw [scalar_mask]
 rw [←hs]
 have he:decode (enc (∑ i:Fin 16,s i))=∑ i:Fin 16,s i := by apply enc_inj; rw [enc_decode]
 rw [he]
 simp [actualNu,s,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
#print axioms nu_read
end AtlasD6NuRead

namespace AtlasD6NuTower
open AtlasD6TowerRecursion AtlasD6CubicFirst D6Tag1DnormActual D6ActualJbase
variable {S B:Type*}[CommRing S][CommRing B]
theorem zero_read_four (d:Nat→S)(f:S→+*B)(X:Fin 16→S):
 ((((packFour d f).read X).re).re).re.re = f (X 0) := by rfl
noncomputable def readL_four (d:Nat→S)(f:S→+*B)(U:Fin 16→S) := by
 let h0:=baseTape d f
 let h1:=extendTape h0
 let h2:=extendTape h1
 let h3:=extendTape h2
 let U3:=normW d 3 (lower 3 U) (upper 3 U)
 let U2:=normW d 2 (lower 2 U3) (upper 2 U3)
 let U1:=normW d 1 (lower 1 U2) (upper 1 U2)
 let U0:=normW d 0 (lower 0 U1) (upper 0 U1)
 exact (extend_adj h3 U).trans (congrArg (qAdj ((extendTape h3).read U)) ((extend_adj h2 U3).trans
   (congrArg (qAdj (h3.read U3)) ((extend_adj h1 U2).trans
    (congrArg (qAdj (h2.read U2)) (extend_adj h0 U1))))))
#print axioms zero_read_four
#print axioms readL_four
end AtlasD6NuTower

namespace AtlasD6NuBottom
open D6ActualJbase AtlasD6CubicFirst AtlasD6BaseNorm AtlasD6QBase AtlasSixBridge AtlasJbaseFinal
def cAdj (x:Cub ℚ):Cub ℚ:=⟨cAdj0 x,cAdj1 x,cAdj2 x⟩
lemma real_bar (x:Fin 6→ℚ):
 realCub (AtlasSix.barOf x)=cmul (cAdj (asCub (nm x))) (realCub x) := by
 have extc (u v:Cub ℚ)(e0:u.c0=v.c0)(e1:u.c1=v.c1)(e2:u.c2=v.c2):u=v:=by cases u;cases v;congr
 apply extc <;> simp [realCub,AtlasSix.barOf,AtlasSix.bar,AtlasSix.w0,AtlasSix.wi,AtlasSix.cof0,AtlasSix.cof1,AtlasSix.cof2,AtlasSix.cofi0,AtlasSix.cofi1,AtlasSix.cofi2,cmul,cAdj,cAdj0,cAdj1,cAdj2,asCub,nm,cub,re3,im3,Pi.add_apply] <;> ring
lemma imag_bar (x:Fin 6→ℚ):
 imagCub (AtlasSix.barOf x)=
 let y:=cmul (cAdj (asCub (nm x))) (imagCub x)
 ⟨-y.c0,-y.c1,-y.c2⟩ := by
 have extc (u v:Cub ℚ)(e0:u.c0=v.c0)(e1:u.c1=v.c1)(e2:u.c2=v.c2):u=v:=by cases u;cases v;congr
 apply extc <;> simp [imagCub,AtlasSix.barOf,AtlasSix.bar,AtlasSix.w0,AtlasSix.wi,AtlasSix.cof0,AtlasSix.cof1,AtlasSix.cof2,AtlasSix.cofi0,AtlasSix.cofi1,AtlasSix.cofi2,cmul,cAdj,cAdj0,cAdj1,cAdj2,asCub,nm,cub,re3,im3,Pi.add_apply] <;> ring
lemma encode_neg (x:Cub ℚ): cubEncode ⟨-x.c0,-x.c1,-x.c2⟩ = -cubEncode x := by simp [cubEncode_formula];ring
theorem base_bar (x:Fin 6→ℚ):
 fBase (enc (AtlasSix.barOf x)) =
 qAdj (fBase (enc x)) (cubEncode (cAdj (cubDecode (normU (fBase (enc x)))))) := by
 rw [decode_nm,fBase_enc,fBase_enc,real_bar,imag_bar,encode_neg,cubEncode_mul,cubEncode_mul]
 apply QuadraticAlgebra.ext <;> simp [qAdj] <;> ring
#print axioms real_bar
#print axioms imag_bar
#print axioms base_bar
end AtlasD6NuBottom
