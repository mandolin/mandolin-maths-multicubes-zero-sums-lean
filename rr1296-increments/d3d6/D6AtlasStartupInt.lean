import D6AtlasSpectralInt
import D6AtlasDyadic
import D6AtlasJacobiIntegral
import D6AtlasMaskInt
open AtlasRaw137 AtlasIntegralBasis Matrix
namespace AtlasEmbed
def newX (v : Fin 137→Int) : Fin 6→Int := fun i=>v (xIdx i)
def newPhi (v : Fin 137→Int) : Fin 6→Int := fun i=>v (phiIdx i)
def newA (v : Fin 137→Int) : Fin 16→Fin 6→Int := fun j i=>v (aIdx j i)
def tInput (v : Fin 137→Int) : Fin 4→Int := fun j=>v (blockIdx j 0)
def blockInt (v : Fin 137→Int) (j : Fin 4) (i : Fin 7) : Int :=
  if i=0 then 2*v (blockIdx j i)-1 else if i=1 then 4*v (blockIdx j i) else v (blockIdx j i)
def embed (v : Fin 137→Int) (i : Fin 137) : Int :=
  if h:i.val<6 then 6*k2 (newX v) ⟨i.val,h⟩
  else if h:i.val<12 then phiOld (newPhi v) ⟨i.val-6,by omega⟩
  else if h:i.val<40 then blockInt v ⟨(i.val-12)/7,by omega⟩ ⟨(i.val-12)%7,by omega⟩
  else if h:i.val<136 then AtlasDyadic.rawEmbeddedA (newA v) ⟨(i.val-40)/6,by omega⟩ ⟨(i.val-40)%6,by omega⟩
  else v 136 * (AtlasRaw137.DL:Int)
lemma embed_X (v : Fin 137→Int) : readX (embed v)=old (fun i=>(newX v i:ℚ)) := by
  funext i
  have h : embed v (xIdx i)=6*k2 (newX v) i := by simp [embed,xIdx,i.isLt]
  rw [readX,h]
  simp only [Int.cast_mul,Int.cast_ofNat,old]
  have hc := AtlasDyadic.k2_cast (newX v) i
  change (k2 (R:=Int) (newX v) i:ℚ)=k2 (fun a=>(newX v a:ℚ)) i at hc
  rw [hc]
  ring
lemma embed_phi (v : Fin 137→Int) : readPhi (embed v)=phiOld (fun i=>(newPhi v i:ℚ)) := by
  funext i
  have h : embed v (phiIdx i)=phiOld (newPhi v) i := by
    simp [embed,phiIdx,show ¬6+i.val<6 by omega,show 6+i.val<12 by omega]
  rw [readPhi,h]
  fin_cases i <;> simp [phiOld]
lemma embed_block (v : Fin 137→Int) (j : Fin 4) (i : Fin 7) :
    readBlock (embed v) j i=(blockInt v j i:ℚ) := by
  unfold readBlock
  congr 1
  have h1 : ¬12+7*j.val+i.val<6 := by omega
  have h2 : ¬12+7*j.val+i.val<12 := by omega
  have h3 : 12+7*j.val+i.val<40 := by omega
  have h4 : (12+7*j.val+i.val-12)/7=j.val := by omega
  have h5 : (12+7*j.val+i.val-12)%7=i.val := by omega
  simp [embed,blockIdx,h1,h2,h3,h4,h5]
lemma embed_A (v : Fin 137→Int) :
    readA (embed v)=AtlasDyadic.readEmbeddedA (newA v) := by
  funext j i
  have h : embed v (aIdx j i)=AtlasDyadic.rawEmbeddedA (newA v) j i := by
    have h1 : ¬40+6*j.val+i.val<6 := by omega
    have h2 : ¬40+6*j.val+i.val<12 := by omega
    have h3 : ¬40+6*j.val+i.val<40 := by omega
    have h4 : 40+6*j.val+i.val<136 := by omega
    have h5 : (40+6*j.val+i.val-40)/6=j.val := by omega
    have h6 : (40+6*j.val+i.val-40)%6=i.val := by omega
    simp [embed,aIdx,h1,h2,h3,h4,h5,h6]
  rw [readA,h]
  rfl
lemma embed_ell (v : Fin 137→Int) : readEll (embed v)=v 136 := by
  unfold readEll
  simp [embed,ellIdx,AtlasRaw137.DL,AtlasRaw137.DA]
lemma embed_tau (v : Fin 137→Int) (m : Fin 16) :
    rawTau (embed v) m=AtlasDyadic.tau (fun j=>(tInput v j:ℚ)) m := by
  have hblock (j : Fin 4) : readBlock (embed v) j 0=2*(tInput v j:ℚ)-1 := by
    rw [embed_block]
    simp [blockInt,tInput]
  fin_cases m <;>
    simp [rawTau,products,List.ofFn_succ,hblock,AtlasDyadic.tau,Fin.prod_univ_succ,Nat.testBit] <;> ring
lemma embed_dev (v : Fin 137→Int) :
    AtlasSix.dev (readA (embed v)) (rawTau (embed v)) =
      old (fun i=>((∑ j : Fin 16, AtlasDyadic.actInt (tInput v) j*newA v j i : Int):ℚ)) := by
  have ht : rawTau (embed v)=AtlasDyadic.tau (fun j=>(tInput v j:ℚ)) := funext (embed_tau v)
  rw [embed_A,ht]
  exact AtlasDyadic.actualA_integral (newA v) (tInput v)
end AtlasEmbed
namespace AtlasEmbed
def rInt (v : Fin 137→Int) : Int := (newMat (newX v)).det
def barInt (v : Fin 137→Int) : Fin 6→Int := (newMat (newX v)).adjugate *ᵥ AtlasSix.one6
def gammaInt (v : Fin 137→Int) : Int := AtlasSix.dot6 (newPhi v) (barInt v)
lemma r_exact (v : Fin 137→Int) : (exactStart (embed v)).r=(rInt v:ℚ) := by
  change AtlasSix.rOf (readX (embed v))=_
  rw [embed_X]
  exact r_integral (newX v)
lemma bar_exact (v : Fin 137→Int) :
    AtlasSix.barOf (readX (embed v))=old (fun i=>(barInt v i:ℚ)) := by
  rw [embed_X]
  exact bar_integral (newX v)
lemma gamma_exact (v : Fin 137→Int) : (exactStart (embed v)).gamma=(gammaInt v:ℚ) := by
  change AtlasSix.dot6 (readPhi (embed v)) (AtlasSix.barOf (readX (embed v)))=_
  rw [embed_phi,bar_exact]
  exact dual_dot_integral (newPhi v) (barInt v)
def cFactorInt (v : Fin 137→Int) (j : Fin 4) : Int :=
  let r:=rInt v
  let t:=blockInt v j 0
  let n:=blockInt v j 1
  let P:=blockInt v j 2
  let Y:=blockInt v j 3
  let Z:=blockInt v j 4
  let L:=blockInt v j 5
  let N:=blockInt v j 6
  let k : Int := if j=3 then 4 else 16
  3*r^2*(t^2+r*n)*(L*P^2+k*N*Z^2)-Y^2*N
lemma cFactor_exact (v : Fin 137→Int) (j : Fin 4) :
    (actualFact (embed v) (rInt v:ℚ) j).1=(cFactorInt v j:ℚ) := by
  unfold actualFact cFactorInt
  simp only [embed_block,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat]
  split_ifs <;> norm_num
lemma spectralE1 (r : ℚ) (c b a : Fin 4→ℚ) :
    AtlasSpectral.actualE r c b a 1=c 0*c 1*c 2*c 3 := by
  have h := AtlasSpectral.ep1 r c b a
  change (AtlasSpectral.newton r (AtlasSpectral.tr4 r c b a) 1).2=0 at h
  unfold AtlasSpectral.actualE AtlasSpectral.tot
  rw [AtlasSpectral.newton_lo r (c 0*c 1*c 2*c 3) _ (AtlasSpectral.tr4_lo r c b a),h]
  simp
def e1Int (v : Fin 137→Int) : Int := cFactorInt v 0*cFactorInt v 1*cFactorInt v 2*cFactorInt v 3
lemma e1_exact (v : Fin 137→Int) :
    srcE (embed v) (exactStart (embed v)).r 1=(e1Int v:ℚ) := by
  rw [r_exact]
  unfold srcE
  change AtlasSpectral.actualE (rInt v:ℚ) (fun k=>(actualFact (embed v) (rInt v:ℚ) k).1) (fun k=>(actualFact (embed v) (rInt v:ℚ) k).2.1) (fun k=>(actualFact (embed v) (rInt v:ℚ) k).2.2) 1 = _
  rw [spectralE1]
  simp [cFactor_exact,e1Int]
def devInt (v : Fin 137→Int) : Fin 6→Int := fun i=>∑ j : Fin 16, AtlasDyadic.actInt (tInput v) j*newA v j i
def zInt (v : Fin 137→Int) : Fin 6→Int := AtlasSix.one6+e1Int v • devInt v
lemma z_exact (v : Fin 137→Int) : (exactStart (embed v)).z=old (fun i=>(zInt v i:ℚ)) := by
  change AtlasSix.mkZ (readA (embed v)) (rawTau (embed v))
    (srcE (embed v) (exactStart (embed v)).r 1)=_
  rw [e1_exact]
  unfold AtlasSix.mkZ
  rw [embed_dev]
  change AtlasSix.one6+(e1Int v:ℚ) • old (fun i=>(devInt v i:ℚ))=_
  have hz : (fun i=>(zInt v i:ℚ))=AtlasSix.one6+(e1Int v:ℚ) • (fun i=>(devInt v i:ℚ)) := by
    funext i
    simp [zInt,AtlasSix.one6,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fin_cases i <;> simp
  rw [hz]
  have h := AtlasDyadic.oldAdd.map_add (AtlasSix.one6:Fin 6→ℚ)
    ((e1Int v:ℚ) • (fun i=>(devInt v i:ℚ)))
  change old (AtlasSix.one6+(e1Int v:ℚ) • (fun i=>(devInt v i:ℚ)))=
    old AtlasSix.one6+old ((e1Int v:ℚ) • (fun i=>(devInt v i:ℚ))) at h
  rw [h]
  have ho : old (AtlasSix.one6:Fin 6→ℚ)=AtlasSix.one6 := by
    funext i
    fin_cases i <;> simp [old,k2,AtlasSix.one6]
  rw [ho]
  exact congrArg (fun y=>AtlasSix.one6+y) (AtlasDyadic.old_scale (e1Int v:ℚ) (fun i=>(devInt v i:ℚ))).symm
def rhoInt (v : Fin 137→Int) : Int := AtlasSix.dot6 (newPhi v) (newMul (barInt v) (zInt v))
lemma rho_exact (v : Fin 137→Int) :
    AtlasSix.rhoOf (readX (embed v)) (readPhi (embed v)) (exactStart (embed v)).z=(rhoInt v:ℚ) := by
  unfold AtlasSix.rhoOf
  rw [embed_phi,bar_exact,z_exact,lattice_closed]
  exact dual_dot_integral (newPhi v) (newMul (barInt v) (zInt v))
def cInt (v : Fin 137→Int) : Int := gammaInt v-rhoInt v+rInt v*v 136
lemma c_exact (v : Fin 137→Int) : (exactStart (embed v)).c=(cInt v:ℚ) := by
  change (exactStart (embed v)).gamma -
    AtlasSix.rhoOf (readX (embed v)) (readPhi (embed v)) (exactStart (embed v)).z+
      (exactStart (embed v)).r*readEll (embed v)=_
  rw [gamma_exact,rho_exact,r_exact,embed_ell]
  simp [cInt]
def jInt (v : Fin 137→Int) : Fin 6→Int :=
    AtlasJacobiTransport.J (newMat (newX v)) (newPhi v) (zInt v)
lemma j_exact (v : Fin 137→Int) :
    AtlasSix.actualJ (readX (embed v)) (readPhi (embed v)) (exactStart (embed v)).z=
       old (fun i=>(jInt v i:ℚ)) := by
  rw [embed_X,embed_phi,z_exact]
  exact jac_integral (newX v) (newPhi v) (zInt v)
end AtlasEmbed

namespace AtlasMaskTensor
open AtlasIntegralBasis
def unitInt : TapeInt := fun k=>if k=0 then AtlasSix.one6 else 0
lemma BN_zero (k:Fin 16):BN 0 k=if k=0 then 1 else 0 := by
  unfold BN
  rw [multiB_phys]
  fin_cases k <;> norm_num [AtlasDyadic.subset,AtlasDyadic.bitCount]
lemma emb_unit : embInt unitInt=AtlasXorPower.unitTape := by
  funext k i
  unfold embInt emb castTape
  rw [Finset.sum_eq_single (0:Fin 16)]
  · simp only [unitInt,if_pos rfl,Pi.smul_apply,smul_eq_mul,BN_zero,AtlasXorPower.unitTape]
    by_cases h:k=0
    · have castOne : (fun i:Fin 6 => ((AtlasSix.one6 (R:=Int) i):ℚ))=(AtlasSix.one6:V) := by
        funext i; fin_cases i <;> simp [AtlasSix.one6]
      have ho : old (AtlasSix.one6:V)=(AtlasSix.one6:V) := by
        funext i; fin_cases i <;> simp [old,k2,AtlasSix.one6]
      simp only [h,if_true,one_mul,castOne,ho]
      rfl
    · simp [h]
  · intro a _ ha
    simp only [unitInt,ha,if_false,Pi.zero_apply,Int.cast_zero]
    have hz : old (fun i:Fin 6=>(0:ℚ))=0 := AtlasDyadic.oldAdd.map_zero
    rw [hz,smul_zero]
  · simp
def powersInt (s:Fin 4→Int)(x:TapeInt):Nat→TapeInt
 | 0=>unitInt
 | n+1=>centerConvInt s (powersInt s x n) x
lemma power_emb (raw:Fin 137→Int)(r:ℚ)(s:Fin 4→Int)(h:∀ j,AtlasRaw137.rawDelta raw r j=4*(s j:ℚ)+1)
   (x:TapeInt)(n:Nat):
  AtlasXorPower.powerTape AtlasSix.mul (AtlasRaw137.srcDs raw r) (embInt x) n=embInt (powersInt s x n) := by
  induction n with
  | zero => exact emb_unit.symm
  | succ n ih => rw [AtlasXorPower.powerTape,powersInt,ih,dmul_embInt raw r s h]
def embLM : Tape →ₗ[ℚ] Tape where
  toFun:=emb
  map_add' x y := by
    funext k
    unfold emb
    change (∑ a, BN a k • old (x a+y a))=_
    have ha (a:Fin 16):old (x a+y a)=old (x a)+old (y a):=map_add AtlasDyadic.oldAdd _ _
    simp_rw [ha,smul_add,Finset.sum_add_distrib]
    rfl
  map_smul' c x := by
    funext k
    change (∑ a, BN a k • old (c • x a))=c • ∑ a,BN a k • old (x a)
    simp_rw [old_smul,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl; intro a _
    rw [mul_comm]
lemma embInt_scale (c:Int)(x:TapeInt):embInt (c•x)=(c:ℚ) • embInt x := by
  unfold embInt
  change embLM (castTape (c•x))=_
  have h:castTape (c•x)=(c:ℚ) • castTape x := by
    funext j i; simp [castTape,Pi.smul_apply,smul_eq_mul,Int.cast_mul]
  rw [h,map_smul]
  rfl
def evInt (e:Fin 82→Int)(c:Int)(p:Fin 82→TapeInt):TapeInt :=
  ∑ j:Fin 82,(e j*c^(81-j.val)) • p j
lemma ev_embInt (e:Fin 82→Int)(c:Int)(p:Fin 82→TapeInt):
  AtlasStartupEval.ev (fun j=>(e j:ℚ)) (c:ℚ) (fun j=>embInt (p j))=embInt (evInt e c p) := by
  have hcast : castTape (evInt e c p)=∑ j:Fin 82,((e j:ℚ)*(c:ℚ)^(81-j.val)) • castTape (p j) := by
    funext k i
    simp [castTape,evInt,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_pow]
  unfold embInt
  change _=embLM (castTape (evInt e c p))
  rw [hcast,map_sum]
  simp only [map_smul]
  funext k i
  simp [AtlasStartupEval.ev,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,embLM]
end AtlasMaskTensor

namespace AtlasEmbed
open AtlasMaskTensor AtlasIntegralBasis
def sigmaInt (v:Fin 137→Int)(j:Fin 4):Int:=tInput v j^2-tInput v j+rInt v*v (blockIdx j 1)
lemma sigma_exact (v:Fin 137→Int)(j:Fin 4):
    rawDelta (embed v) (rInt v:ℚ) j=4*(sigmaInt v j:ℚ)+1 := by
  unfold rawDelta sigmaInt
  rw [embed_block,embed_block]
  simp [blockInt,tInput]
  ring
noncomputable def eArray (v:Fin 137→Int)(j:Fin 82):Int := Classical.choose (srcE_int (embed v) (rInt v) j)
noncomputable def epArray (v:Fin 137→Int)(j:Fin 82):Int := Classical.choose (srcEp_int (embed v) (rInt v) j)
lemma eArray_exact (v:Fin 137→Int)(j:Fin 82): (eArray v j:ℚ)=srcE (embed v) (rInt v:ℚ) j := Classical.choose_spec (srcE_int _ _ _)
lemma epArray_exact (v:Fin 137→Int)(j:Fin 82): (epArray v j:ℚ)=srcEp (embed v) (rInt v:ℚ) j := Classical.choose_spec (srcEp_int _ _ _)
def intPowers (v:Fin 137→Int)(j:Fin 82):TapeInt :=
  powersInt (sigmaInt v) (gammaInt v • newA v) j.val
noncomputable def UInteger (v:Fin 137→Int):TapeInt := evInt (eArray v) (cInt v) (intPowers v)
noncomputable def UtInteger (v:Fin 137→Int):TapeInt := evInt (epArray v) (cInt v) (intPowers v)
lemma U_exact (v:Fin 137→Int):(exactStart (embed v)).U=embInt (UInteger v) := by
  change AtlasStartupEval.ev (srcE (embed v) (exactStart (embed v)).r) (exactStart (embed v)).c
    (fun i=>AtlasXorPower.powerTape AtlasSix.mul (srcDs (embed v) (exactStart (embed v)).r)
      ((exactStart (embed v)).gamma • readA (embed v)) i.val)=_
  rw [r_exact,c_exact,gamma_exact,embed_A,←emb_A_int,←embInt_scale]
  simp_rw [power_emb (embed v) (rInt v:ℚ) (sigmaInt v) (sigma_exact v)]
  rw [show srcE (embed v) (rInt v:ℚ)=fun j=>(eArray v j:ℚ) by funext j; exact (eArray_exact v j).symm]
  exact ev_embInt _ _ _
lemma Ut_exact (v:Fin 137→Int):(exactStart (embed v)).Ut=embInt (UtInteger v) := by
  change AtlasStartupEval.ev (srcEp (embed v) (exactStart (embed v)).r) (exactStart (embed v)).c
    (fun i=>AtlasXorPower.powerTape AtlasSix.mul (srcDs (embed v) (exactStart (embed v)).r)
      ((exactStart (embed v)).gamma • readA (embed v)) i.val)=_
  rw [r_exact,c_exact,gamma_exact,embed_A,←emb_A_int,←embInt_scale]
  simp_rw [power_emb (embed v) (rInt v:ℚ) (sigmaInt v) (sigma_exact v)]
  rw [show srcEp (embed v) (rInt v:ℚ)=fun j=>(epArray v j:ℚ) by funext j; exact (epArray_exact v j).symm]
  exact ev_embInt _ _ _
def devTapInt (t:Fin 4→Int)(a:TapeInt):Fin 6→Int := fun i=>∑ j:Fin 16,AtlasDyadic.actInt t j*a j i
lemma dev_tap_exact (v:Fin 137→Int)(a:TapeInt):
  AtlasSix.dev (embInt a) (rawTau (embed v))=old (fun i=>(devTapInt (tInput v) a i:ℚ)) := by
  rw [emb_A_int,show rawTau (embed v)=AtlasDyadic.tau (fun j=>(tInput v j:ℚ)) from funext (embed_tau v)]
  exact AtlasDyadic.actualA_integral a (tInput v)
noncomputable def HInteger (v:Fin 137→Int):Fin 6→Int :=
  cInt v^80 • (jInt v+v 136 • barInt v)+newMul (barInt v) (devTapInt (tInput v) (UtInteger v))
lemma H_exact (v:Fin 137→Int):(exactStart (embed v)).H0=old (fun i=>(HInteger v i:ℚ)) := by
  change AtlasSix.mkH0 (readX (embed v)) (readPhi (embed v)) (exactStart (embed v)).z
    (readEll (embed v)) (exactStart (embed v)).c (exactStart (embed v)).Ut (rawTau (embed v))=_
  unfold AtlasSix.mkH0
  rw [j_exact,bar_exact,embed_ell,c_exact,Ut_exact,dev_tap_exact,lattice_closed]
  unfold HInteger
  have hc : (fun i:Fin 6=>(((cInt v^80 • (jInt v+v 136 • barInt v)+newMul (barInt v) (devTapInt (tInput v) (UtInteger v)) : Fin 6→Int) i):ℚ)) =
    (cInt v:ℚ)^80 • ((fun i=>(jInt v i:ℚ))+(v 136:ℚ) • (fun i=>(barInt v i:ℚ)))+(fun i=>((newMul (R:=Int) (barInt v) (devTapInt (tInput v) (UtInteger v)) i:Int):ℚ)) := by
    funext i; simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_pow]
  rw [hc]
  change _=AtlasDyadic.oldAdd _
  rw [map_add,show AtlasDyadic.oldAdd ((cInt v:ℚ)^80 • ((fun i=>(jInt v i:ℚ))+(v 136:ℚ) • (fun i=>(barInt v i:ℚ))))=
    (cInt v:ℚ)^80 • AtlasDyadic.oldAdd ((fun i=>(jInt v i:ℚ))+(v 136:ℚ) • (fun i=>(barInt v i:ℚ))) from old_smul _ _]
  rw [map_add,show AtlasDyadic.oldAdd ((v 136:ℚ) • (fun i=>(barInt v i:ℚ)))=(v 136:ℚ) • AtlasDyadic.oldAdd (fun i=>(barInt v i:ℚ)) from old_smul _ _]
  rfl
#print axioms sigma_exact
#print axioms U_exact
#print axioms Ut_exact
#print axioms H_exact
end AtlasEmbed
