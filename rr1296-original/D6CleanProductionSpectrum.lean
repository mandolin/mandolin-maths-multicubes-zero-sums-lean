import D6AtlasRawStartIntegrated
import CleanD6Tag1SpectralSameHomogeneous
import D6AtlasMaskInt
import D6AtlasWCore
import D6AtlasStartupInt
namespace AtlasD6PhysicalRead
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Tensor
variable {R:Type*} [CommRing R]
def pack6 (x:Fin 6→R):Six R := ⟨x 0,x 1,x 2,x 3,x 4,x 5⟩
lemma pack6_mul (x y:Fin 6→R):
 pack6 (AtlasSix.mul x y)=oldMul (pack6 x) (pack6 y) := by
 apply Six.ext' <;> simp [pack6,AtlasSix.mul,oldMul,cub] <;> ring
lemma pack6_scale (r:R)(x:Fin 6→R):pack6 (r•x)=(pack6 x).scale r := rfl
lemma pack6_zero:pack6 (0:Fin 6→R)=Six.zero:=rfl
lemma pack6_one:pack6 (AtlasSix.one6:Fin 6→R)=⟨1,0,0,0,0,0⟩:=rfl
lemma pack6_sum {ι:Type*}[Fintype ι](x:ι→Fin 6→R):
 pack6 (∑ i,x i)=Six.sum (fun i=>pack6 (x i)) := by
 apply Six.ext' <;> simp [pack6,Six.sum,Finset.sum_apply]
lemma pack6_mulTape (d:Nat→R)(X Y:Fin 16→Fin 6→R)(m:Fin 16):
 pack6 (AtlasXorPower.dmul AtlasSix.mul d X Y m)=
 sixTensorMul (fun i=>d i.val) (fun i=>pack6 (X i)) (fun i=>pack6 (Y i)) m := by
 have H:AtlasXorPower.dmul AtlasSix.mul d X Y m=∑ i:Fin 16,∑ j:Fin 16,
   if xorAt i j=m then d (andAt i j).val • AtlasSix.mul (X i) (Y j) else 0 := by
   funext k
   simp only [AtlasXorPower.dmul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   apply Finset.sum_congr rfl; intro i _
   apply Finset.sum_congr rfl; intro j _
   rw [andAt_val]
   have he:xorAt i j=m ↔ i.val^^^j.val=m.val := by rw [Fin.ext_iff,xorAt_val,Nat.xor_eq]
   by_cases h:xorAt i j=m
   · simp [h,he.mp h,Pi.smul_apply,smul_eq_mul]
   · have hn: ¬i.val^^^j.val=m.val := fun h' => h (he.mpr h')
     simp [h,hn]
 rw [H]
 let f:Fin 16×Fin 16→Fin 6→R := fun ij=>if xorAt ij.1 ij.2=m then d (andAt ij.1 ij.2).val • AtlasSix.mul (X ij.1) (Y ij.2) else 0
 change pack6 (∑ i:Fin 16,∑ j:Fin 16,f (i,j))=_
 rw [←Fintype.sum_prod_type f,pack6_sum]
 unfold sixTensorMul
 congr 1
 funext ij
 unfold f
 split_ifs <;> simp [pack6_scale,pack6_mul,pack6_zero]
lemma pack6_powerTape (d:Nat→R)(X:Fin 16→Fin 6→R)(n:Nat)(m:Fin 16):
 pack6 (AtlasXorPower.powerTape AtlasSix.mul d X n m)=sixTensorKp (fun i=>d i.val) (fun i=>pack6 (X i)) n m := by
 induction n generalizing m with
 | zero=>
   simp only [AtlasXorPower.powerTape,sixTensorKp,AtlasXorPower.unitTape]
   split_ifs <;> rfl
 | succ n ih=>
   rw [AtlasXorPower.powerTape,pack6_mulTape,sixTensorKp]
   congr 1
   funext j
   exact ih j
#print axioms pack6_mulTape
#print axioms pack6_powerTape
theorem atlasMask_old_exact (raw:Fin 137→ℤ)(r:ℚ)(m:Fin 16):
 AtlasRaw137.rawDs raw r m=prodAt (AtlasRaw137.rawDelta raw r) m := by
 rw [AtlasMaskTensor.rawDs_phys]
 simp [AtlasDyadic.bits,prodAt,Finset.prod_filter]
theorem atlasMask_source_exact (raw:Fin 137→ℤ)(r:ℚ)(m:Fin 16):
 AtlasRaw137.srcDs raw r m.val=prodAt (AtlasRaw137.rawDelta raw r) m := by
 simp only [AtlasRaw137.srcDs,m.isLt,dif_pos]
 exact atlasMask_old_exact raw r m

noncomputable def weightedTape (ds:Nat→ℚ)(x:Fin 16→Fin 6→ℚ)(c:ℚ)(d:Nat)(co:Fin (d+1)→ℚ)(m:Fin 16):Fin 6→ℚ :=
 ∑ i:Fin (d+1), (co i*c^(d-i.val)) • AtlasXorPower.powerTape AtlasSix.mul ds x i.val m
lemma packed_weightedTape (raw:Fin 137→ℤ)(r c:ℚ)(x:Fin 16→Fin 6→ℚ)(d:Nat)(co:Fin (d+1)→ℚ)(m:Fin 16):
 pack6 (weightedTape (AtlasRaw137.srcDs raw r) x c d co m)=
 D6ActualJbase.evWithPhysicalPower (AtlasRaw137.rawDelta raw r) (fun i=>pack6 (x i)) c d co m := by
 unfold weightedTape D6ActualJbase.evWithPhysicalPower
 rw [pack6_sum]
 simp_rw [pack6_scale,pack6_powerTape,atlasMask_source_exact]
#print axioms packed_weightedTape

end AtlasD6PhysicalRead

namespace AtlasCofSpectral
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum AtlasEmbed AtlasRaw137
def blockOf (raw:Fin 137→ℤ)(j:Fin 4):Block ℤ :=
 ⟨raw (blockIdx j 0),raw (blockIdx j 1),raw (blockIdx j 2),raw (blockIdx j 3),
 raw (blockIdx j 4),raw (blockIdx j 5),raw (blockIdx j 6)⟩
def blockCast (v:Block ℤ):Block ℚ:=⟨v.t,v.n,v.P,v.Y,v.Z,v.L,v.N⟩
lemma valFactor_cast (r k:ℤ)(v:Block ℤ):
 valFactor (r:ℚ) k (blockCast v)=fcast (valFactor r k v) := by
 cases v
 simp [valFactor,blockCast,fcast,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow]
def srcW (raw:Fin 137→ℤ)(r:ℚ)(k:Fin 5)(t:Fin 81):ℚ :=
 physicalW r (fun j=>valFactor r (factorK j) (blockCast (blockOf raw j))) k t
lemma srcW_int (raw:Fin 137→ℤ)(r:ℤ)(k:Fin 5)(t:Fin 81):
 ∃ z:ℤ,(z:ℚ)=srcW raw (r:ℚ) k t := by
 unfold srcW
 simp_rw [valFactor_cast]
 exact physicalW_int r _ k t
lemma fact_cast_exact (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4):
  let f:=valFactor r (factorK j) (blockCast (blockOf raw j))
  (f.c,f.B,f.a)=AtlasRaw137.actualFact raw r j := by
  simp [valFactor,blockCast,blockOf,AtlasRaw137.actualFact,AtlasRaw137.readBlock,factorK]
  split_ifs <;> simp_all [Fin.ext_iff]
#print axioms srcW_int
#print axioms fact_cast_exact
def rawF (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4):Fact ℚ :=
 valFactor r (factorK j) (blockCast (blockOf raw j))
lemma srcE_old_exact (raw:Fin 137→ℤ)(r:ℚ)(n:Fin 82):
 srcE raw r n=tot r (newtonReg r (trace4 r (rawF raw r)) n.val) := by
 rw [spectral_actual_same]
 unfold srcE
 have h (j:Fin 4):((rawF raw r j).c,(rawF raw r j).B,(rawF raw r j).a)=AtlasRaw137.actualFact raw r j := fact_cast_exact raw r j
 have hc (j:Fin 4): (rawF raw r j).c=(AtlasRaw137.actualFact raw r j).1:=congrArg Prod.fst (h j)
 have hb (j:Fin 4): (rawF raw r j).B=(AtlasRaw137.actualFact raw r j).2.1:=congrArg (fun x=>x.2.1) (h j)
 have ha (j:Fin 4): (rawF raw r j).a=(AtlasRaw137.actualFact raw r j).2.2:=congrArg (fun x=>x.2.2) (h j)
 simp_rw [hc,hb,ha]
lemma srcW0_shift (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(n:Fin 81):
 srcW raw r 0 n=D6ActualJbase.physicalExtraShift r (rawF raw r) (D6ActualJbase.shAt j 0) n.val := by
 unfold srcW rawF
 rw [D6ActualJbase.physical_W_as_shift]
 congr 1
 funext k
 have hk: k.val+1≠(0:Fin 5).val:=by omega
 simp [D6ActualJbase.shAt,hk]
lemma srcW1_shift (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(n:Fin 81):
 srcW raw r j.succ n=D6ActualJbase.physicalExtraShift r (rawF raw r) (D6ActualJbase.shAt j 1) n.val := by
 unfold srcW rawF
 rw [D6ActualJbase.physical_W_as_shift]
 congr 1
 funext k
 have hk:(k.val+1=j.succ.val) ↔ k=j:=by simp [Fin.ext_iff]
 simp [D6ActualJbase.shAt,Fin.ext_iff]
#print axioms srcE_old_exact
#print axioms srcW0_shift
#print axioms srcW1_shift
end AtlasCofSpectral

namespace AtlasD6PhysicalSpectrum
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
open D6ActualJbase AtlasD6PhysicalRead AtlasCofSpectral
open Polynomial
lemma physicalE_coeff (raw:Fin 137→ℤ)(r:ℚ)(i:Fin 82):
 (actualSpectralU r (rawF raw r)).coeff i.val = AtlasRaw137.srcE raw r i := by
 rw [srcE_old_exact,actualSpectralU,tapePoly_coeff,truncated,if_pos (by omega)]
lemma physicalW0_coeff (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 81):
 (actualSpectralW r (rawF raw r) j 0).coeff i.val = srcW raw r 0 i := by
 rw [srcW0_shift raw r j,actualSpectralW,tapePoly_coeff,truncated,if_pos (by omega)]
lemma physicalW1_coeff (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 81):
 (actualSpectralW r (rawF raw r) j 1).coeff i.val = srcW raw r j.succ i := by
 rw [srcW1_shift,actualSpectralW,tapePoly_coeff,truncated,if_pos (by omega)]
theorem production_E_transport (raw:Fin 137→ℤ)(r c:ℚ)(x:Fin 16→Fin 6→ℚ):
 let δ := AtlasRaw137.rawDelta raw r
 evalLanes (towerCoeff δ) (towerT δ) (towerU δ) (towerII δ)
 (fun m=>pack6 (weightedTape (AtlasRaw137.srcDs raw r) x c 81 (AtlasRaw137.srcE raw r) m)) =
 physicalEv (towerCoeff δ)
 (evalLanes (towerCoeff δ) (towerT δ) (towerU δ) (towerII δ) (fun m=>pack6 (x m))) (towerCoeff δ c) 81
 (actualSpectralU r (rawF raw r)) := by
 dsimp only
 have eq1 : AtlasRaw137.srcE raw r = fun i:Fin 82=>(actualSpectralU r (rawF raw r)).coeff i.val := funext (fun i=>(physicalE_coeff raw r i).symm)
 rw [eq1]
 simp_rw [packed_weightedTape]
 exact real_tower_ev _ _ _ _ _
theorem production_W_transport (raw:Fin 137→ℤ)(r c:ℚ)(x:Fin 16→Fin 6→ℚ)(j:Fin 4):
 let δ := AtlasRaw137.rawDelta raw r
 let ev := fun k=>evalLanes (towerCoeff δ) (towerT δ) (towerU δ) (towerII δ)
   (fun m=>pack6 (weightedTape (AtlasRaw137.srcDs raw r) x c 80 (srcW raw r k) m))
 let z := evalLanes (towerCoeff δ) (towerT δ) (towerU δ) (towerII δ) (fun m=>pack6 (x m))
 ev 0=physicalEv (towerCoeff δ) z (towerCoeff δ c) 80 (actualSpectralW r (rawF raw r) j 0) ∧
 ev j.succ=physicalEv (towerCoeff δ) z (towerCoeff δ c) 80 (actualSpectralW r (rawF raw r) j 1) := by
 dsimp only
 constructor
 · have eq1:srcW raw r 0=fun i:Fin 81=>(actualSpectralW r (rawF raw r) j 0).coeff i.val := funext (fun i=>(physicalW0_coeff raw r j i).symm)
   rw [eq1]
   simp_rw [packed_weightedTape]
   exact real_tower_ev _ _ _ _ _
 · have eq1:srcW raw r j.succ=fun i:Fin 81=>(actualSpectralW r (rawF raw r) j 1).coeff i.val := funext (fun i=>(physicalW1_coeff raw r j i).symm)
   rw [eq1]
   simp_rw [packed_weightedTape]
   exact real_tower_ev _ _ _ _ _
#print axioms production_E_transport
#print axioms production_W_transport
end AtlasD6PhysicalSpectrum

namespace AtlasD6Aux
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum D6ActualJbase
def extraMom {R:Type*}[CommRing R](r:R)(fs:Fin 4→Fact R)(j:Fin 4)(n:Nat):R :=
 (-1:R)^n*∏t:Fin 4,momAt r (fs t) (n+if t=j then 2 else 0)
def v2Reg {R:Type*}[CommRing R](r:R)(fs:Fin 4→Fact R)(E:Nat→R)(j:Fin 4)(n:Nat):R :=
 ∑ k:Fin (n+1),extraMom r fs j k.val*E (n-k.val)
def v3Reg {R:Type*}[CommRing R](r:R)(f:Fact R)(a b c:R):R :=
 f.c*a-r*f.B*b+r*f.a*c
def coef80 {R:Type*}[Zero R](a:Fin 81→R)(i:Nat):R := if h:i<81 then a ⟨i,h⟩ else 0
def coef81 {R:Type*}[Zero R](a:Fin 82→R)(i:Nat):R := if h:i<82 then a ⟨i,h⟩ else 0
def sremReg {R:Type*}[Ring R](a b c d:Fin 81→R)(e:Fin 82→R)(i:Nat):R :=
 (∑ j:Fin (i+1),(coef80 a j.val*coef80 b (i-j.val)-coef80 c j.val*coef80 d (i-j.val))) -
 (∑ j:Fin i,sremReg a b c d e j.val*coef81 e (i-j.val))
termination_by i
lemma v2_exact (r:ℚ)(f:Fin 4→Fact ℚ)(j:Fin 4)(n:Nat):
 v2Reg r f (fun k=>tot r (newtonReg r (trace4 r f) k)) j n =
 physicalExtraShift r f (shAt j 2) n := rfl
lemma v3_exact (r:ℚ)(f:Fin 4→Fact ℚ)(j:Fin 4)(n:Nat):
 v3Reg r (f j) (physicalExtraShift r f (shAt j 2) n)
 (physicalExtraShift r f (shAt j 1) n) (physicalExtraShift r f (shAt j 0) n)=
 physicalExtraShift r f (shAt j 3) n := (physical_extra_v3_recurrence r f j n).symm
lemma coef80_exact (a:Nat→ℚ)(i:Nat):coef80 (fun j:Fin 81=>a j.val) i=truncated 80 a i := by
 unfold coef80 truncated
 split_ifs <;> simp_all <;> omega
lemma coef81_exact (a:Nat→ℚ)(i:Nat)(h:i<82):coef81 (fun j:Fin 82=>a j.val) i=a i := by
 simp [coef81,h]
lemma srem_exact (a b c d e:Nat→ℚ)(i:Nat)(hi:i<80):
 sremReg (fun j:Fin 81=>a j.val) (fun j:Fin 81=>b j.val)
 (fun j:Fin 81=>c j.val) (fun j:Fin 81=>d j.val) (fun j:Fin 82=>e j.val) i =
 sremTape (fun n=>conv (truncated 80 a) (truncated 80 b) n-conv (truncated 80 c) (truncated 80 d) n) e i := by
 induction i using Nat.strong_induction_on with
 | h i ih =>
   rw [sremReg,sremTape]
   simp only [coef80_exact,conv,Finset.sum_sub_distrib]
   congr 1
   apply Finset.sum_congr rfl
   intro j _
   rw [ih j.val (by omega) (by omega),coef81_exact _ _ (by omega)]
   rfl
#print axioms v2_exact
#print axioms v3_exact
#print axioms srem_exact
end AtlasD6Aux
namespace AtlasD6PhysicalAux
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum D6ActualJbase
open AtlasD6PhysicalRead AtlasCofSpectral AtlasD6Aux AtlasD6PhysicalSpectrum
open Polynomial
def EArray (raw:Fin 137→ℤ)(r:ℚ)(n:Nat):ℚ :=
 if h:n<82 then AtlasRaw137.srcE raw r ⟨n,h⟩ else 0
def V2Array (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 81):ℚ :=
 v2Reg r (rawF raw r) (EArray raw r) j i.val
def V3Array (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 81):ℚ :=
 v3Reg r (rawF raw r j) (V2Array raw r j i) (srcW raw r j.succ i) (srcW raw r 0 i)
def S1Array (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 80):ℚ :=
 sremReg (srcW raw r j.succ) (srcW raw r j.succ) (srcW raw r 0) (V2Array raw r j)
 (AtlasRaw137.srcE raw r) i.val
def S2Array (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 80):ℚ :=
 sremReg (srcW raw r j.succ) (V2Array raw r j) (srcW raw r 0) (V3Array raw r j)
 (AtlasRaw137.srcE raw r) i.val
lemma EArray_small (raw:Fin 137→ℤ)(r:ℚ)(n:Nat)(h:n<82):
 EArray raw r n=tot r (newtonReg r (trace4 r (rawF raw r)) n) := by
 simp only [EArray,h,dif_pos,srcE_old_exact]
lemma V2Array_exact (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 81):
 V2Array raw r j i=physicalExtraShift r (rawF raw r) (shAt j 2) i.val := by
 rw [←v2_exact]
 unfold V2Array v2Reg
 apply Finset.sum_congr rfl
 intro k _
 rw [EArray_small _ _ _ (by omega)]
lemma V3Array_exact (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 81):
 V3Array raw r j i=physicalExtraShift r (rawF raw r) (shAt j 3) i.val := by
 unfold V3Array
 rw [V2Array_exact,srcW1_shift,srcW0_shift raw r j,v3_exact]
lemma S1Array_exact (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 80):
 S1Array raw r j i=(actualSpectralE1 r (rawF raw r) j).coeff i.val := by
 unfold S1Array actualSpectralE1 actualSremTrue
 simp_rw [tapePoly_coeff,truncated,if_pos (show i.val≤79 by omega)]
 have h1:srcW raw r j.succ=fun k:Fin 81=>physicalExtraShift r (rawF raw r) (shAt j 1) k.val := funext (srcW1_shift raw r j)
 have h0:srcW raw r 0=fun k:Fin 81=>physicalExtraShift r (rawF raw r) (shAt j 0) k.val := funext (srcW0_shift raw r j)
 have h2:V2Array raw r j=fun k:Fin 81=>physicalExtraShift r (rawF raw r) (shAt j 2) k.val := funext (V2Array_exact raw r j)
 have he:AtlasRaw137.srcE raw r=fun k:Fin 82=>tot r (newtonReg r (trace4 r (rawF raw r)) k.val) := funext (srcE_old_exact raw r)
 rw [h1,h0,h2,he]
 exact srem_exact (physicalExtraShift r (rawF raw r) (shAt j 1)) (physicalExtraShift r (rawF raw r) (shAt j 1)) (physicalExtraShift r (rawF raw r) (shAt j 0)) (physicalExtraShift r (rawF raw r) (shAt j 2)) (fun n=>tot r (newtonReg r (trace4 r (rawF raw r)) n)) i.val (by omega)
lemma S2Array_exact (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 80):
 S2Array raw r j i=(actualSpectralE2 r (rawF raw r) j).coeff i.val := by
 unfold S2Array actualSpectralE2 actualSremTrue
 simp_rw [tapePoly_coeff,truncated,if_pos (show i.val≤79 by omega)]
 have h1:srcW raw r j.succ=fun k:Fin 81=>physicalExtraShift r (rawF raw r) (shAt j 1) k.val := funext (srcW1_shift raw r j)
 have h0:srcW raw r 0=fun k:Fin 81=>physicalExtraShift r (rawF raw r) (shAt j 0) k.val := funext (srcW0_shift raw r j)
 have h2:V2Array raw r j=fun k:Fin 81=>physicalExtraShift r (rawF raw r) (shAt j 2) k.val := funext (V2Array_exact raw r j)
 have h3:V3Array raw r j=fun k:Fin 81=>physicalExtraShift r (rawF raw r) (shAt j 3) k.val := funext (V3Array_exact raw r j)
 have he:AtlasRaw137.srcE raw r=fun k:Fin 82=>tot r (newtonReg r (trace4 r (rawF raw r)) k.val) := funext (srcE_old_exact raw r)
 rw [h1,h2,h0,h3,he]
 exact srem_exact (physicalExtraShift r (rawF raw r) (shAt j 1)) (physicalExtraShift r (rawF raw r) (shAt j 2)) (physicalExtraShift r (rawF raw r) (shAt j 0)) (physicalExtraShift r (rawF raw r) (shAt j 3)) (fun n=>tot r (newtonReg r (trace4 r (rawF raw r)) n)) i.val (by omega)
#print axioms S1Array_exact
#print axioms S2Array_exact
noncomputable def physicalTapeEv (raw:Fin 137→ℤ)(r c:ℚ)(x:Fin 16→Fin 6→ℚ)(d:Nat)(co:Fin (d+1)→ℚ) :=
 let δ := AtlasRaw137.rawDelta raw r
 evalLanes (towerCoeff δ) (towerT δ) (towerU δ) (towerII δ)
 (fun m=>pack6 (weightedTape (AtlasRaw137.srcDs raw r) x c d co m))
noncomputable def actualTapePoint (raw:Fin 137→ℤ)(r:ℚ)(x:Fin 16→Fin 6→ℚ) :=
 let δ := AtlasRaw137.rawDelta raw r
 evalLanes (towerCoeff δ) (towerT δ) (towerU δ) (towerII δ) (fun m=>pack6 (x m))
lemma actualTapeEv_eq (raw:Fin 137→ℤ)(r c:ℚ)(x:Fin 16→Fin 6→ℚ)(d:Nat)(co:Fin (d+1)→ℚ)(p:ℚ[X])
 (hc:∀ i:Fin (d+1),co i=p.coeff i.val):
 physicalTapeEv raw r c x d co=physicalEv (towerCoeff (AtlasRaw137.rawDelta raw r)) (actualTapePoint raw r x)
 (towerCoeff (AtlasRaw137.rawDelta raw r) c) d p := by
 have H:co=fun i:Fin (d+1)=>p.coeff i.val := funext hc
 rw [H]
 unfold physicalTapeEv actualTapePoint
 dsimp only
 simp_rw [packed_weightedTape]
 exact real_tower_ev _ _ _ _ _
lemma V2Array_coeff (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 81):
 V2Array raw r j i=(actualSpectralW r (rawF raw r) j 2).coeff i.val := by
 rw [V2Array_exact,actualSpectralW,tapePoly_coeff,truncated,if_pos (by omega)]
lemma V3Array_coeff (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)(i:Fin 81):
 V3Array raw r j i=(actualSpectralW r (rawF raw r) j 3).coeff i.val := by
 rw [V3Array_exact,actualSpectralW,tapePoly_coeff,truncated,if_pos (by omega)]

section
variable {B:Type*} [CommRing B]
theorem abstract_actual_spectrum_identity (raw:Fin 137→ℤ)(r:ℚ)(j:Fin 4)
 (φ:ℚ→+*B)(k c:B)(T:(d:Nat)→(Fin (d+1)→ℚ)→B)
 (hT:∀ d (co:Fin (d+1)→ℚ) (p:ℚ[X]),(∀ i,co i=p.coeff i.val)→ T d co=physicalEv φ k c d p):
 let U:=T 81 (AtlasRaw137.srcE raw r)
 let W0:=T 80 (srcW raw r 0)
 let W1:=T 80 (srcW raw r j.succ)
 let W2:=T 80 (V2Array raw r j)
 let W3:=T 80 (V3Array raw r j)
 let E1:=T 79 (S1Array raw r j)
 let E2:=T 79 (S2Array raw r j)
 W1*W1-W0*W2=U*E1 ∧ W1*W2-W0*W3=U*E2 ∧
 W3=φ (rawF raw r j).c*W2-φ (r*(rawF raw r j).B)*W1+φ (r*(rawF raw r j).a)*W0 := by
 dsimp only
 rw [hT 81 _ _ (fun i=>(physicalE_coeff raw r i).symm)]
 rw [hT 80 (srcW raw r 0) _ (fun i=>(physicalW0_coeff raw r j i).symm)]
 rw [hT 80 (srcW raw r j.succ) _ (fun i=>(physicalW1_coeff raw r j i).symm)]
 rw [hT 80 (V2Array raw r j) _ (V2Array_coeff raw r j)]
 rw [hT 80 (V3Array raw r j) _ (V3Array_coeff raw r j)]
 rw [hT 79 (S1Array raw r j) _ (S1Array_exact raw r j)]
 rw [hT 79 (S2Array raw r j) _ (S2Array_exact raw r j)]
 exact actualSpectralHomogeneous φ k c r (rawF raw r) j
#print axioms abstract_actual_spectrum_identity
end

set_option maxHeartbeats 300000 in
noncomputable def concrete_spectrum_cert (raw:Fin 137→ℤ)(r c:ℚ)(x:Fin 16→Fin 6→ℚ)(j:Fin 4) :=
 @abstract_actual_spectrum_identity (b5 (AtlasRaw137.rawDelta raw r)) inferInstance raw r j
 (towerCoeff (AtlasRaw137.rawDelta raw r)) (actualTapePoint raw r x)
 (towerCoeff (AtlasRaw137.rawDelta raw r) c) (physicalTapeEv raw r c x)
 (actualTapeEv_eq raw r c x)
#print axioms actualTapeEv_eq
#print axioms concrete_spectrum_cert
end AtlasD6PhysicalAux
namespace AtlasD6PhysicalProduction
open AtlasRaw137 AtlasEmbed AtlasD6PhysicalRead AtlasD6PhysicalAux
open GammaActualRawAST.Cof137
def rawK (v:Fin 137→ℤ):Fin 16→Fin 6→ℚ :=
 (exactStart (embed v)).gamma • readA (embed v)
lemma rawU_exact (v:Fin 137→ℤ)(m:Fin 16):
 (exactStart (embed v)).U m =
 weightedTape (srcDs (embed v) (exactStart (embed v)).r) (rawK v)
 (exactStart (embed v)).c 81 (srcE (embed v) (exactStart (embed v)).r) m := by
 funext k
 simp only [weightedTape,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
 rfl
noncomputable def rawStart_spectrum_cert (v:Fin 137→ℤ)(j:Fin 4) :=
 concrete_spectrum_cert (embed v) (exactStart (embed v)).r (exactStart (embed v)).c (rawK v) j
#print axioms rawU_exact
#print axioms rawStart_spectrum_cert
end AtlasD6PhysicalProduction
