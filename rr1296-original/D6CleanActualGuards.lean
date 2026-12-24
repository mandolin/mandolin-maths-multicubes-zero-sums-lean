import D6CleanPolySpectral
namespace AtlasD6PolyQ
open AtlasD6GenericStart AtlasD6StartMap AtlasD6RingMap AtlasD6DnormMap
open AtlasRaw137 AtlasSixBridge D6Tag1DnormActual MvPolynomial
noncomputable section
def pX := vX AtlasD6GenericStart.vars
def pPhi := vPhi AtlasD6GenericStart.vars
def pR := AtlasSix.rOf pX
def pT (i:Nat):P := if h:i<4 then vBlock AtlasD6GenericStart.vars ⟨i,h⟩ 0 else 0
def pN (i:Nat):P := if h:i<4 then vBlock AtlasD6GenericStart.vars ⟨i,h⟩ 1 else 0
def pDelta (i:Nat):P:=pT i^2+pR*pN i
def pTau (m:Fin 16):P:=maskPrefix pT 4 m.val
def pDs (m:Nat):P:=if m<16 then maskPrefix pDelta 4 m else 0
def pA:=vA AtlasD6GenericStart.vars
def pEll:=vEll AtlasD6GenericStart.vars
def pZ:=AtlasSix.mkZ pA pTau (pE AtlasD6GenericStart.vars pR 1)
def pC:=AtlasSix.mkC pX pPhi pZ pEll
def pGamma:=AtlasSix.gammaOf pX pPhi
def pK:=pGamma • pA
def pPowers (j:Fin 82):Fin 16→Fin 6→P:=AtlasXorPower.powerTape AtlasSix.mul pDs pK j.val
def pU:=AtlasStartupEval.ev (pE AtlasD6GenericStart.vars pR) pC pPowers
def pUt:=AtlasStartupEval.ev (pEp AtlasD6GenericStart.vars pR) pC pPowers
def pH0:=AtlasSix.mkH0 pX pPhi pZ pEll pC pUt pTau
lemma evalX (v:Fin 137→ℤ):vecMap (readEval v) pX=readX v := by
 funext i; simp [pX,vX,AtlasD6GenericStart.vars,vecMap,readEval,readX,div_eq_mul_inv]
lemma evalPhi (v:Fin 137→ℤ):vecMap (readEval v) pPhi=readPhi v := by
 funext i; simp [pPhi,vPhi,AtlasD6GenericStart.vars,vecMap,readEval,readPhi]
lemma evalR (v:Fin 137→ℤ):readEval v pR=(exactStart v).r := by
 rw [pR,rho_map,evalX];rfl
lemma evalT (v:Fin 137→ℤ):readEval v∘pT=rawT v := by
 funext i
 simp only [Function.comp_apply,pT,rawT]
 split_ifs <;> simp [vBlock,AtlasD6GenericStart.vars,readEval,readBlock]
lemma evalN (v:Fin 137→ℤ):readEval v∘pN=rawN v := by
 funext i
 simp only [Function.comp_apply,pN,rawN]
 split_ifs <;> simp [vBlock,AtlasD6GenericStart.vars,readEval,readBlock]
lemma evalDelta (v:Fin 137→ℤ):readEval v∘pDelta=fun i=>(rawT v i)^2+(exactStart v).r*rawN v i := by
 funext i
 simp only [Function.comp_apply,pDelta,map_add,map_pow,map_mul,evalR]
 rw [show readEval v (pT i)=rawT v i from congrFun (evalT v) i,
     show readEval v (pN i)=rawN v i from congrFun (evalN v) i]
lemma evalTau (v:Fin 137→ℤ):readEval v∘pTau=rawTau v := by
 funext m
 change readEval v (maskPrefix pT 4 m.val)=_
 rw [prefix_map,evalT,raw_tau_mask]
lemma ds_mask (raw:Fin 137→ℤ)(r:ℚ)(m:Fin 16):
 rawDs raw r m=maskPrefix (fun i=>rawT raw i^2+r*rawN raw i) 4 m.val := by
 fin_cases m <;> rfl
lemma evalDs (v:Fin 137→ℤ):readEval v∘pDs=srcDs v (exactStart v).r := by
 funext m
 simp only [Function.comp_apply,pDs,srcDs]
 split_ifs with hm
 · rw [prefix_map,evalDelta]
   exact (ds_mask v (exactStart v).r ⟨m,hm⟩).symm
 · simp
lemma evalA (v:Fin 137→ℤ):tapeMap (readEval v) pA=readA v := by
 funext j i
 simp [pA,vA,AtlasD6GenericStart.vars,tapeMap,vecMap,readEval,readA,div_eq_mul_inv]
lemma evalEll (v:Fin 137→ℤ):readEval v pEll=readEll v := by
 simp [pEll,vEll,AtlasD6GenericStart.vars,readEval,readEll,div_eq_mul_inv]
lemma evalZ (v:Fin 137→ℤ):vecMap (readEval v) pZ=(exactStart v).z := by
 rw [pZ,mkZ_map,evalTau,pE_eval,evalR]
 rw [show (fun i=>vecMap (readEval v) (pA i))=readA v from evalA v]
 rfl
lemma evalC (v:Fin 137→ℤ):readEval v pC=(exactStart v).c := by
 rw [pC,mkC_map,evalX,evalPhi,evalZ,evalEll];rfl
lemma evalGamma (v:Fin 137→ℤ):readEval v pGamma=(exactStart v).gamma := by
 rw [pGamma,gamma_map,evalX,evalPhi];rfl
lemma evalK (v:Fin 137→ℤ):tapeMap (readEval v) pK=(exactStart v).gamma • readA v := by
 funext j
 change vecMap (readEval v) (pGamma • pA j)=_
 rw [smul_map,evalGamma]
 rw [show vecMap (readEval v) (pA j)=readA v j from congrFun (evalA v) j]
 rfl
lemma evalPowers (v:Fin 137→ℤ)(j:Fin 82):
 tapeMap (readEval v) (pPowers j)=AtlasXorPower.powerTape AtlasSix.mul (srcDs v (exactStart v).r) ((exactStart v).gamma • readA v) j.val := by
 rw [pPowers,powerTape_map,evalDs,evalK]
lemma evalU (v:Fin 137→ℤ):tapeMap (readEval v) pU=(exactStart v).U := by
 rw [pU,AtlasD6StartMap.eval_map,evalC]
 have he:readEval v∘pE AtlasD6GenericStart.vars pR=srcE v (exactStart v).r := by funext j;rw [Function.comp_apply,pE_eval,evalR]
 rw [he]
 simp_rw [evalPowers]
 rfl
lemma evalUt (v:Fin 137→ℤ):tapeMap (readEval v) pUt=(exactStart v).Ut := by
 rw [pUt,AtlasD6StartMap.eval_map,evalC]
 have he:readEval v∘pEp AtlasD6GenericStart.vars pR=srcEp v (exactStart v).r := by funext j;rw [Function.comp_apply,pEp_eval,evalR]
 rw [he]
 simp_rw [evalPowers]
 rfl
lemma evalH0 (v:Fin 137→ℤ):vecMap (readEval v) pH0=(exactStart v).H0 := by
 rw [pH0,H0_map,evalX,evalPhi,evalZ,evalEll,evalC,evalTau]
 rw [show (fun i=>vecMap (readEval v) (pUt i))=(exactStart v).Ut from evalUt v]
 rfl
#print axioms evalU
#print axioms evalH0
end
end AtlasD6PolyQ

namespace AtlasD6PolyQ
open AtlasD6GenericStart AtlasD6StartMap AtlasD6RingMap AtlasD6DnormMap
open AtlasRaw137 AtlasSixBridge D6Tag1DnormActual MvPolynomial
noncomputable section
def pNO :=
 actualDnormNO (fun i=>scalar (pT i)) (fun i=>scalar (pDelta i)) (fun i=>scalar (pN i))
 (enc (AtlasSix.barOf pX)) 4 (fun i=>enc (pU i)) (enc pH0)
def pOut : Fin 6→P := decode pNO.2
def pQ : P := AtlasSix.rOf pOut
theorem pNO_eval (v:Fin 137→ℤ):
 Prod.map (workMap (readEval v)) (workMap (readEval v)) pNO=actualNO v := by
 unfold pNO actualNO
 rw [actualNO_map]
 have ht:workMap (readEval v)∘(fun i=>scalar (pT i))=(normInputs v).1:=by
   funext i;simp only [Function.comp_apply,work_scalar]
   rw [show readEval v (pT i)=rawT v i from congrFun (evalT v) i];rfl
 have hn:workMap (readEval v)∘(fun i=>scalar (pN i))=(normInputs v).2.2:=by
   funext i;simp only [Function.comp_apply,work_scalar]
   rw [show readEval v (pN i)=rawN v i from congrFun (evalN v) i];rfl
 have hd:workMap (readEval v)∘(fun i=>scalar (pDelta i))=(normInputs v).2.1:=by
   funext i;simp only [Function.comp_apply,work_scalar]
   rw [show readEval v (pDelta i)=(rawT v i)^2+(exactStart v).r*rawN v i from congrFun (evalDelta v) i];rfl
 rw [ht,hd,hn,work_enc,bar_map,evalX,work_enc,evalH0]
 have hu:workMap (readEval v)∘(fun i:Fin (2^4)=>enc (pU i))=fun i=>enc ((exactStart v).U i):=by
   funext i
   simp only [Function.comp_apply,work_enc]
   rw [show vecMap (readEval v) (pU i)=(exactStart v).U i from congrFun (evalU v) i]
 rw [hu]
 rfl
theorem pOut_eval (v:Fin 137→ℤ):vecMap (readEval v) pOut=actualOut v := by
 unfold pOut actualOut
 rw [←work_decode]
 exact congrArg decode (congrArg Prod.snd (pNO_eval v))
theorem pQ_eval (v:Fin 137→ℤ):readEval v pQ=AtlasSix.rOf (actualOut v) := by
 rw [pQ,rho_map,pOut_eval]
#print axioms pNO_eval
#print axioms pQ_eval
end
end AtlasD6PolyQ

namespace AtlasD6NeutralNorm
open D6Tag1DnormActual
variable {S:Type*}[CommRing S]
def unity (k:Nat):Fin (2^k)→S:=fun i=>if i.val=0 then 1 else 0
lemma mask_zero_eval (δ:Nat→S)(k:Nat):maskPrefix δ k 0=1 := by
 induction k with
 | zero => rfl
 | succ k ih => simp [maskPrefix,ih]
lemma sq_unity (δ:Nat→S)(k:Nat):sqAt δ k (unity k)=unity k := by
 funext i
 unfold sqAt xorSlots
 let z:Fin (2^k):=⟨0,Nat.two_pow_pos k⟩
 rw [Finset.sum_eq_single z]
 · rw [Finset.sum_eq_single z]
   · have hx:xorMask k z z=z := Fin.ext (by simp [xorMask,z])
     have ha:andMask k z z=z := Fin.ext (by simp [andMask,z])
     rw [hx,ha]
     by_cases hi:i=z
     · subst i; simp [unity,z,mask_zero_eval]
     · have hn:i.val≠0:=fun h=>hi (Fin.ext h)
       have hni:(0:Fin (2^k))≠i := fun h => hn (by rw [←h]; simp)
       simp [unity,z,hn,hni]
   · intro j _ hj
     have hn:j.val≠0 := fun h=>hj (Fin.ext h)
     simp [unity,hn]
   · simp
 · intro j _ hj
   have hn:j.val≠0 := fun h=>hj (Fin.ext h)
   simp [unity,hn]
 · simp
lemma sq_zero (δ:Nat→S)(k:Nat):sqAt δ k (0:Fin (2^k)→S)=0 := by
 funext i
 simp [sqAt,xorSlots]
lemma lower_unity (k:Nat):lower k (unity (k+1):Fin (2^(k+1))→S)=unity k := by
 funext i
 rfl
lemma upper_unity (k:Nat):upper k (unity (k+1):Fin (2^(k+1))→S)=0 := by
 funext i
 have h:0<2^k:=Nat.two_pow_pos k
 change (if 2^k+i.val=0 then (1:S) else 0)=0
 simp [show 2^k+i.val≠0 by omega]
lemma norm_unity (t δ n:Nat→S)(bar:S)(k:Nat)(H:S):
 (actualDnormNO t δ n bar k (unity k) H).1=1 := by
 induction k generalizing H with
 | zero => simp [actualDnormNO,unity]
 | succ k ih =>
   rw [actualDnormNO,lower_unity,upper_unity]
   have hv:normW δ k (unity k) (0:Fin (2^k)→S)=unity k := by
     funext i
     simp [normW,sq_unity,sq_zero]
   rw [hv]
   exact ih _
#print axioms norm_unity
end AtlasD6NeutralNorm
namespace AtlasD6NeutralRaw
open AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasD6PhysicalProduction
def nv (i:Fin 137):ℤ := if i.val=0 ∨ i.val=136 then 1 else 0
lemma nx:readX (embed nv)=(AtlasSix.one6:Fin 6→ℚ) := by
 rw [embed_X]
 funext i
 fin_cases i <;> norm_num [old,k2,newX,nv,xIdx,AtlasSix.one6]
lemma nphi:readPhi (embed nv)=0 := by
 rw [embed_phi]
 funext i
 fin_cases i <;> norm_num [phiOld,newPhi,nv,phiIdx]
lemma nR:(exactStart (embed nv)).r=1 := by
 change AtlasSix.rOf (readX (embed nv))=1
 rw [nx]
 change AtlasSix.norm (1:ℚ) 0 0 0 0 0=1
 norm_num [AtlasSix.rOf,AtlasSix.norm,AtlasSix.one6,AtlasSix.w0,AtlasSix.wi,AtlasSix.cof0,AtlasSix.cofi0,AtlasSix.cof1,AtlasSix.cofi1,AtlasSix.cof2,AtlasSix.cofi2,Matrix.cons_val_succ]
lemma nG:(exactStart (embed nv)).gamma=0 := by
 change AtlasSix.gammaOf (readX (embed nv)) (readPhi (embed nv))=0
 rw [nphi]
 simp [AtlasSix.gammaOf,AtlasSix.dot6]
lemma nC:(exactStart (embed nv)).c=1 := by
 change AtlasSix.mkC (readX (embed nv)) (readPhi (embed nv)) (exactStart (embed nv)).z (readEll (embed nv))=1
 unfold AtlasSix.mkC
 have hR:AtlasSix.rOf (readX (embed nv))=1 := nR
 rw [nphi,hR,embed_ell]
 simp [AtlasSix.gammaOf,AtlasSix.rhoOf,AtlasSix.dot6,nv]
lemma nK:rawK nv=0 := by rw [rawK,nG,zero_smul]
lemma power_zero (d:Nat→ℚ)(n:Nat):
 AtlasXorPower.powerTape AtlasSix.mul d (0:Fin 16→Fin 6→ℚ) (n+1)=0 := by
 rw [AtlasXorPower.powerTape]
 funext i k
 have hz (a:Fin 6→ℚ):AtlasSix.mul a 0=0 := by
   funext i; fin_cases i <;> simp [AtlasSix.mul]
 simp [AtlasXorPower.dmul,hz]
lemma nUnitU (m:Fin 16): (exactStart (embed nv)).U m =
 if m=0 then AtlasSix.one6 else 0 := by
 rw [rawU_exact,nR,nC,nK]
 unfold AtlasD6PhysicalRead.weightedTape
 rw [Finset.sum_eq_single (0:Fin 82)]
 · simp [AtlasXorPower.powerTape,AtlasXorPower.unitTape,AtlasSpectral.e0,srcE,AtlasXorPower.one6,AtlasSix.one6]
 · intro i _ hi
   have hn : i.val ≠ 0 := by
     intro h; apply hi; exact Fin.ext h
   have hp:AtlasXorPower.powerTape AtlasSix.mul (srcDs (embed nv) 1) (0:Fin 16→Fin 6→ℚ) i.val=0 := by
     obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hn
     rw [hk]; exact power_zero _ _
   rw [hp]
   simp
 · simp
lemma nN: AtlasSixBridge.actualN (embed nv)=AtlasSix.one6 := by
 apply AtlasSixBridge.enc_inj
 rw [AtlasSixBridge.actualN,AtlasSixBridge.enc_decode,AtlasSixBridge.enc_one]
 have hV:(fun i:Fin (2^4)=>AtlasSixBridge.enc ((exactStart (embed nv)).U i))=
     (AtlasD6NeutralNorm.unity 4:Fin (2^4)→AtlasSixBridge.W) := by
   funext i
   rw [nUnitU]
   by_cases hi:i=0
   · subst i; simp [AtlasD6NeutralNorm.unity,AtlasSixBridge.enc_one]
   · have hn:i.val≠0 := fun h=>hi (Fin.ext h)
     simp [hi,hn,AtlasD6NeutralNorm.unity,AtlasSixBridge.enc_zero]
 unfold AtlasSixBridge.actualNO
 dsimp only
 rw [hV]
 exact AtlasD6NeutralNorm.norm_unity _ _ _ _ 4 _
lemma nOut: AtlasSixBridge.actualOut (embed nv)=AtlasSix.one6 := by
 have h:=AtlasSixBridge.actual_n_eq_x_out (embed nv)
 rw [nN] at h
 change AtlasSix.one6=AtlasSix.mul (readX (embed nv)) _ at h
 rw [nx,AtlasSix.mul_one_actual] at h
 exact h.symm
lemma nQ:AtlasSix.rOf (AtlasSixBridge.actualOut (embed nv))=1 := by
 rw [nOut]
 have h:AtlasSix.rOf (readX (embed nv))=1 := nR
 rwa [nx] at h
#print axioms nQ
#print axioms nUnitU
#print axioms nx
#print axioms nR
#print axioms nC
#print axioms nK
end AtlasD6NeutralRaw
namespace AtlasD6GuardBank
open MvPolynomial
def active : Bool→List Nat
| false => [143,145,149,151,155,157,161,163,167,169,171,173,181,207,209,211,213,215,217,228,230,241,252,274]
| true => [137,139,143,145,149,151,155,157,161,163,167,169,171,173,181,207,209,211,213,215,217,228,230,241,252,274]
def neutralRaw (i:Nat):ℚ :=
 if i ∈ ([0,136,138,140,144,146,150,152,156,158,162,164,168,170,172,174,182,208,210,212,214,216,218,229,231,242,253,275,285,318,359]:List Nat) then 1 else 0
lemma neutral_eta_xi (tag:Bool)(i:Nat)(hi:i∈active tag):
 neutralRaw i=0 ∧ neutralRaw (i+1)=1 := by
 cases tag
 · simp only [active,List.mem_cons,List.not_mem_nil,or_false] at hi
   rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> decide
 · simp only [active,List.mem_cons,List.not_mem_nil,or_false] at hi
   rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> decide
abbrev P := MvPolynomial Nat ℚ
noncomputable def rootBank (tag:Bool)(q:P)(v:Nat→P)(i:Nat):P :=
 if i∈active tag then X i*v i+X (i+1)*q else 1
theorem roots_all_one (tag:Bool)(q:P)(v:Nat→P)(hq:eval neutralRaw q=1)(i:Nat):
 eval neutralRaw (rootBank tag q v i)=1 := by
 unfold rootBank
 split_ifs with hi
 · have h := neutral_eta_xi tag i hi
   simp [map_add,map_mul,eval_X,h.1,h.2,hq]
 · simp
theorem rootBank_nonzero (tag:Bool)(q:P)(v:Nat→P)(hq:eval neutralRaw q=1)(i:Nat):
 rootBank tag q v i≠0 := by
 intro h
 have H:=roots_all_one tag q v hq i
 rw [h,map_zero] at H
 exact zero_ne_one H
#print axioms neutral_eta_xi
#print axioms roots_all_one
#print axioms rootBank_nonzero
end AtlasD6GuardBank
namespace AtlasD6ActualGuards
open AtlasD6PolyQ AtlasD6GenericStart AtlasD6GuardBank AtlasD6NeutralRaw AtlasEmbed MvPolynomial
noncomputable section
def qNat : MvPolynomial Nat ℚ := rename (fun i:Fin 137=>i.val) pQ
def witness (i:Nat):ℚ := if h:i<137 then (embed nv ⟨i,h⟩:ℚ) else neutralRaw i
lemma witness_eval_q : eval witness qNat=1 := by
 unfold qNat
 rw [eval_rename]
 have H:witness∘(fun i:Fin 137=>i.val)=fun i=>(embed nv i:ℚ) := by
   funext i
   simp [witness,i.isLt]
 rw [H]
 exact (pQ_eval (embed nv)).trans nQ
lemma active_ge (tag:Bool)(i:Nat)(hi : i ∈ active tag) : (137 : Nat) ≤ i := by
 cases tag
 · simp only [active,List.mem_cons,List.not_mem_nil,or_false] at hi
   rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> decide
 · simp only [active,List.mem_cons,List.not_mem_nil,or_false] at hi
   rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> decide
lemma witness_controls (tag:Bool)(i:Nat)(hi:i∈active tag):witness i=0 ∧ witness (i+1)=1 := by
 have hg:=active_ge tag i hi
 have h0 : ¬ i < 137 := Nat.not_lt.mpr hg
 have h1 : ¬ i+1 < 137 := Nat.not_lt.mpr (Nat.le_trans hg (Nat.le_succ i))
 simp only [witness,h0,h1,dif_neg]
 exact neutral_eta_xi tag i hi
theorem actual_root_eval_one (tag:Bool)(operand:Nat→MvPolynomial Nat ℚ)(i:Nat):
 eval witness (rootBank tag qNat operand i)=1 := by
 unfold rootBank
 split_ifs with hi
 · have h:=witness_controls tag i hi
   simp [eval_X,map_add,map_mul,h.1,h.2,witness_eval_q]
 · simp
theorem actual_root_poly_ne_zero (tag:Bool)(operand:Nat→MvPolynomial Nat ℚ)(i:Nat):
 rootBank tag qNat operand i≠0 := by
 intro h
 have H:=actual_root_eval_one tag operand i
 rw [h,map_zero] at H
 exact zero_ne_one H
#print axioms witness_eval_q
#print axioms actual_root_poly_ne_zero
end
end AtlasD6ActualGuards
