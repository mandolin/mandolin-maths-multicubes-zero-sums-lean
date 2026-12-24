import RR1296D4B2ActualPhysicalKernelCenterReverse
import D6SourceGeneralColumnCenter
namespace RR1296D4B2GeneralPhysicalKernelCenter
open Matrix D6FormalActualPorts D6Tag1CenteredPhysical RR1296D4B2ActualKernelSeedInteger RR1296D4B2ActualKernelRawPatch RR1296D4B2ActualPhysicalKernelCenterReverse AtlasD6SourceCell
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
abbrev PortInt:=Port (Fin 364) ℤ
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
def patchGeneral (raw:Fin 364→ℤ)(C:ColumnLayout)(b:Fin 6→ℤ)(δ:Fin 18⊕Fin 6→ℤ)(k:Fin 364):ℤ:=
 if h:k.val<175 then raw k else if h1:k.val<181 then b ⟨k.val-175,by omega⟩
 else if k.val=181 then 1 else if k.val=182 then 0 else if h2:k.val<207 then
 δ (C.symm ⟨k.val-183,by omega⟩) else raw k
lemma patchGeneral_b (raw:Fin 364→ℤ)(C:ColumnLayout)(b:Fin 6→ℤ)(δ:Fin 18⊕Fin 6→ℤ)(j:Fin 6):
 patchGeneral raw C b δ (reading175 j)=b j:=by
 unfold patchGeneral reading175
 simp only [Fin.val_mk,dif_neg (by omega:¬175+j.val<175),dif_pos (by omega:175+j.val<181)]
 congr 1;apply Fin.ext;simp
lemma patchGeneral_delta (raw:Fin 364→ℤ)(C:ColumnLayout)(b:Fin 6→ℤ)(δ:Fin 18⊕Fin 6→ℤ)(j:Fin 18⊕Fin 6):
 patchGeneral raw C b δ (reading183 (C j))=δ j:=by
 let k:=C j
 change patchGeneral raw C b δ (reading183 k)=δ j
 unfold patchGeneral reading183
 simp only [Fin.val_mk,dif_neg (by omega:¬183+k.val<175),dif_neg (by omega:¬183+k.val<181),if_neg (by omega:183+k.val≠181),if_neg (by omega:183+k.val≠182),dif_pos (by omega:183+k.val<207)]
 have HH:(⟨183+k.val-183,by omega⟩:Fin 24)=k:=by apply Fin.ext;simp
 rw [HH]
 simp [k]
lemma actual_general_physical_kernel_center (raw:Fin 364→ℤ)(q:ℕ)[Fact q.Prime](C:ColumnLayout)
 (V:Matrix (Fin 18) (Fin 24) PortInt)(x:Fin 18→ℤ)(y:Fin 6→ℤ)
 (hdet:(((leftGeneral C V).map (fun p=>p.num)).det:ZMod q)≠0)
 (hker:(Int.castRingHom (ZMod q)).mapMatrix ((leftGeneral C V).map (fun p=>p.num))*ᵥ(fun j=>(x j:ZMod q))+
 ((rightGeneral C V).map (fun p=>(p.num:ZMod q)))*ᵥ(fun j=>(y j:ZMod q))=0):
 ∃ w:Fin 364→ℤ,(∀k,k.val<175→w k=raw k) ∧ w 181+w 182*(q:ℤ)=1 ∧
 ∀j:Fin 18⊕Fin 6,(kCenterGeneral one w (q:ℤ) C V j).1.num=Sum.elim x y j:=by
 let M:=leftGeneral C V
 let F:=rightGeneral C V
 let M0:=M.map (fun p=>p.num)
 let F0:=F.map (fun p=>p.num)
 have hker':(Int.castRingHom (ZMod q)).mapMatrix M0*ᵥ(fun j=>(x j:ZMod q))+F0.map (Int.castRingHom (ZMod q))*ᵥ(fun j=>(y j:ZMod q))=0:=hker
 obtain ⟨b,δ,hb⟩:=actual_integer_kernel_center_seed q M0 F0 hdet x y hker'
 let w:=patchGeneral raw C b δ
 have h181:w 181=1:=by simp [w,patchGeneral]
 have h182:w 182=0:=by simp [w,patchGeneral]
 have hx (j:Fin 18⊕Fin 6):(kCenterGeneral one w (q:ℤ) C V j).1.num=(kernelRawPort one w M F j).num+(q:ℤ)*δ j:=by
  unfold kCenterGeneral
  simp [physCenter,pMul,pAdd,pConst,unitPort,flat,m,h181,h182,patchGeneral_delta,w,M,F]
 have hKr (j:Fin 18⊕Fin 6):(kernelRawPort one w M F j).num=D6Tag1RealCenteredKernel.raw M0 F0 b j:=by
  let φ:=Int.castRingHom ℚ
  have H:=kernelRawPort_value φ one w (fun _=>by norm_num) M F j
  have HM:M.map (value φ one)=φ.mapMatrix M0:=by ext i j;exact neutral_value (M i j)
  have HF:F.map (value φ one)=F0.map φ:=by ext i j;exact neutral_value (F i j)
  have Hb:(fun k=>φ (w (reading175 k)))=(fun k=>φ (b k)):=by funext k;change φ (patchGeneral raw C b δ (reading175 k))=φ (b k);rw [patchGeneral_b]
  rw [neutral_value,HM,HF,Hb,←congrFun (d6_raw_map φ M0 F0 b) j] at H
  change ((kernelRawPort one w M F j).num:ℚ)=((D6Tag1RealCenteredKernel.raw M0 F0 b j:ℤ):ℚ) at H
  exact_mod_cast H
 refine ⟨w,fun k hk=>by simp [w,patchGeneral,hk],by rw [h181,h182,zero_mul,add_zero],?_⟩
 intro j;rw [hx,hKr];exact congrFun hb j
#print axioms actual_general_physical_kernel_center
end RR1296D4B2GeneralPhysicalKernelCenter

