import RR1296D4B2ActualKernelRawPatch
namespace RR1296D4B2ActualPhysicalKernelCenterReverse
open Matrix D6FormalActualPorts D6Tag1CenteredPhysical RR1296D4B2ActualKernelSeedInteger RR1296D4B2ActualKernelRawPatch
abbrev PT := Port (Fin 364) ℤ
lemma neutral_value (p:PT):value (Int.castRingHom ℚ) (fun _=>1) p=(p.num:ℚ):=by simp [value,m]
lemma actual_physical_kernel_center (raw:Fin 364→ℤ)(q:ℕ)[Fact q.Prime](M:Matrix (Fin 18) (Fin 18) PT)(F:Matrix (Fin 18) (Fin 6) PT)(x:Fin 18→ℤ)(y:Fin 6→ℤ)
 (hdet:(((M.map (fun p=>p.num)).det:ℤ):ZMod q)≠0)
 (hker:(Int.castRingHom (ZMod q)).mapMatrix (M.map (fun p=>p.num))*ᵥ(fun j=>(x j:ZMod q))+
 (F.map (fun p=>(p.num:ZMod q)))*ᵥ(fun j=>(y j:ZMod q))=0):
 ∃ w:Fin 364→ℤ,(∀k,k.val<175→w k=raw k) ∧ w 181+w 182*(q:ℤ)=1 ∧
 ∀j:Fin 18⊕Fin 6,(kCenter (fun _=>1) w (q:ℤ) M F j).1.num=Sum.elim x y j:=by
 let M0:=M.map (fun p=>p.num)
 let F0:=F.map (fun p=>p.num)
 have hker':(Int.castRingHom (ZMod q)).mapMatrix M0*ᵥ(fun j=>(x j:ZMod q))+F0.map (Int.castRingHom (ZMod q))*ᵥ(fun j=>(y j:ZMod q))=0:=hker
 obtain ⟨b,δ,hb⟩:=actual_integer_kernel_center_seed q M0 F0 hdet x y hker'
 let w:=patchKernel raw b δ
 have h181:w 181=1:=patchKernel_181 raw b δ
 have h182:w 182=0:=patchKernel_182 raw b δ
 have hx (j:Fin 18⊕Fin 6):(kCenter (fun _=>1) w (q:ℤ) M F j).1.num=(kernelRawPort (fun _=>1) w M F j).num+(q:ℤ)*δ j:=by
  unfold kCenter
  simp [physCenter,pMul,pAdd,pConst,unitPort,flat,m,h181,h182,patchKernel_delta raw b δ j,w]
 have hKr (j:Fin 18⊕Fin 6):(kernelRawPort (fun _=>1) w M F j).num=D6Tag1RealCenteredKernel.raw M0 F0 b j:=by
  let φ:=Int.castRingHom ℚ
  have H:=kernelRawPort_value φ (fun _=>1) w (fun _=>by norm_num) M F j
  have HM:M.map (value φ (fun _=>1))=φ.mapMatrix M0:=by ext i j;exact neutral_value (M i j)
  have HF:F.map (value φ (fun _=>1))=F0.map φ:=by ext i j;exact neutral_value (F i j)
  have Hb:(fun k=>φ (w (reading175 k)))=(fun k=>φ (b k)):=by funext k;change φ (patchKernel raw b δ (reading175 k))=φ (b k);rw [patchKernel_b raw b δ k]
  rw [neutral_value,HM,HF,Hb,←congrFun (d6_raw_map φ M0 F0 b) j] at H
  change ((kernelRawPort (fun _=>1) w M F j).num:ℚ)=((D6Tag1RealCenteredKernel.raw M0 F0 b j:ℤ):ℚ) at H
  exact_mod_cast H
 refine ⟨w,fun k hk=>patchKernel_low raw b δ k hk,by rw [h181,h182,zero_mul,add_zero],?_⟩
 intro j;rw [hx,hKr];exact congrFun hb j
#print axioms actual_physical_kernel_center
end RR1296D4B2ActualPhysicalKernelCenterReverse


