import D6CleanActualIntegerNu
namespace AtlasD6ActualIntegerStartup
open AtlasD6ActualIntegerNu AtlasD6ActualIntegerSpectral AtlasD6ActualSpectrumPair AtlasD6PhysicalPairLaw AtlasD6NuCombine AtlasSixBridge AtlasEmbed AtlasRaw137 AtlasIntegralBasis AtlasMaskTensor D6Tag1DnormActual D6ActualJbase AtlasD6ActualStartupUnit AtlasD6ActualStartupValues
def Centered (X:Fin 16→W):Prop:=∃ a:Fin 16→W,(∀ j,a j∈intOrder) ∧ X=centerEmbed (scalar (1/2:ℚ)) 4 a
lemma centered_tape {X:Fin 16→W}(h:∃ a:TapeInt,X=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (a j))):Centered X:=by
 obtain ⟨a,ha⟩:=h
 exact ⟨_,fun j=>⟨a j,rfl⟩,ha⟩
lemma cW0 (v:Fin 137→ℤ):Centered (w0 v):=centered_tape (W0_int v)
lemma cW1 (v:Fin 137→ℤ)(j:Fin 4):Centered (w1 v j):=centered_tape (W1_int v j)
lemma cU (v:Fin 137→ℤ):Centered (Uphys v):=by
 apply centered_tape
 exact ⟨UInteger v,funext (encodeU_center v)⟩
lemma cZero:Centered (0:Fin 16→W):=by
 refine ⟨0,fun j=>intOrder.zero_mem,?_⟩
 funext i
 change 0=centerEmbed (scalarHom (1/2:ℚ)) 4 (0:Fin 16→W) i
 rw [center_array16 scalarHom]
 simp
lemma cScale (c:W)(hc:c∈intOrder)(X:Fin 16→W)(h:Centered X):Centered (c•X):=by
 obtain ⟨a,ha,hX⟩:=h
 refine ⟨fun j=>c*a j,fun j=>intOrder.mul_mem hc (ha j),?_⟩
 rw [hX,center_mul_scalar]
 rfl
lemma unit_mem (j:Fin 6):enc (unitOld j)∈intOrder:=by
 let a:Fin 6→ℤ:=knew (fun i=>if i=j then 1 else 0)
 have h:castVec a=knew (unitOld j):=by
  funext i
  fin_cases i <;> simp [castVec,a,knew,unitOld,Int.cast_sub,Int.cast_mul]
 exact ⟨a,by unfold intEnc;rw [h,old_surj]⟩
lemma cNu (v:Fin 137→ℤ)(X:Fin 16→W)(h:Centered X):∃ z:ℤ,16*Nu v X=(z:ℚ):=by
 obtain ⟨a,ha,hX⟩:=h
 rw [hX]
 exact Nu_center_int v a ha
lemma cQ (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W)
 (hx:Centered X)(hy:Centered Y)(hz:Centered Z)(hw:Centered V)(he:Centered E):
 ∃ z:ℤ,256*Q v X Y Z V E=(z:ℚ):=by
 obtain ⟨u,hu,hU⟩:=cU v
 obtain ⟨x,hx,hX⟩:=hx
 obtain ⟨y,hy,hY⟩:=hy
 obtain ⟨z,hz,hZ⟩:=hz
 obtain ⟨w,hw,hW⟩:=hw
 obtain ⟨e,he,hE⟩:=he
 let P:=Jphys v X Y Z V E
 let R:JState W 4:=⟨u,e,x,y,z,w⟩
 have hp:JRel (scalar (1/2:ℚ)) 1 4 P R:=by
  refine ⟨hU,?_,?_,?_,?_,?_⟩ <;> simp only [P,Jphys,R,one_pow,one_smul] <;> assumption
 have hm:JMem intOrder 4 R:=⟨hu,he,hx,hy,hz,hw⟩
 exact actualQ_scaled_int v P R hp hm
lemma b_int (v:Fin 137→ℤ):∃ z:ℤ,b v=(z:ℚ):=cNu v _ (cW0 v)
lemma bU_int (v:Fin 137→ℤ):∃ z:ℤ,bU v=(z:ℚ):=cNu v _ (cScale u (unit_mem 1) _ (cW0 v))
lemma bI_int (v:Fin 137→ℤ):∃ z:ℤ,bI v=(z:ℚ):=cNu v _ (cScale ii (unit_mem 3) _ (cW0 v))
lemma eI_int (v:Fin 137→ℤ):∃ z:ℤ,eI v=(z:ℚ):=by
 have h:=cScale ii (unit_mem 3) _ (cW0 v)
 exact cQ v _ _ _ _ _ h h (cW0 v) (cScale (-1) (intOrder.neg_mem intOrder.one_mem) _ (cW0 v)) cZero
lemma eU_int (v:Fin 137→ℤ):∃ z:ℤ,eU v=(z:ℚ):=by
 let h:=cW0 v
 have hu:=cScale u (unit_mem 1) _ h
 have hu2:=cScale u2 (unit_mem 2) _ h
 have h2:=cScale (2:W) (by simpa only [one_add_one_eq_two] using intOrder.add_mem intOrder.one_mem intOrder.one_mem) _ h
 exact AtlasJbaseWrap.wrapQu _ _ _ _ (cNu v _ hu) (cNu v _ h)
   (cQ v _ _ _ _ _ hu hu h hu2 cZero) (cQ v _ _ _ _ _ hu hu2 h h2 cZero)
#print axioms cQ
#print axioms b_int
#print axioms bU_int
#print axioms bI_int
#print axioms eU_int
#print axioms eI_int
end AtlasD6ActualIntegerStartup
