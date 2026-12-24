import D6SourceSevenActual149Forward
import D6SourceAtlasLiteralCorrected
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SevenActual AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel D6ActualAtlasJoin
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def atlas75Low2A : Fin 5→Nat:=![0,1,2,2,3]
def atlas75Low2Neg : Fin 5→Bool:=![true,false,false,true,true]
def atlas75Old (i:Fin 75):Nat:=
 if h:i.val<60 then 3*(2*(4*atlas75Low2A ⟨i.val/12,by omega⟩+(i.val/3)%4)+(if atlas75Low2Neg ⟨i.val/12,by omega⟩ then 1 else 0))+i.val%3
 else 96+i.val-60
def atlas75OldLiteral:Fin 75→Nat:=![3,4,5,9,10,11,15,16,17,21,22,23,24,25,26,30,31,32,36,37,38,42,43,44,48,49,50,54,55,56,60,61,62,66,67,68,51,52,53,57,58,59,63,64,65,69,70,71,75,76,77,81,82,83,87,88,89,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110]
theorem atlas75Old_exact (i:Fin 75):atlas75Old i=atlas75OldLiteral i:=by revert i;decide +kernel
theorem atlas75Old_inj : Function.Injective atlas75Old:=by
 intro i j h
 have H:∀ a b:Fin 75,atlas75OldLiteral a=atlas75OldLiteral b→a=b:=by decide +kernel
 exact H i j (by simpa only [atlas75Old_exact] using h)
def atlas75Pack (v:Fin 490→ℤ)(i:Fin 513):ℤ:=
 if h:i.val<338 then v ⟨i.val,by omega⟩ else if i.val<360 then 0 else if h2:i.val<512 then v ⟨i.val-22,by omega⟩ else 1
def atlas75Gamma (v:Fin 490→ℤ):Fin 364→ℤ:=fun j=>atlas75Pack v ⟨j.val,by omega⟩
def atlas75Tail (v:Fin 490→ℤ):Fin 149→ℤ:=fun j=>atlas75Pack v ⟨364+j.val,by omega⟩
theorem atlas75Tail_scale (v:Fin 490→ℤ):atlas75Tail v 148=1:=by simp [atlas75Tail,atlas75Pack]
def atlas75Tag (i:Fin 60):Fin 16:=
 ⟨4*atlas75Low2A ⟨i.val/12,by omega⟩+(i.val/3)%4,by
   have h:∀j:Fin 5,atlas75Low2A j<4:=by decide
   have:=h ⟨i.val/12,by omega⟩;omega⟩
def atlas75Pos (i:Fin 60):Bool:= !(atlas75Low2Neg ⟨i.val/12,by omega⟩)
def atlas75Ord (i:Fin 60):Fin 3:=⟨i.val%3,by omega⟩
def atlas75Order3 : Fin 3→Fin 5→Fin 5 := ![![0,3,4,1,2],![3,0,4,1,2],![3,4,0,1,2]]
def atlas75Order15 : Fin 15→Fin 5→Fin 5 :=
 ![![4,0,1,2,3],![4,0,2,1,3],![4,0,2,3,1],![0,4,1,2,3],![0,4,2,1,3],![0,4,2,3,1],![0,1,4,2,3],![0,2,4,1,3],![0,2,4,3,1],![0,1,2,4,3],![0,2,1,4,3],![0,2,3,4,1],![0,1,2,3,4],![0,2,1,3,4],![0,2,3,1,4]]
def atlas75Unpermute (o:Fin 3)(x:Fin 5→ℤ):Fin 5→ℤ:=fun i=>x (atlas75Order3 o i)
def atlas75Line (o:Fin 15)(x y:ℤ):Fin 5→ℤ:=fun i=> (![x,-x,y,-y,0]:Fin 5→ℤ) (atlas75Order15 o i)
theorem atlas75Unpermute_cube (o:Fin 3)(x:Fin 5→ℤ):cube (atlas75Unpermute o x)=cube x:=by
 fin_cases o <;> simp [cube,atlas75Unpermute,atlas75Order3,Fin.sum_univ_succ] <;> ring
theorem atlas75Line_cube (o:Fin 15)(x y:ℤ):cube (atlas75Line o x y)=0:=by
 fin_cases o <;> simp [cube,atlas75Line,atlas75Order15,Fin.sum_univ_succ] <;> ring
def atlas75Stage (i:Fin 60)(g:Quad ℤ)(h:err g=0)(tail:Fin 149→ℤ):Fin 5→ℤ:=
 atlas75Unpermute (atlas75Ord i) (sgActualSeven149 g.n g.h g.s g.z g.q tail (sub_eq_zero.mp h) (atlas75Tag i) (atlas75Pos i))
theorem atlas75Stage_valid (i:Fin 60)(g:Quad ℤ)(h:err g=0)(tail:Fin 149→ℤ):cube (atlas75Stage i g h tail)=0:=by
 unfold atlas75Stage
 rw [atlas75Unpermute_cube]
 exact sgActualSeven149_valid _ _ _ _ _ _ _ _ _
theorem atlas75Stage_actual_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 60)(v:Fin 490→ℤ):
 cube (atlas75Stage i (atlasLiteral_v2 x T L (atlas75Gamma v)) (atlasLiteral_v2_valid φ U I W hu hi hw hw' x T L basis (atlas75Gamma v)) (atlas75Tail v))=0:=
 atlas75Stage_valid _ _ _ _
#print axioms atlas75Old_exact
#print axioms atlas75Old_inj
#print axioms atlas75Tail_scale
#print axioms atlas75Unpermute_cube
#print axioms atlas75Line_cube
#print axioms atlas75Stage_actual_valid
end
end AtlasD6SourceMultiCRT
