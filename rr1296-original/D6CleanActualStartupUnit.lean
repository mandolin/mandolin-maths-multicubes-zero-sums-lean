import D6CleanActualLowerProduct
namespace AtlasD6ActualStartupUnit
open AtlasSixBridge AtlasD6ActualSpectrumPair AtlasD6TowerRecursion AtlasD6PackedRead AtlasD6ActualSpectrumPair AtlasD6PhysicalPairLaw AtlasD6PairComplete AtlasD6PhysicalRelDown AtlasEmbed AtlasRaw137 AtlasD6CubicFirst AtlasD6ActualSpectrumPair
def unitOld (i:Fin 6):Fin 6→ℚ:=fun j=>if j=i then 1 else 0
noncomputable def u:W:=enc (unitOld 1)
noncomputable def u2:W:=enc (unitOld 2)
noncomputable def ii:W:=enc (unitOld 3)
lemma u_sq:u*u=u2 := by
 unfold u u2
 rw [←enc_mul]
 congr 1;funext i;fin_cases i <;> decide +kernel
lemma u_cube:u*u2=2 := by
 unfold u u2
 rw [←enc_mul]
 have H:AtlasSix.mul (unitOld 1) (unitOld 2)=(2:ℚ)•AtlasSix.one6 := by
   funext i;fin_cases i <;> decide +kernel
 rw [H,enc_smul,enc_one,mul_one]
 change scalarHom (2:ℚ)=(2:W)
 exact map_natCast scalarHom 2
lemma ii_sq:ii*ii= -1 := by
 unfold ii
 rw [←enc_mul]
 have H:AtlasSix.mul (unitOld 3) (unitOld 3)=(-1:ℚ)•AtlasSix.one6 := by
   funext i;fin_cases i <;> decide +kernel
 rw [H,enc_smul,enc_one,mul_one]
 change scalarHom (-1:ℚ)=(-1:W)
 rw [map_neg,map_one]
variable {B:Type*}[CommRing B]
theorem unit_rel {d:Nat→W}{f:W→+*B}(h:TapeHom d 4 f)(U X:Fin 16→W):
 let R:=fun X Y Z V=>relRead h (⟨U,0,X,Y,Z,V⟩:D6Tag1DnormActual.JState W 4)
 R (u•X) (u•X) X (u2•X) ∧ R (u•X) (u2•X) X ((2:W)•X) ∧ R (ii•X) (ii•X) X ((-1:W)•X) := by
 dsimp only
 refine ⟨?_,?_,?_⟩
 · apply rel_intro h
   simp only [h.read_smul,read_zero,mul_zero]
   have hh:=congrArg f u_sq
   rw [map_mul] at hh
   linear_combination h.read X^2*hh
 · apply rel_intro h
   simp only [h.read_smul,read_zero,mul_zero,map_ofNat]
   have hh:=congrArg f u_cube
   rw [map_mul,map_ofNat] at hh
   linear_combination h.read X^2*hh
 · apply rel_intro h
   simp only [h.read_smul,read_zero,mul_zero,map_neg,map_one]
   have hh:=congrArg f ii_sq
   rw [map_mul,map_neg,map_one] at hh
   linear_combination h.read X^2*hh
noncomputable def actual_unit_rel (v:Fin 137→ℤ) :=
 unit_rel (packFour (normInputs (embed v)).2.1 fBase) (Uphys v) (w0 v)
noncomputable def cub1 (v:Fin 137→ℤ) :=
 actualPairLaw v (u•w0 v) (u•w0 v) (w0 v) (u2•w0 v) 0 (actual_unit_rel v).1
noncomputable def cub2 (v:Fin 137→ℤ) :=
 actualPairLaw v (u•w0 v) (u2•w0 v) (w0 v) ((2:W)•w0 v) 0 (actual_unit_rel v).2.1
noncomputable def gauss (v:Fin 137→ℤ) :=
 actualPairLaw v (ii•w0 v) (ii•w0 v) (w0 v) ((-1:W)•w0 v) 0 (actual_unit_rel v).2.2
#print axioms cub1
#print axioms cub2
#print axioms gauss
end AtlasD6ActualStartupUnit