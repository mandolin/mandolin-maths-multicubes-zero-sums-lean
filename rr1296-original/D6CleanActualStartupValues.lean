import D6CleanActualStartupUnit
namespace AtlasD6ActualStartupValues
open AtlasD6ActualStartupUnit AtlasD6ActualSpectrumPair AtlasD6PhysicalPairLaw AtlasD6NuLinear AtlasSixBridge
noncomputable def b (v:Fin 137→ℤ):ℚ:=16*Nu v (w0 v)
noncomputable def bU (v:Fin 137→ℤ):ℚ:=16*Nu v (u•w0 v)
noncomputable def bI (v:Fin 137→ℤ):ℚ:=16*Nu v (ii•w0 v)
noncomputable def eU (v:Fin 137→ℤ):ℚ:=4096*(Nu v (u•w0 v)*Q v (u•w0 v) (u•w0 v) (w0 v) (u2•w0 v) 0+
 Nu v (w0 v)*Q v (u•w0 v) (u2•w0 v) (w0 v) ((2:W)•w0 v) 0)
noncomputable def eI (v:Fin 137→ℤ):ℚ:=256*Q v (ii•w0 v) (ii•w0 v) (w0 v) ((-1:W)•w0 v) 0
lemma nu_two (v:Fin 137→ℤ)(X:Fin 16→W):Nu v ((2:W)•X)=2*Nu v X := by
 have H:scalar (2:ℚ)=(2:W):=by change scalarHom (2:ℚ)=(2:W); exact map_natCast scalarHom 2
 rw [←H]
 exact nu_scale v _ X 2
lemma nu_neg (v:Fin 137→ℤ)(X:Fin 16→W):Nu v ((-1:W)•X)= -1*Nu v X := by
 have H:scalar (-1:ℚ)=(-1:W):=by change scalarHom (-1:ℚ)=_;rw [map_neg,map_one]
 rw [←H]
 exact nu_scale v _ X (-1)
lemma cubic_join (b a c q Q1 Q2:ℚ)(h1:a*a-b*c=q*Q1)(h2:a*c-b*(2*b)=q*Q2):
 (16*a)^3-2*(16*b)^3=q*(4096*(a*Q1+b*Q2)) := by
 linear_combination 4096*a*h1+4096*b*h2
lemma gauss_join (b a q Q:ℚ)(h:a*a-b*(-1*b)=q*Q):
 (16*a)^2+(16*b)^2=q*(256*Q) := by linear_combination 256*h
theorem bUlaw (v:Fin 137→ℤ):bU v^3-2*b v^3=qphys v*eU v := by
 have h1:=cub1 v
 have h2:=cub2 v
 change Nu v (u•w0 v)*Nu v (u•w0 v)-Nu v (w0 v)*Nu v (u2•w0 v)=qphys v*Q v (u•w0 v) (u•w0 v) (w0 v) (u2•w0 v) 0 at h1
 change Nu v (u•w0 v)*Nu v (u2•w0 v)-Nu v (w0 v)*Nu v ((2:W)•w0 v)=qphys v*Q v (u•w0 v) (u2•w0 v) (w0 v) ((2:W)•w0 v) 0 at h2
 rw [nu_two] at h2
 exact cubic_join _ _ _ _ _ _ h1 h2
theorem bIlaw (v:Fin 137→ℤ):bI v^2+b v^2=qphys v*eI v := by
 have h:=gauss v
 change Nu v (ii•w0 v)*Nu v (ii•w0 v)-Nu v (w0 v)*Nu v ((-1:W)•w0 v)=qphys v*Q v (ii•w0 v) (ii•w0 v) (w0 v) ((-1:W)•w0 v) 0 at h
 rw [nu_neg] at h
 exact gauss_join _ _ _ _ h
#print axioms bUlaw
#print axioms bIlaw
end AtlasD6ActualStartupValues