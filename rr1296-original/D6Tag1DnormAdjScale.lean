import D6Tag1DnormPhysicalAll
import D6Tag1CofActualAdj6NormFactor
namespace D6ActualJbase
open D6Tag1DnormActual Polynomial AdjoinRoot
variable {R : Type*} [CommRing R] [Nontrivial R]
abbrev WorkSix (R : Type*) [CommRing R] := AdjoinRoot (cubicMod (K:=G R))
noncomputable def sixEncode (x : Gauss6 R) : WorkSix R := cubEncode (toC x)
theorem sixEncode_mul (x y : Gauss6 R) : sixEncode (mul6 x y)=sixEncode x*sixEncode y := by
  rw [sixEncode,toC_mul,cubEncode_mul]
  rfl
theorem toG_inj : Function.Injective (toG (R:=R)) := by
  intro x y e
  exact congrArg (fun a : G R => (⟨a.re,a.im⟩ : QPair R)) e
theorem sixEncode_inj : Function.Injective (sixEncode (R:=R)) := by
  intro x y e
  have h := congrArg cubDecode e
  simp only [sixEncode,cubDecode_encode] at h
  have h0 : x.c0=y.c0 := toG_inj (congrArg Cub.c0 h)
  have h1 : x.c1=y.c1 := toG_inj (congrArg Cub.c1 h)
  have h2 : x.c2=y.c2 := toG_inj (congrArg Cub.c2 h)
  cases x
  cases y
  congr
theorem actual_norm_scale_after_source_n_out
    (t δ n : Nat→WorkSix R) (x v out : Gauss6 R) (bar H : WorkSix R)
    (I : Fin (2^4)→WorkSix R) (rs : WorkSix R)
    (hδ : ∀ i, δ i=t i^2+rs*n i)
    (hx : sixEncode x*bar=rs)
    (hV : devAt t 4 I=sixEncode x*H)
    (hv : (actualDnormNO t δ n bar 4 I H).1=sixEncode v)
    (ho : (actualDnormNO t δ n bar 4 I H).2=sixEncode out) :
    norm6 v=norm6 x*norm6 out := by
  have he := actualDnormNO_invariant t δ n (sixEncode x) bar rs hδ hx 4 I H hV
  rw [hv,ho,←sixEncode_mul] at he
  rw [sixEncode_inj he,norm6_mul]
#print axioms actual_norm_scale_after_source_n_out
end D6ActualJbase

