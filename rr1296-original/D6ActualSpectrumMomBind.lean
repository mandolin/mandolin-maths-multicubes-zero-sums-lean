import D6ActualRootMom
import D6FSpectrum
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K]
theorem physical_momentState_roots (R a b c : K) (f : Fact K) (n : Nat)
    (hc : f.c=a+b+c) (hB : R*f.B=a*b+a*c+b*c) (hA : R*f.a=a*b*c)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    momentState R f n=(rootMom a b c n,rootMom a b c (n+1),rootMom a b c (n+2)) := by
  induction n with
  | zero =>
    obtain ⟨h0,h1,h2⟩ := rootMom_start a b c hab hac hbc
    simp [momentState,h0,h1,h2,hc]
  | succ n ih =>
    rw [momentState,ih]
    simp only [hc,hB,hA]
    congr 2
    exact (rootMom_step a b c n).symm
theorem physical_momAt_roots (R a b c : K) (f : Fact K) (n : Nat)
    (hc : f.c=a+b+c) (hB : R*f.B=a*b+a*c+b*c) (hA : R*f.a=a*b*c)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    momAt R f n=rootMom a b c n := by
  obtain ⟨h0,h1,_⟩ := rootMom_start a b c hab hac hbc
  cases n with
  | zero => simpa [momAt] using h0.symm
  | succ n =>
    cases n with
    | zero => simpa [momAt] using h1.symm
    | succ n =>
      have hs := physical_momentState_roots R a b c f n hc hB hA hab hac hbc
      simpa [momAt] using congrArg (fun (x : K×K×K)=>x.2.2) hs
#print axioms physical_momAt_roots
end D6ActualJbase

