import D6FSpectrum
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {A B : Type*} [CommRing A] [CommRing B]
def mapFact (φ : A→+*B) (f : Fact A) : Fact B := ⟨φ f.c,φ f.B,φ f.a,φ f.d⟩
def mapTriple (φ : A→+*B) (a : A×A×A) : B×B×B := (φ a.1,φ a.2.1,φ a.2.2)
theorem scalarReg_map (φ : A→+*B) (R : A) (f : Fact A) (n : Nat) :
    mapTriple φ (scalarReg R f n)=scalarReg (φ R) (mapFact φ f) n := by
  induction n with
  | zero =>
    have h2 : φ (2:A)=(2:B) := by simpa only [one_add_one_eq_two,map_one] using map_add φ (1:A) 1
    have h3 : φ (3:A)=(3:B) := by simpa using map_ofNat φ 3
    simp [scalarReg,mapTriple,mapFact,h2,h3]
  | succ n ih =>
    rw [scalarReg,scalarReg,←ih]
    simp [mapTriple,mapFact]
theorem momentState_map (φ : A→+*B) (R : A) (f : Fact A) (n : Nat) :
    mapTriple φ (momentState R f n)=momentState (φ R) (mapFact φ f) n := by
  induction n with
  | zero => simp [momentState,mapTriple,mapFact]
  | succ n ih =>
    rw [momentState,momentState,←ih]
    simp [mapTriple,mapFact]
theorem actual_momAt_map (φ : A→+*B) (R : A) (f : Fact A) (n : Nat) :
    φ (momAt R f n)=momAt (φ R) (mapFact φ f) n := by
  unfold momAt
  split_ifs <;> simp [←momentState_map,mapTriple]
theorem traceAt_map (φ : A→+*B) (R : A) (f : Fact A) (n : Nat) :
    φ (tot R (traceAt R f n))=tot (φ R) (traceAt (φ R) (mapFact φ f) n) := by
  unfold traceAt
  split_ifs
  · have h3 : φ (3:A)=(3:B) := by simpa using map_ofNat φ 3
    simp [tot,h3]
  · simp [tot,mapFact]
  · have e1 := congrArg (fun x : A×A×A=>x.2.2) (actual_trace_register R f (n-2))
    have e2 := congrArg (fun x : B×B×B=>x.2.2) (actual_trace_register (φ R) (mapFact φ f) (n-2))
    have e3 := congrArg (fun x : B×B×B=>x.2.2) (scalarReg_map φ R f (n-2))
    simpa [mapTriple] using (congrArg φ e1).trans (e3.trans e2.symm)
theorem actual_trace4_map (φ : A→+*B) (R : A) (fs : Fin 4→Fact A) (n : Nat) :
    φ (tot R (trace4 R fs n))=tot (φ R) (trace4 (φ R) (fun j=>mapFact φ (fs j)) n) := by
  rw [actual_trace4,actual_trace4]
  simp only [map_mul,traceAt_map]
#print axioms actual_trace4_map
#print axioms actual_momAt_map
end D6ActualJbase

