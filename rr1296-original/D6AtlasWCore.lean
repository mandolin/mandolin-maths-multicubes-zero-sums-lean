import D6AtlasSpectralInt
import D6FSpectrum
namespace AtlasCofSpectral
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K:Type*} [Field K] [CharZero K]
def pair (p:Pair K):K×K :=(p.lo,p.hi)
lemma pair_mul (r:K)(p q:Pair K):pair (mul r p q)=AtlasSpectral.pmul r (pair p) (pair q) := rfl
lemma pair_reg (r:K)(f:Fact K)(n:Nat):
 ((pair (trReg r f n).1,pair (trReg r f n).2.1,pair (trReg r f n).2.2))=
 (AtlasSpectral.trace r f.c f.B f.a n,AtlasSpectral.trace r f.c f.B f.a (n+1),AtlasSpectral.trace r f.c f.B f.a (n+2)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have h0:=congrArg Prod.fst ih
    have h1:=congrArg (fun v=>v.2.1) ih
    have h2:=congrArg (fun v=>v.2.2) ih
    dsimp only at h0 h1 h2
    simp only [trReg,h1,h2]
    change (_,_,pair (trStep r f (trReg r f n).1 (trReg r f n).2.1 (trReg r f n).2.2))=_
    congr 2
    change (f.c*(pair (trReg r f n).2.2).1,f.c*(pair (trReg r f n).2.2).2-f.B*AtlasSpectral.tot r (pair (trReg r f n).2.1)+f.a*AtlasSpectral.tot r (pair (trReg r f n).1))=_
    rw [h0,h1,h2]
    rfl
lemma pair_trace (r:K)(f:Fact K)(n:Nat) : pair (traceAt r f n)=AtlasSpectral.trace r f.c f.B f.a n := by
  obtain _|_|n:=n
  · simp [traceAt,pair,AtlasSpectral.trace]
  · simp [traceAt,pair,AtlasSpectral.trace]
  · have h:=congrArg (fun v=>v.2.2) (pair_reg r f n)
    simpa [traceAt] using h
lemma pair_trace4 (r:K)(fs:Fin 4→Fact K)(n:Nat) :
 pair (trace4 r fs n)=AtlasSpectral.tr4 r (fun j=>(fs j).c) (fun j=>(fs j).B) (fun j=>(fs j).a) n := by
  simp only [trace4,AtlasSpectral.tr4,pair_mul,pair_trace]
  rfl
lemma pair_newton (r:K)(tr:Nat→Pair K)(n:Nat):
  pair (newtonReg r tr n)=AtlasSpectral.newton r (pair∘tr) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn:n=0
    · subst n; simp [newtonReg,AtlasSpectral.newton,pair]
    · rw [newtonReg,AtlasSpectral.newton]
      simp only [hn,↓reduceDIte,divP,sumP,scale,pair]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl; intro j _
        have H:=congrArg Prod.fst (ih (n-(j.val+1)) (by omega))
        simp [mul,AtlasSpectral.pmul,pair,Function.comp_def] at H ⊢
        rw [H]
        exact Or.inl rfl
      · congr 1
        apply Finset.sum_congr rfl; intro j _
        have H0:=congrArg Prod.fst (ih (n-(j.val+1)) (by omega))
        have H1:=congrArg Prod.snd (ih (n-(j.val+1)) (by omega))
        simp [mul,AtlasSpectral.pmul,pair,Function.comp_def] at H0 H1 ⊢
        rw [H0,H1]
lemma spectral_actual_same (r:K)(fs:Fin 4→Fact K)(n:Nat):
    tot r (newtonReg r (trace4 r fs) n)=AtlasSpectral.actualE r (fun j=>(fs j).c) (fun j=>(fs j).B) (fun j=>(fs j).a) n := by
  change AtlasSpectral.tot r (pair (newtonReg r (trace4 r fs) n))=_
  rw [pair_newton]
  unfold AtlasSpectral.actualE
  congr 2
  funext j
  exact pair_trace4 r fs j
#print axioms pair_reg
#print axioms pair_newton
#print axioms spectral_actual_same
def fcast (f:Fact ℤ):Fact ℚ := ⟨f.c,f.B,f.a,f.d⟩
lemma moment_cast (r:ℤ)(f:Fact ℤ)(n:Nat):
  let t := momentState r f n
  ((t.1:ℚ),(t.2.1:ℚ),(t.2.2:ℚ)) = momentState (r:ℚ) (fcast f) n := by
  induction n with
  | zero => simp [momentState,fcast]
  | succ n ih =>
    dsimp only at ih ⊢
    have h0:=congrArg Prod.fst ih
    have h1:=congrArg (fun x=>x.2.1) ih
    have h2:=congrArg (fun x=>x.2.2) ih
    dsimp only at h0 h1 h2
    simp only [momentState,Int.cast_add,Int.cast_sub,Int.cast_mul,h0,h1,h2,fcast]
lemma momAt_cast (r:ℤ)(f:Fact ℤ)(n:Nat) :
  ((momAt r f n:ℤ):ℚ)=momAt (r:ℚ) (fcast f) n := by
  unfold momAt
  split
  · simp
  · split
    · simp
    · exact congrArg (fun v=>v.2.2) (moment_cast r f (n-2))
lemma momProduct_cast (r:ℤ)(fs:Fin 4→Fact ℤ)(k:Fin 5)(n:Nat) :
  ((momProduct r fs k n:ℤ):ℚ)=momProduct (r:ℚ) (fun j=>fcast (fs j)) k n := by
  simp [momProduct,Int.cast_mul,Int.cast_pow,Int.cast_prod,momAt_cast]
lemma physicalW_int (r:ℤ)(fs:Fin 4→Fact ℤ)(k:Fin 5)(t:Fin 81) :
  ∃ z:ℤ,(z:ℚ)=physicalW (r:ℚ) (fun j=>fcast (fs j)) k t := by
  have H (j:Fin (t.val+1)) : ∃ z:ℤ,(z:ℚ)=tot (r:ℚ) (newtonReg (r:ℚ) (trace4 (r:ℚ) (fun j=>fcast (fs j))) (t.val-j.val)) := by
    rw [spectral_actual_same]
    exact AtlasFormalR.e_integer_all r (fun j=>(fs j).c) (fun j=>(fs j).B) (fun j=>(fs j).a) _
  choose z hz using H
  refine ⟨∑ j:Fin (t.val+1),momProduct r fs k j.val*z j,?_⟩
  simp only [physicalW,Int.cast_sum,Int.cast_mul,momProduct_cast,hz]
#print axioms physicalW_int
end AtlasCofSpectral
