import D6SourceCoefficientGammaFromStartupLine
set_option linter.all false
namespace D6RationalSpectralAST
open AtlasPolynomialLift
variable {A B:Type*}[CommRing A][CommRing B]
def pairMap (f:A→+*B)(p:A×A):B×B:=(f p.1,f p.2)
theorem pmul_map (f:A→+*B)(r:A)(p q:A×A):
 pairMap f (AtlasPolynomialLift.pmul r p q)=AtlasPolynomialLift.pmul (f r) (pairMap f p) (pairMap f q):=by
 simp [pairMap,AtlasPolynomialLift.pmul]
theorem total_map (f:A→+*B)(r:A)(p:A×A):
 f (AtlasPolynomialLift.total r p)=AtlasPolynomialLift.total (f r) (pairMap f p):=by
 simp [pairMap,AtlasPolynomialLift.total]
theorem trace_map (f:A→+*B)(r c b a:A)(n:Nat):
 pairMap f (AtlasPolynomialLift.trace r c b a n)=AtlasPolynomialLift.trace (f r) (f c) (f b) (f a) n:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   obtain _|_|_|n:=n
   · simp [pairMap,AtlasPolynomialLift.trace,map_ofNat]
   · simp [pairMap,AtlasPolynomialLift.trace]
   · simp [pairMap,AtlasPolynomialLift.trace,map_ofNat]
   · have h0:=ih n (by omega)
     have h1:=ih (n+1) (by omega)
     have h2:=ih (n+2) (by omega)
     rw [AtlasPolynomialLift.trace,AtlasPolynomialLift.trace]
     simp only [pairMap,map_add,map_sub,map_mul]
     rw [total_map,total_map,h0,h1]
     have hf:=congrArg Prod.fst h2
     have hs:=congrArg Prod.snd h2
     simp only [pairMap] at hf hs
     rw [hf,hs]
theorem tr4_map (f:A→+*B)(r:A)(c b a:Fin 4→A)(n:Nat):
 pairMap f (AtlasPolynomialLift.tr4 r c b a n)=AtlasPolynomialLift.tr4 (f r) (f∘c) (f∘b) (f∘a) n:=by
 simp only [AtlasPolynomialLift.tr4,pmul_map,trace_map,Function.comp_apply]
 simp [pairMap]
theorem newt_map (f:A→+*B)(v:Nat→A)(r:A)(tr:Nat→A×A)(n:Nat):
 pairMap f (AtlasPolynomialLift.newt v r tr n)=AtlasPolynomialLift.newt (f∘v) (f r) (pairMap f∘tr) n:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   by_cases hn:n=0
   · subst n; simp [AtlasPolynomialLift.newt,pairMap]
   · rw [AtlasPolynomialLift.newt,AtlasPolynomialLift.newt]
     simp only [hn,↓reduceDIte,pairMap,map_mul,map_sum,map_pow,map_neg,map_one,Function.comp_apply]
     congr 1
     · congr 1
       apply Finset.sum_congr rfl
       intro j hj
       have H:=congrArg Prod.fst (ih (n-(j.val+1)) (by omega))
       simp only [pairMap] at H
       rw [H]
     · congr 1
       apply Finset.sum_congr rfl
       intro j hj
       have H:=ih (n-(j.val+1)) (by omega)
       have P:=congrArg Prod.snd (pmul_map f r (AtlasPolynomialLift.newt v r tr (n-(j.val+1))) (tr (j.val+1)))
       simp only [pairMap] at P H
       rw [P,H]
theorem spectral_pair_map (f:A→+*B)(v:Nat→A)(r:A)(c b a:Fin 4→A)(n:Nat):
 pairMap f (AtlasPolynomialLift.newt v r (AtlasPolynomialLift.tr4 r c b a) n)=
 AtlasPolynomialLift.newt (f∘v) (f r) (AtlasPolynomialLift.tr4 (f r) (f∘c) (f∘b) (f∘a)) n:=by
 rw [newt_map]
 congr 1
 funext k
 exact tr4_map f r c b a k
#print axioms trace_map
#print axioms spectral_pair_map
end D6RationalSpectralAST




