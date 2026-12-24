import D6SourceMultiGeneralLowerRead
import D6SourceGeneralLabelGuard
import D6SourceMultiUpperCursor
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6PolyEmbed364 AtlasD6PortMap AtlasD6SourceRootRelabel AtlasD6ActualNeutral
open D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral Polynomial GammaActualAllFixedNat
noncomputable section
abbrev MultiRaw (m:Nat):= (Fin m×Fin 364) ⊕ Fin (57+44*m)
abbrev MultiPP (m:Nat):=MvPolynomial (MultiRaw m) ℚ
def localRawRename {m:Nat}(i:Fin m):PP→+*MultiPP m:=(MvPolynomial.rename (fun j:Fin 364=>(Sum.inl (i,j):MultiRaw m))).toRingHom
def localRawRead {m:Nat}(v:MultiRaw m→ℤ)(i:Fin m):Fin 364→ℤ:=fun j=>v (Sum.inl (i,j))
def multiEv {m:Nat}(v:MultiRaw m→ℤ):MultiPP m→+*ℚ:=MvPolynomial.eval (fun j=>(v j:ℚ))
theorem multiEv_rename {m:Nat}(v:MultiRaw m→ℤ)(i:Fin m):
 (multiEv v).comp (localRawRename i)=ev (localRawRead v i):=by
 ext j
 · simp [multiEv,localRawRename,ev]
 · change multiEv v (MvPolynomial.rename (fun j:Fin 364=>(Sum.inl (i,j):MultiRaw m)) (MvPolynomial.X j))=ev (localRawRead v i) (MvPolynomial.X j)
   rw [MvPolynomial.rename_X]
   simp [multiEv,localRawRead,ev]
lemma portMap_comp_multi {I A B C:Type*}[Fintype I][CommRing A][CommRing B][CommRing C][Nontrivial A][Nontrivial B][Nontrivial C]
 (f:A→+*B)(g:B→+*C)(p:Port I A):
 portMap g (portMap f p)=portMap (g.comp f) p:=rfl
lemma portRelabel_map_comm {I J A B:Type*}[Fintype I][Fintype J][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
 (f:A→+*B)(e:I↪J)(p:Port I A):portMap f (portRelabel e p)=portRelabel e (portMap f p):=rfl
theorem multiPe_read {I A K:Type*}[Fintype I][CommRing A][Field K][CharZero K](φ:A→+*K)(d:I→A)(negate:Bool):
 let e:=intPhase negate
 crtTapePoly φ d (![pConst 0,pConst (e^5:A),pConst (45*(e^4:A)),pConst (1080*(e^3:A)),pConst (14580*(e^2:A)),pConst (104976*(e:A)),pConst 314928])=
 GammaActualUpperPE.Pe (intPhase negate:K):=by
 cases negate <;> (simp [crtTapePoly,polyOf,Fin.sum_univ_succ,intPhase,value_const,map_ofNat,map_mul,map_pow,map_neg,GammaActualUpperPE.Pe,C_ofNat] <;> ring)
#print axioms multiEv_rename
#print axioms multiPe_read
end
end AtlasD6SourceMultiCRT
