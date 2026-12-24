import D6SourceMixedCoefficientLift
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6UniversalStart AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap
open D6FormalActualPorts D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
abbrev LocalPI := MvPolynomial (Fin 364) ℤ
def localCoeffCast : LocalPI→+*PP:=MvPolynomial.map castQ
def localRawRenameI {m:Nat}(i:Fin m):LocalPI→+*MultiPI m:=
 (MvPolynomial.rename (fun j:Fin 364=>(Sum.inl (i,j):MultiRaw m))).toRingHom
theorem mapStart_comp' {A B C:Type*}[CommRing A][CommRing B][CommRing C][Nontrivial A][Nontrivial B][Nontrivial C]
 (f:A→+*B)(g:B→+*C)(s:Start A):mapStart g (mapStart f s)=mapStart (g.comp f) s:=rfl
theorem localCoeffRename_comm {m:Nat}(i:Fin m):
 coefficientCast.comp (localRawRenameI i)=(localRawRename i).comp localCoeffCast:=by
 ext j
 · simp [coefficientCast,localRawRenameI,localRawRename,localCoeffCast]
 · simp [coefficientCast,localRawRenameI,localRawRename,localCoeffCast]
theorem mixedCoefficientLift_single_start {m:Nat}(s:Start LocalPI)
 (h:mapStart localCoeffCast s=labelStartP)
 (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):
 ∃o:MultiPI m×MultiPI m×MultiPI m×MultiPI m×MultiPI m,
 tupleMap coefficientCast o=mixedOutSourceP z x T L negate sg wt:=by
 apply mixedCoefficientLift_from_start (fun i=>mapStart (localRawRenameI i) s)
 intro i
 rw [mapStart_comp',localCoeffRename_comm,←mapStart_comp',h]
#print axioms localCoeffRename_comm
#print axioms mixedCoefficientLift_single_start
end
end AtlasD6SourceMultiCRT
