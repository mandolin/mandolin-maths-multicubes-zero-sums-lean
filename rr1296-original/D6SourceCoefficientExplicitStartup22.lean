import D6SourceCoefficientExplicitAtlas75
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6FourMap D6ActualAtlasJoin AtlasD6SevenActual
open D6Tag1CofactorPoint D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def explicitStart22:Start LocalPI:=
 let p:FourLowerPorts LocalPI:=⟨fun j=>pConst (ratIntExtract ((pointsP.x j).num)),fun j=>pConst (ratIntExtract ((pointsP.y j).num)),fun j=>pConst (ratIntExtract ((pointsP.z j).num)),fun j=>pConst (ratIntExtract ((pointsP.E j).num))⟩
 ⟨fun j=>MvPolynomial.X j,ratIntExtract pQ364,ratIntExtract pB364,ratIntExtract pBU364,ratIntExtract pBI364,ratIntExtract peU364,ratIntExtract peI364,p⟩
theorem localCoeffExtract_exact (p:PP)(h:hasIntegralCoeffs p):localCoeffCast (ratIntExtract p)=p:=ratIntExtract_exact p h
theorem explicitStart22_exact:mapStart localCoeffCast explicitStart22=labelStartP:=by
 let p:FourLowerPorts LocalPI:=⟨fun j=>pConst (ratIntExtract ((pointsP.x j).num)),fun j=>pConst (ratIntExtract ((pointsP.y j).num)),fun j=>pConst (ratIntExtract ((pointsP.z j).num)),fun j=>pConst (ratIntExtract ((pointsP.E j).num))⟩
 have hr:localCoeffCast∘(fun j:Fin 364=>MvPolynomial.X j)=rawP:=by funext j;simp [localCoeffCast,rawP]
 have hpx:portMap localCoeffCast∘p.x=pointsP.x:=by
   funext j
   rw [pointsP_const_x]
   change portMap localCoeffCast (pConst (ratIntExtract ((pointsP.x j).num)))=_
   rw [const_map,localCoeffExtract_exact _ (point_xyz_coeff j).1]
 have hpy:portMap localCoeffCast∘p.y=pointsP.y:=by
   funext j
   rw [pointsP_const_y]
   change portMap localCoeffCast (pConst (ratIntExtract ((pointsP.y j).num)))=_
   rw [const_map,localCoeffExtract_exact _ (point_xyz_coeff j).2.1]
 have hpz:portMap localCoeffCast∘p.z=pointsP.z:=by
   funext j
   rw [pointsP_const_z]
   change portMap localCoeffCast (pConst (ratIntExtract ((pointsP.z j).num)))=_
   rw [const_map,localCoeffExtract_exact _ (point_xyz_coeff j).2.2]
 have hpe:portMap localCoeffCast∘p.E=pointsP.E:=by
   funext j
   rw [pointsP_const_E]
   change portMap localCoeffCast (pConst (ratIntExtract ((pointsP.E j).num)))=_
   rw [const_map,localCoeffExtract_exact _ (point_E_coeff j)]
 have hp:portFourMap localCoeffCast p=pointsP:=by
   cases hpt:pointsP
   rw [hpt] at hpx hpy hpz hpe
   unfold portFourMap
   rw [hpx,hpy,hpz,hpe]
 unfold explicitStart22 mapStart labelStartP
 change Start.mk (localCoeffCast∘(fun j=>MvPolynomial.X j)) (localCoeffCast (ratIntExtract pQ364)) (localCoeffCast (ratIntExtract pB364)) (localCoeffCast (ratIntExtract pBU364)) (localCoeffCast (ratIntExtract pBI364)) (localCoeffCast (ratIntExtract peU364)) (localCoeffCast (ratIntExtract peI364)) (portFourMap localCoeffCast p)=_
 rw [hr,localCoeffExtract_exact _ coeff_pQ364,localCoeffExtract_exact _ coeff_pB364,localCoeffExtract_exact _ coeff_pBU364,localCoeffExtract_exact _ coeff_pBI364,localCoeffExtract_exact _ coeff_peU364,localCoeffExtract_exact _ coeff_peI364,hp]
def mixedCoeffFromStartup {m:Nat}(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):MultiPI m×MultiPI m×MultiPI m×MultiPI m×MultiPI m:=
 mixedOutFromStarts (fun i=>mapStart (localRawRenameI i) explicitStart22) (fun j=>MvPolynomial.X (Sum.inr j)) z x T L negate sg wt
theorem mixedCoeffFromStartup_exact {m:Nat}(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):
 tupleMap coefficientCast (mixedCoeffFromStartup z x T L negate sg wt)=mixedOutSourceP z x T L negate sg wt:=by
 unfold mixedCoeffFromStartup
 rw [mixedOutFromStarts_map coefficientCast (reflect_injective _ coefficientCast_injective)]
 have hstart:mapStart coefficientCast∘(fun i:Fin m=>mapStart (localRawRenameI i) explicitStart22)=(fun i:Fin m=>mapStart (localRawRename i) labelStartP):=by
   funext i
   rw [Function.comp_apply,mapStart_comp',localCoeffRename_comm,←mapStart_comp',explicitStart22_exact]
 have hr:coefficientCast∘(fun j:Fin (57+44*m)=>MvPolynomial.X (Sum.inr j):Fin (57+44*m)→MultiPI m)=rawUpperP (m:=m):=by funext i;simp [coefficientCast,rawUpperP]
 rw [hstart,hr,mixedFromRenamed_sourceP]
theorem tupleMap_injective_coeff {m:Nat}:Function.Injective (tupleMap (coefficientCast (m:=m))) :=by
 intro a b h
 apply Prod.ext
 · exact coefficientCast_injective (congrArg Prod.fst h)
 · apply Prod.ext
   · exact coefficientCast_injective (congrArg (fun o=>o.2.1) h)
   · apply Prod.ext
     · exact coefficientCast_injective (congrArg (fun o=>o.2.2.1) h)
     · apply Prod.ext
       · exact coefficientCast_injective (congrArg (fun o=>o.2.2.2.1) h)
       · exact coefficientCast_injective (congrArg (fun o=>o.2.2.2.2) h)
theorem mixedCoeffFromStartup_eq {m:Nat}(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):
 mixedCoeffFromStartup z x T L negate sg wt=mixedCoeffExplicit z x T L negate sg wt:=by
 apply tupleMap_injective_coeff
 rw [mixedCoeffFromStartup_exact,mixedCoeffExplicit_exact]
def gamma364FromStartup (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout):LocalPI×LocalPI×LocalPI×LocalPI×LocalPI:=
 tupleMap (gamma364CoeffSubst zero) (mixedCoeffFromStartup (fun _:Fin 1=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1))
theorem gamma364FromStartup_eq (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout):
 gamma364FromStartup zero x T L=gamma364CoeffExplicit zero x T L:=by
 unfold gamma364FromStartup gamma364CoeffExplicit
 rw [mixedCoeffFromStartup_eq]
#print axioms explicitStart22_exact
#print axioms mixedCoeffFromStartup_exact
#print axioms gamma364FromStartup_eq
end
end AtlasD6SourceMultiCRT

