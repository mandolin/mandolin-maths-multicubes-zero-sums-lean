import D6SourceMixedCoefficientSingleStart
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6PortMap AtlasD6FourMap D6FormalActualPorts
open D6Tag1CofactorPoint D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient
noncomputable section
def hasIntegralCoeffs (p:PP):Prop:=∃ q:LocalPI,localCoeffCast q=p
theorem pointsP_const_x (j:Fin 4):pointsP.x j=pConst ((pointsP.x j).num):=rfl
theorem pointsP_const_y (j:Fin 4):pointsP.y j=pConst ((pointsP.y j).num):=rfl
theorem pointsP_const_z (j:Fin 4):pointsP.z j=pConst ((pointsP.z j).num):=rfl
theorem pointsP_const_E (j:Fin 4):pointsP.E j=pConst ((pointsP.E j).num):=rfl
theorem singleStartup_from_22_coeffs
 (hq:hasIntegralCoeffs pQ364)(hb:hasIntegralCoeffs pB364)(hu:hasIntegralCoeffs pBU364)(hi:hasIntegralCoeffs pBI364)
 (heu:hasIntegralCoeffs peU364)(hei:hasIntegralCoeffs peI364)
 (hx:∀j,hasIntegralCoeffs (pointsP.x j).num)(hy:∀j,hasIntegralCoeffs (pointsP.y j).num)
 (hz:∀j,hasIntegralCoeffs (pointsP.z j).num)(he:∀j,hasIntegralCoeffs (pointsP.E j).num):
 ∃s:Start LocalPI,mapStart localCoeffCast s=labelStartP:=by
 classical
 obtain ⟨q,hq⟩:=hq
 obtain ⟨b,hb⟩:=hb
 obtain ⟨u,hu⟩:=hu
 obtain ⟨i,hi⟩:=hi
 obtain ⟨eu,heu⟩:=heu
 obtain ⟨ei,hei⟩:=hei
 choose px hx using hx
 choose py hy using hy
 choose pz hz using hz
 choose pe he using he
 let p:FourLowerPorts LocalPI:=⟨fun j=>pConst (px j),fun j=>pConst (py j),fun j=>pConst (pz j),fun j=>pConst (pe j)⟩
 refine ⟨⟨fun j=>MvPolynomial.X j,q,b,u,i,eu,ei,p⟩,?_⟩
 have hr:localCoeffCast∘(fun j:Fin 364=>MvPolynomial.X j)=rawP:=by funext j;simp [localCoeffCast,rawP]
 have hpx:portMap localCoeffCast∘p.x=pointsP.x:=by
   funext j;rw [pointsP_const_x];change portMap localCoeffCast (pConst (px j))=_;rw [const_map,hx]
 have hpy:portMap localCoeffCast∘p.y=pointsP.y:=by
   funext j;rw [pointsP_const_y];change portMap localCoeffCast (pConst (py j))=_;rw [const_map,hy]
 have hpz:portMap localCoeffCast∘p.z=pointsP.z:=by
   funext j;rw [pointsP_const_z];change portMap localCoeffCast (pConst (pz j))=_;rw [const_map,hz]
 have hpe:portMap localCoeffCast∘p.E=pointsP.E:=by
   funext j;rw [pointsP_const_E];change portMap localCoeffCast (pConst (pe j))=_;rw [const_map,he]
 have hp:portFourMap localCoeffCast p=pointsP:=by
   cases hpt:pointsP
   rw [hpt] at hpx hpy hpz hpe
   unfold portFourMap
   rw [hpx,hpy,hpz,hpe]
 unfold mapStart labelStartP
 rw [hr,hq,hb,hu,hi,heu,hei,hp]
#print axioms singleStartup_from_22_coeffs
end
end AtlasD6SourceMultiCRT

