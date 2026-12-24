import D6CleanExactStageAdapter
namespace AtlasD6ActualIntegerAllInputs
open AtlasD6UniversalStart AtlasD6UniversalStage AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasD6ActualStartupValues AtlasD6ActualIntegerStartup AtlasD6ActualIntegerPoints AtlasD6ActualIntStart AtlasD6ActualCofWitness AtlasD6ActualFinalPoly AtlasD6FinalNormalMap AtlasD6ActualIntOutput AtlasD6PortMap
open D6FormalActualPorts D6Tag1ActualUpperPorts AtlasD6ExactStartAdapter AtlasD6ExactStageAdapter
noncomputable section
def Qstart (v:Fin 364→ℤ):Start ℚ:=⟨rawQ v,q v,b (v137 v),bU (v137 v),bI (v137 v),eU (v137 v),eI (v137 v),P v⟩
lemma evalStart (v:Fin 364→ℤ):mapStart (ev v) Pstart=Qstart v:=by
 unfold mapStart Pstart Qstart
 rw [evalRaw,evalq,evalb,evalbu,evalbi,evaleu,evalei,AtlasD6SupportBankMap.points_map]
lemma pointActual (v:Fin 364→ℤ)(j:Fin 4):
 AtlasJbaseWrap.IsInt ((P v).x j).num ∧ AtlasJbaseWrap.IsInt ((P v).y j).num ∧ AtlasJbaseWrap.IsInt ((P v).z j).num ∧ AtlasJbaseWrap.IsInt ((P v).E j).num := by
 exact cof_points (v137 v) j
theorem realStartInt (v:Fin 364→ℤ):∃ s:Start ℤ,mapStart castQ s=Qstart v:=by
 obtain ⟨q0,hq⟩:=q_actual_int v
 obtain ⟨b0,hb⟩:=b_int (v137 v)
 obtain ⟨u0,hu⟩:=bU_int (v137 v)
 obtain ⟨i0,hi⟩:=bI_int (v137 v)
 obtain ⟨e0,he⟩:=eU_int (v137 v)
 obtain ⟨e1,he1⟩:=eI_int (v137 v)
 choose X hX using fun j=>(pointActual v j).1
 choose Y hY using fun j=>(pointActual v j).2.1
 choose Z hZ using fun j=>(pointActual v j).2.2.1
 choose E hE using fun j=>(pointActual v j).2.2.2
 let pts:FourLowerPorts ℤ:=⟨fun j=>pConst (X j),fun j=>pConst (Y j),fun j=>pConst (Z j),fun j=>pConst (E j)⟩
 have hp:AtlasD6FourMap.portFourMap castQ pts=P v:=by
   have hx:portMap castQ∘pts.x=(P v).x:=by
    funext j
    rw [px]
    change pConst (X j:ℚ)=pConst ((P v).x j).num
    rw [hX]
   have hy:portMap castQ∘pts.y=(P v).y:=by
    funext j
    rw [py]
    change pConst (Y j:ℚ)=pConst ((P v).y j).num
    rw [hY]
   have hz:portMap castQ∘pts.z=(P v).z:=by
    funext j
    rw [pz]
    change pConst (Z j:ℚ)=pConst ((P v).z j).num
    rw [hZ]
   have he':portMap castQ∘pts.E=(P v).E:=by
    funext j
    rw [pe]
    change pConst (E j:ℚ)=pConst ((P v).E j).num
    rw [hE]
   cases p:P v
   rw [p] at hx hy hz he'
   unfold AtlasD6FourMap.portFourMap
   rw [hx,hy,hz,he']
 refine ⟨⟨v,q0,b0,u0,i0,e0,e1,pts⟩,?_⟩
 unfold mapStart Qstart
 change (Start.mk (rawQ v) (q0:ℚ) (b0:ℚ) (u0:ℚ) (i0:ℚ) (e0:ℚ) (e1:ℚ) (AtlasD6FourMap.portFourMap castQ pts))=_
 rw [←hq,←hb,←hu,←hi,←he,←he1,hp]
lemma actualOut_same (v:Fin 364→ℤ):out (Qstart v)=outQ v:=by
 rw [←evalStart,←map_out,sameOut,evalOut]
theorem tag1_actual_integer_complete (v:Fin 364→ℤ):
 ∃ o:ℤ×ℤ×ℤ×ℤ×ℤ,tupleMap castQ o=outQ v ∧
 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2 := by
 obtain ⟨s,hs⟩:=realStartInt v
 refine ⟨out s,?_,?_⟩
 · rw [map_out,hs,actualOut_same]
 · apply cast_tuple_relation
   rw [map_out,hs,actualOut_same]
   exact AtlasD6ActualTag1Unguarded.tag1_all_inputs v
#print axioms tag1_actual_integer_complete
end
end AtlasD6ActualIntegerAllInputs
