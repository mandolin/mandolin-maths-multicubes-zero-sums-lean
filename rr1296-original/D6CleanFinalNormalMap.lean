import D6CleanGenericGuard
namespace AtlasD6FinalNormalMap
open AtlasD6PortMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT
variable {A B:Type*}[CommRing A][CommRing B]
local notation "PA" => Port (Fin 364) A
def tupleMap (f:A→+*B)(o:A×A×A×A×A):B×B×B×B×B :=(f o.1,f o.2.1,f o.2.2.1,f o.2.2.2.1,f o.2.2.2.2)
lemma unaltered_map (f:A→+*B)(p:PA):
 (readUnaltered p).map f=readUnaltered (portMap f p):=rfl
lemma clear_map (f:A→+*B)(d:Fin 364→A)(N H S Z E:PA):
 tupleMap f (tag1Clear d (readUnaltered N) (readUnaltered H) (readUnaltered S) (readUnaltered Z) (readUnaltered E))=
 tag1Clear (f∘d) (readUnaltered (portMap f N)) (readUnaltered (portMap f H)) (readUnaltered (portMap f S)) (readUnaltered (portMap f Z)) (readUnaltered (portMap f E)) := by
 unfold tupleMap tag1Clear
 rw [GammaActualRawAST.map_clearData]
 rfl
lemma normal_map (f:A→+*B)(raw:Fin 364→A)(o:A×A×A×A×A):
 tupleMap f (tag1Normal raw o)=tag1Normal (f∘raw) (tupleMap f o):=by
 simp [tupleMap,tag1Normal,err,sextErr,cbErr,map_ofNat,Function.comp_apply]
theorem final_map (f:A→+*B)(d raw:Fin 364→A)(N H S Z E:PA):
 tupleMap f (tag1Normal raw (tag1Clear d (readUnaltered N) (readUnaltered H) (readUnaltered S) (readUnaltered Z) (readUnaltered E)))=
 tag1Normal (f∘raw) (tag1Clear (f∘d) (readUnaltered (portMap f N)) (readUnaltered (portMap f H)) (readUnaltered (portMap f S)) (readUnaltered (portMap f Z)) (readUnaltered (portMap f E))) := by
 rw [normal_map,clear_map]
#print axioms final_map
end AtlasD6FinalNormalMap