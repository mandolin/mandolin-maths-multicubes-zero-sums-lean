import D6CleanActualIntStart
namespace AtlasD6ActualIntOutput
open AtlasD6ActualFinalPoly AtlasD6PortMap AtlasD6UpperPhysicalMap AtlasD6FinalNormalMap AtlasD6ActualLowerSession
open D6Tag1ActualUpperPorts D6FormalActualPorts
abbrev ZP := Port (Fin 364) ℤ
def castQ : ℤ→+*ℚ:=Int.castRingHom ℚ
lemma outDirect_map {A B:Type*}[CommRing A][CommRing B](f:A→+*B)(d raw:Fin 364→A)(o:PhysicalUpper A):
 tupleMap f (outDirect d raw o)=outDirect (f∘d) (f∘raw) (upperMap f o) := by
  unfold outDirect
  exact final_map f d raw o.N o.H o.S o.Z o.E
theorem upper_and_clear_int (d raw:Fin 364→ℤ)(q:ℤ)(D:Fin 10→ZP)(Y E:Fin 9→ZP):
 tupleMap castQ (outDirect d raw (upperDirect d raw q D Y E))=
 outDirect (castQ∘d) (castQ∘raw)
 (upperDirect (castQ∘d) (castQ∘raw) (castQ q)
 (portMap castQ∘D) (portMap castQ∘Y) (portMap castQ∘E)) := by
 rw [outDirect_map,upperDirect_map]
theorem cast_tuple_relation (o:ℤ×ℤ×ℤ×ℤ×ℤ)
 (h:4*(tupleMap castQ o).2.2.2.1^3-(tupleMap castQ o).2.2.1^6+(tupleMap castQ o).2.1^6=(tupleMap castQ o).1*(tupleMap castQ o).2.2.2.2):
 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:= by
  change 4*(o.2.2.2.1:ℚ)^3-(o.2.2.1:ℚ)^6+(o.2.1:ℚ)^6=(o.1:ℚ)*(o.2.2.2.2:ℚ) at h
  exact_mod_cast h
#print axioms upper_and_clear_int
#print axioms cast_tuple_relation
end AtlasD6ActualIntOutput
