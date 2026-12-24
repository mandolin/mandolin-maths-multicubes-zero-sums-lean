import RR1296D4B2AuditFourArithmetic
namespace RR1296D4B2AuditFourHom
open RR1296D4B2MasterModSample RR1296D4B2PivotAuditNormFactors RR1296D4B2AuditFourArithmetic
set_option maxHeartbeats 2000000
lemma lift_sub (a b:Fin 6→Sample):liftFour (a-b)=fourSub (liftFour a) (liftFour b):=by
 unfold liftFour fourSub qsub lin qx qy scaled
 simp
 congr <;> ring <;> try simp
lemma lift_mul (a b:Fin 6→Sample):liftFour (m6 a b)=fourMul (liftFour a) (liftFour b):=by
 unfold liftFour fourMul qmul lin qx qy scaled m6 m3 lo hi
 simp
 unfold I U
 have z1039769318764211508504428544: (1039769318764211508504428544:Sample)=14641:=by decide
 have z13351539007296: (13351539007296:Sample)=57345:=by decide
 have z1377009877613518848: (1377009877613518848:Sample)=35364:=by decide
 have z1510184256: (1510184256:Sample)=44650:=by decide
 have z1823631616: (1823631616:Sample)=38493:=by decide
 have z20261223: (20261223:Sample)=51325:=by decide
 have z24348288655962240270336: (24348288655962240270336:Sample)=100047:=by decide
 have z312653124: (312653124:Sample)=100048:=by decide
 have z32245454234112: (32245454234112:Sample)=99928:=by decide
 have z3325632270874771456: (3325632270874771456:Sample)=85408:=by decide
 have z570164121767568384: (570164121767568384:Sample)=61556:=by decide
 have z58803829813607708884992: (58803829813607708884992:Sample)=44650:=by decide
 have z755092128: (755092128:Sample)=22325:=by decide
 have z77876364529664: (77876364529664:Sample)=2:=by decide
 have neg100048: (100048:Sample)= -(1:Sample):=by decide
 have neg100047: (100047:Sample)= -(2:Sample):=by decide
 have neg51325: (51325:Sample)= -(48724:Sample):=by decide
 have neg57345: (57345:Sample)= -(42704:Sample):=by decide
 have neg61556: (61556:Sample)= -(38493:Sample):=by decide
 have neg85408: (85408:Sample)= -(14641:Sample):=by decide
 have neg99928: (99928:Sample)= -(121:Sample):=by decide
 congr <;> ring_nf <;> simp only [z1039769318764211508504428544,z13351539007296,z1377009877613518848,z1510184256,z1823631616,z24348288655962240270336,z312653124,z32245454234112,z3325632270874771456,z570164121767568384,z58803829813607708884992,z755092128,z77876364529664] <;> simp only [neg100048,neg100047,neg51325,neg57345,neg61556,neg85408,neg99928] <;> ring <;> try simp
#print axioms lift_sub
#print axioms lift_mul
end RR1296D4B2AuditFourHom





