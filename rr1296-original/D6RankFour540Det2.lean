import D6RankFour540Det1
namespace D6RankFour540Det2
open D6RankTwoCore D6RankFourCore D6RankFour540 D6RankFour540Det1 D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def V14 : Six Int:=⟨⟨2436054509696,(-1210089215168),(-857099005856)⟩,⟨0,0,0⟩⟩
def W14 : Six Int:=⟨⟨(-5946477909120),676475530560,(-3889261781280)⟩,⟨0,0,0⟩⟩
def V16 : Six Int:=⟨⟨919017392768,(-117159980544),(-746733241248)⟩,⟨0,0,0⟩⟩
def W16 : Six Int:=⟨⟨(-1278004894720),811171258560,(-1252788388480)⟩,⟨0,0,0⟩⟩
theorem V14_exact:vcI vI 14=V14:=by decide +kernel
theorem W14_exact:vcI wI 14=W14:=by decide +kernel
theorem V16_exact:vcI vI 16=V16:=by decide +kernel
theorem W16_exact:vcI wI 16=W16:=by decide +kernel
def C1short (r c:Nat):Six Int:=
 sub6I (sub6I (mul6 det1Int (oldCI r c))
   (mul6 (sub6I (mul6 (oldCI r 13) B22) (mul6 (oldCI r 15) B21)) (if c=14 then V14 else V16)))
   (mul6 (sub6I (mul6 (oldCI r 15) B11) (mul6 (oldCI r 13) B12)) (if c=14 then W14 else W16))
theorem C1short14 (r:Nat):C1I r 14=C1short r 14:=by
 unfold C1I C1short
 rw [V14_exact,W14_exact];rfl
theorem C1short16 (r:Nat):C1I r 16=C1short r 16:=by
 unfold C1I C1short
 rw [V16_exact,W16_exact];rfl
theorem C1short14_fun:(fun j=>C1I j 14)=(fun j=>C1short j 14):=by funext j;exact C1short14 j
theorem C1short16_fun:(fun j=>C1I j 16)=(fun j=>C1short j 16):=by funext j;exact C1short16 j
def vc2I (f:Nat→Six Int)(c:Nat):Six Int:=dotI (List.range 18) f (fun j=>C1I j c)
def b11J : Six Int:=add6 d1I (vc2I xI 14)
def b12J : Six Int:=vc2I xI 16
def b21J : Six Int:=vc2I yI 14
def b22J : Six Int:=add6 d1I (vc2I yI 16)
def B11J : Six Int:=⟨⟨43622895549416519790853527148953600,3575270012457155255244210715636531200,(-3036175627070442015780717230725529600)⟩,⟨0,0,0⟩⟩
def B12J : Six Int:=⟨⟨(-1766502232588598061424927897249382400),652192275603825854590377347789619200,768368737887269212479688170366566400⟩,⟨0,0,0⟩⟩
def B21J : Six Int:=⟨⟨(-234204765966939022353615429566464000),57342351504459550733683971981312000,6920446472199306105405314760704000⟩,⟨0,0,0⟩⟩
def B22J : Six Int:=⟨⟨422739652568095436039390460968960000,459848234428181685197833051832320000,(-535515615914722892024413361602560000)⟩,⟨0,0,0⟩⟩
theorem b11J_exact:b11J=B11J:=by unfold b11J vc2I;rw [C1short14_fun];decide +kernel
theorem b12J_exact:b12J=B12J:=by unfold b12J vc2I;rw [C1short16_fun];decide +kernel
theorem b21J_exact:b21J=B21J:=by unfold b21J vc2I;rw [C1short14_fun];decide +kernel
theorem b22J_exact:b22J=B22J:=by unfold b22J vc2I;rw [C1short16_fun];decide +kernel
def det2Int : Six Int:=⟨⟨(-7114015026835954249113853867187961922623533044677337363537432726732800000),5026714258098934743784528237196713064340502781984002380270773102182400000,491991397191520836848818382866789828020558588056207839002750667980800000⟩,⟨0,0,0⟩⟩
theorem det2_exact:sub6I (mul6 B11J B22J) (mul6 B12J B21J)=det2Int:=by decide +kernel
def normAdj2 : Six Int:=⟨⟨45663009459798494874953062028625466519583228754667222973791709142237999235815594500486013727066820811190280274746541272896582451200000000000000000,36244231837547296739392389402550736831674984157656360696179127076941435733562560730690067944185957338468496635340087690020467507200000000000000000,28767890425269619670540620122556989797698319661846903875240488817990513105294244777221910542441706975673933290774257785132338380800000000000000000⟩,⟨0,0,0⟩⟩
def normInt2 : Int:=(32295008479021241047432875147977406125218505284227003970241726382731943105011199041531164579945483900776094958791895799827668313183990329365842761702080035915681900412940923002435508633600000000000000000000000000000)
theorem norm2_exact:mul6 det2Int normAdj2=scalarI normInt2:=by decide +kernel
theorem norm2_nonzero:normInt2≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem vc_x_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(c:Nat):
 D6RankTwo538.ev e u i (vc2I xI c)=VC (List.range 18) (x e u i) (C1 e u i) c:=by
 unfold vc2I VC
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact E_x e u i j
 · intro j hj;exact C1_eval e u i hu hi j c
theorem vc_y_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(c:Nat):
 D6RankTwo538.ev e u i (vc2I yI c)=VC (List.range 18) (y e u i) (C1 e u i) c:=by
 unfold vc2I VC
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact E_y e u i j
 · intro j hj;exact C1_eval e u i hu hi j c
theorem b11J_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b11 (List.range 18) (d1 e u i) (C1 e u i) 14 (x e u i)=D6RankTwo538.ev e u i B11J:=by
 rw [←b11J_exact];unfold b11J
 rw [ev_add,vc_x_eval e u i hu hi,d1_eval e u i hu hi] <;> rfl
theorem b12J_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b12 (List.range 18) (C1 e u i) 16 (x e u i)=D6RankTwo538.ev e u i B12J:=by
 rw [←b12J_exact];exact (vc_x_eval e u i hu hi 16).symm
theorem b21J_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b21 (List.range 18) (C1 e u i) 14 (y e u i)=D6RankTwo538.ev e u i B21J:=by
 rw [←b21J_exact];exact (vc_y_eval e u i hu hi 14).symm
theorem b22J_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b22 (List.range 18) (d1 e u i) (C1 e u i) 16 (y e u i)=D6RankTwo538.ev e u i B22J:=by
 rw [←b22J_exact];unfold b22J
 rw [ev_add,vc_y_eval e u i hu hi,d1_eval e u i hu hi] <;> rfl
theorem det2_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):detNext e u i=D6RankTwo538.ev e u i det2Int:=by
 unfold detNext detUpd det2
 rw [b11J_eval e u i hu hi,b12J_eval e u i hu hi,b21J_eval e u i hu hi,b22J_eval e u i hu hi,←ev_mul e u i hu hi,←ev_mul e u i hu hi,←ev_sub,det2_exact]
theorem norm2_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):detNext e u i*D6RankTwo538.ev e u i normAdj2=e.f normInt2:=by
 rw [det2_eval e u i hu hi,←ev_mul e u i hu hi,norm2_exact,ev_scalar]
theorem det2_nonzero (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):detNext e u i≠0:=by
 intro H
 have hN:=norm2_eval e u i hu hi
 rw [H] at hN
 have Q:e.f normInt2=0:=by grind
 apply norm2_nonzero
 apply e.inject normInt2 0
 rw [Q,e.zero]
#print axioms V14_exact
#print axioms W14_exact
#print axioms V16_exact
#print axioms W16_exact
#print axioms C1short14
#print axioms C1short16
#print axioms b11J_exact
#print axioms b12J_exact
#print axioms b21J_exact
#print axioms b22J_exact
#print axioms det2_exact
#print axioms norm2_exact
#print axioms det2_eval
#print axioms det2_nonzero
end D6RankFour540Det2
