import D6RankFour541Det1
namespace D6RankFour541Det2
open D6RankTwoCore D6RankFourCore D6RankFour541 D6RankFour541Det1 D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def V14 : Six Int:=⟨⟨38532138964800,30788090348800,26621672574400⟩,⟨0,0,0⟩⟩
def W14 : Six Int:=⟨⟨33854153240960,23511784033920,18238968566240⟩,⟨0,0,0⟩⟩
def V16 : Six Int:=⟨⟨30842646722752,23421513025984,19907191804128⟩,⟨0,0,0⟩⟩
def W16 : Six Int:=⟨⟨26197861639168,20474818341056,14793520235552⟩,⟨0,0,0⟩⟩
theorem V14_exact:vcI vI 14=V14:=by decide +kernel
theorem W14_exact:vcI wI 14=W14:=by decide +kernel
theorem V16_exact:vcI vI 16=V16:=by decide +kernel
theorem W16_exact:vcI wI 16=W16:=by decide +kernel
def C1short (r c:Nat):Six Int:=
 sub6I (sub6I (mul6 det1Int (oldCI r c))
   (mul6 (sub6I (mul6 (oldCI r 15) B22) (mul6 (oldCI r 17) B21)) (if c=14 then V14 else V16)))
   (mul6 (sub6I (mul6 (oldCI r 17) B11) (mul6 (oldCI r 15) B12)) (if c=14 then W14 else W16))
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
def B11J : Six Int:=⟨⟨(-30837682944955907278499395308460441600),(-22947221095771727339438761057989427200),(-19321726144993896211058344986764902400)⟩,⟨0,0,0⟩⟩
def B12J : Six Int:=⟨⟨3245904758572286440359646751804620800,3590167750270463803570001497135513600,2538522254773485061601019973088051200⟩,⟨0,0,0⟩⟩
def B21J : Six Int:=⟨⟨63737620419995751736934863605111193600,49457114904701504460282011534242611200,40590433290531208636550954493961830400⟩,⟨0,0,0⟩⟩
def B22J : Six Int:=⟨⟨(-10506847875948675941755301333316403200),(-9342719068986060440034418273838694400),(-6822692223397167487215625440251084800)⟩,⟨0,0,0⟩⟩
theorem b11J_exact:b11J=B11J:=by unfold b11J vc2I;rw [C1short14_fun];decide +kernel
theorem b12J_exact:b12J=B12J:=by unfold b12J vc2I;rw [C1short16_fun];decide +kernel
theorem b21J_exact:b21J=B21J:=by unfold b21J vc2I;rw [C1short14_fun];decide +kernel
theorem b22J_exact:b22J=B22J:=by unfold b22J vc2I;rw [C1short16_fun];decide +kernel
def det2Int : Six Int:=⟨⟨248730267743278784742344944324214703660391296426718005059062936077598720000,197421880743238847788265753312030040237414127284375044200934181951242240000,156684509609044601106125211337205328363713006113978662161108298713006080000⟩,⟨0,0,0⟩⟩
theorem det2_exact:sub6I (mul6 B11J B22J) (mul6 B12J B21J)=det2Int:=by decide +kernel
def normAdj2 : Six Int:=⟨⟨844950943821636627156594622530170583094951297238969325587934388037848704680036878527692928738128513413345959269730404413105766400000000000000000,(-4726152793872780003427565998670982564091952780543043617870322352788948088105373999065078911240203147002403068954269807457798717440000000000000000),3218969915620652994559553129854639205075703714906234766741215243746362180743775013353843947893104419202464378759748292044526714880000000000000000⟩,⟨0,0,0⟩⟩
def normInt2 : Int:=125198391414960843580509279378152375843922132349609257813917815467671707920735647735076327470619325180304658149124565627983535208827555259853805454669625390515097927187974668819002577387520000000000000000000000000000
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
end D6RankFour541Det2
