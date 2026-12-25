import D6Short546Coeff
namespace D6Short546Small
open D6Short546Anchor D6Short546Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def B (p c:Nat):Six Int:=if p=11 then (if c=11 then ⟨⟨-3870974323837668371094991888065333146419200,-3073717431877120646588809079863234019328000,-2437869775089685106872924142619766436659200⟩,⟨0,0,0⟩⟩ else ⟨⟨-1344115572605483346391856808534456316723200,-1069186937118669271163218270609817498419200,-846085539826184284614597539442802635571200⟩,⟨0,0,0⟩⟩) else (if c=11 then ⟨⟨-6409003255482395093944648013086647287808000,-5088455029031248633097928927523009108377600,-4036005387952557200148412061172150691430400⟩,⟨0,0,0⟩⟩ else ⟨⟨-2261164720655616305985054303545709320601600,-1796320586914533215072827357852707677798400,-1422612008838787191958455864436948421836800⟩,⟨0,0,0⟩⟩)
def CI (p c:Nat):Six Int:=if p=11 then (if c=11 then ⟨⟨-11466605029144996032907747162683297887143569070496693575893253203759348538371763295587705951472844194487622672514583107843796928276037636013018074646088826885778719053751678434505901850692157440000000000,-943453904958364520669290362294624507872523109372359608687149551266456372931148695144998017255402073304717617160816954305983150098733851074185607277534704105650271856525792187141590379973836800000000000,7903587993013515897868268277061318075420847530000629023220762250759076710303493937797700184708955631889875201861033746920989593377924759908115978556222214432059873949600626582218079178231644160000000000⟩,⟨0,0,0⟩⟩ else ⟨⟨6521497825410741332161238261035983066055752861970056224902478904778621198796064600159804482984164869969715738258516023856467338095988422208253746941544791703375138217353117123859403128931614720000000000,4054760701441204113785405908354527035823236387597982093475855182102096318509667080664663130759554365123683740078708738216598378793662472311617018559737934472099492445631776514237371739778580480000000000,-7285665435348700964242693202342030233515860267351430834511828260388020805867211917827188897757806829435989108597649870637924099351126462662697921369137683012497754017792810982075568306750750720000000000⟩,⟨0,0,0⟩⟩) else (if c=11 then ⟨⟨9418692851646369000026436035534129531986220932746248211778595333252705242832786135007140406096600368700201855335993386667963066965433250193439867142012701162897229123857227302036582553312296960000000000,1551087205685749883042493429594529346846928294715494354990897881658165423796506362603327780512903450121343720102862788743922515331557379965400710359737714867481854512208837300739524067558686720000000000,-6969644460106976609055088486399139439947871947907494782700093262903906517172230119375954031645054302215308625277196288648381014377381840439457189169271743151030805782683151521835290091061248000000000000⟩,⟨0,0,0⟩⟩ else ⟨⟨-5335616531188595650464261826604716643619935187300465660766349392486379347167664691533078321139635203924212553383532151516050161418022480616526914259057281443521834346167273818097303397356011520000000000,-1869702136432594397747259055015652203276135789079753248027491573172507319875072039247882560477505860328908026418832749581187011321907970932932866334819501112595783101699744464536591617637744640000000000,4727511509051030445466016207190255334207990951634345062621816932755554793111220983804506072829491629578900748302373708360015680144164855226782179739823167202365660152560918384112143243893800960000000000⟩,⟨0,0,0⟩⟩)
def normInt:Int:=19365769833821030405580704534203685980851359799365552270493261311210720717884941239371069171512300667237507797956263526689917333481229750899239748692824051167721378146551879111550214468886985091549196190141303685393237059785719808000000000000
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_exact11_11:add6 (scalarI (if 11=11 then dI else 0)) (dotI (List.range 21) vI (oldColI 11))=B 11 11:=by decide +kernel
theorem B_eval11_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 21) (oldC e u i) (V e u i) (d0 e u i) 11 11=D6Short546Anchor.ev e u i (B 11 11):=by
 rw [←B_exact11_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 11=11 then dI else 0)) (dotI (List.range 21) vI (oldColI 11)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 21) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 11 j))=
   VC (List.range 21) (V e u i 11) (oldC e u i) 11:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 11 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_exact11_12:add6 (scalarI (if 11=12 then dI else 0)) (dotI (List.range 21) vI (oldColI 12))=B 11 12:=by decide +kernel
theorem B_eval11_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 21) (oldC e u i) (V e u i) (d0 e u i) 11 12=D6Short546Anchor.ev e u i (B 11 12):=by
 rw [←B_exact11_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 11=12 then dI else 0)) (dotI (List.range 21) vI (oldColI 12)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 21) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 12 j))=
   VC (List.range 21) (V e u i 11) (oldC e u i) 12:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 12 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_11:add6 (scalarI (if 12=11 then dI else 0)) (dotI (List.range 21) wI (oldColI 11))=B 12 11:=by decide +kernel
theorem B_eval12_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 21) (oldC e u i) (V e u i) (d0 e u i) 12 11=D6Short546Anchor.ev e u i (B 12 11):=by
 rw [←B_exact12_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 12=11 then dI else 0)) (dotI (List.range 21) wI (oldColI 11)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 21) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 11 j))=
   VC (List.range 21) (V e u i 12) (oldC e u i) 11:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 11 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_12:add6 (scalarI (if 12=12 then dI else 0)) (dotI (List.range 21) wI (oldColI 12))=B 12 12:=by decide +kernel
theorem B_eval12_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 21) (oldC e u i) (V e u i) (d0 e u i) 12 12=D6Short546Anchor.ev e u i (B 12 12):=by
 rw [←B_exact12_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 12=12 then dI else 0)) (dotI (List.range 21) wI (oldColI 12)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 21) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 12 j))=
   VC (List.range 21) (V e u i 12) (oldC e u i) 12:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 12 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat)(hp:p∈S)(hc:c∈S):
 smallB (List.range 21) (oldC e u i) (V e u i) (d0 e u i) p c=D6Short546Anchor.ev e u i (B p c):=by
 have P:p=11∨p=12:=by simpa [S] using hp
 have C:c=11∨c=12:=by simpa [S] using hc
 rcases P with P|P <;> rcases C with C|C <;> subst p <;> subst c
 · exact B_eval11_11 e u i hu hi
 · exact B_eval11_12 e u i hu hi
 · exact B_eval12_11 e u i hu hi
 · exact B_eval12_12 e u i hu hi
def CB (e:Emb Int K)(u i:K)(p c:Nat):K:=D6Short546Anchor.ev e u i (CI p c)
theorem left_exact11_11:add6 (mul6 (CI 11 11) (B 11 11)) (mul6 (CI 11 12) (B 12 11))=scalarI (if 11=11 then normInt else 0):=by decide +kernel
theorem right_exact11_11:add6 (mul6 (B 11 11) (CI 11 11)) (mul6 (B 11 12) (CI 12 11))=scalarI (if 11=11 then normInt else 0):=by decide +kernel
theorem left_exact11_12:add6 (mul6 (CI 11 11) (B 11 12)) (mul6 (CI 11 12) (B 12 12))=scalarI (if 11=12 then normInt else 0):=by decide +kernel
theorem right_exact11_12:add6 (mul6 (B 11 11) (CI 11 12)) (mul6 (B 11 12) (CI 12 12))=scalarI (if 11=12 then normInt else 0):=by decide +kernel
theorem left_exact12_11:add6 (mul6 (CI 12 11) (B 11 11)) (mul6 (CI 12 12) (B 12 11))=scalarI (if 12=11 then normInt else 0):=by decide +kernel
theorem right_exact12_11:add6 (mul6 (B 12 11) (CI 11 11)) (mul6 (B 12 12) (CI 12 11))=scalarI (if 12=11 then normInt else 0):=by decide +kernel
theorem left_exact12_12:add6 (mul6 (CI 12 11) (B 11 12)) (mul6 (CI 12 12) (B 12 12))=scalarI (if 12=12 then normInt else 0):=by decide +kernel
theorem right_exact12_12:add6 (mul6 (B 12 11) (CI 11 12)) (mul6 (B 12 12) (CI 12 12))=scalarI (if 12=12 then normInt else 0):=by decide +kernel
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 21) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
 have R:r=11∨r=12:=by simpa [S] using hr
 have C:c=11∨c=12:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short546Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short546Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short546Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short546Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 21) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
 have R:r=11∨r=12:=by simpa [S] using hr
 have C:c=11∨c=12:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short546Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short546Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short546Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short546Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind

#print axioms B_eval
#print axioms norm_nonzero
#print axioms small_left
#print axioms small_right
end D6Short546Small




