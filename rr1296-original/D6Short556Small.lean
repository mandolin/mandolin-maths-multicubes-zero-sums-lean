import D6Short556Coeff
namespace D6Short556Small
open D6Short556Anchor D6Short556Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def B (p c:Nat):Six Int:=if p=12 then (if c=12 then ⟨⟨37833788093988804522682950028333254135618347863255558398148608,-64245045441176965993282122215070612008810699650937775024242688,48708028890177344536843805163263207438844521497646742497132544⟩,⟨0,0,0⟩⟩ else ⟨⟨184250735293109974751421252992440854553353170045139749450022912,147961091674413650889933906270933788452964388820523083037147136,115399611718332078003736662186559019374380198047709870519484416⟩,⟨0,0,0⟩⟩) else (if c=12 then ⟨⟨3108153654328416500328056305006039811268224301219205947064320,-46120289315455660621815486383885028837131225766841232274751488,22960952010849113628695789988579196289754406447768973488422912⟩,⟨0,0,0⟩⟩ else ⟨⟨283627096114721166010492199116541727507164213506419344969564160,228388657164825118645724580404461485095851998854063137052688384,184313803418002946842044480977274324079487155733143428378132480⟩,⟨0,0,0⟩⟩)
def CI (p c:Nat):Six Int:=if p=12 then (if c=12 then ⟨⟨551423160793130972453871665672423548087751947698201037319980146297500851063564462975662165506687319436109190204426281947307803275234143655205548743454666781217489095233427220564966530777890420894462537996046116617733927227298132882794207254317986313121891765730631645421851934213030161068087438791701486895104,462777072673023616712039477923266664153572286855857885495812062819917919969163032443977224637258679628743356845899274403244326180353769388297062455976259226663390951964685093380688272153035936675436076115895918122859617634897571192020198659725296246087013795455734339059458154342364334416202897613791051120640,117196572195371013786616948803448276795531752344708428863046459750905380212904593458970145804026284666968516749403751219875084288370930830223915708371456478711877835894172634999750793555250648719011081311839626275502338232386930468786155705657091992736403939162460968427240723694799284857587753689015971217408⟩,⟨0,0,0⟩⟩ else ⟨⟨-345675710039491517943458946340904271199388192542892065882834391562761367222309268794487248393022159220145639115523191791009895763558399288082651699861532499460744099553513940149354764268062083379372931082326152456690792950525237804461723211508335604854529566407127960328101725544860502747095765930748569190400,-151401084205668343519747140096710520634555269922353335167498544364476201061539793473660777405741308357683656590675880268842327077869879580306235506543436252174161449907847202671197701003330962370433468921887660821635412173179300241428174151315435036030446094838114146711115013502704472805541330687982703738880,-195360315360706251665921922484423283159981627688963173908217894230458447830648575100082204379007281396792179861213239152925859124234853144342208230333352826607013796766978573927608401138205068869553310437374787903731228504762186680249164083123649686077981111008685063250630027700762040673661456101139208470528⟩,⟨0,0,0⟩⟩) else (if c=12 then ⟨⟨1804660283060907712462182496043147330380047636068806781870714577965116226663927374282028887979793333662748575655414045472200707292685274917327851829113072582495389132735271276190103984558934609001708154939147553915892226000690775925461912460777345415946495176484847002811317375591294824460365855294418195578880,-2115827344910420834475757347480500684186165717581008015890831105559508787584650491381856182410688060523790634809137227078120419695126504595305768999244613606384562170562204485366559912690057204352761307560166145688704406208658234056202162863816518739427070669215670443533591551940139607819671440087746632220672,560331203960550454454801491354186562465857582922817739415991507107016446018642770726078851447438127121137163846528039456546719984355711960038738782215268670361301916623350993642400794144476985814851665864708852475897361323382555110239652872799904384639830253480415786076390725510376002292809531500504564105216⟩,⟨0,0,0⟩⟩ else ⟨⟨-3443963519453147654402976370313165444560217190079255404800741515276514879049915227527463568334128709826258767252953214072256665547620868005805663124048530809213093481297894776291205751898876871600183882886508708493861129076834911213722237471683536957730368391934258947900528105494388896674650940606634904256512,3556517623967646667748362084990484248370473119278694180860228459165054651557118770971613530064019569140095653916218146038084038390208799194686366268272331311600401955511966889951482757771116942298964673457026565688505075480861045994700034480827499683676479540214912121356356168675181319114229647349066078617600,-620309836988171893680278860151527032239310572939860265663054773192381119059631199257193769660348205137039008000655975727949398967526477140315439496330297913967954531974191859752846244854652858935093915618778432822014726363133084860130257933398643181443382810008076328836340799665677465349831645464357924503552⟩,⟨0,0,0⟩⟩)
def normInt:Int:=60878856105363216077380754338548717567061221343567570033820109553672031620927694648494685593245597099427611207080999545212845703707719661084957323811804703565560960191925175482756351155312728110593874898870785300112186794574703975313567282620124208966440724839885594913479697251220684767617678461121918047849712743354867840040334787610097561579278658801140694320626532352
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_exact11_11:add6 (scalarI (if 12=12 then dI else 0)) (dotI (List.range 27) vI (oldColI 12))=B 12 12:=by decide +kernel
theorem B_eval11_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 12 12=D6Short556Anchor.ev e u i (B 12 12):=by
 rw [←B_exact11_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 12=12 then dI else 0)) (dotI (List.range 27) vI (oldColI 12)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 12 j))=
   VC (List.range 27) (V e u i 12) (oldC e u i) 12:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 12 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_exact11_12:add6 (scalarI (if 12=13 then dI else 0)) (dotI (List.range 27) vI (oldColI 13))=B 12 13:=by decide +kernel
theorem B_eval11_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 12 13=D6Short556Anchor.ev e u i (B 12 13):=by
 rw [←B_exact11_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 12=13 then dI else 0)) (dotI (List.range 27) vI (oldColI 13)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 13 j))=
   VC (List.range 27) (V e u i 12) (oldC e u i) 13:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 13 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_11:add6 (scalarI (if 13=12 then dI else 0)) (dotI (List.range 27) wI (oldColI 12))=B 13 12:=by decide +kernel
theorem B_eval12_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 13 12=D6Short556Anchor.ev e u i (B 13 12):=by
 rw [←B_exact12_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 13=12 then dI else 0)) (dotI (List.range 27) wI (oldColI 12)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 12 j))=
   VC (List.range 27) (V e u i 13) (oldC e u i) 12:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 12 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_12:add6 (scalarI (if 13=13 then dI else 0)) (dotI (List.range 27) wI (oldColI 13))=B 13 13:=by decide +kernel
theorem B_eval12_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 13 13=D6Short556Anchor.ev e u i (B 13 13):=by
 rw [←B_exact12_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 13=13 then dI else 0)) (dotI (List.range 27) wI (oldColI 13)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 13 j))=
   VC (List.range 27) (V e u i 13) (oldC e u i) 13:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 13 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat)(hp:p∈S)(hc:c∈S):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) p c=D6Short556Anchor.ev e u i (B p c):=by
 have P:p=12∨p=13:=by simpa [S] using hp
 have C:c=12∨c=13:=by simpa [S] using hc
 rcases P with P|P <;> rcases C with C|C <;> subst p <;> subst c
 · exact B_eval11_11 e u i hu hi
 · exact B_eval11_12 e u i hu hi
 · exact B_eval12_11 e u i hu hi
 · exact B_eval12_12 e u i hu hi
def CB (e:Emb Int K)(u i:K)(p c:Nat):K:=D6Short556Anchor.ev e u i (CI p c)
theorem left_exact11_11:add6 (mul6 (CI 12 12) (B 12 12)) (mul6 (CI 12 13) (B 13 12))=scalarI (if 12=12 then normInt else 0):=by decide +kernel
theorem right_exact11_11:add6 (mul6 (B 12 12) (CI 12 12)) (mul6 (B 12 13) (CI 13 12))=scalarI (if 12=12 then normInt else 0):=by decide +kernel
theorem left_exact11_12:add6 (mul6 (CI 12 12) (B 12 13)) (mul6 (CI 12 13) (B 13 13))=scalarI (if 12=13 then normInt else 0):=by decide +kernel
theorem right_exact11_12:add6 (mul6 (B 12 12) (CI 12 13)) (mul6 (B 12 13) (CI 13 13))=scalarI (if 12=13 then normInt else 0):=by decide +kernel
theorem left_exact12_11:add6 (mul6 (CI 13 12) (B 12 12)) (mul6 (CI 13 13) (B 13 12))=scalarI (if 13=12 then normInt else 0):=by decide +kernel
theorem right_exact12_11:add6 (mul6 (B 13 12) (CI 12 12)) (mul6 (B 13 13) (CI 13 12))=scalarI (if 13=12 then normInt else 0):=by decide +kernel
theorem left_exact12_12:add6 (mul6 (CI 13 12) (B 12 13)) (mul6 (CI 13 13) (B 13 13))=scalarI (if 13=13 then normInt else 0):=by decide +kernel
theorem right_exact12_12:add6 (mul6 (B 13 12) (CI 12 13)) (mul6 (B 13 13) (CI 13 13))=scalarI (if 13=13 then normInt else 0):=by decide +kernel
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
 have R:r=12∨r=13:=by simpa [S] using hr
 have C:c=12∨c=13:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short556Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short556Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short556Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short556Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
 have R:r=12∨r=13:=by simpa [S] using hr
 have C:c=12∨c=13:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short556Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short556Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short556Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short556Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind

#print axioms B_eval
#print axioms norm_nonzero
#print axioms small_left
#print axioms small_right
end D6Short556Small




