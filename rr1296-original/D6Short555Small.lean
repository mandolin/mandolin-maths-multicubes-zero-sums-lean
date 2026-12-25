import D6Short555Coeff
namespace D6Short555Small
open D6Short555Anchor D6Short555Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def B (p c:Nat):Six Int:=if p=11 then (if c=11 then ⟨⟨-199387242897910079724708281814469569012013244629451195491024896,217655461713048356402633126880049565639390265930453932222447616,-54297513329876036033241300970178408685679429711397495230169088⟩,⟨0,0,0⟩⟩ else ⟨⟨37833788093988804522682950028333254135618347863255558398148608,-64245045441176965993282122215070612008810699650937775024242688,48708028890177344536843805163263207438844521497646742497132544⟩,⟨0,0,0⟩⟩) else (if c=11 then ⟨⟨-119169256440500713671011083923199142355443854739615770390560768,142677746661433954479962128348043577919411255313614996129185792,-51581998536191639015526125556989854128517881596573997965770752⟩,⟨0,0,0⟩⟩ else ⟨⟨3108153654328416500328056305006039811268224301219205947064320,-46120289315455660621815486383885028837131225766841232274751488,22960952010849113628695789988579196289754406447768973488422912⟩,⟨0,0,0⟩⟩)
def CI (p c:Nat):Six Int:=if p=11 then (if c=11 then ⟨⟨26426318210289502961224307481340266229728509910485463032645737576809833208693672072843606808928327683980236474613470208711329215026943006689920872721909425677347690674406038301584718045184642503925280348863845761823929191768629756157227393615288877151583160717151511265937068880873313245018589055448264998912,-46481441768139214197648385783368243170942679474964886520970729185149598787002849310738440086034162499070630974427958153547879651222358565784444622041213994125604116166165579624212611649613613209210011036357722986640488347963306762064500838934903334072141855421931418263664680274637899750012424334040457281536,-234958826546837984373565240067030013384289230262685515230663573528007171551577310201828359390623206014083470092298933977220859157167611089076164061575193066763948033140756208717526699733640930676220317411067078036767746397894457353579320811060183350534717882813333899898880356133212401142201709248683622531072⟩,⟨0,0,0⟩⟩ else ⟨⟨-489426789270708449190606186232743241797640649504651069772581632167433038791692335904572660303854078311715612622135973841369280233696122591059685688324414926140462842724720080669896075764362207552490720328069058197829660740701379979770007261116523870842275659028326327666225714248386609254222182978380638453760,-336674883446420697004313903699547679226064206198651848254052291371658692893837866509214004158584204430790362180419337307353139452159815692782185465020974200445388432495657121690801267284933487610980872459615940970953253912153215654442683309910079154049361090384237976283030206745007645422749396571514732544000,104939546984832664918631533774886017353507735645338079376858103156766874293495184053911432246482557464990200194463489028261401758489744166043527861516237168076839589631486538090066475174109831813072163202317774967834359005323190314849038245887374767468538995957412939775790159712343166776002782038110450483200⟩,⟨0,0,0⟩⟩) else (if c=11 then ⟨⟨364908894238173488469446130363115189870338847156656278937457554850583948278002914100802904475402343826764823869319489307063690887744107004876907397644272011822539205220896555252131929861791020137166899999191075566295320446004659932023776790185296648519552887061338745369896011305283375887464431859969577451520,588204907840792070464999003465498281339064609637970861083688916624021229598777115256753559252137498874068092758711121989672814283600958741061901672813301909567448734331706267613812743069064574457274425321981549380264909396293395708647149721584043593638024008365091374237422594825380119556410573689621944729600,-403890603743048119699602669174108086456035200179107744968629012457029726120541663954747788813848919315953863998192916081870541381226664203903524287598834305766935613882964846661602684509811631316769323383572434833740828955594651225594363673083700637581074749653651678171433047985468307499925328838797054443520⟩,⟨0,0,0⟩⟩ else ⟨⟨-258800112720174437596108033424262057456120089476860463834470314562138109456795174607681275875065251996871598623590289824594168982285176628819042205516432665721277497725738755049584942776197124646740519421438147462306880078502214179801046368646656377813082301730314805057578751633457413008967657233000798617600,-848306130155335728288230243371480405380809345188114081514428701371480152704455970647564526235947685342683810750122455174541650329290278141598374154105019844760658651764165279515853078820403627393938305693607876888550491146429258249365503814275432221011348090893354221882712766453409315815297680854983492239360,680192370822625809413287275502128126089872207699746538952797121685859706319474690566597702701858979661507095827645229988243164409547958017151174611851030692664259430631991402720189304357545111549796204782117800669075024248829752248778222924663965670708173139453047551609778739964552116298471545559019558010880⟩,⟨0,0,0⟩⟩)
def normInt:Int:=20500868377484889913289878547583300331412092780658213150439424848682181255768687491737714612609994588985650944604018267887684929116704467355694302641341024517986748313782793062972640107252860071824311832146325631175104923167852166245081733699267264749461083587728853601385938565999930076541409074957414167675307765289545266584007020129718379279130904845055105671584808960
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_exact11_11:add6 (scalarI (if 11=11 then dI else 0)) (dotI (List.range 27) vI (oldColI 11))=B 11 11:=by decide +kernel
theorem B_eval11_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 11 11=D6Short555Anchor.ev e u i (B 11 11):=by
 rw [←B_exact11_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 11=11 then dI else 0)) (dotI (List.range 27) vI (oldColI 11)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 11 j))=
   VC (List.range 27) (V e u i 11) (oldC e u i) 11:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 11 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_exact11_12:add6 (scalarI (if 11=12 then dI else 0)) (dotI (List.range 27) vI (oldColI 12))=B 11 12:=by decide +kernel
theorem B_eval11_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 11 12=D6Short555Anchor.ev e u i (B 11 12):=by
 rw [←B_exact11_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 11=12 then dI else 0)) (dotI (List.range 27) vI (oldColI 12)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 12 j))=
   VC (List.range 27) (V e u i 11) (oldC e u i) 12:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 12 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_11:add6 (scalarI (if 12=11 then dI else 0)) (dotI (List.range 27) wI (oldColI 11))=B 12 11:=by decide +kernel
theorem B_eval12_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 12 11=D6Short555Anchor.ev e u i (B 12 11):=by
 rw [←B_exact12_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 12=11 then dI else 0)) (dotI (List.range 27) wI (oldColI 11)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 11 j))=
   VC (List.range 27) (V e u i 12) (oldC e u i) 11:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 11 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_12:add6 (scalarI (if 12=12 then dI else 0)) (dotI (List.range 27) wI (oldColI 12))=B 12 12:=by decide +kernel
theorem B_eval12_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 12 12=D6Short555Anchor.ev e u i (B 12 12):=by
 rw [←B_exact12_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 12=12 then dI else 0)) (dotI (List.range 27) wI (oldColI 12)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 12 j))=
   VC (List.range 27) (V e u i 12) (oldC e u i) 12:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 12 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat)(hp:p∈S)(hc:c∈S):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) p c=D6Short555Anchor.ev e u i (B p c):=by
 have P:p=11∨p=12:=by simpa [S] using hp
 have C:c=11∨c=12:=by simpa [S] using hc
 rcases P with P|P <;> rcases C with C|C <;> subst p <;> subst c
 · exact B_eval11_11 e u i hu hi
 · exact B_eval11_12 e u i hu hi
 · exact B_eval12_11 e u i hu hi
 · exact B_eval12_12 e u i hu hi
def CB (e:Emb Int K)(u i:K)(p c:Nat):K:=D6Short555Anchor.ev e u i (CI p c)
theorem left_exact11_11:add6 (mul6 (CI 11 11) (B 11 11)) (mul6 (CI 11 12) (B 12 11))=scalarI (if 11=11 then normInt else 0):=by decide +kernel
theorem right_exact11_11:add6 (mul6 (B 11 11) (CI 11 11)) (mul6 (B 11 12) (CI 12 11))=scalarI (if 11=11 then normInt else 0):=by decide +kernel
theorem left_exact11_12:add6 (mul6 (CI 11 11) (B 11 12)) (mul6 (CI 11 12) (B 12 12))=scalarI (if 11=12 then normInt else 0):=by decide +kernel
theorem right_exact11_12:add6 (mul6 (B 11 11) (CI 11 12)) (mul6 (B 11 12) (CI 12 12))=scalarI (if 11=12 then normInt else 0):=by decide +kernel
theorem left_exact12_11:add6 (mul6 (CI 12 11) (B 11 11)) (mul6 (CI 12 12) (B 12 11))=scalarI (if 12=11 then normInt else 0):=by decide +kernel
theorem right_exact12_11:add6 (mul6 (B 12 11) (CI 11 11)) (mul6 (B 12 12) (CI 12 11))=scalarI (if 12=11 then normInt else 0):=by decide +kernel
theorem left_exact12_12:add6 (mul6 (CI 12 11) (B 11 12)) (mul6 (CI 12 12) (B 12 12))=scalarI (if 12=12 then normInt else 0):=by decide +kernel
theorem right_exact12_12:add6 (mul6 (B 12 11) (CI 11 12)) (mul6 (B 12 12) (CI 12 12))=scalarI (if 12=12 then normInt else 0):=by decide +kernel
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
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
   simp only [D6Short555Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short555Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short555Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short555Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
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
   simp only [D6Short555Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short555Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short555Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short555Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind

#print axioms B_eval
#print axioms norm_nonzero
#print axioms small_left
#print axioms small_right
end D6Short555Small




