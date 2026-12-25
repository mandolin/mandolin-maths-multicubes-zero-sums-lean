import D6Short557Coeff
namespace D6Short557Small
open D6Short557Anchor D6Short557Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def B (p c:Nat):Six Int:=if p=13 then (if c=13 then ⟨⟨518412146694990548945435433980352281145735713575329870108426240,405335928435022386204336188040963610204794938264549492942438400,323502804400464709261994320292868310214953343241938890307665920⟩,⟨0,0,0⟩⟩ else ⟨⟨184250735293109974751421252992440854553353170045139749450022912,147961091674413650889933906270933788452964388820523083037147136,115399611718332078003736662186559019374380198047709870519484416⟩,⟨0,0,0⟩⟩) else (if c=13 then ⟨⟨815176639215849791434563725077389746343464168830161760378945536,650648750121942309957996804942651395793473887720978083760570368,511951277288555603686771229302762208782587041587909985241661440⟩,⟨0,0,0⟩⟩ else ⟨⟨283627096114721166010492199116541727507164213506419344969564160,228388657164825118645724580404461485095851998854063137052688384,184313803418002946842044480977274324079487155733143428378132480⟩,⟨0,0,0⟩⟩)
def CI (p c:Nat):Six Int:=if p=13 then (if c=13 then ⟨⟨-3371105692987009453817804587062045139791713363592395037445452901516323827201181678971910361276733378180203240408272152376016111253855864516000221080238731942167760961472828274684855148494103436971394983877973554081151292461617539363270856541103917817422045530728665184726076860743116532102336990965340831744,505764290995481154480197610533196292087458026800256223024834769714543841654311435217914214873450322301694696409885000008921925984487669712062123169718977078389277565065737732686551989826955803186673124277223917006231261088587251900979453579921039893778612639139922915239951256126207442214588454475642437632,2391939035153921548514060837970560546957182977159559179550815033299051771255239181568748902973297017982382438938473676569286114162833705764756474208885818781801950029721344811748076472619639108595231310689604723204952613349226186815217197167933102143589803796147977853519967976617334859293151071601409654784⟩,⟨0,0,0⟩⟩ else ⟨⟨-103893088859414773271648388591188226860320290367464379668947377311659014626573324256036669310225080625897065285171838738527119176444326520725058620916067232772148667463470293891794820938367743294871781072604374047849960410013997616878091885409943779375206748223384309148991018628303451093122853432671076352,-1274414605783428644757732336149249592008542946977451559786821455775715671879412379424808751955953057066845008847723671950269027994987776938861858248123061048615510775345512588473491170229302570683856649039688162985101786509689416147714996707602923763966786319546858200310902034645349083704210202068804173824,647628871719203373176555440554075329775111474773513632826200776824642467607691073091753671641146647050372368573099913810163050474190029518359289793173367433789441615237582313746603182206793198022317935730964748362136722873529140783832533133388860102598936525222954372332716878850858657247359765778333171712⟩,⟨0,0,0⟩⟩) else (if c=13 then ⟨⟨-822563662129458126512012070134079605316730811019882924641544501687482157596719976595508428495918915991036629047937505632101334211382887897832073965194399263502149029450822548450963133063354689711901050297982581549927941379482544600160836684364274496321390449238740595403327887464006929765031894667147345920,-3154622142171032425819740234389936284406365717443157259859779514952477168647661732380269731705258969740068495579041086074360627027035578688779678642374801286689489402129550498023186468889776000196334961622862383606068118066921043990724081064993162303861874495476763225459248898702457244431836057800812789760,1124729950432105112868579290868911105068815402615765684885108737407341886323365256243186339432083952936468530711200583392576153903487445287847833887326196620707743708055467092109791368789686584407988942241254566903241243586380770235388136850951817043028940474298698580963446293276811899642930830510968012800⟩,⟨0,0,0⟩⟩ else ⟨⟨3830423457013649084442198523758244936660139674723806072171961025568737499083352468771169360725399041868771164922548752922129533781688854421477027806344654293244569934301209807953642995647707490751381021910615998061029097554012660762425534327694842365237344110953644490308826226084475489909484168751412674560,-1926146658568979468282478372362958582631436334451529430789357293606013808150214934882007825461017131250982975746434606152751112489423683757604574090396291420773038772214610287464863090727302789711352408883944785952916312632747287310338370466987821352508058080710705921327047168630237355532606911604148142080,311545253700217223131987958101901858651312545834912944586029732334468262934364089649847226874617777117259326959364722915109704344172300381196762400909195810248829685833660199450987833425788429983067408808125314463201239191197367324890244730887001800157138340893236385444698704618898403587136888402650071040⟩,⟨0,0,0⟩⟩)
def normInt:Int:=-28121904495864046520287899242226749425805339891163529698819512823981044246596279138186165449396426047991290733338845360614108270393284591708771334213087825127553838564859798440291687389921618754217163007059431592832791389805009830240166987241793230109000114660807755283108283355281111216106185288007426841804263052523381709991779177132672673908272846152338965255946240
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_exact11_11:add6 (scalarI (if 13=13 then dI else 0)) (dotI (List.range 27) vI (oldColI 13))=B 13 13:=by decide +kernel
theorem B_eval11_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 13 13=D6Short557Anchor.ev e u i (B 13 13):=by
 rw [←B_exact11_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 13=13 then dI else 0)) (dotI (List.range 27) vI (oldColI 13)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 13 j))=
   VC (List.range 27) (V e u i 13) (oldC e u i) 13:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 13 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_exact11_12:add6 (scalarI (if 13=14 then dI else 0)) (dotI (List.range 27) vI (oldColI 14))=B 13 14:=by decide +kernel
theorem B_eval11_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 13 14=D6Short557Anchor.ev e u i (B 13 14):=by
 rw [←B_exact11_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 13=14 then dI else 0)) (dotI (List.range 27) vI (oldColI 14)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 14 j))=
   VC (List.range 27) (V e u i 13) (oldC e u i) 14:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 14 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_11:add6 (scalarI (if 14=13 then dI else 0)) (dotI (List.range 27) wI (oldColI 13))=B 14 13:=by decide +kernel
theorem B_eval12_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 14 13=D6Short557Anchor.ev e u i (B 14 13):=by
 rw [←B_exact12_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 14=13 then dI else 0)) (dotI (List.range 27) wI (oldColI 13)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 13 j))=
   VC (List.range 27) (V e u i 14) (oldC e u i) 13:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 13 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_12:add6 (scalarI (if 14=14 then dI else 0)) (dotI (List.range 27) wI (oldColI 14))=B 14 14:=by decide +kernel
theorem B_eval12_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 14 14=D6Short557Anchor.ev e u i (B 14 14):=by
 rw [←B_exact12_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 14=14 then dI else 0)) (dotI (List.range 27) wI (oldColI 14)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 14 j))=
   VC (List.range 27) (V e u i 14) (oldC e u i) 14:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 14 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat)(hp:p∈S)(hc:c∈S):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) p c=D6Short557Anchor.ev e u i (B p c):=by
 have P:p=13∨p=14:=by simpa [S] using hp
 have C:c=13∨c=14:=by simpa [S] using hc
 rcases P with P|P <;> rcases C with C|C <;> subst p <;> subst c
 · exact B_eval11_11 e u i hu hi
 · exact B_eval11_12 e u i hu hi
 · exact B_eval12_11 e u i hu hi
 · exact B_eval12_12 e u i hu hi
def CB (e:Emb Int K)(u i:K)(p c:Nat):K:=D6Short557Anchor.ev e u i (CI p c)
theorem left_exact11_11:add6 (mul6 (CI 13 13) (B 13 13)) (mul6 (CI 13 14) (B 14 13))=scalarI (if 13=13 then normInt else 0):=by decide +kernel
theorem right_exact11_11:add6 (mul6 (B 13 13) (CI 13 13)) (mul6 (B 13 14) (CI 14 13))=scalarI (if 13=13 then normInt else 0):=by decide +kernel
theorem left_exact11_12:add6 (mul6 (CI 13 13) (B 13 14)) (mul6 (CI 13 14) (B 14 14))=scalarI (if 13=14 then normInt else 0):=by decide +kernel
theorem right_exact11_12:add6 (mul6 (B 13 13) (CI 13 14)) (mul6 (B 13 14) (CI 14 14))=scalarI (if 13=14 then normInt else 0):=by decide +kernel
theorem left_exact12_11:add6 (mul6 (CI 14 13) (B 13 13)) (mul6 (CI 14 14) (B 14 13))=scalarI (if 14=13 then normInt else 0):=by decide +kernel
theorem right_exact12_11:add6 (mul6 (B 14 13) (CI 13 13)) (mul6 (B 14 14) (CI 14 13))=scalarI (if 14=13 then normInt else 0):=by decide +kernel
theorem left_exact12_12:add6 (mul6 (CI 14 13) (B 13 14)) (mul6 (CI 14 14) (B 14 14))=scalarI (if 14=14 then normInt else 0):=by decide +kernel
theorem right_exact12_12:add6 (mul6 (B 14 13) (CI 13 14)) (mul6 (B 14 14) (CI 14 14))=scalarI (if 14=14 then normInt else 0):=by decide +kernel
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
 have R:r=13∨r=14:=by simpa [S] using hr
 have C:c=13∨c=14:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short557Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short557Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short557Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short557Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
 have R:r=13∨r=14:=by simpa [S] using hr
 have C:c=13∨c=14:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short557Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short557Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short557Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short557Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind

#print axioms B_eval
#print axioms norm_nonzero
#print axioms small_left
#print axioms small_right
end D6Short557Small




