import D6Short542Coeff
import D6RankFourSmallCancel
namespace D6Short542Small
open D6Short542Anchor D6Short542Coeff D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6RankFourSmallCancel
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
def BI (r c:Nat):Six Int:=((#[#[⟨⟨(-168993984),(-29592128),27980064⟩,⟨0,0,0⟩⟩,⟨⟨41397120,21486240,(-42280960)⟩,⟨0,0,0⟩⟩,⟨⟨(-11535040),11557600,49327840⟩,⟨0,0,0⟩⟩,⟨⟨(-49238656),5034368,(-40789344)⟩,⟨0,0,0⟩⟩],#[⟨⟨137633152,4957184,108264768⟩,⟨0,0,0⟩⟩,⟨⟨6147136,64209952,13015104⟩,⟨0,0,0⟩⟩,⟨⟨(-77070400),(-130159520),(-61012480)⟩,⟨0,0,0⟩⟩,⟨⟨111300288,116096256,99974912⟩,⟨0,0,0⟩⟩],#[⟨⟨242030848,(-82632704),(-46748288)⟩,⟨0,0,0⟩⟩,⟨⟨(-224722240),(-51758240),22921280⟩,⟨0,0,0⟩⟩,⟨⟨210751936,88280992,38742464⟩,⟨0,0,0⟩⟩,⟨⟨(-175920704),(-168674688),(-33229376)⟩,⟨0,0,0⟩⟩],#[⟨⟨(-196416),(-41943232),(-93765024)⟩,⟨0,0,0⟩⟩,⟨⟨(-15426112),37610496,70836032⟩,⟨0,0,0⟩⟩,⟨⟨(-41512192),(-6340224),(-53396768)⟩,⟨0,0,0⟩⟩,⟨⟨35610816,16557312,53707424⟩,⟨0,0,0⟩⟩]]:Array (Array (Six Int)))[r]?.getD #[])[c]?.getD zero6
def CI (r c:Nat):Six Int:=((#[#[⟨⟨3319651955162915,2593499632936691,1666466930901083⟩,⟨0,0,0⟩⟩,⟨⟨4091210983687494,3334465586225932,3122736193899310⟩,⟨0,0,0⟩⟩,⟨⟨5604133653375617,4418395062004371,3144463583155625⟩,⟨0,0,0⟩⟩,⟨⟨5982318223178679,4672930456378875,4119786839734979⟩,⟨0,0,0⟩⟩],#[⟨⟨12613836107540768,8022938100184181,6600398735399111⟩,⟨0,0,0⟩⟩,⟨⟨14510150657659647,13309975788334758,10603858884064511⟩,⟨0,0,0⟩⟩,⟨⟨20999249231767003,15103676961090375,11879372619087708⟩,⟨0,0,0⟩⟩,⟨⟨21149922753110814,18021457571467697,14713093852617755⟩,⟨0,0,0⟩⟩],#[⟨⟨12074960016338380,9479833511409709,8485871906525572⟩,⟨0,0,0⟩⟩,⟨⟨19321974445564559,15358778298103442,11207673655947730⟩,⟨0,0,0⟩⟩,⟨⟨23025806519552111,18093673112772247,15186926788172172⟩,⟨0,0,0⟩⟩,⟨⟨26913589554764890,21725203697557701,16399881364156758⟩,⟨0,0,0⟩⟩],#[⟨⟨3691779259592733,5491147856562540,2664153541912918⟩,⟨0,0,0⟩⟩,⟨⟨9157126636144837,4820036013187104,5110127261952784⟩,⟨0,0,0⟩⟩,⟨⟨8393691812016790,9001901978362544,6007071668833212⟩,⟨0,0,0⟩⟩,⟨⟨12722998672904927,7927162857712132,7014634745804988⟩,⟨0,0,0⟩⟩]]:Array (Array (Six Int)))[r]?.getD #[])[c]?.getD zero6
def DB:Int:=2072369232520088623360
def dirI (r j:Nat):Six Int:=if r=0 then vI j else if r=1 then wI j else if r=2 then xI j else yI j
def BR (r c:Nat):Six Int:=add6 (scalarI (if r=c then dI else 0)) (dotI (List.range 21) (dirI r) (fun j=>oldCI j (15+c)))
theorem B0_exact (c:Fin 4):BR 0 c.val=BI 0 c.val:=by revert c;decide +kernel
theorem B1_exact (c:Fin 4):BR 1 c.val=BI 1 c.val:=by revert c;decide +kernel
theorem B2_exact (c:Fin 4):BR 2 c.val=BI 2 c.val:=by revert c;decide +kernel
theorem B3_exact (c:Fin 4):BR 3 c.val=BI 3 c.val:=by revert c;decide +kernel
theorem B_exact (r c:Nat)(hr:r<4)(hc:c<4):BR r c=BI r c:=by
 have h:r=0∨r=1∨r=2∨r=3:=by omega
 rcases h with h|h|h|h
 · rw [h];exact B0_exact ⟨c,hc⟩
 · rw [h];exact B1_exact ⟨c,hc⟩
 · rw [h];exact B2_exact ⟨c,hc⟩
 · rw [h];exact B3_exact ⟨c,hc⟩
theorem small_left_exact (r c:Fin 4):dotI (List.range 4) (CI r.val) (fun j=>BI j c.val)=scalarI (if r=c then DB else 0):=by revert r c;decide +kernel
theorem small_right_exact (r c:Fin 4):dotI (List.range 4) (BI r.val) (fun j=>CI j c.val)=scalarI (if r=c then DB else 0):=by revert r c;decide +kernel
theorem DB_nonzero:DB≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
def dir (e:Emb Int K)(u i:K)(r j:Nat):K:=if r=0 then v e u i j else if r=1 then w e u i j else if r=2 then x e u i j else y e u i j
def B (e:Emb Int K)(u i:K)(r c:Nat):K:=D6Short542Anchor.ev e u i (BI r c)
def C (e:Emb Int K)(u i:K)(r c:Nat):K:=D6Short542Anchor.ev e u i (CI r c)
theorem eval_dir (e:Emb Int K)(u i:K)(r j:Nat):D6Short542Anchor.ev e u i (dirI r j)=dir e u i r j:=by
 unfold dirI dir
 split <;> (try split) <;> (try split) <;> simp only [ev_v,ev_w,ev_x,ev_y]
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<4)(hc:c<4):
 B e u i r c=(if r=c then d0 e else 0)+VC (List.range 21) (dir e u i r) (oldC e u i) (15+c):=by
 unfold B
 rw [←B_exact r c hr hc]
 unfold BR
 change D6RankTwo538.ev e u i (add6 (scalarI (if r=c then dI else 0)) (dotI (List.range 21) (dirI r) (fun j=>oldCI j (15+c))))=_
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 21) (fun j=>D6RankTwo538.ev e u i (dirI r j)) (fun j=>D6RankTwo538.ev e u i (oldCI j (15+c)))=
    VC (List.range 21) (dir e u i r) (oldC e u i) (15+c):=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact eval_dir e u i r j
   · intro j hj;rfl
 rw [E]
 by_cases h:r=c <;> simp [h,dI,d0,e.zero]
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<4)(hc:c<4):
 dot (List.range 4) (C e u i r) (fun j=>B e u i j c)=e.f DB*δ r c:=by
 have H:=congrArg (D6RankTwo538.ev e u i) (small_left_exact ⟨r,hr⟩ ⟨c,hc⟩)
 rw [ev_dot e u i hu hi,ev_scalar] at H
 change dot (List.range 4) (C e u i r) (fun j=>B e u i j c)=e.f (if (⟨r,hr⟩:Fin 4)=⟨c,hc⟩ then DB else 0) at H
 rw [H]
 unfold δ
 by_cases h:r=c
 · subst c;simp;grind
 · have Hn:(⟨r,hr⟩:Fin 4)≠⟨c,hc⟩:=by intro hh;exact h (congrArg Fin.val hh)
   simp [h,Hn,e.zero];grind
#print axioms B_exact
#print axioms small_left_exact
#print axioms small_right_exact
#print axioms B_eval
#print axioms small_left
end D6Short542Small
