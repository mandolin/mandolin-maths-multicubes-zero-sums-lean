import D6Short543Coeff
import D6RankFourSmallCancel
namespace D6Short543Small
open D6Short543Anchor D6Short543Coeff D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6RankFourSmallCancel
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
def BI (r c:Nat):Six Int:=((#[#[⟨⟨(-185823631562688),(-180568948505376),(-82757389323072)⟩,⟨0,0,0⟩⟩,⟨⟨110958261526656,82905503472192,59875306452384⟩,⟨0,0,0⟩⟩,⟨⟨(-61028828166720),(-77564752620960),(-24365601557280)⟩,⟨0,0,0⟩⟩,⟨⟨31036890080640,19936707743520,15075610505280⟩,⟨0,0,0⟩⟩],#[⟨⟨651555150797760,483162750567840,401464844907360⟩,⟨0,0,0⟩⟩,⟨⟨(-355711898617536),(-298551125983872),(-227934970551264)⟩,⟨0,0,0⟩⟩,⟨⟨250564287903360,162838545876000,144775095126720⟩,⟨0,0,0⟩⟩,⟨⟨(-74585016190848),(-78199982290656),(-49320778398432)⟩,⟨0,0,0⟩⟩],#[⟨⟨(-520386125765184),(-433311454742688),(-432063730912416)⟩,⟨0,0,0⟩⟩,⟨⟨312131372742720,287610378261120,221652907417440⟩,⟨0,0,0⟩⟩,⟨⟨(-183924593823360),(-133203521193120),(-171171559165440)⟩,⟨0,0,0⟩⟩,⟨⟨48114319934976,58192377052512,39508078083744⟩,⟨0,0,0⟩⟩],#[⟨⟨158017882428672,167530526842944,48477977127648⟩,⟨0,0,0⟩⟩,⟨⟨(-122618618877120),(-48811853081280),(-54004515611520)⟩,⟨0,0,0⟩⟩,⟨⟨36207176022720,84468490691520,6681593646240⟩,⟨0,0,0⟩⟩,⟨⟨(-32372944644480),14607401660160,(-4482986957280)⟩,⟨0,0,0⟩⟩]]:Array (Array (Six Int)))[r]?.getD #[])[c]?.getD zero6
def CI (r c:Nat):Six Int:=((#[#[⟨⟨(-12469216479373728),(-9842506223208314),(-7716856122001405)⟩,⟨0,0,0⟩⟩,⟨⟨(-21712908870835362),(-17144919394433271),(-13542337566957385)⟩,⟨0,0,0⟩⟩,⟨⟨(-27777083333998814),(-22165852253071773),(-17527600295714818)⟩,⟨0,0,0⟩⟩,⟨⟨(-32674609924784484),(-25814059638348700),(-20488030424424579)⟩,⟨0,0,0⟩⟩],#[⟨⟨(-35424585311770512),(-27852058992692256),(-22150802435995260)⟩,⟨0,0,0⟩⟩,⟨⟨(-62181399247028698),(-49284484495139926),(-39133148754099756)⟩,⟨0,0,0⟩⟩,⟨⟨(-80348820335107514),(-63730055181268006),(-50497578069546012)⟩,⟨0,0,0⟩⟩,⟨⟨(-94015728312032268),(-74576578825904004),(-59240101398384320)⟩,⟨0,0,0⟩⟩],#[⟨⟨(-28310686516815202),(-22537530638189074),(-18058265908040220)⟩,⟨0,0,0⟩⟩,⟨⟨(-50671791231861400),(-40383490177305010),(-32133755222612696)⟩,⟨0,0,0⟩⟩,⟨⟨(-66004623139914922),(-52188629912080276),(-41537489827881868)⟩,⟨0,0,0⟩⟩,⟨⟨(-77112602656364642),(-61404265068328670),(-48721137369090692)⟩,⟨0,0,0⟩⟩],#[⟨⟨(-17606626865106618),(-14263938728455636),(-11127941681775261)⟩,⟨0,0,0⟩⟩,⟨⟨(-31474949239705704),(-24990206754227193),(-19761695775364563)⟩,⟨0,0,0⟩⟩,⟨⟨(-40494051732512830),(-32312724743973073),(-25685653123447424)⟩,⟨0,0,0⟩⟩,⟨⟨(-47718813398155738),(-37811379900391586),(-29935539252812351)⟩,⟨0,0,0⟩⟩]]:Array (Array (Six Int)))[r]?.getD #[])[c]?.getD zero6
def DB:Int:=1385833969612418926887252480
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
def B (e:Emb Int K)(u i:K)(r c:Nat):K:=D6Short543Anchor.ev e u i (BI r c)
def C (e:Emb Int K)(u i:K)(r c:Nat):K:=D6Short543Anchor.ev e u i (CI r c)
theorem eval_dir (e:Emb Int K)(u i:K)(r j:Nat):D6Short543Anchor.ev e u i (dirI r j)=dir e u i r j:=by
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
end D6Short543Small
