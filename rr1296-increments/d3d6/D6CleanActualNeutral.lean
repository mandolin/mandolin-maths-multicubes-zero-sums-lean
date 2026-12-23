import D6CleanPortOpsMap
namespace AtlasD6ActualNeutral
open AtlasD6AllActualRoots AtlasD6ActualFourFold AtlasD6Root215 AtlasD6ActualRoot228 AtlasD6ActualLateSimpleRoots AtlasD6ActualStartupSession AtlasD6ActualLowerProduct AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6AllSupportRoots AtlasD6ActualCofWitness AtlasD6NeutralRaw
open D6FormalActualPorts D6Tag1ActualCRT
def neutral (i:Fin 364):ℤ:=if h:i.val<137 then nv ⟨i.val,h⟩ else if i.val∈([138,140,144,146,150,152,156,158,162,164,168,170,172,174,182,208,210,212,214,216,218,229,231,242,253,275,285,318,359]:List Nat) then 1 else 0
lemma v137_neutral:v137 neutral=nv := by
 funext i
 simp [v137,neutral,i.isLt]
lemma q_neutral:q neutral=1 := by
 unfold q
 rw [v137_neutral]
 exact nQ
lemma neutral_roots :∀i:Fin 364,d (fullBase (fun _=>1) neutral) neutral i=1 := by
 intro i
 simp only [d,B,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,baseAllSupport,fullBase,base215,base228,lateBase]
 -- all root branches set to one by eta=0, xi=1 and q=1, independently of operands
 simp only [q_neutral,ctrXi,ctrEta,rawQ,neutral]
 norm_num
 norm_num [a171,rawQ,neutral]
#print axioms neutral_roots
end AtlasD6ActualNeutral