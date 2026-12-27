import Lean

namespace RR1296D3CLabelIndexCore

abbrev Label := (Fin 4→Fin 2) × (Fin 4→Fin 3)

def bit (k:Nat)(j:Fin 4):Fin 2:=
 match j.val with
 |0=>⟨k/81/8%2,by omega⟩
 |1=>⟨k/81/4%2,by omega⟩
 |2=>⟨k/81/2%2,by omega⟩
 |_=>⟨k/81%2,by omega⟩
def trit (k:Nat)(j:Fin 4):Fin 3:=
 match j.val with
 |0=>⟨k/27%3,by omega⟩
 |1=>⟨k/9%3,by omega⟩
 |2=>⟨k/3%3,by omega⟩
 |_=>⟨k%3,by omega⟩

/-- Exact mixed-radix order of old rrIndexedLabel. -/
def decode (k:Fin 1296):Label:=(bit k.val,trit k.val)

def index (b:Label):Nat:=
 81*(8*(b.1 0).val+4*(b.1 1).val+2*(b.1 2).val+(b.1 3).val)+
 27*(b.2 0).val+9*(b.2 1).val+3*(b.2 2).val+(b.2 3).val

theorem index_lt (b:Label):index b<1296:=by
 have h0:=(b.1 0).isLt
 have h1:=(b.1 1).isLt
 have h2:=(b.1 2).isLt
 have h3:=(b.1 3).isLt
 have h4:=(b.2 0).isLt
 have h5:=(b.2 1).isLt
 have h6:=(b.2 2).isLt
 have h7:=(b.2 3).isLt
 unfold index
 omega

/-- Exact quotient and residue for the two-digit families, proved
    before expanding their eight separate mixed-radix coordinates. -/
theorem index_split (b:Label):
 index b/81=(8*(b.1 0).val+4*(b.1 1).val+2*(b.1 2).val+(b.1 3).val) ∧
 index b%81=(27*(b.2 0).val+9*(b.2 1).val+3*(b.2 2).val+(b.2 3).val):=by
 have h4:=(b.2 0).isLt
 have h5:=(b.2 1).isLt
 have h6:=(b.2 2).isLt
 have h7:=(b.2 3).isLt
 unfold index
 omega

theorem digit_bit0 (a b c d:Nat)(ha:a<2)(hb:b<2)(hc:c<2)(hd:d<2):
 (8*a+4*b+2*c+d)/8%2=a:=by omega
theorem digit_bit1 (a b c d:Nat)(ha:a<2)(hb:b<2)(hc:c<2)(hd:d<2):
 (8*a+4*b+2*c+d)/4%2=b:=by omega
theorem digit_bit2 (a b c d:Nat)(ha:a<2)(hb:b<2)(hc:c<2)(hd:d<2):
 (8*a+4*b+2*c+d)/2%2=c:=by omega
theorem digit_bit3 (a b c d:Nat)(ha:a<2)(hb:b<2)(hc:c<2)(hd:d<2):
 (8*a+4*b+2*c+d)%2=d:=by omega

theorem digit_trit0 (B a b c d:Nat)(ha:a<3)(hb:b<3)(hc:c<3)(hd:d<3):
 (81*B+27*a+9*b+3*c+d)/27%3=a:=by omega
theorem digit_trit1 (B a b c d:Nat)(ha:a<3)(hb:b<3)(hc:c<3)(hd:d<3):
 (81*B+27*a+9*b+3*c+d)/9%3=b:=by omega
theorem digit_trit2 (B a b c d:Nat)(ha:a<3)(hb:b<3)(hc:c<3)(hd:d<3):
 (81*B+27*a+9*b+3*c+d)/3%3=c:=by omega
theorem digit_trit3 (B a b c d:Nat)(ha:a<3)(hb:b<3)(hc:c<3)(hd:d<3):
 (81*B+27*a+9*b+3*c+d)%3=d:=by omega

theorem decode_index (b:Label):decode ⟨index b,index_lt b⟩=b:=by
 have h0:=(b.1 0).isLt
 have h1:=(b.1 1).isLt
 have h2:=(b.1 2).isLt
 have h3:=(b.1 3).isLt
 have h4:=(b.2 0).isLt
 have h5:=(b.2 1).isLt
 have h6:=(b.2 2).isLt
 have h7:=(b.2 3).isLt
 have H0: index b/81/8%2=(b.1 0).val:=by
   rw [(index_split b).1]
   exact digit_bit0 _ _ _ _ h0 h1 h2 h3
 have H1: index b/81/4%2=(b.1 1).val:=by
   rw [(index_split b).1]
   exact digit_bit1 _ _ _ _ h0 h1 h2 h3
 have H2: index b/81/2%2=(b.1 2).val:=by
   rw [(index_split b).1]
   exact digit_bit2 _ _ _ _ h0 h1 h2 h3
 have H3: index b/81%2=(b.1 3).val:=by
   rw [(index_split b).1]
   exact digit_bit3 _ _ _ _ h0 h1 h2 h3
 have H4: index b/27%3=(b.2 0).val:=by
   unfold index
   exact digit_trit0 _ _ _ _ _ h4 h5 h6 h7
 have H5: index b/9%3=(b.2 1).val:=by
   unfold index
   exact digit_trit1 _ _ _ _ _ h4 h5 h6 h7
 have H6: index b/3%3=(b.2 2).val:=by
   unfold index
   exact digit_trit2 _ _ _ _ _ h4 h5 h6 h7
 have H7: index b%3=(b.2 3).val:=by
   unfold index
   exact digit_trit3 _ _ _ _ _ h4 h5 h6 h7
 apply Prod.ext
 · funext j
   have H:j.val=0∨j.val=1∨j.val=2∨j.val=3:=by omega
   rcases H with H|H|H|H
   · have E:j=(0:Fin 4):=Fin.ext H
     subst j
     exact Fin.ext H0
   · have E:j=(1:Fin 4):=Fin.ext H
     subst j
     exact Fin.ext H1
   · have E:j=(2:Fin 4):=Fin.ext H
     subst j
     exact Fin.ext H2
   · have E:j=(3:Fin 4):=Fin.ext H
     subst j
     exact Fin.ext H3
 · funext j
   have H:j.val=0∨j.val=1∨j.val=2∨j.val=3:=by omega
   rcases H with H|H|H|H
   · have E:j=(0:Fin 4):=Fin.ext H
     subst j
     exact Fin.ext H4
   · have E:j=(1:Fin 4):=Fin.ext H
     subst j
     exact Fin.ext H5
   · have E:j=(2:Fin 4):=Fin.ext H
     subst j
     exact Fin.ext H6
   · have E:j=(3:Fin 4):=Fin.ext H
     subst j
     exact Fin.ext H7

theorem decode_surjective:Function.Surjective decode:=by
 intro b
 exact ⟨⟨index b,index_lt b⟩,decode_index b⟩

theorem all_from_indexed (P:Label→Prop)(h:∀ k:Fin 1296,P (decode k)):
 ∀ b,P b:=by
 intro b
 obtain ⟨k,hk⟩:=decode_surjective b
 rw [←hk]
 exact h k

/-- Exactly the old 54 blocks in groups of 24, including first group. -/
def groupIndex (q:Fin 54)(r:Fin 24):Fin 1296:=
 ⟨q.val*24+r.val,by have hq:=q.isLt;have hr:=r.isLt;omega⟩
theorem every_group_index (k:Fin 1296):
 ∃ q:Fin 54,∃r:Fin 24,groupIndex q r=k:=by
 let q:Fin 54:=⟨k.val/24,by have h:=k.isLt;omega⟩
 let r:Fin 24:=⟨k.val%24,by omega⟩
 refine ⟨q,r,?_⟩
 apply Fin.ext
 simp [groupIndex,q,r]
 omega
theorem all_from_groups (P:Label→Prop)
 (h:∀q:Fin 54,∀r:Fin 24,P (decode (groupIndex q r))):
 ∀b,P b:=by
 apply all_from_indexed P
 intro k
 obtain ⟨q,r,hkr⟩:=every_group_index k
 rw [←hkr]
 exact h q r

#print axioms index_lt
#print axioms index_split
#print axioms digit_bit0
#print axioms digit_bit1
#print axioms digit_bit2
#print axioms digit_bit3
#print axioms digit_trit0
#print axioms digit_trit1
#print axioms digit_trit2
#print axioms digit_trit3
#print axioms decode_index
#print axioms decode_surjective
#print axioms all_from_indexed
#print axioms every_group_index
#print axioms all_from_groups
end RR1296D3CLabelIndexCore
