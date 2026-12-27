import Lean
namespace RR1296D3CDescriptorOrderCore
def block {α:Type} (key size:α→Nat)(x:α):List (Nat×Nat) :=
  (List.range (size x)).map fun j => (key x,j)

theorem block_nodup {α:Type} (key size:α→Nat)(x:α):
    (block key size x).Nodup := by
  unfold block
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp ?_ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
  intro a b h he
  exact h (congrArg Prod.snd he)

theorem block_key {α:Type}(key size:α→Nat)(x:α)(p:Nat×Nat)
    (hm:p∈block key size x):p.1=key x := by
  rcases List.mem_map.mp hm with ⟨a,ha,rfl⟩
  rfl

theorem block_concat_nodup {α:Type}(key size:α→Nat)
    (hk:∀x y,key x=key y→x=y)(xs:List α)(hn:xs.Nodup):
    (xs.flatMap (block key size)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    rcases List.nodup_cons.mp hn with ⟨hnx,hnxs⟩
    refine ⟨block_nodup key size x,ih hnxs,?_⟩
    intro p hp q hq he
    subst q
    rcases List.mem_flatMap.mp hq with ⟨y,hy,hyp⟩
    have h1:=block_key key size x p hp
    have h2:=block_key key size y p hyp
    have h3:=hk x y (h1.symm.trans h2)
    subst y
    exact hnx hy

def descriptors (s:Fin 9→Nat)(v:Fin 4→Nat):List (Nat×Nat) :=
 ((List.finRange 9).flatMap fun g => (List.range (s g)).map fun h => (g.val,h)) ++
 ((List.finRange 4).flatMap fun g => (List.range (v g)).map fun h => (9+g.val,h))

theorem descriptors_nodup (s:Fin 9→Nat)(v:Fin 4→Nat):
    (descriptors s v).Nodup := by
  change ((List.finRange 9).flatMap (block Fin.val s) ++
    (List.finRange 4).flatMap (block (fun g=>9+g.val) v)).Nodup
  rw [List.nodup_append]
  refine ⟨block_concat_nodup Fin.val s (fun x y h=>Fin.ext h) _ (List.nodup_finRange 9),
    block_concat_nodup (fun g=>9+g.val) v (fun x y h=>Fin.ext (by omega)) _ (List.nodup_finRange 4),?_⟩
  intro p hp q hq he
  subst q
  rcases List.mem_flatMap.mp hp with ⟨x,hx,hxp⟩
  rcases List.mem_flatMap.mp hq with ⟨y,hy,hyp⟩
  have h1:=block_key Fin.val s x p hxp
  have h2:=block_key (fun g=>9+g.val) v y p hyp
  have h3:=x.isLt
  omega

theorem descriptor_getD_inj (s:Fin 9→Nat)(v:Fin 4→Nat)
    (i j:Fin (descriptors s v).length)
    (h:(descriptors s v).getD i.val (0,0)=(descriptors s v).getD j.val (0,0)): i=j := by
  change ((descriptors s v)[i.val]?).getD (0,0)=((descriptors s v)[j.val]?).getD (0,0) at h
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt] at h
  exact Fin.ext ((List.getElem_inj (descriptors_nodup s v)).mp h)

theorem descriptor_unique_index (s:Fin 9→Nat)(v:Fin 4→Nat)
    (p:Nat×Nat)(hp:p∈descriptors s v):
    ∃i:Fin (descriptors s v).length,
       (descriptors s v).getD i.val (0,0)=p ∧
       ∀j:Fin (descriptors s v).length,(descriptors s v).getD j.val (0,0)=p→j=i := by
  rcases List.mem_iff_getElem.mp hp with ⟨i,hi,hp⟩
  have he:(descriptors s v).getD i (0,0)=p := by
    change ((descriptors s v)[i]?).getD (0,0)=p
    rw [List.getElem?_eq_getElem hi]
    exact hp
  exact ⟨⟨i,hi⟩,he,fun j h=>descriptor_getD_inj s v j ⟨i,hi⟩ (h.trans he.symm)⟩

def prefixSize {α:Type} (size:α→Nat)(xs:List α)(i:Nat):Nat :=
 ((xs.take i).map size).sum

theorem block_length {α:Type}(key size:α→Nat)(x:α):
    (block key size x).length=size x := by simp [block]
theorem prefix_length {α:Type}(key size:α→Nat)(xs:List α)(i:Nat):
    ((xs.take i).flatMap (block key size)).length=prefixSize size xs i := by
  rw [List.length_flatMap]
  simp [prefixSize,block_length]
theorem block_concat_index {α:Type}(key size:α→Nat)(xs:List α)
    (i:Nat)(hi:i<xs.length)(h:Nat)(hh:h<size xs[i]) :
    (xs.flatMap (block key size))[prefixSize size xs i+h]?=some (key xs[i],h) := by
  have H : xs.flatMap (block key size) =
      (xs.take i).flatMap (block key size) ++
        (block key size xs[i] ++ (xs.drop (i+1)).flatMap (block key size)) := calc
    _ = ((xs.take i)++xs.drop i).flatMap (block key size) :=
      congrArg (fun l=>l.flatMap (block key size)) (List.take_append_drop i xs).symm
    _ = _ := by rw [List.flatMap_append,List.drop_eq_getElem_cons hi,List.flatMap_cons]
  rw [H]
  rw [List.getElem?_append_right (by rw [prefix_length]; omega)]
  rw [show prefixSize size xs i+h-((xs.take i).flatMap (block key size)).length=h by rw [prefix_length]; omega]
  rw [List.getElem?_append_left (by rw [block_length]; exact hh)]
  simp [block,List.getElem?_range hh]

theorem finRange_get (g:Fin n) (hg:g.val<(List.finRange n).length):
    (List.finRange n)[g.val]=g := by
  rw [List.getElem_finRange hg]
  exact Fin.ext rfl

def fixedIndex (s:Fin 9→Nat)(g:Fin 9)(h:Nat):Nat :=
  prefixSize s (List.finRange 9) g.val+h
def activeIndex (s:Fin 9→Nat)(v:Fin 4→Nat)(g:Fin 4)(h:Nat):Nat :=
  ((List.finRange 9).map s).sum + prefixSize v (List.finRange 4) g.val+h

theorem fixedIndex_exact (s:Fin 9→Nat)(v:Fin 4→Nat)(g:Fin 9)(h:Nat)(hh:h<s g):
    (descriptors s v)[fixedIndex s g h]?=some (g.val,h) := by
  have hg:g.val<(List.finRange 9).length := by simp
  have h0:(List.finRange 9)[g.val]=g:=finRange_get g hg
  have H:=block_concat_index Fin.val s (List.finRange 9) g.val hg h (by rw [h0]; exact hh)
  rw [h0] at H
  have hi := (List.getElem?_eq_some_iff.mp H).1
  change ((List.finRange 9).flatMap (block Fin.val s) ++
    (List.finRange 4).flatMap (block (fun g=>9+g.val) v))[fixedIndex s g h]?=some (g.val,h)
  unfold fixedIndex
  rw [List.getElem?_append_left hi]
  exact H

theorem activeIndex_exact (s:Fin 9→Nat)(v:Fin 4→Nat)(g:Fin 4)(h:Nat)(hh:h<v g):
    (descriptors s v)[activeIndex s v g h]?=some (9+g.val,h) := by
  have hg:g.val<(List.finRange 4).length := by simp
  have h0:(List.finRange 4)[g.val]=g:=finRange_get g hg
  have H:=block_concat_index (fun x=>9+x.val) v (List.finRange 4) g.val hg h (by rw [h0]; exact hh)
  rw [h0] at H
  have Hlen:((List.finRange 9).flatMap (block Fin.val s)).length=((List.finRange 9).map s).sum := by
    rw [List.length_flatMap]
    simp [block_length]
  change ((List.finRange 9).flatMap (block Fin.val s) ++
    (List.finRange 4).flatMap (block (fun g=>9+g.val) v))[activeIndex s v g h]?=some (9+g.val,h)
  rw [List.getElem?_append_right (by unfold activeIndex; rw [Hlen]; omega)]
  rw [show activeIndex s v g h-((List.finRange 9).flatMap (block Fin.val s)).length=
        prefixSize v (List.finRange 4) g.val+h by unfold activeIndex; rw [Hlen]; omega]
  exact H

#print axioms finRange_get
#print axioms fixedIndex_exact
#print axioms activeIndex_exact
#print axioms block_length
#print axioms prefix_length
#print axioms block_concat_index
#print axioms block_nodup
#print axioms block_key
#print axioms block_concat_nodup
#print axioms descriptors_nodup
#print axioms descriptor_getD_inj
#print axioms descriptor_unique_index
end RR1296D3CDescriptorOrderCore
