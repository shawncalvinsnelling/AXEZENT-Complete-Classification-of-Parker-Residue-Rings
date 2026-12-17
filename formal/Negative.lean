import Base
namespace Parker

-- All entries are squared values. Zero is allowed.
def Magic (n : ℕ) : Prop :=
  ∃ a b c d e f g h i s : ZMod n,
    (∀ x ∈ [a,b,c,d,e,f,g,h,i], IsSquare x) ∧
    [a,b,c,d,e,f,g,h,i].Nodup ∧
    a+b+c=s ∧ d+e+f=s ∧ g+h+i=s ∧ a+d+g=s ∧ b+e+h=s ∧ c+f+i=s ∧
    a+e+i=s ∧ c+e+g=s

def residues (n : ℕ) : List (ZMod n) :=
  ((List.range n).map fun (x : ℕ) => (x : ZMod n) * x).dedup

theorem listed {n : ℕ} [NeZero n] (x : ZMod n) (h : IsSquare x) : x ∈ residues n := by
  obtain ⟨r,rfl⟩ := h
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨r.val,List.mem_range.mpr r.val_lt, by simp⟩)

def keys (n : ℕ) := Std.HashSet.ofList ((residues n).map ZMod.val)

theorem hit {n : ℕ} {x : ZMod n} (hx : x ∈ residues n) : (keys n).contains x.val = true := by
  exact Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_ofList.mpr
    (List.contains_iff_mem.mpr (List.mem_map_of_mem hx)))

def found (n : ℕ) : Bool :=
  let q := residues n
  let seen := keys n
  let yes := fun x : ZMod n => seen.contains x.val
  q.any fun e =>
    let pairs := q.filter fun a => yes (2*e-a)
    pairs.any fun a => pairs.any fun c =>
      let cells := [a,3*e-a-c,c,e+c-a,e,e+a-c,2*e-c,a+c-e,2*e-a]
      yes (3*e-a-c) && yes (e+c-a) && yes (e+a-c) && yes (a+c-e) && decide cells.Nodup

theorem complete {n : ℕ} [NeZero n] (h : Magic n) : found n = true := by
  obtain ⟨a,b,c,d,e,f,g,h,i,s,sq,nd,r,t,u,v,w,x,y,z⟩ := h
  obtain ⟨_,hb,hd,hf,hg,hh,hi⟩ := centered a b c d e f g h i s r t u v w x y z
  have mem : ∀ k ∈ [a,b,c,d,e,f,g,h,i], k ∈ residues n := fun k hk => listed k (sq k hk)
  unfold found
  refine List.any_eq_true.mpr ⟨e,mem e (by simp),?_⟩
  refine List.any_eq_true.mpr ⟨a,List.mem_filter.mpr ⟨mem a (by simp),hit (hi ▸ mem i (by simp))⟩,?_⟩
  refine List.any_eq_true.mpr ⟨c,List.mem_filter.mpr ⟨mem c (by simp),hit (hg ▸ mem g (by simp))⟩,?_⟩
  dsimp only
  rw [← hb,← hd,← hf,← hg,← hh,← hi]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨hit (mem b (by simp)),hit (mem d (by simp))⟩,hit (mem f (by simp))⟩,
    hit (mem h (by simp))⟩,nd⟩

theorem exclusions : ∀ n ∈ table, 2 ≤ n ∧ found n = false := by native_decide

theorem negative {n : ℕ} (hn : n ∈ table) : ¬Magic n := by
  obtain ⟨lo,bad⟩ := exclusions n hn
  haveI : NeZero n := ⟨by omega⟩
  intro h
  exact Bool.false_ne_true (bad.symm.trans (complete h))
#print axioms negative
end Parker
