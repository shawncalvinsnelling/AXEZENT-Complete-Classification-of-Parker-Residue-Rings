import Base
import Seeds
namespace Parker
set_option maxRecDepth 8192

def vals (t : Seed) (i : Fin 9) : ℤ := t.2.1[i.val]!
def valid (t : Seed) : Prop :=
  Lines (vals t) ∧ (∀ i j, (t.1:ℤ) ∣ vals t i - vals t j → i = j) ∧
  ∀ i, (t.1:ℤ) ∣ vals t i - t.2.2[i.val]! * t.2.2[i.val]!
instance (t : Seed) : Decidable (valid t) := by unfold valid; infer_instance

theorem goodSeeds : ∀ t ∈ seeds, valid t := by native_decide

def bases := seeds.map Prod.fst
theorem baseWorks (n : ℕ) (hn : n ∈ bases) : Works n := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hn
  obtain ⟨h1,h2,h3⟩ := goodSeeds t ht
  exact ⟨vals t,fun i => ⟨_,h3 i⟩,h2,h1⟩

def factors : List ℕ := [64,9,25,49,11,13,17,19,23,31,43,47,67]
def divs : List ℕ → List ℕ
  | [] => [1]
  | a::l => ((List.range (a+1)).filter fun i => decide (i ∣ a)).flatMap
          fun i => (divs l).map (i * ·)

theorem listedDiv (l : List ℕ) (hl : 0 < l.prod) (n : ℕ) (h : n ∣ l.prod) :
    n ∈ divs l := by
  induction l generalizing n with
  | nil => simp [divs,Nat.eq_one_of_dvd_one (by simpa using h : n ∣ 1)]
  | cons a l ih =>
    rw [List.prod_cons] at h hl
    have ha := Nat.pos_of_mul_pos_right hl
    have hm := Nat.pos_of_mul_pos_left hl
    obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp h
    exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd ha hi)),decide_eq_true hi⟩,
      List.mem_map.mpr ⟨j,ih hm j hj,rfl⟩⟩

def covers (n m : ℕ) := m*(n/m) = n ∧ m.Coprime (n/m)
instance (n m : ℕ) : Decidable (covers n m) := by unfold covers; infer_instance

theorem coverage : ∀ n ∈ divs factors, n = 1 ∨ n ∈ table ∨ ∃ m ∈ bases, covers n m := by
  native_decide

theorem finiteCase (n : ℕ) (hn : 2 ≤ n) (hd : n ∣ factors.prod) (ht : n ∉ table) : Works n := by
  rcases coverage n (listedDiv factors (by decide) n hd) with h|h|⟨m,hm,e,cop⟩
  · omega
  · contradiction
  · exact e ▸ grow (baseWorks m hm) cop

theorem smallCase : ∀ p ∈ List.range 400, Nat.Prime p →
    p ∈ bases ∨ p = 2 ∨ p^2 ∣ factors.prod ∨ (9 ≤ p ∧ p ∣ factors.prod) := by native_decide

#print axioms finiteCase
end Parker
