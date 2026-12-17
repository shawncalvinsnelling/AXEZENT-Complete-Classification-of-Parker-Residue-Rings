import Base
import Data
namespace Parker

def small (i : Fin 11) : ℤ := [2,3,5,7,11,13,17,19,23,29,0][i.val]!
def sign (s : Fin 10 → Bool) (i : Fin 11) : ℤ :=
  if h : i.val < 10 then if s ⟨i.val,h⟩ then 1 else -1 else 0
def val (g : Grid) (i : Fin 9) := ((g[i.val]!).map small).prod
def colour (s : Fin 10 → Bool) (g : Grid) (i : Fin 9) := ((g[i.val]!).map (sign s)).prod

set_option maxRecDepth 4096
def shape (g : Grid) : Prop :=
  Lines (val g) ∧ 0 < val g 4 ∧ (∀ i, 0 ≤ val g i ∧ val g i < 400) ∧
  ∀ i j, val g i = val g j → i = j
instance (g : Grid) : Decidable (shape g) := by unfold shape; infer_instance
def matchesSign (s : Fin 10 → Bool) (g : Grid) : Prop :=
  ∀ i, colour s g 4 * colour s g i ≠ -1
instance (s : Fin 10 → Bool) (g : Grid) : Decidable (matchesSign s g) := by
  unfold matchesSign; infer_instance

theorem shapes : ∀ g ∈ grids, shape g := by native_decide
theorem cover : ∀ s : Fin 10 → Bool, ∃ g ∈ grids, matchesSign s g := by native_decide

theorem large (p : ℕ) [Fact p.Prime] (hp : 400 ≤ p) : Works p := by
  let s : Fin 10 → Bool := fun j => decide (legendreSym p (small j.castSucc) = 1)
  have chars (i : Fin 11) : legendreSym p (small i) = sign s i := by
    by_cases h : i.val < 10
    · have bd : ∀ j : Fin 11, j.val < 10 → 0 < small j ∧ small j < 400 := by decide
      have lt := bd i h
      have hn : (small i : ZMod p) ≠ 0 := by
        rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
        intro hd
        have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
        omega
      have id : (⟨i.val,h⟩ : Fin 10).castSucc = i := rfl
      simp only [sign,h,dif_pos,s,id,decide_eq_true_eq]
      rcases legendreSym.eq_one_or_neg_one p hn with hz|hz <;> simp [hz]
    · have h10 : i = 10 := by omega
      subst i
      exact legendreSym.at_zero p
  have prod (l : Code) : legendreSym p (l.map small).prod = (l.map (sign s)).prod := by
    induction l with
    | nil => exact legendreSym.at_one p
    | cons a l ih => simp only [List.map_cons,List.prod_cons,legendreSym.mul,chars,ih]
  obtain ⟨g,hg,ok⟩ := cover s
  obtain ⟨lines,pos,bd,inj⟩ := shapes g hg
  let f := val g
  have less (i j : Fin 9) : (f i-f j).natAbs < (p:ℤ).natAbs := by
    have := bd i
    have := bd j
    unfold f
    omega
  have nz : (f 4 : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := bd 4
    unfold f
    intro h
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
    omega
  refine ⟨fun i => f 4 * f i,?_,?_,?_⟩
  · intro i
    have hs : IsSquare ((↑(f 4*f i)) : ZMod p) := by
      by_contra bad
      have he := (legendreSym.eq_neg_one_iff p).mpr bad
      rw [legendreSym.mul] at he
      unfold f val at he
      rw [prod,prod] at he
      exact ok i he
    obtain ⟨r,hr⟩ := hs
    obtain ⟨y,hy⟩ := ZMod.intCast_surjective r
    refine ⟨y,?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,hr,Int.cast_mul,hy,sub_self]
  · intro i j h
    rw [← mul_sub,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul] at h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ((mul_eq_zero.mp h).resolve_left nz)
    exact inj i j (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (less i j)))
  · intro i j k mem
    have hl : f i+f j+f k = 3*f 4 := lines i j k mem
    rw [← mul_add,← mul_add,hl]
    ring

#print axioms large
end Parker
