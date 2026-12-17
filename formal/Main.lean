import Negative
import Positive
namespace Parker

theorem toMagic {n : ℕ} (h : Works n) : Magic n := by
  obtain ⟨f,sq,inj,hl⟩ := h
  let x : Fin 9 → ZMod n := fun i => (f i : ZMod n)
  have hx (i : Fin 9) : IsSquare (x i) := by
    obtain ⟨r,hr⟩ := sq i
    exact ⟨(r:ZMod n),by simpa [x] using ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hr).symm⟩
  have hi : Function.Injective x := by
    intro i j he
    exact inj i j ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he.symm)
  have hs (i j k : Fin 9) (mem : [i,j,k] ∈
    [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],[0,4,8],[2,4,6]]) :
      x i+x j+x k = 3*x 4 := by
    simpa [x] using congrArg (fun z : ℤ => (z : ZMod n)) (hl i j k mem)
  refine ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,3*x 4,?_,?_,?_⟩
  · simp [hx]
  · simpa [List.ofFn_succ] using List.nodup_ofFn.mpr hi
  · repeat' apply And.intro
    all_goals apply hs; decide

theorem classification (n : ℕ) (hn : 2 ≤ n) : ¬ Magic n ↔ n ∈ table := by
  constructor
  · intro h
    by_contra ht
    exact h (toMagic (positive n hn ht))
  · exact negative

def IsParker (n : ℕ) := 2 ≤ n ∧ ¬ Magic n

theorem allRings (n : ℕ) : IsParker n ↔ n ∈ table := by
  constructor
  · exact fun h => (classification n h.1).mp h.2
  · exact fun h => ⟨(exclusions n h).1,negative h⟩

theorem cain93 : IsParker 201 ∧ 201 % 2 = 1 ∧
    ∀ n, IsParker n → n % 2 = 1 → n ≤ 201 := by
  have h := maxima IsParker (fun n => by rw [classificationRun,allRings])
  exact ⟨h.2.1,rfl,h.2.2.2⟩

theorem cain94 : IsParker 3216 ∧ ∀ n, IsParker n → n ≤ 3216 := by
  have h := maxima IsParker (fun n => by rw [classificationRun,allRings])
  exact ⟨h.1,h.2.2.1⟩
#print axioms classification
#print axioms cain93
#print axioms cain94
end Parker
