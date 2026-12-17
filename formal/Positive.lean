import Cover
import Finite
namespace Parker

theorem oddProgress {p k : ℕ} (hp : Nat.Prime p) (odd : 2 < p) (big : 9 ≤ p^k) :
    Works (p^(k+1)) := by
  have h := hp.eq_two_or_odd.resolve_left (by omega)
  have hv : 2*(((p:ℤ)+1)/2) = 1+(p:ℤ)*1 := by omega
  unfold Works
  rw [Nat.cast_pow, pow_succ']
  exact ⟨_,oddConstruction p _ _ (by omega) hv k (by exact_mod_cast big)⟩

theorem twoProgress (k : ℕ) (hk : 7 ≤ k) : Works (2^k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : 9 ≤ 2^(4+j) := Nat.le_trans (by decide : 9 ≤ 2^4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  unfold Works
  rw [show 7+j=3+(4+j) by omega,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  exact ⟨_,twoConstruction (4+j) (by exact_mod_cast h)⟩

theorem boundPower (p k : ℕ) (hp : p.Prime) (no : ¬Works (p^k)) :
    p^k ∣ factors.prod := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases h2 : p = 2
    · subst p
      have le : k+1 ≤ 6 := by
        by_contra h
        exact no (twoProgress _ (by omega))
      exact dvd_trans (Nat.pow_dvd_pow 2 le) (by decide : 2^6 ∣ factors.prod)
    have odd : 2 < p := by have := hp.two_le; omega
    haveI : Fact p.Prime := ⟨hp⟩
    have np : ¬Works p := fun h => no (lift odd h k)
    have lt : p < 400 := by
      by_contra h
      exact np (large p (by omega))
    rcases smallCase p (List.mem_range.mpr lt) hp with base|two|sq|⟨largep,d⟩
    · exact (np (baseWorks _ base)).elim
    · contradiction
    · by_cases h : k+1 ≤ 2
      · exact dvd_trans (Nat.pow_dvd_pow _ h) sq
      have h₁ := Nat.pow_le_pow_left (show 3 ≤ p by omega) 2
      have h₂ := Nat.pow_le_pow_right hp.pos (show 2 ≤ k by omega)
      exact (no (oddProgress hp odd (by omega))).elim
    · by_cases h : k = 0
      · simpa [h] using d
      have h₁ := Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega)
      rw [pow_one] at h₁
      exact (no (oddProgress hp odd (by omega))).elim

theorem positive (n : ℕ) (hn : 2 ≤ n) (ht : n ∉ table) : Works n := by
  by_contra no
  have nz : n ≠ 0 := by omega
  have hd : n ∣ factors.prod := by
    apply (Nat.factorization_le_iff_dvd nz (by decide)).mp
    intro p
    by_cases hp : p.Prime
    · apply (hp.pow_dvd_iff_le_factorization (by decide : factors.prod ≠ 0)).mp
      apply boundPower p _ hp
      intro h
      have h' := grow h ((Nat.coprime_ordCompl hp nz).pow_left (n.factorization p))
      rw [Nat.ordProj_mul_ordCompl_eq_self] at h'
      exact no h'
    · simp [Nat.factorization_eq_zero_of_not_prime n hp]
  exact no (finiteCase n hn hd ht)

#print axioms positive
end Parker
