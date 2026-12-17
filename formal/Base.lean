import Proof
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Parker
def Works (n : ℕ) := ∃ f, Witness n f

def Lines (f : Fin 9 → ℤ) := ∀ i j k : Fin 9, [i,j,k] ∈
    [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],[0,4,8],[2,4,6]] →
    f i+f j+f k = 3*f 4

instance (f : Fin 9 → ℤ) : Decidable (Lines f) := by unfold Lines; infer_instance

theorem grow {m d : ℕ} (h : Works m) (cop : m.Coprime d) : Works (m*d) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨u,v,hb⟩ := cop.isCoprime
  exact ⟨_,by rw [Nat.cast_mul]; exact _root_.extend m d u v (by simpa [mul_comm] using hb) f hf⟩

theorem lift {p : ℕ} [Fact p.Prime] (odd : 2 < p) (h : Works p) (k : ℕ) :
    Works (p^(k+1)) := by
  obtain ⟨f,hf⟩ := h
  have shift : ∃ c : ℤ, (c : ZMod p) = 0 ∧ ∀ i, ((f i : ℤ) : ZMod p) = 0 → f i+c = 0 := by
    by_cases z : ∃ i, (f i : ZMod p) = 0
    · obtain ⟨i,hi⟩ := z
      refine ⟨-f i,by simp [hi],fun j hj => ?_⟩
      have eq := hf.2.1 j i ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hi.trans hj.symm))
      simp [eq]
    · exact ⟨0,by simp,fun i hi => (z ⟨i,hi⟩).elim⟩
  obtain ⟨c,hc,hs⟩ := shift
  have roots : ∀ i, f i+c = 0 ∨ ∃ r t u v : ℤ,
      f i+c-r*r = (p:ℤ)*t ∧ 2*r*u = 1+(p:ℤ)*v := by
    intro i
    by_cases hi : (f i : ZMod p) = 0
    · exact Or.inl (hs i hi)
    right
    obtain ⟨r,hr⟩ := hf.1 i
    have he : (f i : ZMod p) = (r : ZMod p)*r := by
      simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hr |>.symm
    have hn : (r : ZMod p) ≠ 0 := by intro hz; simp [he,hz] at hi
    have ht : (2 : ZMod p) ≠ 0 := by
      have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) odd
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h2
    obtain ⟨u,hu⟩ := ZMod.intCast_surjective ((2*(r : ZMod p))⁻¹)
    have inv : (p:ℤ) ∣ 2*r*u-1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hu,mul_inv_cancel₀ (mul_ne_zero ht hn),sub_self]
    obtain ⟨v,hv⟩ := inv
    have hdiv : (p:ℤ) ∣ f i+c-r*r := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [he,hc]
    obtain ⟨t,ht'⟩ := hdiv
    exact ⟨r,t,u,v,ht',by omega⟩
  rw [Works,Nat.cast_pow]
  exact ⟨_,liftWitness p c f hf roots k⟩
end Parker
