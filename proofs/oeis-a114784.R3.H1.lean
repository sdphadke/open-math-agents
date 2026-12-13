import OMAReductions.R_oeis_a114784_R3
import Mathlib

-- Step oeis-a114784.R3.H1: hypothesis H1 of reduction oeis-a114784.R3

open OMA.S_oeis_a114784

/-- For `p ∈ {2, 5}` and `k ≥ 1`, the prefixed number is a proper multiple of `p`:
it ends in the digit `p` and is strictly larger than `p`. -/
private lemma not_prime_prefixed {p k : ℕ} (hp : p = 2 ∨ p = 5) (hk : 1 ≤ k) :
    ¬ (prefixed k p).Prime := by
  have hlen : (Nat.digits 10 p).length = 1 := by
    rcases hp with rfl | rfl <;> decide
  have hrep : 1 ≤ (10 ^ k - 1) / 9 := by
    have h10 : 10 ≤ 10 ^ k := by
      calc (10 : ℕ) = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  intro hprime
  have hdvd : p ∣ prefixed k p := by
    unfold prefixed
    rw [hlen]
    rcases hp with rfl | rfl <;> omega
  have hgt : p < prefixed k p := by
    unfold prefixed
    rw [hlen]
    have : 0 < 2 * ((10 ^ k - 1) / 9) * 10 ^ 1 := by positivity
    omega
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a114784_R3.H1 := by
  intro n hn hn3
  constructor
  · rintro ⟨k, hk, hprime⟩
    have h2 : prime n ≠ 2 := fun he => not_prime_prefixed (Or.inl he) hk (he ▸ hprime)
    have h5 : prime n ≠ 5 := fun he => not_prime_prefixed (Or.inr he) hk (he ▸ hprime)
    refine ⟨fun he => h2 ?_, fun he => h5 ?_⟩
    · rw [he]; exact Nat.nth_prime_zero_eq_two
    · rw [he]; exact Nat.nth_prime_two_eq_five
  · rintro ⟨h1, h3⟩
    have hn2 : n = 2 := by omega
    subst hn2
    refine ⟨1, le_rfl, ?_⟩
    have hp : prime 2 = 3 := Nat.nth_prime_one_eq_three
    rw [hp]
    decide
