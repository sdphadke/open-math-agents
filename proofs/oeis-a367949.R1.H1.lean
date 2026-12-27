import OMAReductions.R_oeis_a367949_R1

-- Step oeis-a367949.R1.H1: hypothesis H1 of reduction oeis-a367949.R1
-- Credit: @sdphadke
-- H1 := Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

open OMA.S_oeis_a367949 in
private lemma nxt_pos (l : List ℕ) : 0 < nxt l := by
  -- The defining set is nonempty: take head + k = 14 ^ N for large N,
  -- so sopf (head + k) = sopf 14 = 9, a square.
  have hex : ∃ k : ℕ, 0 < k ∧ k ∉ l ∧ IsSquare (sopf (l.headI + k)) := by
    set N := l.headI + l.sum + 1 with hN
    have hpow : N < 14 ^ N := Nat.lt_pow_self (by norm_num)
    refine ⟨14 ^ N - l.headI, by omega, ?_, ?_⟩
    · intro hk
      have hle : 14 ^ N - l.headI ≤ l.sum := List.le_sum_of_mem hk
      omega
    · have hsum : l.headI + (14 ^ N - l.headI) = 14 ^ N := by omega
      rw [hsum]
      have h14 : sopf (14 ^ N) = 9 := by
        unfold sopf
        rw [Nat.primeFactors_pow 14 (by omega)]
        have h2 : Nat.primeFactors 2 = {2} := (by norm_num : Nat.Prime 2).primeFactors
        have h7 : Nat.primeFactors 7 = {7} := (by norm_num : Nat.Prime 7).primeFactors
        have hmul := Nat.primeFactors_mul (a := 2) (b := 7) (by norm_num) (by norm_num)
        rw [h2, h7] at hmul
        rw [show Nat.primeFactors 14 = {2, 7} by simpa using hmul]
        decide
      rw [h14]
      exact ⟨3, by norm_num⟩
  have hmem := Nat.sInf_mem hex
  exact hmem.1

open OMA.S_oeis_a367949 in
private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show 1 ≤ a (m + 1)
  unfold a
  simp only [Nat.add_sub_cancel]
  cases m with
  | zero => decide
  | succ m =>
    have : build (m + 1) = nxt (build m) :: build m := rfl
    rw [this]
    simp only [List.headI_cons]
    exact nxt_pos (build m)

theorem OMA.solution : OMA.R_oeis_a367949_R1.H1 := by
  intro n hn
  exact a_pos hn
