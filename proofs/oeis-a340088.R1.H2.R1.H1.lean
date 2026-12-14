import OMAReductions.R_oeis_a340088_R1_H2_R1

-- Step oeis-a340088.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a340088.R1.H2.R1
-- Credit: @sdphadke
-- H1 := ∀ n : ℕ, Odd n → 2 ≤ n.primeFactors.card →
--     (∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length) ≤ 5 → a n ≠ 1
--
-- Proof: write n as a product of m (2 ≤ m ≤ 5) infinitary components
-- q_j = p^(2^i); then iphi n = ∏ (q_j - 1). If a n = 1 then ∏ (q_j - 1) ∣ ∏ q_j - 1,
-- and the ratio bound forces ∏ q_j - 1 = 2∏ (q_j - 1) exactly (m = 2 is impossible
-- outright). The smallest component is then 3, no other component is 1 mod 3, and
-- prefix/suffix ratio bounds leave a small finite case tree on the sorted
-- components, closed by divisor arguments ((b-4)(c-4) = 11, (c-16)(d-16) = 239,
-- (d-256)(e-256) = 65279 = 29 * 2251) and the prime-power form of the components.

open OMA.S_oeis_a340088


/-- A component: an odd prime raised to a power of two. -/
private def Form (q : ℕ) : Prop := ∃ p i : ℕ, p.Prime ∧ Odd p ∧ q = p ^ (2 ^ i)

private lemma form_ge_three {q : ℕ} (hq : Form q) : 3 ≤ q := by
  obtain ⟨p, i, hp, hodd, rfl⟩ := hq
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨k, hk⟩
    have := hp.two_le
    omega
  calc 3 ≤ p := hp3
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ (2 ^ i) := Nat.pow_le_pow_right (by omega) (Nat.one_le_two_pow)

private lemma form_odd {q : ℕ} (hq : Form q) : Odd q := by
  obtain ⟨p, i, hp, hodd, rfl⟩ := hq
  exact hodd.pow

/-- Two distinct primes cannot both divide a component. -/
private lemma form_prime_unique {q r s : ℕ} (hq : Form q) (hr : r.Prime) (hs : s.Prime)
    (hrq : r ∣ q) (hsq : s ∣ q) : r = s := by
  obtain ⟨p, i, hp, -, rfl⟩ := hq
  have h1 : r ∣ p := (Nat.Prime.dvd_of_dvd_pow hr hrq)
  have h2 : s ∣ p := (Nat.Prime.dvd_of_dvd_pow hs hsq)
  have e1 : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp h1
  have e2 : s = p := (Nat.prime_dvd_prime_iff_eq hs hp).mp h2
  rw [e1, e2]

/-- Classification of components not congruent to 1 mod 3. -/
private lemma allowed {q : ℕ} (hq : Form q) (hq3 : 3 < q) (hmod : q % 3 ≠ 1) :
    (q.Prime ∧ q % 3 = 2) ∨ q = 9 ∨ q = 81 ∨ 6561 ≤ q := by
  obtain ⟨p, i, hp, hodd, rfl⟩ := hq
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [pow_zero, pow_one] at hq3 hmod ⊢
    refine Or.inl ⟨hp, ?_⟩
    have hpm : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne0 : p % 3 ≠ 0 := by
      intro h0
      have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have h : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3
      omega
    omega
  · rcases eq_or_ne p 3 with rfl | hp3
    · rcases Nat.lt_or_ge i 3 with hi3 | hi3
      · interval_cases i
        · exact Or.inr (Or.inl (by norm_num))
        · exact Or.inr (Or.inr (Or.inl (by norm_num)))
      · refine Or.inr (Or.inr (Or.inr ?_))
        calc (6561 : ℕ) = 3 ^ (2 ^ 3) := by norm_num
          _ ≤ 3 ^ (2 ^ i) := Nat.pow_le_pow_right (by norm_num)
              (Nat.pow_le_pow_right (by norm_num) hi3)
    · exfalso
      apply hmod
      have hpm : p % 3 = 1 ∨ p % 3 = 2 := by
        have h1 : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have hne0 : p % 3 ≠ 0 := by
          intro h0
          have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have h : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3
          exact hp3 h.symm
        omega
      obtain ⟨t, ht⟩ : ∃ t, 2 ^ i = 2 * t := ⟨2 ^ (i - 1), by
        rw [← pow_succ']; congr 1; omega⟩
      rw [ht, pow_mul, Nat.pow_mod]
      have h2 : (p ^ 2) % 3 = 1 := by
        rw [Nat.pow_mod]
        rcases hpm with h | h <;> rw [h] <;> norm_num
      rw [h2]
      simp

/-- Allowed components up to 100, enumerated. -/
private lemma allowed_le_100 {q : ℕ} (hq : Form q) (hq3 : 3 < q) (hmod : q % 3 ≠ 1)
    (hq100 : q ≤ 100) :
    q = 5 ∨ q = 9 ∨ q = 11 ∨ q = 17 ∨ q = 23 ∨ q = 29 ∨ q = 41 ∨ q = 47 ∨
    q = 53 ∨ q = 59 ∨ q = 71 ∨ q = 81 ∨ q = 83 ∨ q = 89 := by
  rcases allowed hq hq3 hmod with ⟨hprime, hmod2⟩ | rfl | rfl | hbig
  · interval_cases q <;> revert hprime hmod2 <;> decide
  · tauto
  · tauto
  · omega

/-- Thresholds for allowed components. -/
private lemma allowed_gt_11 {q : ℕ} (hq : Form q) (hmod : q % 3 ≠ 1) (h : 11 < q) :
    17 ≤ q := by
  by_contra hlt
  have hlt' : q < 17 := Nat.lt_of_not_ge hlt
  have := allowed_le_100 hq (by omega) hmod (by omega)
  omega

private lemma allowed_gt_17 {q : ℕ} (hq : Form q) (hmod : q % 3 ≠ 1) (h : 17 < q) :
    23 ≤ q := by
  by_contra hlt
  have hlt' : q < 23 := Nat.lt_of_not_ge hlt
  have := allowed_le_100 hq (by omega) hmod (by omega)
  omega

private lemma allowed_gt_23 {q : ℕ} (hq : Form q) (hmod : q % 3 ≠ 1) (h : 23 < q) :
    29 ≤ q := by
  by_contra hlt
  have hlt' : q < 29 := Nat.lt_of_not_ge hlt
  have := allowed_le_100 hq (by omega) hmod (by omega)
  omega

/-- If `p ∣ N`, `q - 1 ∣ P` and `N = 2P + 1` with `p ≥ 2`, then `q ≢ 1 (mod p)`. -/
private lemma not_one_mod {p q P N : ℕ} (hp : 2 ≤ p) (hpN : p ∣ N) (hqP : q - 1 ∣ P)
    (hEq : N = 2 * P + 1) : q % p ≠ 1 := by
  intro hmod
  have hdiv : q = p * (q / p) + 1 := by
    have h := Nat.div_add_mod q p
    omega
  have hpq : p ∣ q - 1 := ⟨q / p, by omega⟩
  have hpP : p ∣ P := dvd_trans hpq hqP
  have h1 : p ∣ 1 := by
    have hsub := Nat.dvd_sub hpN (dvd_mul_of_dvd_right hpP 2)
    have : N - 2 * P = 1 := by omega
    rwa [this] at hsub
  have := Nat.le_of_dvd (by norm_num) h1
  omega

private lemma odd_succ_le {a b : ℕ} (ha : Odd a) (hb : Odd b) (h : a < b) : a + 2 ≤ b := by
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  omega

/-- The quotient `(N-1)/P` is exactly 2. -/
private lemma eq_two_of_dvd {P N : ℕ} (hP : 0 < P) (hdvd : P ∣ N - 1)
    (h1 : P < N - 1) (h2 : N < 3 * P) : N = 2 * P + 1 := by
  obtain ⟨t, ht⟩ := hdvd
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have : t ≤ 1 := by omega
    interval_cases t <;> omega
  have ht3 : t < 3 := by
    by_contra hlt
    have hle : P * 3 ≤ P * t := Nat.mul_le_mul_left P (by omega)
    omega
  have : t = 2 := by omega
  subst this
  omega

private lemma tuple2 {a b : ℕ} (ha : Form a) (hb : Form b) (hab : a < b)
    (hdvd : (a - 1) * (b - 1) ∣ a * b - 1) : False := by
  have ha3 : 3 ≤ a := form_ge_three ha
  have hb5 : 5 ≤ b := by
    have := odd_succ_le (form_odd ha) (form_odd hb) hab
    omega
  have hP : 0 < (a - 1) * (b - 1) := Nat.mul_pos (by omega) (by omega)
  have h1 : (a - 1) * (b - 1) < a * b - 1 := by
    have hZ : ((a : ℤ) - 1) * ((b : ℤ) - 1) < (a : ℤ) * b - 1 := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 3 from sub_nonneg.mpr (by exact_mod_cast (by omega : 3 ≤ a)))
        (show (0 : ℤ) ≤ (b : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast (by omega : 5 ≤ b)))]
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ a * b from Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))]
    exact hZ
  have h2 : a * b < 2 * ((a - 1) * (b - 1)) := by
    have hZ : (a : ℤ) * b < 2 * (((a : ℤ) - 1) * ((b : ℤ) - 1)) := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 3 from sub_nonneg.mpr (by exact_mod_cast (by omega : 3 ≤ a)))
        (show (0 : ℤ) ≤ (b : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast (by omega : 5 ≤ b)))]
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ a * b from Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))]
    exact hZ
  obtain ⟨t, ht⟩ := hdvd
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have : t ≤ 1 := by omega
    interval_cases t <;> omega
  have hle : ((a - 1) * (b - 1)) * 2 ≤ ((a - 1) * (b - 1)) * t :=
    Nat.mul_le_mul_left _ ht2
  omega

private lemma tuple3 {a b c : ℕ} (ha : Form a) (hb : Form b) (hc : Form c)
    (hab : a < b) (hbc : b < c)
    (hdvd : (a - 1) * (b - 1) * (c - 1) ∣ a * b * c - 1) : False := by
  have ha3 : 3 ≤ a := form_ge_three ha
  have hb5 : 5 ≤ b := by
    have := odd_succ_le (form_odd ha) (form_odd hb) hab
    omega
  have hc7 : 7 ≤ c := by
    have := odd_succ_le (form_odd hb) (form_odd hc) hbc
    omega
  have hP : 0 < (a - 1) * (b - 1) * (c - 1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h1 : (a - 1) * (b - 1) * (c - 1) < a * b * c - 1 := by
    have hZ : ((a : ℤ) - 1) * ((b : ℤ) - 1) * ((c : ℤ) - 1) < (a : ℤ) * b * c - 1 := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 3 from sub_nonneg.mpr (by exact_mod_cast ha3))
          (show (0 : ℤ) ≤ (b : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast hb5)),
        mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast hb5))
          (show (0 : ℤ) ≤ (c : ℤ) - 7 from sub_nonneg.mpr (by exact_mod_cast hc7))]
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ c by omega,
      show 1 ≤ a * b * c from Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))]
    exact hZ
  have h2 : a * b * c < 3 * ((a - 1) * (b - 1) * (c - 1)) := by
    have hZ : (a : ℤ) * b * c < 3 * (((a : ℤ) - 1) * ((b : ℤ) - 1) * ((c : ℤ) - 1)) := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 3 from sub_nonneg.mpr (by exact_mod_cast ha3))
          (show (0 : ℤ) ≤ (b : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast hb5)),
        mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast hb5))
          (show (0 : ℤ) ≤ (c : ℤ) - 7 from sub_nonneg.mpr (by exact_mod_cast hc7))]
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ c by omega,
      show 1 ≤ a * b * c from Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))]
    exact hZ
  have hEq : a * b * c = 2 * ((a - 1) * (b - 1) * (c - 1)) + 1 :=
    eq_two_of_dvd hP hdvd h1 h2
  have ha_eq : a = 3 := by
    by_contra hne
    have ha5 : 5 ≤ a := by
      have := form_odd ha
      rcases this with ⟨k, hk⟩
      omega
    have hb7 : 7 ≤ b := by
      have := odd_succ_le (form_odd ha) (form_odd hb) hab
      omega
    have hc9 : 9 ≤ c := by
      have := odd_succ_le (form_odd hb) (form_odd hc) hbc
      omega
    have hZ : (a : ℤ) * b * c = 2 * (((a : ℤ) - 1) * ((b : ℤ) - 1) * ((c : ℤ) - 1)) + 1 := by
      have h := hEq
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ c by omega] at h
      linear_combination h
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast ha5))
        (show (0 : ℤ) ≤ (b : ℤ) - 7 from sub_nonneg.mpr (by exact_mod_cast hb7)),
      mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) - 7 from sub_nonneg.mpr (by exact_mod_cast hb7))
        (show (0 : ℤ) ≤ (c : ℤ) - 9 from sub_nonneg.mpr (by exact_mod_cast hc9))]
  subst ha_eq
  have hbmod : b % 3 ≠ 1 :=
    not_one_mod (by norm_num) ⟨b * c, by ring⟩ ⟨2 * (c - 1), by ring⟩ hEq
  have hcmod : c % 3 ≠ 1 :=
    not_one_mod (by norm_num) ⟨b * c, by ring⟩ ⟨2 * (b - 1), by ring⟩ hEq
  have hEqZ : (3 : ℤ) * b * c = 4 * (((b : ℤ) - 1) * ((c : ℤ) - 1)) + 1 := by
    have h := hEq
    zify [show 1 ≤ b by omega, show 1 ≤ c by omega] at h
    linear_combination h
  have hprod : (b - 4) * (c - 4) = 11 := by
    have hZ : ((b : ℤ) - 4) * ((c : ℤ) - 4) = 11 := by linear_combination -hEqZ
    have hb4 : 4 ≤ b := by omega
    have hc4 : 4 ≤ c := by omega
    have hcast : (((b - 4) * (c - 4) : ℕ) : ℤ) = 11 := by
      push_cast [Nat.cast_sub hb4, Nat.cast_sub hc4]
      exact hZ
    exact_mod_cast hcast
  have hdvd11 : b - 4 ∣ 11 := ⟨c - 4, hprod.symm⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hdvd11 with h | h
  · have hb_eq : b = 5 := by omega
    subst hb_eq
    norm_num at hprod
    have hc_eq : c = 15 := by omega
    subst hc_eq
    have := allowed_le_100 hc (by norm_num) hcmod (by norm_num)
    omega
  · have hb_eq : b = 15 := by omega
    subst hb_eq
    norm_num at hprod
    omega

private lemma form_not_two_primes {q r s : ℕ} (hq : Form q) (hr : r.Prime) (hs : s.Prime)
    (hne : r ≠ s) (hrq : r ∣ q) (hsq : s ∣ q) : False :=
  hne (form_prime_unique hq hr hs hrq hsq)

private lemma tuple4 {a b c d : ℕ} (ha : Form a) (hb : Form b) (hc : Form c) (hd : Form d)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdvd : (a - 1) * (b - 1) * (c - 1) * (d - 1) ∣ a * b * c * d - 1) : False := by
  have ha3 : 3 ≤ a := form_ge_three ha
  have hb5 : 5 ≤ b := by
    have := odd_succ_le (form_odd ha) (form_odd hb) hab; omega
  have hc7 : 7 ≤ c := by
    have := odd_succ_le (form_odd hb) (form_odd hc) hbc; omega
  have hd9 : 9 ≤ d := by
    have := odd_succ_le (form_odd hc) (form_odd hd) hcd; omega
  have hP : 0 < (a - 1) * (b - 1) * (c - 1) * (d - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have h1 : (a - 1) * (b - 1) * (c - 1) * (d - 1) < a * b * c * d - 1 := by
    have hZ : ((a : ℤ) - 1) * ((b : ℤ) - 1) * ((c : ℤ) - 1) * ((d : ℤ) - 1)
        < (a : ℤ) * b * c * d - 1 := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 3 from sub_nonneg.mpr (by exact_mod_cast ha3))
          (show (0 : ℤ) ≤ (b : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast hb5)),
        mul_nonneg (show (0 : ℤ) ≤ (c : ℤ) - 7 from sub_nonneg.mpr (by exact_mod_cast hc7))
          (show (0 : ℤ) ≤ (d : ℤ) - 9 from sub_nonneg.mpr (by exact_mod_cast hd9))]
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ c by omega, show 1 ≤ d by omega,
      show 1 ≤ a * b * c * d from Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)) (by omega))]
    exact hZ
  have h2 : a * b * c * d < 3 * ((a - 1) * (b - 1) * (c - 1) * (d - 1)) := by
    have hZ : (a : ℤ) * b * c * d
        < 3 * (((a : ℤ) - 1) * ((b : ℤ) - 1) * ((c : ℤ) - 1) * ((d : ℤ) - 1)) := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 3 from sub_nonneg.mpr (by exact_mod_cast ha3))
          (show (0 : ℤ) ≤ (b : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast hb5)),
        mul_nonneg (show (0 : ℤ) ≤ (c : ℤ) - 7 from sub_nonneg.mpr (by exact_mod_cast hc7))
          (show (0 : ℤ) ≤ (d : ℤ) - 9 from sub_nonneg.mpr (by exact_mod_cast hd9))]
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ c by omega, show 1 ≤ d by omega]
    exact hZ
  have hEq : a * b * c * d = 2 * ((a - 1) * (b - 1) * (c - 1) * (d - 1)) + 1 :=
    eq_two_of_dvd hP hdvd h1 h2
  have ha_eq : a = 3 := by
    by_contra hne
    have ha5 : 5 ≤ a := by
      rcases form_odd ha with ⟨k, hk⟩; omega
    have hb7 : 7 ≤ b := by
      have := odd_succ_le (form_odd ha) (form_odd hb) hab; omega
    have hc9 : 9 ≤ c := by
      have := odd_succ_le (form_odd hb) (form_odd hc) hbc; omega
    have hd11 : 11 ≤ d := by
      have := odd_succ_le (form_odd hc) (form_odd hd) hcd; omega
    have hZ : (a : ℤ) * b * c * d
        = 2 * (((a : ℤ) - 1) * ((b : ℤ) - 1) * ((c : ℤ) - 1) * ((d : ℤ) - 1)) + 1 := by
      have h := hEq
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ c by omega,
        show 1 ≤ d by omega] at h
      linear_combination h
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast ha5))
        (show (0 : ℤ) ≤ (b : ℤ) - 7 from sub_nonneg.mpr (by exact_mod_cast hb7)),
      mul_nonneg (show (0 : ℤ) ≤ (c : ℤ) - 9 from sub_nonneg.mpr (by exact_mod_cast hc9))
        (show (0 : ℤ) ≤ (d : ℤ) - 11 from sub_nonneg.mpr (by exact_mod_cast hd11))]
  subst ha_eq
  have hbmod : b % 3 ≠ 1 :=
    not_one_mod (by norm_num) ⟨b * c * d, by ring⟩ ⟨2 * (c - 1) * (d - 1), by ring⟩ hEq
  have hcmod : c % 3 ≠ 1 :=
    not_one_mod (by norm_num) ⟨b * c * d, by ring⟩ ⟨2 * (b - 1) * (d - 1), by ring⟩ hEq
  have hdmod : d % 3 ≠ 1 :=
    not_one_mod (by norm_num) ⟨b * c * d, by ring⟩ ⟨2 * (b - 1) * (c - 1), by ring⟩ hEq
  have hEqZ : (3 : ℤ) * b * c * d
      = 2 * (2 * ((b : ℤ) - 1) * ((c : ℤ) - 1) * ((d : ℤ) - 1)) + 1 := by
    have h := hEq
    zify [show 1 ≤ b by omega, show 1 ≤ c by omega, show 1 ≤ d by omega] at h
    linear_combination h
  have hb_cases : b = 5 ∨ b = 9 := by
    by_cases hb11 : 11 ≤ b
    · exfalso
      have hc17 : 17 ≤ c := allowed_gt_11 hc hcmod (by omega)
      have hd23 : 23 ≤ d := allowed_gt_17 hd hdmod (by omega)
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) - 11 from sub_nonneg.mpr (by exact_mod_cast hb11))
          (show (0 : ℤ) ≤ (c : ℤ) - 17 from sub_nonneg.mpr (by exact_mod_cast hc17)),
        mul_nonneg (show (0 : ℤ) ≤ (d : ℤ) - 23 from sub_nonneg.mpr (by exact_mod_cast hd23))
          (show (0 : ℤ) ≤ (b : ℤ) - 11 from sub_nonneg.mpr (by exact_mod_cast hb11))]
    · have hlist := allowed_le_100 hb (by omega) hbmod (by omega)
      omega
  rcases hb_cases with rfl | rfl
  · -- b = 5
    have hc17 : 17 ≤ c := by
      by_contra hlt
      have hc_lt : c < 17 := Nat.lt_of_not_ge hlt
      have hlist := allowed_le_100 hc (by omega) hcmod (by omega)
      rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hprod : (c - 16) * (d - 16) = 239 := by
      have hEqZ' : (15 : ℤ) * c * d = 16 * (((c : ℤ) - 1) * ((d : ℤ) - 1)) + 1 := by
        linear_combination hEqZ
      have hZ : ((c : ℤ) - 16) * ((d : ℤ) - 16) = 239 := by linear_combination -hEqZ'
      have hcast : (((c - 16) * (d - 16) : ℕ) : ℤ) = 239 := by
        push_cast [Nat.cast_sub (by omega : 16 ≤ c), Nat.cast_sub (by omega : 16 ≤ d)]
        exact hZ
      exact_mod_cast hcast
    have hdvd239 : c - 16 ∣ 239 := ⟨d - 16, hprod.symm⟩
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 239)).mp hdvd239 with h | h
    · have hc_eq : c = 17 := by omega
      subst hc_eq
      norm_num at hprod
      have hd_eq : d = 255 := by omega
      subst hd_eq
      exact form_not_two_primes (r := 3) (s := 5) hd (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · have hc_eq : c = 255 := by omega
      subst hc_eq
      norm_num at hprod
      omega
  · -- b = 9
    have hc_eq : c = 11 := by
      by_cases hc17 : 17 ≤ c
      · exfalso
        have hd23 : 23 ≤ d := allowed_gt_17 hd hdmod (by omega)
        have hEqZ' : (27 : ℤ) * c * d = 32 * (((c : ℤ) - 1) * ((d : ℤ) - 1)) + 1 := by
          linear_combination hEqZ
        nlinarith only [hEqZ', mul_nonneg (show (0 : ℤ) ≤ (c : ℤ) - 17 from sub_nonneg.mpr (by exact_mod_cast hc17))
            (show (0 : ℤ) ≤ (d : ℤ) - 23 from sub_nonneg.mpr (by exact_mod_cast hd23)),
          show (0 : ℤ) ≤ (c : ℤ) - 17 from sub_nonneg.mpr (by exact_mod_cast hc17),
          show (0 : ℤ) ≤ (d : ℤ) - 23 from sub_nonneg.mpr (by exact_mod_cast hd23),
          show (17 : ℤ) ≤ c by exact_mod_cast hc17,
          show (23 : ℤ) ≤ d by exact_mod_cast hd23]
      · have hlist := allowed_le_100 hc (by omega) hcmod (by omega)
        omega
    subst hc_eq
    omega

private lemma dvd_65279 {x : ℕ} (h : x ∣ 65279) :
    x = 1 ∨ x = 29 ∨ x = 2251 ∨ x = 65279 := by
  have hfact : (65279 : ℕ) = 29 * 2251 := by norm_num
  rw [hfact] at h
  by_cases h29 : 29 ∣ x
  · obtain ⟨x', rfl⟩ := h29
    have hx' : x' ∣ 2251 := by
      obtain ⟨y, hy⟩ := h
      refine ⟨y, ?_⟩
      apply Nat.mul_left_cancel (by norm_num : 0 < 29)
      calc 29 * 2251 = 29 * x' * y := hy
        _ = 29 * (x' * y) := by ring
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2251)).mp hx' with rfl | rfl
    · right; left; norm_num
    · right; right; right; norm_num
  · have hcop : Nat.Coprime x 29 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h29
    have hx : x ∣ 2251 := hcop.dvd_of_dvd_mul_left h
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2251)).mp hx with rfl | rfl
    · left; rfl
    · right; right; left; rfl

private lemma tuple5 {a b c d e : ℕ} (ha : Form a) (hb : Form b) (hc : Form c)
    (hd : Form d) (he : Form e)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hdvd : (a - 1) * (b - 1) * (c - 1) * (d - 1) * (e - 1) ∣ a * b * c * d * e - 1) :
    False := by
  have ha3 : 3 ≤ a := form_ge_three ha
  have hb5 : 5 ≤ b := by
    have := odd_succ_le (form_odd ha) (form_odd hb) hab; omega
  have hc7 : 7 ≤ c := by
    have := odd_succ_le (form_odd hb) (form_odd hc) hbc; omega
  have hd9 : 9 ≤ d := by
    have := odd_succ_le (form_odd hc) (form_odd hd) hcd; omega
  have he11 : 11 ≤ e := by
    have := odd_succ_le (form_odd hd) (form_odd he) hde; omega
  have hP : 0 < (a - 1) * (b - 1) * (c - 1) * (d - 1) * (e - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (by omega)) (by omega)
  have h1 : (a - 1) * (b - 1) * (c - 1) * (d - 1) * (e - 1) < a * b * c * d * e - 1 := by
    have hle1 : (a - 1) * (b - 1) + 7 ≤ a * b := by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
      nlinarith only [show (3 : ℤ) ≤ a by exact_mod_cast ha3,
        show (5 : ℤ) ≤ b by exact_mod_cast hb5,
        mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 3 from sub_nonneg.mpr (by exact_mod_cast ha3))
          (show (0 : ℤ) ≤ (b : ℤ) - 5 from sub_nonneg.mpr (by exact_mod_cast hb5))]
    have hle2 : (c - 1) * (d - 1) * (e - 1) ≤ c * d * e :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have hmul := Nat.mul_le_mul hle1 hle2
    ring_nf at hmul
    have hposQ : 0 < (c - 1) * (d - 1) * (e - 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have h2 : a * b * c * d * e < 3 * ((a - 1) * (b - 1) * (c - 1) * (d - 1) * (e - 1)) := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (show 2 * a ≤ 3 * (a - 1) by omega) (show 4 * b ≤ 5 * (b - 1) by omega))
      (show 6 * c ≤ 7 * (c - 1) by omega)) (show 8 * d ≤ 9 * (d - 1) by omega))
      (show 10 * e ≤ 11 * (e - 1) by omega)
    ring_nf at hmul
    omega
  have hEq : a * b * c * d * e = 2 * ((a - 1) * (b - 1) * (c - 1) * (d - 1) * (e - 1)) + 1 :=
    eq_two_of_dvd hP hdvd h1 h2
  have ha_eq : a = 3 := by
    by_contra hne
    have ha5 : 5 ≤ a := by
      rcases form_odd ha with ⟨k, hk⟩; omega
    have hb7 : 7 ≤ b := by
      have := odd_succ_le (form_odd ha) (form_odd hb) hab; omega
    have hc9 : 9 ≤ c := by
      have := odd_succ_le (form_odd hb) (form_odd hc) hbc; omega
    have hd11 : 11 ≤ d := by
      have := odd_succ_le (form_odd hc) (form_odd hd) hcd; omega
    have he13 : 13 ≤ e := by
      have := odd_succ_le (form_odd hd) (form_odd he) hde; omega
    have hZ : (a : ℤ) * b * c * d * e
        = 2 * (((a : ℤ) - 1) * ((b : ℤ) - 1) * ((c : ℤ) - 1) * ((d : ℤ) - 1)
          * ((e : ℤ) - 1)) + 1 := by
      have h := hEq
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ c by omega,
        show 1 ≤ d by omega, show 1 ≤ e by omega] at h
      linear_combination h
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (show 4 * a ≤ 5 * (a - 1) by omega) (show 6 * b ≤ 7 * (b - 1) by omega))
      (show 8 * c ≤ 9 * (c - 1) by omega)) (show 10 * d ≤ 11 * (d - 1) by omega))
      (show 12 * e ≤ 13 * (e - 1) by omega)
    ring_nf at hmul
    omega
  subst ha_eq
  have hbmod : b % 3 ≠ 1 :=
    not_one_mod (by norm_num) ⟨b * c * d * e, by ring⟩
      ⟨2 * (c - 1) * (d - 1) * (e - 1), by ring⟩ hEq
  have hcmod : c % 3 ≠ 1 :=
    not_one_mod (by norm_num) ⟨b * c * d * e, by ring⟩
      ⟨2 * (b - 1) * (d - 1) * (e - 1), by ring⟩ hEq
  have hdmod : d % 3 ≠ 1 :=
    not_one_mod (by norm_num) ⟨b * c * d * e, by ring⟩
      ⟨2 * (b - 1) * (c - 1) * (e - 1), by ring⟩ hEq
  have hemod : e % 3 ≠ 1 :=
    not_one_mod (by norm_num) ⟨b * c * d * e, by ring⟩
      ⟨2 * (b - 1) * (c - 1) * (d - 1), by ring⟩ hEq
  have hEqZ : (3 : ℤ) * b * c * d * e
      = 2 * (2 * ((b : ℤ) - 1) * ((c : ℤ) - 1) * ((d : ℤ) - 1) * ((e : ℤ) - 1)) + 1 := by
    have h := hEq
    zify [show 1 ≤ b by omega, show 1 ≤ c by omega, show 1 ≤ d by omega,
      show 1 ≤ e by omega] at h
    linear_combination h
  have hb_cases : b = 5 ∨ b = 9 := by
    by_cases hb11 : 11 ≤ b
    · exfalso
      have hc17 : 17 ≤ c := allowed_gt_11 hc hcmod (by omega)
      have hd23 : 23 ≤ d := allowed_gt_17 hd hdmod (by omega)
      have he29 : 29 ≤ e := allowed_gt_23 he hemod (by omega)
      nlinarith only [hEqZ,
        mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) - 11 from sub_nonneg.mpr (by exact_mod_cast hb11))
          (show (0 : ℤ) ≤ (c : ℤ) - 17 from sub_nonneg.mpr (by exact_mod_cast hc17)),
        mul_nonneg (show (0 : ℤ) ≤ (d : ℤ) - 23 from sub_nonneg.mpr (by exact_mod_cast hd23))
          (show (0 : ℤ) ≤ (e : ℤ) - 29 from sub_nonneg.mpr (by exact_mod_cast he29)),
        show (11 : ℤ) ≤ b by exact_mod_cast hb11, show (17 : ℤ) ≤ c by exact_mod_cast hc17,
        show (23 : ℤ) ≤ d by exact_mod_cast hd23, show (29 : ℤ) ≤ e by exact_mod_cast he29]
    · have hlist := allowed_le_100 hb (by omega) hbmod (by omega)
      omega
  rcases hb_cases with rfl | rfl
  · -- b = 5
    have hcmod5 : c % 5 ≠ 1 :=
      not_one_mod (by norm_num) ⟨3 * c * d * e, by ring⟩
        ⟨2 * 4 * (d - 1) * (e - 1), by ring⟩ hEq
    have hdmod5 : d % 5 ≠ 1 :=
      not_one_mod (by norm_num) ⟨3 * c * d * e, by ring⟩
        ⟨2 * 4 * (c - 1) * (e - 1), by ring⟩ hEq
    have hc_ne9 : c ≠ 9 := by
      intro hceq
      subst hceq
      have hd11 : 11 ≤ d := by
        have := odd_succ_le (form_odd hc) (form_odd hd) hcd; omega
      have he13 : 13 ≤ e := by
        have := odd_succ_le (form_odd hd) (form_odd he) hde; omega
      have hEqZ' : (135 : ℤ) * d * e = 128 * (((d : ℤ) - 1) * ((e : ℤ) - 1)) + 1 := by
        linear_combination hEqZ
      nlinarith only [hEqZ',
        mul_nonneg (show (0 : ℤ) ≤ (d : ℤ) - 11 from sub_nonneg.mpr (by exact_mod_cast hd11))
          (show (0 : ℤ) ≤ (e : ℤ) - 13 from sub_nonneg.mpr (by exact_mod_cast he13)),
        show (11 : ℤ) ≤ d by exact_mod_cast hd11, show (13 : ℤ) ≤ e by exact_mod_cast he13]
    have hc_ne11 : c ≠ 11 := by
      intro hceq
      subst hceq
      have hd13 : 13 ≤ d := by
        have := odd_succ_le (form_odd hc) (form_odd hd) hcd; omega
      have he15 : 15 ≤ e := by
        have := odd_succ_le (form_odd hd) (form_odd he) hde; omega
      have hEqZ' : (165 : ℤ) * d * e = 160 * (((d : ℤ) - 1) * ((e : ℤ) - 1)) + 1 := by
        linear_combination hEqZ
      nlinarith only [hEqZ',
        mul_nonneg (show (0 : ℤ) ≤ (d : ℤ) - 13 from sub_nonneg.mpr (by exact_mod_cast hd13))
          (show (0 : ℤ) ≤ (e : ℤ) - 15 from sub_nonneg.mpr (by exact_mod_cast he15)),
        show (13 : ℤ) ≤ d by exact_mod_cast hd13, show (15 : ℤ) ≤ e by exact_mod_cast he15]
    have hc_cases : c = 17 ∨ c = 23 ∨ c = 29 := by
      by_cases hc47 : 47 ≤ c
      · exfalso
        have hd49 : 49 ≤ d := by
          have := odd_succ_le (form_odd hc) (form_odd hd) hcd; omega
        have he51 : 51 ≤ e := by
          have := odd_succ_le (form_odd hd) (form_odd he) hde; omega
        have hEqZ' : (15 : ℤ) * c * d * e
            = 16 * (((c : ℤ) - 1) * ((d : ℤ) - 1) * ((e : ℤ) - 1)) + 1 := by
          linear_combination hEqZ
        nlinarith only [hEqZ',
          mul_nonneg (show (0 : ℤ) ≤ (c : ℤ) - 47 from sub_nonneg.mpr (by exact_mod_cast hc47))
            (show (0 : ℤ) ≤ (d : ℤ) - 49 from sub_nonneg.mpr (by exact_mod_cast hd49)),
          show (0 : ℤ) ≤ (e : ℤ) - 51 from sub_nonneg.mpr (by exact_mod_cast he51),
          show (47 : ℤ) ≤ c by exact_mod_cast hc47, show (49 : ℤ) ≤ d by exact_mod_cast hd49,
          show (51 : ℤ) ≤ e by exact_mod_cast he51]
      · have hlist := allowed_le_100 hc (by omega) hcmod (by omega)
        omega
    rcases hc_cases with rfl | rfl | rfl
    · -- c = 17
      have hd23 : 23 ≤ d := allowed_gt_17 hd hdmod (by omega)
      have hEqZ' : (255 : ℤ) * d * e = 256 * (((d : ℤ) - 1) * ((e : ℤ) - 1)) + 1 := by
        linear_combination hEqZ
      have hd256 : 256 < d := by
        have hkey : (e : ℤ) * ((d : ℤ) - 256) = 256 * d - 257 := by
          linear_combination -hEqZ'
        by_contra hle
        have hdle : d ≤ 256 := by omega
        nlinarith only [hkey, show (23 : ℤ) ≤ d by exact_mod_cast hd23,
          show (d : ℤ) ≤ 256 by exact_mod_cast hdle,
          show (0 : ℤ) ≤ e by positivity,
          mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ e by positivity)
            (sub_nonpos.mpr (by exact_mod_cast hdle : (d : ℤ) ≤ 256))]
      have hprod : (d - 256) * (e - 256) = 65279 := by
        have hZ : ((d : ℤ) - 256) * ((e : ℤ) - 256) = 65279 := by
          linear_combination -hEqZ'
        have hcast : (((d - 256) * (e - 256) : ℕ) : ℤ) = 65279 := by
          push_cast [Nat.cast_sub (by omega : 256 ≤ d), Nat.cast_sub (by omega : 256 ≤ e)]
          exact hZ
        exact_mod_cast hcast
      have hdvd65279 : d - 256 ∣ 65279 := ⟨e - 256, hprod.symm⟩
      rcases dvd_65279 hdvd65279 with h | h | h | h
      · have hd_eq : d = 257 := by omega
        subst hd_eq
        norm_num at hprod
        have he_eq : e = 65535 := by omega
        subst he_eq
        exact form_not_two_primes (r := 3) (s := 5) he (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      · have hd_eq : d = 285 := by omega
        subst hd_eq
        exact form_not_two_primes (r := 3) (s := 5) hd (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      · have hd_eq : d = 2507 := by omega
        subst hd_eq
        exact form_not_two_primes (r := 23) (s := 109) hd (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      · have hd_eq : d = 65535 := by omega
        subst hd_eq
        norm_num at hprod
        omega
    · -- c = 23
      have hdmod23 : d % 23 ≠ 1 :=
        not_one_mod (by norm_num) ⟨3 * 5 * d * e, by ring⟩
          ⟨2 * 4 * 22 * (e - 1), by ring⟩ hEq
      have hEqZ' : (345 : ℤ) * d * e = 352 * (((d : ℤ) - 1) * ((e : ℤ) - 1)) + 1 := by
        linear_combination hEqZ
      have hkey : (e : ℤ) * (7 * d - 352) = 352 * d - 353 := by
        linear_combination -hEqZ'
      have hd51 : 51 ≤ d := by
        by_contra hle
        have hdle : d ≤ 50 := by omega
        nlinarith only [hkey, show (24 : ℤ) ≤ d by exact_mod_cast (by omega : 24 ≤ d),
          show (d : ℤ) ≤ 50 by exact_mod_cast hdle,
          mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ e by positivity)
            (show (7 : ℤ) * d - 352 ≤ 0 by
              linarith [show (d : ℤ) ≤ 50 from by exact_mod_cast hdle])]
      have hd100 : d ≤ 100 := by
        by_contra hle
        have hd101 : 101 ≤ d := by omega
        nlinarith only [hkey,
          mul_pos (sub_pos.mpr (by exact_mod_cast hde : (d : ℤ) < e))
            (show (0 : ℤ) < 7 * d - 352 by
              linarith [show (51 : ℤ) ≤ d from by exact_mod_cast hd51]),
          mul_nonneg (show (0 : ℤ) ≤ (d : ℤ) - 101 from sub_nonneg.mpr (by exact_mod_cast hd101))
            (show (0 : ℤ) ≤ (d : ℤ) - 101 from sub_nonneg.mpr (by exact_mod_cast hd101)),
          show (101 : ℤ) ≤ d by exact_mod_cast hd101,
          show (d : ℤ) < e by exact_mod_cast hde]
      have hlist := allowed_le_100 hd (by omega) hdmod hd100
      have hd_cases : d = 53 ∨ d = 59 ∨ d = 83 ∨ d = 89 := by omega
      rcases hd_cases with rfl | rfl | rfl | rfl <;> omega
    · -- c = 29
      have hdmod29 : d % 29 ≠ 1 :=
        not_one_mod (by norm_num) ⟨3 * 5 * d * e, by ring⟩
          ⟨2 * 4 * 28 * (e - 1), by ring⟩ hEq
      have hEqZ' : (435 : ℤ) * d * e = 448 * (((d : ℤ) - 1) * ((e : ℤ) - 1)) + 1 := by
        linear_combination hEqZ
      have hkey : (e : ℤ) * (13 * d - 448) = 448 * d - 449 := by
        linear_combination -hEqZ'
      have hd35 : 35 ≤ d := by
        by_contra hle
        have hdle : d ≤ 34 := by omega
        nlinarith only [hkey, show (30 : ℤ) ≤ d by exact_mod_cast (by omega : 30 ≤ d),
          show (d : ℤ) ≤ 34 by exact_mod_cast hdle,
          mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ e by positivity)
            (show (13 : ℤ) * d - 448 ≤ 0 by
              linarith [show (d : ℤ) ≤ 34 from by exact_mod_cast hdle])]
      have hd68 : d ≤ 68 := by
        by_contra hle
        have hd69 : 69 ≤ d := by omega
        nlinarith only [hkey,
          mul_pos (sub_pos.mpr (by exact_mod_cast hde : (d : ℤ) < e))
            (show (0 : ℤ) < 13 * d - 448 by
              linarith [show (35 : ℤ) ≤ d from by exact_mod_cast hd35]),
          mul_nonneg (show (0 : ℤ) ≤ (d : ℤ) - 69 from sub_nonneg.mpr (by exact_mod_cast hd69))
            (show (0 : ℤ) ≤ (d : ℤ) - 69 from sub_nonneg.mpr (by exact_mod_cast hd69)),
          show (69 : ℤ) ≤ d by exact_mod_cast hd69,
          show (d : ℤ) < e by exact_mod_cast hde]
      have hlist := allowed_le_100 hd (by omega) hdmod (by omega)
      have hd_cases : d = 47 ∨ d = 53 := by omega
      rcases hd_cases with rfl | rfl <;> omega
  · -- b = 9
    have hc_eq : c = 11 := by
      by_cases hc17 : 17 ≤ c
      · exfalso
        have hd23 : 23 ≤ d := allowed_gt_17 hd hdmod (by omega)
        have he29 : 29 ≤ e := allowed_gt_23 he hemod (by omega)
        have hEqZ' : (27 : ℤ) * c * d * e
            = 32 * (((c : ℤ) - 1) * ((d : ℤ) - 1) * ((e : ℤ) - 1)) + 1 := by
          linear_combination hEqZ
        nlinarith only [hEqZ',
          mul_nonneg (show (0 : ℤ) ≤ (c : ℤ) - 17 from sub_nonneg.mpr (by exact_mod_cast hc17))
            (show (0 : ℤ) ≤ (d : ℤ) - 23 from sub_nonneg.mpr (by exact_mod_cast hd23)),
          show (0 : ℤ) ≤ (e : ℤ) - 29 from sub_nonneg.mpr (by exact_mod_cast he29),
          show (17 : ℤ) ≤ c by exact_mod_cast hc17, show (23 : ℤ) ≤ d by exact_mod_cast hd23,
          show (29 : ℤ) ≤ e by exact_mod_cast he29]
      · have hlist := allowed_le_100 hc (by omega) hcmod (by omega)
        omega
    subst hc_eq
    have hdmod11 : d % 11 ≠ 1 :=
      not_one_mod (by norm_num) ⟨3 * 9 * d * e, by ring⟩
        ⟨2 * 8 * 10 * (e - 1), by ring⟩ hEq
    have hd_eq : d = 17 := by
      by_cases hd29 : 29 ≤ d
      · exfalso
        have he31 : 31 ≤ e := by
          have := odd_succ_le (form_odd hd) (form_odd he) hde; omega
        have hEqZ' : (297 : ℤ) * d * e = 320 * (((d : ℤ) - 1) * ((e : ℤ) - 1)) + 1 := by
          linear_combination hEqZ
        nlinarith only [hEqZ',
          mul_nonneg (show (0 : ℤ) ≤ (d : ℤ) - 29 from sub_nonneg.mpr (by exact_mod_cast hd29))
            (show (0 : ℤ) ≤ (e : ℤ) - 31 from sub_nonneg.mpr (by exact_mod_cast he31)),
          show (29 : ℤ) ≤ d by exact_mod_cast hd29, show (31 : ℤ) ≤ e by exact_mod_cast he31]
      · have hlist := allowed_le_100 hd (by omega) hdmod (by omega)
        omega
    subst hd_eq
    omega

theorem OMA.solution : OMA.R_oeis_a340088_R1_H2_R1.H1 := by
  intro n hnodd hcard hsum ha
  have hn0 : n ≠ 0 := by
    rcases hnodd with ⟨k, hk⟩; omega
  have hdvd : iphi n ∣ n - 1 := OMA.R_oeis_a340088_R1.iphi_dvd_of_a n ha
  -- prime factors are odd primes
  have hprime_odd : ∀ p ∈ n.primeFactors, p.Prime ∧ Odd p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp, hpp.odd_of_ne_two ?_⟩
    intro hp2
    have h2dvd : 2 ∣ n := hp2 ▸ Nat.dvd_of_mem_primeFactors hp
    rcases hnodd with ⟨k, hk⟩
    obtain ⟨m, hm⟩ := h2dvd
    omega
  -- components
  set T : Finset (Sigma fun _ : ℕ => ℕ) :=
    n.primeFactors.sigma (fun p => (n.factorization p).bitIndices.toFinset) with hT
  set q : Sigma (fun _ : ℕ => ℕ) → ℕ := fun x => x.1 ^ (2 ^ x.2) with hq
  set S : Finset ℕ := T.image q with hS
  have hq_inj : Set.InjOn q T := by
    intro x hx y hy hxy
    rw [hT] at hx hy
    obtain ⟨hxp, -⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hyp, -⟩ := Finset.mem_sigma.mp hy
    simp only [hq] at hxy
    have hpx := (hprime_odd x.1 hxp).1
    have hpy := (hprime_odd y.1 hyp).1
    have hbase : x.1 = y.1 := by
      have hdvd1 : x.1 ∣ y.1 ^ (2 ^ y.2) := by
        rw [← hxy]
        exact dvd_pow_self x.1 (by positivity)
      have hdvd2 : x.1 ∣ y.1 := hpx.dvd_of_dvd_pow hdvd1
      exact (Nat.prime_dvd_prime_iff_eq hpx hpy).mp hdvd2
    have hexp : x.2 = y.2 := by
      have h1 : x.1 ^ (2 ^ x.2) = x.1 ^ (2 ^ y.2) := by
        rw [hxy, hbase]
      have h2 : 2 ^ x.2 = 2 ^ y.2 :=
        Nat.pow_right_injective hpx.two_le h1
      exact Nat.pow_right_injective (by norm_num) h2
    exact Sigma.ext hbase (by simp [hexp])
  have hcardT : T.card = ∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length := by
    rw [hT, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro p _
    exact List.toFinset_card_of_nodup Nat.bitIndices_nodup
  have hcardS : S.card = ∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length := by
    rw [hS, Finset.card_image_of_injOn hq_inj, hcardT]
  have hm_low : 2 ≤ S.card := by
    rw [hcardS]
    calc 2 ≤ n.primeFactors.card := hcard
      _ = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length := by
          apply Finset.sum_le_sum
          intro p hp
          have he : n.factorization p ≠ 0 := by
            have hpp := (hprime_odd p hp).1
            have hdvd_p : p ∣ n := Nat.dvd_of_mem_primeFactors hp
            have h1le := (Nat.Prime.dvd_iff_one_le_factorization hpp hn0).mp hdvd_p
            omega
          by_contra hlt
          have hlen : (n.factorization p).bitIndices.length = 0 := by omega
          have hnil : (n.factorization p).bitIndices = [] := by
            simpa using hlen
          have := Nat.sum_map_two_pow_bitIndices (n.factorization p)
          rw [hnil] at this
          simp at this
          exact he this.symm
  have hm_high : S.card ≤ 5 := by rw [hcardS]; exact hsum
  -- product of components is n
  have hprodS : ∏ x ∈ S, x = n := by
    rw [hS, Finset.prod_image hq_inj, hT, Finset.prod_sigma]
    simp only [hq]
    calc ∏ a ∈ n.primeFactors, ∏ s ∈ (n.factorization a).bitIndices.toFinset, a ^ (2 ^ s)
        = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          have hsum_eq : ∑ i ∈ (n.factorization p).bitIndices.toFinset, 2 ^ i
              = ((n.factorization p).bitIndices.map (fun i => 2 ^ i)).sum := by
            rw [Finset.sum, List.toFinset_val, Nat.bitIndices_nodup.dedup]
            rfl
          rw [hsum_eq, Nat.sum_map_two_pow_bitIndices]
      _ = n := (Nat.prod_primeFactors_pow_factorization hn0).symm
  -- product of (component - 1) is iphi n
  have hprodS1 : ∏ x ∈ S, (x - 1) = iphi n := by
    rw [hS, Finset.prod_image hq_inj, hT, Finset.prod_sigma]
    simp only [hq]
    unfold iphi
    apply Finset.prod_congr rfl
    intro p hp
    rw [← Finset.prod_filter]
    apply Finset.prod_congr _ (fun i _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    constructor
    · intro htest
      refine ⟨?_, htest⟩
      have hle : 2 ^ i ≤ n.factorization p := Nat.ge_two_pow_of_testBit htest
      have hlt : i < 2 ^ i := Nat.lt_two_pow_self
      omega
    · rintro ⟨-, htest⟩
      exact htest
  have hformS : ∀ x ∈ S, Form x := by
    intro x hx
    rw [hS, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hT] at hy
    obtain ⟨hyp, -⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hpp, hodd⟩ := hprime_odd y.1 hyp
    exact ⟨y.1, y.2, hpp, hodd, rfl⟩
  -- sorted tuple cases
  interval_cases hm : S.card
  · -- m = 2
    set f := S.orderEmbOfFin hm with hf
    have hprod : f 0 * f 1 = n := by
      have h := hprodS
      rw [← Finset.map_orderEmbOfFin_univ S hm, Finset.prod_map] at h
      rwa [Fin.prod_univ_two] at h
    have hprod1 : (f 0 - 1) * (f 1 - 1) = iphi n := by
      have h := hprodS1
      rw [← Finset.map_orderEmbOfFin_univ S hm, Finset.prod_map] at h
      rwa [Fin.prod_univ_two] at h
    exact tuple2 (hformS _ (Finset.orderEmbOfFin_mem S hm 0))
      (hformS _ (Finset.orderEmbOfFin_mem S hm 1))
      (f.strictMono (by decide)) (by rw [← hprod1, ← hprod] at hdvd; exact hdvd)
  · -- m = 3
    set f := S.orderEmbOfFin hm with hf
    have hprod : f 0 * f 1 * f 2 = n := by
      have h := hprodS
      rw [← Finset.map_orderEmbOfFin_univ S hm, Finset.prod_map] at h
      rwa [Fin.prod_univ_three] at h
    have hprod1 : (f 0 - 1) * (f 1 - 1) * (f 2 - 1) = iphi n := by
      have h := hprodS1
      rw [← Finset.map_orderEmbOfFin_univ S hm, Finset.prod_map] at h
      rwa [Fin.prod_univ_three] at h
    exact tuple3 (hformS _ (Finset.orderEmbOfFin_mem S hm 0))
      (hformS _ (Finset.orderEmbOfFin_mem S hm 1))
      (hformS _ (Finset.orderEmbOfFin_mem S hm 2))
      (f.strictMono (by decide)) (f.strictMono (by decide))
      (by rw [← hprod1, ← hprod] at hdvd; exact hdvd)
  · -- m = 4
    set f := S.orderEmbOfFin hm with hf
    have hprod : f 0 * f 1 * f 2 * f 3 = n := by
      have h := hprodS
      rw [← Finset.map_orderEmbOfFin_univ S hm, Finset.prod_map] at h
      rwa [Fin.prod_univ_four] at h
    have hprod1 : (f 0 - 1) * (f 1 - 1) * (f 2 - 1) * (f 3 - 1) = iphi n := by
      have h := hprodS1
      rw [← Finset.map_orderEmbOfFin_univ S hm, Finset.prod_map] at h
      rwa [Fin.prod_univ_four] at h
    exact tuple4 (hformS _ (Finset.orderEmbOfFin_mem S hm 0))
      (hformS _ (Finset.orderEmbOfFin_mem S hm 1))
      (hformS _ (Finset.orderEmbOfFin_mem S hm 2))
      (hformS _ (Finset.orderEmbOfFin_mem S hm 3))
      (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide))
      (by rw [← hprod1, ← hprod] at hdvd; exact hdvd)
  · -- m = 5
    set f := S.orderEmbOfFin hm with hf
    have hprod : f 0 * f 1 * f 2 * f 3 * f 4 = n := by
      have h := hprodS
      rw [← Finset.map_orderEmbOfFin_univ S hm, Finset.prod_map] at h
      rwa [Fin.prod_univ_five] at h
    have hprod1 : (f 0 - 1) * (f 1 - 1) * (f 2 - 1) * (f 3 - 1) * (f 4 - 1) = iphi n := by
      have h := hprodS1
      rw [← Finset.map_orderEmbOfFin_univ S hm, Finset.prod_map] at h
      rwa [Fin.prod_univ_five] at h
    exact tuple5 (hformS _ (Finset.orderEmbOfFin_mem S hm 0))
      (hformS _ (Finset.orderEmbOfFin_mem S hm 1))
      (hformS _ (Finset.orderEmbOfFin_mem S hm 2))
      (hformS _ (Finset.orderEmbOfFin_mem S hm 3))
      (hformS _ (Finset.orderEmbOfFin_mem S hm 4))
      (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide))
      (f.strictMono (by decide))
      (by rw [← hprod1, ← hprod] at hdvd; exact hdvd)
