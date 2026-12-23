import OMAReductions.R_mo_328550_R1

-- Step mo-328550.R1.H1: hypothesis H1 of reduction mo-328550.R1
-- Credit: @sdphadke
-- H1 := ∀ (a : ℝ), 0 < a →   ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]     (W : ℕ → ℝ≥0 → Ω → ℝ),     (∀ i, IsBrownianReal (W i) P) →     iIndepFun (fun i ω t => W i t ω) P →     ∀ ε : ℝ, 0 < ε →     (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,       1 - δ < (P {ω | ε < ((n + 1 : ℕ) : ℝ) ^ a * leastGramEigenvalue n W ω}).toReal) →     Tendsto (fun n : ℕ =>       (P {ω | ε < ((n + 1 : ℕ) : ℝ) ^ a * leastGramEigenvalue n W ω}).toReal)       atTop (𝓝 1)

theorem OMA.solution : OMA.R_mo_328550_R1.H1 := by
  intro a _ Ω _ P _ W _ _ ε _ h
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h δ hδ)
  refine ⟨N, fun n hn => ?_⟩
  have hn' := hN n hn
  have hle : (P {ω | ε < ((n + 1 : ℕ) : ℝ) ^ a *
      OMA.S_mo_328550.leastGramEigenvalue n W ω}).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp) MeasureTheory.prob_le_one
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

