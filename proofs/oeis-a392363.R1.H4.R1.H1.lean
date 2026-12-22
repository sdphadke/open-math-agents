import OMAReductions.R_oeis_a392363_R1_H4_R1

-- Step oeis-a392363.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a392363.R1.H4.R1
-- Credit: @sdphadke

open OMA.S_oeis_a392363

theorem OMA.solution : OMA.R_oeis_a392363_R1_H4_R1.H1 := by
  intro P hP
  have hconn : (G.induce (P : Set (ℤ × ℤ))).Connected := hP
  obtain ⟨p, hp⟩ : ∃ p, p ∈ P := by
    obtain ⟨⟨p, hp⟩⟩ := hconn.nonempty
    exact ⟨p, Finset.mem_coe.mp hp⟩
  -- Each edge moves each coordinate by at most 1.
  have hedge : ∀ {u v : ℤ × ℤ}, G.Adj u v → |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1 := by
    intro u v h
    unfold G at h
    rw [SimpleGraph.fromRel_adj] at h
    obtain ⟨-, h⟩ := h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) <;>
      simp only [abs_le] <;> omega
  -- Coordinate displacement along a walk is at most its length.
  have hwalk : ∀ {a b : ↥(P : Set (ℤ × ℤ))} (w : (G.induce (P : Set (ℤ × ℤ))).Walk a b),
      |b.1.1 - a.1.1| ≤ (w.length : ℤ) ∧ |b.1.2 - a.1.2| ≤ (w.length : ℤ) := by
    intro a b w
    induction w with
    | nil => simp
    | cons h w ih =>
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨he1, he2⟩ := hedge h
      simp only [Function.Embedding.subtype_apply] at he1 he2
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, abs_le] at *
      omega
  -- Hence every point of P is within coordinate distance card - 1 of p,
  -- via a path (distinct vertices, so length < card).
  have hbound : ∀ x ∈ P, |x.1 - p.1| ≤ (P.card : ℤ) - 1 ∧ |x.2 - p.2| ≤ (P.card : ℤ) - 1 := by
    intro x hx
    obtain ⟨w, hw⟩ := hconn.exists_isPath ⟨p, Finset.mem_coe.mpr hp⟩ ⟨x, Finset.mem_coe.mpr hx⟩
    have hlen : w.length < P.card := by
      have h := hw.length_lt
      rwa [← Set.toFinset_card, Finset.toFinset_coe] at h
    have hlen' : (w.length : ℤ) < (P.card : ℤ) := by exact_mod_cast hlen
    obtain ⟨hb1, hb2⟩ := hwalk w
    dsimp only at hb1 hb2
    constructor <;> omega
  -- The rooting automorphism: translate by -p if p has even parity,
  -- reflect in the first coordinate then translate if p has odd parity.
  obtain ⟨s, hs, hpar⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (s = 1 → Even (p.1 + p.2)) ∧ (s = -1 → Odd (p.1 + p.2)) := by
    by_cases hev : Even (p.1 + p.2)
    · exact ⟨1, Or.inl rfl, fun _ => hev, fun h => by omega⟩
    · exact ⟨-1, Or.inr rfl, fun h => by omega, fun _ => Int.not_even_iff_odd.mp hev⟩
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun x => (s * (x.1 - p.1), x.2 - p.2)
      invFun := fun y => (p.1 + s * y.1, y.2 + p.2)
      left_inv := by
        intro x
        rcases hs with rfl | rfl <;> apply Prod.ext <;> simp
      right_inv := by
        intro y
        rcases hs with rfl | rfl <;> apply Prod.ext <;> simp }
  let f : G ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        rcases hs with rfl | rfl
        · have hev := hpar.1 rfl
          obtain ⟨t, ht⟩ := hev
          show G.Adj (1 * (a.1 - p.1), a.2 - p.2) (1 * (b.1 - p.1), b.2 - p.2) ↔ G.Adj a b
          unfold G
          rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
          change ((1 * (a.1 - p.1), a.2 - p.2) : ℤ × ℤ) ≠ (1 * (b.1 - p.1), b.2 - p.2) ∧
              (((1 * (a.1 - p.1) = 1 * (b.1 - p.1) ∧ (b.2 - p.2) = (a.2 - p.2) + 1) ∨ ((a.2 - p.2) = (b.2 - p.2) ∧ Even (1 * (a.1 - p.1) + (a.2 - p.2)) ∧ 1 * (b.1 - p.1) = 1 * (a.1 - p.1) + 1)) ∨ ((1 * (b.1 - p.1) = 1 * (a.1 - p.1) ∧ (a.2 - p.2) = (b.2 - p.2) + 1) ∨ ((b.2 - p.2) = (a.2 - p.2) ∧ Even (1 * (b.1 - p.1) + (b.2 - p.2)) ∧ 1 * (a.1 - p.1) = 1 * (b.1 - p.1) + 1))) ↔
            a ≠ b ∧ (((a.1 = b.1 ∧ b.2 = a.2 + 1) ∨ (a.2 = b.2 ∧ Even (a.1 + a.2) ∧ b.1 = a.1 + 1)) ∨ ((b.1 = a.1 ∧ a.2 = b.2 + 1) ∨ (b.2 = a.2 ∧ Even (b.1 + b.2) ∧ a.1 = b.1 + 1)))
          have hne : ((1 * (a.1 - p.1), a.2 - p.2) : ℤ × ℤ) ≠ (1 * (b.1 - p.1), b.2 - p.2) ↔ a ≠ b := by
            simp only [ne_eq, Prod.ext_iff]
            omega
          rw [hne]
          constructor
          · rintro ⟨hne', (⟨h1, h2⟩ | ⟨h1, ⟨u, hu⟩, h3⟩) | (⟨h1, h2⟩ | ⟨h1, ⟨u, hu⟩, h3⟩)⟩
            · exact ⟨hne', Or.inl (Or.inl ⟨by omega, by omega⟩)⟩
            · exact ⟨hne', Or.inl (Or.inr ⟨by omega, ⟨u + t, by omega⟩, by omega⟩)⟩
            · exact ⟨hne', Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
            · exact ⟨hne', Or.inr (Or.inr ⟨by omega, ⟨u + t, by omega⟩, by omega⟩)⟩
          · rintro ⟨hne', (⟨h1, h2⟩ | ⟨h1, ⟨u, hu⟩, h3⟩) | (⟨h1, h2⟩ | ⟨h1, ⟨u, hu⟩, h3⟩)⟩
            · exact ⟨hne', Or.inl (Or.inl ⟨by omega, by omega⟩)⟩
            · exact ⟨hne', Or.inl (Or.inr ⟨by omega, ⟨u - t, by omega⟩, by omega⟩)⟩
            · exact ⟨hne', Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
            · exact ⟨hne', Or.inr (Or.inr ⟨by omega, ⟨u - t, by omega⟩, by omega⟩)⟩
        · have hodd := hpar.2 rfl
          obtain ⟨t, ht⟩ := hodd
          show G.Adj (-1 * (a.1 - p.1), a.2 - p.2) (-1 * (b.1 - p.1), b.2 - p.2) ↔ G.Adj a b
          unfold G
          rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
          change ((-1 * (a.1 - p.1), a.2 - p.2) : ℤ × ℤ) ≠ (-1 * (b.1 - p.1), b.2 - p.2) ∧
              (((-1 * (a.1 - p.1) = -1 * (b.1 - p.1) ∧ (b.2 - p.2) = (a.2 - p.2) + 1) ∨ ((a.2 - p.2) = (b.2 - p.2) ∧ Even (-1 * (a.1 - p.1) + (a.2 - p.2)) ∧ -1 * (b.1 - p.1) = -1 * (a.1 - p.1) + 1)) ∨ ((-1 * (b.1 - p.1) = -1 * (a.1 - p.1) ∧ (a.2 - p.2) = (b.2 - p.2) + 1) ∨ ((b.2 - p.2) = (a.2 - p.2) ∧ Even (-1 * (b.1 - p.1) + (b.2 - p.2)) ∧ -1 * (a.1 - p.1) = -1 * (b.1 - p.1) + 1))) ↔
            a ≠ b ∧ (((a.1 = b.1 ∧ b.2 = a.2 + 1) ∨ (a.2 = b.2 ∧ Even (a.1 + a.2) ∧ b.1 = a.1 + 1)) ∨ ((b.1 = a.1 ∧ a.2 = b.2 + 1) ∨ (b.2 = a.2 ∧ Even (b.1 + b.2) ∧ a.1 = b.1 + 1)))
          have hne : ((-1 * (a.1 - p.1), a.2 - p.2) : ℤ × ℤ) ≠ (-1 * (b.1 - p.1), b.2 - p.2) ↔ a ≠ b := by
            simp only [ne_eq, Prod.ext_iff]
            omega
          rw [hne]
          constructor
          · rintro ⟨hne', (⟨h1, h2⟩ | ⟨h1, ⟨u, hu⟩, h3⟩) | (⟨h1, h2⟩ | ⟨h1, ⟨u, hu⟩, h3⟩)⟩
            · exact ⟨hne', Or.inl (Or.inl ⟨by omega, by omega⟩)⟩
            · exact ⟨hne', Or.inr (Or.inr ⟨by omega, ⟨a.1 + u - t + p.2 - 1, by omega⟩, by omega⟩)⟩
            · exact ⟨hne', Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
            · exact ⟨hne', Or.inl (Or.inr ⟨by omega, ⟨b.1 + u - t + p.2 - 1, by omega⟩, by omega⟩)⟩
          · rintro ⟨hne', (⟨h1, h2⟩ | ⟨h1, ⟨u, hu⟩, h3⟩) | (⟨h1, h2⟩ | ⟨h1, ⟨u, hu⟩, h3⟩)⟩
            · exact ⟨hne', Or.inl (Or.inl ⟨by omega, by omega⟩)⟩
            · exact ⟨hne', Or.inr (Or.inr ⟨by omega, ⟨u - a.1 + t - p.2, by omega⟩, by omega⟩)⟩
            · exact ⟨hne', Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
            · exact ⟨hne', Or.inl (Or.inr ⟨by omega, ⟨u - b.1 + t - p.2, by omega⟩, by omega⟩)⟩ }
  refine ⟨f, ?_, ?_, ?_⟩
  · -- IsPoly of the image: connectedness maps along f restricted to P.
    show IsPoly (P.map f.toEquiv.toEmbedding)
    have hQ : (G.induce ((P.map f.toEquiv.toEmbedding : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Connected := by
      refine SimpleGraph.Connected.map (G := G.induce (P : Set (ℤ × ℤ))) ?_ ?_ hconn
      · exact
          { toFun := fun x => ⟨f x.1, Finset.mem_coe.mpr
              (Finset.mem_map.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
            map_rel' := fun h => f.map_rel_iff.mpr h }
      · intro ⟨y, hy⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        exact ⟨⟨x, Finset.mem_coe.mpr hx⟩, rfl⟩
    exact hQ
  · -- (0, 0) is the image of p.
    show (0, 0) ∈ P.map f.toEquiv.toEmbedding
    refine Finset.mem_map.mpr ⟨p, hp, ?_⟩
    show (s * (p.1 - p.1), p.2 - p.2) = (0, 0)
    simp
  · -- The box bound.
    show P.map f.toEquiv.toEmbedding ⊆
      Finset.Icc (1 - (P.card : ℤ), 1 - (P.card : ℤ)) ((P.card : ℤ) - 1, (P.card : ℤ) - 1)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    show (s * (x.1 - p.1), x.2 - p.2) ∈
      Finset.Icc (1 - (P.card : ℤ), 1 - (P.card : ℤ)) ((P.card : ℤ) - 1, (P.card : ℤ) - 1)
    simp only [Finset.mem_Icc, Prod.le_def]
    obtain ⟨hb1, hb2⟩ := hbound x hx
    rcases hs with rfl | rfl <;> simp only [abs_le] at hb1 hb2 <;> omega
