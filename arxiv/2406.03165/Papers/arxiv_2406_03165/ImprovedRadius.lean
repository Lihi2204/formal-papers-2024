module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Yu, Yair Censor, Guojie Luo,
   "Floorplanning with I/O assignment via feasibility-seeking and superiorization methods",
   arXiv:2406.03165 (v1), https://arxiv.org/abs/2406.03165, DOI:
   https://doi.org/10.1109/TCAD.2024.3408106.. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03165.Formulation
public import Papers.arxiv_2406_03165.ActiveIndices

/-!
# Improved Attraction Radius for Two Active Directional Indices

Formalizes the hyperplane bisector gap, the `|K_{i,j}(z_star)| = 2` attraction radius, the
two-coordinate swapping geometric argument, and the combined piecewise improved attraction radius
(`arXiv:2406.03165v1`, Appendix B) under standard Lean axioms.

## Main declarations

* `hyperplaneGap`, `hyperplaneGap_swap`, `hyperplaneGap_sq`: distance to the bisector hyperplane
  separating opposite directional non-overlap constraints.
* `k2AttractionRadius`, `le_k2AttractionRadius`, `k2AttractionRadius_pos`,
  `activeIndices_subset_of_mem_ball_k2`: improved attraction radius and active-index inclusion for
  `|K_{i,j}(z_star)| = 2`.
* `updateTwo`, `updateTwo_apply_fst`, `updateTwo_apply_snd`, `updateTwo_apply_other`,
  `yModIdx_ne_xModIdx`, `two_coord_sq_le_dist_sq`, `dist_sq_sub_dist_sq_updateTwo`: two-coordinate
  perturbation API on `EuclideanSpace ℝ (Fin d)`.
* `improvedAttractionRadius`, `improvedAttractionRadius_pos`,
  `activeIndices_subset_of_mem_ball_improved`: piecewise improved attraction radius combining
  `k1AttractionRadius` and `k2AttractionRadius`.
-/

namespace Papers.arxiv_2406_03165

open Metric Set

public section

/-! ### 1. Hyperplane Gap & k = 2 Attraction Radius -/

/-- Euclidean distance `|(a - b) + (c - d) / 2| / √2` to the bisector hyperplane separating
opposite directional non-overlap constraints. -/
noncomputable def hyperplaneGap (a b c d : ℝ) : ℝ := |(a - b) + (c - d) / 2| / Real.sqrt 2

theorem hyperplaneGap_def (a b c d : ℝ) :
    hyperplaneGap a b c d = |(a - b) + (c - d) / 2| / Real.sqrt 2 := by rfl

/-- Swapping `(a, c)` with `(b, d)` preserves `hyperplaneGap`. -/
theorem hyperplaneGap_swap (a b c d : ℝ) :
    hyperplaneGap b a d c = hyperplaneGap a b c d := by
  rw [hyperplaneGap_def, hyperplaneGap_def,
    show (b - a) + (d - c) / 2 = -((a - b) + (c - d) / 2) by ring, abs_neg]

/-- Squared identity `hyperplaneGap a b c d ^ 2 = ((a - b) + (c - d) / 2) ^ 2 / 2`. -/
theorem hyperplaneGap_sq (a b c d : ℝ) :
    hyperplaneGap a b c d ^ 2 = ((a - b) + (c - d) / 2) ^ 2 / 2 := by
  rw [hyperplaneGap_def, div_pow, sq_abs, Real.sq_sqrt (by norm_num)]

/-- Improved attraction radius when `|K_{i,j}(z_star)| = 2`:
`min(g(x_i*, x_j*, w_i, w_j), g(y_i*, y_j*, h_i, h_j))`. -/
noncomputable def k2AttractionRadius (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : ℝ :=
  min (hyperplaneGap (xMod fp z_star i) (xMod fp z_star j) (fp.width i) (fp.width j))
    (hyperplaneGap (yMod fp z_star i) (yMod fp z_star j) (fp.height i) (fp.height j))

theorem k2AttractionRadius_def (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : k2AttractionRadius fp i j z_star =
      min (hyperplaneGap (xMod fp z_star i) (xMod fp z_star j) (fp.width i) (fp.width j))
        (hyperplaneGap (yMod fp z_star i) (yMod fp z_star j) (fp.height i) (fp.height j)) := by rfl

private theorem activeIndices_card_two_split {fp : Floorplan} {i j : Fin fp.numModules}
    {z_star : CoordSpace fp.totalDim} (hfp : fp.IsPositive)
    (hz : z_star ∈ pairConstraintSet fp i j) (hcard : (activeIndices fp i j z_star).card = 2) :
    (.L ∈ activeIndices fp i j z_star ∨ .R ∈ activeIndices fp i j z_star) ∧
      (.B ∈ activeIndices fp i j z_star ∨ .A ∈ activeIndices fp i j z_star) := by
  obtain ⟨h1, h2⟩ := card_activeIndices_inter_LR_BA hfp hz
  have hsplit : activeIndices fp i j z_star =
      (activeIndices fp i j z_star ∩ ({RelPos.L, RelPos.R} : Finset RelPos)) ∪
        (activeIndices fp i j z_star ∩ ({RelPos.B, RelPos.A} : Finset RelPos)) := by
    ext k; cases k <;> simp
  have hle : 2 ≤ (activeIndices fp i j z_star ∩ ({RelPos.L, RelPos.R} : Finset RelPos)).card +
      (activeIndices fp i j z_star ∩ ({RelPos.B, RelPos.A} : Finset RelPos)).card := by
    have hu := Finset.card_union_le
      (activeIndices fp i j z_star ∩ ({RelPos.L, RelPos.R} : Finset RelPos))
      (activeIndices fp i j z_star ∩ ({RelPos.B, RelPos.A} : Finset RelPos))
    rwa [← hsplit, hcard] at hu
  obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp
    (by omega : 0 < (activeIndices fp i j z_star ∩ ({RelPos.L, RelPos.R} : Finset RelPos)).card)
  obtain ⟨k₂, hk₂⟩ := Finset.card_pos.mp
    (by omega : 0 < (activeIndices fp i j z_star ∩ ({RelPos.B, RelPos.A} : Finset RelPos)).card)
  obtain ⟨hk₁a, hk₁s⟩ := Finset.mem_inter.mp hk₁
  obtain ⟨hk₂a, hk₂s⟩ := Finset.mem_inter.mp hk₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁s hk₂s
  rcases hk₁s with rfl | rfl <;> rcases hk₂s with rfl | rfl
  exacts [⟨.inl hk₁a, .inl hk₂a⟩, ⟨.inl hk₁a, .inr hk₂a⟩,
    ⟨.inr hk₁a, .inl hk₂a⟩, ⟨.inr hk₁a, .inr hk₂a⟩]

/-- Explicit dimension lower bound on `k2AttractionRadius` when `|K_{i,j}(z_star)| = 2`. -/
theorem le_k2AttractionRadius {fp : Floorplan} {i j : Fin fp.numModules} {lam : ℝ}
    (hfp : fp.IsPositive) (hlam : lam ≠ 0) {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ setValuedFixedPoints (relaxedProjSet (pairConstraintSet fp i j) lam))
    (hcard : (activeIndices fp i j z_star).card = 2) :
    min ((fp.width i + fp.width j) / (2 * Real.sqrt 2))
        ((fp.height i + fp.height j) / (2 * Real.sqrt 2)) ≤
      k2AttractionRadius fp i j z_star := by
  have hz := (mem_setValuedFixedPoints_relaxedProjSet_iff hlam).mp hz_star
  obtain ⟨hLR, hBA⟩ := activeIndices_card_two_split hfp hz hcard
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [k2AttractionRadius_def]; refine min_le_min ?_ ?_
  · rw [hyperplaneGap_def, div_mul_eq_div_div]; refine div_le_div_of_nonneg_right ?_ hs
    rcases hLR with hL | hR
    · have hno := (mem_pairConstraintPiece_iff.mp
        ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hL)).1
      simp only [mem_nonOverlapRelSet_iff] at hno
      exact (by linarith : (fp.width i + fp.width j) / 2 ≤ -(_)).trans (neg_le_abs _)
    · have hno := (mem_pairConstraintPiece_iff.mp
        ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hR)).1
      simp only [mem_nonOverlapRelSet_iff] at hno
      exact (by linarith : (fp.width i + fp.width j) / 2 ≤ _).trans (le_abs_self _)
  · rw [hyperplaneGap_def, div_mul_eq_div_div]; refine div_le_div_of_nonneg_right ?_ hs
    rcases hBA with hB | hA
    · have hno := (mem_pairConstraintPiece_iff.mp
        ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hB)).1
      simp only [mem_nonOverlapRelSet_iff] at hno
      exact (by linarith : (fp.height i + fp.height j) / 2 ≤ -(_)).trans (neg_le_abs _)
    · have hno := (mem_pairConstraintPiece_iff.mp
        ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hA)).1
      simp only [mem_nonOverlapRelSet_iff] at hno
      exact (by linarith : (fp.height i + fp.height j) / 2 ≤ _).trans (le_abs_self _)

/-- Positivity of `k2AttractionRadius` when `|K_{i,j}(z_star)| = 2` in a positive floorplan. -/
theorem k2AttractionRadius_pos {fp : Floorplan} {i j : Fin fp.numModules} {lam : ℝ}
    (hfp : fp.IsPositive) (hlam : lam ≠ 0) {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ setValuedFixedPoints (relaxedProjSet (pairConstraintSet fp i j) lam))
    (hcard : (activeIndices fp i j z_star).card = 2) :
    0 < k2AttractionRadius fp i j z_star := by
  obtain ⟨-, -, hw_pos, hh_pos⟩ := fp.isPositive_iff.mp hfp
  have hwi := hw_pos i; have hwj := hw_pos j; have hhi := hh_pos i; have hhj := hh_pos j
  have hsqrt : 0 < 2 * Real.sqrt 2 :=
    mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr (by norm_num))
  exact (lt_min (div_pos (by linarith) hsqrt) (div_pos (by linarith) hsqrt)).trans_le
    (le_k2AttractionRadius hfp hlam hz_star hcard)

/-! ### 2. Planar Swap Lemma and Two-Coordinate Perturbation API -/

/-- Planar 2D coordinate-swapping inequality for `w₂ ≤ w₁`. -/
theorem exists_2d_swap_lt_of_le {w₁ w₂ x₁s x₂s z₁ z₂ : ℝ} (W u₁ u₂ : ℝ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hW : w₁ + w₂ ≤ W) (hwle : w₂ ≤ w₁)
    (hx₁s : 0 ≤ x₁s) (hxs : x₁s + w₁ ≤ x₂s) (hu₂ : 0 ≤ u₂) (hu : u₂ + w₂ ≤ u₁) (hu₁ : u₁ ≤ W - w₁)
    (hz : (z₁ - x₁s) ^ 2 + (z₂ - x₂s) ^ 2 < hyperplaneGap x₁s x₂s w₁ w₂ ^ 2) :
    ∃ v₁ v₂ : ℝ, 0 ≤ v₁ ∧ v₁ + w₁ ≤ v₂ ∧ v₂ ≤ W - w₂ ∧
      (z₁ - v₁) ^ 2 + (z₂ - v₂) ^ 2 < (z₁ - u₁) ^ 2 + (z₂ - u₂) ^ 2 := by
  let δ : ℝ := (w₁ - w₂) / 2; let s : ℝ := x₂s - x₁s - δ
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hs_pos : 0 < s := by dsimp [s, δ]; linarith
  have hball : 2 * ((z₁ - x₁s) ^ 2 + (z₂ - x₂s) ^ 2) < s ^ 2 := by
    rw [hyperplaneGap_sq] at hz
    have hsq : ((x₁s - x₂s) + (w₁ - w₂) / 2) ^ 2 = s ^ 2 := by dsimp [s, δ]; ring
    linarith
  have hsum_sq : ((z₁ - x₁s) - (z₂ - x₂s)) ^ 2 + (-(z₁ - x₁s) - (z₂ - x₂s)) ^ 2 =
      2 * ((z₁ - x₁s) ^ 2 + (z₂ - x₂s) ^ 2) := by ring
  have hdiff : δ < z₂ - z₁ := by
    have hlt := (abs_lt_of_sq_lt_sq'
      (by linarith [sq_nonneg (-(z₁ - x₁s) - (z₂ - x₂s))] :
        ((z₁ - x₁s) - (z₂ - x₂s)) ^ 2 < s ^ 2) hs_pos.le).2
    dsimp [s] at hlt; linarith
  have hadd : δ < z₁ + z₂ := by
    have hlt := (abs_lt_of_sq_lt_sq'
      (by linarith [sq_nonneg ((z₁ - x₁s) - (z₂ - x₂s))] :
        (-(z₁ - x₁s) - (z₂ - x₂s)) ^ 2 < s ^ 2) hs_pos.le).2
    dsimp [s] at hlt; linarith
  refine ⟨max (u₂ - δ) 0, max (u₁ + δ) w₁, le_max_right _ _, ?_,
    max_le (by dsimp [δ]; linarith) (by linarith), ?_⟩
  · rcases le_total (u₂ - δ) 0 with h1 | h1
    · rw [max_eq_right h1, zero_add]; exact le_max_right _ _
    · rw [max_eq_left h1]; exact (by dsimp [δ]; linarith : u₂ - δ + w₁ ≤ u₁ + δ).trans
        (le_max_left _ _)
  · rcases le_total (u₂ - δ) 0 with h1 | h1
    · rw [max_eq_right h1]; rcases le_total (u₁ + δ) w₁ with h2 | h2
      · rw [max_eq_right h2]
        let A : ℝ := w₁ - u₂; let m : ℝ := (w₁ + w₂) / 2
        let t : ℝ := x₂s - x₁s - w₁; let Δ₁ : ℝ := z₁ - x₁s; let Δ₂ : ℝ := z₂ - x₂s
        have ht : 0 ≤ t := by dsimp [t]; linarith
        have hAm : m ≤ A := by dsimp [A, m, δ] at h1 ⊢; linarith
        have hu₁m : u₁ ≤ m := by dsimp [m, δ] at h2 ⊢; linarith
        have hAu₁ : 0 ≤ A - u₁ := by linarith
        have hA_pos : 0 < A := by linarith
        have hsum_pos : 0 < A ^ 2 + u₁ ^ 2 := by positivity
        have hA_u₁_ge : 2 * m ^ 2 ≤ A ^ 2 + u₁ ^ 2 := by
          have hid : (w₁ - u₂) ^ 2 + (u₂ + w₂) ^ 2 = 2 * m ^ 2 + 2 * (δ - u₂) ^ 2 := by
            dsimp [m, δ]; ring
          have hu_sq : (u₂ + w₂) ^ 2 ≤ u₁ ^ 2 := pow_le_pow_left₀ (by linarith) hu 2
          dsimp [A]; linarith [sq_nonneg (δ - u₂)]
        have hquad_ge : 2 * (A ^ 2 + u₁ ^ 2) * s ^ 2 ≤ (A ^ 2 + u₁ ^ 2 + 2 * A * t) ^ 2 := by
          have hs_eq : s = m + t := by dsimp [s, m, t, δ]; ring
          rw [hs_eq]
          have hid : (A ^ 2 + u₁ ^ 2 + 2 * A * t) ^ 2 - 2 * (A ^ 2 + u₁ ^ 2) * (m + t) ^ 2 =
              (A ^ 2 + u₁ ^ 2) * (A ^ 2 + u₁ ^ 2 - 2 * m ^ 2) +
                4 * t * (A - m) * (A ^ 2 + u₁ ^ 2) + 2 * t ^ 2 * (A - u₁) * (A + u₁) := by ring
          have h1n := mul_nonneg hsum_pos.le (by linarith : 0 ≤ A ^ 2 + u₁ ^ 2 - 2 * m ^ 2)
          have h2n := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 4 * t) (by linarith : 0 ≤ A - m))
            hsum_pos.le
          have h3n := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * t ^ 2) hAu₁)
            (by linarith : 0 ≤ A + u₁)
          linarith
        have hcs : (2 * u₁ * Δ₁ - 2 * A * Δ₂) ^ 2 < (A ^ 2 + u₁ ^ 2 + 2 * A * t) ^ 2 := by
          have hid : (2 * u₁ * Δ₁ - 2 * A * Δ₂) ^ 2 + (2 * A * Δ₁ + 2 * u₁ * Δ₂) ^ 2 =
              2 * (A ^ 2 + u₁ ^ 2) * (2 * (Δ₁ ^ 2 + Δ₂ ^ 2)) := by ring
          have hlt1 := mul_lt_mul_of_pos_left hball
            (mul_pos (by norm_num : (0 : ℝ) < 2) hsum_pos)
          linarith [sq_nonneg (2 * A * Δ₁ + 2 * u₁ * Δ₂)]
        have hlin := (abs_lt_of_sq_lt_sq' hcs (by positivity)).2
        have hD₂ : (z₁ - u₁) ^ 2 + (z₂ - u₂) ^ 2 - ((z₁ - 0) ^ 2 + (z₂ - w₁) ^ 2) =
            (A ^ 2 + u₁ ^ 2 + 2 * A * t) + 2 * x₁s * (A - u₁) -
              (2 * u₁ * Δ₁ - 2 * A * Δ₂) := by dsimp [A, t, Δ₁, Δ₂]; ring
        linarith [mul_nonneg (by linarith : 0 ≤ 2 * x₁s) hAu₁]
      · rw [max_eq_left h2]
        have hD₃ : (z₁ - u₁) ^ 2 + (z₂ - u₂) ^ 2 - ((z₁ - 0) ^ 2 + (z₂ - (u₁ + δ)) ^ 2) =
            (z₂ - z₁ - δ) * (2 * u₁ + δ - u₂) + (z₁ + z₂ - δ) * (δ - u₂) + (δ - u₂) ^ 2 := by ring
        linarith [mul_pos (by linarith : 0 < z₂ - z₁ - δ) (by linarith : 0 < 2 * u₁ + δ - u₂),
          mul_nonneg (by linarith : 0 ≤ z₁ + z₂ - δ) (by linarith : 0 ≤ δ - u₂),
          sq_nonneg (δ - u₂)]
    · have h2 : w₁ ≤ u₁ + δ := by dsimp [δ] at h1 ⊢; linarith
      rw [max_eq_left h1, max_eq_left h2]
      have hD₁ : (z₁ - u₁) ^ 2 + (z₂ - u₂) ^ 2 - ((z₁ - (u₂ - δ)) ^ 2 + (z₂ - (u₁ + δ)) ^ 2) =
          2 * (z₂ - z₁ - δ) * (u₁ - u₂ + δ) := by ring
      linarith [mul_pos (by linarith : 0 < 2 * (z₂ - z₁ - δ)) (by linarith : 0 < u₁ - u₂ + δ)]

/-- General planar 2D coordinate-swapping inequality showing that every reversed feasible
configuration can be swapped to a strictly closer valid configuration whenever `(z₁, z₂)` lies
within `hyperplaneGap x₁s x₂s w₁ w₂` of `(x₁s, x₂s)`. -/
theorem exists_2d_swap_lt {w₁ w₂ x₁s x₂s z₁ z₂ : ℝ} (W u₁ u₂ : ℝ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hW : w₁ + w₂ ≤ W)
    (hx₁s : 0 ≤ x₁s) (hxs : x₁s + w₁ ≤ x₂s) (hx₂s : x₂s ≤ W - w₂)
    (hu₂ : 0 ≤ u₂) (hu : u₂ + w₂ ≤ u₁) (hu₁ : u₁ ≤ W - w₁)
    (hz : (z₁ - x₁s) ^ 2 + (z₂ - x₂s) ^ 2 < hyperplaneGap x₁s x₂s w₁ w₂ ^ 2) :
    ∃ v₁ v₂ : ℝ, 0 ≤ v₁ ∧ v₁ + w₁ ≤ v₂ ∧ v₂ ≤ W - w₂ ∧
      (z₁ - v₁) ^ 2 + (z₂ - v₂) ^ 2 < (z₁ - u₁) ^ 2 + (z₂ - u₂) ^ 2 := by
  rcases le_total w₂ w₁ with hle | hge
  · exact exists_2d_swap_lt_of_le W u₁ u₂ hw₁ hw₂ hW hle hx₁s hxs hu₂ hu hu₁ hz
  · have hgap_eq : hyperplaneGap (W - w₂ - x₂s) (W - w₁ - x₁s) w₂ w₁ =
        hyperplaneGap x₁s x₂s w₁ w₂ := by
      rw [hyperplaneGap_def, hyperplaneGap_def]; congr 2; ring
    have hz' : ((W - w₂ - z₂) - (W - w₂ - x₂s)) ^ 2 + ((W - w₁ - z₁) - (W - w₁ - x₁s)) ^ 2 <
        hyperplaneGap (W - w₂ - x₂s) (W - w₁ - x₁s) w₂ w₁ ^ 2 := by
      rw [hgap_eq]
      exact (by ring : ((W - w₂ - z₂) - (W - w₂ - x₂s)) ^ 2 +
        ((W - w₁ - z₁) - (W - w₁ - x₁s)) ^ 2 = (z₁ - x₁s) ^ 2 + (z₂ - x₂s) ^ 2).trans_lt hz
    obtain ⟨v₁', v₂', hv₁', hv', hv₂', hlt'⟩ :=
      exists_2d_swap_lt_of_le W (W - w₂ - u₂) (W - w₁ - u₁) hw₂ hw₁ (by linarith) hge
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hz'
    refine ⟨W - w₁ - v₂', W - w₂ - v₁', by linarith, by linarith, by linarith, ?_⟩
    exact (by ring : (z₁ - (W - w₁ - v₂')) ^ 2 + (z₂ - (W - w₂ - v₁')) ^ 2 =
        ((W - w₂ - z₂) - v₁') ^ 2 + ((W - w₁ - z₁) - v₂') ^ 2).trans_lt
      (hlt'.trans_eq (by ring))

/-- Update two coordinates `(idx₁, idx₂)` of a vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def updateTwo {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (idx₁ idx₂ : Fin d)
    (v₁ v₂ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Function.update (Function.update (WithLp.ofLp u) idx₁ v₁) idx₂ v₂)

theorem updateTwo_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (idx₁ idx₂ : Fin d) (v₁ v₂ : ℝ) :
    updateTwo u idx₁ idx₂ v₁ v₂ =
      WithLp.toLp 2 (Function.update (Function.update (WithLp.ofLp u) idx₁ v₁) idx₂ v₂) := by
  rfl

/-- Evaluating `updateTwo` at `idx₁` (when `idx₁ ≠ idx₂`) yields `v₁`. -/
@[simp] theorem updateTwo_apply_fst {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {idx₁ idx₂ : Fin d}
    (hne : idx₁ ≠ idx₂) (v₁ v₂ : ℝ) : updateTwo u idx₁ idx₂ v₁ v₂ idx₁ = v₁ := by
  simp [updateTwo, hne]

/-- Evaluating `updateTwo` at `idx₂` yields `v₂`. -/
@[simp] theorem updateTwo_apply_snd {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (idx₁ idx₂ : Fin d)
    (v₁ v₂ : ℝ) : updateTwo u idx₁ idx₂ v₁ v₂ idx₂ = v₂ := by simp [updateTwo]

/-- Evaluating `updateTwo` away from `idx₁` and `idx₂` returns `u k`. -/
@[simp] theorem updateTwo_apply_other {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {idx₁ idx₂ k : Fin d}
    (hk₁ : k ≠ idx₁) (hk₂ : k ≠ idx₂) (v₁ v₂ : ℝ) : updateTwo u idx₁ idx₂ v₁ v₂ k = u k := by
  simp [updateTwo, hk₁, hk₂]

/-- Module `y`-coordinate indices are always distinct from module `x`-coordinate indices. -/
theorem yModIdx_ne_xModIdx (fp : Floorplan) (a b : Fin fp.numModules) :
    yModIdx fp a ≠ xModIdx fp b := fun h ↦ by
  have hv : fp.numModules + fp.numIO + a.1 = b.1 := congrArg Fin.val h; have := b.isLt; omega

/-- Sum of two squared coordinate differences is bounded above by the squared Euclidean distance. -/
theorem two_coord_sq_le_dist_sq {d : ℕ} (z z_star : EuclideanSpace ℝ (Fin d))
    {idx₁ idx₂ : Fin d} (hne : idx₁ ≠ idx₂) :
    (z idx₁ - z_star idx₁) ^ 2 + (z idx₂ - z_star idx₂) ^ 2 ≤ dist z z_star ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ (z - z_star) k ^ 2) (Finset.mem_univ idx₁)
  have h2 := Finset.add_sum_erase (Finset.univ.erase idx₁) (fun k ↦ (z - z_star) k ^ 2)
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ idx₂⟩)
  have hnn : 0 ≤ ∑ k ∈ (Finset.univ.erase idx₁).erase idx₂, (z - z_star) k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [PiLp.sub_apply] at h1 h2 hnn ⊢; linarith

/-- Difference of squared distances after updating two distinct coordinates `idx₁` and `idx₂`. -/
theorem dist_sq_sub_dist_sq_updateTwo {d : ℕ} (z u : EuclideanSpace ℝ (Fin d))
    {idx₁ idx₂ : Fin d} (hne : idx₁ ≠ idx₂) (v₁ v₂ : ℝ) :
    dist z u ^ 2 - dist z (updateTwo u idx₁ idx₂ v₁ v₂) ^ 2 =
      ((z idx₁ - u idx₁) ^ 2 + (z idx₂ - u idx₂) ^ 2) -
        ((z idx₁ - v₁) ^ 2 + (z idx₂ - v₂) ^ 2) := by
  let v := updateTwo u idx₁ idx₂ v₁ v₂
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hu1 := Finset.add_sum_erase Finset.univ (fun k ↦ (z - u) k ^ 2) (Finset.mem_univ idx₁)
  have hu2 := Finset.add_sum_erase (Finset.univ.erase idx₁) (fun k ↦ (z - u) k ^ 2)
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ idx₂⟩)
  have hv1 := Finset.add_sum_erase Finset.univ (fun k ↦ (z - v) k ^ 2) (Finset.mem_univ idx₁)
  have hv2 := Finset.add_sum_erase (Finset.univ.erase idx₁) (fun k ↦ (z - v) k ^ 2)
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ idx₂⟩)
  have hrest : (∑ k ∈ (Finset.univ.erase idx₁).erase idx₂, (z - u) k ^ 2) =
      ∑ k ∈ (Finset.univ.erase idx₁).erase idx₂, (z - v) k ^ 2 := Finset.sum_congr rfl fun k hk ↦ by
    obtain ⟨hk₂, hk₁⟩ := Finset.mem_erase.mp hk
    simp only [PiLp.sub_apply, v, updateTwo_apply_other u (Finset.mem_erase.mp hk₁).1 hk₂]
  simp only [PiLp.sub_apply, v, updateTwo_apply_fst u hne, updateTwo_apply_snd]
    at hu1 hu2 hv1 hv2 hrest ⊢
  linarith

/-! ### 3. Opposite-Direction Exclusion & Improved Attraction Radius -/

private theorem not_mem_activeIndices_of_coord_swap {fp : Floorplan} {i j : Fin fp.numModules}
    {z_star z : CoordSpace fp.totalDim} {idx₁ idx₂ : Fin (2 * fp.totalDim)} (hidx : idx₁ ≠ idx₂)
    {k_act k_opp : RelPos} {W w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hs₁ : 0 ≤ z_star idx₁) (hs : z_star idx₁ + w₁ ≤ z_star idx₂) (hs₂ : z_star idx₂ ≤ W - w₂)
    (hgap : dist z z_star < hyperplaneGap (z_star idx₁) (z_star idx₂) w₁ w₂)
    (hu_bd : ∀ u ∈ pairConstraintPiece fp i j k_opp,
      0 ≤ u idx₂ ∧ u idx₂ + w₂ ≤ u idx₁ ∧ u idx₁ ≤ W - w₁ ∧
        ∀ v₁ v₂, 0 ≤ v₁ → v₁ + w₁ ≤ v₂ → v₂ ≤ W - w₂ →
          updateTwo u idx₁ idx₂ v₁ v₂ ∈ pairConstraintPiece fp i j k_act) :
    k_opp ∉ activeIndices fp i j z := by
  intro hk
  obtain ⟨u, hu_piece, hu_set⟩ := mem_activeIndices_iff.mp hk
  rw [mem_metricProjSet_iff] at hu_piece hu_set
  obtain ⟨hu₂, hu, hu₁, hmk⟩ := hu_bd u hu_piece.1
  have h2d := (two_coord_sq_le_dist_sq z z_star hidx).trans_lt
    (pow_lt_pow_left₀ hgap dist_nonneg (by norm_num))
  obtain ⟨v₁, v₂, hv₁, hv, hv₂, hlt⟩ := exists_2d_swap_lt W (u idx₁) (u idx₂) hw₁ hw₂
    (by linarith) hs₁ hs hs₂ hu₂ hu hu₁ h2d
  have hv_set : updateTwo u idx₁ idx₂ v₁ v₂ ∈ pairConstraintSet fp i j :=
    mem_pairConstraintSet_iff.mpr ⟨k_act, hmk v₁ v₂ hv₁ hv hv₂⟩
  have hsub := dist_sq_sub_dist_sq_updateTwo z u hidx v₁ v₂
  have hsq_lt : dist z (updateTwo u idx₁ idx₂ v₁ v₂) ^ 2 < dist z u ^ 2 :=
    sub_pos.mp (hsub.symm ▸ sub_pos.mpr hlt)
  exact (abs_lt_of_sq_lt_sq' hsq_lt dist_nonneg).2.not_ge
    (hu_set.2 ▸ infDist_le_dist_of_mem hv_set)

/-- If `z_star ∈ C_{i,j,L}` and `dist z z_star < g_x`, then `.R` cannot be active at `z`. -/
theorem not_mem_activeIndices_R_of_L {fp : Floorplan} {i j : Fin fp.numModules}
    (hfp : fp.IsPositive) (hij : i ≠ j) {z_star z : CoordSpace fp.totalDim}
    (hz_L : z_star ∈ pairConstraintPiece fp i j .L)
    (hgap : dist z z_star <
      hyperplaneGap (xMod fp z_star i) (xMod fp z_star j) (fp.width i) (fp.width j)) :
    .R ∉ activeIndices fp i j z := by
  obtain ⟨-, -, hw_pos, -⟩ := fp.isPositive_iff.mp hfp
  obtain ⟨hno_s, hb_s⟩ := mem_pairConstraintPiece_iff.mp hz_L
  obtain ⟨hxi_s, -, hxj_s, -⟩ := mem_pairBoundarySet_iff.mp hb_s
  simp only [mem_nonOverlapRelSet_iff] at hno_s; rw [mem_boundaryXSet_iff] at hxi_s hxj_s
  have hidx : xModIdx fp i ≠ xModIdx fp j :=
    fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin (2 * fp.totalDim) → ℕ) h))
  refine not_mem_activeIndices_of_coord_swap hidx (k_act := .L) (W := fp.dieWidth)
    (hw_pos i) (hw_pos j) hxi_s.1 hno_s hxj_s.2 hgap fun u hu ↦ ?_
  obtain ⟨hno_u, hb_u⟩ := mem_pairConstraintPiece_iff.mp hu
  obtain ⟨hxi_u, hyi_u, hxj_u, hyj_u⟩ := mem_pairBoundarySet_iff.mp hb_u
  simp only [mem_nonOverlapRelSet_iff] at hno_u; rw [mem_boundaryXSet_iff] at hxi_u hxj_u
  refine ⟨hxj_u.1, hno_u, hxi_u.2, fun v₁ v₂ hv₁ hv hv₂ ↦ ?_⟩
  have hwi := hw_pos i; have hwj := hw_pos j
  rw [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
    mem_boundaryXSet_iff, mem_boundaryXSet_iff]
  have hx1 : xMod fp (updateTwo u (xModIdx fp i) (xModIdx fp j) v₁ v₂) i = v₁ :=
    updateTwo_apply_fst u hidx v₁ v₂
  have hx2 : xMod fp (updateTwo u (xModIdx fp i) (xModIdx fp j) v₁ v₂) j = v₂ :=
    updateTwo_apply_snd u (xModIdx fp i) (xModIdx fp j) v₁ v₂
  have hy1 : yMod fp (updateTwo u (xModIdx fp i) (xModIdx fp j) v₁ v₂) i = yMod fp u i :=
    updateTwo_apply_other u (yModIdx_ne_xModIdx fp i i) (yModIdx_ne_xModIdx fp i j) v₁ v₂
  have hy2 : yMod fp (updateTwo u (xModIdx fp i) (xModIdx fp j) v₁ v₂) j = yMod fp u j :=
    updateTwo_apply_other u (yModIdx_ne_xModIdx fp j i) (yModIdx_ne_xModIdx fp j j) v₁ v₂
  have hy1_mem : updateTwo u (xModIdx fp i) (xModIdx fp j) v₁ v₂ ∈ boundaryYSet fp i := by
    rw [mem_boundaryYSet_iff, hy1]; exact mem_boundaryYSet_iff.mp hyi_u
  have hy2_mem : updateTwo u (xModIdx fp i) (xModIdx fp j) v₁ v₂ ∈ boundaryYSet fp j := by
    rw [mem_boundaryYSet_iff, hy2]; exact mem_boundaryYSet_iff.mp hyj_u
  rw [hx1, hx2]
  exact ⟨hv, ⟨hv₁, by linarith⟩, hy1_mem, ⟨by linarith, hv₂⟩, hy2_mem⟩

/-- If `z_star ∈ C_{i,j,B}` and `dist z z_star < g_y`, then `.A` cannot be active at `z`. -/
theorem not_mem_activeIndices_A_of_B {fp : Floorplan} {i j : Fin fp.numModules}
    (hfp : fp.IsPositive) (hij : i ≠ j) {z_star z : CoordSpace fp.totalDim}
    (hz_B : z_star ∈ pairConstraintPiece fp i j .B)
    (hgap : dist z z_star <
      hyperplaneGap (yMod fp z_star i) (yMod fp z_star j) (fp.height i) (fp.height j)) :
    .A ∉ activeIndices fp i j z := by
  obtain ⟨-, -, -, hh_pos⟩ := fp.isPositive_iff.mp hfp
  obtain ⟨hno_s, hb_s⟩ := mem_pairConstraintPiece_iff.mp hz_B
  obtain ⟨-, hyi_s, -, hyj_s⟩ := mem_pairBoundarySet_iff.mp hb_s
  simp only [mem_nonOverlapRelSet_iff] at hno_s; rw [mem_boundaryYSet_iff] at hyi_s hyj_s
  have hidx : yModIdx fp i ≠ yModIdx fp j :=
    fun h ↦ hij (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
  refine not_mem_activeIndices_of_coord_swap hidx (k_act := .B) (W := fp.dieHeight)
    (hh_pos i) (hh_pos j) hyi_s.1 hno_s hyj_s.2 hgap fun u hu ↦ ?_
  obtain ⟨hno_u, hb_u⟩ := mem_pairConstraintPiece_iff.mp hu
  obtain ⟨hxi_u, hyi_u, hxj_u, hyj_u⟩ := mem_pairBoundarySet_iff.mp hb_u
  simp only [mem_nonOverlapRelSet_iff] at hno_u; rw [mem_boundaryYSet_iff] at hyi_u hyj_u
  refine ⟨hyj_u.1, hno_u, hyi_u.2, fun v₁ v₂ hv₁ hv hv₂ ↦ ?_⟩
  have hhi := hh_pos i; have hhj := hh_pos j
  rw [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
    mem_boundaryYSet_iff, mem_boundaryYSet_iff]
  have hy1 : yMod fp (updateTwo u (yModIdx fp i) (yModIdx fp j) v₁ v₂) i = v₁ :=
    updateTwo_apply_fst u hidx v₁ v₂
  have hy2 : yMod fp (updateTwo u (yModIdx fp i) (yModIdx fp j) v₁ v₂) j = v₂ :=
    updateTwo_apply_snd u (yModIdx fp i) (yModIdx fp j) v₁ v₂
  have hx1 : xMod fp (updateTwo u (yModIdx fp i) (yModIdx fp j) v₁ v₂) i = xMod fp u i :=
    updateTwo_apply_other u (yModIdx_ne_xModIdx fp i i).symm
      (yModIdx_ne_xModIdx fp j i).symm v₁ v₂
  have hx2 : xMod fp (updateTwo u (yModIdx fp i) (yModIdx fp j) v₁ v₂) j = xMod fp u j :=
    updateTwo_apply_other u (yModIdx_ne_xModIdx fp i j).symm
      (yModIdx_ne_xModIdx fp j j).symm v₁ v₂
  have hx1_mem : updateTwo u (yModIdx fp i) (yModIdx fp j) v₁ v₂ ∈ boundaryXSet fp i := by
    rw [mem_boundaryXSet_iff, hx1]; exact mem_boundaryXSet_iff.mp hxi_u
  have hx2_mem : updateTwo u (yModIdx fp i) (yModIdx fp j) v₁ v₂ ∈ boundaryXSet fp j := by
    rw [mem_boundaryXSet_iff, hx2]; exact mem_boundaryXSet_iff.mp hxj_u
  rw [hy1, hy2]
  exact ⟨hv, hx1_mem, ⟨hv₁, by linarith⟩, hx2_mem, ⟨by linarith, hv₂⟩⟩

/-- Active-index inclusion on `ball z_star (k2AttractionRadius fp i j z_star)` when
`|K_{i,j}(z_star)| = 2`. -/
theorem activeIndices_subset_of_mem_ball_k2 {fp : Floorplan} {i j : Fin fp.numModules} {lam : ℝ}
    (hfp : fp.IsPositive) (hij : i ≠ j) (hlam : lam ≠ 0) {z_star z : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ setValuedFixedPoints (relaxedProjSet (pairConstraintSet fp i j) lam))
    (hcard : (activeIndices fp i j z_star).card = 2)
    (hz : z ∈ ball z_star (k2AttractionRadius fp i j z_star)) :
    activeIndices fp i j z ⊆ activeIndices fp i j z_star := by
  have hz_mem := (mem_setValuedFixedPoints_relaxedProjSet_iff hlam).mp hz_star
  obtain ⟨hLR, hBA⟩ := activeIndices_card_two_split hfp hz_mem hcard
  rw [mem_ball, k2AttractionRadius_def, lt_min_iff] at hz; obtain ⟨hgap_x, hgap_y⟩ := hz
  intro k hk; cases k with
  | L =>
    rcases hLR with hL | hR
    · exact hL
    · have hk_R' : .R ∈ activeIndices fp j i z := by
        rw [mem_activeIndices_iff, ← pairConstraintPiece_swap_L, pairConstraintSet_comm]
        exact mem_activeIndices_iff.mp hk
      rw [← hyperplaneGap_swap] at hgap_x
      exact False.elim (not_mem_activeIndices_R_of_L hfp hij.symm (pairConstraintPiece_swap_L fp i j
        ▸ (mem_activeIndices_of_mem_pairConstraintSet_iff hz_mem).mp hR) hgap_x hk_R')
  | R =>
    rcases hLR with hL | hR
    · exact False.elim (not_mem_activeIndices_R_of_L hfp hij
        ((mem_activeIndices_of_mem_pairConstraintSet_iff hz_mem).mp hL) hgap_x hk)
    · exact hR
  | B =>
    rcases hBA with hB | hA
    · exact hB
    · have hk_A' : .A ∈ activeIndices fp j i z := by
        rw [mem_activeIndices_iff, ← pairConstraintPiece_swap_B, pairConstraintSet_comm]
        exact mem_activeIndices_iff.mp hk
      rw [← hyperplaneGap_swap] at hgap_y
      exact False.elim (not_mem_activeIndices_A_of_B hfp hij.symm (pairConstraintPiece_swap_B fp i j
        ▸ (mem_activeIndices_of_mem_pairConstraintSet_iff hz_mem).mp hA) hgap_y hk_A')
  | A =>
    rcases hBA with hB | hA
    · exact False.elim (not_mem_activeIndices_A_of_B hfp hij
        ((mem_activeIndices_of_mem_pairConstraintSet_iff hz_mem).mp hB) hgap_y hk)
    · exact hA

/-- Improved piecewise local attraction radius switching between `k1AttractionRadius`
(`|K_{i,j}(z_star)| = 1`) and `k2AttractionRadius` (`|K_{i,j}(z_star)| = 2`). -/
noncomputable def improvedAttractionRadius (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : ℝ :=
  if (activeIndices fp i j z_star).card = 1 then k1AttractionRadius fp i j z_star
  else k2AttractionRadius fp i j z_star

theorem improvedAttractionRadius_def (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : improvedAttractionRadius fp i j z_star =
      if (activeIndices fp i j z_star).card = 1 then k1AttractionRadius fp i j z_star
      else k2AttractionRadius fp i j z_star := by rfl

/-- Positivity of `improvedAttractionRadius` at any fixed point of `relaxedProjSet` (`lam ≠ 0`) for
distinct modules in a positive floorplan. -/
theorem improvedAttractionRadius_pos {fp : Floorplan} {i j : Fin fp.numModules} {lam : ℝ}
    (hfp : fp.IsPositive) (hij : i ≠ j) (hlam : lam ≠ 0) {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ setValuedFixedPoints (relaxedProjSet (pairConstraintSet fp i j) lam)) :
    0 < improvedAttractionRadius fp i j z_star := by
  rw [improvedAttractionRadius_def]; split_ifs with h
  · exact k1AttractionRadius_pos hfp hij hlam hz_star
  · rcases card_activeIndices_eq_one_or_two hfp hlam hz_star with h1 | h2
    · exact absurd h1 h
    · exact k2AttractionRadius_pos hfp hlam hz_star h2

/-- Active-index inclusion on `ball z_star (improvedAttractionRadius fp i j z_star)`. -/
theorem activeIndices_subset_of_mem_ball_improved {fp : Floorplan} {i j : Fin fp.numModules}
    {lam : ℝ} (hfp : fp.IsPositive) (hij : i ≠ j) (hlam : lam ≠ 0)
    {z_star z : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ setValuedFixedPoints (relaxedProjSet (pairConstraintSet fp i j) lam))
    (hz : z ∈ ball z_star (improvedAttractionRadius fp i j z_star)) :
    activeIndices fp i j z ⊆ activeIndices fp i j z_star := by
  rw [improvedAttractionRadius_def] at hz; split_ifs at hz with h
  · exact (activeIndices_eq_of_mem_ball_k1 hlam hz_star h hz).subset
  · rcases card_activeIndices_eq_one_or_two hfp hlam hz_star with h1 | h2
    · exact absurd h1 h
    · exact activeIndices_subset_of_mem_ball_k2 hfp hij hlam hz_star h2 hz

end
end Papers.arxiv_2406_03165
