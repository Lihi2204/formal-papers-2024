module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Fraser, "On variants of the
   Furstenberg set problem", arXiv:2409.03678v1, https://arxiv.org/abs/2409.03678v1, DOI:
   https://doi.org/10.1090/proc/17521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03678.PackingGrid

/-!
# One-Step Option (B) Construction (`arXiv:2409.03678v1`, Section 5)

Formalizes the single-stage Option (B) rational-grid mark branching along each line from
Section 5 of Jonathan M. Fraser, *On variants of the Furstenberg set problem*
(`arXiv:2409.03678v1`).

## Main declarations

- `Papers.arxiv_2409_03678.optionBRadius`, `optionBRatDen`, `optionBRatDen_ge_one`,
  `optionBMarksForPoint`, `optionBMarks`, `optionBMarksForPoint_subset_optionBMarks`: Option (B)
  rational-grid mark branching along a line.
- `Papers.arxiv_2409_03678.optionBMarksForPoint_spec`,
  `Papers.arxiv_2409_03678.optionBMarks_spec`,
  `Papers.arxiv_2409_03678.optionBMarks_covering_le`: cardinality, `(12 * η')`-separation,
  shared-denominator rational coordinate, and intermediate-scale covering bounds.

## Source correspondence

- `main.tex`: Section 5, Option (B) one-step construction in the
  proof of Theorem 1.4.

## Formalization notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

/-- Option (B) scale radius `rB = η' ^ (1 - s_eff) * η`. -/
def optionBRadius (s_eff η η' : ℝ) : ℝ :=
  η' ^ (1 - s_eff) * η

/-- Definitional unfolding of `optionBRadius`. -/
theorem optionBRadius_eq (s_eff η η' : ℝ) :
    optionBRadius s_eff η η' = η' ^ (1 - s_eff) * η := by
  unfold optionBRadius; rfl

/-- Shared integer denominator `Q' = ⌈1 / η'⌉₊ + 1` used for Option (B) rational marks. -/
def optionBRatDen (η' : ℝ) : ℕ :=
  ⌈1 / η'⌉₊ + 1

/-- `optionBRatDen η'` is at least `1`. -/
theorem optionBRatDen_ge_one (η' : ℝ) : 1 ≤ optionBRatDen η' := by
  dsimp [optionBRatDen]; omega

private def optionBStepK (η' : ℝ) : ℕ :=
  ⌈13 * η' * (optionBRatDen η' : ℝ)⌉₊

private def optionBBaseInt {d : ℕ} (s_eff η η' : ℝ) (L' : AffineGrassmannian d 1)
    (y : EuclideanSpace ℝ (Fin d)) : ℤ :=
  let τ : ℝ := ⟪y - L'.basePoint, lineUnitDir L'⟫_ℝ
  ⌊(τ - optionBRadius s_eff η η' / 4) * (optionBRatDen η' : ℝ)⌋

private def optionBCount (s_eff η η' : ℝ) : ℕ :=
  let Q' : ℝ := (optionBRatDen η' : ℝ)
  let h : ℝ := (optionBStepK η' : ℝ) / Q'
  ⌊(optionBRadius s_eff η η' / 2) / h⌋₊ + 1

/-- Finset of Option (B) rational-grid child marks generated on `L'` around `y`. -/
def optionBMarksForPoint {d : ℕ} (s_eff η η' : ℝ)
    (L' : AffineGrassmannian d 1) (y : EuclideanSpace ℝ (Fin d)) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  let Q' : ℝ := (optionBRatDen η' : ℝ)
  let m₀ : ℤ := optionBBaseInt s_eff η η' L' y
  let stepK : ℤ := (optionBStepK η' : ℤ)
  exact (Finset.range (optionBCount s_eff η η')).image fun j : ℕ ↦
    lineParam L'.basePoint (lineUnitDir L') (((m₀ + (j : ℤ) * stepK : ℤ) : ℝ) / Q')

/-- Union of Option (B) child marks along `L'` across all parent marks `y ∈ M'`. -/
def optionBMarks {d : ℕ} (s_eff η η' : ℝ)
    (L' : AffineGrassmannian d 1) (M' : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact M'.biUnion (optionBMarksForPoint s_eff η η' L')

/-- Membership inclusion for `optionBMarksForPoint` inside `optionBMarks`. -/
theorem optionBMarksForPoint_subset_optionBMarks {d : ℕ} (s_eff η η' : ℝ)
    (L' : AffineGrassmannian d 1) {M' : Finset (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ M') :
    optionBMarksForPoint s_eff η η' L' y ⊆ optionBMarks s_eff η η' L' M' := by
  classical
  dsimp [optionBMarks]
  exact Finset.subset_biUnion_of_mem (optionBMarksForPoint s_eff η η' L') hy

/-- Quantitative specification for `optionBMarksForPoint`: line containment, neighborhood bounds,
rational coordinate representation with denominator `Q'`, `(12 * η')`-separation, cardinality
bounds, and intermediate-scale covering bounds. -/
theorem optionBMarksForPoint_spec {d : ℕ} {s_eff η η' : ℝ}
    (hs0 : 0 < s_eff) (hs1 : s_eff ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hη'0 : 0 < η') (hη'_small : 128 * η' ^ s_eff ≤ η)
    {L' : AffineGrassmannian d 1} {y : EuclideanSpace ℝ (Fin d)}
    (hyL' : y ∈ L') (hynorm : ‖y‖ ≤ 2 - 2 * η) :
    let rB : ℝ := optionBRadius s_eff η η'
    let Q' : ℕ := optionBRatDen η'
    let B := optionBMarksForPoint s_eff η η' L' y
    1 ≤ Q' ∧
      B.Nonempty ∧
      (∀ z ∈ B, z ∈ L') ∧
      (∀ z ∈ B, dist z y ≤ (33 / 128) * rB ∧ (33 / 128) * rB ≤ rB / 3 ∧ rB / 3 ≤ η / 3) ∧
      (∀ z ∈ B, ‖z‖ ≤ 2 - 2 * η') ∧
      (∀ z ∈ B, ∃ mInt : ℤ, |mInt| ≤ 2 * (Q' : ℤ) ∧
        ⟪z - L'.basePoint, lineUnitDir L'⟫_ℝ = (mInt : ℝ) / (Q' : ℝ)) ∧
      Metric.IsSeparated (Real.toNNReal (12 * η') : ℝ≥0∞) (B : Set (EuclideanSpace ℝ (Fin d))) ∧
      (1 / 32) * η' ^ (-s_eff) * η ≤ (B.card : ℝ) ∧
      (B.card : ℝ) ≤ (1 / 16) * η' ^ (-s_eff) * η ∧
      (∀ {δ : ℝ}, 0 < δ →
        Metric.coveringNumber (Real.toNNReal (δ / 2)) (B : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ ∧
          ((Metric.coveringNumber (Real.toNNReal (δ / 2))
              (B : Set (EuclideanSpace ℝ (Fin d)))).toNat : ℝ) ≤
            4 * max (rB / δ) 1) := by
  classical
  intro rB Q' B
  have hη'1 : η' ≤ 1 := by
    have h1 : η' ^ s_eff ≤ 1 / 128 := by linarith
    by_contra! hgt
    have hpow := Real.one_le_rpow hgt.le hs0.le
    linarith
  have h128η' : 128 * η' ≤ rB := by
    have hmul : 128 * (η' ^ (1 - s_eff) * η' ^ s_eff) ≤ η' ^ (1 - s_eff) * η := by
      have hmul' := mul_le_mul_of_nonneg_left hη'_small (Real.rpow_nonneg hη'0.le (1 - s_eff))
      linarith
    have hpow : η' ^ (1 - s_eff) * η' ^ s_eff = η' := by
      rw [← Real.rpow_add hη'0, sub_add_cancel, Real.rpow_one]
    rwa [hpow] at hmul
  have hrB_le_η : rB ≤ η := by
    have hpow : η' ^ (1 - s_eff) ≤ 1 := Real.rpow_le_one hη'0.le hη'1 (sub_nonneg.mpr hs1)
    simpa [rB, optionBRadius_eq] using mul_le_of_le_one_left hη0.le hpow
  have hrB_pos : 0 < rB := mul_pos (Real.rpow_pos_of_pos hη'0 _) hη0
  have h128η'_le_η : 128 * η' ≤ η := h128η'.trans hrB_le_η
  have hQ'_ge1 : 1 ≤ Q' := optionBRatDen_ge_one η'
  have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := Nat.cast_pos.mpr hQ'_ge1
  have hinvQ'_lt : 1 / (Q' : ℝ) < η' := by
    have hceil : 1 / η' < (Q' : ℝ) := by
      have h1 : 1 / η' ≤ (⌈1 / η'⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [Q', optionBRatDen]; push_cast; linarith
    exact (one_div_lt hη'0 hQ'_pos).mp hceil
  let stepK : ℕ := optionBStepK η'
  let h : ℝ := (stepK : ℝ) / (Q' : ℝ)
  have h_ge : 13 * η' ≤ h := by
    have h1 : 13 * η' * (Q' : ℝ) ≤ (stepK : ℝ) := Nat.le_ceil _
    exact (le_div_iff₀ hQ'_pos).mpr h1
  have h_lt : h < 14 * η' := by
    have h1 : (stepK : ℝ) < 13 * η' * (Q' : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : h < 13 * η' + 1 / (Q' : ℝ) := by
      dsimp [h]; rw [div_lt_iff₀ hQ'_pos]; linarith [mul_assoc (13 * η') (Q' : ℝ) (1 / (Q' : ℝ)),
        mul_one_div_cancel hQ'_pos.ne']
    linarith
  have hh_pos : 0 < h := by linarith
  let τ : ℝ := ⟪y - L'.basePoint, lineUnitDir L'⟫_ℝ
  have hy_param : lineParam L'.basePoint (lineUnitDir L') τ = y := by
    rw [lineParam_def, add_comm]
    exact ((mem_line_iff_exists_smul_lineUnitDir L').mp hyL').symm
  let m₀ : ℤ := optionBBaseInt s_eff η η' L' y
  let τ₀ : ℝ := (m₀ : ℝ) / (Q' : ℝ)
  have hτ₀_le : τ₀ ≤ τ - rB / 4 := by
    have h1 : (m₀ : ℝ) ≤ (τ - rB / 4) * (Q' : ℝ) := Int.floor_le _
    exact (div_le_iff₀ hQ'_pos).mpr h1
  have hτ₀_gt : τ - rB / 4 - 1 / (Q' : ℝ) < τ₀ := by
    have h1 : (τ - rB / 4) * (Q' : ℝ) - 1 < (m₀ : ℝ) := Int.sub_one_lt_floor _
    have hmul : (τ - rB / 4 - 1 / (Q' : ℝ)) * (Q' : ℝ) = (τ - rB / 4) * (Q' : ℝ) - 1 := by
      rw [sub_mul, one_div_mul_cancel hQ'_pos.ne']
    dsimp [τ₀]; rw [lt_div_iff₀ hQ'_pos]; linarith
  let N : ℕ := optionBCount s_eff η η'
  let coord : ℕ → ℝ := fun j ↦ ((m₀ + (j : ℤ) * (stepK : ℤ) : ℤ) : ℝ) / (Q' : ℝ)
  have hcoord_eq : ∀ j : ℕ, coord j = τ₀ + (j : ℝ) * h := fun j ↦ by
    dsimp [coord, τ₀, h]; push_cast; ring
  have hcoord_inj : Function.Injective (fun j : ℕ ↦
      lineParam L'.basePoint (lineUnitDir L') (coord j)) := by
    intro j₁ j₂ heq
    have hτeq : coord j₁ = coord j₂ := (isometry_lineParam (norm_lineUnitDir L')).injective heq
    rw [hcoord_eq j₁, hcoord_eq j₂] at hτeq
    have hj_eq : (j₁ : ℝ) = (j₂ : ℝ) := mul_right_cancel₀ hh_pos.ne' (by linarith)
    exact_mod_cast hj_eq
  have hB_mem : ∀ z ∈ B, ∃ j ∈ Finset.range N,
      lineParam L'.basePoint (lineUnitDir L') (coord j) = z := fun z hz ↦ by
    dsimp [B, optionBMarksForPoint] at hz
    rwa [Finset.mem_image] at hz
  have hcoord_diff : ∀ j < N, |coord j - τ| ≤ (33 / 128) * rB := by
    intro j hj
    have hj_le : (j : ℝ) ≤ ⌊(rB / 2) / h⌋₊ := by
      exact_mod_cast Nat.lt_succ_iff.mp hj
    have hjh_le : (j : ℝ) * h ≤ rB / 2 := by
      calc (j : ℝ) * h ≤ (⌊(rB / 2) / h⌋₊ : ℝ) * h :=
            mul_le_mul_of_nonneg_right hj_le hh_pos.le
        _ ≤ ((rB / 2) / h) * h :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh_pos.le
        _ = rB / 2 := div_mul_cancel₀ _ hh_pos.ne'
    have hlow : τ - (33 / 128) * rB ≤ coord j := by
      rw [hcoord_eq j]
      have hj0 : 0 ≤ (j : ℝ) * h := by positivity
      linarith
    have hhigh : coord j ≤ τ + (33 / 128) * rB := by
      rw [hcoord_eq j]
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrB_chain : (33 / 128 : ℝ) * rB ≤ rB / 3 ∧ rB / 3 ≤ η / 3 :=
    ⟨by linarith, by linarith⟩
  have hB_card : (B.card : ℝ) = (N : ℝ) := by
    have hc : B.card = (Finset.range N).card := by
      dsimp [B, optionBMarksForPoint]
      exact Finset.card_image_of_injOn (fun j₁ _ j₂ _ heq ↦ hcoord_inj heq)
    rw [hc, Finset.card_range]
  have hdiv_eq : rB / η' = η' ^ (-s_eff) * η := by
    rw [show rB = η' ^ (1 - s_eff) * η from optionBRadius_eq ..]
    rw [mul_div_right_comm, ← Real.rpow_sub_one hη'0.ne']
    congr 2; ring
  refine ⟨hQ'_ge1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [B, optionBMarksForPoint]
    exact ⟨_, Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (by dsimp [optionBCount]; exact Nat.succ_pos _), rfl⟩⟩
  · intro z hz
    rcases hB_mem z hz with ⟨j, _, rfl⟩
    exact lineParam_mem L'.basePoint_mem (lineUnitDir_mem L') _
  · intro z hz
    rcases hB_mem z hz with ⟨j, hj, rfl⟩
    have hd : dist (lineParam L'.basePoint (lineUnitDir L') (coord j)) y = |coord j - τ| := by
      rw [← hy_param, (isometry_lineParam (norm_lineUnitDir L')).dist_eq, Real.dist_eq]
    rw [hd]
    exact ⟨hcoord_diff j (Finset.mem_range.mp hj), hrB_chain.1, hrB_chain.2⟩
  · intro z hz
    rcases hB_mem z hz with ⟨j, hj, rfl⟩
    have hd : dist (lineParam L'.basePoint (lineUnitDir L') (coord j)) y ≤ η / 3 := by
      rw [← hy_param, (isometry_lineParam (norm_lineUnitDir L')).dist_eq, Real.dist_eq]
      exact (hcoord_diff j (Finset.mem_range.mp hj)).trans (hrB_chain.1.trans hrB_chain.2)
    calc ‖lineParam L'.basePoint (lineUnitDir L') (coord j)‖
      _ = ‖y + (lineParam L'.basePoint (lineUnitDir L') (coord j) - y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖y‖ + ‖lineParam L'.basePoint (lineUnitDir L') (coord j) - y‖ := norm_add_le _ _
      _ = ‖y‖ + dist (lineParam L'.basePoint (lineUnitDir L') (coord j)) y := by rw [dist_eq_norm]
      _ ≤ (2 - 2 * η) + η / 3 := add_le_add hynorm hd
      _ ≤ 2 - 2 * η' := by linarith
  · intro z hz
    rcases hB_mem z hz with ⟨j, hj, rfl⟩
    let mInt : ℤ := m₀ + (j : ℤ) * (stepK : ℤ)
    have hτ_bd : |τ| ≤ 2 - 2 * η :=
      (abs_inner_lineUnitDir_le_norm hyL').trans hynorm
    have hcj_le : |coord j| ≤ 2 := by
      have hc_tri : |coord j| ≤ |τ| + |coord j - τ| := by
        simpa [sub_add_cancel] using abs_add_le τ (coord j - τ)
      have hc_diff := (hcoord_diff j (Finset.mem_range.mp hj)).trans
        (hrB_chain.1.trans hrB_chain.2)
      linarith
    have hm_real : |(mInt : ℝ)| ≤ 2 * (Q' : ℝ) := by
      have h1 : |(mInt : ℝ)| / (Q' : ℝ) ≤ 2 := by
        simpa [coord, mInt, abs_div, abs_of_pos hQ'_pos] using hcj_le
      exact (div_le_iff₀ hQ'_pos).mp h1
    have hm_int : |mInt| ≤ 2 * (Q' : ℤ) := by exact_mod_cast hm_real
    have hinner : ⟪lineParam L'.basePoint (lineUnitDir L') (coord j) - L'.basePoint,
        lineUnitDir L'⟫_ℝ = (mInt : ℝ) / (Q' : ℝ) := by
      rw [lineParam_def, add_sub_cancel_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_lineUnitDir, one_pow, mul_one]
    exact ⟨mInt, hm_int, hinner⟩
  · intro z₁ hz₁ z₂ hz₂ hne
    rcases hB_mem z₁ (Finset.mem_coe.mp hz₁) with ⟨j₁, _, rfl⟩
    rcases hB_mem z₂ (Finset.mem_coe.mp hz₂) with ⟨j₂, _, rfl⟩
    have hj_ne : j₁ ≠ j₂ := fun h' ↦ hne (congrArg (fun j ↦
      lineParam L'.basePoint (lineUnitDir L') (coord j)) h')
    have hdiff_ge1 : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have h1 : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have h1 : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hdist_eq : dist (lineParam L'.basePoint (lineUnitDir L') (coord j₁))
        (lineParam L'.basePoint (lineUnitDir L') (coord j₂)) = |(j₁ : ℝ) - (j₂ : ℝ)| * h := by
      rw [(isometry_lineParam (norm_lineUnitDir L')).dist_eq, Real.dist_eq,
        hcoord_eq j₁, hcoord_eq j₂,
        show (τ₀ + (j₁ : ℝ) * h) - (τ₀ + (j₂ : ℝ) * h) = ((j₁ : ℝ) - (j₂ : ℝ)) * h by ring,
        abs_mul, abs_of_pos hh_pos]
    have hgt : 12 * η' < dist (lineParam L'.basePoint (lineUnitDir L') (coord j₁))
        (lineParam L'.basePoint (lineUnitDir L') (coord j₂)) := by
      rw [hdist_eq]
      have h13 : 13 * η' ≤ |(j₁ : ℝ) - (j₂ : ℝ)| * h :=
        calc 13 * η' ≤ h := h_ge
          _ = 1 * h := (one_mul h).symm
          _ ≤ |(j₁ : ℝ) - (j₂ : ℝ)| * h := mul_le_mul_of_nonneg_right hdiff_ge1 hh_pos.le
      linarith
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hgt)).mpr hgt
  · rw [hB_card, mul_assoc, ← hdiv_eq]
    have h1 : (rB / 2) / (14 * η') ≤ (rB / 2) / h :=
      div_le_div_of_nonneg_left (by positivity) hh_pos h_lt.le
    have h2 : (rB / 2) / h < (N : ℝ) := by
      dsimp [N, optionBCount]; push_cast; exact Nat.lt_floor_add_one _
    calc (1 / 32 : ℝ) * (rB / η') ≤ (1 / 28 : ℝ) * (rB / η') := by
          gcongr; norm_num
      _ = (rB / 2) / (14 * η') := by ring
      _ ≤ (N : ℝ) := h1.trans h2.le
  · rw [hB_card, mul_assoc, ← hdiv_eq]
    have h1 : (N : ℝ) ≤ (rB / 2) / h + 1 := by
      change ((⌊(rB / 2) / h⌋₊ + 1 : ℕ) : ℝ) ≤ _
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ (rB / 2) / h)]
    have h2 : (rB / 2) / h ≤ (rB / 2) / (13 * η') :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h_ge
    have h3 : (1 : ℝ) ≤ (1 / 128 : ℝ) * (rB / η') := by
      have : 128 ≤ rB / η' := (le_div_iff₀ hη'0).mpr (by linarith)
      linarith
    calc (N : ℝ) ≤ (rB / 2) / (13 * η') + 1 := by linarith
      _ = (1 / 26 : ℝ) * (rB / η') + 1 := by ring
      _ ≤ (1 / 26 : ℝ) * (rB / η') + (1 / 128 : ℝ) * (rB / η') := by linarith
      _ ≤ (1 / 16 : ℝ) * (rB / η') := by linarith [div_nonneg hrB_pos.le hη'0.le]
  · intro δ hδ_pos
    have hcov_one_le : (1 : ℝ) ≤ 4 * max (rB / δ) 1 := by
      have h1 : (1 : ℝ) ≤ max (rB / δ) 1 := le_max_right _ _
      linarith
    let c₀ : ℝ := τ₀ + rB / 4
    let ψB : ℝ → EuclideanSpace ℝ (Fin d) := lineParam L'.basePoint (lineUnitDir L')
    have hψB_iso : Isometry ψB := isometry_lineParam (norm_lineUnitDir L')
    have hB_sub_img : (B : Set (EuclideanSpace ℝ (Fin d))) ⊆
        ψB '' Metric.closedBall c₀ (rB / 4) := by
      intro z hz
      rw [Finset.mem_coe] at hz
      rcases hB_mem z hz with ⟨j, hj, rfl⟩
      have hj_le : (j : ℝ) ≤ ⌊(rB / 2) / h⌋₊ := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjh_le : (j : ℝ) * h ≤ rB / 2 := calc
        (j : ℝ) * h ≤ (⌊(rB / 2) / h⌋₊ : ℝ) * h := mul_le_mul_of_nonneg_right hj_le hh_pos.le
        _ ≤ ((rB / 2) / h) * h :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh_pos.le
        _ = rB / 2 := div_mul_cancel₀ _ hh_pos.ne'
      refine ⟨coord j, Metric.mem_closedBall.mpr ?_, rfl⟩
      rw [Real.dist_eq, abs_le, hcoord_eq j]
      have hj0 : 0 ≤ (j : ℝ) * h := by positivity
      dsimp [c₀]; constructor <;> linarith
    rcases le_or_gt rB δ with hrB_le | hδ_lt
    · have hed : Metric.ediam (B : Set (EuclideanSpace ℝ (Fin d))) ≤ Real.toNNReal (δ / 2) := by
        refine Metric.ediam_le fun z₁ hz₁ z₂ hz₂ ↦ ?_
        rcases hB_sub_img hz₁ with ⟨t₁, ht₁, rfl⟩
        rcases hB_sub_img hz₂ with ⟨t₂, ht₂, rfl⟩
        rw [Metric.mem_closedBall] at ht₁ ht₂
        have htri : dist (ψB t₁) (ψB t₂) ≤ δ / 2 := by
          rw [hψB_iso.dist_eq]
          exact (dist_triangle t₁ c₀ t₂).trans (by rw [dist_comm c₀ t₂]; linarith)
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
        exact ENNReal.ofReal_le_ofReal htri
      obtain ⟨hne, hle⟩ := coveringNumber_le_one_of_ediam_le_toReal (Real.toNNReal (δ / 2)) hed
      exact ⟨hne, hle.trans hcov_one_le⟩
    · have hhalf_eq : Real.toNNReal (δ / 2) / 2 = Real.toNNReal (δ / 4) := by
        ext; push_cast
        rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]; ring
      have hcov_le :
          Metric.coveringNumber (Real.toNNReal (δ / 2)) (B : Set (EuclideanSpace ℝ (Fin d))) ≤
            Metric.coveringNumber (Real.toNNReal (δ / 4)) (Metric.closedBall c₀ (rB / 4)) := by
        calc Metric.coveringNumber (Real.toNNReal (δ / 2)) (B : Set (EuclideanSpace ℝ (Fin d)))
          _ ≤ Metric.coveringNumber (Real.toNNReal (δ / 2) / 2)
                (ψB '' Metric.closedBall c₀ (rB / 4)) := Metric.coveringNumber_subset_le hB_sub_img
          _ = Metric.coveringNumber (Real.toNNReal (δ / 4))
                (ψB '' Metric.closedBall c₀ (rB / 4)) := by rw [hhalf_eq]
          _ = Metric.coveringNumber (Real.toNNReal (δ / 4)) (Metric.closedBall c₀ (rB / 4)) :=
              hψB_iso.coveringNumber_image
      obtain ⟨hball_ne, hball_cov⟩ :=
        coveringNumber_closedBall_real_ne_top c₀ (by positivity) (by linarith : δ / 4 ≤ rB / 4)
      have hB_ne :
          Metric.coveringNumber (Real.toNNReal (δ / 2)) (B : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
        (lt_of_le_of_lt hcov_le hball_ne.lt_top).ne
      obtain ⟨nB, hnB⟩ := ENat.ne_top_iff_exists.mp hB_ne
      obtain ⟨nBall, hnBall⟩ := ENat.ne_top_iff_exists.mp hball_ne
      rw [← hnB, ← hnBall] at hcov_le
      have hle_nat : (nB : ℝ) ≤ (nBall : ℝ) := by exact_mod_cast Nat.cast_le.mp hcov_le
      have h3le : 3 * ((rB / 4) / (δ / 4)) ≤ 4 * max (rB / δ) 1 := by
        have hdiv : (rB / 4) / (δ / 4) = rB / δ := by ring
        rw [hdiv]
        linarith [le_max_left (rB / δ) 1, div_nonneg hrB_pos.le hδ_pos.le]
      refine ⟨hB_ne, ?_⟩
      rw [← hnB, ENat.toNat_natCast]
      calc (nB : ℝ)
        _ ≤ (nBall : ℝ) := hle_nat
        _ = ((Metric.coveringNumber (Real.toNNReal (δ / 4))
              (Metric.closedBall c₀ (rB / 4))).toNat : ℝ) := by
            rw [← hnBall, ENat.toNat_natCast]
        _ ≤ 3 * ((rB / 4) / (δ / 4)) := hball_cov
        _ ≤ 4 * max (rB / δ) 1 := h3le

/-- Quantitative specification for `optionBMarks`: nonemptiness, line containment, parent
proximity, norm bound, rational coordinates, and `(12 * η')`-separation. -/
theorem optionBMarks_spec {d : ℕ} {s_eff η η' : ℝ}
    (hs0 : 0 < s_eff) (hs1 : s_eff ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hη'0 : 0 < η') (hη'_small : 128 * η' ^ s_eff ≤ η)
    {L' : AffineGrassmannian d 1} {M' : Finset (EuclideanSpace ℝ (Fin d))}
    (hM'_ne : M'.Nonempty) (hM'_sub : ∀ y ∈ M', y ∈ L')
    (hM'_sep :
      Metric.IsSeparated (Real.toNNReal (12 * η) : ℝ≥0∞) (M' : Set (EuclideanSpace ℝ (Fin d))))
    (hM'_norm : ∀ y ∈ M', ‖y‖ ≤ 2 - 2 * η) :
    let rB : ℝ := optionBRadius s_eff η η'
    let Q' : ℕ := optionBRatDen η'
    let M'' := optionBMarks s_eff η η' L' M'
    1 ≤ Q' ∧
      M''.Nonempty ∧
      (∀ z ∈ M'', z ∈ L') ∧
      (∀ z ∈ M'', ∃ y ∈ M',
        dist z y ≤ (33 / 128) * rB ∧ (33 / 128) * rB ≤ rB / 3 ∧ rB / 3 ≤ η / 3) ∧
      (∀ z ∈ M'', ‖z‖ ≤ 2 - 2 * η') ∧
      (∀ z ∈ M'', ∃ mInt : ℤ, |mInt| ≤ 2 * (Q' : ℤ) ∧
        ⟪z - L'.basePoint, lineUnitDir L'⟫_ℝ = (mInt : ℝ) / (Q' : ℝ)) ∧
      Metric.IsSeparated (Real.toNNReal (12 * η') : ℝ≥0∞) (M'' : Set (EuclideanSpace ℝ (Fin d))) ∧
      (M''.card : ℝ) ≤ (M'.card : ℝ) * ((1 / 16) * η' ^ (-s_eff) * η) := by
  classical
  intro rB Q' M''
  have hpt : ∀ y ∈ M', _ := fun y hy ↦
    optionBMarksForPoint_spec hs0 hs1 hη0 hη1 hη'0 hη'_small (hM'_sub y hy) (hM'_norm y hy)
  have h128η'_le_η : 128 * η' ≤ η := by
    have hη'1 : η' ≤ 1 := by
      have h1 : η' ^ s_eff ≤ 1 / 128 := by linarith
      by_contra! hgt
      have hpow := Real.one_le_rpow hgt.le hs0.le
      linarith
    have hpow : η' ≤ η' ^ s_eff := by
      have hpow' : η' ^ (1 : ℝ) ≤ η' ^ s_eff :=
        Real.rpow_le_rpow_of_exponent_ge hη'0 hη'1 hs1
      simpa using hpow'
    linarith
  have hM''_mem : ∀ z ∈ M'', ∃ y ∈ M', z ∈ optionBMarksForPoint s_eff η η' L' y := fun z hz ↦ by
    dsimp [M'', optionBMarks] at hz
    rwa [Finset.mem_biUnion] at hz
  obtain ⟨y₀, hy₀⟩ := hM'_ne
  refine ⟨(hpt y₀ hy₀).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z₀, hz₀⟩ := (hpt y₀ hy₀).2.1
    exact ⟨z₀, by dsimp [M'', optionBMarks]; exact Finset.mem_biUnion.mpr ⟨y₀, hy₀, hz₀⟩⟩
  · intro z hz
    rcases hM''_mem z hz with ⟨y, hy, hzy⟩
    exact (hpt y hy).2.2.1 z hzy
  · intro z hz
    rcases hM''_mem z hz with ⟨y, hy, hzy⟩
    exact ⟨y, hy, (hpt y hy).2.2.2.1 z hzy⟩
  · intro z hz
    rcases hM''_mem z hz with ⟨y, hy, hzy⟩
    exact (hpt y hy).2.2.2.2.1 z hzy
  · intro z hz
    rcases hM''_mem z hz with ⟨y, hy, hzy⟩
    exact (hpt y hy).2.2.2.2.2.1 z hzy
  · intro z₁ hz₁ z₂ hz₂ hne
    rcases hM''_mem z₁ (Finset.mem_coe.mp hz₁) with ⟨y₁, hy₁, hzy₁⟩
    rcases hM''_mem z₂ (Finset.mem_coe.mp hz₂) with ⟨y₂, hy₂, hzy₂⟩
    rcases eq_or_ne y₁ y₂ with rfl | hy_ne
    · exact (hpt y₁ hy₁).2.2.2.2.2.2.1 (Finset.mem_coe.mpr hzy₁) (Finset.mem_coe.mpr hzy₂) hne
    · have hs := hM'_sep hy₁ hy₂ hy_ne
      change (Real.toNNReal (12 * η) : ℝ≥0∞) < edist y₁ y₂ at hs
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)] at hs
      have hy_dist : 12 * η < dist y₁ y₂ :=
        (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hy_ne)).mp hs
      have hd₁ := (hpt y₁ hy₁).2.2.2.1 z₁ hzy₁
      have hd₂ := (hpt y₂ hy₂).2.2.2.1 z₂ hzy₂
      have htri : dist y₁ y₂ ≤ dist y₁ z₁ + dist z₁ z₂ + dist z₂ y₂ :=
        (dist_triangle_left y₁ y₂ z₁).trans (by
          have := dist_triangle z₁ z₂ y₂; linarith [dist_comm y₁ z₁])
      have hgt : 12 * η' < dist z₁ z₂ := by
        rw [dist_comm y₁ z₁] at htri
        linarith
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hgt)).mpr hgt
  · have hcard_le : (M''.card : ℝ) ≤
        ∑ y ∈ M', ((optionBMarksForPoint s_eff η η' L' y).card : ℝ) := by
      dsimp [M'', optionBMarks]
      exact_mod_cast (Finset.card_biUnion_le :
        (M'.biUnion (optionBMarksForPoint s_eff η η' L')).card ≤
          ∑ y ∈ M', (optionBMarksForPoint s_eff η η' L' y).card)
    refine hcard_le.trans ?_
    calc ∑ y ∈ M', ((optionBMarksForPoint s_eff η η' L' y).card : ℝ)
      _ ≤ ∑ _y ∈ M', ((1 / 16) * η' ^ (-s_eff) * η) :=
          Finset.sum_le_sum fun y hy ↦ (hpt y hy).2.2.2.2.2.2.2.2.1
      _ = (M'.card : ℝ) * ((1 / 16) * η' ^ (-s_eff) * η) := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- Intermediate-scale covering bound for `optionBMarks s_eff η η' L' M'`. -/
theorem optionBMarks_covering_le {d : ℕ} {s_eff η η' : ℝ}
    (hs0 : 0 < s_eff) (hs1 : s_eff ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hη'0 : 0 < η') (hη'_small : 128 * η' ^ s_eff ≤ η)
    {L' : AffineGrassmannian d 1} {M' : Finset (EuclideanSpace ℝ (Fin d))}
    (hM'_sub : ∀ y ∈ M', y ∈ L') (hM'_norm : ∀ y ∈ M', ‖y‖ ≤ 2 - 2 * η)
    {δ : ℝ} (hδ : 0 < δ) :
    let rB : ℝ := optionBRadius s_eff η η'
    let M'' := optionBMarks s_eff η η' L' M'
    Metric.coveringNumber (Real.toNNReal (δ / 2))
        (M'' : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal (δ / 2))
          (M'' : Set (EuclideanSpace ℝ (Fin d)))).toNat : ℝ) ≤
        (M'.card : ℝ) * (4 * max (rB / δ) 1) := by
  classical
  intro rB M''
  have hM''_coe : (M'' : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ y ∈ M', (optionBMarksForPoint s_eff η η' L' y : Set (EuclideanSpace ℝ (Fin d))) := by
    dsimp [M'', optionBMarks]
    rw [Finset.coe_biUnion]
    simp only [Finset.mem_coe]
  have hpt : ∀ y ∈ M', _ := fun y hy ↦
    (optionBMarksForPoint_spec hs0 hs1 hη0 hη1 hη'0 hη'_small (hM'_sub y hy)
      (hM'_norm y hy)).2.2.2.2.2.2.2.2.2 hδ
  rw [hM''_coe]
  obtain ⟨hne, hsum⟩ := coveringNumber_biUnion_finset_toReal_le (Real.toNNReal (δ / 2)) M'
    (fun y ↦ (optionBMarksForPoint s_eff η η' L' y : Set (EuclideanSpace ℝ (Fin d))))
    fun y hy ↦ (hpt y hy).1
  refine ⟨hne, hsum.trans ?_⟩
  calc ∑ y ∈ M', ((Metric.coveringNumber (Real.toNNReal (δ / 2))
          (optionBMarksForPoint s_eff η η' L' y : Set (EuclideanSpace ℝ (Fin d)))).toNat : ℝ)
    _ ≤ ∑ _y ∈ M', (4 * max (rB / δ) 1) := Finset.sum_le_sum fun y hy ↦ (hpt y hy).2
    _ = (M'.card : ℝ) * (4 * max (rB / δ) 1) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Density along the Option (B) interval: every coordinate `c` within `rB / 4 - 14 * η'` of
`⟪y - L'.basePoint, lineUnitDir L'⟫_ℝ` is within `14 * η'` of a mark in
`optionBMarksForPoint s_eff η η' L' y`. -/
theorem optionBMarksForPoint_exists_near_coord {d : ℕ} {s_eff η η' : ℝ}
    (hs0 : 0 < s_eff) (hs1 : s_eff ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hη'0 : 0 < η') (hη'_small : 128 * η' ^ s_eff ≤ η)
    (L' : AffineGrassmannian d 1) (y : EuclideanSpace ℝ (Fin d)) {c : ℝ}
    (hc : |c - ⟪y - L'.basePoint, lineUnitDir L'⟫_ℝ| ≤ optionBRadius s_eff η η' / 4 - 14 * η') :
    ∃ z ∈ optionBMarksForPoint s_eff η η' L' y,
      dist z (lineParam L'.basePoint (lineUnitDir L') c) ≤ 14 * η' := by
  classical
  let rB : ℝ := optionBRadius s_eff η η'
  let Q' : ℕ := optionBRatDen η'
  have hη'1 : η' ≤ 1 := by
    have h1 : η' ^ s_eff ≤ 1 / 128 := by linarith
    by_contra! hgt
    have hpow := Real.one_le_rpow hgt.le hs0.le
    linarith
  have hrB_le_η : rB ≤ η := by
    have hpow : η' ^ (1 - s_eff) ≤ 1 := Real.rpow_le_one hη'0.le hη'1 (sub_nonneg.mpr hs1)
    simpa [rB, optionBRadius_eq] using mul_le_of_le_one_left hη0.le hpow
  have hQ'_ge1 : 1 ≤ Q' := optionBRatDen_ge_one η'
  have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := Nat.cast_pos.mpr hQ'_ge1
  have hinvQ'_lt : 1 / (Q' : ℝ) < η' := by
    have hceil : 1 / η' < (Q' : ℝ) := by
      have h1 : 1 / η' ≤ (⌈1 / η'⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [Q', optionBRatDen]; push_cast; linarith
    exact (one_div_lt hη'0 hQ'_pos).mp hceil
  let stepK : ℕ := optionBStepK η'
  let h : ℝ := (stepK : ℝ) / (Q' : ℝ)
  have h_ge : 13 * η' ≤ h := (le_div_iff₀ hQ'_pos).mpr (Nat.le_ceil _)
  have h_lt : h < 14 * η' := by
    have h1 : (stepK : ℝ) < 13 * η' * (Q' : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : h < 13 * η' + 1 / (Q' : ℝ) := by
      dsimp [h]; rw [div_lt_iff₀ hQ'_pos]
      linarith [mul_assoc (13 * η') (Q' : ℝ) (1 / (Q' : ℝ)), mul_one_div_cancel hQ'_pos.ne']
    linarith
  have hh_pos : 0 < h := by linarith
  let τ : ℝ := ⟪y - L'.basePoint, lineUnitDir L'⟫_ℝ
  let m₀ : ℤ := optionBBaseInt s_eff η η' L' y
  let τ₀ : ℝ := (m₀ : ℝ) / (Q' : ℝ)
  have hτ₀_le : τ₀ ≤ τ - rB / 4 := (div_le_iff₀ hQ'_pos).mpr (Int.floor_le _)
  have hτ₀_gt : τ - rB / 4 - 1 / (Q' : ℝ) < τ₀ := by
    have h1 : (τ - rB / 4) * (Q' : ℝ) - 1 < (m₀ : ℝ) := Int.sub_one_lt_floor _
    have hmul : (τ - rB / 4 - 1 / (Q' : ℝ)) * (Q' : ℝ) = (τ - rB / 4) * (Q' : ℝ) - 1 := by
      rw [sub_mul, one_div_mul_cancel hQ'_pos.ne']
    dsimp [τ₀]; rw [lt_div_iff₀ hQ'_pos]; linarith
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  have hdiff_nn : 0 ≤ c - τ₀ := by linarith
  have hdiff_lt : c - τ₀ < (optionBCount s_eff η η' : ℝ) * h := by
    have hlt_N : rB / 2 < (optionBCount s_eff η η' : ℝ) * h := by
      have h1 : (rB / 2) / h < (optionBCount s_eff η η' : ℝ) := by
        dsimp [optionBCount]; push_cast; exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hh_pos).mp h1
    linarith
  let j : ℕ := ⌊(c - τ₀) / h⌋₊
  have hj_lt : j < optionBCount s_eff η η' := by
    have hlt : (j : ℝ) < (optionBCount s_eff η η' : ℝ) :=
      (Nat.floor_le (div_nonneg hdiff_nn hh_pos.le)).trans_lt ((div_lt_iff₀ hh_pos).mpr hdiff_lt)
    exact_mod_cast hlt
  let coord : ℝ := ((m₀ + (j : ℤ) * (stepK : ℤ) : ℤ) : ℝ) / (Q' : ℝ)
  have hcoord_eq : coord = τ₀ + (j : ℝ) * h := by dsimp [coord, τ₀, h]; push_cast; ring
  have hmem : lineParam L'.basePoint (lineUnitDir L') coord ∈
      optionBMarksForPoint s_eff η η' L' y :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩
  have hlo : (j : ℝ) * h ≤ c - τ₀ :=
    (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg hdiff_nn hh_pos.le))
  have hhi : c - τ₀ < ((j : ℝ) + 1) * h :=
    (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one _)
  have hdist : dist (lineParam L'.basePoint (lineUnitDir L') coord)
      (lineParam L'.basePoint (lineUnitDir L') c) ≤ 14 * η' := by
    rw [(isometry_lineParam (norm_lineUnitDir L')).dist_eq, Real.dist_eq, hcoord_eq, abs_le]
    constructor <;> linarith
  exact ⟨_, hmem, hdist⟩

end

end Papers.arxiv_2409_03678
