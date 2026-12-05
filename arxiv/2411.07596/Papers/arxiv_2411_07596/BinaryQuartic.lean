module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjun Sheng, Yisheng Song, "The analytic
   criterion of strict copositivity for a 4th-order 3-dimensional tensor", arXiv:2411.07596,
   https://arxiv.org/abs/2411.07596. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07596.LowDimDefs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Copositivity of 4th-Order 2-Dimensional Symmetric Tensors

Formalization under standard Lean axioms of the analytic discriminant criterion for copositivity
of 4th-order 2-dimensional symmetric real tensors with positive diagonal entries from Section 2 of
Mingjun Sheng and Yisheng Song, *The analytic criterion of strict copositivity for a 4th-order
3-dimensional tensor* (`arXiv:2411.07596` (`v1`)).

## Main declarations

* `Papers.arxiv_2411_07596.quarticBinaryDiscriminant` and
  `Papers.arxiv_2411_07596.quarticBinaryDiscriminant_mkSymmFourTwo`: scaled binary quartic
  discriminant $\Delta$ of a 4th-order 2-dimensional real tensor.
* `Papers.arxiv_2411_07596.isCopositive_four_two_iff`: exact analytic criterion for copositivity
  of a symmetric 4th-order 2-dimensional real tensor with strictly positive diagonal entries.
* `Papers.arxiv_2411_07596.isCopositive_four_two_branchThree_witness`: non-degenerate witness
  `mkSymmFourTwo 1 (-1) 1 0 1` with a negative off-diagonal entry certified copositive via the
  positive-discriminant branch of `isCopositive_four_two_iff`.

## Source correspondence

* `arXiv:2411.07596` (`v1`), Section 2:
  - `\label{lem:23}` -> `quarticBinaryDiscriminant`, `isCopositive_four_two_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_07596

/-! ### Section 4: Analytic copositivity of 4th-order 2-dimensional symmetric tensors -/

/-- The scaled quartic discriminant $\Delta$ of a 4th-order 2-dimensional real tensor `T`. -/
def quarticBinaryDiscriminant (T : CubicTensor 4 2 ℝ) : ℝ :=
  4 * 12 ^ 3 *
      (T ![0, 0, 0, 0] * T ![1, 1, 1, 1] - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] +
        3 * T ![0, 0, 1, 1] ^ 2) ^ 3 -
    72 ^ 2 * 6 ^ 2 *
      (T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
        2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
        T ![0, 0, 1, 1] ^ 3 - T ![0, 0, 0, 1] ^ 2 * T ![1, 1, 1, 1] -
        T ![0, 0, 0, 0] * T ![0, 1, 1, 1] ^ 2) ^ 2

/-- Definitional unfolding of `quarticBinaryDiscriminant`. -/
theorem quarticBinaryDiscriminant_def (T : CubicTensor 4 2 ℝ) :
    quarticBinaryDiscriminant T =
      4 * 12 ^ 3 *
          (T ![0, 0, 0, 0] * T ![1, 1, 1, 1] - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] +
            3 * T ![0, 0, 1, 1] ^ 2) ^ 3 -
        72 ^ 2 * 6 ^ 2 *
          (T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
            2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
            T ![0, 0, 1, 1] ^ 3 - T ![0, 0, 0, 1] ^ 2 * T ![1, 1, 1, 1] -
            T ![0, 0, 0, 0] * T ![0, 1, 1, 1] ^ 2) ^ 2 := by
  rfl

private def normQuarticDisc (b c d : ℝ) : ℝ :=
  6912 * ((1 - 4 * b * d + 3 * c ^ 2) ^ 3 -
    27 * (c + 2 * b * c * d - c ^ 3 - b ^ 2 - d ^ 2) ^ 2)

private def normQuarticCond (b c d : ℝ) : Prop :=
  (normQuarticDisc b c d ≤ 0 ∧ 0 < d + b) ∨
  (0 ≤ d ∧ 0 ≤ b ∧ 0 ≤ 3 * c + 1) ∨
  (0 ≤ normQuarticDisc b c d ∧
    |b - d| ≤ Real.sqrt (6 * c + 2) ∧
    ((-1 ≤ 3 * c ∧ 3 * c ≤ 3) ∨
      (1 < c ∧ -Real.sqrt (6 * c - 2) ≤ b + d)))

private lemma ferrari_factor (b c d : ℝ) :
    ∃ s₁ s₂ u₁ u₂ : ℝ,
      0 < s₁ ∧ 0 < s₂ ∧ s₁ * s₂ = 1 ∧
      4 * b = u₁ + u₂ ∧
      6 * c = s₁ ^ 2 + s₂ ^ 2 + u₁ * u₂ ∧
      4 * d = u₁ * s₂ ^ 2 + u₂ * s₁ ^ 2 := by
  let R : ℝ → ℝ := fun lam ↦
    (4 * b * lam - 4 * d) ^ 2 - 4 * (4 * b ^ 2 - 6 * c + 2 * lam) * (lam ^ 2 - 1)
  let L : ℝ := max 1 (3 * c - 2 * b ^ 2)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL2 : 3 * c - 2 * b ^ 2 ≤ L := le_max_right _ _
  have hRL_nonneg : 0 ≤ R L := by
    rcases eq_or_lt_of_le hL1 with h1 | h1
    · dsimp only [R]
      rw [← h1]
      nlinarith [sq_nonneg (4 * b * 1 - 4 * d)]
    · have hc : L = 3 * c - 2 * b ^ 2 := by
        rcases max_choice 1 (3 * c - 2 * b ^ 2) with h | h
        · linarith
        · exact h
      dsimp only [R]
      have hfac : 4 * b ^ 2 - 6 * c + 2 * L = 0 := by linarith
      rw [hfac]
      nlinarith [sq_nonneg (4 * b * L - 4 * d)]
  let M : ℝ := max L (2 * b ^ 2 + 3 * |c| + 4 * |b| * |d| + 2 * d ^ 2 + 2)
  have hLM : L ≤ M := le_max_left _ _
  have hM_bound : 2 * b ^ 2 + 3 * |c| + 4 * |b| * |d| + 2 * d ^ 2 + 2 ≤ M := le_max_right _ _
  have hM1 : 1 ≤ M := hL1.trans hLM
  have hM2 : 2 ≤ M := by
    have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
    have hc0 : 0 ≤ |c| := abs_nonneg c
    have hbd0 : 0 ≤ |b| * |d| := mul_nonneg (abs_nonneg b) (abs_nonneg d)
    have hd0 : 0 ≤ d ^ 2 := sq_nonneg d
    linarith
  have hRM_nonpos : R M ≤ 0 := by
    have hR_eq : R M = -8 * M ^ 3 + 24 * c * M ^ 2 + (8 - 32 * b * d) * M +
        (16 * b ^ 2 - 24 * c + 16 * d ^ 2) := by
      dsimp only [R]
      ring
    have hc_le : -|c| ≤ c := neg_abs_le c
    have hc_ub : c ≤ |c| := le_abs_self c
    have hbd : -(|b| * |d|) ≤ b * d := by
      have := neg_abs_le (b * d)
      rwa [abs_mul] at this
    have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
    have hd0 : 0 ≤ d ^ 2 := sq_nonneg d
    have hc0 : 0 ≤ |c| := abs_nonneg c
    have hbd0 : 0 ≤ |b| * |d| := mul_nonneg (abs_nonneg b) (abs_nonneg d)
    have hM2_pos : 0 ≤ M ^ 2 := sq_nonneg M
    have h24cM2 : 24 * c * M ^ 2 ≤ 24 * |c| * M ^ 2 := by
      exact mul_le_mul_of_nonneg_right (by linarith) hM2_pos
    have h32bd : (8 - 32 * b * d) * M ≤ (8 + 32 * |b| * |d|) * M := by
      exact mul_le_mul_of_nonneg_right (by linarith) (le_trans zero_le_one hM1)
    have hconst1 : 16 * b ^ 2 ≤ 16 * b ^ 2 * M := by nlinarith
    have hconst2 : -24 * c ≤ 24 * |c| * M := by nlinarith
    have hconst3 : 16 * d ^ 2 ≤ 16 * d ^ 2 * M := by nlinarith
    have h8M_nn : 0 ≤ 8 * M := by linarith
    have h8M2_nn : 0 ≤ 8 * M ^ 2 := by positivity
    have h8M2 : 8 * M * (2 * b ^ 2 + 3 * |c| + 4 * |b| * |d| + 2 * d ^ 2 + 2) ≤ 8 * M * M :=
      mul_le_mul_of_nonneg_left hM_bound h8M_nn
    have h8M3 : 8 * M ^ 2 * (2 * b ^ 2 + 3 * |c| + 4 * |b| * |d| + 2 * d ^ 2 + 2) ≤
        8 * M ^ 2 * M :=
      mul_le_mul_of_nonneg_left hM_bound h8M2_nn
    have h8M3_eq : 8 * M ^ 2 * M = 8 * M ^ 3 := by ring
    rw [h8M3_eq] at h8M3
    have h16M : 16 * M ^ 2 ≥ 8 * M + 24 * |c| * M := by
      have h1 : 3 * |c| + 2 ≤ M := by linarith
      nlinarith
    have hM2_ge_M : M ≤ M ^ 2 := by nlinarith [hM1]
    have h16bM : 16 * b ^ 2 * M ≤ 16 * b ^ 2 * M ^ 2 :=
      mul_le_mul_of_nonneg_left hM2_ge_M (by positivity)
    have h32bdM : 32 * |b| * |d| * M ≤ 32 * |b| * |d| * M ^ 2 :=
      mul_le_mul_of_nonneg_left hM2_ge_M (by positivity)
    have h16dM : 16 * d ^ 2 * M ≤ 16 * d ^ 2 * M ^ 2 :=
      mul_le_mul_of_nonneg_left hM2_ge_M (by positivity)
    have h8M3_exp : 8 * M ^ 3 ≥ 24 * |c| * M ^ 2 + 16 * b ^ 2 * M ^ 2 + 32 * |b| * |d| * M ^ 2 +
        16 * d ^ 2 * M ^ 2 + 16 * M ^ 2 := by
      linarith [h8M3]
    linarith [hR_eq, h24cM2, h32bd, hconst1, hconst2, hconst3, h16M, h16bM, h32bdM, h16dM,
      h8M3_exp]
  have hcont : Continuous R := by
    dsimp only [R]
    exact ((continuous_const.mul continuous_id).sub continuous_const).pow 2 |>.sub
      ((continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)))).mul
        ((continuous_id.pow 2).sub continuous_const))
  obtain ⟨lam, hlam_mem, hRlam⟩ := intermediate_value_Icc' hLM hcont.continuousOn
    ⟨hRM_nonpos, hRL_nonneg⟩
  have hlam1 : 1 ≤ lam := hL1.trans hlam_mem.1
  have hlam2 : 0 ≤ 4 * b ^ 2 - 6 * c + 2 * lam := by linarith [hL2.trans hlam_mem.1]
  have hlam_sq : 0 ≤ lam ^ 2 - 1 := by nlinarith
  let α : ℝ := Real.sqrt (4 * b ^ 2 - 6 * c + 2 * lam)
  let β0 : ℝ := Real.sqrt (lam ^ 2 - 1)
  have hα2 : α ^ 2 = 4 * b ^ 2 - 6 * c + 2 * lam := Real.sq_sqrt hlam2
  have hβ02 : β0 ^ 2 = lam ^ 2 - 1 := Real.sq_sqrt hlam_sq
  have hsq_eq : (2 * b * lam - 2 * d) ^ 2 = (α * β0) ^ 2 := by
    have : 4 * (2 * b * lam - 2 * d) ^ 2 = 4 * (α ^ 2 * β0 ^ 2) := by
      rw [hα2, hβ02]
      dsimp only [R] at hRlam
      linarith
    nlinarith
  let β : ℝ := if 0 ≤ 2 * b * lam - 2 * d then β0 else -β0
  have hβ2 : β ^ 2 = lam ^ 2 - 1 := by
    dsimp only [β]
    split_ifs <;> simp [hβ02]
  have hαβ : α * β = 2 * b * lam - 2 * d := by
    have hα_nonneg : 0 ≤ α := Real.sqrt_nonneg _
    have hβ0_nonneg : 0 ≤ β0 := Real.sqrt_nonneg _
    have habs : |2 * b * lam - 2 * d| = α * β0 := by
      have h1 := congrArg Real.sqrt hsq_eq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hα_nonneg hβ0_nonneg)] at h1
    dsimp only [β]
    split_ifs with hsign
    · rw [abs_of_nonneg hsign] at habs
      exact habs.symm
    · push Not at hsign
      rw [abs_of_neg hsign] at habs
      linarith
  have hβ_lt_lam : |β| < lam := by
    have hlt : β ^ 2 < lam ^ 2 := by linarith [hβ2]
    simpa [abs_of_pos (by linarith : 0 < lam)] using sq_lt_sq.mp hlt
  have hv1_pos : 0 < lam - β := by linarith [(abs_lt.mp hβ_lt_lam).2]
  have hv2_pos : 0 < lam + β := by linarith [(abs_lt.mp hβ_lt_lam).1]
  let s₁ : ℝ := Real.sqrt (lam - β)
  let s₂ : ℝ := Real.sqrt (lam + β)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hv1_pos
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hv2_pos
  have hs₁2 : s₁ ^ 2 = lam - β := Real.sq_sqrt hv1_pos.le
  have hs₂2 : s₂ ^ 2 = lam + β := Real.sq_sqrt hv2_pos.le
  have hs12 : s₁ * s₂ = 1 := by
    rw [← Real.sqrt_mul hv1_pos.le]
    have hprod : (lam - β) * (lam + β) = 1 := by
      calc (lam - β) * (lam + β) = lam ^ 2 - β ^ 2 := by ring
        _ = lam ^ 2 - (lam ^ 2 - 1) := by rw [hβ2]
        _ = 1 := by ring
    rw [hprod, Real.sqrt_one]
  refine ⟨s₁, s₂, 2 * b - α, 2 * b + α, hs₁_pos, hs₂_pos, hs12, by ring, ?_, ?_⟩
  · rw [hs₁2, hs₂2]
    have heq1 : (lam - β) + (lam + β) = 2 * lam := by ring
    have heq2 : (2 * b - α) * (2 * b + α) = 4 * b ^ 2 - α ^ 2 := by ring
    rw [heq1, heq2, hα2]
    ring
  · rw [hs₁2, hs₂2]
    have heq : (2 * b - α) * (lam + β) + (2 * b + α) * (lam - β) =
        4 * b * lam - 2 * (α * β) := by ring
    rw [heq, hαβ]
    ring

private lemma normQuartic_disc_factor_eq {s₁ s₂ u₁ u₂ b c d : ℝ}
    (hs12 : s₁ * s₂ = 1)
    (hb : 4 * b = u₁ + u₂)
    (hc : 6 * c = s₁ ^ 2 + s₂ ^ 2 + u₁ * u₂)
    (hd : 4 * d = u₁ * s₂ ^ 2 + u₂ * s₁ ^ 2) :
    normQuarticDisc b c d =
      27 * (u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2) *
        ((s₁ ^ 2 - s₂ ^ 2) ^ 2 + (u₁ - u₂) * (u₁ * s₂ ^ 2 - u₂ * s₁ ^ 2)) ^ 2 := by
  have hs2 : s₁ ^ 2 * s₂ ^ 2 = 1 := by nlinarith [hs12]
  have h1 : b = (u₁ + u₂) / 4 := by linarith
  have h2 : c = (s₁ ^ 2 + s₂ ^ 2 + u₁ * u₂) / 6 := by linarith
  have h3 : d = (u₁ * s₂ ^ 2 + u₂ * s₁ ^ 2) / 4 := by linarith
  dsimp only [normQuarticDisc]
  rw [h1, h2, h3]
  have hs1_ne : s₁ ≠ 0 := left_ne_zero_of_mul_eq_one hs12
  have hs2_inv : s₂ = s₁⁻¹ := eq_inv_of_mul_eq_one_right hs12
  rw [hs2_inv]
  field_simp [hs1_ne]
  ring

private lemma normQuartic_poly_factor {s₁ s₂ u₁ u₂ b c d : ℝ}
    (hs12 : s₁ * s₂ = 1)
    (hb : 4 * b = u₁ + u₂)
    (hc : 6 * c = s₁ ^ 2 + s₂ ^ 2 + u₁ * u₂)
    (hd : 4 * d = u₁ * s₂ ^ 2 + u₂ * s₁ ^ 2) (t : ℝ) :
    t ^ 4 + 4 * b * t ^ 3 + 6 * c * t ^ 2 + 4 * d * t + 1 =
      (t ^ 2 + u₁ * t + s₁ ^ 2) * (t ^ 2 + u₂ * t + s₂ ^ 2) := by
  have hs2 : s₁ ^ 2 * s₂ ^ 2 = 1 := by nlinarith [hs12]
  rw [hb, hc, hd]
  linear_combination -hs2

private lemma quad_factor_real {s u : ℝ} (hs : 0 < s) (hu : 4 * s ^ 2 ≤ u ^ 2) :
    ∃ r₁ r₂ : ℝ, r₁ * r₂ = s ^ 2 ∧ r₁ + r₂ = -u ∧
      ((0 < r₁ ∧ 0 < r₂) ∨ (r₁ < 0 ∧ r₂ < 0)) ∧
      (∀ t : ℝ, t ^ 2 + u * t + s ^ 2 = (t - r₁) * (t - r₂)) := by
  let δ : ℝ := Real.sqrt (u ^ 2 - 4 * s ^ 2)
  have hδ2 : δ ^ 2 = u ^ 2 - 4 * s ^ 2 := Real.sq_sqrt (by linarith)
  let r₁ : ℝ := (-u - δ) / 2
  let r₂ : ℝ := (-u + δ) / 2
  have hprod : r₁ * r₂ = s ^ 2 := by dsimp only [r₁, r₂]; nlinarith [hδ2]
  have hsum : r₁ + r₂ = -u := by dsimp only [r₁, r₂]; ring
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs
  have hsign : (0 < r₁ ∧ 0 < r₂) ∨ (r₁ < 0 ∧ r₂ < 0) := by
    rcases lt_trichotomy r₁ 0 with hr1 | hr1 | hr1
    · right; exact ⟨hr1, by nlinarith⟩
    · exfalso; rw [hr1, zero_mul] at hprod; linarith
    · left; exact ⟨hr1, by nlinarith⟩
  refine ⟨r₁, r₂, hprod, hsum, hsign, fun t ↦ ?_⟩
  calc
    t ^ 2 + u * t + s ^ 2 = t ^ 2 - (r₁ + r₂) * t + r₁ * r₂ := by rw [hsum, hprod]; ring
    _ = (t - r₁) * (t - r₂) := by ring

private lemma normQuartic_param_identities {s₁ s₂ u₁ u₂ b c d : ℝ}
    (hs12 : s₁ * s₂ = 1)
    (hb : 4 * b = u₁ + u₂)
    (hc : 6 * c = s₁ ^ 2 + s₂ ^ 2 + u₁ * u₂)
    (hd : 4 * d = u₁ * s₂ ^ 2 + u₂ * s₁ ^ 2) :
    let x₁ := u₁ * s₂
    let x₂ := u₂ * s₁
    let w := s₁ - s₂
    4 * (b + d) = (s₁ + s₂) * (x₁ + x₂) ∧
    4 * (b - d) = w * (x₁ - x₂) ∧
    6 * c + 2 = w ^ 2 + 4 + x₁ * x₂ ∧
    6 * c - 2 = w ^ 2 + x₁ * x₂ ∧
    u₁ * u₂ = x₁ * x₂ ∧
    16 * (6 * c + 2 - (b - d) ^ 2) = w ^ 2 * (16 - (x₁ - x₂) ^ 2) + 16 * (4 + x₁ * x₂) ∧
    16 * (6 * c - 2 - (b + d) ^ 2) = w ^ 2 * (16 - (x₁ + x₂) ^ 2) - 4 * (x₁ - x₂) ^ 2 ∧
    u₁ ^ 2 - 4 * s₁ ^ 2 = s₁ ^ 2 * (x₁ ^ 2 - 4) ∧
    u₂ ^ 2 - 4 * s₂ ^ 2 = s₂ ^ 2 * (x₂ ^ 2 - 4) := by
  intro x₁ x₂ w
  have hs2 : s₁ ^ 2 * s₂ ^ 2 = 1 := by nlinarith [hs12]
  have h4bd_plus : 4 * (b + d) = (s₁ + s₂) * (x₁ + x₂) := by
    dsimp only [x₁, x₂]
    have h1 := congrArg (· * u₁) hs12
    have h2 := congrArg (· * u₂) hs12
    nlinarith [hb, hd]
  have h4bd_minus : 4 * (b - d) = w * (x₁ - x₂) := by
    dsimp only [x₁, x₂, w]
    have h1 := congrArg (· * u₁) hs12
    have h2 := congrArg (· * u₂) hs12
    nlinarith [hb, hd]
  have h6c2p : 6 * c + 2 = w ^ 2 + 4 + x₁ * x₂ := by
    dsimp only [x₁, x₂, w]
    have hsp : s₁ ^ 2 + s₂ ^ 2 = w ^ 2 + 2 := by dsimp only [w]; nlinarith [hs12]
    have hu : u₁ * u₂ = x₁ * x₂ := by dsimp only [x₁, x₂]; linear_combination -u₁ * u₂ * hs12
    linarith
  have h6c2m : 6 * c - 2 = w ^ 2 + x₁ * x₂ := by linarith [h6c2p]
  have hu12 : u₁ * u₂ = x₁ * x₂ := by
    dsimp only [x₁, x₂]
    linear_combination -u₁ * u₂ * hs12
  have hid1 : 16 * (6 * c + 2 - (b - d) ^ 2) =
      w ^ 2 * (16 - (x₁ - x₂) ^ 2) + 16 * (4 + x₁ * x₂) := by
    calc
      16 * (6 * c + 2 - (b - d) ^ 2)
          = 16 * (6 * c + 2) - (4 * (b - d)) ^ 2 := by ring
      _ = 16 * (w ^ 2 + 4 + x₁ * x₂) - (w * (x₁ - x₂)) ^ 2 := by rw [h6c2p, h4bd_minus]
      _ = w ^ 2 * (16 - (x₁ - x₂) ^ 2) + 16 * (4 + x₁ * x₂) := by ring
  have hid2 : 16 * (6 * c - 2 - (b + d) ^ 2) =
      w ^ 2 * (16 - (x₁ + x₂) ^ 2) - 4 * (x₁ - x₂) ^ 2 := by
    have hsp : (s₁ + s₂) ^ 2 = w ^ 2 + 4 := by dsimp only [w]; nlinarith [hs12]
    calc
      16 * (6 * c - 2 - (b + d) ^ 2)
          = 16 * (6 * c - 2) - (4 * (b + d)) ^ 2 := by ring
      _ = 16 * (w ^ 2 + x₁ * x₂) - ((s₁ + s₂) * (x₁ + x₂)) ^ 2 := by rw [h6c2m, h4bd_plus]
      _ = 16 * (w ^ 2 + x₁ * x₂) - (w ^ 2 + 4) * (x₁ + x₂) ^ 2 := by rw [← hsp]; ring
      _ = w ^ 2 * (16 - (x₁ + x₂) ^ 2) - 4 * (x₁ - x₂) ^ 2 := by ring
  have hsq1 : u₁ ^ 2 - 4 * s₁ ^ 2 = s₁ ^ 2 * (x₁ ^ 2 - 4) := by
    dsimp only [x₁]
    linear_combination -u₁ ^ 2 * hs2
  have hsq2 : u₂ ^ 2 - 4 * s₂ ^ 2 = s₂ ^ 2 * (x₂ ^ 2 - 4) := by
    dsimp only [x₂]
    linear_combination -u₂ ^ 2 * hs2
  exact ⟨h4bd_plus, h4bd_minus, h6c2p, h6c2m, hu12, hid1, hid2, hsq1, hsq2⟩

private lemma resultant_vanish_cases {s₁ s₂ u₁ u₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hs12 : s₁ * s₂ = 1)
    (hres : (s₁ ^ 2 - s₂ ^ 2) ^ 2 + (u₁ - u₂) * (u₁ * s₂ ^ 2 - u₂ * s₁ ^ 2) = 0) :
    (s₁ = s₂ ∧ u₁ = u₂) ∨
    (s₁ ≠ s₂ ∧ u₁ ≠ u₂ ∧ ∃ r : ℝ, r ≠ 0 ∧ r ^ 2 + u₁ * r + s₁ ^ 2 = 0 ∧
      r ^ 2 + u₂ * r + s₂ ^ 2 = 0) := by
  have hs2 : s₁ ^ 2 * s₂ ^ 2 = 1 := by nlinarith [hs12]
  by_cases heq : s₁ = s₂
  · left
    have hs2_pos : 0 < s₂ ^ 2 := sq_pos_of_pos hs₂
    rw [heq, sub_self] at hres
    have hzero2 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hzero2, zero_add] at hres
    have hu_sq : (u₁ - u₂) ^ 2 * s₂ ^ 2 = 0 := by linarith
    have hu_eq : u₁ = u₂ := sub_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hu_sq).resolve_right hs2_pos.ne'))
    exact ⟨heq, hu_eq⟩
  · right
    have hu_ne : u₁ ≠ u₂ := by
      intro hu
      rw [hu, sub_self, zero_mul, add_zero] at hres
      have hsq : s₁ ^ 2 = s₂ ^ 2 := by nlinarith [sq_eq_zero_iff.mp hres]
      exact heq (by nlinarith)
    let r : ℝ := -(s₁ ^ 2 - s₂ ^ 2) / (u₁ - u₂)
    have hr1 : r ^ 2 + u₁ * r + s₁ ^ 2 = 0 := by
      dsimp only [r]
      field_simp [sub_ne_zero.mpr hu_ne]
      linarith
    have hr2 : r ^ 2 + u₂ * r + s₂ ^ 2 = 0 := by
      have hdiff : (r ^ 2 + u₁ * r + s₁ ^ 2) - (r ^ 2 + u₂ * r + s₂ ^ 2) = 0 := by
        dsimp only [r]
        field_simp [sub_ne_zero.mpr hu_ne]
        ring
      linarith
    have hr_ne : r ≠ 0 := fun hr0 ↦ by rw [hr0] at hr1; nlinarith [sq_pos_of_pos hs₁]
    exact ⟨heq, hu_ne, r, hr_ne, hr1, hr2⟩

private lemma opp_sign_contra_branch3 {b c d x₁ x₂ w : ℝ}
    (hbd_diff_sq : (b - d) ^ 2 ≤ 6 * c + 2)
    (hid1 : 16 * (6 * c + 2 - (b - d) ^ 2) = w ^ 2 * (16 - (x₁ - x₂) ^ 2) + 16 * (4 + x₁ * x₂))
    (h1 : x₁ < -2) (h2 : 2 ≤ x₂) : False := by
  have hlt1 : 16 - (x₁ - x₂) ^ 2 ≤ 0 := by nlinarith
  have hlt2 : 4 + x₁ * x₂ < 0 := by nlinarith
  nlinarith [sq_nonneg w]

private lemma neg_neg_contra_branch3 {b c d s₁ s₂ x₁ x₂ w : ℝ}
    (hs_pos : 0 < s₁ + s₂)
    (h4bd_plus : 4 * (b + d) = (s₁ + s₂) * (x₁ + x₂))
    (h6c2p : 6 * c + 2 = w ^ 2 + 4 + x₁ * x₂)
    (hid2 : 16 * (6 * c - 2 - (b + d) ^ 2) = w ^ 2 * (16 - (x₁ + x₂) ^ 2) - 4 * (x₁ - x₂) ^ 2)
    (hsub : (-1 ≤ 3 * c ∧ 3 * c ≤ 3) ∨ (1 < c ∧ -Real.sqrt (6 * c - 2) ≤ b + d))
    (hx1_le : x₁ ≤ -2) (hx2_le : x₂ ≤ -2) (hx_sum_lt : x₁ + x₂ < -4)
    (hw_or_diff : w = 0 → x₁ ≠ x₂) : False := by
  have hx12_gt : 4 < x₁ * x₂ := by nlinarith
  have hc_gt1 : 1 < c := by nlinarith [sq_nonneg w]
  rcases hsub with ⟨_, hc_hi⟩ | ⟨_, hbd_sum_ge⟩
  · linarith
  · have h6c2m_pos : 0 < 6 * c - 2 := by linarith
    have hbd_neg : b + d < 0 := by nlinarith
    have hbd_sq : (b + d) ^ 2 ≤ 6 * c - 2 := by
      rw [← Real.sq_sqrt h6c2m_pos.le]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hsum_sq : 16 < (x₁ + x₂) ^ 2 := by nlinarith
    by_cases hw0 : w = 0
    · have hxdiff : 0 < (x₁ - x₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hw_or_diff hw0))
      rw [hw0] at hid2
      linarith
    · have hw_pos : 0 < w ^ 2 := sq_pos_of_ne_zero hw0
      nlinarith [sq_nonneg (x₁ - x₂)]

private lemma prod_sq_sub_four_cases {x₁ x₂ : ℝ}
    (hx_prod : 0 ≤ (x₁ ^ 2 - 4) * (x₂ ^ 2 - 4)) (h_one_lt : x₁ < -2 ∨ x₂ < -2) :
    (x₁ < -2 ∧ 2 ≤ x₂) ∨ (2 ≤ x₁ ∧ x₂ < -2) ∨ (x₁ ≤ -2 ∧ x₂ ≤ -2 ∧ x₁ + x₂ < -4) := by
  rcases h_one_lt with h1 | h2
  · have hx1_sq : 0 < x₁ ^ 2 - 4 := by nlinarith
    have hx2_sq : 0 ≤ x₂ ^ 2 - 4 := nonneg_of_mul_nonneg_right hx_prod hx1_sq
    rcases le_or_gt x₂ 0 with hx2_np | hx2_p
    · have hx2_le : x₂ ≤ -2 := by nlinarith
      exact Or.inr (Or.inr ⟨h1.le, hx2_le, by linarith⟩)
    · exact Or.inl ⟨h1, by nlinarith⟩
  · have hx2_sq : 0 < x₂ ^ 2 - 4 := by nlinarith
    have hx1_sq : 0 ≤ x₁ ^ 2 - 4 := nonneg_of_mul_nonneg_left hx_prod hx2_sq
    rcases le_or_gt x₁ 0 with hx1_np | hx1_p
    · have hx1_le : x₁ ≤ -2 := by nlinarith
      exact Or.inr (Or.inr ⟨hx1_le, h2.le, by linarith⟩)
    · exact Or.inr (Or.inl ⟨by nlinarith, h2⟩)

private lemma common_root_le_neg_two {s₁ s₂ u₁ u₂ r : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs12 : s₁ * s₂ = 1)
    (hr_ne : r ≠ 0) (hr1 : r ^ 2 + u₁ * r + s₁ ^ 2 = 0) (hr2 : r ^ 2 + u₂ * r + s₂ ^ 2 = 0)
    (hbad : ¬ (-2 * s₁ ≤ u₁ ∧ -2 * s₂ ≤ u₂)) :
    0 < r ∧ u₁ ≤ -2 * s₁ ∧ u₂ ≤ -2 * s₂ ∧ u₁ * s₂ ≤ -2 ∧ u₂ * s₁ ≤ -2 := by
  have hr_pos : 0 < r := by
    by_contra hr_le
    push Not at hr_le
    have hr_neg : r < 0 := lt_of_le_of_ne hr_le hr_ne
    have hu1_pos : -2 * s₁ ≤ u₁ := by
      have hu1_lt0 : u₁ * r < 0 := by linarith [hr1, show 0 < r ^ 2 + s₁ ^ 2 by positivity]
      have hu1_gt0 : 0 < u₁ := by
        by_contra hle; push Not at hle
        linarith [mul_nonneg_of_nonpos_of_nonpos hle hr_neg.le]
      linarith
    have hu2_pos : -2 * s₂ ≤ u₂ := by
      have hu2_lt0 : u₂ * r < 0 := by linarith [hr2, show 0 < r ^ 2 + s₂ ^ 2 by positivity]
      have hu2_gt0 : 0 < u₂ := by
        by_contra hle; push Not at hle
        linarith [mul_nonneg_of_nonpos_of_nonpos hle hr_neg.le]
      linarith
    exact hbad ⟨hu1_pos, hu2_pos⟩
  have hu1_le : u₁ ≤ -2 * s₁ := by
    have h2 : (-u₁) * r ≥ 2 * r * s₁ := by
      calc (-u₁) * r = r ^ 2 + s₁ ^ 2 := by linear_combination -hr1
        _ = (r - s₁) ^ 2 + 2 * r * s₁ := by ring
        _ ≥ 2 * r * s₁ := by linarith [sq_nonneg (r - s₁)]
    have : 0 ≤ -u₁ - 2 * s₁ :=
      nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (-u₁ - 2 * s₁) * r) hr_pos
    linarith
  have hu2_le : u₂ ≤ -2 * s₂ := by
    have h2 : (-u₂) * r ≥ 2 * r * s₂ := by
      calc (-u₂) * r = r ^ 2 + s₂ ^ 2 := by linear_combination -hr2
        _ = (r - s₂) ^ 2 + 2 * r * s₂ := by ring
        _ ≥ 2 * r * s₂ := by linarith [sq_nonneg (r - s₂)]
    have : 0 ≤ -u₂ - 2 * s₂ :=
      nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (-u₂ - 2 * s₂) * r) hr_pos
    linarith
  have hx1_le : u₁ * s₂ ≤ -2 := by
    calc u₁ * s₂ ≤ (-2 * s₁) * s₂ := mul_le_mul_of_nonneg_right hu1_le hs₂.le
      _ = -2 * (s₁ * s₂) := by ring
      _ = -2 := by rw [hs12]; ring
  have hx2_le : u₂ * s₁ ≤ -2 := by
    calc u₂ * s₁ ≤ (-2 * s₂) * s₁ := mul_le_mul_of_nonneg_right hu2_le hs₁.le
      _ = -2 * (s₁ * s₂) := by ring
      _ = -2 := by rw [hs12]; ring
  exact ⟨hr_pos, hu1_le, hu2_le, hx1_le, hx2_le⟩

private lemma normQuartic_nonneg_of_cond_aux {b c d : ℝ} (hcond : normQuarticCond b c d) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 4 + 4 * b * t ^ 3 + 6 * c * t ^ 2 + 4 * d * t + 1 := by
  rcases hcond with ⟨hdisc, hbd_pos⟩ | ⟨hd_nonneg, hb_nonneg, hc_ge⟩ |
      ⟨hdisc, hbd_abs, hsub⟩
  · intro t ht
    by_contra hneg
    push Not at hneg
    obtain ⟨s₁, s₂, u₁, u₂, hs₁, hs₂, hs12, hb, hc, hd⟩ := ferrari_factor b c d
    have hpoly := normQuartic_poly_factor hs12 hb hc hd t
    rw [hpoly] at hneg
    have hdisc_eq := normQuartic_disc_factor_eq hs12 hb hc hd
    rw [hdisc_eq] at hdisc
    have h4bd_plus : 4 * (b + d) = (s₁ + s₂) * (u₁ * s₂ + u₂ * s₁) :=
      (normQuartic_param_identities hs12 hb hc hd).1
    have hx_sum_pos : 0 < u₁ * s₂ + u₂ * s₁ :=
      pos_of_mul_pos_right (by linarith : 0 < (s₁ + s₂) * (u₁ * s₂ + u₂ * s₁)) (add_pos hs₁ hs₂).le
    have hq_nonneg : ∀ {s u : ℝ}, 0 < s → -2 * s ≤ u →
        ∀ r : ℝ, 0 ≤ r → 0 ≤ r ^ 2 + u * r + s ^ 2 := by
      intro s u _ hu r hr
      have hdecomp : r ^ 2 + u * r + s ^ 2 = (r - s) ^ 2 + (u + 2 * s) * r := by ring
      rw [hdecomp]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hr)
    have h_either_neg : (t ^ 2 + u₁ * t + s₁ ^ 2 < 0 ∧ 0 < t ^ 2 + u₂ * t + s₂ ^ 2) ∨
        (t ^ 2 + u₂ * t + s₂ ^ 2 < 0 ∧ 0 < t ^ 2 + u₁ * t + s₁ ^ 2) := by
      rcases lt_or_gt_of_ne (show t ^ 2 + u₁ * t + s₁ ^ 2 ≠ 0 by
          intro h0; rw [h0, zero_mul] at hneg; exact lt_irrefl 0 hneg) with h1 | h1
      · left; exact ⟨h1, pos_of_mul_neg_right hneg h1.le⟩
      · right; exact ⟨neg_of_mul_neg_right hneg h1.le, h1⟩
    have h_one_lt : u₁ < -2 * s₁ ∨ u₂ < -2 * s₂ := by
      rcases h_either_neg with ⟨ht1, _⟩ | ⟨ht2, _⟩
      · left; by_contra hge; push Not at hge
        exact absurd (hq_nonneg hs₁ hge t ht) (not_le_of_gt ht1)
      · right; by_contra hge; push Not at hge
        exact absurd (hq_nonneg hs₂ hge t ht) (not_le_of_gt ht2)
    by_cases hres : (s₁ ^ 2 - s₂ ^ 2) ^ 2 + (u₁ - u₂) * (u₁ * s₂ ^ 2 - u₂ * s₁ ^ 2) = 0
    · rcases resultant_vanish_cases hs₁ hs₂ hs12 hres with ⟨rfl, rfl⟩ |
          ⟨_, _, r, hr_ne, hr1, hr2⟩
      · linarith [mul_self_nonneg (t ^ 2 + u₁ * t + s₁ ^ 2)]
      · obtain ⟨_, _, _, hx1_le, hx2_le⟩ :=
          common_root_le_neg_two hs₁ hs₂ hs12 hr_ne hr1 hr2
            (fun ⟨h1, h2⟩ ↦ by rcases h_one_lt with h | h <;> linarith)
        linarith
    · have hres_pos : 0 < ((s₁ ^ 2 - s₂ ^ 2) ^ 2 + (u₁ - u₂) * (u₁ * s₂ ^ 2 - u₂ * s₁ ^ 2)) ^ 2 :=
        sq_pos_of_ne_zero hres
      have hprod_nonpos : (u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have h27 : 0 < 27 * ((u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2)) :=
          mul_pos (by norm_num) hpos
        have hdisc_pos : 0 < 27 * (u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2) *
            ((s₁ ^ 2 - s₂ ^ 2) ^ 2 + (u₁ - u₂) * (u₁ * s₂ ^ 2 - u₂ * s₁ ^ 2)) ^ 2 := by
          rw [mul_assoc 27]
          exact mul_pos h27 hres_pos
        linarith
      rcases h_one_lt with h1 | h2
      · have h1_pos : 0 < u₁ ^ 2 - 4 * s₁ ^ 2 := by
          have : (2 * s₁) ^ 2 < (-u₁) ^ 2 := sq_lt_sq.mpr
            (by rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]; linarith)
          linarith [show (2 * s₁) ^ 2 = 4 * s₁ ^ 2 by ring, show (-u₁) ^ 2 = u₁ ^ 2 by ring]
        have h2_le : u₂ ^ 2 - 4 * s₂ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hprod_nonpos h1_pos
        have hu2_abs : |u₂| ≤ 2 * s₂ := by
          have hsq : u₂ ^ 2 ≤ (2 * s₂) ^ 2 := by linarith [show (2 * s₂) ^ 2 = 4 * s₂ ^ 2 by ring]
          simpa [abs_of_pos (by positivity : 0 < 2 * s₂)] using sq_le_sq.mp hsq
        have hu2_ge : -2 * s₂ ≤ u₂ := by linarith [(abs_le.mp hu2_abs).1]
        have hu2_le : u₂ ≤ 2 * s₂ := (abs_le.mp hu2_abs).2
        have hq2_nonneg := hq_nonneg hs₂ hu2_ge t ht
        rcases h_either_neg with ⟨_, _⟩ | ⟨ht2, _⟩
        · have hx1 : u₁ * s₂ < -2 := by
            calc u₁ * s₂ < (-2 * s₁) * s₂ := mul_lt_mul_of_pos_right h1 hs₂
              _ = -2 * (s₁ * s₂) := by ring
              _ = -2 := by rw [hs12]; ring
          have hx2 : u₂ * s₁ ≤ 2 := by
            calc u₂ * s₁ ≤ (2 * s₂) * s₁ := mul_le_mul_of_nonneg_right hu2_le hs₁.le
              _ = 2 * (s₁ * s₂) := by ring
              _ = 2 := by rw [hs12]; ring
          linarith
        · linarith
      · have h2_pos : 0 < u₂ ^ 2 - 4 * s₂ ^ 2 := by
          have : (2 * s₂) ^ 2 < (-u₂) ^ 2 := sq_lt_sq.mpr
            (by rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]; linarith)
          linarith [show (2 * s₂) ^ 2 = 4 * s₂ ^ 2 by ring, show (-u₂) ^ 2 = u₂ ^ 2 by ring]
        have h1_le : u₁ ^ 2 - 4 * s₁ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hprod_nonpos h2_pos
        have hu1_abs : |u₁| ≤ 2 * s₁ := by
          have hsq : u₁ ^ 2 ≤ (2 * s₁) ^ 2 := by linarith [show (2 * s₁) ^ 2 = 4 * s₁ ^ 2 by ring]
          simpa [abs_of_pos (by positivity : 0 < 2 * s₁)] using sq_le_sq.mp hsq
        have hu1_ge : -2 * s₁ ≤ u₁ := by linarith [(abs_le.mp hu1_abs).1]
        have hu1_le : u₁ ≤ 2 * s₁ := (abs_le.mp hu1_abs).2
        have hq1_nonneg := hq_nonneg hs₁ hu1_ge t ht
        rcases h_either_neg with ⟨ht1, _⟩ | ⟨_, _⟩
        · linarith
        · have hx2 : u₂ * s₁ < -2 := by
            calc u₂ * s₁ < (-2 * s₂) * s₁ := mul_lt_mul_of_pos_right h2 hs₁
              _ = -2 * (s₁ * s₂) := by ring
              _ = -2 := by rw [hs12]; ring
          have hx1 : u₁ * s₂ ≤ 2 := by
            calc u₁ * s₂ ≤ (2 * s₁) * s₂ := mul_le_mul_of_nonneg_right hu1_le hs₂.le
              _ = 2 * (s₁ * s₂) := by ring
              _ = 2 := by rw [hs12]; ring
          linarith
  · intro t ht
    have hid : t ^ 4 + 4 * b * t ^ 3 + 6 * c * t ^ 2 + 4 * d * t + 1 =
        (t ^ 2 - 1) ^ 2 + 4 * b * t ^ 3 + 2 * (3 * c + 1) * t ^ 2 + 4 * d * t := by ring
    rw [hid]
    have h1 : 0 ≤ (t ^ 2 - 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 4 * b * t ^ 3 := by positivity
    have h3 : 0 ≤ 2 * (3 * c + 1) * t ^ 2 := by positivity
    have h4 : 0 ≤ 4 * d * t := by positivity
    linarith
  · have h6c2_nonneg : 0 ≤ 6 * c + 2 := by
      rcases hsub with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;> linarith
    have hbd_diff_sq : (b - d) ^ 2 ≤ 6 * c + 2 := by
      rw [← Real.sq_sqrt h6c2_nonneg]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
    intro t ht
    obtain ⟨s₁, s₂, u₁, u₂, hs₁, hs₂, hs12, hb, hc, hd⟩ := ferrari_factor b c d
    rw [normQuartic_poly_factor hs12 hb hc hd t]
    have hq_nonneg : ∀ {s u : ℝ}, 0 < s → -2 * s ≤ u →
        0 ≤ t ^ 2 + u * t + s ^ 2 := by
      intro s u _ hu
      have hdecomp : t ^ 2 + u * t + s ^ 2 = (t - s) ^ 2 + (u + 2 * s) * t := by ring
      rw [hdecomp]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) ht)
    by_cases hgood : -2 * s₁ ≤ u₁ ∧ -2 * s₂ ≤ u₂
    · exact mul_nonneg (hq_nonneg hs₁ hgood.1) (hq_nonneg hs₂ hgood.2)
    · have hdisc_eq := normQuartic_disc_factor_eq hs12 hb hc hd
      rw [hdisc_eq] at hdisc
      obtain ⟨h4bd_plus, _, h6c2p, _, _, hid1, hid2, hsq1, hsq2⟩ :=
        normQuartic_param_identities hs12 hb hc hd
      set x₁ : ℝ := u₁ * s₂
      set x₂ : ℝ := u₂ * s₁
      set w : ℝ := s₁ - s₂
      have hs_pos : 0 < s₁ + s₂ := add_pos hs₁ hs₂
      by_cases hres : (s₁ ^ 2 - s₂ ^ 2) ^ 2 + (u₁ - u₂) * (u₁ * s₂ ^ 2 - u₂ * s₁ ^ 2) = 0
      · rcases resultant_vanish_cases hs₁ hs₂ hs12 hres with ⟨rfl, rfl⟩ |
            ⟨hne_s, _, r, hr_ne, hr1, hr2⟩
        · exact mul_self_nonneg _
        · obtain ⟨_, hu1_le, hu2_le, hx1_le', hx2_le'⟩ :=
            common_root_le_neg_two hs₁ hs₂ hs12 hr_ne hr1 hr2 hgood
          have hnot_both_eq : ¬ (x₁ = -2 ∧ x₂ = -2) := by
            rintro ⟨hx1_eq, hx2_eq⟩
            have hu1_eq : u₁ = -2 * s₁ := by
              calc u₁ = u₁ * (s₂ * s₁) := by rw [mul_comm s₂ s₁, hs12, mul_one]
                _ = x₁ * s₁ := by ring
                _ = -2 * s₁ := by rw [hx1_eq]
            have hu2_eq : u₂ = -2 * s₂ := by
              calc u₂ = u₂ * (s₁ * s₂) := by rw [hs12, mul_one]
                _ = x₂ * s₂ := by ring
                _ = -2 * s₂ := by rw [hx2_eq]
            have hr_eq1 : (r - s₁) ^ 2 = 0 := by
              rw [hu1_eq] at hr1; linear_combination hr1
            have hr_eq2 : (r - s₂) ^ 2 = 0 := by
              rw [hu2_eq] at hr2; linear_combination hr2
            exact hne_s ((sub_eq_zero.mp (sq_eq_zero_iff.mp hr_eq1)).symm.trans
              (sub_eq_zero.mp (sq_eq_zero_iff.mp hr_eq2)))
          have hx_sum_lt : x₁ + x₂ < -4 := by
            by_cases hx1_eq : x₁ = -2
            · have : x₂ < -2 := lt_of_le_of_ne hx2_le' fun h ↦ hnot_both_eq ⟨hx1_eq, h⟩
              linarith
            · have : x₁ < -2 := lt_of_le_of_ne hx1_le' hx1_eq
              linarith
          exact False.elim (neg_neg_contra_branch3 hs_pos h4bd_plus h6c2p hid2 hsub
            hx1_le' hx2_le' hx_sum_lt fun hw0 _ ↦ hne_s (by dsimp only [w] at hw0; linarith))
      · have hres_pos : 0 < ((s₁ ^ 2 - s₂ ^ 2) ^ 2 + (u₁ - u₂) * (u₁ * s₂ ^ 2 - u₂ * s₁ ^ 2)) ^ 2 :=
          sq_pos_of_ne_zero hres
        have hprod_nonneg : 0 ≤ (u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2) := by
          by_contra hneg
          push Not at hneg
          have h27 : 27 * ((u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2)) < 0 := by linarith
          have hdisc_neg : 27 * (u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2) *
              ((s₁ ^ 2 - s₂ ^ 2) ^ 2 + (u₁ - u₂) * (u₁ * s₂ ^ 2 - u₂ * s₁ ^ 2)) ^ 2 < 0 := by
            rw [mul_assoc 27]
            exact mul_neg_of_neg_of_pos h27 hres_pos
          linarith
        have hx_prod_nonneg : 0 ≤ (x₁ ^ 2 - 4) * (x₂ ^ 2 - 4) := by
          have hs1_pos : 0 < s₁ ^ 2 := sq_pos_of_pos hs₁
          have hs2_pos : 0 < s₂ ^ 2 := sq_pos_of_pos hs₂
          have heq : (u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2) =
              (s₁ ^ 2 * s₂ ^ 2) * ((x₁ ^ 2 - 4) * (x₂ ^ 2 - 4)) := by
            rw [hsq1, hsq2]; ring
          rw [heq] at hprod_nonneg
          exact nonneg_of_mul_nonneg_right hprod_nonneg (mul_pos hs1_pos hs2_pos)
        have h_one_x_lt : x₁ < -2 ∨ x₂ < -2 := by
          by_contra hno
          push Not at hno
          have hu1_ge : -2 * s₁ ≤ u₁ := by
            calc -2 * s₁ ≤ x₁ * s₁ := mul_le_mul_of_nonneg_right hno.1 hs₁.le
              _ = u₁ * (s₁ * s₂) := by ring
              _ = u₁ := by rw [hs12, mul_one]
          have hu2_ge : -2 * s₂ ≤ u₂ := by
            calc -2 * s₂ ≤ x₂ * s₂ := mul_le_mul_of_nonneg_right hno.2 hs₂.le
              _ = u₂ * (s₁ * s₂) := by ring
              _ = u₂ := by rw [hs12, mul_one]
          exact hgood ⟨hu1_ge, hu2_ge⟩
        exfalso
        rcases prod_sq_sub_four_cases hx_prod_nonneg h_one_x_lt with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hx1_le', hx2_le', hx_sum_lt⟩
        · exact opp_sign_contra_branch3 hbd_diff_sq hid1 h1 h2
        · have hid1' : 16 * (6 * c + 2 - (b - d) ^ 2) =
              (-w) ^ 2 * (16 - (x₂ - x₁) ^ 2) + 16 * (4 + x₂ * x₁) := by
            calc 16 * (6 * c + 2 - (b - d) ^ 2)
                = w ^ 2 * (16 - (x₁ - x₂) ^ 2) + 16 * (4 + x₁ * x₂) := hid1
              _ = (-w) ^ 2 * (16 - (x₂ - x₁) ^ 2) + 16 * (4 + x₂ * x₁) := by ring
          exact opp_sign_contra_branch3 hbd_diff_sq hid1' h2 h1
        · exact neg_neg_contra_branch3 hs_pos h4bd_plus h6c2p hid2 hsub
            hx1_le' hx2_le' hx_sum_lt fun hw0 hxeq ↦ by
              have hs_eq : s₁ = s₂ := by dsimp only [w] at hw0; linarith
              have hu_eq : u₁ * s₂ = u₂ * s₁ := hxeq
              rw [hs_eq] at hu_eq
              have hu12_eq : u₁ = u₂ := mul_right_cancel₀ hs₂.ne' hu_eq
              rw [hs_eq, hu12_eq, sub_self] at hres
              norm_num at hres

private lemma nonneg_quads_or_double_of_prod_nonneg {s₁ s₂ u₁ u₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t ^ 2 + u₁ * t + s₁ ^ 2) * (t ^ 2 + u₂ * t + s₂ ^ 2)) :
    (s₁ = s₂ ∧ u₁ = u₂) ∨ (-2 * s₁ ≤ u₁ ∧ -2 * s₂ ≤ u₂) := by
  by_cases hgood : -2 * s₁ ≤ u₁ ∧ -2 * s₂ ≤ u₂
  · exact Or.inr hgood
  · left
    have hcases : u₁ < -2 * s₁ ∨ u₂ < -2 * s₂ := by
      by_contra hno
      push Not at hno
      exact hgood hno
    have hsame : ∀ {sa sb ua ub : ℝ}, 0 < sa → 0 < sb → ua < -2 * sa →
        (∀ t : ℝ, 0 ≤ t → 0 ≤ (t ^ 2 + ua * t + sa ^ 2) * (t ^ 2 + ub * t + sb ^ 2)) →
        sa = sb ∧ ua = ub := by
      intro sa sb ua ub hsa hsb hua hp
      have hua_sq : 4 * sa ^ 2 ≤ ua ^ 2 := by nlinarith
      obtain ⟨r₁, r₂, hprod, hsum, hsign, hfac⟩ := quad_factor_real hsa hua_sq
      have hr_pos : 0 < r₁ ∧ 0 < r₂ := by
        rcases hsign with h | ⟨h1, _⟩
        · exact h
        · exfalso; linarith
      have hr_ne : r₁ ≠ r₂ := by
        intro heq; rw [heq] at hprod hsum
        have : ua ^ 2 = 4 * sa ^ 2 := by nlinarith
        nlinarith
      have hroot_other : ∀ r : ℝ, 0 < r → (r ^ 2 + ua * r + sa ^ 2 = 0) →
          r ≠ sa ^ 2 / r → r ^ 2 + ub * r + sb ^ 2 = 0 := by
        intro r hr hr0 hne_r
        by_contra hnz
        let r_other := sa ^ 2 / r
        have hfac' : ∀ t, t ^ 2 + ua * t + sa ^ 2 = (t - r) * (t - r_other) := by
          intro t
          dsimp only [r_other]
          have hmul : r * (sa ^ 2 / r) = sa ^ 2 := mul_div_cancel₀ _ hr.ne'
          have hlin : r + sa ^ 2 / r = -ua := by
            have hmul2 : r * (r + sa ^ 2 / r) = r ^ 2 + sa ^ 2 := by
              calc
                r * (r + sa ^ 2 / r) = r ^ 2 + r * (sa ^ 2 / r) := by ring
                _ = r ^ 2 + sa ^ 2 := by rw [hmul]
            have hmul3 : r * (-ua) = r ^ 2 + sa ^ 2 := by linarith
            exact mul_left_cancel₀ hr.ne' (hmul2.trans hmul3.symm)
          calc
            t ^ 2 + ua * t + sa ^ 2 = t ^ 2 - (r + sa ^ 2 / r) * t + r * (sa ^ 2 / r) := by
              rw [hlin, hmul]; ring
            _ = (t - r) * (t - sa ^ 2 / r) := by ring
        have hq_cont : Continuous (fun t : ℝ ↦ (t - r_other) * (t ^ 2 + ub * t + sb ^ 2)) :=
          (continuous_id.sub continuous_const).mul
            (((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add continuous_const)
        let val : ℝ := (r - r_other) * (r ^ 2 + ub * r + sb ^ 2)
        have hval_ne : val ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne_r) hnz
        have hnhds : ∀ᶠ t in nhds r,
            0 < ((t - r_other) * (t ^ 2 + ub * t + sb ^ 2)) * val := by
          have hlim : ContinuousAt
              (fun t : ℝ ↦ ((t - r_other) * (t ^ 2 + ub * t + sb ^ 2)) * val) r :=
            (hq_cont.mul continuous_const).continuousAt
          have hpos_at : 0 < ((r - r_other) * (r ^ 2 + ub * r + sb ^ 2)) * val := by
            change 0 < val * val
            exact mul_self_pos.mpr hval_ne
          exact hlim.eventually (Ioi_mem_nhds hpos_at)
        rw [Metric.eventually_nhds_iff] at hnhds
        obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
        let ε : ℝ := min (r / 2) (δ / 2)
        have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
        have hpick : ∀ t : ℝ, dist t r < δ → 0 ≤ t →
            0 ≤ (t - r) * ((t - r_other) * (t ^ 2 + ub * t + sb ^ 2)) := by
          intro t _ ht_nonneg
          have hp_t := hp t ht_nonneg
          rw [hfac' t] at hp_t
          linarith
        rcases lt_or_gt_of_ne hval_ne with hval_neg | hval_pos
        · have ht_mem : dist (r + ε) r < δ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
            exact (min_le_right _ _).trans_lt (by linarith)
          have hpos_prod := hδ ht_mem
          have hneg_factor : (r + ε - r_other) * ((r + ε) ^ 2 + ub * (r + ε) + sb ^ 2) < 0 := by
            nlinarith
          have hp_t := hpick (r + ε) ht_mem (by linarith)
          nlinarith
        · have ht_mem : dist (r - ε) r < δ := by
            rw [Real.dist_eq, show (r - ε) - r = -ε by ring, abs_neg, abs_of_pos hε_pos]
            exact (min_le_right _ _).trans_lt (by linarith)
          have hpos_prod := hδ ht_mem
          have hpos_factor : 0 < (r - ε - r_other) * ((r - ε) ^ 2 + ub * (r - ε) + sb ^ 2) := by
            nlinarith
          have hp_t := hpick (r - ε) ht_mem (by linarith [min_le_left (r / 2) (δ / 2)])
          nlinarith
      have hr1_root_a : r₁ ^ 2 + ua * r₁ + sa ^ 2 = 0 := by
        have := hfac r₁; simp only [sub_self, zero_mul] at this; exact this
      have hr2_root_a : r₂ ^ 2 + ua * r₂ + sa ^ 2 = 0 := by
        have := hfac r₂; simp only [sub_self, mul_zero] at this; exact this
      have hr1_other_eq : sa ^ 2 / r₁ = r₂ := by
        rw [← hprod, mul_div_cancel_left₀ _ hr_pos.1.ne']
      have hr2_other_eq : sa ^ 2 / r₂ = r₁ := by
        rw [← hprod, mul_div_cancel_right₀ _ hr_pos.2.ne']
      have hr1_root_b : r₁ ^ 2 + ub * r₁ + sb ^ 2 = 0 :=
        hroot_other r₁ hr_pos.1 hr1_root_a (by rw [hr1_other_eq]; exact hr_ne)
      have hr2_root_b : r₂ ^ 2 + ub * r₂ + sb ^ 2 = 0 :=
        hroot_other r₂ hr_pos.2 hr2_root_a (by rw [hr2_other_eq]; exact hr_ne.symm)
      have hdiff : (r₁ ^ 2 + ub * r₁ + sb ^ 2) - (r₂ ^ 2 + ub * r₂ + sb ^ 2) = 0 := by linarith
      have hub_eq : (r₁ - r₂) * (r₁ + r₂ + ub) = 0 := by linarith
      have hub_sum : ub = -(r₁ + r₂) := by
        have := (mul_eq_zero.mp hub_eq).resolve_left (sub_ne_zero.mpr hr_ne)
        linarith
      have hua_eq_ub : ua = ub := by linarith
      have hsb_sq : sb ^ 2 = sa ^ 2 := by
        have h1 : r₁ ^ 2 + ub * r₁ + sb ^ 2 = 0 := hr1_root_b
        have h2 : r₁ ^ 2 + ua * r₁ + sa ^ 2 = 0 := hr1_root_a
        rw [← hua_eq_ub] at h1
        linarith
      have hsa_eq_sb : sa = sb := by nlinarith
      exact ⟨hsa_eq_sb, hua_eq_ub⟩
    rcases hcases with h1 | h2
    · exact hsame hs₁ hs₂ h1 hnonneg
    · have hnonneg' : ∀ t : ℝ, 0 ≤ t →
          0 ≤ (t ^ 2 + u₂ * t + s₂ ^ 2) * (t ^ 2 + u₁ * t + s₁ ^ 2) := fun t ht ↦ by
        rw [mul_comm]; exact hnonneg t ht
      obtain ⟨hs_eq, hu_eq⟩ := hsame hs₂ hs₁ h2 hnonneg'
      exact ⟨hs_eq.symm, hu_eq.symm⟩

private lemma branch3_of_box_helper {b c d s₁ s₂ u₁ u₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs12 : s₁ * s₂ = 1)
    (hb : 4 * b = u₁ + u₂)
    (hc : 6 * c = s₁ ^ 2 + s₂ ^ 2 + u₁ * u₂)
    (hd : 4 * d = u₁ * s₂ ^ 2 + u₂ * s₁ ^ 2)
    (hdisc_ge : 0 ≤ normQuarticDisc b c d)
    (hx1_lo : -2 ≤ u₁ * s₂) (hx1_hi : u₁ * s₂ ≤ 2)
    (hx2_lo : -2 ≤ u₂ * s₁) (hx2_hi : u₂ * s₁ ≤ 2) :
    normQuarticCond b c d := by
  obtain ⟨h4bd_plus, _, h6c2p, h6c2m, _, hid1, hid2, _, _⟩ :=
    normQuartic_param_identities hs12 hb hc hd
  set x₁ : ℝ := u₁ * s₂
  set x₂ : ℝ := u₂ * s₁
  set w : ℝ := s₁ - s₂
  have h6c2p_nonneg : 0 ≤ 6 * c + 2 := by
    rw [h6c2p]
    have h1 : 0 ≤ 4 + x₁ * x₂ := by nlinarith
    nlinarith [sq_nonneg w]
  have hbd_diff_sq : (b - d) ^ 2 ≤ 6 * c + 2 := by
    have h1 : (x₁ - x₂) ^ 2 ≤ 16 := by nlinarith
    have h2 : 0 ≤ 4 + x₁ * x₂ := by nlinarith
    nlinarith [sq_nonneg w]
  refine Or.inr (Or.inr ⟨hdisc_ge, ?_, ?_⟩)
  · have h1 := Real.sqrt_le_sqrt hbd_diff_sq
    rwa [Real.sqrt_sq_eq_abs] at h1
  · by_cases hc1 : c ≤ 1
    · exact Or.inl ⟨by linarith, by linarith⟩
    · push Not at hc1
      right
      refine ⟨hc1, ?_⟩
      have h6c2m_nonneg : 0 ≤ 6 * c - 2 := by linarith
      by_cases hbd_nonneg : 0 ≤ b + d
      · linarith [Real.sqrt_nonneg (6 * c - 2)]
      · push Not at hbd_nonneg
        have hs_pos : 0 < s₁ + s₂ := add_pos hs₁ hs₂
        have hsum_neg : x₁ + x₂ < 0 :=
          neg_of_mul_neg_right (by linarith [h4bd_plus] : (s₁ + s₂) * (x₁ + x₂) < 0) hs_pos.le
        have hw_gt : 4 - x₁ * x₂ < w ^ 2 := by linarith [h6c2m]
        have hsum_sq_le : (x₁ + x₂) ^ 2 ≤ 16 := by
          calc (x₁ + x₂) ^ 2 ≤ 4 ^ 2 := sq_le_sq.mpr (by
                rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
                exact abs_le.mpr ⟨by linarith, by linarith⟩)
            _ = 16 := by norm_num
        have h0 : 0 ≤ 16 - (x₁ + x₂) ^ 2 := by linarith
        have hlower : (4 - x₁ * x₂) * (16 - (x₁ + x₂) ^ 2) - 4 * (x₁ - x₂) ^ 2 ≤
            w ^ 2 * (16 - (x₁ + x₂) ^ 2) - 4 * (x₁ - x₂) ^ 2 :=
          sub_le_sub_right (mul_le_mul_of_nonneg_right hw_gt.le h0) _
        have h_alg : 4 * ((4 - x₁ * x₂) * (16 - (x₁ + x₂) ^ 2) - 4 * (x₁ - x₂) ^ 2) =
            (16 - (x₁ + x₂) ^ 2) ^ 2 - (x₁ + x₂) ^ 2 * (x₁ - x₂) ^ 2 := by
          ring
        have hv_sq : (x₁ - x₂) ^ 2 ≤ (4 + (x₁ + x₂)) ^ 2 := by
          have hpos : 0 ≤ 4 * ((2 + x₁) * (2 + x₂)) :=
            mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
          have h4eq : 4 * ((2 + x₁) * (2 + x₂)) =
              (4 + (x₁ + x₂)) ^ 2 - (x₁ - x₂) ^ 2 := by ring
          linarith
        have hu_sq : 0 ≤ (x₁ + x₂) ^ 2 := sq_nonneg _
        have h2u_nonneg : 0 ≤ 2 - (x₁ + x₂) := by linarith
        have hprod_le : (x₁ + x₂) ^ 2 * (x₁ - x₂) ^ 2 ≤
            (x₁ + x₂) ^ 2 * (4 + (x₁ + x₂)) ^ 2 :=
          mul_le_mul_of_nonneg_left hv_sq hu_sq
        have hdiff_factor : (16 - (x₁ + x₂) ^ 2) ^ 2 -
            (x₁ + x₂) ^ 2 * (4 + (x₁ + x₂)) ^ 2 =
            8 * (4 + (x₁ + x₂)) ^ 2 * (2 - (x₁ + x₂)) := by
          ring
        have hpos_rhs : 0 ≤ 8 * (4 + (x₁ + x₂)) ^ 2 * (2 - (x₁ + x₂)) :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h2u_nonneg
        have hbd_sq : (b + d) ^ 2 ≤ 6 * c - 2 := by
          have hstep1 : 0 ≤ (4 - x₁ * x₂) * (16 - (x₁ + x₂) ^ 2) - 4 * (x₁ - x₂) ^ 2 := by
            linarith [h_alg, hprod_le, hdiff_factor, hpos_rhs]
          have hstep2 : 0 ≤ w ^ 2 * (16 - (x₁ + x₂) ^ 2) - 4 * (x₁ - x₂) ^ 2 :=
            hstep1.trans hlower
          linarith [hid2]
        have hsqrt := Real.sqrt_le_sqrt hbd_sq
        rw [Real.sqrt_sq_eq_abs, abs_of_neg hbd_nonneg] at hsqrt
        linarith

private lemma normQuartic_cond_of_nonneg {b c d : ℝ}
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 4 + 4 * b * t ^ 3 + 6 * c * t ^ 2 + 4 * d * t + 1) :
    normQuarticCond b c d := by
  by_cases hbr2 : 0 ≤ d ∧ 0 ≤ b ∧ 0 ≤ 3 * c + 1
  · exact Or.inr (Or.inl hbr2)
  · obtain ⟨s₁, s₂, u₁, u₂, hs₁, hs₂, hs12, hb, hc, hd⟩ := ferrari_factor b c d
    have hfac_nonneg : ∀ t : ℝ, 0 ≤ t →
        0 ≤ (t ^ 2 + u₁ * t + s₁ ^ 2) * (t ^ 2 + u₂ * t + s₂ ^ 2) := fun t ht ↦ by
      rw [← normQuartic_poly_factor hs12 hb hc hd t]
      exact hnonneg t ht
    have hdisc_eq := normQuartic_disc_factor_eq hs12 hb hc hd
    obtain ⟨h4bd_plus, _, h6c2p, _, _, _, _, hsq1, hsq2⟩ :=
      normQuartic_param_identities hs12 hb hc hd
    set x₁ : ℝ := u₁ * s₂
    set x₂ : ℝ := u₂ * s₁
    set w : ℝ := s₁ - s₂
    rcases nonneg_quads_or_double_of_prod_nonneg hs₁ hs₂ hfac_nonneg with
        ⟨rfl, rfl⟩ | ⟨hu₁, hu₂⟩
    · have hs1_eq : s₁ = 1 := by
        have h1 := congrArg Real.sqrt hs12
        rwa [Real.sqrt_mul_self hs₁.le, Real.sqrt_one] at h1
      have hdisc0 : normQuarticDisc b c d = 0 := by
        rw [hdisc_eq]
        have hz : (s₁ ^ 2 - s₁ ^ 2) ^ 2 + (u₁ - u₁) * (u₁ * s₁ ^ 2 - u₁ * s₁ ^ 2) = 0 := by ring
        rw [hz]
        norm_num
      have hb_val : 2 * b = u₁ := by linarith
      have hd_val : 2 * d = u₁ := by rw [hs1_eq] at hd; linarith
      have hbd_eq : b = d := by linarith
      have hc_val : 6 * c = 2 + u₁ ^ 2 := by rw [hs1_eq] at hc; linarith
      have hu1_nn : 0 ≤ u₁ ^ 2 := sq_nonneg u₁
      by_cases hu_pos : 0 ≤ u₁
      · exfalso; exact hbr2 ⟨by linarith, by linarith, by linarith⟩
      · push Not at hu_pos
        refine Or.inr (Or.inr ⟨hdisc0.ge, ?_, ?_⟩)
        · rw [hbd_eq, sub_self, abs_zero]
          exact Real.sqrt_nonneg _
        · by_cases hc1 : 3 * c ≤ 3
          · exact Or.inl ⟨by linarith, hc1⟩
          · push Not at hc1
            right
            refine ⟨by linarith, ?_⟩
            have hsq : 6 * c - 2 = (-(b + d)) ^ 2 := by
              calc 6 * c - 2 = u₁ ^ 2 := by linarith [hc_val]
                _ = (2 * b) ^ 2 := by rw [hb_val]
                _ = (-(b + d)) ^ 2 := by rw [hbd_eq]; ring
            rw [hsq, Real.sqrt_sq (by linarith)]
            linarith
    · have hx1_ge : -2 ≤ x₁ := by
        calc -2 = -2 * (s₁ * s₂) := by rw [hs12]; ring
          _ = (-2 * s₁) * s₂ := by ring
          _ ≤ u₁ * s₂ := mul_le_mul_of_nonneg_right hu₁ hs₂.le
      have hx2_ge : -2 ≤ x₂ := by
        calc -2 = -2 * (s₁ * s₂) := by rw [hs12]; ring
          _ = (-2 * s₂) * s₁ := by ring
          _ ≤ u₂ * s₁ := mul_le_mul_of_nonneg_right hu₂ hs₁.le
      by_cases hdisc_le : normQuarticDisc b c d ≤ 0
      · by_cases hbd_pos : 0 < d + b
        · exact Or.inl ⟨hdisc_le, hbd_pos⟩
        · push Not at hbd_pos
          have hs_pos : 0 < s₁ + s₂ := add_pos hs₁ hs₂
          have hx_sum_nonpos : x₁ + x₂ ≤ 0 :=
            nonpos_of_mul_nonpos_right
              (by linarith [h4bd_plus] : (s₁ + s₂) * (x₁ + x₂) ≤ 0) hs_pos
          have hx1_le2 : x₁ ≤ 2 := by linarith
          have hx2_le2 : x₂ ≤ 2 := by linarith
          have hx1_sq : x₁ ^ 2 - 4 ≤ 0 := by
            have habs : |x₁| ≤ 2 := abs_le.mpr ⟨hx1_ge, hx1_le2⟩
            have hsq : x₁ ^ 2 ≤ 2 ^ 2 :=
              sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)])
            linarith
          have hx2_sq : x₂ ^ 2 - 4 ≤ 0 := by
            have habs : |x₂| ≤ 2 := abs_le.mpr ⟨hx2_ge, hx2_le2⟩
            have hsq : x₂ ^ 2 ≤ 2 ^ 2 :=
              sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)])
            linarith
          have hprod_nonneg : 0 ≤ (u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2) := by
            rw [hsq1, hsq2]
            have h1 : 0 ≤ (x₁ ^ 2 - 4) * (x₂ ^ 2 - 4) :=
              mul_nonneg_of_nonpos_of_nonpos hx1_sq hx2_sq
            have h2 : 0 ≤ s₁ ^ 2 * s₂ ^ 2 := by positivity
            calc
              0 ≤ (s₁ ^ 2 * s₂ ^ 2) * ((x₁ ^ 2 - 4) * (x₂ ^ 2 - 4)) := mul_nonneg h2 h1
              _ = s₁ ^ 2 * (x₁ ^ 2 - 4) * (s₂ ^ 2 * (x₂ ^ 2 - 4)) := by ring
          have hdisc_nonneg : 0 ≤ normQuarticDisc b c d := by
            rw [hdisc_eq, mul_assoc 27]
            exact mul_nonneg (mul_nonneg (by norm_num) hprod_nonneg) (sq_nonneg _)
          exact branch3_of_box_helper hs₁ hs₂ hs12 hb hc hd hdisc_nonneg
            hx1_ge hx1_le2 hx2_ge hx2_le2
      · push Not at hdisc_le
        have hdisc_pos : 0 < normQuarticDisc b c d := hdisc_le
        rw [hdisc_eq] at hdisc_pos
        have hprod_pos : 0 < (u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2) := by
          by_contra hle
          push Not at hle
          have hsq : 0 ≤ ((s₁ ^ 2 - s₂ ^ 2) ^ 2 +
              (u₁ - u₂) * (u₁ * s₂ ^ 2 - u₂ * s₁ ^ 2)) ^ 2 := sq_nonneg _
          have hnp : 27 * (u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2) *
              ((s₁ ^ 2 - s₂ ^ 2) ^ 2 + (u₁ - u₂) * (u₁ * s₂ ^ 2 - u₂ * s₁ ^ 2)) ^ 2 ≤ 0 := by
            rw [mul_assoc 27]
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hle) hsq
          linarith
        have hx_prod_pos : 0 < (x₁ ^ 2 - 4) * (x₂ ^ 2 - 4) := by
          have hs12_pos : 0 < s₁ ^ 2 * s₂ ^ 2 := by positivity
          have heq : (u₁ ^ 2 - 4 * s₁ ^ 2) * (u₂ ^ 2 - 4 * s₂ ^ 2) =
              (s₁ ^ 2 * s₂ ^ 2) * ((x₁ ^ 2 - 4) * (x₂ ^ 2 - 4)) := by
            rw [hsq1, hsq2]
            ring
          rw [heq] at hprod_pos
          exact pos_of_mul_pos_right hprod_pos hs12_pos.le
        have hx_cases : (-2 < x₁ ∧ x₁ < 2 ∧ -2 < x₂ ∧ x₂ < 2) ∨ (2 < x₁ ∧ 2 < x₂) := by
          rcases lt_or_gt_of_ne (show x₁ ≠ 2 by
              intro h2; rw [h2] at hx_prod_pos; norm_num at hx_prod_pos) with hx1_lt2 | hx1_gt2
          · left
            have hx1_gt_m2 : -2 < x₁ := by
              rcases eq_or_lt_of_le hx1_ge with h | h
              · rw [← h] at hx_prod_pos; norm_num at hx_prod_pos
              · exact h
            have hx1_sq : x₁ ^ 2 - 4 < 0 := by
              have habs : |x₁| < 2 := abs_lt.mpr ⟨hx1_gt_m2, hx1_lt2⟩
              have hsq : x₁ ^ 2 < 2 ^ 2 :=
                sq_lt_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)])
              linarith
            have hx2_sq : x₂ ^ 2 - 4 < 0 := neg_of_mul_pos_right hx_prod_pos hx1_sq.le
            have hx2_abs : |x₂| < 2 := by
              have hsq : |x₂| < |(2 : ℝ)| := sq_lt_sq.mp (by linarith : x₂ ^ 2 < 2 ^ 2)
              rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsq
            exact ⟨hx1_gt_m2, hx1_lt2, (abs_lt.mp hx2_abs).1, (abs_lt.mp hx2_abs).2⟩
          · right
            have hx1_sq : 0 < x₁ ^ 2 - 4 := by
              have : 2 ^ 2 < x₁ ^ 2 := sq_lt_sq.mpr (by
                rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]
                exact hx1_gt2)
              linarith
            have hx2_sq : 0 < x₂ ^ 2 - 4 := pos_of_mul_pos_right hx_prod_pos hx1_sq.le
            have hx2_abs : 2 < |x₂| := by
              have hsq : |(2 : ℝ)| < |x₂| := sq_lt_sq.mp (by linarith : 2 ^ 2 < x₂ ^ 2)
              rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsq
            have hx2_pos : 2 < x₂ := by
              rcases le_or_gt 0 x₂ with h0 | h0
              · rwa [abs_of_nonneg h0] at hx2_abs
              · rw [abs_of_neg h0] at hx2_abs; linarith
            exact ⟨hx1_gt2, hx2_pos⟩
        rcases hx_cases with ⟨hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩ | ⟨hx1_gt, hx2_gt⟩
        · exact branch3_of_box_helper hs₁ hs₂ hs12 hb hc hd hdisc_le.le
            hx1_lo.le hx1_hi.le hx2_lo.le hx2_hi.le
        · exfalso
          have hu1_pos : 0 < u₁ := pos_of_mul_pos_left (by linarith : 0 < u₁ * s₂) hs₂.le
          have hu2_pos : 0 < u₂ := pos_of_mul_pos_left (by linarith : 0 < u₂ * s₁) hs₁.le
          have hb_pos : 0 < b := by linarith
          have hd_pos : 0 < d := by
            have : 0 < u₁ * s₂ ^ 2 + u₂ * s₁ ^ 2 := by positivity
            linarith
          have hc_pos : 0 < 3 * c + 1 := by
            have : 0 < x₁ * x₂ := mul_pos (by linarith) (by linarith)
            have : 0 ≤ w ^ 2 := sq_nonneg w
            linarith [h6c2p]
          exact hbr2 ⟨hd_pos.le, hb_pos.le, hc_pos.le⟩

private lemma normQuartic_iff_normQuarticCond (b c d : ℝ) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 4 + 4 * b * t ^ 3 + 6 * c * t ^ 2 + 4 * d * t + 1) ↔
      normQuarticCond b c d :=
  ⟨normQuartic_cond_of_nonneg, normQuartic_nonneg_of_cond_aux⟩

private lemma quartic_scale_cond_iff {t0 t1 t2 t3 t4 α β b c d : ℝ}
    (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (ht0_eq : t0 = α ^ 4) (ht1_eq : t1 = α ^ 3 * β * b) (ht2_eq : t2 = α ^ 2 * β ^ 2 * c)
    (ht3_eq : t3 = α * β ^ 3 * d) (ht4_eq : t4 = β ^ 4)
    (hsqrt0 : Real.sqrt t0 = α ^ 2) (hsqrt4 : Real.sqrt t4 = β ^ 2)
    (hsqrt04 : Real.sqrt (t0 * t4) = α ^ 2 * β ^ 2)
    (hdisc_eq :
      4 * 12 ^ 3 * (t0 * t4 - 4 * t1 * t3 + 3 * t2 ^ 2) ^ 3 -
          72 ^ 2 * 6 ^ 2 *
            (t0 * t2 * t4 + 2 * t1 * t2 * t3 - t2 ^ 3 - t1 ^ 2 * t4 - t0 * t3 ^ 2) ^ 2 =
        α ^ 12 * β ^ 12 * normQuarticDisc b c d) :
    normQuarticCond b c d ↔
      ((4 * 12 ^ 3 * (t0 * t4 - 4 * t1 * t3 + 3 * t2 ^ 2) ^ 3 -
          72 ^ 2 * 6 ^ 2 *
            (t0 * t2 * t4 + 2 * t1 * t2 * t3 - t2 ^ 3 - t1 ^ 2 * t4 - t0 * t3 ^ 2) ^ 2) ≤ 0 ∧
        0 < t3 * Real.sqrt t0 + t1 * Real.sqrt t4) ∨
      (0 ≤ t3 ∧ 0 ≤ t1 ∧ 0 ≤ 3 * t2 + Real.sqrt (t0 * t4)) ∨
      (0 ≤ (4 * 12 ^ 3 * (t0 * t4 - 4 * t1 * t3 + 3 * t2 ^ 2) ^ 3 -
          72 ^ 2 * 6 ^ 2 *
            (t0 * t2 * t4 + 2 * t1 * t2 * t3 - t2 ^ 3 - t1 ^ 2 * t4 - t0 * t3 ^ 2) ^ 2) ∧
        |t1 * Real.sqrt t4 - t3 * Real.sqrt t0| ≤
          Real.sqrt (6 * t0 * t2 * t4 + 2 * t0 * t4 * Real.sqrt (t0 * t4)) ∧
        ((-Real.sqrt (t0 * t4) ≤ 3 * t2 ∧ 3 * t2 ≤ 3 * Real.sqrt (t0 * t4)) ∨
          (Real.sqrt (t0 * t4) < t2 ∧
            -Real.sqrt (6 * t0 * t2 * t4 - 2 * t0 * t4 * Real.sqrt (t0 * t4)) ≤
              t1 * Real.sqrt t4 + t3 * Real.sqrt t0))) := by
  have hK12_pos : 0 < α ^ 12 * β ^ 12 := mul_pos (pow_pos hα_pos 12) (pow_pos hβ_pos 12)
  have hK3_pos : 0 < α ^ 3 * β ^ 3 := mul_pos (pow_pos hα_pos 3) (pow_pos hβ_pos 3)
  have hK3_nonneg : 0 ≤ α ^ 3 * β ^ 3 := hK3_pos.le
  have hK2_pos : 0 < α ^ 2 * β ^ 2 := mul_pos (sq_pos_of_pos hα_pos) (sq_pos_of_pos hβ_pos)
  have hdisc_le_iff :
      (4 * 12 ^ 3 * (t0 * t4 - 4 * t1 * t3 + 3 * t2 ^ 2) ^ 3 -
          72 ^ 2 * 6 ^ 2 *
            (t0 * t2 * t4 + 2 * t1 * t2 * t3 - t2 ^ 3 - t1 ^ 2 * t4 - t0 * t3 ^ 2) ^ 2) ≤ 0 ↔
        normQuarticDisc b c d ≤ 0 := by
    rw [hdisc_eq]
    exact ⟨fun h ↦ by by_contra hpos; push Not at hpos; have := mul_pos hK12_pos hpos; linarith,
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos hK12_pos.le h⟩
  have hdisc_ge_iff :
      0 ≤ (4 * 12 ^ 3 * (t0 * t4 - 4 * t1 * t3 + 3 * t2 ^ 2) ^ 3 -
          72 ^ 2 * 6 ^ 2 *
            (t0 * t2 * t4 + 2 * t1 * t2 * t3 - t2 ^ 3 - t1 ^ 2 * t4 - t0 * t3 ^ 2) ^ 2) ↔
        0 ≤ normQuarticDisc b c d := by
    rw [hdisc_eq]
    exact mul_nonneg_iff_of_pos_left hK12_pos
  have hsum_rel : t3 * Real.sqrt t0 + t1 * Real.sqrt t4 = (α ^ 3 * β ^ 3) * (d + b) := by
    rw [hsqrt0, hsqrt4, ht1_eq, ht3_eq]; ring
  have hsum_rel' : t1 * Real.sqrt t4 + t3 * Real.sqrt t0 = (α ^ 3 * β ^ 3) * (b + d) := by
    rw [hsqrt0, hsqrt4, ht1_eq, ht3_eq]; ring
  have hdiff_rel : t1 * Real.sqrt t4 - t3 * Real.sqrt t0 = (α ^ 3 * β ^ 3) * (b - d) := by
    rw [hsqrt0, hsqrt4, ht1_eq, ht3_eq]; ring
  have hsum_pos_iff : 0 < t3 * Real.sqrt t0 + t1 * Real.sqrt t4 ↔ 0 < d + b := by
    rw [hsum_rel]; exact mul_pos_iff_of_pos_left hK3_pos
  have ht3_nonneg_iff : 0 ≤ t3 ↔ 0 ≤ d := by
    rw [ht3_eq]; exact mul_nonneg_iff_of_pos_left (mul_pos hα_pos (pow_pos hβ_pos 3))
  have ht1_nonneg_iff : 0 ≤ t1 ↔ 0 ≤ b := by
    rw [ht1_eq]; exact mul_nonneg_iff_of_pos_left (mul_pos (pow_pos hα_pos 3) hβ_pos)
  have h3t2_rel : 3 * t2 + Real.sqrt (t0 * t4) = (α ^ 2 * β ^ 2) * (3 * c + 1) := by
    rw [hsqrt04, ht2_eq]; ring
  have h3t2_nonneg_iff : 0 ≤ 3 * t2 + Real.sqrt (t0 * t4) ↔ 0 ≤ 3 * c + 1 := by
    rw [h3t2_rel]; exact mul_nonneg_iff_of_pos_left hK2_pos
  have h6c2p_rel :
      6 * t0 * t2 * t4 + 2 * t0 * t4 * Real.sqrt (t0 * t4) =
        (α ^ 3 * β ^ 3) ^ 2 * (6 * c + 2) := by
    rw [hsqrt04, ht0_eq, ht2_eq, ht4_eq]; ring
  have h6c2m_rel :
      6 * t0 * t2 * t4 - 2 * t0 * t4 * Real.sqrt (t0 * t4) =
        (α ^ 3 * β ^ 3) ^ 2 * (6 * c - 2) := by
    rw [hsqrt04, ht0_eq, ht2_eq, ht4_eq]; ring
  have habs_diff_iff :
      |t1 * Real.sqrt t4 - t3 * Real.sqrt t0| ≤
        Real.sqrt (6 * t0 * t2 * t4 + 2 * t0 * t4 * Real.sqrt (t0 * t4)) ↔
      |b - d| ≤ Real.sqrt (6 * c + 2) := by
    rw [hdiff_rel, h6c2p_rel, abs_mul, abs_of_nonneg hK3_nonneg,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK3_nonneg]
    exact mul_le_mul_iff_right₀ hK3_pos
  have hc_band_iff :
      (-Real.sqrt (t0 * t4) ≤ 3 * t2 ∧ 3 * t2 ≤ 3 * Real.sqrt (t0 * t4)) ↔
      (-1 ≤ 3 * c ∧ 3 * c ≤ 3) := by
    rw [hsqrt04, ht2_eq]
    constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
    · exact le_of_mul_le_mul_left (by linarith) hK2_pos
    · exact le_of_mul_le_mul_left (by linarith) hK2_pos
    · linarith [mul_le_mul_of_nonneg_left h1 hK2_pos.le]
    · linarith [mul_le_mul_of_nonneg_left h2 hK2_pos.le]
  have hc_gt_iff : Real.sqrt (t0 * t4) < t2 ↔ 1 < c := by
    rw [hsqrt04, ht2_eq]
    constructor
    · intro h; exact lt_of_mul_lt_mul_left (by linarith) hK2_pos.le
    · intro h; linarith [mul_lt_mul_of_pos_left h hK2_pos]
  have hsum_ge_iff :
      -Real.sqrt (6 * t0 * t2 * t4 - 2 * t0 * t4 * Real.sqrt (t0 * t4)) ≤
        t1 * Real.sqrt t4 + t3 * Real.sqrt t0 ↔ -Real.sqrt (6 * c - 2) ≤ b + d := by
    rw [hsum_rel', h6c2m_rel, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK3_nonneg]
    constructor
    · intro h; exact le_of_mul_le_mul_left (by linarith) hK3_pos
    · intro h; linarith [mul_le_mul_of_nonneg_left h hK3_pos.le]
  dsimp only [normQuarticCond]
  simp only [hdisc_le_iff, hsum_pos_iff, ht3_nonneg_iff, ht1_nonneg_iff, h3t2_nonneg_iff,
    hdisc_ge_iff, habs_diff_iff, hc_band_iff, hc_gt_iff, hsum_ge_iff]

/-- Analytic copositivity criterion for a symmetric 4th-order 2-dimensional real tensor `T` with
strictly positive diagonal entries `0 < T ![0, 0, 0, 0]` and `0 < T ![1, 1, 1, 1]`. -/
theorem isCopositive_four_two_iff {T : CubicTensor 4 2 ℝ} (hSymm : T.IsSymmetric)
    (ht0 : 0 < T ![0, 0, 0, 0]) (ht1 : 0 < T ![1, 1, 1, 1]) :
    T.IsCopositive ↔
      (quarticBinaryDiscriminant T ≤ 0 ∧
        0 < T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0]) +
            T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1])) ∨
      (0 ≤ T ![0, 1, 1, 1] ∧ 0 ≤ T ![0, 0, 0, 1] ∧
        0 ≤ 3 * T ![0, 0, 1, 1] +
            Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ∨
      (0 ≤ quarticBinaryDiscriminant T ∧
        |T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) -
            T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0])| ≤
          Real.sqrt (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
            2 * T ![0, 0, 0, 0] * T ![1, 1, 1, 1] *
              Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ∧
        ((-Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) ≤ 3 * T ![0, 0, 1, 1] ∧
            3 * T ![0, 0, 1, 1] ≤
              3 * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ∨
          (Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) < T ![0, 0, 1, 1] ∧
            -Real.sqrt (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] -
                2 * T ![0, 0, 0, 0] * T ![1, 1, 1, 1] *
                  Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ≤
              T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) +
                T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0])))) := by
  set t0 := T ![0, 0, 0, 0]
  set t1 := T ![0, 0, 0, 1]
  set t2 := T ![0, 0, 1, 1]
  set t3 := T ![0, 1, 1, 1]
  set t4 := T ![1, 1, 1, 1]
  set α : ℝ := Real.sqrt (Real.sqrt t0)
  set β : ℝ := Real.sqrt (Real.sqrt t4)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht0)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht1)
  have hα2 : α ^ 2 = Real.sqrt t0 := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hβ2 : β ^ 2 = Real.sqrt t4 := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hα4 : α ^ 4 = t0 := by
    calc α ^ 4 = (α ^ 2) ^ 2 := by ring
      _ = Real.sqrt t0 ^ 2 := by rw [hα2]
      _ = t0 := Real.sq_sqrt ht0.le
  have hβ4 : β ^ 4 = t4 := by
    calc β ^ 4 = (β ^ 2) ^ 2 := by ring
      _ = Real.sqrt t4 ^ 2 := by rw [hβ2]
      _ = t4 := Real.sq_sqrt ht1.le
  set b : ℝ := t1 / (α ^ 3 * β)
  set c : ℝ := t2 / (α ^ 2 * β ^ 2)
  set d : ℝ := t3 / (α * β ^ 3)
  have ht0_eq : t0 = α ^ 4 := hα4.symm
  have ht1_eq : t1 = α ^ 3 * β * b := by
    dsimp only [b]; field_simp [hα_pos.ne', hβ_pos.ne']
  have ht2_eq : t2 = α ^ 2 * β ^ 2 * c := by
    dsimp only [c]; field_simp [hα_pos.ne', hβ_pos.ne']
  have ht3_eq : t3 = α * β ^ 3 * d := by
    dsimp only [d]; field_simp [hα_pos.ne', hβ_pos.ne']
  have ht4_eq : t4 = β ^ 4 := hβ4.symm
  have hcopos_iff : T.IsCopositive ↔
      ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 4 + 4 * b * t ^ 3 + 6 * c * t ^ 2 + 4 * d * t + 1 := by
    rw [CubicTensor.isCopositive_iff]
    constructor
    · intro h t ht
      let x : Fin 2 → ℝ := ![t / α, 1 / β]
      have hx : ∀ i : Fin 2, 0 ≤ x i := fun i ↦ by
        fin_cases i
        · exact div_nonneg ht hα_pos.le
        · exact div_nonneg zero_le_one hβ_pos.le
      have hx_nn := h x hx
      rw [homogForm_four_two_of_isSymmetric hSymm] at hx_nn
      change 0 ≤ t0 * x 0 ^ 4 + 4 * t1 * x 0 ^ 3 * x 1 +
          6 * t2 * x 0 ^ 2 * x 1 ^ 2 + 4 * t3 * x 0 * x 1 ^ 3 + t4 * x 1 ^ 4 at hx_nn
      have hid :
          t0 * x 0 ^ 4 + 4 * t1 * x 0 ^ 3 * x 1 +
              6 * t2 * x 0 ^ 2 * x 1 ^ 2 + 4 * t3 * x 0 * x 1 ^ 3 + t4 * x 1 ^ 4 =
            t ^ 4 + 4 * b * t ^ 3 + 6 * c * t ^ 2 + 4 * d * t + 1 := by
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, ht0_eq, ht1_eq, ht2_eq,
          ht3_eq, ht4_eq]
        field_simp [hα_pos.ne', hβ_pos.ne']
      rwa [hid] at hx_nn
    · intro h x hx
      rw [homogForm_four_two_of_isSymmetric hSymm]
      change 0 ≤ t0 * x 0 ^ 4 + 4 * t1 * x 0 ^ 3 * x 1 +
          6 * t2 * x 0 ^ 2 * x 1 ^ 2 + 4 * t3 * x 0 * x 1 ^ 3 + t4 * x 1 ^ 4
      rcases (hx 1).eq_or_lt with hx1_zero | hx1_pos
      · rw [← hx1_zero]
        nlinarith [ht0.le, sq_nonneg (x 0 ^ 2)]
      · let t : ℝ := (α * x 0) / (β * x 1)
        have ht_nonneg : 0 ≤ t := div_nonneg (mul_nonneg hα_pos.le (hx 0))
          (mul_nonneg hβ_pos.le hx1_pos.le)
        have hpoly := h t ht_nonneg
        have hid :
            t0 * x 0 ^ 4 + 4 * t1 * x 0 ^ 3 * x 1 +
                6 * t2 * x 0 ^ 2 * x 1 ^ 2 + 4 * t3 * x 0 * x 1 ^ 3 + t4 * x 1 ^ 4 =
              (β * x 1) ^ 4 * (t ^ 4 + 4 * b * t ^ 3 + 6 * c * t ^ 2 + 4 * d * t + 1) := by
          dsimp only [t]
          rw [ht0_eq, ht1_eq, ht2_eq, ht3_eq, ht4_eq]
          field_simp [hα_pos.ne', hβ_pos.ne', hx1_pos.ne']
        rw [hid]
        exact mul_nonneg (pow_nonneg (mul_nonneg hβ_pos.le hx1_pos.le) 4) hpoly
  have hsqrt04 : Real.sqrt (t0 * t4) = α ^ 2 * β ^ 2 := by
    rw [Real.sqrt_mul ht0.le, ← hα2, ← hβ2]
  have hdisc_eq :
      4 * 12 ^ 3 * (t0 * t4 - 4 * t1 * t3 + 3 * t2 ^ 2) ^ 3 -
          72 ^ 2 * 6 ^ 2 *
            (t0 * t2 * t4 + 2 * t1 * t2 * t3 - t2 ^ 3 - t1 ^ 2 * t4 - t0 * t3 ^ 2) ^ 2 =
        α ^ 12 * β ^ 12 * normQuarticDisc b c d := by
    dsimp only [normQuarticDisc]
    rw [ht0_eq, ht1_eq, ht2_eq, ht3_eq, ht4_eq]
    ring
  rw [hcopos_iff, normQuartic_iff_normQuarticCond]
  rw [quartic_scale_cond_iff hα_pos hβ_pos ht0_eq ht1_eq ht2_eq ht3_eq ht4_eq
    hα2.symm hβ2.symm hsqrt04 hdisc_eq]
  rfl

/-- Evaluation of `quarticBinaryDiscriminant` on `mkSymmFourTwo`. -/
@[simp, grind =]
theorem quarticBinaryDiscriminant_mkSymmFourTwo (a b c d e : ℝ) :
    quarticBinaryDiscriminant (mkSymmFourTwo a b c d e) =
      4 * 12 ^ 3 * (a * e - 4 * b * d + 3 * c ^ 2) ^ 3 -
        72 ^ 2 * 6 ^ 2 * (a * c * e + 2 * b * c * d - c ^ 3 - b ^ 2 * e - a * d ^ 2) ^ 2 := by
  simp [quarticBinaryDiscriminant_def]

/-- Non-degenerate symmetric `(4, 2)` tensor `mkSymmFourTwo 1 (-1) 1 0 1` with negative entry
$t_{0001} = -1$ and strictly positive discriminant $\Delta = 435456 > 0$, certified copositive by
`isCopositive_four_two_iff`. -/
theorem isCopositive_four_two_branchThree_witness :
    let T := mkSymmFourTwo 1 (-1) 1 0 1
    T.IsSymmetric ∧ 0 < T ![0, 0, 0, 0] ∧ 0 < T ![1, 1, 1, 1] ∧
      T ![0, 0, 0, 1] = -1 ∧ 0 < quarticBinaryDiscriminant T ∧ T.IsCopositive := by
  dsimp only
  have hSymm := isSymmetric_mkSymmFourTwo 1 (-1) 1 0 1
  have hCopos : (mkSymmFourTwo 1 (-1) 1 0 1).IsCopositive := by
    rw [isCopositive_four_two_iff hSymm (by simp) (by simp)]
    refine Or.inr (Or.inr ⟨by simp; norm_num, ?_, Or.inl ⟨by simp; norm_num, by simp⟩⟩)
    simp only [mkSymmFourTwo_0000, mkSymmFourTwo_0001, mkSymmFourTwo_0011, mkSymmFourTwo_0111,
      mkSymmFourTwo_1111, mul_one, Real.sqrt_one, sub_zero]
    rw [show |-1| = (1 : ℝ) by norm_num, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact ⟨hSymm, by simp, by simp, by simp, by simp; norm_num, hCopos⟩

end Papers.arxiv_2411_07596
