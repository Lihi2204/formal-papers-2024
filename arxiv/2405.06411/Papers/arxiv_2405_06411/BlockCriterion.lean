module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Rodrigues Ferreira, Artur Nicolau,
   "Mixing and ergodicity of compositions of inner functions", arXiv:2405.06411,
   https://arxiv.org/abs/2405.06411, DOI: https://doi.org/10.3934/dcds.2024157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06411.ContractingDichotomy

import PaperLib.NumberTheory.Equidistribution.Basic
import PaperLib.NumberTheory.Equidistribution.WeylCriterion

/-!
# Block-Derivative Criteria and Tail-Product Conditions

Formalizes Theorem 4.1 (`\label{thm:necsuf}`), Lemma 4.2 (`\label{lem:cessums}`), and
Corollary 1.4 (`\label{cor:mix}`) of *Mixing and ergodicity of compositions of inner functions*
(`arXiv:2405.06411`):

- **Theorem 4.1 (`\label{thm:necsuf}`)**: a sufficient Cesàro block-derivative criterion
  `N⁻¹ ∑_{m=1}^{N-1} ((G_m^N)'(0))^ℓ → 0` for ergodicity of `{\hat{G}_n}`
  (`isErgodicSeq_innerBoundarySeq_of_tendsto_block_avg`), and a necessary Cesàro criterion
  `N⁻¹ ∑_{n=m+1}^N ((G_m^n)'(0))^ℓ → 0` (`tendsto_block_deriv_avg_of_isErgodicSeq`).
- **Lemma 4.2 (`\label{lem:cessums}`)**: Cesàro-sum product preservation under convergent weights
  (`tendsto_cesaro_mul_sub_zero`, `tendsto_cesaro_mul_of_tendsto`,
  `tendsto_cesaro_iff_of_tendsto_mul`).
- **Corollary 1.4 (`\label{cor:mix}`)**: general sufficient tail-product conditions for ergodicity
  (`isErgodicSeq_innerBoundarySeq_of_tendsto_tail_prod`) and mixing
  (`isMixingSeq_innerBoundarySeq_of_forall_tail_prod_lt`).

## Main declarations

- `Papers.«arxiv-2405.06411».isErgodicSeq_innerBoundarySeq_of_tendsto_block_avg`,
  `Papers.«arxiv-2405.06411».tendsto_block_deriv_avg_of_isErgodicSeq`
- `Papers.«arxiv-2405.06411».tendsto_cesaro_mul_sub_zero`,
  `Papers.«arxiv-2405.06411».tendsto_cesaro_mul_of_tendsto`,
  `Papers.«arxiv-2405.06411».tendsto_cesaro_iff_of_tendsto_mul`
- `Papers.«arxiv-2405.06411».isErgodicSeq_innerBoundarySeq_of_tendsto_tail_prod`,
  `Papers.«arxiv-2405.06411».isMixingSeq_innerBoundarySeq_of_forall_tail_prod_lt`

## Source correspondence

- `\label{thm:necsuf}`: `isErgodicSeq_innerBoundarySeq_of_tendsto_block_avg`,
  `tendsto_block_deriv_avg_of_isErgodicSeq`.
- `\label{lem:cessums}`: `tendsto_cesaro_mul_sub_zero`, `tendsto_cesaro_mul_of_tendsto`,
  `tendsto_cesaro_iff_of_tendsto_mul`.
- `\label{cor:mix}`: `isErgodicSeq_innerBoundarySeq_of_tendsto_tail_prod`,
  `isMixingSeq_innerBoundarySeq_of_forall_tail_prod_lt`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2405_06411

/-! ### Cesàro Summation Helpers and Double-Sum Reindexing -/

section CesaroHelpers

/-- If `a_n → 0` as `n → ∞`, then its Cesàro averages `N⁻¹ ∑_{n=1}^N a_n` converge to `0`. -/
theorem tendsto_cesaro_avg_of_tendsto_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := ha (ε / 2) (half_pos hε)
  let C : ℝ := ∑ n ∈ Finset.Icc 1 M, |a n|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨max (M + 1) (K₀ + 1), fun N hN ↦ ?_⟩
  have hNM : M + 1 ≤ N := (le_max_left _ _).trans hN
  have hNK : K₀ + 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hsum_abs : |∑ n ∈ Finset.Icc 1 N, a n| ≤ C + ∑ n ∈ Finset.Icc (M + 1) N, |a n| := by
    rw [hsplit, Finset.sum_union hdisj]
    calc |∑ n ∈ Finset.Icc 1 M, a n + ∑ n ∈ Finset.Icc (M + 1) N, a n|
        ≤ |∑ n ∈ Finset.Icc 1 M, a n| + |∑ n ∈ Finset.Icc (M + 1) N, a n| := abs_add_le _ _
      _ ≤ C + ∑ n ∈ Finset.Icc (M + 1) N, |a n| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
  have htail_le : ∑ n ∈ Finset.Icc (M + 1) N, |a n| ≤ (N : ℝ) * (ε / 2) := by
    have hle1 : ∑ n ∈ Finset.Icc (M + 1) N, |a n| ≤ ∑ _n ∈ Finset.Icc (M + 1) N, (ε / 2) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnM : M ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have h := hM n hnM
      rw [Real.dist_eq, sub_zero] at h
      exact h.le
    have hcard : (Finset.Icc (M + 1) N).card ≤ N := by
      simp only [Nat.card_Icc]
      omega
    calc ∑ n ∈ Finset.Icc (M + 1) N, |a n|
        ≤ ((Finset.Icc (M + 1) N).card : ℝ) * (ε / 2) := by simpa using hle1
      _ ≤ (N : ℝ) * (ε / 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (half_pos hε).le
  have hClt : C < (N : ℝ) * (ε / 2) := by
    have h1 : C / (ε / 2) < (N : ℝ) := hK₀.trans (Nat.cast_lt.mpr (by omega))
    exact (div_lt_iff₀ (half_pos hε)).mp h1
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hNpos),
    inv_mul_lt_iff₀ hNpos]
  linarith

private lemma sum_Icc_triangle_swap {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N, f m n =
      ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1), f m n := by
  induction N with
  | zero => simp
  | succ N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hsub1 : N + 1 - 1 = N := by omega
        have hIcc_N : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnN : N ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; omega
        have hIcc_2 : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnN1 : N + 1 ∉ Finset.Icc 2 N := by simp only [Finset.mem_Icc]; omega
        rw [hsub1, hIcc_N, Finset.sum_insert hnN, hIcc_2, Finset.sum_insert hnN1, hsub1]
        have hinner : ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) (N + 1), f m n =
            (∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N, f m n) +
              ∑ m ∈ Finset.Icc 1 (N - 1), f m (N + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmN : m ≤ N - 1 := (Finset.mem_Icc.mp hm).2
          have hIcc_m : Finset.Icc (m + 1) (N + 1) =
              insert (N + 1) (Finset.Icc (m + 1) N) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : N + 1 ∉ Finset.Icc (m + 1) N := by simp only [Finset.mem_Icc]; omega
          rw [hIcc_m, Finset.sum_insert hnot, add_comm]
        rw [hinner, ih, hIcc_N, Finset.sum_insert hnN]
        simp only [Finset.Icc_self, Finset.sum_singleton]
        abel

/-- **Lemma 4.2, perturbation form (`\label{lem:cessums}`)**: if `{z_n}` is bounded and `w_n → w₀`,
then `N⁻¹ ∑_{n=1}^N z_n (w_n - w₀) → 0` as `N → ∞`. -/
theorem tendsto_cesaro_mul_sub_zero {z w : ℕ → ℂ} {M : ℝ} (hz : ∀ n, ‖z n‖ ≤ M)
    {w₀ : ℂ} (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n * (w n - w₀)) atTop (𝓝 0) := by
  let B : ℝ := max M 0
  have hB0 : 0 ≤ B := le_max_right M 0
  have hreal_lim : Tendsto (fun n : ℕ ↦ B * ‖w n - w₀‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ‖w n - w₀‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp
        (by simpa using hw.sub (tendsto_const_nhds (x := w₀)))
    simpa using h1.const_mul B
  have hces := tendsto_cesaro_avg_of_tendsto_zero hreal_lim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hces
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun N ↦ ?_)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  calc ‖∑ n ∈ Finset.Icc 1 N, z n * (w n - w₀)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖z n * (w n - w₀)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, B * ‖w n - w₀‖ := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hz n).trans (le_max_left M 0)) (norm_nonneg _)

/-- **Lemma 4.2, forward form (`\label{lem:cessums}`)**: if `{z_n}` is bounded, `w_n → w₀`, and
the Cesàro averages of `{z_n}` converge to `L`, then the Cesàro averages of `{z_n w_n}` converge
to `w₀ L`. -/
theorem tendsto_cesaro_mul_of_tendsto {z w : ℕ → ℂ} {M : ℝ} (hz : ∀ n, ‖z n‖ ≤ M)
    {w₀ L : ℂ} (hw : Tendsto w atTop (𝓝 w₀))
    (hz_avg : Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n * w n) atTop (𝓝 (w₀ * L)) := by
  have hsub := tendsto_cesaro_mul_sub_zero hz hw
  have hsum := (hz_avg.const_mul w₀).add hsub
  rw [add_zero] at hsum
  refine hsum.congr fun N ↦ ?_
  have hid : ∑ n ∈ Finset.Icc 1 N, z n * w n =
      w₀ * ∑ n ∈ Finset.Icc 1 N, z n + ∑ n ∈ Finset.Icc 1 N, z n * (w n - w₀) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hid]
  ring

/-- **Lemma 4.2, equivalence form (`\label{lem:cessums}`)**: if `{z_n}` is bounded and
`w_n → w₀ ≠ 0`, then `N⁻¹ ∑_{n=1}^N z_n w_n → w₀ L` if and only if `N⁻¹ ∑_{n=1}^N z_n → L`. -/
theorem tendsto_cesaro_iff_of_tendsto_mul {z w : ℕ → ℂ} {M : ℝ} (hz : ∀ n, ‖z n‖ ≤ M)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hw : Tendsto w atTop (𝓝 w₀)) (L : ℂ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n * w n) atTop (𝓝 (w₀ * L)) ↔
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n) atTop (𝓝 L) := by
  refine ⟨fun hmul ↦ ?_, tendsto_cesaro_mul_of_tendsto hz hw⟩
  have hdiff := (hmul.sub (tendsto_cesaro_mul_sub_zero hz hw)).const_mul w₀⁻¹
  have hlim : w₀⁻¹ * (w₀ * L - 0) = L := by
    rw [sub_zero, ← mul_assoc, inv_mul_cancel₀ hw₀, one_mul]
  rw [hlim] at hdiff
  refine hdiff.congr fun N ↦ ?_
  have hid : ∑ n ∈ Finset.Icc 1 N, z n * w n - ∑ n ∈ Finset.Icc 1 N, z n * (w n - w₀) =
      w₀ * ∑ n ∈ Finset.Icc 1 N, z n := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  calc w₀⁻¹ * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n * w n -
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n * (w n - w₀))
      = w₀⁻¹ * ((N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, z n * w n -
          ∑ n ∈ Finset.Icc 1 N, z n * (w n - w₀))) := by ring
    _ = (w₀⁻¹ * w₀) * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n) := by rw [hid]; ring
    _ = (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n := by rw [inv_mul_cancel₀ hw₀, one_mul]

end CesaroHelpers

/-! ### Theorem 4.1: General Necessary and Sufficient Conditions for Ergodicity -/

section NecSufConditions

/-- **Theorem 4.1(a) (`\label{thm:necsuf}`)**: if `N⁻¹ ∑_{m=1}^{N-1} ((G_m^N)'(0))^ℓ → 0` as
`N → ∞` for every integer `ℓ ≥ 1`, then `{\hat{G}_n}` is ergodic on `(∂𝔻, m)`. -/
theorem isErgodicSeq_innerBoundarySeq_of_tendsto_block_avg {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hsuf : ∀ ℓ : ℕ, 1 ≤ ℓ →
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
        ∑ m ∈ Finset.Icc 1 (N - 1), (deriv (innerCompBlock g m N) 0) ^ ℓ) atTop (𝓝 0)) :
    IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq g) := by
  rw [isErgodicSeq_innerBoundarySeq_iff hg hg0]
  intro ℓ hℓ
  let a : ℕ → ℝ := fun n ↦
    if 2 ≤ n then (n : ℝ)⁻¹ * ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖
    else 0
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp (hsuf ℓ hℓ)
    refine hnorm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simp [a, hn, norm_inv]
  have hces := tendsto_cesaro_avg_of_tendsto_zero ha_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hces.neg) hces
    (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
  · have hbound :
        |((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
          ((deriv (innerCompBlock g m n) 0) ^ ℓ).re| ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hre_sum :
            (∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
              ((deriv (innerCompBlock g m n) 0) ^ ℓ).re) =
            (∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
              (deriv (innerCompBlock g m n) 0) ^ ℓ).re := by
          rw [← sum_Icc_triangle_swap]
          simp [Complex.re_sum]
        rw [abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hNpos)), hre_sum]
        have htri :
            |(∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
              (deriv (innerCompBlock g m n) 0) ^ ℓ).re| ≤
            ∑ n ∈ Finset.Icc 2 N,
              ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖ :=
          (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
        have hterm_le :
            ∑ n ∈ Finset.Icc 2 N,
              ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖ ≤
            (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, a n := by
          have hsub : Finset.Icc 2 N ⊆ Finset.Icc 1 N := fun k hk ↦ by
            simp only [Finset.mem_Icc] at hk ⊢; omega
          have ha_nn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n := fun n _ ↦ by
            dsimp [a]; split_ifs <;> positivity
          calc ∑ n ∈ Finset.Icc 2 N,
                ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖
              ≤ ∑ n ∈ Finset.Icc 2 N, (N : ℝ) * a n := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
                have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
                simp only [a, hn2, ↓reduceIte]
                have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
                calc ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖
                    = (n : ℝ) * ((n : ℝ)⁻¹ *
                        ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖) := by
                      field_simp [hnpos.ne']
                  _ ≤ (N : ℝ) * ((n : ℝ)⁻¹ *
                        ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖) :=
                      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN) (by positivity)
            _ ≤ ∑ n ∈ Finset.Icc 1 N, (N : ℝ) * a n :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦
                  mul_nonneg hNpos.le (ha_nn n hn)
            _ = (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, a n := by rw [← Finset.mul_sum]
        calc ((N : ℝ) ^ 2)⁻¹ *
              |(∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
                (deriv (innerCompBlock g m n) 0) ^ ℓ).re|
            ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, a n) :=
              mul_le_mul_of_nonneg_left (htri.trans hterm_le) (by positivity)
          _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n := by field_simp [hNpos.ne']
    exact neg_le_of_abs_le hbound
  · have hbound :
        |((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
          ((deriv (innerCompBlock g m n) 0) ^ ℓ).re| ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hre_sum :
            (∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
              ((deriv (innerCompBlock g m n) 0) ^ ℓ).re) =
            (∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
              (deriv (innerCompBlock g m n) 0) ^ ℓ).re := by
          rw [← sum_Icc_triangle_swap]
          simp [Complex.re_sum]
        rw [abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hNpos)), hre_sum]
        have htri :
            |(∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
              (deriv (innerCompBlock g m n) 0) ^ ℓ).re| ≤
            ∑ n ∈ Finset.Icc 2 N,
              ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖ :=
          (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
        have hterm_le :
            ∑ n ∈ Finset.Icc 2 N,
              ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖ ≤
            (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, a n := by
          have hsub : Finset.Icc 2 N ⊆ Finset.Icc 1 N := fun k hk ↦ by
            simp only [Finset.mem_Icc] at hk ⊢; omega
          have ha_nn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n := fun n _ ↦ by
            dsimp [a]; split_ifs <;> positivity
          calc ∑ n ∈ Finset.Icc 2 N,
                ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖
              ≤ ∑ n ∈ Finset.Icc 2 N, (N : ℝ) * a n := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
                have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
                simp only [a, hn2, ↓reduceIte]
                have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
                calc ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖
                    = (n : ℝ) * ((n : ℝ)⁻¹ *
                        ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖) := by
                      field_simp [hnpos.ne']
                  _ ≤ (N : ℝ) * ((n : ℝ)⁻¹ *
                        ‖∑ m ∈ Finset.Icc 1 (n - 1), (deriv (innerCompBlock g m n) 0) ^ ℓ‖) :=
                      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN) (by positivity)
            _ ≤ ∑ n ∈ Finset.Icc 1 N, (N : ℝ) * a n :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦
                  mul_nonneg hNpos.le (ha_nn n hn)
            _ = (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, a n := by rw [← Finset.mul_sum]
        calc ((N : ℝ) ^ 2)⁻¹ *
              |(∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
                (deriv (innerCompBlock g m n) 0) ^ ℓ).re|
            ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, a n) :=
              mul_le_mul_of_nonneg_left (htri.trans hterm_le) (by positivity)
          _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n := by field_simp [hNpos.ne']
    exact le_of_abs_le hbound

private lemma integral_finset_sum_unitCircle {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, Integrable (f i) Complex.unitCircleMeasure) :
    ∫ ξ, (∑ i ∈ S, f i ξ) ∂Complex.unitCircleMeasure =
      ∑ i ∈ S, ∫ ξ, f i ξ ∂Complex.unitCircleMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      have hsum : Integrable (fun ξ ↦ ∑ i ∈ S, f i ξ) Complex.unitCircleMeasure := by
        have hf' : ∀ i ∈ S, Integrable (f i) Complex.unitCircleMeasure :=
          fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        clear ih ha hf
        induction S using Finset.induction_on with
        | empty => exact integrable_zero _ _ _
        | @insert b T hb ih2 =>
            simp only [Finset.sum_insert hb]
            exact (hf' b (Finset.mem_insert_self b T)).add
              (ih2 fun i hi ↦ hf' i (Finset.mem_insert_of_mem hi))
      exact (integral_add (hf a (Finset.mem_insert_self a S)) hsum).trans
        (congrArg _ (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- **Theorem 4.1(b) (`\label{thm:necsuf}`)**: if `{\hat{G}_n}` is ergodic on `(∂𝔻, m)`, then
`N⁻¹ ∑_{n=m+1}^N ((G_m^n)'(0))^ℓ → 0` as `N → ∞` for every `m ≥ 0` and integer `ℓ ≥ 1`. -/
theorem tendsto_block_deriv_avg_of_isErgodicSeq {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (herg : IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq g))
    (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc (m + 1) N, (deriv (innerCompBlock g m n) 0) ^ ℓ) atTop (𝓝 0) := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hℓ0 : (ℓ : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
  have herg_mon := herg (trigMonomial (ℓ : ℤ)) (memLp_trigMonomial (ℓ : ℤ))
  rw [integral_trigMonomial_eq_zero hℓ0] at herg_mon
  simp only [sub_zero] at herg_mon
  have hsqrt_tend : Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * (m : ℝ) +
        Real.sqrt (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ)‖ ^ 2 ∂Complex.unitCircleMeasure))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (m : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.mul_const (m : ℝ)
    have h2 : Tendsto (fun N : ℕ ↦ Real.sqrt (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ)‖ ^ 2 ∂Complex.unitCircleMeasure))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp herg_mon)
    simpa using h1.add h2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (m + 1)] with N hNm
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let S : ℂ → ℂ := fun ξ ↦
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ)
  let ψ : ℂ → ℂ := fun ξ ↦ trigMonomial (ℓ : ℤ) (innerBoundarySeq g m ξ)
  have hψ_meas : Measurable ψ :=
    (measurable_trigMonomial (ℓ : ℤ)).comp
      (isInnerFunction_innerCompSeq hg m).measurable_innerRadialMap
  have hψ_norm : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ‖ψ ξ‖ = 1 := by
    filter_upwards [(isInnerFunction_innerCompSeq hg m).ae_mem_unitCircleSet_innerRadialMap]
      with ξ hξ
    exact norm_trigMonomial_eq_one (ℓ : ℤ) hξ
  have hS_meas : Measurable S :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun n _ ↦
      (measurable_trigMonomial (ℓ : ℤ)).comp
        (isInnerFunction_innerCompSeq hg n).measurable_innerRadialMap)
  have hS_bd : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ‖S ξ‖ ≤ 1 := by
    have hall : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ∀ n ∈ Finset.Icc 1 N,
        innerBoundarySeq g n ξ ∈ Complex.unitCircleSet :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun n _ ↦
        (isInnerFunction_innerCompSeq hg n).ae_mem_unitCircleSet_innerRadialMap
    filter_upwards [hall] with ξ hξ
    dsimp [S]
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hNpos, mul_one]
    refine (norm_sum_le _ _).trans ?_
    have hle1 : ∑ n ∈ Finset.Icc 1 N, ‖trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ)‖ ≤
        ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
      Finset.sum_le_sum fun n hn ↦ (norm_trigMonomial_eq_one (ℓ : ℤ) (hξ n hn)).le
    simpa using hle1
  have hcs_int : ‖∫ ξ, S ξ * star (ψ ξ) ∂Complex.unitCircleMeasure‖ ≤
      Real.sqrt (∫ ξ, ‖S ξ‖ ^ 2 ∂Complex.unitCircleMeasure) := by
    let t : ℝ := ∫ ξ, ‖S ξ‖ ∂Complex.unitCircleMeasure
    have hint1 : Integrable (fun ξ ↦ ‖S ξ‖) Complex.unitCircleMeasure :=
      Integrable.of_bound hS_meas.norm.aestronglyMeasurable 1
        (hS_bd.mono fun ξ hξ ↦ by simpa using hξ)
    have hint2 : Integrable (fun ξ ↦ ‖S ξ‖ ^ 2) Complex.unitCircleMeasure :=
      Integrable.of_bound ((continuous_pow 2).comp_aestronglyMeasurable
        hS_meas.norm.aestronglyMeasurable) 1
        (hS_bd.mono fun ξ hξ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (norm_nonneg _) hξ)
    have hvar : 0 ≤ ∫ ξ, (‖S ξ‖ - t) ^ 2 ∂Complex.unitCircleMeasure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ξ, (‖S ξ‖ - t) ^ 2 ∂Complex.unitCircleMeasure =
        (∫ ξ, ‖S ξ‖ ^ 2 ∂Complex.unitCircleMeasure) - t ^ 2 := by
      have hfn : (fun ξ ↦ (‖S ξ‖ - t) ^ 2) = (fun ξ ↦ ‖S ξ‖ ^ 2 - 2 * t * ‖S ξ‖ + t ^ 2) := by
        ext ξ; ring
      have hadd := integral_add (hint2.sub (hint1.const_mul (2 * t))) (integrable_const (t ^ 2))
      have hsub := integral_sub hint2 (hint1.const_mul (2 * t))
      simp only [Pi.sub_apply] at hadd hsub
      rw [hfn, hadd, hsub, integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]
      change (∫ ξ, ‖S ξ‖ ^ 2 ∂Complex.unitCircleMeasure) - 2 * t * t + t ^ 2 = _
      ring
    have ht_le : t ≤ Real.sqrt (∫ ξ, ‖S ξ‖ ^ 2 ∂Complex.unitCircleMeasure) :=
      Real.le_sqrt_of_sq_le (by linarith)
    calc ‖∫ ξ, S ξ * star (ψ ξ) ∂Complex.unitCircleMeasure‖
        ≤ ∫ ξ, ‖S ξ * star (ψ ξ)‖ ∂Complex.unitCircleMeasure :=
          norm_integral_le_integral_norm _
      _ = t := by
          refine integral_congr_ae ?_
          filter_upwards [hψ_norm] with ξ hψ1
          rw [norm_mul, norm_star, hψ1, mul_one]
      _ ≤ Real.sqrt (∫ ξ, ‖S ξ‖ ^ 2 ∂Complex.unitCircleMeasure) := ht_le
  have hint_prod : ∀ n : ℕ, Integrable (fun ξ ↦
      trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) * star (ψ ξ)) Complex.unitCircleMeasure := by
    intro n
    refine Integrable.of_bound
      (((measurable_trigMonomial (ℓ : ℤ)).comp
        (isInnerFunction_innerCompSeq hg n).measurable_innerRadialMap).mul
        (continuous_star.measurable.comp hψ_meas)).aestronglyMeasurable 1 ?_
    filter_upwards [(isInnerFunction_innerCompSeq hg n).ae_mem_unitCircleSet_innerRadialMap,
      hψ_norm] with ξ hn hψ1
    rw [innerBoundarySeq_apply, norm_mul, norm_star,
      norm_trigMonomial_eq_one (ℓ : ℤ) hn, hψ1, mul_one]
  have hdecomp : ∫ ξ, S ξ * star (ψ ξ) ∂Complex.unitCircleMeasure =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 m,
        (∫ ξ, trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) * star (ψ ξ)
          ∂Complex.unitCircleMeasure) +
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (m + 1) N, (deriv (innerCompBlock g m n) 0) ^ ℓ := by
    have hsplit_Icc : Finset.Icc 1 N = Finset.Icc 1 m ∪ Finset.Icc (m + 1) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_Icc : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hfn_eq : (fun ξ ↦ S ξ * star (ψ ξ)) = fun ξ ↦
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) * star (ψ ξ) := by
      ext ξ
      dsimp [S]
      rw [mul_assoc, Finset.sum_mul]
    rw [hfn_eq, integral_const_mul,
      integral_finset_sum_unitCircle _ _ fun n _ ↦ hint_prod n,
      hsplit_Icc, Finset.sum_union hdisj_Icc, mul_add]
    congr 2
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    exact innerProduct_trigMonomial_comp_innerBoundarySeq hg hg0 (Finset.mem_Icc.mp hn).1 hℓ
  have hhead_le : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 m,
      ∫ ξ, trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) * star (ψ ξ)
        ∂Complex.unitCircleMeasure‖ ≤ (N : ℝ)⁻¹ * (m : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
    calc ‖∑ n ∈ Finset.Icc 1 m, ∫ ξ, trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) * star (ψ ξ)
            ∂Complex.unitCircleMeasure‖
        ≤ ∑ n ∈ Finset.Icc 1 m, ‖∫ ξ, trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) * star (ψ ξ)
            ∂Complex.unitCircleMeasure‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          refine (norm_integral_le_integral_norm _).trans ?_
          have hae1 : (fun ξ ↦ ‖trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) * star (ψ ξ)‖) =ᵐ[
              Complex.unitCircleMeasure] fun _ ↦ (1 : ℝ) := by
            filter_upwards [(isInnerFunction_innerCompSeq hg n).ae_mem_unitCircleSet_innerRadialMap,
              hψ_norm] with ξ hn hψ1
            rw [innerBoundarySeq_apply, norm_mul, norm_star,
              norm_trigMonomial_eq_one (ℓ : ℤ) hn, hψ1, mul_one]
          rw [integral_congr_ae hae1, integral_const]
          simp
      _ = (m : ℝ) := by simp
  have htri_diff :
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (m + 1) N, (deriv (innerCompBlock g m n) 0) ^ ℓ‖ ≤
      ‖∫ ξ, S ξ * star (ψ ξ) ∂Complex.unitCircleMeasure‖ +
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 m,
          ∫ ξ, trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) * star (ψ ξ)
            ∂Complex.unitCircleMeasure‖ := by
    have heq : (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (m + 1) N, (deriv (innerCompBlock g m n) 0) ^ ℓ =
        (∫ ξ, S ξ * star (ψ ξ) ∂Complex.unitCircleMeasure) -
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 m,
            ∫ ξ, trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) * star (ψ ξ)
              ∂Complex.unitCircleMeasure) := by
      rw [hdecomp]
      ring
    rw [heq]
    exact norm_sub_le _ _
  linarith

end NecSufConditions

/-! ### Corollary 1.4 and Theorem 1.3: Positive Derivatives and Non-Contracting Regimes -/

section SpecificScenarios

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∏ i ∈ s, f i ≤ 1 :=
        ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

/-- **Corollary 1.4(a) (`\label{cor:mix}`)**: if for every `0 < ε < 1`,
`∏_{k = ⌊N(1 - ε)⌋}^{N - 1} |g_k'(0)| → 0` as `N → ∞`, then `{\hat{G}_n}` is ergodic on
`(∂𝔻, m)`. -/
theorem isErgodicSeq_innerBoundarySeq_of_tendsto_tail_prod {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (htail : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Ico ⌊(N : ℝ) * (1 - ε)⌋₊ N, ‖deriv (g k) 0‖)
        atTop (𝓝 0)) :
    IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq g) := by
  refine isErgodicSeq_innerBoundarySeq_of_tendsto_block_avg hg hg0 fun ℓ hℓ ↦ ?_
  have hd_le1 : ∀ k : ℕ, ‖deriv (g k) 0‖ ≤ 1 := fun k ↦
    norm_deriv_zero_le_one_of_mapsTo_closedBall (hg k).differentiableOn (hg0 k)
      (fun w hw ↦ ((hg k).norm_lt_one hw).le)
  have hblock_le : ∀ {m N : ℕ}, m ≤ N → ‖deriv (innerCompBlock g m N) 0‖ ^ ℓ ≤
      ∏ k ∈ Finset.Ico m N, ‖deriv (g k) 0‖ := by
    intro m N hmn
    rw [deriv_innerCompBlock_zero hg hg0 hmn, norm_prod]
    have hprod_le1 : ∏ k ∈ Finset.Ico m N, ‖deriv (g k) 0‖ ≤ 1 :=
      prod_le_one_of_nonneg _ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hd_le1 k)
    exact pow_le_of_le_one (Finset.prod_nonneg fun k _ ↦ norm_nonneg _) hprod_le1 (by omega)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (htail ε hε0 hε1) (δ / 2) (half_pos hδ)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max (max K₁ K₂) 2, fun N hN ↦ ?_⟩
  have hNK₁ : K₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNK₂ : K₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let m₀ : ℕ := ⌊(N : ℝ) * (1 - ε)⌋₊
  have hm₀_le : m₀ ≤ N - 1 := by
    have hlt : (N : ℝ) * (1 - ε) < (N : ℝ) := by nlinarith
    have hnat : m₀ < N := Nat.floor_lt (mul_nonneg hNpos.le (by linarith)) |>.mpr hlt
    omega
  have hm₀_ge : (N : ℝ) * (1 - ε) - 1 < (m₀ : ℝ) :=
    Nat.sub_one_lt_floor ((N : ℝ) * (1 - ε))
  have hsplit_Icc : Finset.Icc 1 (N - 1) = Finset.Icc 1 m₀ ∪ Finset.Icc (m₀ + 1) (N - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_Icc : Disjoint (Finset.Icc 1 m₀) (Finset.Icc (m₀ + 1) (N - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hhead_le : ‖∑ m ∈ Finset.Icc 1 m₀, (deriv (innerCompBlock g m N) 0) ^ ℓ‖ ≤
      (m₀ : ℝ) * (∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖) := by
    calc ‖∑ m ∈ Finset.Icc 1 m₀, (deriv (innerCompBlock g m N) 0) ^ ℓ‖
        ≤ ∑ m ∈ Finset.Icc 1 m₀, ‖(deriv (innerCompBlock g m N) 0) ^ ℓ‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 m₀, ∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖ := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmm₀ : m ≤ m₀ := (Finset.mem_Icc.mp hm).2
          rw [norm_pow]
          refine (hblock_le (hmm₀.trans (by omega))).trans ?_
          have hIco_split : Finset.Ico m N = Finset.Ico m m₀ ∪ Finset.Ico m₀ N :=
            (Finset.Ico_union_Ico_eq_Ico hmm₀ (by omega)).symm
          rw [hIco_split, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive m m₀ N)]
          have hp1 : ∏ k ∈ Finset.Ico m m₀, ‖deriv (g k) 0‖ ≤ 1 :=
            prod_le_one_of_nonneg _ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hd_le1 k)
          exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hp1
      _ = (m₀ : ℝ) * (∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖) := by simp
  have htail_sum_le : ‖∑ m ∈ Finset.Icc (m₀ + 1) (N - 1), (deriv (innerCompBlock g m N) 0) ^ ℓ‖ ≤
      ((N - 1 - m₀ : ℕ) : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc (m₀ + 1) (N - 1), (deriv (innerCompBlock g m N) 0) ^ ℓ‖
        ≤ ∑ m ∈ Finset.Icc (m₀ + 1) (N - 1), ‖(deriv (innerCompBlock g m N) 0) ^ ℓ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc (m₀ + 1) (N - 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [norm_pow]
          have h1 := hblock_le (m := m) (N := N) (by have := (Finset.mem_Icc.mp hm).2; omega)
          exact h1.trans (prod_le_one_of_nonneg _ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hd_le1 k))
      _ = ((N - 1 - m₀ : ℕ) : ℝ) := by simp
  have hp_lt : ∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖ < δ / 2 := by
    have h := hK₁ N hNK₁
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)] at h
    exact h
  have hcard_lt : ((N - 1 - m₀ : ℕ) : ℝ) / (N : ℝ) < δ / 2 := by
    have hsub_cast : ((N - 1 - m₀ : ℕ) : ℝ) = (N : ℝ) - 1 - (m₀ : ℝ) := by
      have : m₀ ≤ N - 1 := hm₀_le
      rw [Nat.cast_sub this, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hsub_cast, div_lt_iff₀ hNpos]
    have hε_le : ε ≤ δ / 2 := min_le_left _ _
    nlinarith
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.Icc 1 (N - 1), (deriv (innerCompBlock g m N) 0) ^ ℓ‖
      ≤ (N : ℝ)⁻¹ * ((m₀ : ℝ) * (∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖) +
          ((N - 1 - m₀ : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
        rw [hsplit_Icc, Finset.sum_union hdisj_Icc]
        exact (norm_add_le _ _).trans (add_le_add hhead_le htail_sum_le)
    _ ≤ (∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖) + ((N - 1 - m₀ : ℕ) : ℝ) / (N : ℝ) := by
        have hm₀_le_N : (m₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
        have hp_nn : 0 ≤ ∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖ :=
          Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        rw [mul_add, div_eq_inv_mul]
        refine add_le_add ?_ le_rfl
        calc (N : ℝ)⁻¹ * ((m₀ : ℝ) * ∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖)
            = ((m₀ : ℝ) / (N : ℝ)) * ∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖ := by
              rw [div_eq_inv_mul]; ring
          _ ≤ 1 * ∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖ :=
              mul_le_mul_of_nonneg_right ((div_le_one hNpos).mpr hm₀_le_N) hp_nn
          _ = ∏ k ∈ Finset.Ico m₀ N, ‖deriv (g k) 0‖ := one_mul _
    _ < δ := by linarith

private lemma innerCompBlock_sub_eq (g : ℕ → ℂ → ℂ) {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (m₀ n : ℕ) (hmn0 : m₀ < n) :
    innerCompBlock
      (fun k ↦ if k = 0 then innerCompSeq g (sub 0) else innerCompBlock g (sub (k - 1)) (sub k))
      m₀ n =
      innerCompBlock g (if m₀ = 0 then 0 else sub (m₀ - 1)) (sub (n - 1)) := by
  induction n, Nat.succ_le_of_lt hmn0 using Nat.le_induction with
  | base =>
      rw [innerCompBlock_succ_self]
      split_ifs with hm0
      · subst hm0; rw [innerCompBlock_zero]
      · rfl
  | succ n hmn ih =>
      have hgt :
          (if n = 0 then innerCompSeq g (sub 0) else innerCompBlock g (sub (n - 1)) (sub n)) =
            innerCompBlock g (sub (n - 1)) (sub n) := by
        simp [show n ≠ 0 by omega]
      have hsub_n : n + 1 - 1 = n := by omega
      have hlo_n : (if m₀ = 0 then 0 else sub (m₀ - 1)) ≤ sub (n - 1) := by
        split_ifs with hm0
        · exact Nat.zero_le _
        · exact hsub.monotone (by omega)
      rw [innerCompBlock_succ_right _ (Nat.le_of_succ_le hmn), ih (Nat.lt_of_succ_le hmn),
        hgt, hsub_n]
      exact innerCompBlock_comp_innerCompBlock g hlo_n (hsub.monotone (by omega : n - 1 ≤ n))

/-- **Corollary 1.4(b) (`\label{cor:mix}`)**: if for every `ε > 0` there exists `M₀` such that
`∏_{k = N - M}^{N - 1} g_k'(0) < ε` for all `N > M > M₀`, then `{\hat{G}_n}` is mixing on
`(∂𝔻, m)`. -/
theorem isMixingSeq_innerBoundarySeq_of_forall_tail_prod_lt {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hmix : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ N M : ℕ, M₀ < M → M < N →
      ∏ k ∈ Finset.Ico (N - M) N, ‖deriv (g k) 0‖ < ε) :
    IsMixingSeq Complex.unitCircleMeasure (innerBoundarySeq g) := by
  intro sub hsub _hsub1
  have hd_le1 : ∀ k : ℕ, ‖deriv (g k) 0‖ ≤ 1 := fun k ↦
    norm_deriv_zero_le_one_of_mapsTo_closedBall (hg k).differentiableOn (hg0 k)
      (fun w hw ↦ ((hg k).norm_lt_one hw).le)
  let gtilde : ℕ → ℂ → ℂ := fun k ↦
    if k = 0 then innerCompSeq g (sub 0) else innerCompBlock g (sub (k - 1)) (sub k)
  have hgtilde_inner : ∀ k, Complex.IsInnerFunction (gtilde k) := by
    intro k
    dsimp [gtilde]
    split_ifs
    · exact isInnerFunction_innerCompSeq hg (sub 0)
    · exact isInnerFunction_innerCompBlock hg (sub (k - 1)) (sub k)
  have hgtilde_zero : ∀ k, gtilde k 0 = 0 := by
    intro k
    dsimp [gtilde]
    split_ifs
    · exact innerCompSeq_apply_zero hg0 (sub 0)
    · exact innerCompBlock_apply_zero hg0 (sub (k - 1)) (sub k)
  have hcomp_eq : ∀ n : ℕ, 1 ≤ n → innerCompSeq gtilde n = innerCompSeq g (sub (n - 1)) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction k with
    | zero => simp [gtilde]
    | succ k ih =>
        have hk1 : 1 ≤ k + 1 := by omega
        have hgt : gtilde (k + 1) = innerCompBlock g (sub k) (sub (k + 1)) := by simp [gtilde]
        rw [innerCompSeq_succ, ih hk1, hgt]
        simpa using innerCompBlock_comp_innerCompSeq g (hsub.monotone (Nat.le_succ k))
  have herg_tilde : IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq gtilde) := by
    refine isErgodicSeq_innerBoundarySeq_of_tendsto_tail_prod hgtilde_inner hgtilde_zero ?_
    intro ε hε0 hε1
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨M₀, hM₀⟩ := hmix δ hδ
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (((M₀ : ℝ) + 2) / ε)
    refine ⟨max (K₀ + 1) 2, fun N hN ↦ ?_⟩
    have hNK₀ : K₀ + 1 ≤ N := (le_max_left _ _).trans hN
    have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let m₀ : ℕ := ⌊(N : ℝ) * (1 - ε)⌋₊
    have hm₀_lt : m₀ < N :=
      Nat.floor_lt (mul_nonneg hNpos.le (by linarith)) |>.mpr (by nlinarith)
    have hm₀_le_real : (m₀ : ℝ) ≤ (N : ℝ) * (1 - ε) :=
      Nat.floor_le (mul_nonneg hNpos.le (by linarith))
    have hgap_gt : M₀ + 2 < N - m₀ := by
      have h1 : ((M₀ : ℝ) + 2) / ε < (N : ℝ) := hK₀.trans (Nat.cast_lt.mpr (by omega))
      have h2 : (M₀ : ℝ) + 2 < (N : ℝ) * ε := (div_lt_iff₀ hε0).mp h1
      have h3 : (M₀ : ℝ) + 2 < (N : ℝ) - (m₀ : ℝ) := by linarith [hm₀_le_real, h2]
      have hsub_c : ((N - m₀ : ℕ) : ℝ) = (N : ℝ) - (m₀ : ℝ) := Nat.cast_sub hm₀_lt.le
      have hadd_c : ((M₀ + 2 : ℕ) : ℝ) = (M₀ : ℝ) + 2 := by push_cast; rfl
      rw [← hsub_c, ← hadd_c] at h3
      exact Nat.cast_lt.mp h3
    let raw_lo : ℕ := if m₀ = 0 then 0 else sub (m₀ - 1)
    let lo_idx : ℕ := if m₀ = 0 then 1 else sub (m₀ - 1)
    have hmono_add : ∀ a d : ℕ, d ≤ sub (a + d) - sub a := by
      intro a d
      induction d with
      | zero => simp
      | succ d ih =>
          have hstep : sub (a + d) < sub (a + d + 1) := hsub (Nat.lt_succ_self _)
          have hle : sub a ≤ sub (a + d) := hsub.monotone (Nat.le_add_right a d)
          have hadd1 : a + (d + 1) = a + d + 1 := by omega
          rw [hadd1]; omega
    have hlo_ge1 : 1 ≤ lo_idx := by
      dsimp [lo_idx]; split_ifs with hm0
      · exact le_rfl
      · exact _hsub1 (m₀ - 1)
    have hlo_le_sub : lo_idx ≤ sub (N - 1) := by
      dsimp [lo_idx]; split_ifs with hm0
      · exact _hsub1 (N - 1)
      · exact hsub.monotone (by omega)
    have hM_gt : M₀ < sub (N - 1) - lo_idx := by
      dsimp [lo_idx]; split_ifs with hm0
      · have h1 := hmono_add 0 (N - 1); rw [zero_add] at h1
        have hsub0 : 1 ≤ sub 0 := _hsub1 0; omega
      · have h1 := hmono_add (m₀ - 1) (N - m₀)
        have hidx_eq : m₀ - 1 + (N - m₀) = N - 1 := by omega
        rw [hidx_eq] at h1; omega
    have hM_lt : sub (N - 1) - lo_idx < sub (N - 1) := by omega
    have hprod_le : ∏ k ∈ Finset.Ico m₀ N, ‖deriv (gtilde k) 0‖ ≤
        ∏ j ∈ Finset.Ico lo_idx (sub (N - 1)), ‖deriv (g j) 0‖ := by
      have h1 : (∏ k ∈ Finset.Ico m₀ N, deriv (gtilde k) 0) =
          deriv (innerCompBlock gtilde m₀ N) 0 :=
        (deriv_innerCompBlock_zero hgtilde_inner hgtilde_zero hm₀_lt.le).symm
      have hraw_eq : ∏ k ∈ Finset.Ico m₀ N, ‖deriv (gtilde k) 0‖ =
          ∏ j ∈ Finset.Ico raw_lo (sub (N - 1)), ‖deriv (g j) 0‖ := by
        have hraw_le : raw_lo ≤ sub (N - 1) := by
          dsimp [raw_lo]; split_ifs with hm0
          · exact Nat.zero_le _
          · exact hsub.monotone (by omega)
        rw [← norm_prod, h1, innerCompBlock_sub_eq g hsub m₀ N hm₀_lt,
          deriv_innerCompBlock_zero hg hg0 hraw_le, norm_prod]
      rw [hraw_eq]
      dsimp [raw_lo, lo_idx]
      split_ifs with hm0
      · have hIco : Finset.Ico 0 (sub (N - 1)) =
            Finset.Ico 0 1 ∪ Finset.Ico 1 (sub (N - 1)) :=
          (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le 1) (_hsub1 (N - 1))).symm
        rw [hIco, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 1 (sub (N - 1)))]
        have hp0 : ∏ j ∈ Finset.Ico 0 1, ‖deriv (g j) 0‖ ≤ 1 := by simp [hd_le1 0]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hp0
      · exact le_rfl
    have hsub_eq : sub (N - 1) - (sub (N - 1) - lo_idx) = lo_idx :=
      Nat.sub_sub_self hlo_le_sub
    have hbd := hM₀ (sub (N - 1)) (sub (N - 1) - lo_idx) hM_gt hM_lt
    rw [hsub_eq] at hbd
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
    exact hprod_le.trans_lt hbd
  intro φ hφ
  refine (herg_tilde φ hφ).congr fun N ↦ integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  congr 1
  congr 1
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [innerBoundarySeq_def, innerBoundarySeq_def, hcomp_eq n hn1]


end SpecificScenarios

end Papers.arxiv_2405_06411
