module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.DrawZeroDichotomy
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Spectral Criterion Infrastructure and Layer-Cake Bound (`Theorem~\ref{thm:3}`)

This module develops the structural and analytic ingredients for `Theorem~\ref{thm:3}` of
`arXiv:2406.00831v1`:

1. Core definitions `alphaCap`, `betaCap`, `alphaCapFin`, `betaCapFin`, `stepTransitionProb`,
   `cEntry`, `cMatrix`, and `expectedGameDuration`.
2. Analyticity, positivity, convexity/monotonicity, and mean-value bounds for `deriv (pgf id χ)`
   on `[0, 1)`.
3. Strict interior positivity of `winProb` and `lossProb` (hence `alphaCap, betaCap ∈ (0, 1)`)
   when `χ.real {0} < 1` and $p_{-1}, p_0, p_1 > 0$.
4. Irreducibility and sub-unit Perron root bound for `cMatrix` (`\eqref{spec_radius_bound}`).
5. Degenerate `χ.real {0} = 1` duration vanishing and the layer-cake estimate
   `\eqref{exp_time_1}`.

## Main declarations

- `Papers.arxiv_2406_00831.alphaCap`, `Papers.arxiv_2406_00831.betaCap`,
  `Papers.arxiv_2406_00831.stepTransitionProb`, `Papers.arxiv_2406_00831.cEntry`,
  `Papers.arxiv_2406_00831.cMatrix`, `Papers.arxiv_2406_00831.expectedGameDuration`
- `Papers.arxiv_2406_00831.winProb_pos_and_lossProb_pos`
- `Papers.arxiv_2406_00831.cMatrix_isIrreducible`,
  `Papers.arxiv_2406_00831.perronRoot_cMatrix_lt_one`
- `Papers.arxiv_2406_00831.expectedGameDuration_le_tsum_drawFinProb`

## Source correspondence

- `arXiv:2406.00831v1` §4 (`\eqref{alpha}`–`\eqref{thm:3:eq}`): `alphaCap`, `betaCap`, `cEntry`.
- `arXiv:2406.00831v1` §6.5 (`\eqref{exp_time_1}`, `Theorem~\ref{thm:perron_frobenius}`,
  `\eqref{spec_radius_bound}`): `expectedGameDuration_le_tsum_drawFinProb`,
  `cMatrix_isIrreducible`, `perronRoot_cMatrix_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MeasureTheory Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Core quantities for `Theorem~\ref{thm:3}` -/

section CoreDefinitions

/-- Infinite-horizon winning combination $\alpha_{i,j}$ (`\eqref{alpha}`). -/
def alphaCap (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) : ℝ :=
  pm1 * winProb χ pm1 p0 p1 κ j (i - 1) +
    p0 * winProb χ pm1 p0 p1 κ j i +
    p1 * winProb χ pm1 p0 p1 κ j (i + 1)

/-- Infinite-horizon non-losing combination $\beta_{i,j}$ (`\eqref{beta}`). -/
def betaCap (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) : ℝ :=
  pm1 * (1 - lossProb χ pm1 p0 p1 κ j (i - 1)) +
    p0 * (1 - lossProb χ pm1 p0 p1 κ j i) +
    p1 * (1 - lossProb χ pm1 p0 p1 κ j (i + 1))

/-- Finite-horizon winning combination $\alpha_{i,j}^{(n)}$. -/
def alphaCapFin (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n i j : ℕ) : ℝ :=
  pm1 * winFinProb χ pm1 p0 p1 κ n j (i - 1) +
    p0 * winFinProb χ pm1 p0 p1 κ n j i +
    p1 * winFinProb χ pm1 p0 p1 κ n j (i + 1)

/-- Finite-horizon non-losing combination $\beta_{i,j}^{(n)}$. -/
def betaCapFin (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n i j : ℕ) : ℝ :=
  pm1 * (1 - lossFinProb χ pm1 p0 p1 κ n j (i - 1)) +
    p0 * (1 - lossFinProb χ pm1 p0 p1 κ n j i) +
    p1 * (1 - lossFinProb χ pm1 p0 p1 κ n j (i + 1))

/-- One-step edge-weight transition probability $p_{a - b}$. -/
def stepTransitionProb (pm1 p0 p1 : ℝ) (a b : ℕ) : ℝ :=
  if a = b + 1 then p1 else if a = b then p0 else if b = a + 1 then pm1 else 0

/-- Entry $C_{(s,t)}^{(i,j)}$ of the two-step derivative matrix (`\eqref{intermediate_11}`). -/
def cEntry (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j s t : ℕ) : ℝ :=
  if (i + 1 = s ∨ i = s ∨ s + 1 = i) ∧ (j + 1 = t ∨ j = t ∨ t + 1 = j) then
    deriv (TauCeti.Probability.pgf id χ) (betaCap χ pm1 p0 p1 κ s t) *
      deriv (TauCeti.Probability.pgf id χ) (alphaCap χ pm1 p0 p1 κ t i) *
      stepTransitionProb pm1 p0 p1 i s * stepTransitionProb pm1 p0 p1 j t
  else 0

/-- The $(\kappa - 1)^2 \times (\kappa - 1)^2$ two-step Perron–Frobenius matrix $\mathcal{C}$
indexed by `(Fin (κ - 1) × Fin (κ - 1))`, with `a = (i - 1, j - 1)` and `b = (s - 1, t - 1)`. -/
def cMatrix (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ : ℕ) :
    Matrix (Fin (κ - 1) × Fin (κ - 1)) (Fin (κ - 1) × Fin (κ - 1)) ℝ :=
  Matrix.of fun a b ↦ cEntry χ pm1 p0 p1 κ (a.1.1 + 1) (a.2.1 + 1) (b.1.1 + 1) (b.2.1 + 1)

/-- Expected game duration $\mathbb{E}[\mathcal{T}_{i,j}] \in [0, \infty]$ from the root `[]`. -/
def expectedGameDuration (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) : ℝ≥0∞ :=
  ∫⁻ t : GameTree, ENat.toENNReal (gameDuration t κ i j [])
    ∂(gwEdgeWeightedMeasure χ pm1 p0 p1)

theorem alphaCap_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) :
    alphaCap χ pm1 p0 p1 κ i j =
      pm1 * winProb χ pm1 p0 p1 κ j (i - 1) +
        p0 * winProb χ pm1 p0 p1 κ j i +
        p1 * winProb χ pm1 p0 p1 κ j (i + 1) := rfl

theorem betaCap_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) :
    betaCap χ pm1 p0 p1 κ i j =
      pm1 * (1 - lossProb χ pm1 p0 p1 κ j (i - 1)) +
        p0 * (1 - lossProb χ pm1 p0 p1 κ j i) +
        p1 * (1 - lossProb χ pm1 p0 p1 κ j (i + 1)) := rfl

theorem alphaCapFin_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n i j : ℕ) :
    alphaCapFin χ pm1 p0 p1 κ n i j =
      pm1 * winFinProb χ pm1 p0 p1 κ n j (i - 1) +
        p0 * winFinProb χ pm1 p0 p1 κ n j i +
        p1 * winFinProb χ pm1 p0 p1 κ n j (i + 1) := rfl

theorem betaCapFin_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n i j : ℕ) :
    betaCapFin χ pm1 p0 p1 κ n i j =
      pm1 * (1 - lossFinProb χ pm1 p0 p1 κ n j (i - 1)) +
        p0 * (1 - lossFinProb χ pm1 p0 p1 κ n j i) +
        p1 * (1 - lossFinProb χ pm1 p0 p1 κ n j (i + 1)) := rfl

theorem stepTransitionProb_def (pm1 p0 p1 : ℝ) (a b : ℕ) :
    stepTransitionProb pm1 p0 p1 a b =
      if a = b + 1 then p1 else if a = b then p0 else if b = a + 1 then pm1 else 0 := rfl

theorem cEntry_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j s t : ℕ) :
    cEntry χ pm1 p0 p1 κ i j s t =
      if (i + 1 = s ∨ i = s ∨ s + 1 = i) ∧ (j + 1 = t ∨ j = t ∨ t + 1 = j) then
        deriv (TauCeti.Probability.pgf id χ) (betaCap χ pm1 p0 p1 κ s t) *
          deriv (TauCeti.Probability.pgf id χ) (alphaCap χ pm1 p0 p1 κ t i) *
          stepTransitionProb pm1 p0 p1 i s * stepTransitionProb pm1 p0 p1 j t
      else 0 := rfl

theorem cMatrix_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ : ℕ) :
    cMatrix χ pm1 p0 p1 κ =
      Matrix.of fun a b ↦
        cEntry χ pm1 p0 p1 κ (a.1.1 + 1) (a.2.1 + 1) (b.1.1 + 1) (b.2.1 + 1) := rfl

@[simp, grind =]
theorem cMatrix_apply (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ : ℕ)
    (a b : Fin (κ - 1) × Fin (κ - 1)) :
    cMatrix χ pm1 p0 p1 κ a b =
      cEntry χ pm1 p0 p1 κ (a.1.1 + 1) (a.2.1 + 1) (b.1.1 + 1) (b.2.1 + 1) := rfl

theorem expectedGameDuration_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j : ℕ) :
    expectedGameDuration χ pm1 p0 p1 κ i j =
      ∫⁻ t : GameTree, ENat.toENNReal (gameDuration t κ i j [])
        ∂(gwEdgeWeightedMeasure χ pm1 p0 p1) := rfl

theorem stepTransitionProb_nonneg {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0)
    (hp1 : 0 ≤ p1) (a b : ℕ) : 0 ≤ stepTransitionProb pm1 p0 p1 a b := by
  rw [stepTransitionProb_def]; split_ifs <;> linarith

theorem stepTransitionProb_pos_of_adj {pm1 p0 p1 : ℝ} (hpm1 : 0 < pm1) (hp0 : 0 < p0)
    (hp1 : 0 < p1) {a b : ℕ} (h : a + 1 = b ∨ a = b ∨ b + 1 = a) :
    0 < stepTransitionProb pm1 p0 p1 a b := by
  rw [stepTransitionProb_def]
  rcases h with h1 | rfl | h3
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1.symm]; exact hpm1
  · rw [ite_eq_right (by omega), ite_eq_left rfl]; exact hp0
  · rw [ite_eq_left h3.symm]; exact hp1

/-- Product expansion of `cEntry`, dropping the adjacency indicator when edge probabilities vanish
outside `{-1, 0, 1}`. -/
theorem cEntry_eq_mul (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ i j s t : ℕ) :
    cEntry χ pm1 p0 p1 κ i j s t =
      deriv (TauCeti.Probability.pgf id χ) (betaCap χ pm1 p0 p1 κ s t) *
        deriv (TauCeti.Probability.pgf id χ) (alphaCap χ pm1 p0 p1 κ t i) *
        stepTransitionProb pm1 p0 p1 i s * stepTransitionProb pm1 p0 p1 j t := by
  rw [cEntry_def]; split_ifs with h
  · rfl
  · by_cases hi : i + 1 = s ∨ i = s ∨ s + 1 = i
    · have hj : ¬(j + 1 = t ∨ j = t ∨ t + 1 = j) := fun hj ↦ h ⟨hi, hj⟩
      have hs0 : stepTransitionProb pm1 p0 p1 j t = 0 := by
        rw [stepTransitionProb_def]; split_ifs <;> first | omega | rfl
      rw [hs0, mul_zero]
    · have hs0 : stepTransitionProb pm1 p0 p1 i s = 0 := by
        rw [stepTransitionProb_def]; split_ifs <;> first | omega | rfl
      rw [hs0, mul_zero, zero_mul]

end CoreDefinitions

/-! ### 2. Analyticity, positivity, and monotonicity of `deriv (pgf id χ)` -/

section PGFDerivative

variable (χ : Measure ℕ) [IsProbabilityMeasure χ]

private lemma differentiableOn_pgf_Ioo :
    DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Ioo (-1) 1) :=
  (TauCeti.Probability.analyticOnNhd_pgf χ).differentiableOn

/-- Continuity of `deriv (pgf id χ)` on `(-1, 1)`. -/
theorem continuousOn_deriv_pgf :
    ContinuousOn (deriv (TauCeti.Probability.pgf id χ)) (Ioo (-1) 1) :=
  (TauCeti.Probability.analyticOnNhd_pgf χ).deriv.continuousOn

private lemma differentiableOn_deriv_pgf :
    DifferentiableOn ℝ (deriv (TauCeti.Probability.pgf id χ)) (Ioo (-1) 1) :=
  (TauCeti.Probability.analyticOnNhd_pgf χ).deriv.differentiableOn

private lemma deriv_pgf_eq_tsum {y : ℝ} (hy : |y| < 1) :
    deriv (TauCeti.Probability.pgf id χ) y =
      ∑' k : ℕ, (k : ℝ) * χ.real {k} * y ^ (k - 1) := by
  have hy_ball : ‖y‖ₑ < 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one]
    simpa only [Real.norm_eq_abs] using hy
  rw [← iteratedDeriv_one,
    (TauCeti.Probability.hasFPowerSeriesOnBall_pgf χ).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      hy_ball 1]
  simp_rw [Nat.descFactorial_one]

private lemma summable_deriv_pgf {y : ℝ} (hy : |y| < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * χ.real {k} * y ^ (k - 1)) := by
  have h1 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 1 * |y| ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa only [Real.norm_eq_abs, abs_abs] using hy)
  have h2 : Summable (fun m : ℕ ↦ |y| ^ m) :=
    summable_geometric_of_lt_one (abs_nonneg y) hy
  have hadd : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * |y| ^ m) := by
    refine (h1.add h2).congr fun m ↦ ?_
    push_cast; ring
  have hmaj : Summable (fun k : ℕ ↦ (k : ℝ) * |y| ^ (k - 1)) :=
    (summable_nat_add_iff 1).mp (by simpa using hadd)
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k),
    Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs]
  have hle : χ.real {k} ≤ 1 := measureReal_le_one
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg k) hle)
    (pow_nonneg (abs_nonneg y) _)

/-- Whenever `χ.real {0} < 1`, the derivative of `pgf id χ` is strictly positive on `(0, 1)`. -/
theorem deriv_pgf_pos_of_mem_Ioo (h0 : χ.real {0} < 1) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (TauCeti.Probability.pgf id χ) y := by
  have hcompl : ({0} : Set ℕ)ᶜ = Set.Ici 1 := by ext k; simp; omega
  have hpos_sum : 0 < χ.real (Set.Ici 1) := by
    rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_singleton 0)]; linarith
  obtain ⟨m, hm1, hm_pos⟩ : ∃ m : ℕ, 1 ≤ m ∧ 0 < χ.real {m} := by
    by_contra hall; push Not at hall
    have hzero : χ (Set.Ici 1) = 0 := by
      rw [← Set.biUnion_of_singleton (Set.Ici 1), measure_biUnion_null_iff (Set.to_countable _)]
      intro k hk
      have heq : χ.real {k} = 0 := le_antisymm (hall k hk) measureReal_nonneg
      rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top χ _)] at heq
    rw [Measure.real, hzero, ENNReal.toReal_zero] at hpos_sum
    exact lt_irrefl 0 hpos_sum
  have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  rw [deriv_pgf_eq_tsum χ hy_abs]
  have hsum := summable_deriv_pgf χ hy_abs
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) * χ.real {k} * y ^ (k - 1) := fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg) (pow_nonneg hy.1.le _)
  have hm_term_pos : 0 < (m : ℝ) * χ.real {m} * y ^ (m - 1) :=
    mul_pos (mul_pos (by exact_mod_cast hm1) hm_pos) (pow_pos hy.1 _)
  exact hsum.tsum_pos hnn m hm_term_pos

/-- On `[0, 1)`, `deriv (pgf id χ)` is nonnegative. -/
theorem deriv_pgf_nonneg_of_mem_Ico {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ deriv (TauCeti.Probability.pgf id χ) y := by
  have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  rw [deriv_pgf_eq_tsum χ hy_abs]
  exact tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg) (pow_nonneg hy.1 _)

/-- The derivative `deriv (pgf id χ)` is monotone increasing on `[0, 1)`. -/
theorem monotoneOn_deriv_pgf_Ico :
    MonotoneOn (deriv (TauCeti.Probability.pgf id χ)) (Ico (0 : ℝ) 1) := by
  have hsub : Ico (0 : ℝ) 1 ⊆ Ioo (-1) 1 := fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    ((continuousOn_deriv_pgf χ).mono hsub)
    ((differentiableOn_deriv_pgf χ).mono (interior_subset.trans hsub)) fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx_ball : ‖x‖ₑ < 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  rw [← iteratedDeriv_one (f := deriv (TauCeti.Probability.pgf id χ)), ← iteratedDeriv_succ',
    (TauCeti.Probability.hasFPowerSeriesOnBall_pgf χ).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      hx_ball 2]
  exact tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (pow_nonneg hx.1.le _)

/-- Mean-value upper bound `G(b) - G(a) ≤ G'(b) * (b - a)` for `0 ≤ a ≤ b < 1`. -/
theorem pgf_sub_le_deriv_right {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hb : b ∈ Ico (0 : ℝ) 1) (hab : a ≤ b) :
    TauCeti.Probability.pgf id χ b - TauCeti.Probability.pgf id χ a ≤
      deriv (TauCeti.Probability.pgf id χ) b * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcc_sub : Icc a b ⊆ Icc (-1 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩
    have hoo_sub : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (TauCeti.Probability.pgf id χ) hlt
      ((continuousOn_pgf_Icc χ).mono hcc_sub) ((differentiableOn_pgf_Ioo χ).mono hoo_sub)
    have hξ_mem : ξ ∈ Ico (0 : ℝ) 1 := ⟨le_trans ha.1 hξ.1.le, lt_trans hξ.2 hb.2⟩
    have hmono := monotoneOn_deriv_pgf_Ico χ hξ_mem hb hξ.2.le
    rw [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hmono
    exact hmono

end PGFDerivative

/-! ### 3. Interior positivity of $w_{i,j}, \ell_{i,j}$ and $\alpha_{i,j}, \beta_{i,j} \in (0, 1)$
-/

section InteriorPositivity

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 < pm1) (hp0 : 0 < p0) (hp1 : 0 < p1) (hsum : pm1 + p0 + p1 = 1)

include hpm1 hp0 hp1 hsum

private lemma winProb_add_lossProb_bounds (κ i j : ℕ) :
    0 ≤ winProb χ pm1 p0 p1 κ i j ∧ winProb χ pm1 p0 p1 κ i j ≤ 1 ∧
      0 ≤ lossProb χ pm1 p0 p1 κ i j ∧ lossProb χ pm1 p0 p1 κ i j ≤ 1 :=
  ⟨winProb_nonneg χ pm1 p0 p1 κ i j, winProb_le_one χ hpm1.le hp0.le hp1.le hsum κ i j,
    lossProb_nonneg χ pm1 p0 p1 κ i j, lossProb_le_one χ hpm1.le hp0.le hp1.le hsum κ i j⟩

/-- When `χ.real {0} < 1` and $p_{-1}, p_0, p_1 > 0$, all interior winning and losing
probabilities $w_{i,j}, \ell_{i,j}$ are strictly positive. -/
theorem winProb_pos_and_lossProb_pos (h0 : χ.real {0} < 1) (κ : ℕ) :
    ∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ →
      0 < winProb χ pm1 p0 p1 κ i j ∧ 0 < lossProb χ pm1 p0 p1 κ i j := by
  have hG : StrictMonoOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) :=
    (strictMonoOn_pgf_Icc_iff χ).mpr h0
  have hdown : ∀ d : ℕ, ∀ m : ℕ, κ - m = d → 1 ≤ m → m < κ →
      (∀ j, 1 ≤ j → j < κ → 0 < winProb χ pm1 p0 p1 κ m j) ∧
      (∀ i, 1 ≤ i → i < κ → 0 < lossProb χ pm1 p0 p1 κ i m) := by
    intro d; induction d with
    | zero => intro m hdm _ hmκ; omega
    | succ d ih =>
      intro m hdm hm0 hmκ
      have hw : ∀ j, 1 ≤ j → j < κ → 0 < winProb χ pm1 p0 p1 κ m j := by
        intro j hj0 hjκ
        have hl_succ : 0 < lossProb χ pm1 p0 p1 κ j (m + 1) := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmκ) with hmk | hmk
          · rw [lossProb_of_loss_boundary χ hpm1.le hp0.le hp1.le hsum κ (by omega)
              (Or.inr (le_of_eq hmk.symm))]
            exact one_pos
          · exact (ih (m + 1) (by omega) (by omega) hmk).2 j hj0 hjκ
        let arg : ℝ := 1 - p1 * lossProb χ pm1 p0 p1 κ j (m + 1) -
          p0 * lossProb χ pm1 p0 p1 κ j m - pm1 * lossProb χ pm1 p0 p1 κ j (m - 1)
        have hb1 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ j (m + 1)
        have hb2 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ j m
        have hb3 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ j (m - 1)
        have harg_mem : arg ∈ Icc (0 : ℝ) 1 :=
          ⟨by dsimp [arg]; nlinarith, by dsimp [arg]; nlinarith⟩
        have harg_lt : arg < 1 := by dsimp [arg]; nlinarith
        have hG_lt : TauCeti.Probability.pgf id χ arg < 1 := by
          simpa using hG harg_mem ⟨zero_le_one, le_rfl⟩ harg_lt
        rw [winProb_eq χ hpm1.le hp0.le hp1.le hsum hm0 hmκ hj0 hjκ]
        change 0 < 1 - TauCeti.Probability.pgf id χ arg
        linarith
      refine ⟨hw, fun i hi0 hiκ ↦ ?_⟩
      let arg : ℝ := p1 * winProb χ pm1 p0 p1 κ m (i + 1) +
        p0 * winProb χ pm1 p0 p1 κ m i + pm1 * winProb χ pm1 p0 p1 κ m (i - 1)
      have hb1 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ m (i + 1)
      have hb2 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ m i
      have hb3 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ m (i - 1)
      have hwi := hw i hi0 hiκ
      have harg_pos : 0 < arg := by dsimp [arg]; nlinarith
      have harg_mem : arg ∈ Icc (0 : ℝ) 1 := ⟨harg_pos.le, by dsimp [arg]; nlinarith⟩
      have hG_pos : 0 < TauCeti.Probability.pgf id χ arg := by
        have h0_le : 0 ≤ TauCeti.Probability.pgf id χ 0 := by
          rw [TauCeti.Probability.pgf_zero]; exact measureReal_nonneg
        exact lt_of_le_of_lt h0_le (hG ⟨le_rfl, zero_le_one⟩ harg_mem harg_pos)
      rw [lossProb_eq χ hpm1.le hp0.le hp1.le hsum hi0 hiκ hm0 hmκ]
      exact hG_pos
  intro i j hi0 hiκ hj0 hjκ
  exact ⟨(hdown (κ - i) i rfl hi0 hiκ).1 j hj0 hjκ,
    (hdown (κ - j) j rfl hj0 hjκ).2 i hi0 hiκ⟩

private lemma winProb_lt_one_and_lossProb_lt_one (h0 : χ.real {0} < 1) {κ i j : ℕ}
    (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    winProb χ pm1 p0 p1 κ i j < 1 ∧ lossProb χ pm1 p0 p1 κ i j < 1 := by
  obtain ⟨hw, hl⟩ := winProb_pos_and_lossProb_pos χ hpm1 hp0 hp1 hsum h0 κ i j hi0 hiκ hj0 hjκ
  have hle := winProb_add_lossProb_le_one χ hpm1.le hp0.le hp1.le hsum κ i j
  exact ⟨by linarith, by linarith⟩

/-- Every interior $\alpha_{i,j}$ lies strictly in `(0, 1)` when `χ.real {0} < 1` and
$p_{-1}, p_0, p_1 > 0$. -/
theorem alphaCap_mem_Ioo (h0 : χ.real {0} < 1) {κ i j : ℕ}
    (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    alphaCap χ pm1 p0 p1 κ i j ∈ Ioo (0 : ℝ) 1 := by
  have hw_m1_pos : 0 < winProb χ pm1 p0 p1 κ j (i - 1) := by
    rcases eq_or_lt_of_le hi0 with rfl | hi2
    · rw [Nat.sub_self, winProb_of_win_boundary χ hpm1.le hp0.le hp1.le hsum κ (Or.inr rfl)]
      exact one_pos
    · exact (winProb_pos_and_lossProb_pos χ hpm1 hp0 hp1 hsum h0 κ j (i - 1)
        hj0 hjκ (by omega) (by omega)).1
  have hw_i_lt : winProb χ pm1 p0 p1 κ j i < 1 :=
    (winProb_lt_one_and_lossProb_lt_one χ hpm1 hp0 hp1 hsum h0 hj0 hjκ hi0 hiκ).1
  have hb1 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ j (i - 1)
  have hb2 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ j i
  have hb3 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ j (i + 1)
  rw [alphaCap_def]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Every interior $\beta_{i,j}$ lies strictly in `(0, 1)` when `χ.real {0} < 1` and
$p_{-1}, p_0, p_1 > 0$. -/
theorem betaCap_mem_Ioo (h0 : χ.real {0} < 1) {κ i j : ℕ}
    (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    betaCap χ pm1 p0 p1 κ i j ∈ Ioo (0 : ℝ) 1 := by
  have hl_m1_lt : lossProb χ pm1 p0 p1 κ j (i - 1) < 1 := by
    rcases eq_or_lt_of_le hi0 with rfl | hi2
    · rw [Nat.sub_self, lossProb_of_win_boundary χ hpm1.le hp0.le hp1.le hsum κ (Or.inr rfl)]
      exact zero_lt_one
    · exact (winProb_lt_one_and_lossProb_lt_one χ hpm1 hp0 hp1 hsum h0 hj0 hjκ
        (by omega) (by omega)).2
  have hl_i_pos : 0 < lossProb χ pm1 p0 p1 κ j i :=
    (winProb_pos_and_lossProb_pos χ hpm1 hp0 hp1 hsum h0 κ j i hj0 hjκ hi0 hiκ).2
  have hb1 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ j (i - 1)
  have hb2 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ j i
  have hb3 := winProb_add_lossProb_bounds χ hpm1 hp0 hp1 hsum κ j (i + 1)
  rw [betaCap_def]
  exact ⟨by nlinarith, by nlinarith⟩

/-- When $d_{i', j'} = 0$ on all interior states, $\alpha_{i, j} = \beta_{i, j}$ for all $i$ and
$1 \le j < \kappa$. -/
theorem alphaCap_eq_betaCap_of_drawProb_eq_zero {κ : ℕ}
    (hd : ∀ i' j', 1 ≤ i' → i' < κ → 1 ≤ j' → j' < κ → drawProb χ pm1 p0 p1 κ i' j' = 0)
    {i j : ℕ} (hj0 : 1 ≤ j) (hjκ : j < κ) :
    alphaCap χ pm1 p0 p1 κ i j = betaCap χ pm1 p0 p1 κ i j := by
  have h1sub : ∀ k, winProb χ pm1 p0 p1 κ j k = 1 - lossProb χ pm1 p0 p1 κ j k := by
    intro k
    have hdk : drawProb χ pm1 p0 p1 κ j k = 0 := by
      by_cases hk0 : k = 0
      · exact drawProb_of_boundary χ hpm1.le hp0.le hp1.le hsum κ (Or.inr (Or.inr (Or.inl hk0)))
      · by_cases hkκ : κ ≤ k
        · exact drawProb_of_boundary χ hpm1.le hp0.le hp1.le hsum κ (Or.inr (Or.inr (Or.inr hkκ)))
        · exact hd j k hj0 hjκ (by omega) (by omega)
    linarith [winProb_add_lossProb_add_drawProb_eq_one χ hpm1.le hp0.le hp1.le hsum κ j k]
  rw [alphaCap_def, betaCap_def, h1sub (i - 1), h1sub i, h1sub (i + 1)]

end InteriorPositivity

/-! ### 4. Irreducibility and Perron root `< 1` for `cMatrix` -/

section PerronMatrix

private lemma rowSum_cMatrix_eq (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ : ℕ)
    (a : Fin (κ - 1) × Fin (κ - 1)) :
    ∑ b : Fin (κ - 1) × Fin (κ - 1), cMatrix χ pm1 p0 p1 κ a b =
      ∑ s ∈ Finset.Ico 1 κ, ∑ t ∈ Finset.Ico 1 κ,
        cEntry χ pm1 p0 p1 κ (a.1.1 + 1) (a.2.1 + 1) s t := by
  rw [Fintype.sum_prod_type]
  simp only [cMatrix_apply]
  have hshift : ∀ f : ℕ → ℝ,
      (∑ s : Fin (κ - 1), f (s.1 + 1)) = ∑ s ∈ Finset.Ico 1 κ, f s := by
    intro f
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ f (x + 1)), Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [add_comm]
  rw [hshift (fun s ↦ ∑ y : Fin (κ - 1),
    cEntry χ pm1 p0 p1 κ (a.1.1 + 1) (a.2.1 + 1) s (y.1 + 1))]
  simp_rw [hshift]

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 < pm1) (hp0 : 0 < p0) (hp1 : 0 < p1) (hsum : pm1 + p0 + p1 = 1)

include hpm1 hp0 hp1 hsum

private lemma cEntry_nonneg (h0 : χ.real {0} < 1) {κ i j s t : ℕ}
    (hi0 : 1 ≤ i) (hiκ : i < κ) (hs0 : 1 ≤ s) (hsκ : s < κ) (ht0 : 1 ≤ t) (htκ : t < κ) :
    0 ≤ cEntry χ pm1 p0 p1 κ i j s t := by
  rw [cEntry_eq_mul]
  have ha := alphaCap_mem_Ioo χ hpm1 hp0 hp1 hsum h0 ht0 htκ hi0 hiκ
  have hb := betaCap_mem_Ioo χ hpm1 hp0 hp1 hsum h0 hs0 hsκ ht0 htκ
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (deriv_pgf_nonneg_of_mem_Ico χ ⟨hb.1.le, hb.2⟩)
    (deriv_pgf_nonneg_of_mem_Ico χ ⟨ha.1.le, ha.2⟩))
    (stepTransitionProb_nonneg hpm1.le hp0.le hp1.le i s))
    (stepTransitionProb_nonneg hpm1.le hp0.le hp1.le j t)

private lemma cEntry_pos_of_adj (h0 : χ.real {0} < 1) {κ i j s t : ℕ}
    (hi0 : 1 ≤ i) (hiκ : i < κ) (hs0 : 1 ≤ s) (hsκ : s < κ) (ht0 : 1 ≤ t) (htκ : t < κ)
    (his : i + 1 = s ∨ i = s ∨ s + 1 = i) (hjt : j + 1 = t ∨ j = t ∨ t + 1 = j) :
    0 < cEntry χ pm1 p0 p1 κ i j s t := by
  rw [cEntry_eq_mul]
  have ha := alphaCap_mem_Ioo χ hpm1 hp0 hp1 hsum h0 ht0 htκ hi0 hiκ
  have hb := betaCap_mem_Ioo χ hpm1 hp0 hp1 hsum h0 hs0 hsκ ht0 htκ
  exact mul_pos (mul_pos (mul_pos
    (deriv_pgf_pos_of_mem_Ioo χ h0 hb)
    (deriv_pgf_pos_of_mem_Ioo χ h0 ha))
    (stepTransitionProb_pos_of_adj hpm1 hp0 hp1 his))
    (stepTransitionProb_pos_of_adj hpm1 hp0 hp1 hjt)

/-- When `χ.real {0} < 1` and $p_{-1}, p_0, p_1 > 0$ with `2 ≤ κ`, the matrix `cMatrix` is
irreducible via horizontal then vertical lattice walks in its support digraph. -/
theorem cMatrix_isIrreducible (h0 : χ.real {0} < 1) {κ : ℕ} (hκ : 2 ≤ κ) :
    (cMatrix χ pm1 p0 p1 κ).IsIrreducible := by
  let C := cMatrix χ pm1 p0 p1 κ
  have hnn : ∀ a b, 0 ≤ C a b := fun a b ↦ by
    have := a.1.isLt; have := b.1.isLt; have := b.2.isLt
    exact cEntry_nonneg χ hpm1 hp0 hp1 hsum h0 (Nat.succ_pos _) (by omega)
      (Nat.succ_pos _) (by omega) (Nat.succ_pos _) (by omega)
  have hadj : ∀ a b : Fin (κ - 1) × Fin (κ - 1),
      ((a.1.1 + 1 = b.1.1 ∨ a.1.1 = b.1.1 ∨ b.1.1 + 1 = a.1.1) ∧
       (a.2.1 + 1 = b.2.1 ∨ a.2.1 = b.2.1 ∨ b.2.1 + 1 = a.2.1)) →
      C.supportDigraph.Adj a b := fun a b ⟨h1, h2⟩ ↦ by
    have := a.1.isLt; have := b.1.isLt; have := b.2.isLt
    dsimp only [C]
    rw [Matrix.supportDigraph_adj, cMatrix_apply]
    exact cEntry_pos_of_adj χ hpm1 hp0 hp1 hsum h0 (Nat.succ_pos _) (by omega)
      (Nat.succ_pos _) (by omega) (Nat.succ_pos _) (by omega) (by omega) (by omega)
  have hwalk_row_le : ∀ (j i₁ i₂ : Fin (κ - 1)), i₁ ≤ i₂ →
      Relation.ReflTransGen C.supportDigraph.Adj (i₁, j) (i₂, j) := by
    intro j i₁ i₂ hle
    have hnat : ∀ d : ℕ, ∀ x y : Fin (κ - 1), y.1 - x.1 = d → x ≤ y →
        Relation.ReflTransGen C.supportDigraph.Adj (x, j) (y, j) := by
      intro d; induction d with
      | zero =>
        intro x y hd hxy
        have : x.1 ≤ y.1 := hxy
        have : x = y := Fin.ext (by omega)
        subst this; exact .refl
      | succ d ih =>
        intro x y hd hxy
        have := y.isLt; have : x.1 ≤ y.1 := hxy
        let x' : Fin (κ - 1) := ⟨x.1 + 1, by omega⟩
        have hstep : C.supportDigraph.Adj (x, j) (x', j) :=
          hadj (x, j) (x', j) ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
        exact Relation.ReflTransGen.head hstep
          (ih x' y (by dsimp [x']; omega) (Fin.le_def.mpr (by dsimp [x']; omega)))
    exact hnat (i₂.1 - i₁.1) i₁ i₂ rfl hle
  have hwalk_row_ge : ∀ (j i₁ i₂ : Fin (κ - 1)), i₂ ≤ i₁ →
      Relation.ReflTransGen C.supportDigraph.Adj (i₁, j) (i₂, j) := by
    intro j i₁ i₂ hle
    have hnat : ∀ d : ℕ, ∀ x y : Fin (κ - 1), x.1 - y.1 = d → y ≤ x →
        Relation.ReflTransGen C.supportDigraph.Adj (x, j) (y, j) := by
      intro d; induction d with
      | zero =>
        intro x y hd hyx
        have : y.1 ≤ x.1 := hyx
        have : x = y := Fin.ext (by omega)
        subst this; exact .refl
      | succ d ih =>
        intro x y hd hyx
        have := x.isLt; have : y.1 ≤ x.1 := hyx
        let x' : Fin (κ - 1) := ⟨x.1 - 1, by omega⟩
        have hstep : C.supportDigraph.Adj (x, j) (x', j) :=
          hadj (x, j) (x', j) ⟨Or.inr (Or.inr (by dsimp [x']; omega)), Or.inr (Or.inl rfl)⟩
        exact Relation.ReflTransGen.head hstep
          (ih x' y (by dsimp [x']; omega) (Fin.le_def.mpr (by dsimp [x']; omega)))
    exact hnat (i₁.1 - i₂.1) i₁ i₂ rfl hle
  have hwalk_col_le : ∀ (i j₁ j₂ : Fin (κ - 1)), j₁ ≤ j₂ →
      Relation.ReflTransGen C.supportDigraph.Adj (i, j₁) (i, j₂) := by
    intro i j₁ j₂ hle
    have hnat : ∀ d : ℕ, ∀ x y : Fin (κ - 1), y.1 - x.1 = d → x ≤ y →
        Relation.ReflTransGen C.supportDigraph.Adj (i, x) (i, y) := by
      intro d; induction d with
      | zero =>
        intro x y hd hxy
        have : x.1 ≤ y.1 := hxy
        have : x = y := Fin.ext (by omega)
        subst this; exact .refl
      | succ d ih =>
        intro x y hd hxy
        have := y.isLt; have : x.1 ≤ y.1 := hxy
        let x' : Fin (κ - 1) := ⟨x.1 + 1, by omega⟩
        have hstep : C.supportDigraph.Adj (i, x) (i, x') :=
          hadj (i, x) (i, x') ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        exact Relation.ReflTransGen.head hstep
          (ih x' y (by dsimp [x']; omega) (Fin.le_def.mpr (by dsimp [x']; omega)))
    exact hnat (j₂.1 - j₁.1) j₁ j₂ rfl hle
  have hwalk_col_ge : ∀ (i j₁ j₂ : Fin (κ - 1)), j₂ ≤ j₁ →
      Relation.ReflTransGen C.supportDigraph.Adj (i, j₁) (i, j₂) := by
    intro i j₁ j₂ hle
    have hnat : ∀ d : ℕ, ∀ x y : Fin (κ - 1), x.1 - y.1 = d → y ≤ x →
        Relation.ReflTransGen C.supportDigraph.Adj (i, x) (i, y) := by
      intro d; induction d with
      | zero =>
        intro x y hd hyx
        have : y.1 ≤ x.1 := hyx
        have : x = y := Fin.ext (by omega)
        subst this; exact .refl
      | succ d ih =>
        intro x y hd hyx
        have := x.isLt; have : y.1 ≤ x.1 := hyx
        let x' : Fin (κ - 1) := ⟨x.1 - 1, by omega⟩
        have hstep : C.supportDigraph.Adj (i, x) (i, x') :=
          hadj (i, x) (i, x') ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (by dsimp [x']; omega))⟩
        exact Relation.ReflTransGen.head hstep
          (ih x' y (by dsimp [x']; omega) (Fin.le_def.mpr (by dsimp [x']; omega)))
    exact hnat (j₁.1 - j₂.1) j₁ j₂ rfl hle
  rw [Matrix.isIrreducible_iff_forall_transGen hnn]
  intro a b
  have hloop : C.supportDigraph.Adj a a :=
    hadj a a ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  have hrow : Relation.ReflTransGen C.supportDigraph.Adj (a.1, a.2) (b.1, a.2) :=
    (le_total a.1 b.1).elim (hwalk_row_le a.2 a.1 b.1) (hwalk_row_ge a.2 a.1 b.1)
  have hcol : Relation.ReflTransGen C.supportDigraph.Adj (b.1, a.2) (b.1, b.2) :=
    (le_total a.2 b.2).elim (hwalk_col_le b.1 a.2 b.2) (hwalk_col_ge b.1 a.2 b.2)
  exact Relation.TransGen.head' hloop (hrow.trans hcol)

/-- Under `\eqref{thm:3:eq}` with `χ.real {0} < 1`, $p_{-1}, p_0, p_1 > 0$, and `2 ≤ κ`, the Perron
root of `cMatrix` is strictly less than `1`. -/
theorem perronRoot_cMatrix_lt_one (h0 : χ.real {0} < 1) {κ : ℕ} (hκ : 2 ≤ κ)
    (hC : ∀ i' j', 1 ≤ i' → i' < κ → 1 ≤ j' → j' < κ →
      ∑ s ∈ Finset.Ico 1 κ, ∑ t ∈ Finset.Ico 1 κ, cEntry χ pm1 p0 p1 κ i' j' s t < 1) :
    (cMatrix χ pm1 p0 p1 κ).perronRoot < 1 := by
  let _ : Nonempty (Fin (κ - 1) × Fin (κ - 1)) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  have hIrr := cMatrix_isIrreducible χ hpm1 hp0 hp1 hsum h0 hκ
  have hrow_lt : ∀ a : Fin (κ - 1) × Fin (κ - 1),
      ∑ b : Fin (κ - 1) × Fin (κ - 1), cMatrix χ pm1 p0 p1 κ a b < 1 := by
    intro a
    have := a.1.isLt; have := a.2.isLt
    rw [rowSum_cMatrix_eq]
    exact hC (a.1.1 + 1) (a.2.1 + 1) (Nat.succ_pos _) (by omega) (Nat.succ_pos _) (by omega)
  exact hIrr.perronRoot_lt_of_rowSum_le_of_exists_lt (fun a ↦ (hrow_lt a).le)
    ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩, hrow_lt _⟩

end PerronMatrix

/-! ### 5. Degenerate `χ.real {0} = 1` case and layer-cake bound -/

section DurationBounds

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)

include hpm1 hp0 hp1 hsum

/-- When `χ.real {0} = 1`, almost every tree has root degree `0`, so `expectedGameDuration = 0`.
-/
theorem expectedGameDuration_eq_zero_of_measureReal_zero_eq_one (hχ : χ.real {0} = 1)
    (κ i j : ℕ) : expectedGameDuration χ pm1 p0 p1 κ i j = 0 := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  have hmp_fst : MeasurePreserving Prod.fst (gwEdgeWeightedMeasure χ pm1 p0 p1)
      (ProbabilityTheory.gwTreeMeasure χ) := by
    rw [gwEdgeWeightedMeasure_def]; exact measurePreserving_fst
  have hmp_root : MeasurePreserving (fun t : GameTree ↦ t.1 [])
      (gwEdgeWeightedMeasure χ pm1 p0 p1) χ :=
    (ProbabilityTheory.measurePreserving_eval_gwTreeMeasure χ []).comp hmp_fst
  have hχ_compl_real : χ.real ({0} : Set ℕ)ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), hχ, sub_self]
  have hχ_compl : χ ({0} : Set ℕ)ᶜ = 0 := by
    rwa [Measure.real, ENNReal.toReal_eq_zero_iff,
      or_iff_left (measure_ne_top χ _)] at hχ_compl_real
  have hae_χ : ∀ᵐ k : ℕ ∂χ, k = 0 := by
    rw [ae_iff]; exact hχ_compl
  have hae_tree : ∀ᵐ t : GameTree ∂(gwEdgeWeightedMeasure χ pm1 p0 p1), t.1 [] = 0 :=
    hmp_root.quasiMeasurePreserving.ae hae_χ
  have hae_dur : ∀ᵐ t : GameTree ∂(gwEdgeWeightedMeasure χ pm1 p0 p1),
      ENat.toENNReal (gameDuration t κ i j []) = 0 := by
    filter_upwards [hae_tree] with t ht
    have hmem : [] ∈ (finHorizonPair true t κ 0 i j).1 ∪ (finHorizonPair true t κ 0 i j).2 := by
      by_cases h1 : κ ≤ i ∨ j = 0
      · rw [finHorizonPair_win_boundary true t κ 0 h1]
        exact Or.inl (ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1)
      · by_cases h2 : i = 0 ∨ κ ≤ j
        · rw [finHorizonPair_loss_boundary true t κ 0 h1 h2]
          exact Or.inr (ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1)
        · rw [finHorizonPair_zero, ite_eq_right h1, ite_eq_right h2]
          exact Or.inr ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, ht⟩
    have hle0 : gameDuration t κ i j [] ≤ (0 : ℕ∞) :=
      (gameDuration_le_natCast_iff.mpr hmem).2
    rw [le_zero_iff.mp hle0]
    simp
  rw [expectedGameDuration_def, lintegral_congr_ae hae_dur, lintegral_zero]

/-- **Layer-cake upper bound** (`\eqref{exp_time_1}`): whenever $d_{i,j} = 0$,
$$\mathbb{E}[\mathcal{T}_{i,j}] \le \sum_{n=0}^{\infty} d_{i,j}^{(n)}.$$ -/
theorem expectedGameDuration_le_tsum_drawFinProb (κ i j : ℕ)
    (hd : drawProb χ pm1 p0 p1 κ i j = 0) :
    expectedGameDuration χ pm1 p0 p1 κ i j ≤
      ∑' n : ℕ, ENNReal.ofReal (drawFinProb χ pm1 p0 p1 κ n i j) := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let μ := gwEdgeWeightedMeasure χ pm1 p0 p1
  have hnull : μ {t : GameTree | [] ∈ drawSet t κ i j} = 0 := by
    rw [drawProb_def] at hd
    rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ _)] at hd
  have hae_fin : ∀ᵐ t : GameTree ∂μ, gameDuration t κ i j [] ≠ ⊤ := by
    rw [ae_iff]
    simpa [root_gameDuration_eq_top_iff] using hnull
  let f : ℕ → GameTree → ℝ≥0∞ := fun n ↦
    ({t : GameTree | [] ∈ drawFinSet t κ n i j}).indicator 1
  have hpt : (fun t : GameTree ↦ ENat.toENNReal (gameDuration t κ i j [])) ≤ᵐ[μ]
      (fun t : GameTree ↦ ∑' n : ℕ, f n t) := by
    filter_upwards [hae_fin] with t ht
    cases hgd : gameDuration t κ i j [] with
    | top => exact absurd hgd ht
    | coe m =>
      have hm_eq : ENat.toENNReal ((m : ℕ) : ℕ∞) =
          ∑' n : ℕ, if n < m then (1 : ℝ≥0∞) else 0 := by
        rw [tsum_eq_sum (s := Finset.range m)
          (fun n hn ↦ ite_eq_right (by simpa [Finset.mem_range] using hn))]
        calc ENat.toENNReal ((m : ℕ) : ℕ∞) = (m : ℝ≥0∞) := by simp
          _ = ∑ _n ∈ Finset.range m, (1 : ℝ≥0∞) := by simp
          _ = ∑ n ∈ Finset.range m, if n < m then (1 : ℝ≥0∞) else 0 :=
              Finset.sum_congr rfl fun n hn ↦ (ite_eq_left (Finset.mem_range.mp hn)).symm
      rw [hm_eq]
      refine tsum_le_tsum fun n ↦ ?_
      by_cases hn : n < m
      · have hle_gd : ((n + 1 : ℕ) : ℕ∞) ≤ gameDuration t κ i j [] := by
          rw [hgd]; exact_mod_cast hn
        have hmem := root_mem_drawFinSet_pred_of_le_gameDuration t κ i j (n + 1) (Nat.succ_pos n)
          hle_gd
        rw [Nat.add_sub_cancel] at hmem
        simp only [f, hn, ite_true]
        rw [Set.indicator_of_mem (show t ∈ {t : GameTree | [] ∈ drawFinSet t κ n i j} from hmem),
          Pi.one_apply]
      · simp [hn]
  have hm_f : ∀ n : ℕ, AEMeasurable (f n) μ := fun n ↦
    (measurable_const.indicator (measurableSet_root_drawFinSet κ n i j)).aemeasurable
  calc expectedGameDuration χ pm1 p0 p1 κ i j
      ≤ ∫⁻ t : GameTree, ∑' n : ℕ, f n t ∂μ := lintegral_mono_ae hpt
    _ = ∑' n : ℕ, ∫⁻ t : GameTree, f n t ∂μ := lintegral_tsum hm_f
    _ = ∑' n : ℕ, μ {t : GameTree | [] ∈ drawFinSet t κ n i j} := by
        refine tsum_congr fun n ↦ ?_
        exact lintegral_indicator_one (measurableSet_root_drawFinSet κ n i j)
    _ = ∑' n : ℕ, ENNReal.ofReal (drawFinProb χ pm1 p0 p1 κ n i j) := by
        refine tsum_congr fun n ↦ ?_
        rw [drawFinProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end DurationBounds

end Papers.arxiv_2406_00831
