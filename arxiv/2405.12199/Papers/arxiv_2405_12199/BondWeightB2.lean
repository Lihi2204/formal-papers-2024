module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_12199.BondWeightB1
public import Papers.arxiv_2405_12199.BondPolyB2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bond Percolation Game Weight Functions in Regime `(B2)`

Section 9.3 weight functions (`bondB2WeightSub1`–`3`), pushforward inequalities across
$[0.4564, 1]$, $(0.201383, 0.4564]$, and $(0.157175, 0.201383]$, the 6-periodic counterexample
refuting literal Eq. `(9.8)` (`L1424`), and `bondEnvPCA_stationary_cylProb_D_eq_zero_B2`
(`arXiv:2405.12199`).
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_12199

/-! ### 2. Section 9.3: Normal Bond Regime `(B2)` (`s' = 0`, `r' > 0.157175`) -/

/-- First sub-regime weight function Eq. `(9.3)` on $[0.4564, 1]$ for `(B2)`. -/
noncomputable def bondB2WeightSub1 (r' : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  cylProb μ [.D] + cylProb μ [.W, .D] + cylProb μ [.L, .W, .D] - 2 * r' * cylProb μ [.W, .D]

/-- Second sub-regime weight function Eq. `(9.5)` on $(0.201383, 0.4564]$ for `(B2)`. -/
noncomputable def bondB2WeightSub2 (r' : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  bondB2WeightSub1 r' μ - (3 * r' - 3 * r' ^ 2 + r' ^ 3) * cylProb μ [.L, .W, .D]

/-- Third sub-regime weight function Eq. `(9.7)` ($w_4$) on $(0.157175, 0.201383]$ for `(B2)`. -/
noncomputable def bondB2WeightSub3 (r' : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  bondB2WeightSub2 r' μ -
    r' * (1 - r') ^ 6 * (cylProb μ [.L, .L, .W, .D] + cylProb μ [.L, .L, .D, .W]) -
    r' ^ 2 * cylProb μ [.W, .D, .D] -
    (3 * r' - 3 * r' ^ 2 + r' ^ 3) * r' * (1 - r') ^ 2 * cylProb μ [.L, .W, .D] -
    bondB2Beta2 r' * cylProb μ [.L, .W, .L, .D]

private noncomputable def bondB2C1 (r' : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  r' * (1 - r') ^ 2 * cylProb μ [.L, .D, .W] +
    r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.L, .D, .D] +
    r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.L, .D, .L] +
    r' * (1 - r') ^ 2 * cylProb μ [.L, .W, .D] +
    r' * (1 - r') ^ 2 * cylProb μ [.W, .L, .D] +
    r' ^ 2 * (1 - r') ^ 2 * (1 + r') * cylProb μ [.L, .L, .D] +
    r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.D, .L, .D]

private noncomputable def bondB2C2 (r' : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  r' * (1 - r') ^ 3 * (cylProb μ [.D, .L, .D, .W] + cylProb μ [.L, .L, .D, .W]) +
    r' * (1 - r') ^ 3 * (1 + r') * (cylProb μ [.D, .L, .D, .D] + cylProb μ [.L, .L, .D, .D]) +
    r' ^ 2 * (1 - r') ^ 3 * (cylProb μ [.D, .L, .D, .L] + cylProb μ [.L, .L, .D, .L]) +
    r' * (1 - r') ^ 3 * (cylProb μ [.L, .L, .W, .D] + cylProb μ [.D, .L, .W, .D] +
      cylProb μ [.L, .W, .L, .D] + cylProb μ [.D, .W, .L, .D]) +
    r' ^ 2 * (1 - r') ^ 3 * (1 + r') * (cylProb μ [.L, .L, .L, .D] + cylProb μ [.D, .L, .L, .D]) +
    r' ^ 2 * (1 - r') ^ 3 * (cylProb μ [.L, .D, .L, .D] + cylProb μ [.D, .D, .L, .D])

private lemma bondB2C2_nonneg {r' : ℝ} (hr : BondProbBounds r' 0)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : 0 ≤ bondB2C2 r' μ := by
  have hr0 := hr.r'_nonneg
  have h1r : 0 ≤ 1 - r' := by linarith [hr.r'_le_one]
  have h1pr : 0 ≤ 1 + r' := by linarith
  dsimp [bondB2C2]
  repeat' first | assumption | exact cylProb_nonneg _ _ | apply add_nonneg | apply mul_nonneg |
    apply pow_nonneg

private lemma bondB2_step_D {r' : ℝ} (hr : BondProbBounds r' 0)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    cylProb ((bondEnvPCA r' 0 hr).step μ) [.D] =
      2 * (1 - r') * cylProb μ [.W, .D] + (1 + r') * (1 - r') * cylProb μ [.D, .D] +
        2 * r' * (1 - r') * cylProb μ [.L, .D] := by
  rw [cylProb_step_singleton]
  simp only [EnvelopeState.sum_univ, bondEnvPCA_φ, bondEnvTrans_W_W_D, bondEnvTrans_W_D_D,
    bondEnvTrans_W_L_D, bondEnvTrans_D_W_D, bondEnvTrans_D_D_D, bondEnvTrans_D_L_D,
    bondEnvTrans_L_W_D, bondEnvTrans_L_D_D, bondEnvTrans_L_L_D, sub_zero, zero_mul, add_zero,
    zero_add]
  rw [cylProb_rev2 hTR .W .D, cylProb_rev2 hTR .L .D]; ring

private lemma bondB2_step_WD {r' : ℝ} (hr : BondProbBounds r' 0)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    cylProb ((bondEnvPCA r' 0 hr).step μ) [.W, .D] =
      (1 + r') ^ 2 * (1 - r') ^ 2 * cylProb μ [.L, .D] +
        (1 - r') ^ 2 * cylProb μ [.L, .W, .D] -
        r' * (1 - r') ^ 2 * cylProb μ [.L, .D, .W] - (1 - r') ^ 2 * cylProb μ [.L, .D, .L] -
        r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.W, .L, .D] -
        r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.D, .L, .D] := by
  have hLLD : cylProb μ [.L, .L, .D] =
      cylProb μ [.L, .D, .W] + cylProb μ [.L, .D, .D] + cylProb μ [.L, .D, .L] -
        cylProb μ [.W, .L, .D] - cylProb μ [.D, .L, .D] := by
    linarith [cylProb_eq_add_cons hTR.1 [.L, .D], cylProb_eq_add_append2 μ .L .D]
  rw [cylProb_step_pair]
  simp only [EnvelopeState.sum_univ, bondEnvPCA_φ, bondEnvTrans_W_W_W, bondEnvTrans_W_W_D,
    bondEnvTrans_W_D_W, bondEnvTrans_W_D_D, bondEnvTrans_W_L_W, bondEnvTrans_W_L_D,
    bondEnvTrans_D_W_W, bondEnvTrans_D_W_D, bondEnvTrans_D_D_W, bondEnvTrans_D_D_D,
    bondEnvTrans_D_L_W, bondEnvTrans_D_L_D, bondEnvTrans_L_W_W, bondEnvTrans_L_W_D,
    bondEnvTrans_L_D_W, bondEnvTrans_L_D_D, bondEnvTrans_L_L_W, bondEnvTrans_L_L_D,
    sub_zero, mul_zero, zero_mul, add_zero, zero_add]
  rw [cylProb_rev3 hTR .L .D .W, cylProb_rev3 hTR .L .D .D, hLLD, cylProb_eq_add_append2 μ .L .D]
  ring

private lemma bondB2_step_LWD_eq {r' : ℝ} (hr : BondProbBounds r' 0)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .W, .D] = bondB2C1 r' μ - bondB2C2 r' μ := by
  rw [cylProb_step_triple]
  simp only [EnvelopeState.sum_univ, bondEnvPCA_φ, bondEnvTrans_W_W_W, bondEnvTrans_W_W_D,
    bondEnvTrans_W_W_L, bondEnvTrans_W_L_W, bondEnvTrans_W_L_D, bondEnvTrans_W_L_L,
    bondEnvTrans_L_W_W, bondEnvTrans_L_W_D, bondEnvTrans_L_W_L, bondEnvTrans_L_L_W,
    bondEnvTrans_L_L_D, bondEnvTrans_L_L_L, bondEnvTrans_W_D_W, bondEnvTrans_W_D_D,
    bondEnvTrans_W_D_L, bondEnvTrans_D_W_W, bondEnvTrans_D_W_D, bondEnvTrans_D_W_L,
    bondEnvTrans_L_D_W, bondEnvTrans_L_D_D, bondEnvTrans_L_D_L, bondEnvTrans_D_L_W,
    bondEnvTrans_D_L_D, bondEnvTrans_D_L_L, bondEnvTrans_D_D_W, bondEnvTrans_D_D_D,
    bondEnvTrans_D_D_L, sub_zero, mul_zero, zero_mul, add_zero, zero_add]
  dsimp [bondB2C1, bondB2C2]
  rw [cylProb_eq_add_cons hTR.1 [.L, .D, .W], cylProb_eq_add_cons hTR.1 [.L, .D, .D],
    cylProb_eq_add_cons hTR.1 [.L, .D, .L], cylProb_eq_add_cons hTR.1 [.L, .W, .D],
    cylProb_eq_add_cons hTR.1 [.W, .L, .D], cylProb_eq_add_cons hTR.1 [.L, .L, .D],
    cylProb_eq_add_cons hTR.1 [.D, .L, .D]]
  ring

private lemma bondB2WeightSub1_step_exact {r' : ℝ} (hr : BondProbBounds r' 0)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    bondB2WeightSub1 r' ((bondEnvPCA r' 0 hr).step μ) =
      bondB2WeightSub1 r' μ - r' ^ 2 * cylProb μ [.D, .D] +
        (2 * r' - 6 * r' ^ 2 + 4 * r' ^ 3 - r' ^ 4) * cylProb μ [.L, .D] -
        (3 * r' - 3 * r' ^ 2 + r' ^ 3) * cylProb μ [.L, .W, .D] -
        (1 - r') ^ 2 * (1 - r' + 2 * r' ^ 2) * cylProb μ [.L, .D, .L] -
        2 * r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.L, .D, .D] -
        r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.L, .D, .W] -
        r' * (1 - r') ^ 4 * cylProb μ [.L, .L, .D] -
        r' * (1 - r') ^ 3 * cylProb μ [.D, .L, .D] - bondB2C2 r' μ := by
  have hWLD : cylProb μ [.W, .L, .D] =
      cylProb μ [.L, .D, .W] + cylProb μ [.L, .D, .D] + cylProb μ [.L, .D, .L] -
        cylProb μ [.D, .L, .D] - cylProb μ [.L, .L, .D] := by
    linarith [cylProb_eq_add_cons hTR.1 [.L, .D], cylProb_eq_add_append2 μ .L .D]
  dsimp [bondB2WeightSub1]
  rw [bondB2_step_D hr hTR, bondB2_step_WD hr hTR, bondB2_step_LWD_eq hr hTR]
  dsimp [bondB2C1]
  rw [cylProb_eq_add_cons hTR.1 [.D], hWLD, cylProb_eq_add_append2 μ .L .D]; ring

/-- Sub-interval 1 weight inequality Eq. `(9.4)` on $[0.4564, 1]$ for `(B2)`. -/
theorem bondB2WeightSub1_step_le {r' : ℝ} (_hr' : (4564 : ℝ) / 10000 ≤ r' ∧ r' ≤ 1)
    (hr : BondProbBounds r' 0) {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hTR : IsTransReflInvariant μ) :
    bondB2WeightSub1 r' ((bondEnvPCA r' 0 hr).step μ) ≤
      bondB2WeightSub1 r' μ - r' ^ 2 * cylProb μ [.D, .D] +
        (2 * r' - 6 * r' ^ 2 + 4 * r' ^ 3 - r' ^ 4) * cylProb μ [.L, .D] -
        (3 * r' - 3 * r' ^ 2 + r' ^ 3) * cylProb μ [.L, .W, .D] -
        (1 - r') ^ 2 * (1 - r' + 2 * r' ^ 2) * cylProb μ [.L, .D, .L] -
        2 * r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.L, .D, .D] -
        r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.L, .D, .W] -
        r' * (1 - r') ^ 4 * cylProb μ [.L, .L, .D] -
        r' * (1 - r') ^ 3 * cylProb μ [.D, .L, .D] := by
  linarith [bondB2WeightSub1_step_exact hr hTR, bondB2C2_nonneg hr μ]

private lemma bondB2WeightSub2_step_exact {r' : ℝ} (hr : BondProbBounds r' 0)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    bondB2WeightSub2 r' ((bondEnvPCA r' 0 hr).step μ) =
      bondB2WeightSub2 r' μ - r' ^ 2 * cylProb μ [.D, .D] +
        (2 * r' - 14 * r' ^ 2 + 23 * r' ^ 3 - 14 * r' ^ 4 + 3 * r' ^ 6 - r' ^ 7) *
          cylProb μ [.L, .D] -
        (1 - r') ^ 2 * (1 - r' - 3 * r' ^ 2 + 3 * r' ^ 3 - r' ^ 4) * cylProb μ [.L, .D, .L] -
        r' * (1 - r') ^ 2 * (1 - r' - 3 * r' ^ 2 + 3 * r' ^ 3 - r' ^ 4) *
          cylProb μ [.L, .D, .W] -
        r' * (1 - r') ^ 2 * (r' ^ 5 - 2 * r' ^ 4 - r' ^ 3 + 7 * r' ^ 2 - 5 * r' + 1) *
          cylProb μ [.L, .L, .D] -
        r' * (1 - r') ^ 6 * cylProb μ [.D, .L, .D] -
        (3 * r' - 3 * r' ^ 2 + r' ^ 3) * r' * (1 - r') ^ 2 * cylProb μ [.L, .W, .D] -
        (1 - r') ^ 3 * bondB2C2 r' μ := by
  have hWLD : cylProb μ [.W, .L, .D] =
      cylProb μ [.L, .D, .W] + cylProb μ [.L, .D, .D] + cylProb μ [.L, .D, .L] -
        cylProb μ [.D, .L, .D] - cylProb μ [.L, .L, .D] := by
    linarith [cylProb_eq_add_cons hTR.1 [.L, .D], cylProb_eq_add_append2 μ .L .D]
  dsimp [bondB2WeightSub2]
  rw [bondB2WeightSub1_step_exact hr hTR, bondB2_step_LWD_eq hr hTR]
  dsimp [bondB2C1]
  rw [hWLD, cylProb_eq_add_append2 μ .L .D]; ring

/-- Sub-interval 2 weight inequality Eq. `(9.6)` on $(0.201383, 0.4564]$ for `(B2)`. -/
theorem bondB2WeightSub2_step_le {r' : ℝ}
    (_hr' : (201383 : ℝ) / 1000000 < r' ∧ r' ≤ (4564 : ℝ) / 10000)
    (hr : BondProbBounds r' 0) {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hTR : IsTransReflInvariant μ) :
    bondB2WeightSub2 r' ((bondEnvPCA r' 0 hr).step μ) ≤
      bondB2WeightSub2 r' μ - r' ^ 2 * cylProb μ [.D, .D] +
        (2 * r' - 14 * r' ^ 2 + 23 * r' ^ 3 - 14 * r' ^ 4 + 3 * r' ^ 6 - r' ^ 7) *
          cylProb μ [.L, .D] -
        (1 - r') ^ 2 * (1 - r' - 3 * r' ^ 2 + 3 * r' ^ 3 - r' ^ 4) * cylProb μ [.L, .D, .L] -
        r' * (1 - r') ^ 2 * (1 - r' - 3 * r' ^ 2 + 3 * r' ^ 3 - r' ^ 4) *
          cylProb μ [.L, .D, .W] -
        r' * (1 - r') ^ 2 * (r' ^ 5 - 2 * r' ^ 4 - r' ^ 3 + 7 * r' ^ 2 - 5 * r' + 1) *
          cylProb μ [.L, .L, .D] -
        r' * (1 - r') ^ 6 * cylProb μ [.D, .L, .D] -
        (3 * r' - 3 * r' ^ 2 + r' ^ 3) * r' * (1 - r') ^ 2 * cylProb μ [.L, .W, .D] := by
  have h1r3 : 0 ≤ (1 - r') ^ 3 := pow_nonneg (by linarith [hr.r'_le_one]) 3
  have hc2 := mul_nonneg h1r3 (bondB2C2_nonneg hr μ)
  linarith [bondB2WeightSub2_step_exact hr hTR]

private lemma bondB2_step_LLWD_ge {r' : ℝ} (hr : BondProbBounds r' 0)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .W, .L, .D] -
        r' * (1 - r') ^ 3 * cylProb μ [.W, .W, .L, .D, .L] +
        r' ^ 2 * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .L, .D, .D] -
        r' ^ 3 * (1 - r') ^ 2 * cylProb μ [.W, .W, .L, .D, .D] ≤
      cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .L, .W, .D] := by
  have h : tuple5Term (bondEnvPCA r' 0 hr) μ .L .L .W .D .W .W .L .D .W +
      (tuple5Term (bondEnvPCA r' 0 hr) μ .L .L .W .D .W .W .L .D .D +
      (tuple5Term (bondEnvPCA r' 0 hr) μ .L .L .W .D .W .W .L .D .L +
      (tuple5Term (bondEnvPCA r' 0 hr) μ .L .L .W .D .W .W .W .L .D +
      (tuple5Term (bondEnvPCA r' 0 hr) μ .L .L .W .D .L .W .W .L .D +
      (tuple5Term (bondEnvPCA r' 0 hr) μ .L .L .W .D .D .W .W .L .D +
      (tuple5Term (bondEnvPCA r' 0 hr) μ .L .L .W .D .D .W .L .D .D +
      tuple5Term (bondEnvPCA r' 0 hr) μ .L .L .W .D .L .W .L .D .D)))))) ≤
      cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .L, .W, .D] := by
    simpa [tuple5Term_def, Fin.prod_univ_four, Finset.sum_insert, Finset.sum_pair, mul_assoc] using
      cylProb_step_sum_subset (bondEnvPCA r' 0 hr) μ ![.L, .L, .W, .D]
        {![.W, .W, .L, .D, .W], ![.W, .W, .L, .D, .D], ![.W, .W, .L, .D, .L],
          ![.W, .W, .W, .L, .D], ![.L, .W, .W, .L, .D], ![.D, .W, .W, .L, .D],
          ![.D, .W, .L, .D, .D], ![.L, .W, .L, .D, .D]}
  simp only [tuple5Term_def, bondEnvPCA_φ, bondEnvTrans_W_W_L, bondEnvTrans_W_L_L,
    bondEnvTrans_L_D_W, bondEnvTrans_D_W_D, bondEnvTrans_D_D_D, bondEnvTrans_D_L_D,
    bondEnvTrans_W_L_W, bondEnvTrans_L_W_L, bondEnvTrans_L_D_D, bondEnvTrans_D_W_L,
    sub_zero] at h
  have hr0 := hr.r'_nonneg; have h1r : 0 ≤ 1 - r' := by linarith [hr.r'_le_one]
  have hnn : 0 ≤ r' * (1 - r') ^ 3 * cylProb μ [.W, .W, .W, .L, .D] :=
    mul_nonneg (by positivity) (cylProb_nonneg μ _)
  have hLWWLD : cylProb μ [.L, .W, .W, .L, .D] =
      cylProb μ [.W, .W, .L, .D, .W] + cylProb μ [.W, .W, .L, .D, .D] +
        cylProb μ [.W, .W, .L, .D, .L] -
        cylProb μ [.W, .W, .W, .L, .D] - cylProb μ [.D, .W, .W, .L, .D] := by
    have ha := cylProb_eq_add_append μ [.W, .W, .L, .D]
    have hb := cylProb_eq_add_cons hTR.1 [.W, .W, .L, .D]
    dsimp at ha hb
    linarith
  set x1 := cylProb μ [.W, .W, .L, .D, .W]; set x2 := cylProb μ [.W, .W, .L, .D, .D]
  set x3 := cylProb μ [.W, .W, .L, .D, .L]; set x4 := cylProb μ [.W, .W, .W, .L, .D]
  set x5 := cylProb μ [.L, .W, .W, .L, .D]; set x6 := cylProb μ [.D, .W, .W, .L, .D]
  set x7 := cylProb μ [.D, .W, .L, .D, .D]; set x8 := cylProb μ [.L, .W, .L, .D, .D]
  have hid :
      (r' * (1 - r') * (1 - r') * x1 + (r' * (1 - r') * ((1 - r') * (1 + r')) * x2 +
        (r' * (1 - r') * (r' * (1 - r')) * x3 + ((1 - r') * (r' * (1 - r')) * x4 +
        (r' * (1 - r') * (r' * (1 - r')) * x5 + (r' * (1 - r') * (r' * (1 - r')) * x6 +
        (r' * r' * (1 - r') * ((1 - r') * (1 + r')) * x7 +
        r' * r' * (1 - r') * ((1 - r') * (1 + r')) * x8))))))) -
      (r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .W, .L, .D] -
        r' * (1 - r') ^ 3 * x3 + r' ^ 2 * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .L, .D, .D] -
        r' ^ 3 * (1 - r') ^ 2 * x2) = r' * (1 - r') ^ 3 * x4 := by
    have ha : cylProb μ [.W, .W, .L, .D] = x1 + x2 + x3 := cylProb_eq_add_append μ [.W, .W, .L, .D]
    have hb : cylProb μ [.W, .L, .D, .D] = x2 + x7 + x8 :=
      cylProb_eq_add_cons hTR.1 [.W, .L, .D, .D]
    rw [ha, hb, hLWWLD]; ring
  linarith

private lemma bondB2_step_LLDW_ge {r' : ℝ} (hr : BondProbBounds r' 0)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.W, .W, .L, .D, .L] ≤
      cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .L, .D, .W] := by
  have h := tuple5_le_cylProb_step_quad (bondEnvPCA r' 0 hr) μ .L .L .D .W .W .W .L .D .L
  simp only [tuple5Term_def, bondEnvPCA_φ, bondEnvTrans_W_W_L, bondEnvTrans_W_L_L,
    bondEnvTrans_L_D_D, bondEnvTrans_D_L_W, sub_zero] at h
  linarith

private lemma bondB2_step_WDD_ge {r' : ℝ} (hr : BondProbBounds r' 0)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    2 * r' * (1 - r') ^ 3 * (1 + r') * cylProb μ [.L, .D, .D] ≤
      cylProb ((bondEnvPCA r' 0 hr).step μ) [.W, .D, .D] := by
  have h : tuple4Term (bondEnvPCA r' 0 hr) μ .W .D .D .L .D .D .W +
      (tuple4Term (bondEnvPCA r' 0 hr) μ .W .D .D .L .D .D .D +
      (tuple4Term (bondEnvPCA r' 0 hr) μ .W .D .D .L .D .D .L +
      (tuple4Term (bondEnvPCA r' 0 hr) μ .W .D .D .W .L .D .D +
      (tuple4Term (bondEnvPCA r' 0 hr) μ .W .D .D .D .L .D .D +
      tuple4Term (bondEnvPCA r' 0 hr) μ .W .D .D .L .L .D .D)))) ≤
      cylProb ((bondEnvPCA r' 0 hr).step μ) [.W, .D, .D] := by
    simpa [tuple4Term_def, Fin.prod_univ_three, Finset.sum_insert, Finset.sum_pair, mul_assoc] using
      cylProb_step_sum_subset (bondEnvPCA r' 0 hr) μ ![.W, .D, .D]
        {![.L, .D, .D, .W], ![.L, .D, .D, .D], ![.L, .D, .D, .L],
          ![.W, .L, .D, .D], ![.D, .L, .D, .D], ![.L, .L, .D, .D]}
  simp only [tuple4Term_def, bondEnvPCA_φ, bondEnvTrans_L_D_W, bondEnvTrans_D_D_D,
    bondEnvTrans_D_W_D, bondEnvTrans_D_L_D, bondEnvTrans_W_L_W, bondEnvTrans_L_D_D,
    bondEnvTrans_D_L_W, bondEnvTrans_L_L_W, sub_zero] at h
  have hr0 := hr.r'_nonneg; have h1r : 0 ≤ 1 - r' := by linarith [hr.r'_le_one]
  have hrem1 : 0 ≤ (1 - r') ^ 4 * (1 + r') * cylProb μ [.L, .D, .D, .W] :=
    mul_nonneg (by positivity) (cylProb_nonneg μ _)
  have hrem2 : 0 ≤ (1 - r') ^ 3 * (1 + r') * cylProb μ [.L, .D, .D, .D] :=
    mul_nonneg (by positivity) (cylProb_nonneg μ _)
  have hrem3 : 0 ≤ r' ^ 2 * (1 - r') ^ 3 * (1 + r') * cylProb μ [.L, .L, .D, .D] :=
    mul_nonneg (by positivity) (cylProb_nonneg μ _)
  have hLLDD : cylProb μ [.L, .L, .D, .D] =
      cylProb μ [.L, .D, .D, .W] + cylProb μ [.L, .D, .D, .D] + cylProb μ [.L, .D, .D, .L] -
        cylProb μ [.W, .L, .D, .D] - cylProb μ [.D, .L, .D, .D] := by
    have ha := cylProb_eq_add_append μ [.L, .D, .D]
    have hb := cylProb_eq_add_cons hTR.1 [.L, .D, .D]
    dsimp at ha hb
    linarith
  set x1 := cylProb μ [.L, .D, .D, .W]; set x2 := cylProb μ [.L, .D, .D, .D]
  set x3 := cylProb μ [.L, .D, .D, .L]; set x4 := cylProb μ [.W, .L, .D, .D]
  set x5 := cylProb μ [.D, .L, .D, .D]; set x6 := cylProb μ [.L, .L, .D, .D]
  have hid :
      ((1 - r') * ((1 - r') * (1 + r')) * (1 - r') * x1 +
        ((1 - r') * ((1 - r') * (1 + r')) * ((1 - r') * (1 + r')) * x2 +
        ((1 - r') * ((1 - r') * (1 + r')) * (r' * (1 - r')) * x3 +
        ((1 - r') * (r' * (1 - r')) * ((1 - r') * (1 + r')) * x4 +
        ((1 - r') * (r' * (1 - r')) * ((1 - r') * (1 + r')) * x5 +
        (1 - r' ^ 2) * (r' * (1 - r')) * ((1 - r') * (1 + r')) * x6))))) -
      2 * r' * (1 - r') ^ 3 * (1 + r') * cylProb μ [.L, .D, .D] =
      (1 - r') ^ 4 * (1 + r') * x1 + (1 - r') ^ 3 * (1 + r') * x2 +
        r' ^ 2 * (1 - r') ^ 3 * (1 + r') * x6 := by
    have ha : cylProb μ [.L, .D, .D] = x1 + x2 + x3 := cylProb_eq_add_append μ [.L, .D, .D]
    rw [ha, hLLDD]; ring
  linarith

private lemma bondB2_step_LWLD_ge {r' : ℝ} (hr : BondProbBounds r' 0)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    r' ^ 2 * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .W, .L, .D, .D] ≤
      cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .W, .L, .D] := by
  have h := tuple5_le_cylProb_step_quad (bondEnvPCA r' 0 hr) μ .L .W .L .D .W .W .L .D .D
  simp only [tuple5Term_def, bondEnvPCA_φ, bondEnvTrans_W_W_L, bondEnvTrans_W_L_W,
    bondEnvTrans_L_D_L, bondEnvTrans_D_D_D, sub_zero] at h
  linarith

private lemma bondB2_LWD_C_lower {r' : ℝ} (hr : BondProbBounds r' 0)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .L, .D, .D] +
        r' * (1 - r') ^ 2 * cylProb μ [.W, .W, .L, .D] +
        r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.L, .W, .L, .D] ≤
      bondB2C1 r' μ - bondB2C2 r' μ := by
  have hr0 := hr.r'_nonneg; have h1r : 0 ≤ 1 - r' := by linarith [hr.r'_le_one]
  have h1pr : 0 ≤ 1 + r' := by linarith
  rw [← sub_nonneg]
  have h_eq : (bondB2C1 r' μ - bondB2C2 r' μ) -
      (r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .L, .D, .D] +
        r' * (1 - r') ^ 2 * cylProb μ [.W, .W, .L, .D] +
        r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.L, .W, .L, .D]) =
      r' * (1 - r') ^ 2 * (cylProb μ [.W, .L, .D, .W] + cylProb μ [.W, .L, .W, .D]) +
        r' ^ 2 * (1 - r') ^ 2 *
          (cylProb μ [.D, .L, .D, .W] + cylProb μ [.L, .L, .D, .W] + cylProb μ [.W, .L, .D, .L] +
            cylProb μ [.D, .L, .W, .D] + cylProb μ [.L, .L, .W, .D] + cylProb μ [.D, .W, .L, .D] +
            cylProb μ [.W, .D, .L, .D]) +
        r' ^ 2 * (1 - r') ^ 2 * (1 + r') *
          (cylProb μ [.D, .L, .D, .D] + cylProb μ [.L, .L, .D, .D] + cylProb μ [.W, .L, .L, .D]) +
        r' ^ 3 * (1 - r') ^ 2 *
          (cylProb μ [.D, .L, .D, .L] + cylProb μ [.L, .L, .D, .L] + cylProb μ [.L, .D, .L, .D] +
            cylProb μ [.D, .D, .L, .D]) +
        r' ^ 3 * (1 - r') ^ 2 * (1 + r') *
          (cylProb μ [.D, .L, .L, .D] + cylProb μ [.L, .L, .L, .D]) := by
    dsimp [bondB2C1, bondB2C2]
    rw [cylProb_eq_add_cons hTR.1 [.L, .D, .W], cylProb_eq_add_cons hTR.1 [.L, .D, .D],
      cylProb_eq_add_cons hTR.1 [.L, .D, .L], cylProb_eq_add_cons hTR.1 [.L, .W, .D],
      cylProb_eq_add_cons hTR.1 [.W, .L, .D], cylProb_eq_add_cons hTR.1 [.L, .L, .D],
      cylProb_eq_add_cons hTR.1 [.D, .L, .D]]; ring
  rw [h_eq]
  repeat' first | assumption | exact cylProb_nonneg _ _ | apply add_nonneg | apply mul_nonneg |
    apply pow_nonneg

/-- Sharp Section 9.3 sub-interval 3 weight inequality (repaired Eq. `(9.58)` with `bondB2Beta2`
on `DWLD` and `bondB2Gamma3` on `WWLDD`). -/
theorem bondB2WeightSub3_step_refined_le {r' : ℝ}
    (hr' : (157175 : ℝ) / 1000000 < r' ∧ r' ≤ (201383 : ℝ) / 1000000)
    (hr : BondProbBounds r' 0) {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hTR : IsTransReflInvariant μ) :
    bondB2WeightSub3 r' ((bondEnvPCA r' 0 hr).step μ) ≤
      bondB2WeightSub3 r' μ + bondB2PolyLD r' * cylProb μ [.L, .D] -
        r' ^ 2 * cylProb μ [.D, .D, .D] - bondB2Gamma4 r' * cylProb μ [.L, .D, .L] -
        bondB2Gamma2 r' * cylProb μ [.L, .D, .W] -
        bondB2Alpha3 r' * (cylProb μ [.D, .L, .D, .D] + cylProb μ [.L, .L, .D, .D]) -
        bondB2Beta3 r' * cylProb μ [.L, .L, .D] - bondB2Beta2 r' * cylProb μ [.D, .L, .D] -
        bondB2Beta2 r' * cylProb μ [.D, .W, .L, .D] -
        bondB2Gamma3 r' * cylProb μ [.W, .W, .L, .D, .D] -
        r' ^ 4 * (3 - 3 * r' + r' ^ 2) * (1 - r') ^ 4 * cylProb μ [.L, .W, .L, .D] := by
  have hLWD : r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .L, .D, .D] +
      r' * (1 - r') ^ 2 * cylProb μ [.W, .W, .L, .D] +
      r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.L, .W, .L, .D] ≤
      cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .W, .D] := by
    rw [bondB2_step_LWD_eq hr hTR]; exact bondB2_LWD_C_lower hr hTR
  have h_beta2_nn : 0 ≤ bondB2Beta2 r' := by linarith [bondB2Beta2_half_ge hr']
  have hr0 := hr.r'_nonneg; have h1r : 0 ≤ 1 - r' := by linarith [hr.r'_le_one]
  have h1pr : 0 ≤ 1 + r' := by linarith
  have h12r : 0 ≤ 1 - 2 * r' := by linarith [hr'.2]
  have h3_nn : 0 ≤ 3 * r' - 3 * r' ^ 2 + r' ^ 3 := by nlinarith
  let c2_lb := r' * (1 - r') ^ 6 * (cylProb μ [.L, .L, .W, .D] + cylProb μ [.L, .L, .D, .W] +
      cylProb μ [.L, .W, .L, .D] + cylProb μ [.D, .W, .L, .D]) +
    r' * (1 - r') ^ 6 * (1 + r') * (cylProb μ [.D, .L, .D, .D] + cylProb μ [.L, .L, .D, .D])
  have h_c2_tail : c2_lb ≤ (1 - r') ^ 3 * bondB2C2 r' μ := by
    have hrem : 0 ≤
        r' * (1 - r') ^ 6 * (cylProb μ [.D, .L, .D, .W] + cylProb μ [.D, .L, .W, .D]) +
        r' ^ 2 * (1 - r') ^ 6 * (cylProb μ [.D, .L, .D, .L] + cylProb μ [.L, .L, .D, .L] +
          cylProb μ [.L, .D, .L, .D] + cylProb μ [.D, .D, .L, .D]) +
        r' ^ 2 * (1 - r') ^ 6 * (1 + r') *
          (cylProb μ [.L, .L, .L, .D] + cylProb μ [.D, .L, .L, .D]) := by
      repeat' first | assumption | exact cylProb_nonneg _ _ | apply add_nonneg | apply mul_nonneg |
        apply pow_nonneg
    have hid_c2 : (1 - r') ^ 3 * bondB2C2 r' μ - c2_lb =
        r' * (1 - r') ^ 6 * (cylProb μ [.D, .L, .D, .W] + cylProb μ [.D, .L, .W, .D]) +
        r' ^ 2 * (1 - r') ^ 6 * (cylProb μ [.D, .L, .D, .L] + cylProb μ [.L, .L, .D, .L] +
          cylProb μ [.L, .D, .L, .D] + cylProb μ [.D, .D, .L, .D]) +
        r' ^ 2 * (1 - r') ^ 6 * (1 + r') *
          (cylProb μ [.L, .L, .L, .D] + cylProb μ [.D, .L, .L, .D]) := by
      dsimp [bondB2C2, c2_lb]; ring
    linarith
  have h_wwldl : cylProb μ [.W, .W, .L, .D, .L] ≤ cylProb μ [.L, .D, .L] :=
    (cylProb_cons_le hTR.1 .W [.W, .L, .D, .L]).trans (cylProb_cons_le hTR.1 .W [.L, .D, .L])
  let s1_lb := r' * (1 - r') ^ 6 * (r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .W, .L, .D] -
    r' * (1 - r') ^ 3 * cylProb μ [.W, .W, .L, .D, .L] +
    r' ^ 2 * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .L, .D, .D] -
    r' ^ 3 * (1 - r') ^ 2 * cylProb μ [.W, .W, .L, .D, .D])
  let s2_lb := r' * (1 - r') ^ 6 * (r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.W, .W, .L, .D, .L])
  let s3_lb := r' ^ 2 * (2 * r' * (1 - r') ^ 3 * (1 + r') * cylProb μ [.L, .D, .D])
  let s4_lb := (3 * r' - 3 * r' ^ 2 + r' ^ 3) * r' * (1 - r') ^ 2 *
    (r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .L, .D, .D] +
      r' * (1 - r') ^ 2 * cylProb μ [.W, .W, .L, .D] +
      r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.L, .W, .L, .D])
  let s5_lb := bondB2Beta2 r' * (r' ^ 2 * (1 - r') ^ 2 * (1 + r') * cylProb μ [.W, .W, .L, .D, .D])
  have h1 := mul_le_mul_of_nonneg_left (bondB2_step_LLWD_ge hr hTR)
    (by positivity : 0 ≤ r' * (1 - r') ^ 6)
  have h2 := mul_le_mul_of_nonneg_left (bondB2_step_LLDW_ge hr μ)
    (by positivity : 0 ≤ r' * (1 - r') ^ 6)
  have h3 := mul_le_mul_of_nonneg_left (bondB2_step_WDD_ge hr hTR) (by positivity : 0 ≤ r' ^ 2)
  have h4 := mul_le_mul_of_nonneg_left hLWD
    (by positivity : 0 ≤ (3 * r' - 3 * r' ^ 2 + r' ^ 3) * r' * (1 - r') ^ 2)
  have h5 := mul_le_mul_of_nonneg_left (bondB2_step_LWLD_ge hr μ) h_beta2_nn
  have h6 : 0 ≤ r' ^ 2 * (1 - r') ^ 8 * (1 - 2 * r') *
      (cylProb μ [.L, .D, .L] - cylProb μ [.W, .W, .L, .D, .L]) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h_wwldl)
  have hLLD : cylProb μ [.L, .L, .D] =
      cylProb μ [.L, .D, .W] + cylProb μ [.L, .D, .D] + cylProb μ [.L, .D, .L] -
        cylProb μ [.W, .L, .D] - cylProb μ [.D, .L, .D] := by
    linarith [cylProb_eq_add_cons hTR.1 [.L, .D], cylProb_eq_add_append2 μ .L .D]
  have hid :
      (bondB2WeightSub2 r' μ - r' ^ 2 * cylProb μ [.D, .D] +
        (2 * r' - 14 * r' ^ 2 + 23 * r' ^ 3 - 14 * r' ^ 4 + 3 * r' ^ 6 - r' ^ 7) *
          cylProb μ [.L, .D] -
        (1 - r') ^ 2 * (1 - r' - 3 * r' ^ 2 + 3 * r' ^ 3 - r' ^ 4) * cylProb μ [.L, .D, .L] -
        r' * (1 - r') ^ 2 * (1 - r' - 3 * r' ^ 2 + 3 * r' ^ 3 - r' ^ 4) *
          cylProb μ [.L, .D, .W] -
        r' * (1 - r') ^ 2 * (r' ^ 5 - 2 * r' ^ 4 - r' ^ 3 + 7 * r' ^ 2 - 5 * r' + 1) *
          cylProb μ [.L, .L, .D] -
        r' * (1 - r') ^ 6 * cylProb μ [.D, .L, .D] -
        (3 * r' - 3 * r' ^ 2 + r' ^ 3) * r' * (1 - r') ^ 2 * cylProb μ [.L, .W, .D] -
        c2_lb - s1_lb - s2_lb - s3_lb - s4_lb - s5_lb) -
      (bondB2WeightSub3 r' μ + bondB2PolyLD r' * cylProb μ [.L, .D] -
        r' ^ 2 * cylProb μ [.D, .D, .D] - bondB2Gamma4 r' * cylProb μ [.L, .D, .L] -
        bondB2Gamma2 r' * cylProb μ [.L, .D, .W] -
        bondB2Alpha3 r' * (cylProb μ [.D, .L, .D, .D] + cylProb μ [.L, .L, .D, .D]) -
        bondB2Beta3 r' * cylProb μ [.L, .L, .D] - bondB2Beta2 r' * cylProb μ [.D, .L, .D] -
        bondB2Beta2 r' * cylProb μ [.D, .W, .L, .D] -
        bondB2Gamma3 r' * cylProb μ [.W, .W, .L, .D, .D] -
        r' ^ 4 * (3 - 3 * r' + r' ^ 2) * (1 - r') ^ 4 * cylProb μ [.L, .W, .L, .D]) =
      -(r' ^ 2 * (1 - r') ^ 8 * (1 - 2 * r') *
        (cylProb μ [.L, .D, .L] - cylProb μ [.W, .W, .L, .D, .L])) := by
    dsimp [bondB2WeightSub3, c2_lb, s1_lb, s2_lb, s3_lb, s4_lb, s5_lb]
    rw [bondB2Beta2_def, bondB2Gamma4_def, bondB2Gamma2_def, bondB2Alpha3_def, bondB2Beta3_def,
      bondB2Gamma3_def, bondB2PolyLD_def, cylProb_eq_add_append2 μ .L .D,
      cylProb_eq_add_cons hTR.1 [.D, .D], hLLD, cylProb_eq_add_cons hTR.1 [.L, .D, .D],
      cylProb_eq_add_cons hTR.1 [.W, .L, .D]]
    ring
  have h_ex := bondB2WeightSub2_step_exact hr hTR
  conv_lhs => dsimp [bondB2WeightSub3]
  rw [mul_add (r' * (1 - r') ^ 6), sub_add_eq_sub_sub]
  change bondB2WeightSub2 r' ((bondEnvPCA r' 0 hr).step μ) -
      r' * (1 - r') ^ 6 * cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .L, .W, .D] -
      r' * (1 - r') ^ 6 * cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .L, .D, .W] -
      r' ^ 2 * cylProb ((bondEnvPCA r' 0 hr).step μ) [.W, .D, .D] -
      (3 * r' - 3 * r' ^ 2 + r' ^ 3) * r' * (1 - r') ^ 2 *
        cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .W, .D] -
      bondB2Beta2 r' * cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .W, .L, .D] ≤ _
  linarith [h_ex, h_c2_tail, h1, h2, h3, h4, h5, h6, hid]

/-- Final sub-interval 3 weight inequality on $(0.157175, 0.201383]$ for `(B2)` showing
strict dissipation `(bondB2PolyLD r' - 1 / 5000) * cylProb μ [.L, .D]`. -/
theorem bondB2WeightSub3_step_le {r' : ℝ}
    (hr' : (157175 : ℝ) / 1000000 < r' ∧ r' ≤ (201383 : ℝ) / 1000000)
    (hr : BondProbBounds r' 0) {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hTR : IsTransReflInvariant μ) :
    bondB2WeightSub3 r' ((bondEnvPCA r' 0 hr).step μ) ≤
      bondB2WeightSub3 r' μ + (bondB2PolyLD r' - 1 / 5000) * cylProb μ [.L, .D] -
        r' ^ 2 * cylProb μ [.D, .D, .D] := by
  have href := bondB2WeightSub3_step_refined_le hr' hr hTR
  have hGamma4 := bondB2Gamma4_ge hr'
  have hGamma2 := bondB2Gamma2_ge hr'
  have hAlpha3 := bondB2Alpha3_ge hr'
  have hBeta3 := bondB2Beta3_ge hr'
  have hBeta2 : (1 : ℝ) / 5000 ≤ bondB2Beta2 r' := by linarith [bondB2Beta2_half_ge hr']
  have hGamma3 : (1 : ℝ) / 5000 ≤ bondB2Gamma3 r' := by
    have h_ref := bondB2_refined_wwldd_ge hr'
    have h_id : bondB2Gamma3 r' =
        bondB2Beta2 r' * r' ^ 2 * (1 - r') ^ 2 * (1 + r') - r' ^ 4 * (1 - r') ^ 8 := by
      rw [bondB2Gamma3_def, bondB2Beta2_def]; ring
    have hr0 := hr.r'_nonneg; have h1r : 0 ≤ 1 - r' := by linarith [hr.r'_le_one]
    have h_pos_fac : 0 ≤ bondB2Beta2 r' * r' ^ 2 * (1 - r') ^ 2 * (1 + r') := by positivity
    linarith
  have h_lwld_coeff : (1 : ℝ) / 5000 ≤ r' ^ 4 * (3 - 3 * r' + r' ^ 2) * (1 - r') ^ 4 := by
    have hr4 : (3 / 20 : ℝ) ^ 4 ≤ r' ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith [hr'.1]) 4
    have h1r4 : (3 / 4 : ℝ) ^ 4 ≤ (1 - r') ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith [hr'.2]) 4
    have hq : (2 : ℝ) ≤ 3 - 3 * r' + r' ^ 2 := by nlinarith [hr'.2]
    nlinarith [mul_le_mul (mul_le_mul hr4 hq (by positivity) (by positivity)) h1r4
      (by positivity) (by positivity)]
  have hLD_cover :
      cylProb μ [.L, .D] ≤
        cylProb μ [.L, .D, .L] + cylProb μ [.L, .D, .W] +
          (cylProb μ [.D, .L, .D, .D] + cylProb μ [.L, .L, .D, .D]) +
          cylProb μ [.D, .W, .L, .D] + cylProb μ [.L, .W, .L, .D] +
          cylProb μ [.W, .W, .L, .D, .D] := by
    have h1 := cylProb_eq_add_append2 μ .L .D
    have h2 := cylProb_eq_add_cons hTR.1 [.L, .D, .D]
    have h3 := cylProb_eq_add_cons hTR.1 [.W, .L, .D, .D]
    have h4 : cylProb μ [.D, .W, .L, .D, .D] ≤ cylProb μ [.D, .W, .L, .D] :=
      cylProb_append_le μ [.D, .W, .L, .D] .D
    have h5 : cylProb μ [.L, .W, .L, .D, .D] ≤ cylProb μ [.L, .W, .L, .D] :=
      cylProb_append_le μ [.L, .W, .L, .D] .D
    linarith
  have hb_ldl := mul_le_mul_of_nonneg_right hGamma4 (cylProb_nonneg μ [.L, .D, .L])
  have hb_ldw := mul_le_mul_of_nonneg_right hGamma2 (cylProb_nonneg μ [.L, .D, .W])
  have hb_dldd := mul_le_mul_of_nonneg_right hAlpha3
    (add_nonneg (cylProb_nonneg μ [.D, .L, .D, .D]) (cylProb_nonneg μ [.L, .L, .D, .D]))
  have hb_dwld := mul_le_mul_of_nonneg_right hBeta2 (cylProb_nonneg μ [.D, .W, .L, .D])
  have hb_wwldd := mul_le_mul_of_nonneg_right hGamma3 (cylProb_nonneg μ [.W, .W, .L, .D, .D])
  have hb_lwld := mul_le_mul_of_nonneg_right h_lwld_coeff (cylProb_nonneg μ [.L, .W, .L, .D])
  have hb_lld := mul_nonneg (by linarith : 0 ≤ bondB2Beta3 r') (cylProb_nonneg μ [.L, .L, .D])
  have hb_dld := mul_nonneg (by linarith : 0 ≤ bondB2Beta2 r') (cylProb_nonneg μ [.D, .L, .D])
  linarith

/-- Misprinted polynomial coefficient of $\mu(LD)$ in the paper's literal Eq. `(9.8)` (`L1424`,
having $20 r'^2 + 7 r'^3 - 42 r'^4 + 51 r'^5$ vs $21 r'^2 + 4 r'^3 - 39 r'^4 + 50 r'^5$). -/
def bondB2MisprintedPolyLD (r' : ℝ) : ℝ :=
  r' * (2 - 16 * r' + 20 * r' ^ 2 + 7 * r' ^ 3 - 42 * r' ^ 4 + 51 * r' ^ 5 - 35 * r' ^ 6 +
    7 * r' ^ 7 + 13 * r' ^ 8 - 14 * r' ^ 9 + 6 * r' ^ 10 - r' ^ 11)

private def cexWord : Fin 6 → EnvelopeState
  | 0 => .W | 1 => .L | 2 => .D | 3 => .D | 4 => .L | 5 => .W

private def cexSeq (k : Fin 6) (x : ℤ) : EnvelopeState :=
  cexWord ⟨((x + (k : ℤ)) % 6).toNat, by omega⟩

private def cexShift (y : ℤ) (k : Fin 6) : Fin 6 := ⟨(((k : ℤ) + y) % 6).toNat, by omega⟩

private lemma cexWord_rev (j : Fin 6) : cexWord ⟨5 - j.1, by omega⟩ = cexWord j := by
  fin_cases j <;> rfl

private lemma shift1D_cexSeq (y : ℤ) (k : Fin 6) :
    shift1D y (cexSeq k) = cexSeq (cexShift y k) := by
  ext x; simp only [shift1D_apply, cexSeq, cexShift]; congr 2; omega

private lemma reflect1D_cexSeq (k : Fin 6) : reflect1D (cexSeq k) = cexSeq (Fin.rev k) := by
  ext x; simp only [reflect1D_apply, cexSeq]
  rw [← cexWord_rev ⟨((-x + (k : ℤ)) % 6).toNat, by omega⟩]
  congr 2; simp only [Fin.val_rev]; omega

private noncomputable def cexMeasureRaw : Measure (ℤ → EnvelopeState) :=
  (1 / 6 : ℝ≥0∞) • Measure.sum (fun k : Fin 6 ↦ Measure.dirac (cexSeq k))

private lemma cexMeasureRaw_univ : cexMeasureRaw Set.univ = 1 := by
  rw [cexMeasureRaw, smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (ENNReal.natCast_ne_top 6)

private noncomputable def cexMeasure : ProbabilityMeasure (ℤ → EnvelopeState) :=
  ⟨cexMeasureRaw, ⟨cexMeasureRaw_univ⟩⟩

private lemma cexMeasure_map_equiv {f : (ℤ → EnvelopeState) → (ℤ → EnvelopeState)}
    (hf : Measurable f) (e : Fin 6 ≃ Fin 6) (he : ∀ k, f (cexSeq k) = cexSeq (e k)) :
    cexMeasure.map f = cexMeasure := by
  classical
  apply Subtype.ext
  change (cexMeasure.map f : Measure (ℤ → EnvelopeState)) = cexMeasureRaw
  rw [ProbabilityMeasure.toMeasure_map]
  ext s hs
  rw [Measure.map_apply hf hs]
  change cexMeasureRaw (f ⁻¹' s) = cexMeasureRaw s
  simp only [cexMeasureRaw, smul_apply, Measure.sum_apply _ (hf hs), Measure.sum_apply _ hs,
    smul_eq_mul, Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ hs, tsum_fintype]
  congr 1
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, he, Pi.one_apply, Pi.one_apply]

private lemma cexMeasure_isTransReflInvariant : IsTransReflInvariant cexMeasure := by
  rw [isTransReflInvariant_iff, isTransInvariant_iff, isReflInvariant_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · exact cexMeasure_map_equiv (measurable_shift1D y)
      ⟨cexShift y, cexShift (-y),
        fun k ↦ by ext; simp only [cexShift]; omega,
        fun k ↦ by ext; simp only [cexShift]; omega⟩ (shift1D_cexSeq y)
  · exact cexMeasure_map_equiv measurable_reflect1D
      ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ reflect1D_cexSeq

private def cexCount (w : List EnvelopeState) : ℕ :=
  ∑ k : Fin 6, if ∀ i : Fin w.length, cexSeq k (i : ℤ) = w[i] then 1 else 0

private lemma cexMeasure_cylProb (w : List EnvelopeState) :
    cylProb cexMeasure w = (1 / 6 : ℝ) * (cexCount w : ℝ) := by
  rw [cylProb_def, measureReal_def]
  change (cexMeasureRaw (wordCyl 0 w)).toReal = _
  simp only [cexMeasureRaw, smul_apply, Measure.sum_apply _ (measurableSet_wordCyl 0 w),
    tsum_fintype, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have h16 : ((1 / 6 : ℝ≥0∞)).toReal = (1 / 6 : ℝ) := by norm_num
  rw [h16, cexCount, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.dirac_apply' _ (measurableSet_wordCyl 0 w)]
  by_cases hk : cexSeq k ∈ wordCyl 0 w
  · have hk' : ∀ i : Fin w.length, cexSeq k (i : ℤ) = w[i] := by
      simpa [mem_wordCyl_iff] using hk
    rw [Set.indicator_of_mem hk, Pi.one_apply, ENNReal.toReal_one]
    split_ifs <;> [norm_num; contradiction]
  · have hk' : ¬ ∀ i : Fin w.length, cexSeq k (i : ℤ) = w[i] := by
      simpa [mem_wordCyl_iff] using hk
    rw [Set.indicator_of_notMem hk, ENNReal.toReal_zero]
    split_ifs <;> [contradiction; norm_num]

private lemma cexMeasure_cylProb_step (F : OneDimPCA EnvelopeState) {n : ℕ}
    (a : Fin n → EnvelopeState) :
    cylProb (F.step cexMeasure) (List.ofFn a) =
      (1 / 6 : ℝ) * ∑ k : Fin 6, ∏ j : Fin n,
        F.φ (cexWord ⟨(j.1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩)
          (cexWord ⟨(j.1 + 1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩) (a j) := by
  have hif : ∀ w : List EnvelopeState, cylProb cexMeasure w =
      (1 / 6 : ℝ) * ∑ k : Fin 6,
        if ∀ i : Fin w.length, cexSeq k (i : ℤ) = w[i] then (1 : ℝ) else 0 := fun w ↦ by
    rw [cexMeasure_cylProb, cexCount, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
  rw [cylProb_step_ofFn]
  simp_rw [hif, mul_left_comm _ (1 / 6 : ℝ)]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (k : Fin 6) _ ↦ ?_
  let b₀ : Fin (n + 1) → EnvelopeState := fun j ↦ cexSeq k (j : ℤ)
  rw [Finset.sum_eq_single b₀]
  · have hb0 : ∀ i : Fin (List.ofFn b₀).length, cexSeq k (i : ℤ) = (List.ofFn b₀)[i] :=
      fun ⟨i, hi⟩ ↦ by
        rw [Fin.getElem_fin]; simp only [List.getElem_ofFn]; rfl
    split_ifs with hcond
    · rw [mul_one]
      refine Finset.prod_congr rfl fun (j : Fin n) _ ↦ ?_
      have h0 : b₀ j.castSucc = cexWord ⟨(j.1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩ := by
        simp only [b₀, cexSeq, Fin.val_castSucc]; congr 2
      have h1 : b₀ j.succ = cexWord ⟨(j.1 + 1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩ := by
        simp only [b₀, cexSeq, Fin.val_succ]; congr 2
      rw [h0, h1]
    · exact absurd hb0 hcond
  · intro b _ hne
    have hnot : ¬ ∀ i : Fin (List.ofFn b).length, cexSeq k (i : ℤ) = (List.ofFn b)[i] := by
      intro hall; apply hne; ext j
      have hj := hall ⟨j.1, by simp; omega⟩
      simp only [Fin.getElem_fin, List.getElem_ofFn] at hj
      exact hj.symm
    split_ifs with hcond
    · exact absurd hcond hnot
    · rw [mul_zero]
  · intro habs; exact absurd (Finset.mem_univ b₀) habs

/-- Counterexample on the 6-periodic `WLDDLW` invariant measure at $r' = 4 / 25 \in
(0.157175, 0.201383]$ refuting the paper's literal Eq. `(9.8)` (`L1424`) with the misprinted
polynomial `bondB2MisprintedPolyLD`. -/
theorem not_bondB2_literal_eq_8_8_at_four_twentyfifths :
    ∃ (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (hr : BondProbBounds (4 / 25) 0),
      IsTransReflInvariant μ ∧
        bondB2WeightSub3 (4 / 25) ((bondEnvPCA (4 / 25) 0 hr).step μ) >
          bondB2WeightSub3 (4 / 25) μ + bondB2MisprintedPolyLD (4 / 25) * cylProb μ [.L, .D] -
            (4 / 25 : ℝ) ^ 2 * cylProb μ [.D, .D, .D] := by
  have hr : BondProbBounds (4 / 25) 0 := by rw [bondProbBounds_iff]; norm_num
  refine ⟨cexMeasure, hr, cexMeasure_isTransReflInvariant, ?_⟩
  have hstep : ∀ {n : ℕ} (a : Fin n → EnvelopeState) (v : ℝ),
      (1 / 6 : ℝ) * ∑ k : Fin 6, ∏ j : Fin n,
        bondEnvTrans (4 / 25) 0 (cexWord ⟨(j.1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩)
          (cexWord ⟨(j.1 + 1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩) (a j) = v →
      cylProb ((bondEnvPCA (4 / 25) 0 hr).step cexMeasure) (List.ofFn a) = v := fun a v hv ↦ by
    rw [cexMeasure_cylProb_step]; simpa [bondEnvPCA_φ] using hv
  have hD : cylProb ((bondEnvPCA (4 / 25) 0 hr).step cexMeasure) [.D] = 259 / 1250 :=
    hstep ![.D] _ (by simp [Fin.sum_univ_six, cexWord]; norm_num)
  have hWD : cylProb ((bondEnvPCA (4 / 25) 0 hr).step cexMeasure) [.W, .D] = 4851 / 31250 :=
    hstep ![.W, .D] _ (by simp [Fin.sum_univ_six, Fin.prod_univ_two, cexWord]; norm_num)
  have hLWD :
      cylProb ((bondEnvPCA (4 / 25) 0 hr).step cexMeasure) [.L, .W, .D] = 15876 / 390625 :=
    hstep ![.L, .W, .D] _ (by simp [Fin.sum_univ_six, Fin.prod_univ_three, cexWord]; norm_num)
  have hLLWD :
      cylProb ((bondEnvPCA (4 / 25) 0 hr).step cexMeasure) [.L, .L, .W, .D] = 9702 / 390625 :=
    hstep ![.L, .L, .W, .D] _ (by simp [Fin.sum_univ_six, Fin.prod_univ_four, cexWord]; norm_num)
  have hLLDW :
      cylProb ((bondEnvPCA (4 / 25) 0 hr).step cexMeasure) [.L, .L, .D, .W] =
        3485664 / 6103515625 :=
    hstep ![.L, .L, .D, .W] _ (by simp [Fin.sum_univ_six, Fin.prod_univ_four, cexWord]; norm_num)
  have hWDD :
      cylProb ((bondEnvPCA (4 / 25) 0 hr).step cexMeasure) [.W, .D, .D] = 358092 / 9765625 :=
    hstep ![.W, .D, .D] _ (by simp [Fin.sum_univ_six, Fin.prod_univ_three, cexWord]; norm_num)
  have hLWLD :
      cylProb ((bondEnvPCA (4 / 25) 0 hr).step cexMeasure) [.L, .W, .L, .D] = 871416 / 244140625 :=
    hstep ![.L, .W, .L, .D] _ (by simp [Fin.sum_univ_six, Fin.prod_univ_four, cexWord]; norm_num)
  have hcD : cexCount [.D] = 2 := by decide
  have hcLD : cexCount [.L, .D] = 1 := by decide
  have hc0 : ∀ w ∈ ([[.W, .D], [.L, .W, .D], [.L, .L, .W, .D], [.L, .L, .D, .W],
      [.W, .D, .D], [.L, .W, .L, .D], [.D, .D, .D]] : List (List EnvelopeState)),
      cexCount w = 0 := by decide
  dsimp [bondB2WeightSub3, bondB2WeightSub2, bondB2WeightSub1]
  rw [bondB2Beta2_def, bondB2MisprintedPolyLD, hD, hWD, hLWD, hLLWD, hLLDW, hWDD, hLWLD]
  simp only [cexMeasure_cylProb, hcD, hcLD,
    hc0 [.W, .D] (by decide), hc0 [.L, .W, .D] (by decide), hc0 [.L, .L, .W, .D] (by decide),
    hc0 [.L, .L, .D, .W] (by decide), hc0 [.W, .D, .D] (by decide),
    hc0 [.L, .W, .L, .D] (by decide), hc0 [.D, .D, .D] (by decide)]
  norm_num

/-- Stationary zero-draw theorem in the normal bond regime `(B2)` (`s' = 0`, `r' > 0.157175`). -/
theorem bondEnvPCA_stationary_cylProb_D_eq_zero_B2 {r' s' : ℝ}
    (hΘ' : InBondParamSpace r' s') (hB2 : BondRegime2 r' s')
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ)
    (hstat : (bondEnvPCA r' s' hΘ'.bondProbBounds).IsStationary μ) :
    cylProb μ [.D] = 0 := by
  rw [bondRegime2_iff] at hB2
  rcases hB2 with ⟨rfl, hr_gt⟩
  rw [OneDimPCA.isStationary_iff] at hstat
  have hr := hΘ'.bondProbBounds
  by_cases hr1 : r' = 1
  · subst hr1; rw [← hstat, bondB2_step_D hr hTR]; ring
  · have hr_lt : r' < 1 := lt_of_le_of_ne hΘ'.2.1 hr1
    have hLD_zero : cylProb μ [.L, .D] = 0 := by
      have hr0 := hΘ'.1
      have h1r : 0 ≤ 1 - r' := by linarith
      have h1pr : 0 ≤ 1 + r' := by linarith
      rcases le_or_gt ((4564 : ℝ) / 10000) r' with hsub1 | hlt1
      · have hineq := bondB2WeightSub1_step_le ⟨hsub1, hΘ'.2.1⟩ hr hTR
        rw [hstat] at hineq
        have hcLD := bondB2_sub1_ld_neg ⟨hsub1, hΘ'.2.1⟩
        have hcLWD := bondB2_sub1_lwd_nonneg ⟨hsub1, hΘ'.2.1⟩
        have hcLDL := bondB2_sub1_ldl_nonneg ⟨hsub1, hΘ'.2.1⟩
        have hnn : 0 ≤ r' ^ 2 * cylProb μ [.D, .D] +
            (3 * r' - 3 * r' ^ 2 + r' ^ 3) * cylProb μ [.L, .W, .D] +
            (1 - r') ^ 2 * (1 - r' + 2 * r' ^ 2) * cylProb μ [.L, .D, .L] +
            2 * r' ^ 2 * (1 - r') ^ 2 * cylProb μ [.L, .D, .D] +
            r' * (1 - r') ^ 2 * (1 + r') * cylProb μ [.L, .D, .W] +
            r' * (1 - r') ^ 4 * cylProb μ [.L, .L, .D] +
            r' * (1 - r') ^ 3 * cylProb μ [.D, .L, .D] := by
          repeat' first | assumption | exact cylProb_nonneg _ _ | apply add_nonneg |
            apply mul_nonneg | apply pow_nonneg | exact zero_le_two
        nlinarith [cylProb_nonneg μ [.L, .D]]
      · rcases lt_or_ge ((201383 : ℝ) / 1000000) r' with hsub2 | hle2
        · have hineq := bondB2WeightSub2_step_le ⟨hsub2, hlt1.le⟩ hr hTR
          rw [hstat] at hineq
          have hcLD := bondB2_sub2_ld_neg ⟨hsub2, hlt1.le⟩
          have hcLDL := (bondB2_sub2_ldl_pos ⟨hsub2, hlt1.le⟩).le
          have hcLLD := (bondB2_sub2_lld_pos ⟨hsub2, hlt1.le⟩).le
          have hcLWD : 0 ≤ 3 * r' - 3 * r' ^ 2 + r' ^ 3 := by nlinarith
          have hnn : 0 ≤ r' ^ 2 * cylProb μ [.D, .D] +
              (1 - r') ^ 2 * (1 - r' - 3 * r' ^ 2 + 3 * r' ^ 3 - r' ^ 4) * cylProb μ [.L, .D, .L] +
              r' * (1 - r') ^ 2 * (1 - r' - 3 * r' ^ 2 + 3 * r' ^ 3 - r' ^ 4) *
                cylProb μ [.L, .D, .W] +
              r' * (1 - r') ^ 2 * (r' ^ 5 - 2 * r' ^ 4 - r' ^ 3 + 7 * r' ^ 2 - 5 * r' + 1) *
                cylProb μ [.L, .L, .D] +
              r' * (1 - r') ^ 6 * cylProb μ [.D, .L, .D] +
              (3 * r' - 3 * r' ^ 2 + r' ^ 3) * r' * (1 - r') ^ 2 * cylProb μ [.L, .W, .D] := by
            repeat' first | assumption | exact cylProb_nonneg _ _ | apply add_nonneg |
              apply mul_nonneg | apply pow_nonneg
          nlinarith [cylProb_nonneg μ [.L, .D]]
        · have hineq := bondB2WeightSub3_step_le ⟨hr_gt, hle2⟩ hr hTR
          rw [hstat] at hineq
          have hcLD := bondB2PolyLD_sub_neg ⟨hr_gt, hle2⟩
          have hnn : 0 ≤ r' ^ 2 * cylProb μ [.D, .D, .D] :=
            mul_nonneg (sq_nonneg r') (cylProb_nonneg μ _)
          nlinarith [cylProb_nonneg μ [.L, .D]]
    have hLD_step : cylProb ((bondEnvPCA r' 0 hr).step μ) [.L, .D] = 0 := by rw [hstat, hLD_zero]
    have h0_pos : 0 < r' := by linarith
    have h1_pos : 0 < 1 - r' := by linarith
    have hkill : ∀ b₀ b₂ : EnvelopeState, cylProb μ [b₀, .D, b₂] = 0 := fun b₀ b₂ ↦ by
      have hsub := tuple3_le_cylProb_step_pair (bondEnvPCA r' 0 hr) μ .L .D b₀ .D b₂
      have hφ1 : 0 < (bondEnvPCA r' 0 hr).φ b₀ .D .L := by
        cases b₀ <;> simp only [bondEnvPCA_φ, bondEnvTrans_W_D_L, bondEnvTrans_D_D_L,
          bondEnvTrans_L_D_L] <;> positivity
      have hφ2 : 0 < (bondEnvPCA r' 0 hr).φ .D b₂ .D := by
        cases b₂ <;> simp only [bondEnvPCA_φ, bondEnvTrans_D_W_D, bondEnvTrans_D_D_D,
          bondEnvTrans_D_L_D, sub_zero] <;> positivity
      have hpos : 0 < (bondEnvPCA r' 0 hr).φ b₀ .D .L * (bondEnvPCA r' 0 hr).φ .D b₂ .D :=
        mul_pos hφ1 hφ2
      nlinarith [cylProb_nonneg μ [b₀, .D, b₂]]
    rw [cylProb_D_eq_sum_middle_D hTR.1]; simp only [hkill, add_zero]


end Papers.arxiv_2405_12199
