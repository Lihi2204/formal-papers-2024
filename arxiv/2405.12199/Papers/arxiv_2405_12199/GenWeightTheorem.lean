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

public import Papers.arxiv_2405_12199.GeneralizedWeight
public import Papers.arxiv_2405_12199.BondWeightB1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Percolation Game Weight Inequality and Theorem 4

Generalized weight functions $w_0$ and $w_1$, step-9 inequality `(8.64)`, final generalized
weight inequality `(8.10)` across all four parameter regimes, the unconditional $r = 0$
stationary zero-draw theorem, and **Theorem 4** (`thm:generalized_envelope_PCA_D`) for the
three-parameter envelope PCA $\widehat{G}_{p,q,r}$ (`arXiv:2405.12199`).

## Main declarations

- `Papers.«arxiv-2405.12199».genWeight0`, `Papers.«arxiv-2405.12199».genWeight1`: initial and
  adjusted generalized weight functions on translation- and reflection-invariant measures.
- `Papers.«arxiv-2405.12199».genWeight0_step_ineq9`: generalized step-9 weight inequality
  `(8.64)` on $[0, 1/50]^3$.
- `Papers.«arxiv-2405.12199».genWeight0_step_le_regime1`,
  `Papers.«arxiv-2405.12199».genWeight1_step_le_regimes234`: final weight inequality `(8.10)`
  in Regime 1 and Regimes 2–4 on $[0, 1/50]^3$.
- `Papers.«arxiv-2405.12199».genEnvPCA_zero_edge_stationary_cylProb_D_eq_zero`: unconditional
  vanishing of $\mu(D)$ for stationary invariant measures at $r = 0$ across all of $\Theta$.
- `Papers.«arxiv-2405.12199».genEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth`,
  `Papers.«arxiv-2405.12199».theorem_generalized_envelope_PCA_D`: **Theorem 4** for
  $\widehat{G}_{p,q,r}$.

## Source correspondence

- `Revised_version_25th_August_2025.tex`:
  `\label{thm:generalized_envelope_PCA_D}`, `\label{subsec:final_wt_fn_generalized}`,
  `\label{generalized_final_wt_fn_ineq}`, `\label{sec:generalized_wt_fn_steps}`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_12199

/-! ### 1. Generalized Weight Functions $w_0$ and $w_1$ -/

/-- Initial generalized weight function $w_0(\mu) = \mu(D) + \mu(WD) + \mu(LWD)$. -/
@[expose] noncomputable def genWeight0 (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  cylProb μ [.D] + cylProb μ [.W, .D] + cylProb μ [.L, .W, .D]

theorem genWeight0_def (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    genWeight0 μ = cylProb μ [.D] + cylProb μ [.W, .D] + cylProb μ [.L, .W, .D] := rfl

/-- Final adjusted generalized weight function $w_1(\mu)$ of Eq. `(8.9)` / `(8.70)`. -/
@[expose] noncomputable def genWeight1 (p q r : ℝ)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  cylProb μ [.D] + cylProb μ [.W, .D] + genWtCoeffLD p q r * cylProb μ [.L, .D] +
    genWtCoeffLDW p q r * cylProb μ [.L, .D, .W] +
    genWtCoeffLDL p q r * cylProb μ [.L, .D, .L] -
    genWtCoeffLWDSub p q r * cylProb μ [.L, .W, .D]

theorem genWeight1_def (p q r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    genWeight1 p q r μ =
      cylProb μ [.D] + cylProb μ [.W, .D] + genWtCoeffLD p q r * cylProb μ [.L, .D] +
        genWtCoeffLDW p q r * cylProb μ [.L, .D, .W] +
        genWtCoeffLDL p q r * cylProb μ [.L, .D, .L] -
        genWtCoeffLWDSub p q r * cylProb μ [.L, .W, .D] := rfl

private lemma genWeight1_eq_genWeight0_sub (p q r : ℝ)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    genWeight1 p q r μ =
      genWeight0 μ + genWtCoeffLD p q r * cylProb μ [.L, .D] +
        genWtCoeffLDW p q r * cylProb μ [.L, .D, .W] +
        genWtCoeffLDL p q r * cylProb μ [.L, .D, .L] -
        (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) * cylProb μ [.L, .W, .D] := by
  rw [genWeight1_def, genWeight0_def]
  have h := one_sub_three_sub_genWtPolyLWD_eq p q r
  linarith [congrArg (· * cylProb μ [.L, .W, .D]) h]

/-! ### 2. Step-9 Inequality `(8.64)` and Final Weight Inequality `(8.10)` -/

/-- Step-9 weight inequality `(8.64)` for $w_0(\widehat{G}_{p,q,r}\mu)$ on $[0, 1/50]^3$. -/
theorem genWeight0_step_ineq9 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpqr : GenProbBounds p q r) {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hTR : IsTransReflInvariant μ) :
    genWeight0 ((genEnvPCA p q r hpqr).step μ) ≤
      genWeight0 μ -
        genRhsCoeffWD p q r *
          (cylProb μ [.W, .D] - cylProb μ [.W, .W, .W, .D] - cylProb μ [.D, .W, .D, .D] -
            cylProb μ [.L, .W, .D]) -
        genRhsCoeffDD p q r * cylProb μ [.D, .D] +
        genWtCoeffLD p q r * cylProb μ [.L, .D] +
        genWtCoeffLDW p q r * cylProb μ [.L, .D, .W] +
        genWtCoeffLDL p q r * cylProb μ [.L, .D, .L] -
        (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) * cylProb μ [.L, .W, .D] -
        genRhsCoeffWLD p q r * cylProb μ [.W, .L, .D] -
        genRhsCoeffWLD p q r * cylProb μ [.D, .L, .D] +
        (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
          (1 - p - q) * (1 - r) * cylProb μ [.W, .W, .D, .W] +
        (1 - p - q) * (1 - r) *
          (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r +
            4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r) *
          cylProb μ [.W, .W, .W, .D] +
        (p * (1 - p) - q * (1 - q - r + p * r + q * r)) *
          (1 - p - q) * (1 - r) * (1 + r) * cylProb μ [.W, .W, .D, .D] := by
  have hD := genEnvPCA_cylProb_D hpqr hTR
  have hWD := genEnvPCA_cylProb_WD hpqr hTR
  have hLWD := genEnvPCA_cylProb_LWD_le hp hq hr hpqr hTR.1
  have hDW : cylProb μ [.D, .W] = cylProb μ [.W, .D] := cylProb_rev2 hTR .W .D
  have hWDL : cylProb μ [.W, .D, .L] = cylProb μ [.L, .D, .W] := cylProb_rev3 hTR .L .D .W
  have hsD : cylProb μ [.D] = cylProb μ [.W, .D] + cylProb μ [.D, .D] + cylProb μ [.L, .D] :=
    cylProb_eq_add_cons hTR.1 [.D]
  have hsDD : cylProb μ [.D, .D] =
      cylProb μ [.W, .D, .D] + cylProb μ [.D, .D, .D] + cylProb μ [.L, .D, .D] :=
    cylProb_eq_add_cons hTR.1 [.D, .D]
  have hsLD : cylProb μ [.L, .D] =
      cylProb μ [.L, .D, .W] + cylProb μ [.L, .D, .D] + cylProb μ [.L, .D, .L] :=
    cylProb_eq_add_append2 μ .L .D
  have hqfac : 0 ≤ q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) := by
    have hmid : 1 - q - r + p * r + q * r = p + (1 - p - q) * (1 - r) := by ring
    rw [hmid]
    have hp0 := hp.1; have hq0 := hq.1; have hpq := hpqr.one_sub_p_sub_q_nonneg
    have hor := hpqr.one_sub_r_nonneg; have hr0 := hpqr.r_nonneg
    positivity
  have hWDD_LDD :
      q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) *
          (cylProb μ [.W, .D, .D] + cylProb μ [.L, .D, .D]) ≤
        q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) *
          cylProb μ [.D, .D] := by
    refine mul_le_mul_of_nonneg_left ?_ hqfac
    linarith [cylProb_nonneg μ [.D, .D, .D]]
  have t_LD := mul_le_mul_of_nonneg_right (w0_coeff_LD_LDD_bound hp hq hr)
    (cylProb_nonneg μ [.L, .D])
  have hLDW_LDL := w0_coeff_LDW_LDL_bound hp hq hr
  have t_LDW := mul_le_mul_of_nonneg_right hLDW_LDL.1 (cylProb_nonneg μ [.L, .D, .W])
  have t_LDL := mul_le_mul_of_nonneg_right hLDW_LDL.2 (cylProb_nonneg μ [.L, .D, .L])
  have t_DWDD := mul_le_mul_of_nonneg_right (w0_coeff_DWDD_nonpos hp hq hr)
    (cylProb_nonneg μ [.D, .W, .D, .D])
  have t_WWWD := mul_le_mul_of_nonneg_right (w0_coeff_WWWD_bound hp hq hr)
    (cylProb_nonneg μ [.W, .W, .W, .D])
  have h_DD := congrArg (· * cylProb μ [.D, .D]) (w0_coeff_DD_bound p q r)
  have h_LWD := congrArg (· * cylProb μ [.L, .W, .D]) (w0_coeff_LWD_eq p q r)
  have h_WD := congrArg (· * cylProb μ [.W, .D]) (w0_coeff_WD_eq p q r)
  have h_WLD : genRhsCoeffWLD p q r = r ^ 2 * (1 - r) ^ 2 * (1 - p - q) ^ 2 :=
    genRhsCoeffWLD_def p q r
  rw [genWeight0_def, genWeight0_def, hD, hWD, h_WLD]
  rw [hDW, hWDL] at hLWD
  set xWD := cylProb μ [.W, .D]; set xDD := cylProb μ [.D, .D]; set xLD := cylProb μ [.L, .D]
  set xLWD := cylProb μ [.L, .W, .D]; set xLDW := cylProb μ [.L, .D, .W]
  set xLDL := cylProb μ [.L, .D, .L]; set xWLD := cylProb μ [.W, .L, .D]
  set xDLD := cylProb μ [.D, .L, .D]; set xWWWD := cylProb μ [.W, .W, .W, .D]
  set xDWDD := cylProb μ [.D, .W, .D, .D]; set xWWDW := cylProb μ [.W, .W, .D, .W]
  set xWWDD := cylProb μ [.W, .W, .D, .D]; set xLDD := cylProb μ [.L, .D, .D]
  set xWDD := cylProb μ [.W, .D, .D]
  have hsplit :
      -genRhsCoeffWD p q r * xWD =
        -genRhsCoeffWD p q r * (xWD - xWWWD - xDWDD - xLWD) -
          genRhsCoeffWD p q r * xWWWD - genRhsCoeffWD p q r * xDWDD -
          genRhsCoeffWD p q r * xLWD := by ring
  have hid :
      2 * (1 - p - q) * (1 - r) * xWD + 2 * (1 - p - q) * r * (1 - r) * xLD +
          (1 - p - q) * (1 - r ^ 2) * xDD +
        (2 * p * (1 - p - q) * (1 - r) * xWD + p * (1 - p - q) * (1 - r) * (1 + r) * xDD +
          (1 - p - q + r + p * r - q * r - r ^ 2 + p * r ^ 2 + q * r ^ 2 - r ^ 3 +
              p * r ^ 3 + q * r ^ 3) * (1 - p - q) * (1 - r) * xLD -
            r * (1 - p - q) ^ 2 * (1 - r) ^ 2 * xLDW -
            (1 - r) ^ 2 * (1 - p - q) ^ 2 * xLDL +
            (1 - p - q) ^ 2 * (1 - r) ^ 2 * xLWD -
            r ^ 2 * (1 - r) ^ 2 * (1 - p - q) ^ 2 * xWLD -
            r ^ 2 * (1 - r) ^ 2 * (1 - p - q) ^ 2 * xDLD) +
        ((1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) * xLD +
          (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r) * xDD +
          (q + (1 - p - q) * r) * (1 - p - q) * (1 - r) *
            (1 + p - q - r + 2 * p * r + q * r) * xLWD +
          (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) *
            (1 - p - q) * r * (1 - r) * xLDL +
          (1 - p) * p * (1 - p - q) * r * (1 - r) * xLDW +
          ((q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) *
              (1 - p - q) * (1 - r) * xWD +
            (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
              (1 - p - q) * (1 - r) * xWWDW) +
          (p * (1 - p - q) ^ 2 * (1 - r) ^ 2 * xWWWD +
            (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * xWD) +
          (q + r - p * r - q * r) * (1 - q - r + p * r + q * r) *
            (1 - p - q) * (1 - r) * (1 + r) * xLDD +
          (q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) * xWDD +
            (p * (1 - p) - q * (1 - q - r + p * r + q * r)) *
              (1 - p - q) * (1 - r) * (1 + r) * xWWDD +
            (p * r + q * r - q) * (1 - p - q) ^ 2 * (1 - r) * (1 + r) * xDWDD)) -
        (cylProb μ [.D] + xWD + xLWD) =
      (-2 * (1 - (1 + p) * (1 - p - q) * (1 - r)) +
          (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r) +
          (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r)) * xWD +
        (-(1 - (1 + p) * (1 - p - q) * (1 - r) * (1 + r)) +
          (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r)) * xDD +
        q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) * (xWDD + xLDD) +
        (-(1 - (1 - p - q + 3 * r + p * r - q * r - r ^ 2 + p * r ^ 2 + q * r ^ 2 - r ^ 3 +
              p * r ^ 3 + q * r ^ 3) * (1 - p - q) * (1 - r)) +
          (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) +
          r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) * xLD +
        (-r * (1 - p - q) ^ 2 * (1 - r) ^ 2 + (1 - p) * p * (1 - p - q) * r * (1 - r) -
          r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) * xLDW +
        (-(1 - r) ^ 2 * (1 - p - q) ^ 2 +
          (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) -
          r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) * xLDL +
        (-(1 - (1 - p - q) ^ 2 * (1 - r) ^ 2) +
          (q + (1 - p - q) * r) * (1 - p - q) * (1 - r) *
            (1 + p - q - r + 2 * p * r + q * r)) * xLWD -
        r ^ 2 * (1 - r) ^ 2 * (1 - p - q) ^ 2 * xWLD -
        r ^ 2 * (1 - r) ^ 2 * (1 - p - q) ^ 2 * xDLD +
        (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
          (1 - p - q) * (1 - r) * xWWDW +
        p * (1 - p - q) ^ 2 * (1 - r) ^ 2 * xWWWD +
        (p * (1 - p) - q * (1 - q - r + p * r + q * r)) *
          (1 - p - q) * (1 - r) * (1 + r) * xWWDD +
        (p * r + q * r - q) * (1 - p - q) ^ 2 * (1 - r) * (1 + r) * xDWDD := by
    rw [hsD, hsLD]; ring
  linarith [hLWD, hWDD_LDD, t_LD, t_LDW, t_LDL, t_DWDD, t_WWWD, h_DD, h_LWD, h_WD, hsplit, hid]

/-- Final generalized weight inequality `(8.10)` in Regime 1 on $[0, 1/50]^3$. -/
theorem genWeight0_step_le_regime1 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpqr : GenProbBounds p q r) (huniv : GenUniversalCond p q r) (h1 : GenRegime1 p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    genWeight0 ((genEnvPCA p q r hpqr).step μ) ≤
      genWeight0 μ -
        genRhsCoeffWD p q r *
          (cylProb μ [.W, .D] - cylProb μ [.W, .W, .W, .D] - cylProb μ [.D, .W, .D, .D] -
            cylProb μ [.L, .W, .D]) -
        genRhsCoeffDD p q r * cylProb μ [.D, .D] -
        genRhsCoeffWLD p q r * cylProb μ [.W, .L, .D] -
        genRhsCoeffWLD p q r * cylProb μ [.D, .L, .D] := by
  have hineq := genWeight0_step_ineq9 hp hq hr hpqr hTR
  have hrc := genRegime1_coeffs_nonpos hp hq hr h1
  have t1 := mul_nonpos_of_nonpos_of_nonneg (genWtCoeffLD_nonpos_of_univ huniv)
    (cylProb_nonneg μ [.L, .D])
  have t2 := mul_nonpos_of_nonpos_of_nonneg (genWtCoeffLDW_nonpos hp hq hr)
    (cylProb_nonneg μ [.L, .D, .W])
  have t3 := mul_nonpos_of_nonpos_of_nonneg (genWtCoeffLDL_nonpos hp hq hr)
    (cylProb_nonneg μ [.L, .D, .L])
  have t4 := mul_nonneg (three_sub_genWtPolyLWD_nonneg hp hq hr)
    (cylProb_nonneg μ [.L, .W, .D])
  have t5 := mul_nonpos_of_nonpos_of_nonneg hrc.2.2 (cylProb_nonneg μ [.W, .W, .D, .W])
  have t6 := mul_nonpos_of_nonpos_of_nonneg hrc.1 (cylProb_nonneg μ [.W, .W, .W, .D])
  have t7 := mul_nonpos_of_nonpos_of_nonneg hrc.2.1 (cylProb_nonneg μ [.W, .W, .D, .D])
  linarith

private lemma genWeight1_step_ineq10 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpqr : GenProbBounds p q r) (huniv : GenUniversalCond p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    genWeight1 p q r ((genEnvPCA p q r hpqr).step μ) ≤
      genWeight1 p q r μ -
        genRhsCoeffWD p q r *
          (cylProb μ [.W, .D] - cylProb μ [.W, .W, .W, .D] - cylProb μ [.D, .W, .D, .D] -
            cylProb μ [.L, .W, .D]) -
        genRhsCoeffDD p q r * cylProb μ [.D, .D] -
        genRhsCoeffWLD p q r * cylProb μ [.W, .L, .D] -
        genRhsCoeffWLD p q r * cylProb μ [.D, .L, .D] +
        genWtCoeffLD p q r * ((1 - p) * (1 - p - q) * (1 - r)) * cylProb μ [.W, .W, .D] +
        ((p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
            (1 - p - q) * (1 - r) +
          genWtCoeffLDW p q r * ((1 - p) * (1 - p - q) * (1 - r) * p) +
          genWtCoeffLDL p q r *
            ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r)) -
          (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
            ((1 - p) * p * (1 - p - q) * (1 - r))) * cylProb μ [.W, .W, .D, .W] +
        ((1 - p - q) * (1 - r) *
            (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r +
              4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r) -
          (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
            ((1 - p) * p * (1 - p - q) * (1 - r))) * cylProb μ [.W, .W, .W, .D] +
        ((p * (1 - p) - q * (1 - q - r + p * r + q * r)) * (1 - p - q) * (1 - r) * (1 + r) +
          genWtCoeffLDW p q r * ((1 - p) * (1 - p - q) * (1 - r) * p) +
          genWtCoeffLDL p q r *
            ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r ^ 2)) -
          (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
            ((1 - p) * p * (1 - p - q) * (1 - r) * (1 + r))) * cylProb μ [.W, .W, .D, .D] := by
  have h9 := genWeight0_step_ineq9 hp hq hr hpqr hTR
  have hLD := mul_le_mul_of_nonpos_left (genEnvPCA_cylProb_LD_ge hpqr μ)
    (genWtCoeffLD_nonpos_of_univ huniv)
  have hLDW := mul_le_mul_of_nonpos_left (genEnvPCA_cylProb_LDW_ge hpqr μ)
    (genWtCoeffLDW_nonpos hp hq hr)
  have hLDL := mul_le_mul_of_nonpos_left (genEnvPCA_cylProb_LDL_ge hpqr μ)
    (genWtCoeffLDL_nonpos hp hq hr)
  have hLWD := mul_le_mul_of_nonpos_left (genEnvPCA_cylProb_LWD_ge hpqr μ)
    (neg_nonpos.mpr (three_sub_genWtPolyLWD_nonneg hp hq hr))
  rw [genWeight1_eq_genWeight0_sub p q r ((genEnvPCA p q r hpqr).step μ),
    genWeight1_eq_genWeight0_sub p q r μ]
  set xWWDW := cylProb μ [.W, .W, .D, .W]
  set xWWWD := cylProb μ [.W, .W, .W, .D]
  set xWWDD := cylProb μ [.W, .W, .D, .D]
  set xWWD := cylProb μ [.W, .W, .D]
  have hid :
      genWtCoeffLD p q r * ((1 - p) * (1 - p - q) * (1 - r) * xWWD) +
        genWtCoeffLDW p q r * ((1 - p) * (1 - p - q) * (1 - r) * p * (xWWDW + xWWDD)) +
        genWtCoeffLDL p q r *
          ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r) * xWWDW +
            (1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r ^ 2) * xWWDD) +
        -(3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
          ((1 - p) * p * (1 - p - q) * (1 - r) * xWWDW +
            (1 - p) * p * (1 - p - q) * (1 - r) * (1 + r) * xWWDD +
            (1 - p) * p * (1 - p - q) * (1 - r) * xWWWD) =
      genWtCoeffLD p q r * ((1 - p) * (1 - p - q) * (1 - r)) * xWWD +
        (genWtCoeffLDW p q r * ((1 - p) * (1 - p - q) * (1 - r) * p) +
          genWtCoeffLDL p q r * ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r)) -
          (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
            ((1 - p) * p * (1 - p - q) * (1 - r))) * xWWDW +
        (-(3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
          ((1 - p) * p * (1 - p - q) * (1 - r))) * xWWWD +
        (genWtCoeffLDW p q r * ((1 - p) * (1 - p - q) * (1 - r) * p) +
          genWtCoeffLDL p q r *
            ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r ^ 2)) -
          (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
            ((1 - p) * p * (1 - p - q) * (1 - r) * (1 + r))) * xWWDD := by ring
  linarith

/-- Final generalized weight inequality `(8.10)` across Regimes 2, 3, and 4 on $[0, 1/50]^3$. -/
theorem genWeight1_step_le_regimes234 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpqr : GenProbBounds p q r) (huniv : GenUniversalCond p q r)
    (h234 : GenRegime2 p q r ∨ GenRegime3 p q r ∨ GenRegime4 p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    genWeight1 p q r ((genEnvPCA p q r hpqr).step μ) ≤
      genWeight1 p q r μ -
        genRhsCoeffWD p q r *
          (cylProb μ [.W, .D] - cylProb μ [.W, .W, .W, .D] - cylProb μ [.D, .W, .D, .D] -
            cylProb μ [.L, .W, .D]) -
        genRhsCoeffDD p q r * cylProb μ [.D, .D] -
        genRhsCoeffWLD p q r * cylProb μ [.W, .L, .D] -
        genRhsCoeffWLD p q r * cylProb μ [.D, .L, .D] := by
  have h10 := genWeight1_step_ineq10 hp hq hr hpqr huniv hTR
  have hp0 := hp.1; have hp1 := hp.2; have hq0 := hq.1; have hq1 := hq.2
  have hr0 := hr.1; have hr1 := hr.2
  have h1p : 0 ≤ 1 - p := by linarith
  have h1pq : 0 ≤ 1 - p - q := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have hop : 0 ≤ (1 - p - q) * (1 - r) := mul_nonneg h1pq h1r
  have hqpr : 0 ≤ q + (1 - p - q) * r := add_nonneg hq0 (mul_nonneg h1pq hr0)
  have hcLD_fac : genWtCoeffLD p q r * ((1 - p) * (1 - p - q) * (1 - r)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (genWtCoeffLD_nonpos_of_univ huniv) (by positivity)
  have hcLDW := genWtCoeffLDW_nonpos hp hq hr
  have hcLDL := genWtCoeffLDL_nonpos hp hq hr
  have hsLWD := three_sub_genWtPolyLWD_nonneg hp hq hr
  have t_wwdd_bound := mul_le_mul_of_nonneg_right (w1_coeff_WWDD_bound hp hq hr)
    (cylProb_nonneg μ [.W, .W, .D, .D])
  rcases h234 with h2 | h3 | h4
  · rw [genRegime2_def] at h2
    have h_wwdw_0 :
        (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
          (1 - p - q) * (1 - r) ≤ 0 := by
      have h_in : p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r) ≤ 0 := by
        linarith [h2.2.1]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h_in h1pq) h1r
    have h_wwdw_c :
        (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
            (1 - p - q) * (1 - r) +
          genWtCoeffLDW p q r * ((1 - p) * (1 - p - q) * (1 - r) * p) +
          genWtCoeffLDL p q r *
            ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r)) -
          (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
            ((1 - p) * p * (1 - p - q) * (1 - r)) ≤ 0 := by
      have h_ldw := mul_nonpos_of_nonpos_of_nonneg hcLDW (by positivity :
        0 ≤ (1 - p) * (1 - p - q) * (1 - r) * p)
      have h_ldl := mul_nonpos_of_nonpos_of_nonneg hcLDL (by positivity :
        0 ≤ (1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r))
      have h_lwd := mul_nonneg hsLWD (by positivity : 0 ≤ (1 - p) * p * (1 - p - q) * (1 - r))
      linarith
    have h_wwwd_0 := genRegime23_coeff_WWWD_nonpos hp hq hr h2.2.1
    have h_wwwd_c :
        (1 - p - q) * (1 - r) *
            (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r +
              4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r) -
          (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
            ((1 - p) * p * (1 - p - q) * (1 - r)) ≤ 0 := by
      have h_lwd := mul_nonneg hsLWD (by positivity : 0 ≤ (1 - p) * p * (1 - p - q) * (1 - r))
      linarith
    have h_wwdd_c :
        (p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2) *
          (1 - p - q) * (1 - r) ≤ 0 := by
      have hm := mul_nonpos_of_nonpos_of_nonneg h2.2.2 hop; linarith
    have t_wwdw := mul_nonpos_of_nonpos_of_nonneg h_wwdw_c (cylProb_nonneg μ [.W, .W, .D, .W])
    have t_wwwd := mul_nonpos_of_nonpos_of_nonneg h_wwwd_c (cylProb_nonneg μ [.W, .W, .W, .D])
    have t_wwdd := mul_nonpos_of_nonpos_of_nonneg h_wwdd_c (cylProb_nonneg μ [.W, .W, .D, .D])
    have t_wwd := mul_nonpos_of_nonpos_of_nonneg hcLD_fac (cylProb_nonneg μ [.W, .W, .D])
    linarith
  · rw [genRegime3_def] at h3
    have h_wwdw_0 :
        (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
          (1 - p - q) * (1 - r) ≤ 0 := by
      have h_in : p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r) ≤ 0 := by
        linarith [h3.2.1]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h_in h1pq) h1r
    have h_wwdw_c :
        (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
            (1 - p - q) * (1 - r) +
          genWtCoeffLDW p q r * ((1 - p) * (1 - p - q) * (1 - r) * p) +
          genWtCoeffLDL p q r *
            ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r)) -
          (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
            ((1 - p) * p * (1 - p - q) * (1 - r)) ≤ 0 := by
      have h_ldw := mul_nonpos_of_nonpos_of_nonneg hcLDW (by positivity :
        0 ≤ (1 - p) * (1 - p - q) * (1 - r) * p)
      have h_ldl := mul_nonpos_of_nonpos_of_nonneg hcLDL (by positivity :
        0 ≤ (1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r))
      have h_lwd := mul_nonneg hsLWD (by positivity : 0 ≤ (1 - p) * p * (1 - p - q) * (1 - r))
      linarith
    have h_wwwd_0 := genRegime23_coeff_WWWD_nonpos hp hq hr h3.2.1
    have h_wwwd_c :
        (1 - p - q) * (1 - r) *
            (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r +
              4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r) -
          (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
            ((1 - p) * p * (1 - p - q) * (1 - r)) ≤ 0 := by
      have h_lwd := mul_nonneg hsLWD (by positivity : 0 ≤ (1 - p) * p * (1 - p - q) * (1 - r))
      linarith
    have h_wwdd_sub : cylProb μ [.W, .W, .D, .D] ≤ cylProb μ [.W, .W, .D] :=
      cylProb_append_le μ [.W, .W, .D] .D
    have t_wwd_wwdd := mul_le_mul_of_nonpos_left h_wwdd_sub hcLD_fac
    have h_reg3 := genRegime3_coeff_WWDD_bound hp hq hr
    have h_reg3_nonpos :
        (1 - p - q) * (1 - r) *
          (-p - 4 * q + 4 * r + p ^ 2 + 4 * q ^ 2 + 5 * p * q - 9 * p * r - 5 * q * r -
            6 * r ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hop (by linarith [h3.2.2.2])
    have t_wwdd := mul_nonpos_of_nonpos_of_nonneg (le_trans h_reg3 h_reg3_nonpos)
      (cylProb_nonneg μ [.W, .W, .D, .D])
    have t_wwdw := mul_nonpos_of_nonpos_of_nonneg h_wwdw_c (cylProb_nonneg μ [.W, .W, .D, .W])
    have t_wwwd := mul_nonpos_of_nonpos_of_nonneg h_wwwd_c (cylProb_nonneg μ [.W, .W, .W, .D])
    linarith
  · have t_wwdw_bound := mul_le_mul_of_nonneg_right (w1_coeff_WWDW_bound hp hq hr)
      (cylProb_nonneg μ [.W, .W, .D, .W])
    have t_wwwd_bound := mul_le_mul_of_nonneg_right (w1_coeff_WWWD_bound hp hq hr)
      (cylProb_nonneg μ [.W, .W, .W, .D])
    have h_split_wwd := mul_le_mul_of_nonpos_left
      (cylProb_WWDW_add_WWDD_add_WWWD_le_two_mul_WWD hTR.1)
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2) hcLD_fac)
    have h4b := genRegime4_final_bounds hp hq hr
    have hfac := genRegime4_factor_nonpos hp hq hr h4
    have h_wwwd_nonpos :
        (1 / 2) * (-5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q -
          3 * r ^ 2 + 2 * r) * (1 - p - q) * (1 - r) ≤ 0 := by linarith
    have t_wwwd := mul_nonpos_of_nonpos_of_nonneg (le_trans h4b.1 h_wwwd_nonpos)
      (cylProb_nonneg μ [.W, .W, .W, .D])
    have t_wwdd := mul_nonpos_of_nonpos_of_nonneg (le_trans h4b.2.1 hfac)
      (cylProb_nonneg μ [.W, .W, .D, .D])
    have t_wwdw := mul_nonpos_of_nonpos_of_nonneg (le_trans h4b.2.2 hfac)
      (cylProb_nonneg μ [.W, .W, .D, .W])
    linarith

/-! ### 3. Unconditional $r = 0$ Stationary Zero-Draw Theorem -/

private lemma genEnvPCA_cylProb_LWD_r_zero_le {p q : ℝ} (hpqr : GenProbBounds p q 0)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ) :
    cylProb ((genEnvPCA p q 0 hpqr).step μ) [.L, .W, .D] ≤
      q * p * (1 - p - q) * cylProb μ [.D, .D] +
        q * (1 - p - q) * (1 + p - q) * cylProb μ [.L, .W, .D] +
        (q * (1 - q) * (1 - p - q) * cylProb μ [.D, .W] +
          (p * (1 - p) - q * (1 - q)) * (1 - p - q) * cylProb μ [.W, .W, .D, .W]) +
        (p * (1 - p - q) ^ 2 * cylProb μ [.W, .W, .W, .D] +
          q * p * (1 - p - q) * cylProb μ [.W, .D]) +
        q * (1 - q) * (1 - p - q) * cylProb μ [.L, .D, .D] +
        (q * (1 - q) * (1 - p - q) * cylProb μ [.W, .D, .D] +
          (p * (1 - p) - q * (1 - q)) * (1 - p - q) * cylProb μ [.W, .W, .D, .D] -
          q * (1 - p - q) ^ 2 * cylProb μ [.D, .W, .D, .D]) := by
  have hb2 := genLWDBlock2_le hpqr hT
  have hb3 := genLWDBlock3_le hpqr hT
  have hb6 := genLWDBlock6_le hpqr hT
  have hb7 := genLWDBlock7_le hpqr hT
  have hb8 := genLWDBlock8_le hpqr hT
  have hb9 := genLWDBlock9_le hpqr hT
  rw [genEnvPCA_cylProb_LWD_eq_sum_blocks hpqr μ,
    genLWDBlock1_r_zero, genLWDBlock4_r_zero, genLWDBlock5_r_zero]
  norm_num at hb2 hb3 hb6 hb7 hb8 hb9
  linarith [hb2, hb3, hb6, hb7, hb8, hb9]

private lemma genRhsCoeffWD_r_zero_eq (p q : ℝ) :
    genRhsCoeffWD p q 0 = 2 * p ^ 2 + p * q * (2 + p) + q * (1 + q) + q ^ 2 * (1 - q) := by
  rw [genRhsCoeffWD_def]; ring

private lemma genRhsCoeffDD_r_zero_eq (p q : ℝ) :
    genRhsCoeffDD p q 0 = p ^ 2 + p * q + q ^ 2 * (2 - q) + p ^ 2 * q := by
  rw [genRhsCoeffDD_def]; ring

private lemma three_sub_genWtPolyLWD_r_zero_nonneg {p q : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ 3 - genWtPolyLWD p q 0 * (1 - p - q) * (1 - 0) := by
  have hid :
      3 - genWtPolyLWD p q 0 * (1 - p - q) * (1 - 0) =
        2 * p + p ^ 2 + 2 * p ^ 2 * q + 2 * q * (1 - q ^ 2) + 3 * q ^ 2 := by
    rw [genWtPolyLWD_def]; ring
  have h1q2 : 0 ≤ 1 - q ^ 2 := by nlinarith
  rw [hid]; positivity

private lemma genWeight0_r_zero_step_le {p q : ℝ} (hpqr : GenProbBounds p q 0)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    genWeight0 ((genEnvPCA p q 0 hpqr).step μ) ≤
      genWeight0 μ -
        genRhsCoeffWD p q 0 *
          (cylProb μ [.W, .D] - cylProb μ [.W, .W, .W, .D] - cylProb μ [.D, .W, .D, .D] -
            cylProb μ [.L, .W, .D]) -
        genRhsCoeffDD p q 0 * cylProb μ [.D, .D] +
        genWtCoeffLD p q 0 * cylProb μ [.L, .D] +
        genWtCoeffLDL p q 0 * cylProb μ [.L, .D, .L] -
        (3 - genWtPolyLWD p q 0 * (1 - p - q) * (1 - 0)) * cylProb μ [.L, .W, .D] +
        (p * (1 - p) - q * (1 - q)) * (1 - p - q) * cylProb μ [.W, .W, .D, .W] +
        (-genRhsCoeffWD p q 0 + p * (1 - p - q) ^ 2) * cylProb μ [.W, .W, .W, .D] +
        (p * (1 - p) - q * (1 - q)) * (1 - p - q) * cylProb μ [.W, .W, .D, .D] -
        (genRhsCoeffWD p q 0 + q * (1 - p - q) ^ 2) * cylProb μ [.D, .W, .D, .D] := by
  have hD := genEnvPCA_cylProb_D hpqr hTR
  have hWD := genEnvPCA_cylProb_WD hpqr hTR
  have hLWD := genEnvPCA_cylProb_LWD_r_zero_le hpqr hTR.1
  have hDW : cylProb μ [.D, .W] = cylProb μ [.W, .D] := cylProb_rev2 hTR .W .D
  have hsD : cylProb μ [.D] = cylProb μ [.W, .D] + cylProb μ [.D, .D] + cylProb μ [.L, .D] :=
    cylProb_eq_add_cons hTR.1 [.D]
  have hsDD : cylProb μ [.D, .D] =
      cylProb μ [.W, .D, .D] + cylProb μ [.D, .D, .D] + cylProb μ [.L, .D, .D] :=
    cylProb_eq_add_cons hTR.1 [.D, .D]
  have hqfac : 0 ≤ q * (1 - q) * (1 - p - q) :=
    mul_nonneg (mul_nonneg hpqr.q_nonneg (by linarith [hpqr.q_le_one]))
      hpqr.one_sub_p_sub_q_nonneg
  have hWDD_LDD :
      q * (1 - q) * (1 - p - q) * (cylProb μ [.W, .D, .D] + cylProb μ [.L, .D, .D]) ≤
        q * (1 - q) * (1 - p - q) * cylProb μ [.D, .D] := by
    refine mul_le_mul_of_nonneg_left ?_ hqfac
    linarith [cylProb_nonneg μ [.D, .D, .D]]
  rw [genWeight0_def, genWeight0_def, hD, hWD]
  rw [hDW] at hLWD
  rw [genRhsCoeffWD_def, genRhsCoeffDD_def, genWtCoeffLD_def, genWtCoeffLDL_def, genWtPolyLWD_def]
  linarith [hLWD, hWDD_LDD, hsD]

private lemma zero_edge_q_lt_p_WWWD_strict {p q : ℝ}
    (hq0 : 0 ≤ q) (hqp : q < p) (hpq1 : p + q < 1) :
    0 < -((-genRhsCoeffWD p q 0 + p * (1 - p - q) ^ 2) -
      (3 - genWtPolyLWD p q 0 * (1 - p - q) * (1 - 0)) * ((1 - p) * p * (1 - p - q)) +
      (1 / 2) * genWtCoeffLD p q 0 * ((1 - p) * (1 - p - q))) := by
  let u : ℝ := p - q
  let a : ℝ := 1 - p - q
  have hu : 0 < u := by dsimp [u]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hp0 : 0 ≤ p := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hsLWD_nn : 0 ≤ (3 - genWtPolyLWD p q 0 * (1 - p - q) * (1 - 0)) *
      ((1 - p) * p * (1 - p - q)) :=
    mul_nonneg (three_sub_genWtPolyLWD_r_zero_nonneg hp0 hq0 hq1)
      (mul_nonneg (mul_nonneg (by linarith) hp0) ha.le)
  have hs12_eq :
      genRhsCoeffWD p q 0 - p * (1 - p - q) ^ 2 -
          (1 / 2) * genWtCoeffLD p q 0 * ((1 - p) * (1 - p - q)) =
        32 * q ^ 4 + 64 * q ^ 3 * u + 38 * q ^ 3 * a + 48 * q ^ 2 * u ^ 2 +
          52 * q ^ 2 * u * a + 14 * q ^ 2 * a ^ 2 + 16 * q * u ^ 3 +
          (49 / 2) * q * u ^ 2 * a + 9 * q * u * a ^ 2 + 2 * q * a ^ 3 +
          2 * u ^ 4 + 4 * u ^ 3 * a + (3 / 2) * u ^ 2 * a ^ 2 := by
    rw [genRhsCoeffWD_def, genWtCoeffLD_def]
    dsimp [u, a]; ring
  have hmain : 0 < 2 * u ^ 4 := by positivity
  have hrest : 0 ≤ 32 * q ^ 4 + 64 * q ^ 3 * u + 38 * q ^ 3 * a + 48 * q ^ 2 * u ^ 2 +
      52 * q ^ 2 * u * a + 14 * q ^ 2 * a ^ 2 + 16 * q * u ^ 3 +
      (49 / 2) * q * u ^ 2 * a + 9 * q * u * a ^ 2 + 2 * q * a ^ 3 +
      4 * u ^ 3 * a + (3 / 2) * u ^ 2 * a ^ 2 := by positivity
  linarith

private lemma zero_edge_q_lt_p_WWDD_nonpos {p q : ℝ}
    (hq0 : 0 ≤ q) (hqp : q < p) (hpq1 : p + q < 1) :
    (p * (1 - p) - q * (1 - q)) * (1 - p - q) +
      genWtCoeffLDL p q 0 * ((1 - p) * (1 - p - q) * q) -
      (3 - genWtPolyLWD p q 0 * (1 - p - q) * (1 - 0)) * ((1 - p) * p * (1 - p - q)) +
      (1 / 2) * genWtCoeffLD p q 0 * ((1 - p) * (1 - p - q)) ≤ 0 := by
  let u : ℝ := p - q
  let a : ℝ := 1 - p - q
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have h_eq :
      -((p * (1 - p) - q * (1 - q)) * (1 - p - q) +
          genWtCoeffLDL p q 0 * ((1 - p) * (1 - p - q) * q) -
          (3 - genWtPolyLWD p q 0 * (1 - p - q) * (1 - 0)) * ((1 - p) * p * (1 - p - q)) +
          (1 / 2) * genWtCoeffLD p q 0 * ((1 - p) * (1 - p - q))) =
        a * (32 * q ^ 5 + 76 * q ^ 4 * u + 68 * q ^ 4 * a + 66 * q ^ 3 * u ^ 2 +
          130 * q ^ 3 * u * a + 52 * q ^ 3 * a ^ 2 + 25 * q ^ 2 * u ^ 3 +
          89 * q ^ 2 * u ^ 2 * a + 67 * q ^ 2 * u * a ^ 2 + 19 * q ^ 2 * a ^ 3 +
          (7 / 2) * q * u ^ 4 + 26 * q * u ^ 3 * a + (55 / 2) * q * u ^ 2 * a ^ 2 +
          12 * q * u * a ^ 3 + 3 * q * a ^ 4 + (5 / 2) * u ^ 4 * a + 4 * u ^ 3 * a ^ 2 +
          (3 / 2) * u ^ 2 * a ^ 3) := by
    rw [genWtCoeffLDL_def, genWtPolyLWD_def, genWtCoeffLD_def]
    dsimp [u, a]; ring
  have hnn : 0 ≤ a * (32 * q ^ 5 + 76 * q ^ 4 * u + 68 * q ^ 4 * a + 66 * q ^ 3 * u ^ 2 +
      130 * q ^ 3 * u * a + 52 * q ^ 3 * a ^ 2 + 25 * q ^ 2 * u ^ 3 +
      89 * q ^ 2 * u ^ 2 * a + 67 * q ^ 2 * u * a ^ 2 + 19 * q ^ 2 * a ^ 3 +
      (7 / 2) * q * u ^ 4 + 26 * q * u ^ 3 * a + (55 / 2) * q * u ^ 2 * a ^ 2 +
      12 * q * u * a ^ 3 + 3 * q * a ^ 4 + (5 / 2) * u ^ 4 * a + 4 * u ^ 3 * a ^ 2 +
      (3 / 2) * u ^ 2 * a ^ 3) := by positivity
  linarith

/-- Unconditional zero-draw theorem at the boundary $r = 0$ across the entire parameter space
$\Theta$ (no smallness assumption on $p$ or $q$). -/
theorem genEnvPCA_zero_edge_stationary_cylProb_D_eq_zero {p q : ℝ}
    (hΘ : InGenParamSpace p q 0) {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hTR : IsTransReflInvariant μ) (hstat : (genEnvPCA p q 0 hΘ.genProbBounds).IsStationary μ) :
    cylProb μ [.D] = 0 := by
  have hpqr := hΘ.genProbBounds
  have hp0 := hpqr.p_nonneg; have hq0 := hpqr.q_nonneg; have hq1 := hpqr.q_le_one
  have hpq_pos : 0 < p + q := by linarith [hΘ.2.2.2.2.2.2.1]
  have hpq_le := hpqr.add_le_one
  rw [OneDimPCA.isStationary_iff] at hstat
  by_cases hpq1 : p + q = 1
  · have hD := genEnvPCA_cylProb_D hpqr hTR
    have h1pq : 1 - p - q = 0 := by linarith
    rw [hstat, h1pq] at hD
    linarith
  · have hpq_lt : p + q < 1 := lt_of_le_of_ne hpq_le hpq1
    have ha_pos : 0 < 1 - p - q := by linarith
    have hw0 := genWeight0_r_zero_step_le hpqr hTR
    have hcDD_pos : 0 < genRhsCoeffDD p q 0 := by
      rw [genRhsCoeffDD_r_zero_eq]
      have hq2 : 0 ≤ q ^ 2 * (2 - q) := mul_nonneg (sq_nonneg q) (by linarith)
      have hp_or_q : 0 < p ^ 2 + q ^ 2 * (2 - q) := by
        by_cases hpz : p = 0
        · have hqp : 0 < q := by linarith
          have h2q : 0 < 2 - q := by linarith
          positivity
        · have : 0 < p ^ 2 := sq_pos_of_ne_zero hpz
          positivity
      nlinarith [mul_nonneg hp0 hq0, mul_nonneg (sq_nonneg p) hq0]
    have hcLD_neg : genWtCoeffLD p q 0 < 0 := by
      rw [genWtCoeffLD_def]
      have hid : 4 * 0 - 2 * (p + q) + (p + q) ^ 2 - 6 * 0 ^ 2 - 3 * 0 * (p + 2 * q) =
          -((p + q) * (2 - p - q)) := by ring
      rw [hid]; nlinarith
    have hcWD_nn : 0 ≤ genRhsCoeffWD p q 0 := by
      rw [genRhsCoeffWD_r_zero_eq]
      have h1q : 0 ≤ 1 - q := by linarith
      positivity
    have hcWD_split : 0 ≤ cylProb μ [.W, .D] - cylProb μ [.W, .W, .W, .D] -
        cylProb μ [.D, .W, .D, .D] - cylProb μ [.L, .W, .D] := by
      linarith [cylProb_WWWD_add_DWDD_add_LWD_le_WD hTR.1]
    have hcLDL_nonpos : genWtCoeffLDL p q 0 ≤ 0 := by
      rw [genWtCoeffLDL_def]
      have hid : (1 - p - q) * (1 - 0) * (-1 + p + q + 0 ^ 2 + 2 * q * 0) =
          -(1 - p - q) ^ 2 := by ring
      rw [hid]; nlinarith [sq_nonneg (1 - p - q)]
    have hcLWD_nn := three_sub_genWtPolyLWD_r_zero_nonneg hp0 hq0 hq1
    have hDD_to_WDW : ∀ hDD : cylProb μ [.D, .D] = 0, cylProb μ [.W, .D, .W] = 0 := by
      intro hDD
      have hsub := tuple3_le_cylProb_step_pair (genEnvPCA p q 0 hpqr) μ .D .D .W .D .W
      simp only [genEnvPCA_φ, genEnvTrans_W_D_D, genEnvTrans_D_W_D, sub_zero, mul_one] at hsub
      rw [hstat, hDD] at hsub
      have ha2 : 0 < (1 - p - q) * (1 - p - q) := mul_pos ha_pos ha_pos
      have hnonneg : 0 ≤ ((1 - p - q) * (1 - p - q)) * cylProb μ [.W, .D, .W] :=
        mul_nonneg ha2.le (cylProb_nonneg μ [.W, .D, .W])
      have hzero : ((1 - p - q) * (1 - p - q)) * cylProb μ [.W, .D, .W] = 0 := by linarith
      exact (mul_eq_zero.mp hzero).resolve_left ha2.ne'
    have hDD_to_WDD : ∀ hDD : cylProb μ [.D, .D] = 0, cylProb μ [.W, .D, .D] = 0 := fun hDD ↦ by
      have := cylProb_cons_le hTR.1 .W [.D, .D]
      linarith [cylProb_nonneg μ [.W, .D, .D]]
    rcases le_or_gt p q with hpq | hqp
    · have hWWWD_nonpos : -genRhsCoeffWD p q 0 + p * (1 - p - q) ^ 2 ≤ 0 := by
        rw [genRhsCoeffWD_r_zero_eq]
        have hid2 :
            2 * p ^ 2 + p * q * (2 + p) + q * (1 + q) + q ^ 2 * (1 - q) -
                p * (1 - p - q) ^ 2 =
              p * (1 - (1 - p - q) ^ 2) + (q - p) + 2 * p ^ 2 + 2 * p * q +
                q ^ 2 * (2 - q) + p ^ 2 * q := by ring
        have h1a2 : 0 ≤ 1 - (1 - p - q) ^ 2 := by nlinarith
        have hqp_nn : 0 ≤ q - p := sub_nonneg.mpr hpq
        have h2q_nn : 0 ≤ 2 - q := by linarith
        have hpos : 0 ≤ p * (1 - (1 - p - q) ^ 2) + (q - p) + 2 * p ^ 2 + 2 * p * q +
            q ^ 2 * (2 - q) + p ^ 2 * q := by positivity
        linarith
      have hWW_nonpos : (p * (1 - p) - q * (1 - q)) * (1 - p - q) ≤ 0 := by
        have hid : (p * (1 - p) - q * (1 - q)) * (1 - p - q) =
            -(q - p) * (1 - p - q) ^ 2 := by ring
        rw [hid]
        have hqp_nn : 0 ≤ q - p := sub_nonneg.mpr hpq
        nlinarith [sq_nonneg (1 - p - q)]
      have hDWDD_nonpos : -(genRhsCoeffWD p q 0 + q * (1 - p - q) ^ 2) ≤ 0 := by
        have : 0 ≤ q * (1 - p - q) ^ 2 := by positivity
        linarith
      rw [hstat] at hw0
      have t1 := mul_nonneg hcWD_nn hcWD_split
      have t2 := mul_nonpos_of_nonpos_of_nonneg hcLDL_nonpos (cylProb_nonneg μ [.L, .D, .L])
      have t3 := mul_nonneg hcLWD_nn (cylProb_nonneg μ [.L, .W, .D])
      have t4 := mul_nonpos_of_nonpos_of_nonneg hWW_nonpos (cylProb_nonneg μ [.W, .W, .D, .W])
      have t5 := mul_nonpos_of_nonpos_of_nonneg hWWWD_nonpos (cylProb_nonneg μ [.W, .W, .W, .D])
      have t6 := mul_nonpos_of_nonpos_of_nonneg hWW_nonpos (cylProb_nonneg μ [.W, .W, .D, .D])
      have t7 := mul_nonpos_of_nonpos_of_nonneg hDWDD_nonpos (cylProb_nonneg μ [.D, .W, .D, .D])
      have h_dd_nn := mul_nonneg hcDD_pos.le (cylProb_nonneg μ [.D, .D])
      have h_ld_nn := mul_nonneg (neg_nonneg.mpr hcLD_neg.le) (cylProb_nonneg μ [.L, .D])
      have hDD : cylProb μ [.D, .D] = 0 :=
        (mul_eq_zero.mp (by linarith : genRhsCoeffDD p q 0 * cylProb μ [.D, .D] = 0)).resolve_left
          hcDD_pos.ne'
      have hLD : cylProb μ [.L, .D] = 0 :=
        (mul_eq_zero.mp (by linarith :
          (-genWtCoeffLD p q 0) * cylProb μ [.L, .D] = 0)).resolve_left
          (neg_ne_zero.mpr hcLD_neg.ne)
      have hLDW : cylProb μ [.L, .D, .W] = 0 := by
        have hle : cylProb μ [.L, .D, .W] ≤ cylProb μ [.L, .D] :=
          cylProb_append_le μ [.L, .D] .W
        linarith [cylProb_nonneg μ [.L, .D, .W]]
      have hWDL : cylProb μ [.W, .D, .L] = 0 := by rw [cylProb_rev3 hTR .L .D .W, hLDW]
      have hWDW := hDD_to_WDW hDD
      have hWDD := hDD_to_WDD hDD
      have hWD : cylProb μ [.W, .D] = 0 := by
        rw [cylProb_eq_add_append2 μ .W .D, hWDW, hWDD, hWDL]; ring
      rw [cylProb_eq_add_cons hTR.1 [.D], hWD, hDD, hLD]; ring
    · have hp_pos : 0 < p := by linarith
      have hcWD_pos : 0 < genRhsCoeffWD p q 0 := by
        rw [genRhsCoeffWD_r_zero_eq]
        have h1q : 0 ≤ 1 - q := by linarith
        have h2 : 0 < 2 * p ^ 2 := by positivity
        nlinarith [mul_nonneg (mul_nonneg hp0 hq0) (by linarith : 0 ≤ 2 + p),
          mul_nonneg hq0 (by linarith : 0 ≤ 1 + q), mul_nonneg (sq_nonneg q) h1q]
      have hLD_ge := mul_le_mul_of_nonpos_left (genEnvPCA_cylProb_LD_ge hpqr μ) hcLD_neg.le
      have hLDL_ge := mul_le_mul_of_nonpos_left (genEnvPCA_cylProb_LDL_ge hpqr μ) hcLDL_nonpos
      have hLWD_ge := mul_le_mul_of_nonpos_left (genEnvPCA_cylProb_LWD_ge hpqr μ)
        (neg_nonpos.mpr hcLWD_nn)
      have h1p : 0 ≤ 1 - p := by linarith
      have hWWD_split := mul_le_mul_of_nonpos_left
        (cylProb_WWDW_add_WWDD_add_WWWD_le_two_mul_WWD hTR.1)
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (mul_nonpos_of_nonpos_of_nonneg hcLD_neg.le
            (mul_nonneg (mul_nonneg h1p ha_pos.le) (by norm_num : (0 : ℝ) ≤ 1 - 0))))
      have hwwdd_nonpos := zero_edge_q_lt_p_WWDD_nonpos hq0 hqp hpq_lt
      have hwwwd_strict := zero_edge_q_lt_p_WWWD_strict hq0 hqp hpq_lt
      have hdwdd_nonpos : -(genRhsCoeffWD p q 0 + q * (1 - p - q) ^ 2) ≤ 0 := by
        have : 0 ≤ q * (1 - p - q) ^ 2 := by positivity
        linarith
      have hcLDW0 : genWtCoeffLDW p q 0 = 0 := by rw [genWtCoeffLDW_def]; ring
      have hw1_step :
          genWeight1 p q 0 ((genEnvPCA p q 0 hpqr).step μ) ≤
            genWeight1 p q 0 μ -
              genRhsCoeffWD p q 0 *
                (cylProb μ [.W, .D] - cylProb μ [.W, .W, .W, .D] - cylProb μ [.D, .W, .D, .D] -
                  cylProb μ [.L, .W, .D]) -
              genRhsCoeffDD p q 0 * cylProb μ [.D, .D] +
              ((-genRhsCoeffWD p q 0 + p * (1 - p - q) ^ 2) -
                (3 - genWtPolyLWD p q 0 * (1 - p - q) * (1 - 0)) * ((1 - p) * p * (1 - p - q)) +
                (1 / 2) * genWtCoeffLD p q 0 * ((1 - p) * (1 - p - q))) *
                cylProb μ [.W, .W, .W, .D] +
              ((p * (1 - p) - q * (1 - q)) * (1 - p - q) +
                genWtCoeffLDL p q 0 * ((1 - p) * (1 - p - q) * q) -
                (3 - genWtPolyLWD p q 0 * (1 - p - q) * (1 - 0)) * ((1 - p) * p * (1 - p - q)) +
                (1 / 2) * genWtCoeffLD p q 0 * ((1 - p) * (1 - p - q))) *
                (cylProb μ [.W, .W, .D, .W] + cylProb μ [.W, .W, .D, .D]) -
              (genRhsCoeffWD p q 0 + q * (1 - p - q) ^ 2) * cylProb μ [.D, .W, .D, .D] := by
        rw [genWeight1_eq_genWeight0_sub p q 0 ((genEnvPCA p q 0 hpqr).step μ),
          genWeight1_eq_genWeight0_sub p q 0 μ, hcLDW0, zero_mul, zero_mul, add_zero, add_zero]
        norm_num at hLD_ge hLDL_ge hLWD_ge hWWD_split
        linarith
      rw [hstat] at hw1_step
      have t1 := mul_nonneg hcWD_pos.le hcWD_split
      have t2 := mul_nonpos_of_nonpos_of_nonneg hwwdd_nonpos
        (add_nonneg (cylProb_nonneg μ [.W, .W, .D, .W]) (cylProb_nonneg μ [.W, .W, .D, .D]))
      have t3 := mul_nonpos_of_nonpos_of_nonneg hdwdd_nonpos (cylProb_nonneg μ [.D, .W, .D, .D])
      have h_dd_nn := mul_nonneg hcDD_pos.le (cylProb_nonneg μ [.D, .D])
      have h_wwwd_nn := mul_nonneg hwwwd_strict.le (cylProb_nonneg μ [.W, .W, .W, .D])
      have hDD : cylProb μ [.D, .D] = 0 :=
        (mul_eq_zero.mp (by linarith : genRhsCoeffDD p q 0 * cylProb μ [.D, .D] = 0)).resolve_left
          hcDD_pos.ne'
      have hWDW := hDD_to_WDW hDD
      have hWDD := hDD_to_WDD hDD
      have hWD_le_LD : cylProb μ [.W, .D] ≤ cylProb μ [.L, .D] := by
        calc cylProb μ [.W, .D]
            = cylProb μ [.W, .D, .W] + cylProb μ [.W, .D, .D] + cylProb μ [.W, .D, .L] :=
              cylProb_eq_add_append2 μ .W .D
          _ = cylProb μ [.L, .D, .W] := by rw [hWDW, hWDD, cylProb_rev3 hTR .L .D .W]; ring
          _ ≤ cylProb μ [.L, .D] := cylProb_append_le μ [.L, .D] .W
      have hD_step := genEnvPCA_cylProb_D hpqr hTR
      rw [hstat, hDD] at hD_step
      have hD_cons := cylProb_eq_add_cons hTR.1 [.D]
      have h2WD_le_D : 2 * cylProb μ [.W, .D] ≤ cylProb μ [.D] := by linarith
      have hD_eq_WD : cylProb μ [.D] = 2 * (1 - p - q) * cylProb μ [.W, .D] := by linarith
      have hpq_wd : 2 * (p + q) * cylProb μ [.W, .D] ≤ 0 := by linarith
      have hpq_wd_nn : 0 ≤ 2 * (p + q) * cylProb μ [.W, .D] :=
        mul_nonneg (by linarith) (cylProb_nonneg μ [.W, .D])
      have hWD_zero : cylProb μ [.W, .D] = 0 :=
        (mul_eq_zero.mp (le_antisymm hpq_wd hpq_wd_nn)).resolve_left (by linarith)
      rw [hD_eq_WD, hWD_zero, mul_zero]

/-! ### 4. Theorem 4 (`thm:generalized_envelope_PCA_D`) -/

private lemma genEnvPCA_cylProb_DD_ge {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    (1 - p - q) ^ 2 * (1 - r) ^ 2 *
        (cylProb μ [.W, .D, .W] + 2 * r * cylProb μ [.W, .D, .L] +
          r ^ 2 * cylProb μ [.L, .D, .L]) ≤
      cylProb ((genEnvPCA p q r hpqr).step μ) [.D, .D] := by
  have hpq := hpqr.one_sub_p_sub_q_nonneg; have hor := hpqr.one_sub_r_nonneg
  have hr0 := hpqr.r_nonneg; have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hpqr.r_le_one]
  have hmid :
      (∑ b₀ : EnvelopeState, ∑ b₂ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ b₀ .D .D * (genEnvPCA p q r hpqr).φ .D b₂ .D) *
            cylProb μ [b₀, .D, b₂]) ≤
        cylProb ((genEnvPCA p q r hpqr).step μ) [.D, .D] := by
    rw [cylProb_step_pair]
    refine Finset.sum_le_sum fun b₀ _ ↦ Finset.single_le_sum
      (f := fun b₁ ↦ ∑ b₂ : EnvelopeState,
        ((genEnvPCA p q r hpqr).φ b₀ b₁ .D * (genEnvPCA p q r hpqr).φ b₁ b₂ .D) *
          cylProb μ [b₀, b₁, b₂])
      (fun b₁ _ ↦ Finset.sum_nonneg fun b₂ _ ↦ mul_nonneg (mul_nonneg
        (genEnvTrans_nonneg hpqr _ _ _) (genEnvTrans_nonneg hpqr _ _ _)) (cylProb_nonneg μ _))
      (Finset.mem_univ (.D : EnvelopeState))
  simp only [EnvelopeState.sum_univ, genEnvPCA_φ, genEnvTrans_W_D_D, genEnvTrans_D_W_D,
    genEnvTrans_D_D_D, genEnvTrans_D_L_D, genEnvTrans_L_D_D] at hmid
  have hnn : ∀ w, 0 ≤ cylProb μ w := cylProb_nonneg μ
  have h1 : 0 ≤ ((1 - p - q) * (1 - r) * ((1 - p - q) * (1 - r ^ 2))) *
      cylProb μ [.W, .D, .D] := mul_nonneg (by positivity) (hnn _)
  have h2 : 0 ≤ ((1 - p - q) * (1 - r ^ 2) * ((1 - p - q) * (1 - r))) *
      cylProb μ [.D, .D, .W] := mul_nonneg (by positivity) (hnn _)
  have h3 : 0 ≤ ((1 - p - q) * (1 - r ^ 2) * ((1 - p - q) * (1 - r ^ 2))) *
      cylProb μ [.D, .D, .D] := mul_nonneg (by positivity) (hnn _)
  have h4 : 0 ≤ ((1 - p - q) * (1 - r ^ 2) * ((1 - p - q) * r * (1 - r))) *
      cylProb μ [.D, .D, .L] := mul_nonneg (by positivity) (hnn _)
  have h5 : 0 ≤ ((1 - p - q) * r * (1 - r) * ((1 - p - q) * (1 - r ^ 2))) *
      cylProb μ [.L, .D, .D] := mul_nonneg (by positivity) (hnn _)
  have hid :
      ((1 - p - q) * (1 - r) * ((1 - p - q) * (1 - r))) * cylProb μ [.W, .D, .W] +
          ((1 - p - q) * (1 - r) * ((1 - p - q) * r * (1 - r))) * cylProb μ [.W, .D, .L] +
          ((1 - p - q) * r * (1 - r) * ((1 - p - q) * (1 - r))) * cylProb μ [.L, .D, .W] +
          ((1 - p - q) * r * (1 - r) * ((1 - p - q) * r * (1 - r))) * cylProb μ [.L, .D, .L] =
        (1 - p - q) ^ 2 * (1 - r) ^ 2 *
          (cylProb μ [.W, .D, .W] + 2 * r * cylProb μ [.W, .D, .L] +
            r ^ 2 * cylProb μ [.L, .D, .L]) := by
    rw [cylProb_rev3 hTR .L .D .W]; ring
  linarith

/-- Explicit-threshold version of Theorem 4 (`\label{thm:generalized_envelope_PCA_D}`):
every translation- and reflection-invariant stationary distribution $\mu$ for $\widehat{G}_{p,q,r}$
with $p, q, r \le 1/50$ satisfying `GenUniversalCond` and one of `GenRegime1`–`GenRegime4`
assigns $\mu(D) = 0$. -/
theorem genEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth {p q r : ℝ}
    (hΘ : InGenParamSpace p q r) (hp : p ≤ 1 / 50) (hq : q ≤ 1 / 50) (hr : r ≤ 1 / 50)
    (huniv : GenUniversalCond p q r)
    (hreg : GenRegime1 p q r ∨ GenRegime2 p q r ∨ GenRegime3 p q r ∨ GenRegime4 p q r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (hTR : IsTransReflInvariant μ)
    (hstat : (genEnvPCA p q r hΘ.genProbBounds).IsStationary μ) :
    cylProb μ [.D] = 0 := by
  by_cases hr0 : r = 0
  · subst hr0
    exact genEnvPCA_zero_edge_stationary_cylProb_D_eq_zero hΘ hTR hstat
  · have hpqr := hΘ.genProbBounds
    have hr_pos : 0 < r := lt_of_le_of_ne hpqr.r_nonneg (Ne.symm hr0)
    have hp_bnd : 0 ≤ p ∧ p ≤ 1 / 50 := ⟨hpqr.p_nonneg, hp⟩
    have hq_bnd : 0 ≤ q ∧ q ≤ 1 / 50 := ⟨hpqr.q_nonneg, hq⟩
    have hr_bnd : 0 ≤ r ∧ r ≤ 1 / 50 := ⟨hpqr.r_nonneg, hr⟩
    have hcWD_nn := genRhsCoeffWD_nonneg hp_bnd hq_bnd hr_bnd
    have hcWLD_nn := genRhsCoeffWLD_nonneg p q r
    have hcDD_pos := genRhsCoeffDD_pos_of_univ hp_bnd hq_bnd hr_bnd hΘ.2.2.2.2.2.2.1 huniv
    have hcWD_split : 0 ≤ cylProb μ [.W, .D] - cylProb μ [.W, .W, .W, .D] -
        cylProb μ [.D, .W, .D, .D] - cylProb μ [.L, .W, .D] := by
      linarith [cylProb_WWWD_add_DWDD_add_LWD_le_WD hTR.1]
    have hDD_zero : cylProb μ [.D, .D] = 0 := by
      rw [OneDimPCA.isStationary_iff] at hstat
      rcases hreg with h1 | h234
      · have hw := genWeight0_step_le_regime1 hp_bnd hq_bnd hr_bnd hpqr huniv h1 hTR
        rw [hstat] at hw
        have t1 := mul_nonneg hcWD_nn hcWD_split
        have t2 := mul_nonneg hcWLD_nn (cylProb_nonneg μ [.W, .L, .D])
        have t3 := mul_nonneg hcWLD_nn (cylProb_nonneg μ [.D, .L, .D])
        nlinarith [cylProb_nonneg μ [.D, .D]]
      · have hw := genWeight1_step_le_regimes234 hp_bnd hq_bnd hr_bnd hpqr huniv h234 hTR
        rw [hstat] at hw
        have t1 := mul_nonneg hcWD_nn hcWD_split
        have t2 := mul_nonneg hcWLD_nn (cylProb_nonneg μ [.W, .L, .D])
        have t3 := mul_nonneg hcWLD_nn (cylProb_nonneg μ [.D, .L, .D])
        nlinarith [cylProb_nonneg μ [.D, .D]]
    rw [OneDimPCA.isStationary_iff] at hstat
    have hDD_ge := genEnvPCA_cylProb_DD_ge hpqr hTR
    rw [hstat, hDD_zero] at hDD_ge
    have hpref : 0 < (1 - p - q) ^ 2 * (1 - r) ^ 2 := by
      have h1pq : 0 < 1 - p - q := by linarith
      have h1r : 0 < 1 - r := by linarith
      positivity
    have hsum_nonpos :
        cylProb μ [.W, .D, .W] + 2 * r * cylProb μ [.W, .D, .L] +
          r ^ 2 * cylProb μ [.L, .D, .L] ≤ 0 := by nlinarith
    have hWDW : cylProb μ [.W, .D, .W] = 0 := by
      have h1 := mul_nonneg (by positivity : 0 ≤ 2 * r) (cylProb_nonneg μ [.W, .D, .L])
      have h2 := mul_nonneg (sq_nonneg r) (cylProb_nonneg μ [.L, .D, .L])
      linarith [cylProb_nonneg μ [.W, .D, .W]]
    have hWDL : cylProb μ [.W, .D, .L] = 0 := by
      have h2 := mul_nonneg (sq_nonneg r) (cylProb_nonneg μ [.L, .D, .L])
      nlinarith [cylProb_nonneg μ [.W, .D, .W], cylProb_nonneg μ [.W, .D, .L]]
    have hLDL : cylProb μ [.L, .D, .L] = 0 := by
      have h1 := mul_nonneg (by positivity : 0 ≤ 2 * r) (cylProb_nonneg μ [.W, .D, .L])
      have h2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      nlinarith [cylProb_nonneg μ [.W, .D, .W], cylProb_nonneg μ [.L, .D, .L]]
    have hLDW : cylProb μ [.L, .D, .W] = 0 := by rw [cylProb_rev3 hTR .W .D .L, hWDL]
    have h0 : ∀ {w}, cylProb μ w ≤ 0 → cylProb μ w = 0 :=
      fun h ↦ le_antisymm h (cylProb_nonneg μ _)
    have hWDD : cylProb μ [.W, .D, .D] = 0 :=
      h0 (by simpa [hDD_zero] using cylProb_cons_le hTR.1 .W [.D, .D])
    have hDDW : cylProb μ [.D, .D, .W] = 0 :=
      h0 (by simpa [hDD_zero] using cylProb_append_le μ [.D, .D] .W)
    have hLDD : cylProb μ [.L, .D, .D] = 0 :=
      h0 (by simpa [hDD_zero] using cylProb_cons_le hTR.1 .L [.D, .D])
    have hDDL : cylProb μ [.D, .D, .L] = 0 :=
      h0 (by simpa [hDD_zero] using cylProb_append_le μ [.D, .D] .L)
    have hDDD : cylProb μ [.D, .D, .D] = 0 :=
      h0 (by simpa [hDD_zero] using cylProb_append_le μ [.D, .D] .D)
    rw [cylProb_D_eq_sum_middle_D hTR.1, hWDW, hWDD, hWDL, hDDW, hDDD, hDDL, hLDW, hLDD, hLDL]
    ring

/-- **Theorem 4** (`\label{thm:generalized_envelope_PCA_D}`): there exist sufficiently small
thresholds $\varepsilon_1, \varepsilon_2, \varepsilon_3 \in (0, 1)$ (namely $\varepsilon_1 =
\varepsilon_2 = \varepsilon_3 = 1/50$) such that whenever $(p, q, r) \in \Theta$ satisfies
$p \le \varepsilon_1$, $q \le \varepsilon_2$, $r \le \varepsilon_3$, `GenUniversalCond`, and at
least one of `GenRegime1`–`GenRegime4`, every translation- and reflection-invariant stationary
distribution $\mu$ for $\widehat{G}_{p,q,r}$ assigns probability $0$ to $\{\eta(x) = D\}$ for every
$x \in \mathbb{Z}$. -/
theorem theorem_generalized_envelope_PCA_D :
    ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₂ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {p q r : ℝ} (hΘ : InGenParamSpace p q r),
        p ≤ ε₁ → q ≤ ε₂ → r ≤ ε₃ → GenUniversalCond p q r →
        (GenRegime1 p q r ∨ GenRegime2 p q r ∨ GenRegime3 p q r ∨ GenRegime4 p q r) →
        ∀ (μ : ProbabilityMeasure (ℤ → EnvelopeState)), IsTransReflInvariant μ →
          (genEnvPCA p q r hΘ.genProbBounds).IsStationary μ →
          ∀ x : ℤ, (μ : Measure (ℤ → EnvelopeState)).real {η | η x = .D} = 0 := by
  refine ⟨1 / 50, ⟨by norm_num, by norm_num⟩, 1 / 50, ⟨by norm_num, by norm_num⟩,
    1 / 50, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro p q r hΘ hp hq hr huniv hreg μ hTR hstat x
  have hsing : {η : ℤ → EnvelopeState | η x = .D} = wordCyl x [.D] :=
    (wordCyl_singleton (A := EnvelopeState) x .D).symm
  rw [hsing, measureReal_wordCyl_eq_cylProb hTR.1 x [.D]]
  exact genEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ hp hq hr huniv hreg μ hTR
    hstat

end Papers.arxiv_2405_12199
