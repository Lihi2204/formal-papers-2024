module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2407_05564.RegretEpochErrors
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Logarithmic Regret Analysis for Algorithm 3

Establishes the repaired logarithmic cumulative regret bound (Theorem 1) for Algorithm 3
(`resolveAssortment`, `resolveChoice`,
`resolveMeasure`) under standing Assumptions
(A1)–(A3) in `arXiv:2407.05564`. Both the general uniform bound valid for all `M, K, T` and
`A₀ ≥ 0, B₀ > 0` and the normalized `O(A₀² B₀⁷ K⁵ M N log T / min(ρ₀², χ₀²))` bound under
`1 ≤ M`, `1 ≤ A₀`, `1 ≤ B₀`, and `2 ≤ T` are proved under standard Lean axioms, for both
realized customer profit (`choiceProfit`) and expected assortment revenue (`assortmentRevenue`).

## Main declarations

- `Papers.arxiv_2407_05564.integral_sum_choiceProfit_eq_assortmentRevenue`: equality of
  expected realized profit and expected assortment revenue for Algorithm 3.
- `Papers.arxiv_2407_05564.thm_constant_regret_nonneg`: nonnegativity of cumulative regret
  relative to the fluid benchmark `T * fluidRevenue model xF`.
- `Papers.arxiv_2407_05564.thm_constant_regret`: repaired uniform logarithmic regret bound for
  realized profit `choiceProfit`.
- `Papers.arxiv_2407_05564.thm_constant_regret_assortmentRevenue`: repaired uniform logarithmic
  regret bound for assortment revenue `assortmentRevenue`.
- `Papers.arxiv_2407_05564.thm_constant_regret_of_one_le`,
  `Papers.arxiv_2407_05564.thm_constant_regret_assortmentRevenue_of_one_le`: normalized regret
  bounds under `1 ≤ M`, `1 ≤ A₀`, `1 ≤ B₀`, and `2 ≤ T`.

## Source correspondence

- Regret theorem and Section 4.3 proof completion: `arxiv.tex`
  (`\label{thm:constant-regret}`,
  `\label{eq:proof-complete-1}`–`\label{eq:proof-complete-7}`).

## Formalization notes

See `Papers/arxiv_2407_05564/README.md` (Formalization Notes) and
`Papers/arxiv_2407_05564/RegretCounterexamples.lean` for the un-repaired statement discrepancies
(`A₀ = 0`, `T = 1`, `B₀ < 1`, omitted `r_i`/`χ₀` prose parameters, and intermediate proof-exponent
typos) and their standard-Lean-axiom counterexamples.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Preorder MeasureTheory ProbabilityTheory

section SingleEpochLowerBound

private lemma error5_quad_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) {k : ℕ}
    (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF) {η_h : ℝ}
    (_hηh_nn : 0 ≤ η_h)
    (hηh_le : η_h ≤ 2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    let E : Set (EpochTraj N) := {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
    ∫ ω in E, η_h * ((∑ j : Fin M,
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) +
      (martS model K T C₀ τ₀ k ω) ^ 2) ∂P ≤
      24 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 / (((τ₀ - k : ℕ) : ℝ) * min (ρ₀ ^ 2) (χ₀ ^ 2)) +
      3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 7 /
          ((((τ₀ - k : ℕ) : ℝ) ^ 2) * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  set P := resolveMeasure model K T C₀ τ₀
  set u : ℝ := ((τ₀ - k : ℕ) : ℝ)
  set E : Set (EpochTraj N) := {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
  have hA₀_nn := hA.A₀_nonneg
  have hB₀_nn := hA.B₀_pos.le
  have hρ₀_pos := hA.ρ₀_pos
  have hχ₀_pos := hA.χ₀_pos
  have hBcut := two_le_Bcut A₀ γmin
  have hk_lt : k < τ₀ := by omega
  have hu_ge1 : (1 : ℝ) ≤ u := by dsimp only [u]; exact_mod_cast (by omega : 1 ≤ τ₀ - k)
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu_ge1
  have hE_meas : MeasurableSet E :=
    Filtration.piLE.le k _ (preGood_measurableSet model K T C₀ τ₀ A₀ B₀ ρ₀ k)
  have hS_mart := martS_martingale_and_sq_le model K T C₀ τ₀ hB₀_nn hA.v_le_B₀
  have hG_mart := fun j : Fin M ↦
    martGamma_martingale_and_sq_le model K T C₀ τ₀ hA₀_nn hB₀_nn hA.A_le_A₀ hA.v_le_B₀ j
  have hD_mom := fun j : Fin M ↦
    driftGamma_integrable_and_moments model K T C₀ τ₀ hA₀_nn hB₀_nn hA.A_le_A₀ hA.v_le_B₀ j
  have hG_sq_int : ∀ j : Fin M, Integrable (fun ω ↦
      (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
        driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) P := fun j ↦ by
    have hsum_sq : Integrable (fun ω ↦
        2 * (martGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 +
          2 * (driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) P :=
      (((hG_mart j).2.2.1 k).const_mul 2).add (((hD_mom j).2.1 k).const_mul 2)
    have hmeas : AEStronglyMeasurable (fun ω ↦
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) P :=
      ((((hG_mart j).1.integrable k).add ((hD_mom j).1 k)).aestronglyMeasurable).pow 2
    refine hsum_sq.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (martGamma model K T C₀ τ₀ A₀ B₀ k j ω -
      driftGamma model K T C₀ τ₀ A₀ B₀ k j ω)]
  have htot_int : Integrable (fun ω ↦ (∑ j : Fin M,
      (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
        driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) + (martS model K T C₀ τ₀ k ω) ^ 2) P :=
    (integrable_finsetSum _ fun j _ ↦ hG_sq_int j).add (hS_mart.2.2.1 k)
  rw [integral_const_mul]
  have hset_le : ∫ ω in E, ((∑ j : Fin M,
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) + (martS model K T C₀ τ₀ k ω) ^ 2) ∂P ≤
      ∫ ω, ((∑ j : Fin M,
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) + (martS model K T C₀ τ₀ k ω) ^ 2) ∂P :=
    setIntegral_le_integral htot_int (Filter.Eventually.of_forall fun ω ↦ by positivity)
  have hsplit : ∫ ω, ((∑ j : Fin M,
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) + (martS model K T C₀ τ₀ k ω) ^ 2) ∂P =
      (∑ j : Fin M, ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P) +
        ∫ ω, (martS model K T C₀ τ₀ k ω) ^ 2 ∂P := by
    rw [integral_add (integrable_finsetSum _ fun j _ ↦ hG_sq_int j) (hS_mart.2.2.1 k),
      integral_finsetSum _ fun j _ ↦ hG_sq_int j]
  have hBK_nn : 0 ≤ B₀ * (K : ℝ) := mul_nonneg hB₀_nn (Nat.cast_nonneg K)
  have hBK1 : 1 ≤ 1 + B₀ * (K : ℝ) := by linarith only [hBK_nn]
  have hterm_j : ∀ j : Fin M,
      ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P ≤
        8 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u +
          1600 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2 := by
    intro j
    have hpt : Integrable (fun ω ↦
        2 * (martGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 +
          2 * (driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) P :=
      (((hG_mart j).2.2.1 k).const_mul 2).add (((hD_mom j).2.1 k).const_mul 2)
    have hle_int := integral_mono (hG_sq_int j) hpt fun ω ↦ by
      nlinarith [sq_nonneg (martGamma model K T C₀ τ₀ A₀ B₀ k j ω -
        driftGamma model K T C₀ τ₀ A₀ B₀ k j ω)]
    rw [integral_add (((hG_mart j).2.2.1 k).const_mul 2) (((hD_mom j).2.1 k).const_mul 2),
      integral_const_mul, integral_const_mul] at hle_int
    have hG2 : ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P ≤
        4 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u := by
      refine ((hG_mart j).2.2.2 hk_lt).trans (div_le_div_of_nonneg_right ?_ hu_pos.le)
      have h1 : 2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2 =
          2 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 2 * (B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ))) := by
        ring
      have h2 : B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) ≤ 2 * (1 + B₀ * (K : ℝ)) ^ 2 := by
        nlinarith only [hBK_nn]
      rw [h1]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
    have hD2 : ∫ ω, (driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P ≤
        800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2 :=
      (hD_mom j).2.2.2 hk_lt
    change ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
        driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P ≤ _
    change _ ≤ 2 * ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P +
        2 * ∫ ω, (driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P at hle_int
    calc ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P
        ≤ 2 * ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P +
            2 * ∫ ω, (driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P := hle_int
      _ ≤ 2 * (4 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u) +
            2 * (800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hG2 zero_le_two)
            (mul_le_mul_of_nonneg_left hD2 zero_le_two)
      _ = 8 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u +
            1600 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2 := by ring
  have hS2 : ∫ ω, (martS model K T C₀ τ₀ k ω) ^ 2 ∂P ≤
      4 * (1 + B₀ * (K : ℝ)) ^ 4 / u := by
    have h1 : ∫ ω, (martS model K T C₀ τ₀ k ω) ^ 2 ∂P ≤ 4 * (1 + B₀ * (K : ℝ)) ^ 2 / u := by
      refine (hS_mart.2.2.2 hk_lt).trans (div_le_div_of_nonneg_right ?_ hu_pos.le)
      nlinarith only [hBK_nn]
    have hpow : (1 + B₀ * (K : ℝ)) ^ 2 ≤ (1 + B₀ * (K : ℝ)) ^ 4 :=
      pow_le_pow_right₀ hBK1 (by decide)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith only [hpow]) hu_pos.le)
  have htot_bd : ∫ ω in E, ((∑ j : Fin M,
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) + (martS model K T C₀ τ₀ k ω) ^ 2) ∂P ≤
      12 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u +
        1600 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2 := by
    have hsum_j : ∑ j : Fin M, ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P ≤
        (M : ℝ) * (8 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) / u +
          (M : ℝ) * (1600 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6) / u ^ 2 := by
      calc ∑ j : Fin M, ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
              driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 ∂P
          ≤ ∑ _j : Fin M, (8 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u +
              1600 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hterm_j j
        _ = (M : ℝ) * (8 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) / u +
              (M : ℝ) * (1600 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6) / u ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hA_sq : A₀ ^ 2 ≤ (1 + A₀) ^ 2 := by nlinarith only [hA₀_nn]
    have h1_A : (1 : ℝ) ≤ (1 + A₀) ^ 2 := by nlinarith only [hA₀_nn]
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hpart1 : (M : ℝ) * (8 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) / u +
          4 * (1 + B₀ * (K : ℝ)) ^ 4 / u ≤
        12 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hu_pos.le
      have hcoef : (M : ℝ) * 8 * A₀ ^ 2 + 4 ≤ 12 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 := by
        have h1 : (M : ℝ) * 8 * A₀ ^ 2 ≤ (M : ℝ) * 8 * (1 + A₀) ^ 2 :=
          mul_le_mul_of_nonneg_left hA_sq (by positivity)
        have h2 : (4 : ℝ) ≤ 12 * (1 + A₀) ^ 2 := by linarith only [h1_A]
        have h3 : (M : ℝ) * 8 * (1 + A₀) ^ 2 ≤ (M : ℝ) * 12 * (1 + A₀) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hM_nn]) (by positivity)
        calc (M : ℝ) * 8 * A₀ ^ 2 + 4
            ≤ (M : ℝ) * 8 * (1 + A₀) ^ 2 + 12 * (1 + A₀) ^ 2 := add_le_add h1 h2
          _ ≤ (M : ℝ) * 12 * (1 + A₀) ^ 2 + 12 * (1 + A₀) ^ 2 := add_le_add h3 le_rfl
          _ = 12 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 := by ring
      have hrew1 : (M : ℝ) * (8 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) +
            4 * (1 + B₀ * (K : ℝ)) ^ 4 =
          ((M : ℝ) * 8 * A₀ ^ 2 + 4) * (1 + B₀ * (K : ℝ)) ^ 4 := by ring
      have hrew2 : 12 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 =
          (12 * ((M : ℝ) + 1) * (1 + A₀) ^ 2) * (1 + B₀ * (K : ℝ)) ^ 4 := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hpart2 : (M : ℝ) * (1600 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6) / u ^ 2 ≤
        1600 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hcoef : (M : ℝ) * 1600 * A₀ ^ 2 ≤ 1600 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 := by
        have h1 : (M : ℝ) * 1600 * A₀ ^ 2 ≤ (M : ℝ) * 1600 * (1 + A₀) ^ 2 :=
          mul_le_mul_of_nonneg_left hA_sq (by positivity)
        have h2 : (0 : ℝ) ≤ 1600 * (1 + A₀) ^ 2 := by positivity
        linarith only [h1, h2]
      have hrew1 : (M : ℝ) * (1600 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6) =
          ((M : ℝ) * 1600 * A₀ ^ 2) * (1 + B₀ * (K : ℝ)) ^ 6 := by ring
      have hrew2 : 1600 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 =
          (1600 * ((M : ℝ) + 1) * (1 + A₀) ^ 2) * (1 + B₀ * (K : ℝ)) ^ 6 := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hadd_le : ((M : ℝ) * (8 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) / u +
          (M : ℝ) * (1600 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6) / u ^ 2) +
        4 * (1 + B₀ * (K : ℝ)) ^ 4 / u ≤
      12 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u +
        1600 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2 := by
      linarith only [hpart1, hpart2]
    exact hset_le.trans ((hsplit.le.trans (add_le_add hsum_j hS2)).trans hadd_le)
  have hmul_η : η_h * ∫ ω in E, ((∑ j : Fin M,
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) + (martS model K T C₀ τ₀ k ω) ^ 2) ∂P ≤
      (2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) *
        (12 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u) +
      (2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) *
        (1600 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2) := by
    have h1 := mul_le_mul hηh_le htot_bd (setIntegral_nonneg hE_meas fun _ _ ↦ by positivity)
      (by positivity)
    exact h1.trans_eq (mul_add _ _ _)
  have hB2_le : B₀ ^ 2 ≤ (1 + B₀) ^ 2 := by nlinarith only [hB₀_nn]
  have hχ_min : 1 / χ₀ ^ 2 ≤ 1 / min (ρ₀ ^ 2) (χ₀ ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one
      (lt_min (sq_pos_of_pos hρ₀_pos) (sq_pos_of_pos hχ₀_pos)) (min_le_right _ _)
  have hterm1 : (2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) *
        (12 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u) ≤
      24 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 / (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
    have hnum : 24 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * B₀ ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 ≤
        24 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2_le (by positivity)) (by positivity)
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hnum hu_pos.le) hχ_min
      (by positivity) (by positivity)
    have hrew1 : (2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) *
          (12 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / u) =
        (24 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * B₀ ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / u) * (1 / χ₀ ^ 2) := by ring
    have hrew2 : (24 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / u) * (1 / min (ρ₀ ^ 2) (χ₀ ^ 2)) =
        24 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by ring
    exact hrew1.le.trans (hmul.trans_eq hrew2)
  have hterm2 : (2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) *
        (1600 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2) ≤
      3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 7 / (u ^ 2 * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by
    have hnum : 3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * B₀ ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 7 ≤
        3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 7 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2_le (by positivity)) (by positivity)
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hnum (sq_nonneg u)) hχ_min
      (by positivity) (by positivity)
    have hrew1 : (2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) *
          (1600 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / u ^ 2) =
        (3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * B₀ ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 7 / u ^ 2) * (1 / χ₀ ^ 2) := by ring
    have hrew2 : (3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 7 / u ^ 2) * (1 / min (ρ₀ ^ 2) (χ₀ ^ 2)) =
        3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 7 / (u ^ 2 * min (ρ₀ ^ 2) (χ₀ ^ 2)) := by ring
    exact hrew1.le.trans (hmul.trans_eq hrew2)
  exact hmul_η.trans (add_le_add hterm1 hterm2)

private lemma single_epoch_preGood_stepFit_lower_bound {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) {k : ℕ}
    (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF)
    (hku : (1 + B₀ * (K : ℝ)) ^ 2 ≤ ((resolveNumEpochs model T xF - k : ℕ) : ℝ)) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    let u : ℝ := ((τ₀ - k : ℕ) : ℝ)
    psiOptVal model K γ₀ (mnlDenom model xF) -
        240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / (ρ₀ ^ 2 * u ^ 2) -
        4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / (u * min (ρ₀ ^ 2) (χ₀ ^ 2)) ≤
      ∫ ω, ({ω' : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω' ∧
        StepFit K T τ₀ A₀ γmin k ω'}.indicator
          (fun ω' ↦ epochProfit model (ω' (k + 1)).purchases)) ω ∂P := by
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  set P := resolveMeasure model K T C₀ τ₀
  set u : ℝ := ((τ₀ - k : ℕ) : ℝ)
  set E : Set (EpochTraj N) := {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
  set Fset : Set (EpochTraj N) := {ω | StepFit K T τ₀ A₀ γmin k ω}
  have hA₀_nn := hA.A₀_nonneg
  have hB₀_nn := hA.B₀_pos.le
  have hρ₀_pos := hA.ρ₀_pos
  have hχ₀_pos := hA.χ₀_pos
  have hBcut := two_le_Bcut A₀ γmin
  have hk_lt : k < τ₀ := by omega
  have hu_pos : (0 : ℝ) < u := by dsimp only [u]; exact_mod_cast (by omega : 0 < τ₀ - k)
  have hE_meas : MeasurableSet E :=
    Filtration.piLE.le k _ (preGood_measurableSet model K T C₀ τ₀ A₀ B₀ ρ₀ k)
  have hF_meas : MeasurableSet Fset := stepFit_measurableSet K T τ₀ A₀ γmin k
  have hInt_ep : Integrable (fun ω ↦ epochProfit model (ω (k + 1)).purchases) P :=
    (epochProfit_integrable_and_condExp model K T C₀ hk_lt hB₀_nn hA.v_le_B₀).1
  have hsplit_eq : ∫ ω, ((E ∩ Fset).indicator (fun ω' ↦ epochProfit model (ω' (k + 1)).purchases))
        ω ∂P =
      (∫ ω in E, epochProfit model (ω (k + 1)).purchases ∂P) -
        ∫ ω in E ∩ Fsetᶜ, epochProfit model (ω (k + 1)).purchases ∂P := by
    rw [integral_indicator (hE_meas.inter hF_meas),
      show E ∩ Fset = E \ (E ∩ Fsetᶜ) by
        ext ω; by_cases hE : ω ∈ E <;> by_cases hF : ω ∈ Fset <;> simp [hE, hF]]
    exact setIntegral_sdiff (hE_meas.inter hF_meas.compl) hInt_ep.integrableOn
      Set.inter_subset_left
  have hcond_eq := setIntegral_preGood_epochProfit_eq_psiOptVal model hA T hk
  have hErr1 := error1_stepFit_le model hA T hk
  obtain ⟨η_γ, η_s, η_h, hηγ_nn, hηs_nn, hηh_nn, hηh_le, hηγ_norm, hηs_le, hstab⟩ :=
    psiOptVal_stability_lower_bound hA
  have hS_mart := martS_martingale_and_sq_le model K T C₀ τ₀ hB₀_nn hA.v_le_B₀
  have hG_mart := fun j : Fin M ↦
    martGamma_martingale_and_sq_le model K T C₀ τ₀ hA₀_nn hB₀_nn hA.A_le_A₀ hA.v_le_B₀ j
  have hD_mom := fun j : Fin M ↦
    driftGamma_integrable_and_moments model K T C₀ τ₀ hA₀_nn hB₀_nn hA.A_le_A₀ hA.v_le_B₀ j
  have h1_int : Integrable (fun _ : EpochTraj N ↦ psiOptVal model K γ₀ (mnlDenom model xF)) P :=
    integrable_const _
  have h2_int : Integrable (fun ω ↦ ∑ j : Fin M, η_γ j *
      (martGamma model K T C₀ τ₀ A₀ B₀ k j ω + driftGamma model K T C₀ τ₀ A₀ B₀ k j ω)) P :=
    integrable_finsetSum _ fun j _ ↦
      (((hG_mart j).1.integrable k).add ((hD_mom j).1 k)).const_mul (η_γ j)
  have h3_int : Integrable (fun ω ↦ η_s * martS model K T C₀ τ₀ k ω) P :=
    (hS_mart.1.integrable k).const_mul η_s
  have h4_int : Integrable (fun ω ↦ η_h * ((∑ j : Fin M,
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) +
      (martS model K T C₀ τ₀ k ω) ^ 2)) P := by
    refine Integrable.const_mul (Integrable.add ?_ (hS_mart.2.2.1 k)) η_h
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have hsum_sq : Integrable (fun ω ↦
        2 * (martGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2 +
          2 * (driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) P :=
      (((hG_mart j).2.2.1 k).const_mul 2).add (((hD_mom j).2.1 k).const_mul 2)
    have hmeas : AEStronglyMeasurable (fun ω ↦
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) P :=
      ((((hG_mart j).1.integrable k).add ((hD_mom j).1 k)).aestronglyMeasurable).pow 2
    refine hsum_sq.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (martGamma model K T C₀ τ₀ A₀ B₀ k j ω -
      driftGamma model K T C₀ τ₀ A₀ B₀ k j ω)]
  let gTerm : EpochTraj N → ℝ := fun ω ↦
    psiOptVal model K γ₀ (mnlDenom model xF) -
      (∑ j : Fin M, η_γ j *
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω + driftGamma model K T C₀ τ₀ A₀ B₀ k j ω)) -
      η_s * martS model K T C₀ τ₀ k ω -
      η_h * ((∑ j : Fin M,
          (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
            driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) +
        (martS model K T C₀ τ₀ k ω) ^ 2)
  have hgTerm_int : Integrable gTerm P := ((h1_int.sub h2_int).sub h3_int).sub h4_int
  have hE_psi_intOn : IntegrableOn
      (fun ω ↦ psiOptVal model K (epochGamma model T C₀ k ω) (epochS T τ₀ k ω)) E P := by
    have heq_on : Set.EqOn
        (fun ω ↦ psiOptVal model K (epochGamma model T C₀ k ω) (epochS T τ₀ k ω))
        (fun ω ↦ psiObj model (epochX model K T C₀ τ₀ k ω)) E := fun ω hωE ↦ by
      have hact := (preGood_implies_activePrefix_and_tracking model hA T hk hωE).1 k le_rfl
      have hpsi := hact.isPsiOptimal
      have heq_g : epochGammaHist model T C₀ k (frestrictLe k ω) = epochGamma model T C₀ k ω := by
        ext j; exact (epochGamma_def model T C₀ k ω j).symm
      rw [heq_g, ← epochS_def, ← epochX_def] at hpsi
      exact (isPsiOptimal_eq_psiOptVal model hpsi).symm
    have hpsi_int : Integrable (fun ω ↦ psiObj model (epochX model K T C₀ τ₀ k ω)) P := by
      obtain ⟨_, hcond⟩ := epochProfit_integrable_and_condExp model K T C₀ hk_lt
        hB₀_nn hA.v_le_B₀
      exact integrable_condExp.congr hcond
    exact hpsi_int.integrableOn.congr_fun_ae (ae_restrict_of_forall_mem hE_meas fun ω hω ↦
      (heq_on hω).symm)
  have hpsi_ge_gTerm : ∫ ω in E, gTerm ω ∂P ≤
      ∫ ω in E, psiOptVal model K (epochGamma model T C₀ k ω) (epochS T τ₀ k ω) ∂P := by
    refine setIntegral_mono_on hgTerm_int.integrableOn hE_psi_intOn hE_meas fun ω hωE ↦ ?_
    obtain ⟨_, _, htS_le, htG_le, htS_tube, htG_tube, _⟩ :=
      preGood_implies_activePrefix_and_tracking model hA T hk hωE
    have hst := hstab (epochGamma model T C₀ k ω)
      (fun j ↦ tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ k j ω) (epochS T τ₀ k ω)
      (tildeS model K T C₀ τ₀ xF k ω) (htG_le k le_rfl) (htS_le k le_rfl)
      (fun j ↦ (htG_tube k le_rfl j).trans (by linarith only [hρ₀_pos]))
      ((htS_tube k le_rfl).trans (by linarith only [hρ₀_pos]))
    have hs_diff : mnlDenom model xF - tildeS model K T C₀ τ₀ xF k ω =
        martS model K T C₀ τ₀ k ω := by rw [tildeS_def]; ring
    have hg_diff : ∀ j : Fin M, γ₀ j - tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ k j ω =
        martGamma model K T C₀ τ₀ A₀ B₀ k j ω + driftGamma model K T C₀ τ₀ A₀ B₀ k j ω :=
      fun j ↦ by rw [tildeGamma_def]; ring
    simpa only [gTerm, hs_diff, hg_diff] using hst.2.trans hst.1
  have hgTerm_eq : ∫ ω in E, gTerm ω ∂P =
      (∫ _ in E, psiOptVal model K γ₀ (mnlDenom model xF) ∂P) -
        (∫ ω in E, ∑ j : Fin M, η_γ j *
          (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
            driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ∂P) -
        (∫ ω in E, η_s * martS model K T C₀ τ₀ k ω ∂P) -
        (∫ ω in E, η_h * ((∑ j : Fin M,
            (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
              driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) +
          (martS model K T C₀ τ₀ k ω) ^ 2) ∂P) := by
    let f1 : EpochTraj N → ℝ := fun _ ↦ psiOptVal model K γ₀ (mnlDenom model xF)
    let f2 : EpochTraj N → ℝ := fun ω ↦ ∑ j : Fin M, η_γ j *
      (martGamma model K T C₀ τ₀ A₀ B₀ k j ω + driftGamma model K T C₀ τ₀ A₀ B₀ k j ω)
    let f3 : EpochTraj N → ℝ := fun ω ↦ η_s * martS model K T C₀ τ₀ k ω
    let f4 : EpochTraj N → ℝ := fun ω ↦ η_h * ((∑ j : Fin M,
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) +
      (martS model K T C₀ τ₀ k ω) ^ 2)
    have h1 : IntegrableOn f1 E P := h1_int.integrableOn
    have h2 : IntegrableOn f2 E P := h2_int.integrableOn
    have h3 : IntegrableOn f3 E P := h3_int.integrableOn
    have h4 : IntegrableOn f4 E P := h4_int.integrableOn
    have h12 : IntegrableOn (fun ω ↦ f1 ω - f2 ω) E P := h1.sub h2
    have h123 : IntegrableOn (fun ω ↦ (f1 ω - f2 ω) - f3 ω) E P := h12.sub h3
    have e1 : (∫ ω in E, ((f1 ω - f2 ω) - f3 ω) - f4 ω ∂P) =
        (∫ ω in E, (f1 ω - f2 ω) - f3 ω ∂P) - ∫ ω in E, f4 ω ∂P := integral_sub h123 h4
    have e2 : (∫ ω in E, (f1 ω - f2 ω) - f3 ω ∂P) =
        (∫ ω in E, f1 ω - f2 ω ∂P) - ∫ ω in E, f3 ω ∂P := integral_sub h12 h3
    have e3 : (∫ ω in E, f1 ω - f2 ω ∂P) =
        (∫ ω in E, f1 ω ∂P) - ∫ ω in E, f2 ω ∂P := integral_sub h1 h2
    calc ∫ ω in E, gTerm ω ∂P
        = ∫ ω in E, ((f1 ω - f2 ω) - f3 ω) - f4 ω ∂P := rfl
      _ = (∫ ω in E, (f1 ω - f2 ω) - f3 ω ∂P) - ∫ ω in E, f4 ω ∂P := e1
      _ = ((∫ ω in E, f1 ω ∂P) - ∫ ω in E, f2 ω ∂P) - (∫ ω in E, f3 ω ∂P) -
            ∫ ω in E, f4 ω ∂P := by rw [e2, e3]
      _ = (∫ _ in E, psiOptVal model K γ₀ (mnlDenom model xF) ∂P) -
            (∫ ω in E, ∑ j : Fin M, η_γ j *
              (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
                driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ∂P) -
            (∫ ω in E, η_s * martS model K T C₀ τ₀ k ω ∂P) -
            (∫ ω in E, η_h * ((∑ j : Fin M,
                (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
                  driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) +
              (martS model K T C₀ τ₀ k ω) ^ 2) ∂P) := rfl
  have h2_split : ∫ ω in E, ∑ j : Fin M, η_γ j *
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ∂P =
      (∫ ω in E, ∑ j : Fin M, η_γ j * martGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P) +
        (∫ ω in E, ∑ j : Fin M, η_γ j * driftGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P) := by
    have hpt : (fun ω ↦ ∑ j : Fin M, η_γ j *
          (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
            driftGamma model K T C₀ τ₀ A₀ B₀ k j ω)) =
        (fun ω ↦ (∑ j : Fin M, η_γ j * martGamma model K T C₀ τ₀ A₀ B₀ k j ω) +
          (∑ j : Fin M, η_γ j * driftGamma model K T C₀ τ₀ A₀ B₀ k j ω)) := by
      ext ω; simp only [mul_add, Finset.sum_add_distrib]
    have ha_int : IntegrableOn (fun ω ↦ ∑ j : Fin M, η_γ j *
        martGamma model K T C₀ τ₀ A₀ B₀ k j ω) E P :=
      (integrable_finsetSum _ fun j _ ↦ ((hG_mart j).1.integrable k).const_mul (η_γ j)).integrableOn
    have hb_int : IntegrableOn (fun ω ↦ ∑ j : Fin M, η_γ j *
        driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) E P :=
      (integrable_finsetSum _ fun j _ ↦ ((hD_mom j).1 k).const_mul (η_γ j)).integrableOn
    rw [hpt, integral_add ha_int hb_int]
  have hE_prob_add : P.real E + P.real Eᶜ = 1 := by
    have h1 := measureReal_add_measureReal_compl (μ := P) hE_meas
    simpa [P, Measure.real_def, measure_univ, ENNReal.toReal_one] using h1
  have hTerm2_eq : ∫ _ in E, psiOptVal model K γ₀ (mnlDenom model xF) ∂P =
      psiOptVal model K γ₀ (mnlDenom model xF) -
        psiOptVal model K γ₀ (mnlDenom model xF) * P.real Eᶜ := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, eq_sub_of_add_eq hE_prob_add]
    ring
  have hPsi0_le : psiOptVal model K γ₀ (mnlDenom model xF) ≤ 1 + B₀ * (K : ℝ) := by
    rw [hA.xF_opt.psiOptVal_eq model, ← isFluidOptimal_eq_fluidOptVal model hA.xF_opt]
    obtain ⟨_, hfr1, hden_le⟩ :=
      fluidRevenue_le_one_and_mnlDenom_le hB₀_nn hA.v_le_B₀ hA.xF_opt
    have hfl := ((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1
    have hden_pos := mnlDenom_pos model fun i ↦ (((fluidFeasible_iff model K γ₀ xF).mp hfl).1 i).1
    exact (mul_le_of_le_one_right hden_pos.le hfr1).trans hden_le
  obtain ⟨hN1, _, _, _, _⟩ := assumptions_one_le_NK hA
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hA1_ge1 : (1 : ℝ) ≤ 1 + A₀ := by linarith only [hA₀_nn]
  have hB1_ge1 : (1 : ℝ) ≤ 1 + B₀ := by linarith only [hB₀_nn]
  have hBK_nn : 0 ≤ B₀ * (K : ℝ) := mul_nonneg hB₀_nn (Nat.cast_nonneg K)
  have hBK1_ge1 : (1 : ℝ) ≤ 1 + B₀ * (K : ℝ) := by linarith only [hBK_nn]
  have hku1 : 1 + B₀ * (K : ℝ) ≤ ((τ₀ - k : ℕ) : ℝ) :=
    (le_self_pow₀ hBK1_ge1 (by decide)).trans hku
  have hErr2 : psiOptVal model K γ₀ (mnlDenom model xF) * P.real Eᶜ ≤
      544 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / (u * ρ₀ ^ 2) :=
    (mul_le_mul hPsi0_le (preGood_failure_prob_le_of_le model hA T hk hku1)
      measureReal_nonneg (by positivity)).trans_eq (by ring)
  have hErr3 := error3_martS_le model hA T hk hηs_nn hηs_le
  have hErr4a := error4a_martGamma_le model hA T hk hηγ_nn hηγ_norm
  have hErr4b := error4b_driftGamma_le model hA T hk hηγ_nn hηγ_norm
  have hErr5 := error5_quad_le model hA T hk hηh_nn hηh_le
  have hmin_le_ρ : min (ρ₀ ^ 2) (χ₀ ^ 2) ≤ ρ₀ ^ 2 := min_le_left _ _
  have hmin_pos : 0 < min (ρ₀ ^ 2) (χ₀ ^ 2) :=
    lt_min (sq_pos_of_pos hρ₀_pos) (sq_pos_of_pos hχ₀_pos)
  set D : ℝ := u * min (ρ₀ ^ 2) (χ₀ ^ 2)
  have hD_pos : 0 < D := mul_pos hu_pos hmin_pos
  have hErr2' : psiOptVal model K γ₀ (mnlDenom model xF) * P.real Eᶜ ≤
      544 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 / D := by
    refine hErr2.trans ((div_le_div_of_nonneg_right ?_ (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hD_pos (mul_le_mul_of_nonneg_left hmin_le_ρ
        hu_pos.le)))
    have h1 : (1 : ℝ) ≤ (N : ℝ) * (1 + B₀) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hN_ge1 (one_le_pow₀ hB1_ge1)
    have hnn : 0 ≤ 544 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 := by positivity
    calc 544 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5
        ≤ (544 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5) *
            ((N : ℝ) * (1 + B₀) ^ 2) := le_mul_of_one_le_right hnn h1
      _ = 544 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 5 := by ring
  have hErr3' : ∫ ω in E, η_s * martS model K T C₀ τ₀ k ω ∂P ≤
      66 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 / D := by
    refine hErr3.trans (div_le_div_of_nonneg_right ?_ hD_pos.le)
    have h1 : (1 : ℝ) ≤ (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hA1_ge1 (one_le_pow₀ hBK1_ge1)
    have hnn : 0 ≤ 66 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 3 := by positivity
    calc 66 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) * (1 + B₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 3
        ≤ (66 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) * (1 + B₀) ^ 2 *
              (1 + B₀ * (K : ℝ)) ^ 3) *
            ((1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 2) := le_mul_of_one_le_right hnn h1
      _ = 66 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 5 := by ring
  have hErr4b' : ∫ ω in E, ∑ j : Fin M, η_γ j * driftGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P ≤
      12 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 / D := by
    refine hErr4b.trans (div_le_div_of_nonneg_right ?_ hD_pos.le)
    have hnn : 0 ≤ 12 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 4 := by positivity
    exact (le_mul_of_one_le_right hnn hBK1_ge1).trans_eq (by ring)
  have hErr5' : ∫ ω in E, η_h * ((∑ j : Fin M,
        (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) +
      (martS model K T C₀ τ₀ k ω) ^ 2) ∂P ≤
      3224 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 / D := by
    have h2nd : 3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 7 / (u ^ 2 * min (ρ₀ ^ 2) (χ₀ ^ 2)) ≤
        3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / D := by
      have hnum : 3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 7 ≤
          3200 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            ((1 + B₀ * (K : ℝ)) ^ 5 * u) := by
        have h1 : (1 + B₀ * (K : ℝ)) ^ 7 ≤ (1 + B₀ * (K : ℝ)) ^ 5 * u := by
          have hpow : (1 + B₀ * (K : ℝ)) ^ 7 =
              (1 + B₀ * (K : ℝ)) ^ 5 * (1 + B₀ * (K : ℝ)) ^ 2 := by ring
          rw [hpow]
          exact mul_le_mul_of_nonneg_left hku (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hdiv := div_le_div_of_nonneg_right hnum (by positivity :
        0 ≤ u ^ 2 * min (ρ₀ ^ 2) (χ₀ ^ 2))
      refine hdiv.trans_eq ?_
      dsimp only [D]
      field_simp [hu_pos.ne']
    exact (hErr5.trans (add_le_add le_rfl h2nd)).trans_eq (by ring)
  have htot_sum :
      psiOptVal model K γ₀ (mnlDenom model xF) * P.real Eᶜ +
        (∫ ω in E, ∑ j : Fin M, η_γ j * martGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P) +
        (∫ ω in E, ∑ j : Fin M, η_γ j * driftGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P) +
        (∫ ω in E, η_s * martS model K T C₀ τ₀ k ω ∂P) +
        (∫ ω in E, η_h * ((∑ j : Fin M,
            (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
              driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) +
          (martS model K T C₀ τ₀ k ω) ^ 2) ∂P) ≤
      4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 / D := by
    have hadd := add_le_add (add_le_add (add_le_add (add_le_add hErr2' hErr4a) hErr4b') hErr3')
      hErr5'
    have hle4000 : 3912 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / D ≤
        4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / D := by
      refine div_le_div_of_nonneg_right ?_ hD_pos.le
      have hnn : 0 ≤ ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 := by positivity
      linarith only [hnn]
    exact (hadd.trans_eq (by ring)).trans hle4000
  have hE_ep_ge :
      psiOptVal model K γ₀ (mnlDenom model xF) -
        4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / D ≤
      ∫ ω in E, epochProfit model (ω (k + 1)).purchases ∂P := by
    calc psiOptVal model K γ₀ (mnlDenom model xF) -
          4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 5 / D
        ≤ psiOptVal model K γ₀ (mnlDenom model xF) -
            (psiOptVal model K γ₀ (mnlDenom model xF) * P.real Eᶜ +
              (∫ ω in E, ∑ j : Fin M, η_γ j * martGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P) +
              (∫ ω in E, ∑ j : Fin M, η_γ j * driftGamma model K T C₀ τ₀ A₀ B₀ k j ω ∂P) +
              (∫ ω in E, η_s * martS model K T C₀ τ₀ k ω ∂P) +
              (∫ ω in E, η_h * ((∑ j : Fin M,
                  (martGamma model K T C₀ τ₀ A₀ B₀ k j ω +
                    driftGamma model K T C₀ τ₀ A₀ B₀ k j ω) ^ 2) +
                (martS model K T C₀ τ₀ k ω) ^ 2) ∂P)) := sub_le_sub_left htot_sum _
      _ = ∫ ω in E, gTerm ω ∂P := by rw [hgTerm_eq, h2_split, hTerm2_eq]; ring
      _ ≤ ∫ ω in E, psiOptVal model K (epochGamma model T C₀ k ω) (epochS T τ₀ k ω) ∂P :=
          hpsi_ge_gTerm
      _ = ∫ ω in E, epochProfit model (ω (k + 1)).purchases ∂P := hcond_eq.symm
  have hEF_set :
      {ω' : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω' ∧
        StepFit K T τ₀ A₀ γmin k ω'} = E ∩ Fset := rfl
  rw [hEF_set, hsplit_eq]
  have hsub : psiOptVal model K γ₀ (mnlDenom model xF) -
        4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / D -
        240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / (ρ₀ ^ 2 * u ^ 2) ≤
      (∫ ω in E, epochProfit model (ω (k + 1)).purchases ∂P) -
        (∫ ω in E ∩ Fsetᶜ, epochProfit model (ω (k + 1)).purchases ∂P) :=
    sub_le_sub hE_ep_ge hErr1
  exact (by ring : psiOptVal model K γ₀ (mnlDenom model xF) -
      240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / (ρ₀ ^ 2 * u ^ 2) -
      4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 / D = _).trans_le hsub

end SingleEpochLowerBound

section MainRegretTheorems

private lemma integrable_sum_choiceProfit {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T τ₀ : ℕ) (C₀ : Fin M → ℝ) :
    Integrable (fun ω ↦ ∑ t : Fin T,
      choiceProfit model (resolveChoice model K C₀ T τ₀ t ω))
      (resolveMeasure model K T C₀ τ₀) := by
  have hπ := resolvePolicy_isAdmissible model K C₀ T τ₀
  exact integrable_finsetSum _ fun t _ ↦ hπ.integrable_choiceProfit model t

/-- Expected cumulative realized profit equals expected cumulative assortment revenue under
Algorithm 3. -/
theorem integral_sum_choiceProfit_eq_assortmentRevenue {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T τ₀ : ℕ) (C₀ : Fin M → ℝ) :
    let P := resolveMeasure model K T C₀ τ₀
    ∫ ω, (∑ t : Fin T, choiceProfit model (resolveChoice model K C₀ T τ₀ t ω)) ∂P =
      ∫ ω, (∑ t : Fin T,
        assortmentRevenue model (resolveAssortment model K C₀ T τ₀ t ω)) ∂P := by
  dsimp only
  have hπ := resolvePolicy_isAdmissible model K C₀ T τ₀
  rw [integral_finsetSum _ fun t _ ↦ hπ.integrable_choiceProfit model t,
    integral_finsetSum _ fun t _ ↦ hπ.integrable_assortmentRevenue model t]
  exact Finset.sum_congr rfl fun t _ ↦ integral_choiceProfit_eq_assortmentRevenue model hπ t

/-- Cumulative expected regret of Algorithm 3 relative to the fluid benchmark
`T * fluidRevenue model xF` is always nonnegative. -/
theorem thm_constant_regret_nonneg {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {xF : Fin N → ℝ}
    (hxF : IsFluidOptimal model K γ₀ xF) (T : ℕ) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    0 ≤ (T : ℝ) * fluidRevenue model xF -
      ∫ ω, (∑ t : Fin T, choiceProfit model (resolveChoice model K C₀ T τ₀ t ω)) ∂P := by
  dsimp only
  have hle := integral_sum_choiceProfit_le_fluidRevenue model hxF
    (resolvePolicy_isAdmissible model K (fun j ↦ (T : ℝ) * γ₀ j) T (resolveNumEpochs model T xF))
  linarith

/-- Repaired Theorem 1: cumulative expected regret of Algorithm 3
for realized customer profits `choiceProfit` under Assumptions (A1)–(A3), valid uniformly for all
`M, K, T` and `A₀ ≥ 0, B₀ > 0`. -/
theorem thm_constant_regret {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    (T : ℝ) * fluidRevenue model xF -
        ∫ ω, (∑ t : Fin T, choiceProfit model (resolveChoice model K C₀ T τ₀ t ω)) ∂P ≤
      4250 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  set P := resolveMeasure model K T C₀ τ₀
  have hA₀_nn := hA.A₀_nonneg
  have hB₀_nn := hA.B₀_pos.le
  have hρ₀_pos := hA.ρ₀_pos
  have hχ₀_pos := hA.χ₀_pos
  obtain ⟨hN1, _, _, _, h2_div_ρ⟩ := assumptions_one_le_NK hA
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hM1_ge1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) M]
  have hA1_ge1 : (1 : ℝ) ≤ 1 + A₀ := by linarith only [hA₀_nn]
  have hB1_ge1 : (1 : ℝ) ≤ 1 + B₀ := by linarith only [hB₀_nn]
  have hBK_nn : 0 ≤ B₀ * (K : ℝ) := mul_nonneg hB₀_nn (Nat.cast_nonneg K)
  have hBK1_ge1 : (1 : ℝ) ≤ 1 + B₀ * (K : ℝ) := by linarith only [hBK_nn]
  have hBK2_ge1 : (1 : ℝ) ≤ (1 + B₀ * (K : ℝ)) ^ 2 := one_le_pow₀ hBK1_ge1
  have hlog_ge1 : 1 ≤ 1 + Real.log (max (T : ℝ) 1) := by
    linarith only [Real.log_nonneg (le_max_right (T : ℝ) 1)]
  have hmin_pos : 0 < min (ρ₀ ^ 2) (χ₀ ^ 2) :=
    lt_min (sq_pos_of_pos hρ₀_pos) (sq_pos_of_pos hχ₀_pos)
  have hmin_le_ρ : min (ρ₀ ^ 2) (χ₀ ^ 2) ≤ ρ₀ ^ 2 := min_le_left _ _
  have hfl := ((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1
  have hx0 : ∀ i, 0 ≤ xF i := fun i ↦ (((fluidFeasible_iff model K γ₀ xF).mp hfl).1 i).1
  have hden_pos : 0 < mnlDenom model xF := mnlDenom_pos model hx0
  have hT_lt_tau : (T : ℝ) < ((τ₀ : ℝ) + 1) * mnlDenom model xF := by
    have hfl_lt := Nat.lt_floor_add_one ((T : ℝ) / mnlDenom model xF)
    rw [← resolveNumEpochs_def model T xF] at hfl_lt
    exact (div_lt_iff₀ hden_pos).mp hfl_lt
  set Ktail : ℕ := max (Bcut A₀ γmin) (Nat.ceil ((1 + B₀ * (K : ℝ)) ^ 2))
  have hBcut_le_Ktail : Bcut A₀ γmin ≤ Ktail := le_max_left _ _
  have hceil_le_Ktail : Nat.ceil ((1 + B₀ * (K : ℝ)) ^ 2) ≤ Ktail := le_max_right _ _
  have h2_le_Ktail : 2 ≤ Ktail := le_trans (two_le_Bcut A₀ γmin) hBcut_le_Ktail
  have hfr0 := fluidRevenue_nonneg model hx0
  obtain ⟨_, hfr1, hden_le⟩ :=
    fluidRevenue_le_one_and_mnlDenom_le hB₀_nn hA.v_le_B₀ hA.xF_opt
  have hden_rev_nn : 0 ≤ mnlDenom model xF * fluidRevenue model xF :=
    mul_nonneg hden_pos.le hfr0
  have hden_rev_le : mnlDenom model xF * fluidRevenue model xF ≤ 1 + B₀ * (K : ℝ) :=
    (mul_le_of_le_one_right hden_pos.le hfr1).trans hden_le
  have hhead_tail : ((Ktail : ℝ) + 1) * mnlDenom model xF * fluidRevenue model xF ≤
      7 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2 := by
    have hKtail_le_real : (Ktail : ℝ) + 1 ≤
        ((Bcut A₀ γmin : ℝ) + 1) + ((1 + B₀ * (K : ℝ)) ^ 2 + 1) := by
      have hmax_le : Ktail ≤ Bcut A₀ γmin + Nat.ceil ((1 + B₀ * (K : ℝ)) ^ 2) :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have hmax_r : (Ktail : ℝ) ≤
          (Bcut A₀ γmin : ℝ) + (Nat.ceil ((1 + B₀ * (K : ℝ)) ^ 2) : ℝ) := by
        exact_mod_cast hmax_le
      have hceil_lt : (Nat.ceil ((1 + B₀ * (K : ℝ)) ^ 2) : ℝ) <
          (1 + B₀ * (K : ℝ)) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [hmax_r, hceil_lt]
    have hhead1 : ((Bcut A₀ γmin : ℝ) + 1) * (mnlDenom model xF * fluidRevenue model xF) ≤
        5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2 := by
      have hh : ((Bcut A₀ γmin : ℝ) + 1) * (mnlDenom model xF * fluidRevenue model xF) ≤
          5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 3 / ρ₀ ^ 2 := by
        simpa only [mul_assoc] using head_gap_bound model hA
      refine hh.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ρ₀))
      have hnn : 0 ≤ 5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 3 := by positivity
      calc 5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 3
          ≤ (5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 3) * (1 + B₀ * (K : ℝ)) ^ 2 :=
            le_mul_of_one_le_right hnn hBK2_ge1
        _ = 5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5 := by ring
    have hhead2 : ((1 + B₀ * (K : ℝ)) ^ 2 + 1) * (mnlDenom model xF * fluidRevenue model xF) ≤
        2 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2 := by
      have h2_1 : (1 + B₀ * (K : ℝ)) ^ 2 + 1 ≤ 2 * (1 + B₀ * (K : ℝ)) ^ 2 := by
        linarith only [hBK2_ge1]
      have hp1 : ((1 + B₀ * (K : ℝ)) ^ 2 + 1) * (mnlDenom model xF * fluidRevenue model xF) ≤
          (2 * (1 + B₀ * (K : ℝ)) ^ 2) * (1 + B₀ * (K : ℝ)) :=
        mul_le_mul h2_1 hden_rev_le hden_rev_nn (by positivity)
      have h1_mul : (1 : ℝ) ≤ (1 + A₀) * ((1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2) :=
        one_le_mul_of_one_le_of_one_le hA1_ge1 h2_div_ρ
      have hp2 : 2 * (1 + B₀ * (K : ℝ)) ^ 3 ≤
          (2 * (1 + B₀ * (K : ℝ)) ^ 3) *
            ((1 + A₀) * ((1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2)) :=
        le_mul_of_one_le_right (by positivity) h1_mul
      exact (hp1.trans_eq (by ring)).trans (hp2.trans_eq (by ring))
    calc ((Ktail : ℝ) + 1) * mnlDenom model xF * fluidRevenue model xF
        = ((Ktail : ℝ) + 1) * (mnlDenom model xF * fluidRevenue model xF) := by ring
      _ ≤ (((Bcut A₀ γmin : ℝ) + 1) + ((1 + B₀ * (K : ℝ)) ^ 2 + 1)) *
            (mnlDenom model xF * fluidRevenue model xF) :=
          mul_le_mul_of_nonneg_right hKtail_le_real hden_rev_nn
      _ = ((Bcut A₀ γmin : ℝ) + 1) * (mnlDenom model xF * fluidRevenue model xF) +
            ((1 + B₀ * (K : ℝ)) ^ 2 + 1) * (mnlDenom model xF * fluidRevenue model xF) :=
          add_mul _ _ _
      _ ≤ 5 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2 +
            2 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2 :=
          add_le_add hhead1 hhead2
      _ = 7 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2 := by ring
  have hhead_full : 7 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2 ≤
      7 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
    refine (div_le_div_of_nonneg_right ?_ (sq_nonneg ρ₀)).trans
      (div_le_div_of_nonneg_left (by positivity) hmin_pos hmin_le_ρ)
    have h1 : (1 : ℝ) ≤ ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) * (1 + B₀) ^ 2 *
        (1 + Real.log (max (T : ℝ) 1)) := by
      have hB2 : 1 ≤ (1 + B₀) ^ 2 := one_le_pow₀ hB1_ge1
      have h12 : 1 ≤ ((M : ℝ) + 1) * (N : ℝ) := one_le_mul_of_one_le_of_one_le hM1_ge1 hN_ge1
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h12 hA1_ge1) hB2) hlog_ge1
    have hnn : 0 ≤ 7 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5 := by positivity
    calc 7 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5
        ≤ (7 * (1 + A₀) * (1 + B₀ * (K : ℝ)) ^ 5) *
            (((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) * (1 + B₀) ^ 2 *
              (1 + Real.log (max (T : ℝ) 1))) :=
          le_mul_of_one_le_right hnn h1
      _ = 7 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) := by ring
  by_cases hτ_le : τ₀ ≤ Ktail
  · have hT_le : (T : ℝ) ≤ ((Ktail : ℝ) + 1) * mnlDenom model xF := by
      have htau_le_r : (τ₀ : ℝ) ≤ (Ktail : ℝ) := by exact_mod_cast hτ_le
      have h1 : ((τ₀ : ℝ) + 1) * mnlDenom model xF ≤ ((Ktail : ℝ) + 1) * mnlDenom model xF :=
        mul_le_mul_of_nonneg_right (by linarith only [htau_le_r]) hden_pos.le
      linarith only [hT_lt_tau, h1]
    have hT_rev : (T : ℝ) * fluidRevenue model xF ≤
        ((Ktail : ℝ) + 1) * mnlDenom model xF * fluidRevenue model xF :=
      (mul_le_mul_of_nonneg_right hT_le hfr0).trans_eq (by ring)
    have hint_nn : 0 ≤
        ∫ ω, (∑ t : Fin T, choiceProfit model (resolveChoice model K C₀ T τ₀ t ω)) ∂P :=
      integral_nonneg fun ω ↦ Finset.sum_nonneg fun t _ ↦ choiceProfit_nonneg model _
    have hbig : 7 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) / min (ρ₀ ^ 2) (χ₀ ^ 2) ≤
        4250 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ hmin_pos.le
      have hnn : 0 ≤ ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) := by positivity
      linarith only [hnn]
    have h7 := hT_rev.trans (hhead_tail.trans (hhead_full.trans hbig))
    linarith only [hint_nn, h7]
  · have hKtail_lt : Ktail < τ₀ := Nat.lt_of_not_ge hτ_le
    set Kcut : ℕ := τ₀ - Ktail
    have hKcut_lt : Kcut < τ₀ := Nat.sub_lt (by omega) (by omega)
    have hτ_le_T : τ₀ ≤ T := by
      rw [show τ₀ = resolveNumEpochs model T xF from rfl, resolveNumEpochs_def]
      exact Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg T) (one_le_mnlDenom model hx0))
    have hpt_int : ∀ k ∈ Finset.range Kcut, Integrable (fun ω ↦
        ({ω' : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω' ∧
          StepFit K T τ₀ A₀ γmin k ω'}.indicator
            (fun ω' ↦ epochProfit model (ω' (k + 1)).purchases)) ω) P := by
      intro k hk
      have hk_lt : k < τ₀ := lt_trans (Finset.mem_range.mp hk) hKcut_lt
      exact (epochProfit_integrable_and_condExp model K T C₀ hk_lt hB₀_nn
        hA.v_le_B₀).1.indicator (preGood_and_stepFit_measurableSet model K T C₀ τ₀ A₀ B₀ γmin ρ₀ k)
    have hint_ge : ∑ k ∈ Finset.range Kcut, ∫ ω,
          ({ω' : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω' ∧
            StepFit K T τ₀ A₀ γmin k ω'}.indicator
              (fun ω' ↦ epochProfit model (ω' (k + 1)).purchases)) ω ∂P ≤
        ∫ ω, (∑ t : Fin T, choiceProfit model (resolveChoice model K C₀ T τ₀ t ω)) ∂P := by
      rw [← integral_finsetSum (Finset.range Kcut) hpt_int]
      refine integral_mono (integrable_finsetSum _ hpt_int)
        (integrable_sum_choiceProfit model K T τ₀ C₀) fun ω ↦ ?_
      have hsub_rng : Finset.range Kcut ⊆ Finset.range (τ₀ - Bcut A₀ γmin) :=
        Finset.range_mono (Nat.sub_le_sub_left hBcut_le_Ktail τ₀)
      have hle1 : (∑ k ∈ Finset.range Kcut,
            ({ω' : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω' ∧
              StepFit K T τ₀ A₀ γmin k ω'}.indicator
                (fun ω' ↦ epochProfit model (ω' (k + 1)).purchases)) ω) ≤
          ∑ k ∈ Finset.range (τ₀ - Bcut A₀ γmin),
            ({ω' : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω' ∧
              StepFit K T τ₀ A₀ γmin k ω'}.indicator
                (fun ω' ↦ epochProfit model (ω' (k + 1)).purchases)) ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun k _ _ ↦
          Set.indicator_nonneg (fun ω' _ ↦ epochProfit_nonneg model (ω' (k + 1)).purchases) ω
      exact hle1.trans (by
        simpa only [Finset.sum_apply] using
          sum_choiceProfit_ge_sum_preGood_stepFit model hA T ω)
    have hsum_step : ∑ k ∈ Finset.range Kcut, (psiOptVal model K γ₀ (mnlDenom model xF) -
          240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / (ρ₀ ^ 2 * (((τ₀ - k : ℕ) : ℝ) ^ 2)) -
          4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 5 / (((τ₀ - k : ℕ) : ℝ) * min (ρ₀ ^ 2) (χ₀ ^ 2))) ≤
        ∑ k ∈ Finset.range Kcut, ∫ ω,
          ({ω' : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω' ∧
            StepFit K T τ₀ A₀ γmin k ω'}.indicator
              (fun ω' ↦ epochProfit model (ω' (k + 1)).purchases)) ω ∂P := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt_cut : k < Kcut := Finset.mem_range.mp hk
      have hk_bcut : k + Bcut A₀ γmin < τ₀ := by omega
      have hku : (1 + B₀ * (K : ℝ)) ^ 2 ≤ ((τ₀ - k : ℕ) : ℝ) := by
        have h1 : (1 + B₀ * (K : ℝ)) ^ 2 ≤ (Nat.ceil ((1 + B₀ * (K : ℝ)) ^ 2) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil ((1 + B₀ * (K : ℝ)) ^ 2) : ℝ) ≤ ((τ₀ - k : ℕ) : ℝ) := by
          exact_mod_cast (le_trans hceil_le_Ktail (by omega : Ktail ≤ τ₀ - k))
        exact h1.trans h2
      exact single_epoch_preGood_stepFit_lower_bound model hA T hk_bcut hku
    have hsum_expand : ∑ k ∈ Finset.range Kcut, (psiOptVal model K γ₀ (mnlDenom model xF) -
          240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / (ρ₀ ^ 2 * (((τ₀ - k : ℕ) : ℝ) ^ 2)) -
          4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 5 / (((τ₀ - k : ℕ) : ℝ) * min (ρ₀ ^ 2) (χ₀ ^ 2))) =
        (Kcut : ℝ) * psiOptVal model K γ₀ (mnlDenom model xF) -
          (240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2) *
            ∑ k ∈ Finset.range Kcut, 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) -
          (4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 5 / min (ρ₀ ^ 2) (χ₀ ^ 2)) *
            ∑ k ∈ Finset.range Kcut, 1 / ((τ₀ - k : ℕ) : ℝ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 1
      · congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_sq : ∑ k ∈ Finset.range Kcut, 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) ≤ 1 := by
      have h1 := sum_inv_sq_le_one_div hKcut_lt
      have hsub1 : (1 : ℝ) ≤ ((τ₀ - Kcut : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ τ₀ - Kcut)
      exact h1.trans ((div_le_one (by positivity)).mpr hsub1)
    have hsum_log : ∑ k ∈ Finset.range Kcut, (1 : ℝ) / ((τ₀ - k : ℕ) : ℝ) ≤
        1 + Real.log (max (T : ℝ) 1) :=
      sum_inv_sub_le_one_add_log hKcut_lt.le hτ_le_T
    have hPsi_eq : psiOptVal model K γ₀ (mnlDenom model xF) =
        mnlDenom model xF * fluidRevenue model xF := by
      rw [hA.xF_opt.psiOptVal_eq model, isFluidOptimal_eq_fluidOptVal model hA.xF_opt]
    have hhead_cut : (T : ℝ) * fluidRevenue model xF -
          (Kcut : ℝ) * psiOptVal model K γ₀ (mnlDenom model xF) ≤
        ((Ktail : ℝ) + 1) * mnlDenom model xF * fluidRevenue model xF := by
      have htau_sub : (τ₀ : ℝ) = (Kcut : ℝ) + (Ktail : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel hKtail_lt.le).symm
      rw [htau_sub] at hT_lt_tau
      have hT_sub : (T : ℝ) - (Kcut : ℝ) * mnlDenom model xF ≤
          ((Ktail : ℝ) + 1) * mnlDenom model xF := by linarith only [hT_lt_tau]
      calc (T : ℝ) * fluidRevenue model xF - (Kcut : ℝ) * psiOptVal model K γ₀ (mnlDenom model xF)
          = ((T : ℝ) - (Kcut : ℝ) * mnlDenom model xF) * fluidRevenue model xF := by
              rw [hPsi_eq]; ring
        _ ≤ ((Ktail : ℝ) + 1) * mnlDenom model xF * fluidRevenue model xF :=
              (mul_le_mul_of_nonneg_right hT_sub hfr0).trans_eq (by ring)
    have hErr1_full : 240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2 ≤
        240 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
      refine (div_le_div_of_nonneg_right ?_ (sq_nonneg ρ₀)).trans
        (div_le_div_of_nonneg_left (by positivity) hmin_pos hmin_le_ρ)
      have h1 : (1 : ℝ) ≤ ((M : ℝ) + 1) * (N : ℝ) * (1 + B₀) ^ 2 *
          (1 + Real.log (max (T : ℝ) 1)) := by
        have hB2 : 1 ≤ (1 + B₀) ^ 2 := one_le_pow₀ hB1_ge1
        have h12 : 1 ≤ ((M : ℝ) + 1) * (N : ℝ) := one_le_mul_of_one_le_of_one_le hM1_ge1 hN_ge1
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h12 hB2) hlog_ge1
      have hnn : 0 ≤ 240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 := by positivity
      calc 240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5
          ≤ (240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5) *
              (((M : ℝ) + 1) * (N : ℝ) * (1 + B₀) ^ 2 *
                (1 + Real.log (max (T : ℝ) 1))) :=
            le_mul_of_one_le_right hnn h1
        _ = 240 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
              (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) := by ring
    have hmul_sq : (240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2) *
          ∑ k ∈ Finset.range Kcut, 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) ≤
        240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2 :=
      mul_le_of_le_one_right (by positivity) hsum_sq
    have hmul_log : (4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / min (ρ₀ ^ 2) (χ₀ ^ 2)) *
          ∑ k ∈ Finset.range Kcut, 1 / ((τ₀ - k : ℕ) : ℝ) ≤
        4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_log (by positivity :
        0 ≤ 4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 / min (ρ₀ ^ 2) (χ₀ ^ 2))
      exact h1.trans_eq (by ring)
    have h7_plus : (7 + 240 + 4000 : ℝ) * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 *
          (1 + B₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) /
          min (ρ₀ ^ 2) (χ₀ ^ 2) ≤
        4250 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ hmin_pos.le
      have hnn : 0 ≤ ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) := by positivity
      linarith only [hnn]
    have hmain_sub : (T : ℝ) * fluidRevenue model xF -
          ∫ ω, (∑ t : Fin T, choiceProfit model (resolveChoice model K C₀ T τ₀ t ω)) ∂P ≤
        ((T : ℝ) * fluidRevenue model xF -
          (Kcut : ℝ) * psiOptVal model K γ₀ (mnlDenom model xF)) +
          (240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2) *
            ∑ k ∈ Finset.range Kcut, 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) +
          (4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 5 / min (ρ₀ ^ 2) (χ₀ ^ 2)) *
            ∑ k ∈ Finset.range Kcut, 1 / ((τ₀ - k : ℕ) : ℝ) := by
      have h1 := hsum_step.trans hint_ge
      rw [hsum_expand] at h1
      linarith only [h1]
    calc (T : ℝ) * fluidRevenue model xF -
          ∫ ω, (∑ t : Fin T, choiceProfit model (resolveChoice model K C₀ T τ₀ t ω)) ∂P
        ≤ ((T : ℝ) * fluidRevenue model xF -
            (Kcut : ℝ) * psiOptVal model K γ₀ (mnlDenom model xF)) +
            (240 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 / ρ₀ ^ 2) *
              ∑ k ∈ Finset.range Kcut, 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) +
            (4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
              (1 + B₀ * (K : ℝ)) ^ 5 / min (ρ₀ ^ 2) (χ₀ ^ 2)) *
              ∑ k ∈ Finset.range Kcut, 1 / ((τ₀ - k : ℕ) : ℝ) := hmain_sub
      _ ≤ (7 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
              (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) / min (ρ₀ ^ 2) (χ₀ ^ 2)) +
            (240 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
              (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) / min (ρ₀ ^ 2) (χ₀ ^ 2)) +
            (4000 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
              (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) /
              min (ρ₀ ^ 2) (χ₀ ^ 2)) :=
          add_le_add (add_le_add ((hhead_cut.trans hhead_tail).trans hhead_full)
            (hmul_sq.trans hErr1_full)) hmul_log
      _ = (7 + 240 + 4000 : ℝ) * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 *
            (1 + B₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) /
            min (ρ₀ ^ 2) (χ₀ ^ 2) := by ring
      _ ≤ 4250 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) /
            min (ρ₀ ^ 2) (χ₀ ^ 2) := h7_plus

/-- Repaired Theorem 1 stated in terms of expected assortment
revenue `assortmentRevenue`. -/
theorem thm_constant_regret_assortmentRevenue {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    (T : ℝ) * fluidRevenue model xF -
        ∫ ω, (∑ t : Fin T,
          assortmentRevenue model (resolveAssortment model K C₀ T τ₀ t ω)) ∂P ≤
      4250 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (max (T : ℝ) 1)) / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
  dsimp only
  rw [← integral_sum_choiceProfit_eq_assortmentRevenue model K T
    (resolveNumEpochs model T xF) (fun j ↦ (T : ℝ) * γ₀ j)]
  exact thm_constant_regret model hA T

/-- Normalized logarithmic regret bound under `1 ≤ M`, `1 ≤ A₀`, `1 ≤ B₀`, and `2 ≤ T` for
realized customer profits `choiceProfit`. -/
theorem thm_constant_regret_of_one_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ)
    (hM : 1 ≤ M) (hA₀ : 1 ≤ A₀) (hB₀ : 1 ≤ B₀) (hT : 2 ≤ T) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    (T : ℝ) * fluidRevenue model xF -
        ∫ ω, (∑ t : Fin T, choiceProfit model (resolveChoice model K C₀ T τ₀ t ω)) ∂P ≤
      13056000 * A₀ ^ 2 * B₀ ^ 7 * (K : ℝ) ^ 5 * (M : ℝ) * (N : ℝ) *
        Real.log (T : ℝ) / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
  dsimp only
  have hbase := thm_constant_regret model hA T
  obtain ⟨hN1, hK1, _, _, _⟩ := assumptions_one_le_NK hA
  have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have h1BK : (1 : ℝ) ≤ B₀ * (K : ℝ) := one_le_mul_of_one_le_of_one_le hB₀ h1K
  have h2T : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hmax : max (T : ℝ) 1 = (T : ℝ) := max_eq_left (by linarith only [h2T])
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hhalf := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hhalf
    linarith only [hhalf]
  have hlogT : 1 + Real.log (T : ℝ) ≤ 3 * Real.log (T : ℝ) := by
    have hlog_ge : Real.log 2 ≤ Real.log (T : ℝ) := Real.log_le_log zero_lt_two h2T
    linarith only [hlog2, hlog_ge]
  have hM_le : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by linarith only [h1M]
  have hA_le : (1 + A₀) ^ 2 ≤ 4 * A₀ ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (by linarith only [hA₀]) (by linarith only [hA₀] :
      1 + A₀ ≤ 2 * A₀) 2]
  have hB_le : (1 + B₀) ^ 2 ≤ 4 * B₀ ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (by linarith only [hB₀]) (by linarith only [hB₀] :
      1 + B₀ ≤ 2 * B₀) 2]
  have hBK_le : (1 + B₀ * (K : ℝ)) ^ 5 ≤ 32 * B₀ ^ 5 * (K : ℝ) ^ 5 :=
    (pow_le_pow_left₀ (by linarith only [h1BK])
      (by linarith only [h1BK] : 1 + B₀ * (K : ℝ) ≤ 2 * (B₀ * (K : ℝ))) 5).trans_eq (by ring)
  have hmin_pos : 0 < min (ρ₀ ^ 2) (χ₀ ^ 2) :=
    lt_min (sq_pos_of_pos hA.ρ₀_pos) (sq_pos_of_pos hA.χ₀_pos)
  rw [hmax] at hbase
  have hnum : 4250 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
        (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (T : ℝ)) ≤
      13056000 * A₀ ^ 2 * B₀ ^ 7 * (K : ℝ) ^ 5 * (M : ℝ) * (N : ℝ) * Real.log (T : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by linarith only [h2T])
    calc 4250 * ((M : ℝ) + 1) * (N : ℝ) * (1 + A₀) ^ 2 * (1 + B₀) ^ 2 *
          (1 + B₀ * (K : ℝ)) ^ 5 * (1 + Real.log (T : ℝ))
        ≤ 4250 * (2 * (M : ℝ)) * (N : ℝ) * (4 * A₀ ^ 2) * (4 * B₀ ^ 2) *
            (32 * B₀ ^ 5 * (K : ℝ) ^ 5) * (3 * Real.log (T : ℝ)) := by gcongr
      _ = 13056000 * A₀ ^ 2 * B₀ ^ 7 * (K : ℝ) ^ 5 * (M : ℝ) * (N : ℝ) *
            Real.log (T : ℝ) := by ring
  exact hbase.trans (div_le_div_of_nonneg_right hnum hmin_pos.le)

/-- Normalized logarithmic regret bound under `1 ≤ M`, `1 ≤ A₀`, `1 ≤ B₀`, and `2 ≤ T` for
expected assortment revenue `assortmentRevenue`. -/
theorem thm_constant_regret_assortmentRevenue_of_one_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ)
    (hM : 1 ≤ M) (hA₀ : 1 ≤ A₀) (hB₀ : 1 ≤ B₀) (hT : 2 ≤ T) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    (T : ℝ) * fluidRevenue model xF -
        ∫ ω, (∑ t : Fin T,
          assortmentRevenue model (resolveAssortment model K C₀ T τ₀ t ω)) ∂P ≤
      13056000 * A₀ ^ 2 * B₀ ^ 7 * (K : ℝ) ^ 5 * (M : ℝ) * (N : ℝ) *
        Real.log (T : ℝ) / min (ρ₀ ^ 2) (χ₀ ^ 2) := by
  dsimp only
  rw [← integral_sum_choiceProfit_eq_assortmentRevenue model K T
    (resolveNumEpochs model T xF) (fun j ↦ (T : ℝ) * γ₀ j)]
  exact thm_constant_regret_of_one_le model hA T hM hA₀ hB₀ hT

end MainRegretTheorems

end

end Papers.arxiv_2407_05564
