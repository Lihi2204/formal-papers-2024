module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v1),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Problem Model and Core Definitions for Decentralized SOCO

This module formalizes the coupled multi-agent smoothed online convex optimization (SOCO) model,
regularized online balanced descent (ROBD) hyperparameters, edge dissimilarity matrices, cumulative
and hindsight-optimal costs, and the instance-independent asymptotic competitive ratio from:

* Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* **ROBD hyperparameters, characteristic root, and agent extrema**: `robdLambda`, `crStar`,
  `robdQ`, `minMu`, `minRobdLambda`, `minMuPlusRobdLambda`, `maxMuPlusRobdLambda`, along with
  positivity, `< 1` bounds, quadratic fixed-point and tridiagonal characteristic identities
  (`robdLambda_mul_add_div`, `add_robdLambda_mul_robdLambda`, `robdQ_add_inv_eq`), monotonicity,
  and agent-extrema reductions.
* **Dissimilarity matrices and edge costs**: `IsDissimilarityMatrix`, `edgeDissimCost`, quadratic
  singular-value sandwich bounds (`IsDissimilarityMatrix.norm_sq_ge`,
  `IsDissimilarityMatrix.norm_sq_le`), injectivity (`IsDissimilarityMatrix.injective`), full column
  rank (`IsDissimilarityMatrix.rank_eq`), non-degeneracy (`edgeDissimCost_pos_of_ne`), identity
  witness (`isDissimilarityMatrix_one`), and `3 × 2` rectangular witness
  (`isDissimilarityMatrix_rect_witness`).
* **Spaces, round costs, cumulative cost, hindsight optimal, and asymptotic CR**: `AgentSpace`,
  `EdgeSpace`, `prevAction`, `roundDissimCost`, `roundHittingPlusDissim`, `roundSwitchingCost`,
  `totalCost`, `optTotalCost`, and `HasAsymptoticCR`.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):

* Section `\ref{sec:model_prelims}`, Definition (Dissimilarity Costs,
  `\eqref{eqn: dissimilarity_cost_defn}`) and Remark (`main.tex:153-158`):
  `IsDissimilarityMatrix`, `edgeDissimCost`, `IsDissimilarityMatrix.rank_eq`,
  `edgeDissimCost_pos_of_ne`.
* Section `\ref{sec:model_prelims}` (`\eqref{eqn: cumulative_obj}`): `AgentSpace`, `EdgeSpace`,
  `prevAction`, `roundDissimCost`, `roundHittingPlusDissim`, `roundSwitchingCost`, `totalCost`,
  `optTotalCost`.
* Section `\ref{sec:model_prelims}`, Definition (Asymptotic Competitive Ratio,
  `\eqref{eqn: CR_defn}`): `HasAsymptoticCR`.
* Algorithm `\ref{alg:ACORD}` and Theorem `\ref{main_thm:CR}`: `robdLambda`, `crStar`, `robdQ`,
  `minMu`, `minRobdLambda`, `minMuPlusRobdLambda`, `maxMuPlusRobdLambda`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Module Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-! ### 1. ROBD Hyperparameter, Characteristic Contraction Root, and Optimal Competitive Ratio -/

section RobdParams

/-- ROBD switching hyperparameter `λ₁(μ) = 2 / (1 + √(1 + 4 / μ))`. -/
def robdLambda (μ : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 + 4 / μ))

/-- Definitional unfolding of `robdLambda`. -/
theorem robdLambda_def (μ : ℝ) : robdLambda μ = 2 / (1 + Real.sqrt (1 + 4 / μ)) := by rfl

/-- Optimal competitive ratio `CR_*(μ) = 1 / 2 + 1 / 2 * √(1 + 4 / μ)`. -/
def crStar (μ : ℝ) : ℝ := 1 / 2 + 1 / 2 * Real.sqrt (1 + 4 / μ)

/-- Definitional unfolding of `crStar`. -/
theorem crStar_def (μ : ℝ) : crStar μ = 1 / 2 + 1 / 2 * Real.sqrt (1 + 4 / μ) := by rfl

/-- Positivity of `robdLambda μ` for `0 < μ`. -/
theorem robdLambda_pos {μ : ℝ} (hμ : 0 < μ) : 0 < robdLambda μ := by
  rw [robdLambda_def]; positivity

/-- Strict upper bound `robdLambda μ < 1` for `0 < μ`. -/
theorem robdLambda_lt_one {μ : ℝ} (hμ : 0 < μ) : robdLambda μ < 1 := by
  rw [robdLambda_def, div_lt_one (by positivity)]
  have hdiv : (0 : ℝ) < 4 / μ := div_pos (by norm_num) hμ
  have hsqrt : 1 < Real.sqrt (1 + 4 / μ) := Real.lt_sqrt_of_sq_lt (by linarith)
  linarith

/-- Non-strict upper bound `robdLambda μ ≤ 1` for `0 < μ`. -/
theorem robdLambda_le_one {μ : ℝ} (hμ : 0 < μ) : robdLambda μ ≤ 1 := (robdLambda_lt_one hμ).le

/-- Reciprocal relation `1 / robdLambda μ = crStar μ` for `0 < μ`. -/
theorem one_div_robdLambda_eq_crStar {μ : ℝ} (hμ : 0 < μ) : 1 / robdLambda μ = crStar μ := by
  rw [robdLambda_def, crStar_def]
  have hpos : 0 < 1 + Real.sqrt (1 + 4 / μ) := by positivity
  field_simp [hpos.ne']

/-- Strict lower bound `1 < crStar μ` for `0 < μ`. -/
theorem one_lt_crStar {μ : ℝ} (hμ : 0 < μ) : 1 < crStar μ := by
  rw [← one_div_robdLambda_eq_crStar hμ]
  exact one_lt_one_div (robdLambda_pos hμ) (robdLambda_lt_one hμ)

/-- Positivity of `crStar μ` for `0 < μ`. -/
theorem crStar_pos {μ : ℝ} (hμ : 0 < μ) : 0 < crStar μ := zero_lt_one.trans (one_lt_crStar hμ)

/-- Fixed-point identity `robdLambda μ * (1 + robdLambda μ / μ) = 1` for `0 < μ`. -/
theorem robdLambda_mul_add_div {μ : ℝ} (hμ : 0 < μ) :
    robdLambda μ * (1 + robdLambda μ / μ) = 1 := by
  rw [robdLambda_def]
  set s : ℝ := Real.sqrt (1 + 4 / μ)
  have hs_sq : s ^ 2 = 1 + 4 / μ := Real.sq_sqrt (by positivity)
  have h1s : 0 < 1 + s := by positivity
  field_simp [h1s.ne', hμ.ne']
  nlinarith [hs_sq, mul_div_cancel₀ (4 : ℝ) hμ.ne']

/-- Quadratic identity `(μ + robdLambda μ) * robdLambda μ = μ` for `0 < μ`. -/
theorem add_robdLambda_mul_robdLambda {μ : ℝ} (hμ : 0 < μ) :
    (μ + robdLambda μ) * robdLambda μ = μ := by
  have hmul := congrArg (μ * ·) (robdLambda_mul_add_div hμ)
  field_simp [hμ.ne'] at hmul ⊢
  linarith

/-- Complementary characteristic root `q(μ) = 1 - robdLambda μ ∈ (0, 1)` of the Euler–Lagrange
difference equation `q + q⁻¹ = μ + 2`. -/
def robdQ (μ : ℝ) : ℝ := 1 - robdLambda μ

/-- Definitional unfolding of `robdQ`. -/
theorem robdQ_def (μ : ℝ) : robdQ μ = 1 - robdLambda μ := by rfl

/-- Positivity `0 < robdQ μ` for `0 < μ`. -/
theorem robdQ_pos {μ : ℝ} (hμ : 0 < μ) : 0 < robdQ μ := sub_pos.2 (robdLambda_lt_one hμ)

/-- Strict upper bound `robdQ μ < 1` for `0 < μ`. -/
theorem robdQ_lt_one {μ : ℝ} (hμ : 0 < μ) : robdQ μ < 1 := sub_lt_self 1 (robdLambda_pos hμ)

/-- Quadratic relation `(1 - robdQ μ) ^ 2 = μ * robdQ μ` for `0 < μ`. -/
theorem one_sub_robdQ_sq {μ : ℝ} (hμ : 0 < μ) : (1 - robdQ μ) ^ 2 = μ * robdQ μ := by
  have hq : 1 - robdQ μ = robdLambda μ := by rw [robdQ_def]; ring
  rw [hq, robdQ_def]
  linear_combination add_robdLambda_mul_robdLambda hμ

/-- Characteristic tridiagonal identity `robdQ μ + (robdQ μ)⁻¹ = μ + 2` for `0 < μ`. -/
theorem robdQ_add_inv_eq {μ : ℝ} (hμ : 0 < μ) : robdQ μ + (robdQ μ)⁻¹ = μ + 2 := by
  have hq0 : robdQ μ ≠ 0 := (robdQ_pos hμ).ne'
  have hsq := one_sub_robdQ_sq hμ
  field_simp [hq0]
  linarith

/-- Strict monotonicity of `robdLambda` on `(0, ∞)`. -/
theorem robdLambda_strictMono {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (h₁₂ : μ₁ < μ₂) :
    robdLambda μ₁ < robdLambda μ₂ := by
  have h₂ : 0 < μ₂ := h₁.trans h₁₂
  rw [robdLambda_def, robdLambda_def]
  have hdiv : 4 / μ₂ < 4 / μ₁ := div_lt_div_of_pos_left (by norm_num) h₁ h₁₂
  have hsqrt : Real.sqrt (1 + 4 / μ₂) < Real.sqrt (1 + 4 / μ₁) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

/-- Monotonicity of `robdLambda` on `(0, ∞)`. -/
theorem robdLambda_mono {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (h₁₂ : μ₁ ≤ μ₂) :
    robdLambda μ₁ ≤ robdLambda μ₂ :=
  h₁₂.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) fun hlt ↦ (robdLambda_strictMono h₁ hlt).le

/-- Antitonicity of `crStar` on `(0, ∞)`. -/
theorem crStar_antitone {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (h₁₂ : μ₁ ≤ μ₂) : crStar μ₂ ≤ crStar μ₁ := by
  have h₂ : 0 < μ₂ := h₁.trans_le h₁₂
  rw [crStar_def, crStar_def]
  have hdiv : 4 / μ₂ ≤ 4 / μ₁ := div_le_div_of_nonneg_left (by norm_num) h₁ h₁₂
  have hsqrt : Real.sqrt (1 + 4 / μ₂) ≤ Real.sqrt (1 + 4 / μ₁) := Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Strict antitonicity of `crStar` on `(0, ∞)`. -/
theorem crStar_strictAnti {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (h₁₂ : μ₁ < μ₂) : crStar μ₂ < crStar μ₁ := by
  have h₂ : 0 < μ₂ := h₁.trans h₁₂
  rw [crStar_def, crStar_def]
  have hdiv : 4 / μ₂ < 4 / μ₁ := div_lt_div_of_pos_left (by norm_num) h₁ h₁₂
  have hsqrt : Real.sqrt (1 + 4 / μ₂) < Real.sqrt (1 + 4 / μ₁) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

section AgentExtrema

variable {N : ℕ} [NeZero N]

/-- Minimum strong-convexity parameter `min_i μ_i` across the `N` agents. -/
def minMu (μ : Fin N → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty μ

/-- Definitional unfolding of `minMu`. -/
theorem minMu_def (μ : Fin N → ℝ) : minMu μ = Finset.univ.inf' Finset.univ_nonempty μ := by rfl

/-- `minMu μ ≤ μ i` for every agent `i`. -/
theorem minMu_le (μ : Fin N → ℝ) (i : Fin N) : minMu μ ≤ μ i :=
  Finset.inf'_le μ (Finset.mem_univ i)

/-- Attainment of `minMu μ` at some agent `i₀ : Fin N`. -/
theorem exists_eq_minMu (μ : Fin N → ℝ) : ∃ i₀ : Fin N, μ i₀ = minMu μ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty μ
  exact ⟨i₀, hi₀.symm⟩

/-- Lower bound characterization of `minMu μ`. -/
theorem le_minMu {μ : Fin N → ℝ} {c : ℝ} (h : ∀ i, c ≤ μ i) : c ≤ minMu μ :=
  (Finset.le_inf'_iff Finset.univ_nonempty μ).2 fun i _ ↦ h i

/-- Positivity of `minMu μ` when every `μ i` is positive. -/
theorem minMu_pos {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) : 0 < minMu μ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hμ i

/-- Minimum ROBD hyperparameter `min_i robdLambda (μ_i)` across the `N` agents. -/
def minRobdLambda (μ : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ robdLambda (μ i))

/-- Definitional unfolding of `minRobdLambda`. -/
theorem minRobdLambda_def (μ : Fin N → ℝ) :
    minRobdLambda μ = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ robdLambda (μ i)) := by rfl

/-- `minRobdLambda μ ≤ robdLambda (μ i)` for every agent `i`. -/
theorem minRobdLambda_le (μ : Fin N → ℝ) (i : Fin N) : minRobdLambda μ ≤ robdLambda (μ i) :=
  Finset.inf'_le (fun i ↦ robdLambda (μ i)) (Finset.mem_univ i)

/-- Lower bound characterization of `minRobdLambda μ`. -/
theorem le_minRobdLambda {μ : Fin N → ℝ} {c : ℝ} (h : ∀ i, c ≤ robdLambda (μ i)) :
    c ≤ minRobdLambda μ :=
  (Finset.le_inf'_iff Finset.univ_nonempty (fun i ↦ robdLambda (μ i))).2 fun i _ ↦ h i

/-- Identification `min_i robdLambda (μ_i) = robdLambda (min_i μ_i)` when all `μ_i > 0`. -/
theorem minRobdLambda_eq_robdLambda_minMu {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) :
    minRobdLambda μ = robdLambda (minMu μ) := by
  refine le_antisymm ?_ (le_minRobdLambda fun i ↦ robdLambda_mono (minMu_pos hμ) (minMu_le μ i))
  obtain ⟨i₀, hi₀⟩ := exists_eq_minMu μ
  exact hi₀ ▸ minRobdLambda_le μ i₀

/-- Positivity of `minRobdLambda μ` when all `μ_i > 0`. -/
theorem minRobdLambda_pos {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) : 0 < minRobdLambda μ :=
  (minRobdLambda_eq_robdLambda_minMu hμ) ▸ robdLambda_pos (minMu_pos hμ)

/-- Strict upper bound `minRobdLambda μ < 1` when all `μ_i > 0`. -/
theorem minRobdLambda_lt_one {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) : minRobdLambda μ < 1 :=
  (minRobdLambda_eq_robdLambda_minMu hμ) ▸ robdLambda_lt_one (minMu_pos hμ)

/-- Non-strict upper bound `minRobdLambda μ ≤ 1` when all `μ_i > 0`. -/
theorem minRobdLambda_le_one {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) : minRobdLambda μ ≤ 1 :=
  (minRobdLambda_lt_one hμ).le

/-- Reciprocal identity `1 / minRobdLambda μ = crStar (minMu μ)` when all `μ_i > 0`. -/
theorem one_div_minRobdLambda_eq_crStar_minMu {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) :
    1 / minRobdLambda μ = crStar (minMu μ) := by
  rw [minRobdLambda_eq_robdLambda_minMu hμ, one_div_robdLambda_eq_crStar (minMu_pos hμ)]

/-- Minimum combined curvature `min_i (μ_i + robdLambda (μ_i))` across the `N` agents. -/
def minMuPlusRobdLambda (μ : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i + robdLambda (μ i))

/-- Definitional unfolding of `minMuPlusRobdLambda`. -/
theorem minMuPlusRobdLambda_def (μ : Fin N → ℝ) :
    minMuPlusRobdLambda μ =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i + robdLambda (μ i)) := by rfl

/-- `minMuPlusRobdLambda μ ≤ μ i + robdLambda (μ i)` for every agent `i`. -/
theorem minMuPlusRobdLambda_le (μ : Fin N → ℝ) (i : Fin N) :
    minMuPlusRobdLambda μ ≤ μ i + robdLambda (μ i) :=
  Finset.inf'_le (fun i ↦ μ i + robdLambda (μ i)) (Finset.mem_univ i)

/-- Identification `minMuPlusRobdLambda μ = minMu μ + robdLambda (minMu μ)` when all `μ_i > 0`. -/
theorem minMuPlusRobdLambda_eq {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) :
    minMuPlusRobdLambda μ = minMu μ + robdLambda (minMu μ) := by
  refine le_antisymm ?_ ((Finset.le_inf'_iff Finset.univ_nonempty _).2 fun i _ ↦
    add_le_add (minMu_le μ i) (robdLambda_mono (minMu_pos hμ) (minMu_le μ i)))
  obtain ⟨i₀, hi₀⟩ := exists_eq_minMu μ
  exact hi₀ ▸ minMuPlusRobdLambda_le μ i₀

/-- Positivity of `minMuPlusRobdLambda μ` when all `μ_i > 0`. -/
theorem minMuPlusRobdLambda_pos {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) :
    0 < minMuPlusRobdLambda μ := by
  rw [minMuPlusRobdLambda_eq hμ]
  exact add_pos (minMu_pos hμ) (robdLambda_pos (minMu_pos hμ))

/-- Maximum combined curvature `max_i (μ_i + robdLambda (μ_i))` across the `N` agents. -/
def maxMuPlusRobdLambda (μ : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ μ i + robdLambda (μ i))

/-- Definitional unfolding of `maxMuPlusRobdLambda`. -/
theorem maxMuPlusRobdLambda_def (μ : Fin N → ℝ) :
    maxMuPlusRobdLambda μ =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ μ i + robdLambda (μ i)) := by rfl

/-- `μ i + robdLambda (μ i) ≤ maxMuPlusRobdLambda μ` for every agent `i`. -/
theorem le_maxMuPlusRobdLambda (μ : Fin N → ℝ) (i : Fin N) :
    μ i + robdLambda (μ i) ≤ maxMuPlusRobdLambda μ :=
  Finset.le_sup' (fun i ↦ μ i + robdLambda (μ i)) (Finset.mem_univ i)

/-- Upper bound characterization of `maxMuPlusRobdLambda μ`. -/
theorem maxMuPlusRobdLambda_le {μ : Fin N → ℝ} {c : ℝ} (h : ∀ i, μ i + robdLambda (μ i) ≤ c) :
    maxMuPlusRobdLambda μ ≤ c :=
  (Finset.sup'_le_iff Finset.univ_nonempty (fun i ↦ μ i + robdLambda (μ i))).2 fun i _ ↦ h i

/-- Positivity of `maxMuPlusRobdLambda μ` when all `μ_i > 0`. -/
theorem maxMuPlusRobdLambda_pos {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) :
    0 < maxMuPlusRobdLambda μ :=
  lt_of_lt_of_le (add_pos (hμ 0) (robdLambda_pos (hμ 0))) (le_maxMuPlusRobdLambda μ 0)

/-- Comparison `minRobdLambda μ ≤ maxMuPlusRobdLambda μ` when all `μ_i > 0`. -/
theorem minRobdLambda_le_maxMuPlusRobdLambda {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) :
    minRobdLambda μ ≤ maxMuPlusRobdLambda μ :=
  (minRobdLambda_le μ 0).trans <|
    (le_add_of_nonneg_left (hμ 0).le).trans (le_maxMuPlusRobdLambda μ 0)

/-- Comparison `minMuPlusRobdLambda μ ≤ maxMuPlusRobdLambda μ`. -/
theorem minMuPlusRobdLambda_le_maxMuPlusRobdLambda (μ : Fin N → ℝ) :
    minMuPlusRobdLambda μ ≤ maxMuPlusRobdLambda μ :=
  (minMuPlusRobdLambda_le μ 0).trans (le_maxMuPlusRobdLambda μ 0)

end AgentExtrema

end RobdParams

/-! ### 2. Dissimilarity Matrices and Edge Non-Degeneracy -/

section DissimilarityMatrices

/-- Edge dissimilarity matrix predicate: `A ∈ ℝ^{r × d}` with `d ≤ r`, `0 < m ≤ l`, and all `d`
singular values of `Matrix.toEuclideanLin A` in `[√m, √l]`. -/
def IsDissimilarityMatrix {r d : ℕ} (m l : ℝ) (A : Matrix (Fin r) (Fin d) ℝ) : Prop :=
  d ≤ r ∧ 0 < m ∧ m ≤ l ∧
    ∀ i : Fin d,
      Real.sqrt m ≤ (Matrix.toEuclideanLin A).singularValues i ∧
      (Matrix.toEuclideanLin A).singularValues i ≤ Real.sqrt l

/-- Definitional unfolding of `IsDissimilarityMatrix`. -/
theorem isDissimilarityMatrix_def {r d : ℕ} (m l : ℝ) (A : Matrix (Fin r) (Fin d) ℝ) :
    IsDissimilarityMatrix m l A =
      (d ≤ r ∧ 0 < m ∧ m ≤ l ∧
        ∀ i : Fin d,
          Real.sqrt m ≤ (Matrix.toEuclideanLin A).singularValues i ∧
          (Matrix.toEuclideanLin A).singularValues i ≤ Real.sqrt l) := by rfl

/-- Characterization of `IsDissimilarityMatrix`. -/
@[simp, grind =]
theorem isDissimilarityMatrix_iff {r d : ℕ} {m l : ℝ} {A : Matrix (Fin r) (Fin d) ℝ} :
    IsDissimilarityMatrix m l A ↔
      d ≤ r ∧ 0 < m ∧ m ≤ l ∧
        ∀ i : Fin d,
          Real.sqrt m ≤ (Matrix.toEuclideanLin A).singularValues i ∧
          (Matrix.toEuclideanLin A).singularValues i ≤ Real.sqrt l := by rfl

private theorem norm_toEuclideanLin_sq_eq_sum_singularValues {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 =
      ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
        (Matrix.toEuclideanLin A).singularValues i ^ 2 *
          ⟪(Matrix.toEuclideanLin A).rightSingularBasis i, x⟫_ℝ ^ 2 := by
  let T := Matrix.toEuclideanLin A
  have hrep : T x = ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
      (T.singularValues i * ⟪T.rightSingularBasis i, x⟫_ℝ) • T.leftSingularVector i := by
    rw [T.apply_eq_sum_singularValues_smul x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change T.singularValues i • ⟪T.rightSingularBasis i, x⟫_ℝ • T.leftSingularVector i = _
    rw [smul_smul]
  rw [← real_inner_self_eq_norm_sq, hrep, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_inner]
  simp_rw [inner_smul_left, inner_smul_right, conj_trivial, T.inner_leftSingularVector]
  rw [Finset.sum_eq_single i]
  · by_cases hσ : T.singularValues i = 0
    · simp [T, hσ]
    · simp [T, hσ]; ring
  · intro j _ hij; simp [hij]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem norm_sq_eq_sum_rightSingularBasis {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
      ⟪(Matrix.toEuclideanLin A).rightSingularBasis i, x⟫_ℝ ^ 2 := by
  have hp := (Matrix.toEuclideanLin A).rightSingularBasis.sum_sq_norm_inner_right x
  simpa only [Real.norm_eq_abs, sq_abs] using hp.symm

namespace IsDissimilarityMatrix

variable {r d : ℕ} {m l : ℝ} {A : Matrix (Fin r) (Fin d) ℝ}

/-- Row dimension dominates column dimension: `d ≤ r`. -/
theorem dim_le (hA : IsDissimilarityMatrix m l A) : d ≤ r := hA.1

/-- Lower singular-value-squared bound `m` is positive. -/
theorem m_pos (hA : IsDissimilarityMatrix m l A) : 0 < m := hA.2.1

/-- Ordering `m ≤ l`. -/
theorem m_le_l (hA : IsDissimilarityMatrix m l A) : m ≤ l := hA.2.2.1

/-- Upper singular-value-squared bound `l` is positive. -/
theorem l_pos (hA : IsDissimilarityMatrix m l A) : 0 < l := hA.m_pos.trans_le hA.m_le_l

/-- Lower quadratic energy bound `m * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2`. -/
theorem norm_sq_ge (hA : IsDissimilarityMatrix m l A) (x : EuclideanSpace ℝ (Fin d)) :
    m * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [norm_toEuclideanLin_sq_eq_sum_singularValues, norm_sq_eq_sum_rightSingularBasis A x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg m) (hA.2.2.2 (i.cast hdim)).1 2
  rwa [Real.sq_sqrt hA.m_pos.le] at hsq

/-- Upper quadratic energy bound `‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ l * ‖x‖ ^ 2`. -/
theorem norm_sq_le (hA : IsDissimilarityMatrix m l A) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ l * ‖x‖ ^ 2 := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [norm_toEuclideanLin_sq_eq_sum_singularValues, norm_sq_eq_sum_rightSingularBasis A x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsq := pow_le_pow_left₀
    ((Matrix.toEuclideanLin A).singularValues_nonneg i) (hA.2.2.2 (i.cast hdim)).2 2
  rwa [Real.sq_sqrt hA.l_pos.le] at hsq

/-- Injectivity of `Matrix.toEuclideanLin A`. -/
theorem injective (hA : IsDissimilarityMatrix m l A) :
    Function.Injective (Matrix.toEuclideanLin A) := by
  rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos]
  intro i hi
  have hid : i < d := (finrank_euclideanSpace_fin : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) ▸ hi
  exact lt_of_lt_of_le (Real.sqrt_pos.2 hA.m_pos) (hA.2.2.2 ⟨i, hid⟩).1

/-- Full column rank `A.rank = d`. -/
theorem rank_eq (hA : IsDissimilarityMatrix m l A) : A.rank = d := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin,
    LinearMap.finrank_range_of_inj hA.injective, finrank_euclideanSpace_fin]

end IsDissimilarityMatrix

/-- Pairwise edge dissimilarity cost `(β / 2) * ‖A x - A y‖ ^ 2`. -/
def edgeDissimCost {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (β / 2) * ‖Matrix.toEuclideanLin A x - Matrix.toEuclideanLin A y‖ ^ 2

/-- Definitional unfolding of `edgeDissimCost`. -/
theorem edgeDissimCost_def {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    edgeDissimCost A β x y =
      (β / 2) * ‖Matrix.toEuclideanLin A x - Matrix.toEuclideanLin A y‖ ^ 2 := by rfl

/-- Vanishing of `edgeDissimCost` along matching actions `x = y`. -/
@[simp]
theorem edgeDissimCost_self {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : edgeDissimCost A β x x = 0 := by simp [edgeDissimCost_def]

/-- Nonnegativity of `edgeDissimCost` for `0 ≤ β`. -/
theorem edgeDissimCost_nonneg {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ edgeDissimCost A β x y :=
  mul_nonneg (div_nonneg hβ (by norm_num)) (sq_nonneg _)

/-- Non-degeneracy of `edgeDissimCost`: when `IsDissimilarityMatrix m l A` and `0 < β`, distinct
actions `x ≠ y` incur strictly positive dissimilarity cost. -/
theorem edgeDissimCost_pos_of_ne {r d : ℕ} {m l β : ℝ} {A : Matrix (Fin r) (Fin d) ℝ}
    (hA : IsDissimilarityMatrix m l A) (hβ : 0 < β) {x y : EuclideanSpace ℝ (Fin d)}
    (hne : x ≠ y) : 0 < edgeDissimCost A β x y := by
  rw [edgeDissimCost_def, ← map_sub]
  have hxy_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hge := hA.norm_sq_ge (x - y)
  have hA_pos : 0 < ‖Matrix.toEuclideanLin A (x - y)‖ ^ 2 :=
    lt_of_lt_of_le (mul_pos hA.m_pos hxy_pos) hge
  exact mul_pos (div_pos hβ (by norm_num)) hA_pos

/-- Non-vacuity witness: the `d × d` identity matrix satisfies `IsDissimilarityMatrix 1 1`. -/
theorem isDissimilarityMatrix_one (d : ℕ) :
    IsDissimilarityMatrix 1 1 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine ⟨le_rfl, zero_lt_one, le_rfl, fun i ↦ ?_⟩
  let T := Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hT : T = LinearMap.id := by ext x j; simp [T]
  have heig : ∀ k : Fin d, (LinearMap.adjoint T ∘ₗ T) (e k) = ((1 : ℝ)) • e k := fun k ↦ by
    rw [hT]; simp
  have hsq : T.singularValues i ^ 2 = (1 : ℝ) :=
    T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e (fun _ _ _ ↦ le_rfl) heig i
  have hσ : T.singularValues i = 1 := by nlinarith [T.singularValues_nonneg i]
  rw [show (Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)) = T from rfl, hσ]; norm_num

/-- Non-square `3 × 2` full-rank diagonal-padded witness with singular values `2` and `1`,
satisfying `IsDissimilarityMatrix 1 4`. -/
theorem isDissimilarityMatrix_rect_witness :
    IsDissimilarityMatrix 1 4 (Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]]) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun i ↦ ?_⟩
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]]
  let T := Matrix.toEuclideanLin A
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let μ : Fin 2 → ℝ := ![4, 1]
  have hanti : Antitone μ := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [μ]
  have hgram : Aᴴ * A = Matrix.diagonal μ := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [A, μ, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hcomp : LinearMap.adjoint T ∘ₗ T = Matrix.toEuclideanLin (Aᴴ * A) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [T, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have heig : ∀ k : Fin 2, (LinearMap.adjoint T ∘ₗ T) (e k) = (μ k : ℝ) • e k := fun k ↦ by
    rw [hcomp, hgram]
    ext j
    fin_cases k <;> fin_cases j <;> simp [Matrix.toLpLin_apply, e, μ]
  have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti heig i
  have hnn : 0 ≤ T.singularValues i := T.singularValues_nonneg i
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  fin_cases i
  · have hσ : T.singularValues 0 = 2 := by
      nlinarith [show T.singularValues 0 ^ 2 = 4 from by simpa [μ] using hsq]
    rw [show (Matrix.toEuclideanLin A).singularValues 0 = 2 from hσ, hsqrt4]; norm_num
  · have hσ : T.singularValues 1 = 1 := by
      nlinarith [show T.singularValues 1 ^ 2 = 1 from by simpa [μ] using hsq]
    rw [show (Matrix.toEuclideanLin A).singularValues 1 = 1 from hσ, hsqrt4]; norm_num

end DissimilarityMatrices

/-! ### 3. Action Spaces, Cumulative Cost, Hindsight Optimal, and Asymptotic Competitive Ratio -/

section CumulativeCost

/-- Joint Euclidean space `L²([N], ℝ^d)` of all `N` agents' `d`-dimensional actions. -/
abbrev AgentSpace (N d : ℕ) := PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))

/-- Joint Euclidean space `L²(E, ℝ^d)` of auxiliary edge variables indexed by `E`. -/
abbrev EdgeSpace (E : Type*) (d : ℕ) := PiLp 2 (fun _ : E ↦ EuclideanSpace ℝ (Fin d))

/-- Previous joint action at round `t : Fin T`: `x0` when `t = 0`, and `x (t - 1)` otherwise. -/
def prevAction {T N d : ℕ} (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  if t.val = 0 then x0 else x ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

/-- Definitional unfolding of `prevAction`. -/
theorem prevAction_def {T N d : ℕ} (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    prevAction x x0 t =
      if t.val = 0 then x0 else x ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
  rfl

/-- At round `0`, `prevAction` returns `x0`. -/
@[simp]
theorem prevAction_zero {T N d : ℕ} [NeZero T] (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) : prevAction x x0 0 = x0 := by
  simp [prevAction_def]

/-- At successor round `t.succ`, `prevAction` returns `x t.castSucc`. -/
@[simp]
theorem prevAction_succ {n N d : ℕ} (x : Fin (n + 1) → Fin N → EuclideanSpace ℝ (Fin d))
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (t : Fin n) :
    prevAction x x0 t.succ = x t.castSucc := by
  simp [prevAction_def]; rfl

/-- Evaluation of `prevAction` at `⟨k + 1, hk⟩`. -/
theorem prevAction_mk_succ {T N d : ℕ} (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k + 1 < T) :
    prevAction x x0 ⟨k + 1, hk⟩ = x ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [prevAction_def]

section RoundCosts

variable {N d r : ℕ} {E : Type*} [Fintype E]

/-- Per-round spatial dissimilarity cost `(β / 2) * ∑ e, ‖A_e x_{src e} - A_e x_{tgt e}‖ ^ 2`. -/
def roundDissimCost (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (β / 2) * ∑ e : E, ‖(A e).toEuclideanLin (x (src e)) - (A e).toEuclideanLin (x (tgt e))‖ ^ 2

/-- Definitional unfolding of `roundDissimCost`. -/
theorem roundDissimCost_def (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    roundDissimCost A src tgt β x =
      (β / 2) * ∑ e : E,
        ‖(A e).toEuclideanLin (x (src e)) - (A e).toEuclideanLin (x (tgt e))‖ ^ 2 := by rfl

/-- Sum decomposition of `roundDissimCost` into `edgeDissimCost` over `e : E`. -/
theorem roundDissimCost_eq_sum_edgeDissimCost (A : E → Matrix (Fin r) (Fin d) ℝ)
    (src tgt : E → Fin N) (β : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    roundDissimCost A src tgt β x =
      ∑ e : E, edgeDissimCost (A e) β (x (src e)) (x (tgt e)) := by
  rw [roundDissimCost_def, Finset.mul_sum]
  rfl

/-- Vanishing of `roundDissimCost` along consensus actions `fun _ ↦ c`. -/
@[simp]
theorem roundDissimCost_const (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) :
    roundDissimCost A src tgt β (fun _ ↦ c) = 0 := by
  simp [roundDissimCost_def]

/-- Nonnegativity of `roundDissimCost` for `0 ≤ β`. -/
theorem roundDissimCost_nonneg {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N} {β : ℝ}
    (hβ : 0 ≤ β) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ roundDissimCost A src tgt β x :=
  mul_nonneg (div_nonneg hβ (by norm_num)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Combined per-round hitting plus dissimilarity cost `H_t(x)`. -/
def roundHittingPlusDissim (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin N, f i (x i)) + roundDissimCost A src tgt β x

/-- Definitional unfolding of `roundHittingPlusDissim`. -/
theorem roundHittingPlusDissim_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    roundHittingPlusDissim f A src tgt β x =
      (∑ i : Fin N, f i (x i)) + roundDissimCost A src tgt β x := by rfl

/-- Nonnegativity of `roundHittingPlusDissim` when hitting costs are nonnegative and `0 ≤ β`. -/
theorem roundHittingPlusDissim_nonneg {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i y, 0 ≤ f i y) {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {β : ℝ} (hβ : 0 ≤ β) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ roundHittingPlusDissim f A src tgt β x :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ hf i (x i)) (roundDissimCost_nonneg hβ x)

end RoundCosts

/-- Per-round temporal switching cost `∑ i, (1 / 2) * ‖x i - xPrev i‖ ^ 2`. -/
def roundSwitchingCost {N d : ℕ} (xPrev x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, (1 / 2 : ℝ) * ‖x i - xPrev i‖ ^ 2

/-- Definitional unfolding of `roundSwitchingCost`. -/
theorem roundSwitchingCost_def {N d : ℕ} (xPrev x : Fin N → EuclideanSpace ℝ (Fin d)) :
    roundSwitchingCost xPrev x = ∑ i : Fin N, (1 / 2 : ℝ) * ‖x i - xPrev i‖ ^ 2 := by rfl

/-- Nonnegativity of `roundSwitchingCost`. -/
theorem roundSwitchingCost_nonneg {N d : ℕ} (xPrev x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ roundSwitchingCost xPrev x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)

/-- Symmetry of `roundSwitchingCost`. -/
theorem roundSwitchingCost_comm {N d : ℕ} (x y : Fin N → EuclideanSpace ℝ (Fin d)) :
    roundSwitchingCost x y = roundSwitchingCost y x := by
  simp only [roundSwitchingCost_def, norm_sub_rev]

/-- Vanishing of `roundSwitchingCost` when consecutive actions agree. -/
@[simp]
theorem roundSwitchingCost_self {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    roundSwitchingCost x x = 0 := by simp [roundSwitchingCost_def]

section HorizonCosts

variable {T N d : ℕ} {r : Fin T → ℕ} {E : Fin T → Type*} [∀ t, Fintype (E t)]

/-- Total cumulative cost over horizon `T` for a trajectory `x : Fin T → Fin N → ℝ^d`. -/
def totalCost (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) (β : ℝ) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t : Fin T, (roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (x t) +
    roundSwitchingCost (prevAction x x0 t) (x t))

/-- Definitional unfolding of `totalCost`. -/
theorem totalCost_def (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) (β : ℝ) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    totalCost f A src tgt β x0 x =
      ∑ t : Fin T, (roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (x t) +
        roundSwitchingCost (prevAction x x0 t) (x t)) := by rfl

/-- Nonnegativity of `totalCost` when hitting costs are nonnegative and `0 ≤ β`. -/
theorem totalCost_nonneg {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ t i y, 0 ≤ f t i y) (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) {β : ℝ} (hβ : 0 ≤ β)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ totalCost f A src tgt β x0 x :=
  Finset.sum_nonneg fun t _ ↦
    add_nonneg (roundHittingPlusDissim_nonneg (hf t) hβ (x t))
      (roundSwitchingCost_nonneg (prevAction x x0 t) (x t))

/-- The set of achievable cumulative costs is bounded below when `0 ≤ f` and `0 ≤ β`. -/
theorem bddBelow_range_totalCost {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ t i y, 0 ≤ f t i y) (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) {β : ℝ} (hβ : 0 ≤ β)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    BddBelow (Set.range (totalCost f A src tgt β x0)) :=
  ⟨0, Set.forall_mem_range.2 (totalCost_nonneg hf A src tgt hβ x0)⟩

/-- Hindsight optimal cumulative cost `Cost_{OPT}[1, T]`. -/
def optTotalCost (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) (β : ℝ) (x0 : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (Set.range (totalCost f A src tgt β x0))

/-- Definitional unfolding of `optTotalCost`. -/
theorem optTotalCost_def (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) (β : ℝ) (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    optTotalCost f A src tgt β x0 = sInf (Set.range (totalCost f A src tgt β x0)) := by rfl

/-- Hindsight optimality bound `optTotalCost ≤ totalCost ... x`. -/
theorem optTotalCost_le_totalCost {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {β : ℝ} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    (hbdd : BddBelow (Set.range (totalCost f A src tgt β x0)))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    optTotalCost f A src tgt β x0 ≤ totalCost f A src tgt β x0 x :=
  csInf_le hbdd (Set.mem_range_self x)

/-- Nonnegativity of `optTotalCost` when hitting costs are nonnegative and `0 ≤ β`. -/
theorem optTotalCost_nonneg {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ t i y, 0 ≤ f t i y) (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) {β : ℝ} (hβ : 0 ≤ β)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ optTotalCost f A src tgt β x0 :=
  le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 (totalCost_nonneg hf A src tgt hβ x0))

/-- Lifting a pointwise competitive bound `cAlg ≤ cr * totalCost ... xStar + err` (for all
trajectories `xStar`, with `0 ≤ cr`) to `cAlg ≤ cr * optTotalCost ... + err`. -/
theorem le_mul_optTotalCost_add_of_forall {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {β : ℝ} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {cAlg cr err : ℝ} (hcr : 0 ≤ cr)
    (hbound : ∀ xStar : Fin T → Fin N → EuclideanSpace ℝ (Fin d),
      cAlg ≤ cr * totalCost f A src tgt β x0 xStar + err) :
    cAlg ≤ cr * optTotalCost f A src tgt β x0 + err := by
  rcases hcr.eq_or_lt with rfl | hcr_pos
  · simpa using hbound (fun _ _ ↦ 0)
  · have hle_inf : (cAlg - err) / cr ≤ optTotalCost f A src tgt β x0 :=
      le_csInf (Set.range_nonempty _) <| Set.forall_mem_range.2 fun xStar ↦
        (div_le_iff₀ hcr_pos).2 (by linarith [hbound xStar])
    have hmul := (div_le_iff₀ hcr_pos).1 hle_inf
    linarith [mul_comm (optTotalCost f A src tgt β x0) cr]

end HorizonCosts

/-- Instance-independent asymptotic competitive ratio: for a family of horizon-`T` problem
instances `ι T`, `costAlg` achieves asymptotic competitive ratio `cr` against `costOpt` if there
exists an instance-independent additive error `err : ℕ → ℝ` converging to `0` as `T → ∞` such that
`costAlg T inst ≤ cr * costOpt T inst + err T` for all `T ≥ 1` and all instances `inst : ι T`. -/
def HasAsymptoticCR {ι : ℕ → Type*} (costAlg costOpt : ∀ T : ℕ, ι T → ℝ) (cr : ℝ) : Prop :=
  ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ ⦃T : ℕ⦄, 1 ≤ T → ∀ inst : ι T, costAlg T inst ≤ cr * costOpt T inst + err T

/-- Definitional unfolding of `HasAsymptoticCR`. -/
theorem hasAsymptoticCR_def {ι : ℕ → Type*} (costAlg costOpt : ∀ T : ℕ, ι T → ℝ) (cr : ℝ) :
    HasAsymptoticCR costAlg costOpt cr =
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ ⦃T : ℕ⦄, 1 ≤ T → ∀ inst : ι T, costAlg T inst ≤ cr * costOpt T inst + err T) := by rfl

/-- Characterization of `HasAsymptoticCR`. -/
@[simp, grind =]
theorem hasAsymptoticCR_iff {ι : ℕ → Type*} {costAlg costOpt : ∀ T : ℕ, ι T → ℝ} {cr : ℝ} :
    HasAsymptoticCR costAlg costOpt cr ↔
      ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ ⦃T : ℕ⦄, 1 ≤ T → ∀ inst : ι T, costAlg T inst ≤ cr * costOpt T inst + err T := by rfl

end CumulativeCost

end Papers.arxiv_2411_08355

end
