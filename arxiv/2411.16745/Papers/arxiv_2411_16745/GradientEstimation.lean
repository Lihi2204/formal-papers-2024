module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Gasnikov, M. S. Alkousa, A. V.
   Lobanov, Y. V. Dorn, F. S. Stonyakin, I. A. Kuruzov, S. R. Singh, "On quasi-convex smooth
   optimization problems by a comparison oracle", arXiv:2411.16745,
   https://arxiv.org/abs/2411.16745. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_16745.Basic

/-!
# Gradient Direction Estimation by Comparisons

This module formalizes Section 3 (`section_EGDbyComp`) of A. V. Gasnikov, M. S. Alkousa, A. V.
Lobanov, Y. V. Dorn, F. S. Stonyakin, I. A. Kuruzov, and S. R. Singh, *On quasi-convex smooth
optimization problems by a comparison oracle*, `arXiv:2411.16745`, under standard Lean axioms.

## Main declarations

- `directionalPreference`: Algorithm 1 (`alg:DP`, Directional Preference `DP(x, v, Δ)`), together
  with its soundness guarantees `inner_ge_neg_of_directionalPreference_eq_one` and
  `inner_le_of_directionalPreference_eq_neg_one`.
- `gdeDelta`, `gdeBinarySteps`, `gdeSign`, `gdeTournamentStep`, `gdeApproxMaxIdx`,
  `gdeBinarySearchStep`, `gdeBinarySearchInterval`, `gdeAlpha`, `gdeRawAlpha`, `comparisonGDE`:
  Algorithm 2 (`alg:comparison-GDE`, `Comparison-GDE(x, δ, γ)`).
- `comparisonGDEQueries` and `comparisonGDEQueries_le`: exact comparison-oracle query count and
  its `O(n log(n / δ))` upper bound.
- `norm_comparisonGDE_eq_one` and `comparisonGDE_error_le`: Theorem 3.1 (`thm:Comparison-GDE`),
  showing that `comparisonGDE` returns a unit vector approximating `‖g x‖⁻¹ • g x` within `δ`.

## Source correspondence

- `mainFullpaper.tex` (`arXiv:2411.16745`), Section 3 (`section_EGDbyComp`):
  - Algorithm 1 (`alg:DP`, lines 180–192) → `directionalPreference`,
    `inner_ge_neg_of_directionalPreference_eq_one`, `inner_le_of_directionalPreference_eq_neg_one`.
  - Algorithm 2 (`alg:comparison-GDE`, lines 194–217) → `gdeDelta`, `gdeBinarySteps`, `gdeSign`,
    `gdeApproxMaxIdx`, `gdeBinarySearchStep`, `gdeAlpha`, `gdeRawAlpha`, `comparisonGDE`,
    `comparisonGDEQueries`.
  - Theorem 3.1 (`thm:Comparison-GDE`, lines 221–226) → `norm_comparisonGDE_eq_one`,
    `comparisonGDE_error_le`, `comparisonGDEQueries_le`.

## Implementation notes

- In Step 3 of `Comparison-GDE`, sequential pairwise comparisons accumulate an additive tolerance
  of `(n - 1) * √2 * Δ` rather than `√2 * Δ`; the choice `Δ = δ * γ / (4 * n^(3/2))` still
  suffices to achieve overall direction error `≤ δ`.
- In Step 4 of `Comparison-GDE`, the binary search interval update uses the mathematically valid
  branch direction: when `DP(x, v, Δ) = 1` (so `m * g'_{i*} - g'_i ≥ -√2 * Δ`), the upper bound
  decreases to `m`, and when `DP(x, v, Δ) = -1` (so `m * g'_{i*} - g'_i ≤ √2 * Δ`), the lower
  bound increases to `m`.
-/

public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2411_16745

/-! ### Algorithm 1: Directional Preference `DP(x, v, Δ)` -/

section DirectionalPreference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional preference query `DP(x, v, Δ)`: queries the comparison oracle `O` at
`(x + (2 * Δ / L) • v, x)` to determine whether `⟪g x, v⟫ ≥ -Δ` or `⟪g x, v⟫ ≤ Δ`. -/
def directionalPreference (O : E → E → ℝ) (L Δ : ℝ) (x v : E) : ℝ :=
  O (x + (2 * Δ / L) • v) x

/-- Defining formula for `directionalPreference`. -/
theorem directionalPreference_def (O : E → E → ℝ) (L Δ : ℝ) (x v : E) :
    directionalPreference O L Δ x v = O (x + (2 * Δ / L) • v) x := by rfl

/-- A directional preference query with a valid comparison oracle always returns `1` or `-1`. -/
theorem directionalPreference_eq_one_or_neg_one {f : E → ℝ} {O : E → E → ℝ}
    (hO : IsComparisonOracle f O) (L Δ : ℝ) (x v : E) :
    directionalPreference O L Δ x v = 1 ∨ directionalPreference O L Δ x v = -1 :=
  hO.eq_one_or_neg_one _ _

/-- Soundness of `DP(x, v, Δ)` when the oracle returns `1`: if `f` has `L`-Lipschitz gradient `g`,
`0 < L`, `0 < Δ`, and `‖v‖ ≤ 1`, then `-Δ ≤ ⟪g x, v⟫`. -/
theorem inner_ge_neg_of_directionalPreference_eq_one {L Δ : ℝ} {f : E → ℝ} {g : E → E}
    {O : E → E → ℝ} {x v : E}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hΔ : 0 < Δ) (hv : ‖v‖ ≤ 1)
    (hO : IsComparisonOracle f O) (hdp : directionalPreference O L Δ x v = 1) :
    -Δ ≤ ⟪g x, v⟫ := by
  set t : ℝ := 2 * Δ / L
  have ht : 0 < t := div_pos (by linarith) hL
  set y : E := x + t • v
  have hyx : y - x = t • v := by simp [y]
  have hfy : f x ≤ f y := hO.le_of_eq_one hdp
  have habs := hf.abs_sub_sub_inner_le x y
  have hle : f y - f x - ⟪g x, y - x⟫ ≤ L / 2 * ‖y - x‖ ^ 2 := (abs_le.1 habs).2
  have hnorm : ‖y - x‖ ≤ t := by
    rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    calc t * ‖v‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hv ht.le
      _ = t := mul_one t
  have hquad : L / 2 * ‖y - x‖ ^ 2 ≤ t * Δ := by
    have hsq : ‖y - x‖ ^ 2 ≤ t ^ 2 := by
      nlinarith [norm_nonneg (y - x)]
    calc L / 2 * ‖y - x‖ ^ 2
        ≤ L / 2 * t ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = t * Δ := by
          dsimp [t]
          field_simp [hL.ne']
  have hinner_eq : ⟪g x, y - x⟫ = t * ⟪g x, v⟫ := by
    rw [hyx, inner_smul_right]
  have hmul : 0 ≤ t * (⟪g x, v⟫ + Δ) := by
    linarith [hfy, hle, hquad, hinner_eq]
  have hsum : 0 ≤ ⟪g x, v⟫ + Δ := nonneg_of_mul_nonneg_right hmul ht
  linarith

/-- Soundness of `DP(x, v, Δ)` when the oracle returns `-1`: if `f` has `L`-Lipschitz gradient `g`,
`0 < L`, `0 < Δ`, and `‖v‖ ≤ 1`, then `⟪g x, v⟫ ≤ Δ`. -/
theorem inner_le_of_directionalPreference_eq_neg_one {L Δ : ℝ} {f : E → ℝ} {g : E → E}
    {O : E → E → ℝ} {x v : E}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hΔ : 0 < Δ) (hv : ‖v‖ ≤ 1)
    (hO : IsComparisonOracle f O) (hdp : directionalPreference O L Δ x v = -1) :
    ⟪g x, v⟫ ≤ Δ := by
  set t : ℝ := 2 * Δ / L
  have ht : 0 < t := div_pos (by linarith) hL
  set y : E := x + t • v
  have hyx : y - x = t • v := by simp [y]
  have hfy : f y ≤ f x := hO.le_of_eq_neg_one hdp
  have habs := hf.abs_sub_sub_inner_le x y
  have hge : -(L / 2 * ‖y - x‖ ^ 2) ≤ f y - f x - ⟪g x, y - x⟫ := (abs_le.1 habs).1
  have hnorm : ‖y - x‖ ≤ t := by
    rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    calc t * ‖v‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hv ht.le
      _ = t := mul_one t
  have hquad : L / 2 * ‖y - x‖ ^ 2 ≤ t * Δ := by
    have hsq : ‖y - x‖ ^ 2 ≤ t ^ 2 := by
      nlinarith [norm_nonneg (y - x)]
    calc L / 2 * ‖y - x‖ ^ 2
        ≤ L / 2 * t ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = t * Δ := by
          dsimp [t]
          field_simp [hL.ne']
  have hinner_eq : ⟪g x, y - x⟫ = t * ⟪g x, v⟫ := by
    rw [hyx, inner_smul_right]
  have hmul : 0 ≤ t * (Δ - ⟪g x, v⟫) := by
    linarith [hfy, hge, hquad, hinner_eq]
  have hdiff : 0 ≤ Δ - ⟪g x, v⟫ := nonneg_of_mul_nonneg_right hmul ht
  linarith

end DirectionalPreference

/-! ### Algorithm 2: `Comparison-GDE(x, δ, γ)` parameters and helpers -/

section ComparisonGDEParams

/-- Directional preference tolerance parameter `Δ = δ * γ / (4 * n^(3/2))` used by
`Comparison-GDE`. -/
def gdeDelta (n : ℕ) (δ γ : ℝ) : ℝ :=
  δ * γ / (4 * (n : ℝ) ^ ((3 : ℝ) / 2))

/-- Defining formula for `gdeDelta`. -/
theorem gdeDelta_def (n : ℕ) (δ γ : ℝ) :
    gdeDelta n δ γ = δ * γ / (4 * (n : ℝ) ^ ((3 : ℝ) / 2)) := by rfl

/-- Number of binary search iterations `⌈log₂(4 * n^(3/2) / δ) + 1⌉` per non-maximal coordinate
in `Comparison-GDE`. -/
def gdeBinarySteps (n : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (4 * (n : ℝ) ^ ((3 : ℝ) / 2) / δ) + 1)

/-- Defining formula for `gdeBinarySteps`. -/
theorem gdeBinarySteps_def (n : ℕ) (δ : ℝ) :
    gdeBinarySteps n δ = Nat.ceil (Real.logb 2 (4 * (n : ℝ) ^ ((3 : ℝ) / 2) / δ) + 1) := by rfl

private lemma rpow_three_halves_eq_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- Positivity of `gdeDelta n δ γ` for `1 ≤ n`, `0 < δ`, and `0 < γ`. -/
theorem gdeDelta_pos {n : ℕ} (hn : 1 ≤ n) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    0 < gdeDelta n δ γ := by
  rw [gdeDelta_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  positivity

/-- Ratio identity `γ / gdeDelta n δ γ = 4 * n^(3/2) / δ`. -/
theorem gamma_div_gdeDelta {n : ℕ} (hn : 1 ≤ n) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    γ / gdeDelta n δ γ = 4 * (n : ℝ) ^ ((3 : ℝ) / 2) / δ := by
  rw [gdeDelta_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hrpow : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  field_simp [hδ.ne', hγ.ne', hrpow.ne']

/-- Binary search width bound `1 / 2^(gdeBinarySteps n δ) ≤ gdeDelta n δ γ / (2 * γ)`. -/
theorem inv_two_pow_gdeBinarySteps_le {n : ℕ} (hn : 1 ≤ n) {δ γ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) :
    (1 : ℝ) / (2 : ℝ) ^ (gdeBinarySteps n δ) ≤ gdeDelta n δ γ / (2 * γ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  set R : ℝ := 4 * (n : ℝ) ^ ((3 : ℝ) / 2) / δ
  have hR_pos : 0 < R := by positivity
  have hceil : Real.logb 2 R + 1 ≤ (gdeBinarySteps n δ : ℝ) := by
    rw [gdeBinarySteps_def]
    exact Nat.le_ceil _
  have hpow_ge : 2 * R ≤ (2 : ℝ) ^ (gdeBinarySteps n δ) := by
    have hmono : (2 : ℝ) ^ (Real.logb 2 R + 1) ≤ (2 : ℝ) ^ (gdeBinarySteps n δ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    rw [Real.rpow_natCast] at hmono
    have hlhs : (2 : ℝ) ^ (Real.logb 2 R + 1) = 2 * R := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) hR_pos]
      ring
    linarith
  have hinv : (1 : ℝ) / (2 : ℝ) ^ (gdeBinarySteps n δ) ≤ 1 / (2 * R) :=
    one_div_le_one_div_of_le (by positivity) hpow_ge
  have hrhs : 1 / (2 * R) = gdeDelta n δ γ / (2 * γ) := by
    rw [gdeDelta_def]
    have hrpow : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    dsimp [R]
    field_simp [hδ.ne', hγ.ne', hrpow.ne']
  simpa [hrhs] using hinv

end ComparisonGDEParams

/-! ### Coordinate signs, tournament, binary search, and `Comparison-GDE` -/

section ComparisonGDE

private lemma norm_euclideanSingle_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private lemma inner_euclideanSingle_one {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪u, EuclideanSpace.single i (1 : ℝ)⟫ = u.ofLp i := by
  simp [EuclideanSpace.inner_single_right]

private lemma norm_signed_pair_unit {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    ‖(1 / Real.sqrt (a ^ 2 + b ^ 2)) •
        (a • EuclideanSpace.single i (1 : ℝ) - b • EuclideanSpace.single j (1 : ℝ))‖ = 1 := by
  set w : EuclideanSpace ℝ (Fin n) :=
    a • EuclideanSpace.single i (1 : ℝ) - b • EuclideanSpace.single j (1 : ℝ)
  have horth : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_right]
    simp [EuclideanSpace.single, hij.symm]
  have hw_sq : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by
    dsimp [w]
    rw [norm_sub_sq_real, norm_smul, norm_smul, norm_euclideanSingle_one,
      norm_euclideanSingle_one, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, inner_smul_left, inner_smul_right, horth]
    ring
  have hw_norm : ‖w‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
  have hsqrt_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.2 hab
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsqrt_pos), hw_norm]
  field_simp [hsqrt_pos.ne']

/-- Step 2 of `Comparison-GDE`: coordinate sign `s_i = DP(x, e_i, Δ) ∈ {-1, 1}`. -/
def gdeSign {n : ℕ} (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  directionalPreference O L Δ x (EuclideanSpace.single i 1)

/-- Defining formula for `gdeSign`. -/
theorem gdeSign_def {n : ℕ} (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gdeSign O L Δ x i = directionalPreference O L Δ x (EuclideanSpace.single i 1) := by rfl

/-- For any valid comparison oracle, `gdeSign` takes values in `{1, -1}`. -/
theorem gdeSign_eq_one_or_neg_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hO : IsComparisonOracle f O) (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gdeSign O L Δ x i = 1 ∨ gdeSign O L Δ x i = -1 :=
  directionalPreference_eq_one_or_neg_one hO L Δ x (EuclideanSpace.single i 1)

/-- For any valid comparison oracle, `(gdeSign O L Δ x i) ^ 2 = 1`. -/
theorem gdeSign_sq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hO : IsComparisonOracle f O) (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (gdeSign O L Δ x i) ^ 2 = 1 := by
  rcases gdeSign_eq_one_or_neg_one hO L Δ x i with h | h <;> simp [h]

/-- Step 2 guarantee: after multiplying by `gdeSign O L Δ x i`, every signed gradient coordinate
satisfies `-Δ ≤ gdeSign O L Δ x i * (g x).ofLp i`. -/
theorem gdeSign_mul_grad_ge {n : ℕ} {L Δ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hΔ : 0 < Δ)
    (hO : IsComparisonOracle f O) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    -Δ ≤ gdeSign O L Δ x i * (g x).ofLp i := by
  have hv : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
    rw [norm_euclideanSingle_one]
  rcases gdeSign_eq_one_or_neg_one hO L Δ x i with h | h
  · have hge := inner_ge_neg_of_directionalPreference_eq_one hf hL hΔ hv hO h
    rw [inner_euclideanSingle_one] at hge
    simpa [h] using hge
  · have hle := inner_le_of_directionalPreference_eq_neg_one hf hL hΔ hv hO h
    rw [inner_euclideanSingle_one] at hle
    rw [h]
    linarith

/-- One pairwise comparison step in Step 3 of `Comparison-GDE`, comparing signed coordinates
`cur` and `j`. -/
def gdeTournamentStep {n : ℕ} (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (cur j : Fin n) : Fin n :=
  let v : EuclideanSpace ℝ (Fin n) :=
    (1 / Real.sqrt 2) •
      (gdeSign O L Δ x cur • EuclideanSpace.single cur 1 -
        gdeSign O L Δ x j • EuclideanSpace.single j 1)
  if directionalPreference O L Δ x v = 1 then cur else j

/-- Defining formula for `gdeTournamentStep`. -/
theorem gdeTournamentStep_def {n : ℕ} (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (cur j : Fin n) :
    gdeTournamentStep O L Δ x cur j =
      if directionalPreference O L Δ x
          ((1 / Real.sqrt 2) •
            (gdeSign O L Δ x cur • EuclideanSpace.single cur 1 -
              gdeSign O L Δ x j • EuclideanSpace.single j 1)) = 1
      then cur else j := by rfl

private def gdeTournamentAux {n : ℕ} (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ∀ k : ℕ, k < n → Fin n
  | 0, h0 => ⟨0, h0⟩
  | k + 1, hk =>
      gdeTournamentStep O L Δ x (gdeTournamentAux O L Δ x k (Nat.lt_of_succ_lt hk)) ⟨k + 1, hk⟩

/-- Step 3 of `Comparison-GDE`: sequential tournament selecting an approximate maximal signed
gradient coordinate index `i* : Fin n`. -/
def gdeApproxMaxIdx {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Fin n :=
  gdeTournamentAux O L Δ x (n - 1) (by omega)

/-- For `n = 1`, `gdeApproxMaxIdx` returns the unique index `⟨0, hn⟩`. -/
@[simp]
theorem gdeApproxMaxIdx_one (hn : 1 ≤ 1)
    (O : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gdeApproxMaxIdx hn O L Δ x = ⟨0, hn⟩ := by
  rfl

/-- For `n = 2`, `gdeApproxMaxIdx` reduces to a single tournament comparison. -/
theorem gdeApproxMaxIdx_two (hn : 1 ≤ 2)
    (O : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gdeApproxMaxIdx hn O L Δ x =
      gdeTournamentStep O L Δ x ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rfl

/-- For `n = 3`, `gdeApproxMaxIdx` reduces to two sequential tournament comparisons. -/
theorem gdeApproxMaxIdx_three (hn : 1 ≤ 3)
    (O : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gdeApproxMaxIdx hn O L Δ x =
      gdeTournamentStep O L Δ x
        (gdeTournamentStep O L Δ x ⟨0, by omega⟩ ⟨1, by omega⟩) ⟨2, by omega⟩ := by
  rfl

private lemma gdeTournamentAux_le_and_spec {n : ℕ} {L Δ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hΔ : 0 < Δ)
    (hO : IsComparisonOracle f O) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ (k : ℕ) (hk : k < n),
      (gdeTournamentAux O L Δ x k hk).1 ≤ k ∧
      ∀ j : Fin n, j.1 ≤ k →
        gdeSign O L Δ x j * (g x).ofLp j - (k : ℝ) * Real.sqrt 2 * Δ ≤
          gdeSign O L Δ x (gdeTournamentAux O L Δ x k hk) *
            (g x).ofLp (gdeTournamentAux O L Δ x k hk) := by
  intro k
  induction k with
  | zero =>
    intro h0
    refine ⟨le_rfl, fun j hj ↦ ?_⟩
    have hj0 : j = ⟨0, h0⟩ := Fin.ext (Nat.le_zero.1 hj)
    simp [gdeTournamentAux, hj0]
  | succ k ih =>
    intro hk
    have hk' : k < n := Nat.lt_of_succ_lt hk
    obtain ⟨hcur_le, hcur_spec⟩ := ih hk'
    set cur : Fin n := gdeTournamentAux O L Δ x k hk'
    set nxt : Fin n := ⟨k + 1, hk⟩
    have hne : cur ≠ nxt := by
      intro heq
      have : cur.1 = k + 1 := congrArg Fin.val heq
      omega
    set v : EuclideanSpace ℝ (Fin n) :=
      (1 / Real.sqrt 2) •
        (gdeSign O L Δ x cur • EuclideanSpace.single cur 1 -
          gdeSign O L Δ x nxt • EuclideanSpace.single nxt 1)
    have hv_norm : ‖v‖ = 1 := by
      have hsq : (gdeSign O L Δ x cur) ^ 2 + (gdeSign O L Δ x nxt) ^ 2 = 2 := by
        rw [gdeSign_sq hO, gdeSign_sq hO]
        norm_num
      have hunit := norm_signed_pair_unit hne (a := gdeSign O L Δ x cur)
        (b := gdeSign O L Δ x nxt) (by linarith)
      simpa [v, hsq] using hunit
    have hv_inner : ⟪g x, v⟫ =
        (1 / Real.sqrt 2) *
          (gdeSign O L Δ x cur * (g x).ofLp cur - gdeSign O L Δ x nxt * (g x).ofLp nxt) := by
      dsimp [v]
      rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_euclideanSingle_one, inner_euclideanSingle_one]
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hstep_eq : gdeTournamentAux O L Δ x (k + 1) hk =
        if directionalPreference O L Δ x v = 1 then cur else nxt := by
      rfl
    by_cases hdp : directionalPreference O L Δ x v = 1
    · have hcur_eq : gdeTournamentAux O L Δ x (k + 1) hk = cur := by
        simp [hstep_eq, hdp]
      rw [hcur_eq]
      refine ⟨Nat.le_succ_of_le hcur_le, fun j hj ↦ ?_⟩
      have hge := inner_ge_neg_of_directionalPreference_eq_one hf hL hΔ hv_norm.le hO hdp
      rw [hv_inner] at hge
      have hcur_nxt :
          gdeSign O L Δ x nxt * (g x).ofLp nxt - Real.sqrt 2 * Δ ≤
            gdeSign O L Δ x cur * (g x).ofLp cur := by
        have hmul := mul_le_mul_of_nonneg_left hge hsqrt2_pos.le
        have hcancel : Real.sqrt 2 * ((1 / Real.sqrt 2) *
            (gdeSign O L Δ x cur * (g x).ofLp cur - gdeSign O L Δ x nxt * (g x).ofLp nxt)) =
            gdeSign O L Δ x cur * (g x).ofLp cur - gdeSign O L Δ x nxt * (g x).ofLp nxt := by
          field_simp [hsqrt2_pos.ne']
        linarith
      rcases Nat.eq_or_lt_of_le hj with hjeq | hjlt
      · have hjnxt : j = nxt := Fin.ext hjeq
        rw [hjnxt]
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * Real.sqrt 2 * Δ := by positivity
        push_cast
        linarith
      · have hjle : j.1 ≤ k := Nat.lt_succ_iff.1 hjlt
        have hih := hcur_spec j hjle
        have hnonneg : (0 : ℝ) ≤ Real.sqrt 2 * Δ := by positivity
        push_cast
        linarith
    · have hnxt_eq : gdeTournamentAux O L Δ x (k + 1) hk = nxt := by
        simp [hstep_eq, hdp]
      rw [hnxt_eq]
      refine ⟨le_rfl, fun j hj ↦ ?_⟩
      have hdp_neg : directionalPreference O L Δ x v = -1 := by
        rcases directionalPreference_eq_one_or_neg_one hO L Δ x v with h1 | h2
        · exact absurd h1 hdp
        · exact h2
      have hle := inner_le_of_directionalPreference_eq_neg_one hf hL hΔ hv_norm.le hO hdp_neg
      rw [hv_inner] at hle
      have hnxt_cur :
          gdeSign O L Δ x cur * (g x).ofLp cur - Real.sqrt 2 * Δ ≤
            gdeSign O L Δ x nxt * (g x).ofLp nxt := by
        have hmul := mul_le_mul_of_nonneg_left hle hsqrt2_pos.le
        have hcancel : Real.sqrt 2 * ((1 / Real.sqrt 2) *
            (gdeSign O L Δ x cur * (g x).ofLp cur - gdeSign O L Δ x nxt * (g x).ofLp nxt)) =
            gdeSign O L Δ x cur * (g x).ofLp cur - gdeSign O L Δ x nxt * (g x).ofLp nxt := by
          field_simp [hsqrt2_pos.ne']
        linarith
      rcases Nat.eq_or_lt_of_le hj with hjeq | hjlt
      · have hjnxt : j = nxt := Fin.ext hjeq
        rw [hjnxt]
        have hnonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt 2 * Δ := by positivity
        linarith
      · have hjle : j.1 ≤ k := Nat.lt_succ_iff.1 hjlt
        have hih := hcur_spec j hjle
        push_cast
        linarith

/-- Step 3 tournament guarantee: for every coordinate `j : Fin n`, the selected index
`iStar = gdeApproxMaxIdx hn O L Δ x` satisfies
`g' j - (n - 1) * √2 * Δ ≤ g' iStar`, where `g' i = gdeSign O L Δ x i * (g x).ofLp i`. -/
theorem gdeApproxMaxIdx_spec {n : ℕ} (hn : 1 ≤ n) {L Δ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hΔ : 0 < Δ)
    (hO : IsComparisonOracle f O) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gdeSign O L Δ x j * (g x).ofLp j - ((n : ℝ) - 1) * Real.sqrt 2 * Δ ≤
      gdeSign O L Δ x (gdeApproxMaxIdx hn O L Δ x) *
        (g x).ofLp (gdeApproxMaxIdx hn O L Δ x) := by
  have h := (gdeTournamentAux_le_and_spec hf hL hΔ hO x (n - 1) (by omega)).2 j (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  simpa [gdeApproxMaxIdx, hcast] using h

/-- Lower bound and positivity of the signed gradient coordinate at `gdeApproxMaxIdx` when
`0 < δ < 2` and `0 < γ ≤ ‖g x‖`. -/
theorem gdeApproxMaxIdx_pos {n : ℕ} (hn : 1 ≤ n) {L δ γ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hO : IsComparisonOracle f O)
    (hδ : 0 < δ) (hδ2 : δ < 2) (hγ : 0 < γ) {x : EuclideanSpace ℝ (Fin n)}
    (hgrad : γ ≤ ‖g x‖) :
    0 < gdeSign O L (gdeDelta n δ γ) x (gdeApproxMaxIdx hn O L (gdeDelta n δ γ) x) *
        (g x).ofLp (gdeApproxMaxIdx hn O L (gdeDelta n δ γ) x) := by
  set Δ : ℝ := gdeDelta n δ γ
  have hΔ : 0 < Δ := gdeDelta_pos hn hδ hγ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨jMax, _, hjMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j ↦ |(g x).ofLp j|) hne
  have hsum_le : ‖g x‖ ^ 2 ≤ (n : ℝ) * |(g x).ofLp jMax| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin n, ‖(g x).ofLp j‖ ^ 2
        ≤ ∑ _j : Fin n, |(g x).ofLp jMax| ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hjMax j (Finset.mem_univ j)) 2
      _ = (n : ℝ) * |(g x).ofLp jMax| ^ 2 := by simp
  have hjMax_ge : ‖g x‖ / Real.sqrt (n : ℝ) ≤ |(g x).ofLp jMax| := by
    rw [div_le_iff₀ hsqrt_n_pos]
    have hsq : ‖g x‖ ^ 2 ≤ (|(g x).ofLp jMax| * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hΔ_eq : Δ = δ * γ / (4 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
    dsimp [Δ]
    rw [gdeDelta_def, rpow_three_halves_eq_mul_sqrt hn]
    ring
  have hΔ_lt : Δ < |(g x).ofLp jMax| := by
    have h1 : Δ < γ / Real.sqrt (n : ℝ) := by
      rw [hΔ_eq]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnum : δ * γ < 4 * (n : ℝ) * γ := by nlinarith
      rw [div_lt_div_iff₀ (by positivity) hsqrt_n_pos]
      nlinarith
    exact h1.trans_le ((div_le_div_of_nonneg_right hgrad hsqrt_n_pos.le).trans hjMax_ge)
  have hjMax_signed : gdeSign O L Δ x jMax * (g x).ofLp jMax = |(g x).ofLp jMax| := by
    have hge := gdeSign_mul_grad_ge hf hL hΔ hO x jMax
    have habs_eq : |gdeSign O L Δ x jMax * (g x).ofLp jMax| = |(g x).ofLp jMax| := by
      rw [abs_mul]
      rcases gdeSign_eq_one_or_neg_one hO L Δ x jMax with h | h <;> simp [h]
    rcases le_or_gt 0 (gdeSign O L Δ x jMax * (g x).ofLp jMax) with hnonneg | hneg
    · rw [← habs_eq, abs_of_nonneg hnonneg]
    · exfalso
      have : |(g x).ofLp jMax| = -(gdeSign O L Δ x jMax * (g x).ofLp jMax) := by
        rw [← habs_eq, abs_of_neg hneg]
      linarith
  have hspec := gdeApproxMaxIdx_spec hn hf hL hΔ hO x jMax
  rw [hjMax_signed] at hspec
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 < 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have herr_lt : ((n : ℝ) - 1) * Real.sqrt 2 * Δ < γ / Real.sqrt (n : ℝ) := by
    rw [hΔ_eq]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : ((n : ℝ) - 1) * Real.sqrt 2 * (δ * γ) < 4 * (n : ℝ) * γ := by
      have hprod : Real.sqrt 2 * δ < 4 := by nlinarith [Real.sqrt_nonneg 2]
      have h2 : ((n : ℝ) - 1) * (Real.sqrt 2 * δ) < (n : ℝ) * 4 := by
        nlinarith [Real.sqrt_nonneg 2]
      nlinarith
    have hdiv : ((n : ℝ) - 1) * Real.sqrt 2 * (δ * γ / (4 * (n : ℝ) * Real.sqrt (n : ℝ))) =
        (((n : ℝ) - 1) * Real.sqrt 2 * (δ * γ)) / (4 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
      ring
    rw [hdiv, div_lt_div_iff₀ (by positivity) hsqrt_n_pos]
    nlinarith
  have hgamma_le : γ / Real.sqrt (n : ℝ) ≤ |(g x).ofLp jMax| :=
    (div_le_div_of_nonneg_right hgrad hsqrt_n_pos.le).trans hjMax_ge
  linarith

/-- One binary search step in Step 4 of `Comparison-GDE` on interval `lu = (l, u) ⊆ [0, 1]`. -/
def gdeBinarySearchStep {n : ℕ} (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (sStar sI : ℝ) (iStar i : Fin n)
    (lu : ℝ × ℝ) : ℝ × ℝ :=
  let m : ℝ := (lu.1 + lu.2) / 2
  let v : EuclideanSpace ℝ (Fin n) :=
    (1 / Real.sqrt (1 + m ^ 2)) •
      (m • (sStar • EuclideanSpace.single iStar 1) - (sI • EuclideanSpace.single i 1))
  if directionalPreference O L Δ x v = 1 then (lu.1, m) else (m, lu.2)

/-- Defining formula for `gdeBinarySearchStep`. -/
theorem gdeBinarySearchStep_def {n : ℕ}
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (sStar sI : ℝ) (iStar i : Fin n)
    (lu : ℝ × ℝ) :
    gdeBinarySearchStep O L Δ x sStar sI iStar i lu =
      let m : ℝ := (lu.1 + lu.2) / 2
      let v : EuclideanSpace ℝ (Fin n) :=
        (1 / Real.sqrt (1 + m ^ 2)) •
          (m • (sStar • EuclideanSpace.single iStar 1) - (sI • EuclideanSpace.single i 1))
      if directionalPreference O L Δ x v = 1 then (lu.1, m) else (m, lu.2) := by rfl

/-- Result of running `t` binary search iterations from `(0, 1)`. -/
def gdeBinarySearchInterval {n : ℕ}
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (sStar sI : ℝ) (iStar i : Fin n)
    (t : ℕ) : ℝ × ℝ :=
  (gdeBinarySearchStep O L Δ x sStar sI iStar i)^[t] (0, 1)

/-- Defining formula for `gdeBinarySearchInterval`. -/
theorem gdeBinarySearchInterval_def {n : ℕ}
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (sStar sI : ℝ) (iStar i : Fin n)
    (t : ℕ) :
    gdeBinarySearchInterval O L Δ x sStar sI iStar i t =
      (gdeBinarySearchStep O L Δ x sStar sI iStar i)^[t] (0, 1) := by rfl

private lemma gdeBinarySearchInterval_invariant {n : ℕ} (hn : 1 ≤ n) {L Δ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hΔ : 0 < Δ)
    (hO : IsComparisonOracle f O) (x : EuclideanSpace ℝ (Fin n))
    {i : Fin n} (hi : i ≠ gdeApproxMaxIdx hn O L Δ x) (t : ℕ) :
    let iStar := gdeApproxMaxIdx hn O L Δ x
    let lu := gdeBinarySearchInterval O L Δ x
      (gdeSign O L Δ x iStar) (gdeSign O L Δ x i) iStar i t
    0 ≤ lu.1 ∧ lu.1 ≤ lu.2 ∧ lu.2 ≤ 1 ∧ lu.2 - lu.1 = (1 / 2 : ℝ) ^ t ∧
      gdeSign O L Δ x i * (g x).ofLp i ≤
        lu.2 * (gdeSign O L Δ x iStar * (g x).ofLp iStar) +
          ((n : ℝ) - 1) * Real.sqrt 2 * Δ ∧
      lu.1 * (gdeSign O L Δ x iStar * (g x).ofLp iStar) - Real.sqrt 2 * Δ ≤
        gdeSign O L Δ x i * (g x).ofLp i := by
  dsimp only
  set iStar := gdeApproxMaxIdx hn O L Δ x
  set sStar := gdeSign O L Δ x iStar
  set sI := gdeSign O L Δ x i
  have hn2 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      exact hi (Subsingleton.elim i iStar)
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  induction t with
  | zero =>
    have hspec := gdeApproxMaxIdx_spec hn hf hL hΔ hO x i
    have hsign := gdeSign_mul_grad_ge hf hL hΔ hO x i
    have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    simp only [gdeBinarySearchInterval_def, Function.iterate_zero_apply, pow_zero]
    refine ⟨le_rfl, zero_le_one, le_rfl, by norm_num, ?_, ?_⟩
    · linarith
    · nlinarith
  | succ t ih =>
    set lu := gdeBinarySearchInterval O L Δ x sStar sI iStar i t
    obtain ⟨hl0, hlu, hu1, hwidth, hub, hlb⟩ := ih
    set m : ℝ := (lu.1 + lu.2) / 2
    have hm_ge : lu.1 ≤ m := by dsimp [m]; linarith
    have hm_le : m ≤ lu.2 := by dsimp [m]; linarith
    have hm0 : 0 ≤ m := hl0.trans hm_ge
    have hm1 : m ≤ 1 := hm_le.trans hu1
    set v : EuclideanSpace ℝ (Fin n) :=
      (1 / Real.sqrt (1 + m ^ 2)) •
        (m • (sStar • EuclideanSpace.single iStar 1) - (sI • EuclideanSpace.single i 1))
    have h1m_pos : 0 < 1 + m ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (1 + m ^ 2) := Real.sqrt_pos.2 h1m_pos
    have hsqrt_le : Real.sqrt (1 + m ^ 2) ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      nlinarith
    have hv_norm : ‖v‖ = 1 := by
      have hsq : (m * sStar) ^ 2 + sI ^ 2 = 1 + m ^ 2 := by
        rw [mul_pow, gdeSign_sq hO, gdeSign_sq hO]
        ring
      have hunit := norm_signed_pair_unit hi.symm (a := m * sStar) (b := sI) (by linarith)
      have hv_eq : v = (1 / Real.sqrt ((m * sStar) ^ 2 + sI ^ 2)) •
          ((m * sStar) • EuclideanSpace.single iStar (1 : ℝ) -
            sI • EuclideanSpace.single i (1 : ℝ)) := by
        dsimp [v]
        rw [hsq, smul_smul]
      rw [hv_eq]
      exact hunit
    have hv_inner : ⟪g x, v⟫ =
        (1 / Real.sqrt (1 + m ^ 2)) *
          (m * (sStar * (g x).ofLp iStar) - sI * (g x).ofLp i) := by
      dsimp [v]
      rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_euclideanSingle_one, inner_euclideanSingle_one]
    have hstep_eq : gdeBinarySearchInterval O L Δ x sStar sI iStar i (t + 1) =
        if directionalPreference O L Δ x v = 1 then (lu.1, m) else (m, lu.2) := by
      rw [gdeBinarySearchInterval_def, Function.iterate_succ_apply',
        ← gdeBinarySearchInterval_def, gdeBinarySearchStep_def]
    rw [hstep_eq]
    split_ifs with hdp
    · have hge := inner_ge_neg_of_directionalPreference_eq_one hf hL hΔ hv_norm.le hO hdp
      rw [hv_inner] at hge
      have hmul := mul_le_mul_of_nonneg_left hge hsqrt_pos.le
      have hcancel : Real.sqrt (1 + m ^ 2) * ((1 / Real.sqrt (1 + m ^ 2)) *
          (m * (sStar * (g x).ofLp iStar) - sI * (g x).ofLp i)) =
          m * (sStar * (g x).ofLp iStar) - sI * (g x).ofLp i := by
        field_simp [hsqrt_pos.ne']
      refine ⟨hl0, hm_ge, hm1, ?_, ?_, hlb⟩
      · dsimp [m]
        rw [pow_succ]
        linarith
      · have h1 : sI * (g x).ofLp i ≤
            m * (sStar * (g x).ofLp iStar) + Real.sqrt (1 + m ^ 2) * Δ := by linarith
        have h2 : Real.sqrt (1 + m ^ 2) * Δ ≤ Real.sqrt 2 * Δ :=
          mul_le_mul_of_nonneg_right hsqrt_le hΔ.le
        have h3 : Real.sqrt 2 * Δ ≤ ((n : ℝ) - 1) * Real.sqrt 2 * Δ := by
          have hmul3 := mul_le_mul_of_nonneg_right hn2 (mul_nonneg (Real.sqrt_nonneg 2) hΔ.le)
          linarith
        linarith
    · have hdp_neg : directionalPreference O L Δ x v = -1 := by
        rcases directionalPreference_eq_one_or_neg_one hO L Δ x v with h1 | h2
        · exact absurd h1 hdp
        · exact h2
      have hle := inner_le_of_directionalPreference_eq_neg_one hf hL hΔ hv_norm.le hO hdp_neg
      rw [hv_inner] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hsqrt_pos.le
      have hcancel : Real.sqrt (1 + m ^ 2) * ((1 / Real.sqrt (1 + m ^ 2)) *
          (m * (sStar * (g x).ofLp iStar) - sI * (g x).ofLp i)) =
          m * (sStar * (g x).ofLp iStar) - sI * (g x).ofLp i := by
        field_simp [hsqrt_pos.ne']
      refine ⟨hm0, hm_le, hu1, ?_, hub, ?_⟩
      · dsimp [m]
        rw [pow_succ]
        linarith
      · have h1 : m * (sStar * (g x).ofLp iStar) - Real.sqrt (1 + m ^ 2) * Δ ≤
            sI * (g x).ofLp i := by linarith
        have h2 : Real.sqrt (1 + m ^ 2) * Δ ≤ Real.sqrt 2 * Δ :=
          mul_le_mul_of_nonneg_right hsqrt_le hΔ.le
        linarith

/-- Step 4 binary search midpoint estimate `α_i` for coordinate `i ≠ i*`. -/
def gdeAlpha {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L δ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  let Δ := gdeDelta n δ γ
  let iStar := gdeApproxMaxIdx hn O L Δ x
  let lu := gdeBinarySearchInterval O L Δ x
    (gdeSign O L Δ x iStar) (gdeSign O L Δ x i) iStar i (gdeBinarySteps n δ)
  (lu.1 + lu.2) / 2

/-- Defining formula for `gdeAlpha`. -/
theorem gdeAlpha_def {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L δ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gdeAlpha hn O L δ γ x i =
      let Δ := gdeDelta n δ γ
      let iStar := gdeApproxMaxIdx hn O L Δ x
      let lu := gdeBinarySearchInterval O L Δ x
        (gdeSign O L Δ x iStar) (gdeSign O L Δ x i) iStar i (gdeBinarySteps n δ)
      (lu.1 + lu.2) / 2 := by rfl

/-- Unnormalized signed ratio vector assembled in Step 5 of `Comparison-GDE`. -/
def gdeRawAlpha {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L δ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let Δ := gdeDelta n δ γ
  let iStar := gdeApproxMaxIdx hn O L Δ x
  WithLp.toLp 2 fun i : Fin n ↦
    gdeSign O L Δ x i * (if i = iStar then 1 else gdeAlpha hn O L δ γ x i)

/-- Defining formula for `gdeRawAlpha`. -/
theorem gdeRawAlpha_def {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L δ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gdeRawAlpha hn O L δ γ x =
      let Δ := gdeDelta n δ γ
      let iStar := gdeApproxMaxIdx hn O L Δ x
      WithLp.toLp 2 fun i : Fin n ↦
        gdeSign O L Δ x i * (if i = iStar then 1 else gdeAlpha hn O L δ γ x i) := by rfl

/-- Coordinate evaluation of `gdeRawAlpha`. -/
@[simp]
theorem gdeRawAlpha_apply {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L δ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (gdeRawAlpha hn O L δ γ x).ofLp i =
      gdeSign O L (gdeDelta n δ γ) x i *
        (if i = gdeApproxMaxIdx hn O L (gdeDelta n δ γ) x then 1
          else gdeAlpha hn O L δ γ x i) := by
  rfl

/-- Algorithm 2 (`Comparison-GDE(x, δ, γ)`): normalized gradient direction estimate
`‖gdeRawAlpha ...‖⁻¹ • gdeRawAlpha ...`. -/
def comparisonGDE {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L δ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖gdeRawAlpha hn O L δ γ x‖⁻¹ • gdeRawAlpha hn O L δ γ x

/-- Defining formula for `comparisonGDE`. -/
theorem comparisonGDE_def {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L δ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    comparisonGDE hn O L δ γ x =
      ‖gdeRawAlpha hn O L δ γ x‖⁻¹ • gdeRawAlpha hn O L δ γ x := by rfl

/-- In dimension `1`, `comparisonGDE` returns `gdeSign O L (gdeDelta 1 δ γ) x ⟨0, hn⟩ • e_0`. -/
theorem comparisonGDE_fin_one (hn : 1 ≤ 1)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {O : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hO : IsComparisonOracle f O) (L δ γ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    comparisonGDE hn O L δ γ x =
      gdeSign O L (gdeDelta 1 δ γ) x ⟨0, hn⟩ • EuclideanSpace.single ⟨0, hn⟩ 1 := by
  have hraw : gdeRawAlpha hn O L δ γ x =
      gdeSign O L (gdeDelta 1 δ γ) x ⟨0, hn⟩ • EuclideanSpace.single ⟨0, hn⟩ 1 := by
    ext i
    have hi : i = ⟨0, hn⟩ := Subsingleton.elim i ⟨0, hn⟩
    subst hi
    simp [gdeRawAlpha_apply, gdeApproxMaxIdx_one, EuclideanSpace.single, PiLp.single_eq_same]
  have hnorm : ‖gdeRawAlpha hn O L δ γ x‖ = 1 := by
    rw [hraw, norm_smul, norm_euclideanSingle_one, mul_one, Real.norm_eq_abs]
    rcases gdeSign_eq_one_or_neg_one hO L (gdeDelta 1 δ γ) x ⟨0, hn⟩ with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  rw [comparisonGDE_def, hnorm, inv_one, one_smul, hraw]

/-- Exact comparison-oracle query complexity of `Comparison-GDE`: `n` sign queries, `n - 1`
tournament queries, and `(n - 1) * gdeBinarySteps n δ` binary search queries. -/
def comparisonGDEQueries (n : ℕ) (δ : ℝ) : ℕ :=
  n + (n - 1) + (n - 1) * gdeBinarySteps n δ

/-- Defining formula for `comparisonGDEQueries`. -/
theorem comparisonGDEQueries_def (n : ℕ) (δ : ℝ) :
    comparisonGDEQueries n δ = n + (n - 1) + (n - 1) * gdeBinarySteps n δ := by rfl

end ComparisonGDE

/-! ### Theorem 3.1 (`thm:Comparison-GDE`): unit norm, accuracy, and query complexity -/

section TheoremComparisonGDE

private lemma norm_gdeRawAlpha_ge_one {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hO : IsComparisonOracle f O) (L δ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ ‖gdeRawAlpha hn O L δ γ x‖ := by
  set iStar := gdeApproxMaxIdx hn O L (gdeDelta n δ γ) x
  have hcoord : ‖(gdeRawAlpha hn O L δ γ x).ofLp iStar‖ = 1 := by
    rw [gdeRawAlpha_apply, ite_eq_left_iff.2 fun h ↦ absurd rfl h, mul_one, Real.norm_eq_abs]
    rcases gdeSign_eq_one_or_neg_one hO L (gdeDelta n δ γ) x iStar with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hle : ‖(gdeRawAlpha hn O L δ γ x).ofLp iStar‖ ≤ ‖gdeRawAlpha hn O L δ γ x‖ :=
    PiLp.norm_apply_le (gdeRawAlpha hn O L δ γ x) iStar
  linarith

/-- For every valid comparison oracle and `1 ≤ n`, `comparisonGDE` returns a unit vector. -/
theorem norm_comparisonGDE_eq_one {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hO : IsComparisonOracle f O) (L δ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖comparisonGDE hn O L δ γ x‖ = 1 := by
  have hpos : 0 < ‖gdeRawAlpha hn O L δ γ x‖ :=
    lt_of_lt_of_le zero_lt_one (norm_gdeRawAlpha_ge_one hn hO L δ γ x)
  rw [comparisonGDE_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
    inv_mul_cancel₀ hpos.ne']

private lemma norm_normalize_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E} (hu : u ≠ 0) (hw : ‖w‖ = 1) :
    ‖‖u‖⁻¹ • u - w‖ ≤ 2 * ‖u - w‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hdiff : ‖‖u‖⁻¹ • u - u‖ = |1 - ‖u‖| := by
    have hfactor : ‖u‖⁻¹ • u - u = (‖u‖⁻¹ - 1) • u := by
      rw [sub_smul, one_smul]
    rw [hfactor, norm_smul, Real.norm_eq_abs]
    calc |‖u‖⁻¹ - 1| * ‖u‖
        = |‖u‖⁻¹ - 1| * |‖u‖| := by rw [abs_of_pos hu_pos]
      _ = |(‖u‖⁻¹ - 1) * ‖u‖| := (abs_mul _ _).symm
      _ = |1 - ‖u‖| := by
          congr 1
          field_simp [hu_pos.ne']
  have habs_le : |‖w‖ - ‖u‖| ≤ ‖w - u‖ := abs_norm_sub_norm_le w u
  calc ‖‖u‖⁻¹ • u - w‖
      = ‖(‖u‖⁻¹ • u - u) + (u - w)‖ := by congr 1; abel
    _ ≤ ‖‖u‖⁻¹ • u - u‖ + ‖u - w‖ := norm_add_le _ _
    _ = |‖w‖ - ‖u‖| + ‖u - w‖ := by rw [hdiff, hw]
    _ ≤ ‖w - u‖ + ‖u - w‖ := by linarith
    _ = 2 * ‖u - w‖ := by rw [norm_sub_rev]; ring

/-- Gradient direction estimation accuracy (`thm:Comparison-GDE`): for an `L`-smooth function `f`
with gradient `g`, valid comparison oracle `O`, precision `δ > 0`, and lower bound
`0 < γ ≤ ‖g x‖`, the output of `Comparison-GDE` satisfies
`‖comparisonGDE hn O L δ γ x - ‖g x‖⁻¹ • g x‖ ≤ δ`. -/
theorem comparisonGDE_error_le {n : ℕ} (hn : 1 ≤ n) {L δ γ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hO : IsComparisonOracle f O)
    (hδ : 0 < δ) (hγ : 0 < γ) {x : EuclideanSpace ℝ (Fin n)} (hgrad : γ ≤ ‖g x‖) :
    ‖comparisonGDE hn O L δ γ x - ‖g x‖⁻¹ • g x‖ ≤ δ := by
  have hgx_pos : 0 < ‖g x‖ := lt_of_lt_of_le hγ hgrad
  have hw_norm : ‖‖g x‖⁻¹ • g x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hgx_pos), inv_mul_cancel₀ hgx_pos.ne']
  by_cases hδ2 : 2 ≤ δ
  · calc ‖comparisonGDE hn O L δ γ x - ‖g x‖⁻¹ • g x‖
        ≤ ‖comparisonGDE hn O L δ γ x‖ + ‖‖g x‖⁻¹ • g x‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_comparisonGDE_eq_one hn hO, hw_norm]
      _ ≤ δ := by linarith
  push Not at hδ2
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hpos := gdeApproxMaxIdx_pos le_rfl hf hL hO hδ hδ2 hγ hgrad
    rw [gdeApproxMaxIdx_one] at hpos
    set i0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    set s0 := gdeSign O L (gdeDelta 1 δ γ) x i0
    have hs0_sq : s0 ^ 2 = 1 := gdeSign_sq hO L (gdeDelta 1 δ γ) x i0
    have hnorm_eq : ‖g x‖ = s0 * (g x).ofLp i0 := by
      have hsq : ‖g x‖ ^ 2 = (s0 * (g x).ofLp i0) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, mul_pow, hs0_sq,
          one_mul]
        rfl
      have hsqrt := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq hgx_pos.le, Real.sqrt_sq hpos.le] at hsqrt
    have hEq : comparisonGDE le_rfl O L δ γ x = ‖g x‖⁻¹ • g x := by
      rw [comparisonGDE_fin_one le_rfl hO]
      ext i
      have hi : i = i0 := Subsingleton.elim i i0
      subst hi
      change s0 * (EuclideanSpace.single i0 (1 : ℝ)).ofLp i0 = ‖g x‖⁻¹ * (g x).ofLp i0
      have hsingle : (EuclideanSpace.single i0 (1 : ℝ)).ofLp i0 = 1 := by
        simp [EuclideanSpace.single]
      rw [hsingle, mul_one]
      have hg0_ne : (g x).ofLp i0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hs0_ne : s0 ≠ 0 := by
        intro h0
        rw [h0] at hs0_sq
        norm_num at hs0_sq
      rw [hnorm_eq]
      field_simp [hg0_ne, hs0_ne]
      linarith [hs0_sq]
    rw [hEq, sub_self, norm_zero]
    exact hδ.le
  · set Δ : ℝ := gdeDelta n δ γ
    have hΔ : 0 < Δ := gdeDelta_pos hn hδ hγ
    set iStar : Fin n := gdeApproxMaxIdx hn O L Δ x
    set gStar : ℝ := gdeSign O L Δ x iStar * (g x).ofLp iStar
    have hgStar_pos : 0 < gStar := gdeApproxMaxIdx_pos hn hf hL hO hδ hδ2 hγ hgrad
    have hgStar_le : gStar ≤ ‖g x‖ := by
      have habs : |gStar| = |(g x).ofLp iStar| := by
        dsimp [gStar]
        rw [abs_mul]
        rcases gdeSign_eq_one_or_neg_one hO L Δ x iStar with h | h <;> simp [h]
      have hcoord : |(g x).ofLp iStar| ≤ ‖g x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g x) iStar
      linarith [le_abs_self gStar]
    set c : ℝ := gStar / ‖g x‖
    have hc_pos : 0 < c := div_pos hgStar_pos hgx_pos
    have hc_le_one : c ≤ 1 := (div_le_one hgx_pos).2 hgStar_le
    set r : EuclideanSpace ℝ (Fin n) := gdeRawAlpha hn O L δ γ x
    have hr_pos : 0 < ‖r‖ :=
      lt_of_lt_of_le zero_lt_one (norm_gdeRawAlpha_ge_one hn hO L δ γ x)
    set u : EuclideanSpace ℝ (Fin n) := c • r
    have hu_ne : u ≠ 0 := by
      intro h0
      have : c * ‖r‖ = 0 := by
        have := congrArg norm h0
        simpa [u, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos] using this
      nlinarith
    have hu_unit : ‖u‖⁻¹ • u = comparisonGDE hn O L δ γ x := by
      rw [comparisonGDE_def]
      change ‖c • r‖⁻¹ • (c • r) = ‖r‖⁻¹ • r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, smul_smul, mul_inv_rev]
      congr 1
      field_simp [hc_pos.ne', hr_pos.ne']
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    set B : ℝ := (Real.sqrt 2 / 4 + 1 / 32) * δ / Real.sqrt (n : ℝ)
    have hB_nonneg : 0 ≤ B := by positivity
    have hcoord_bound : ∀ i : Fin n, |(u - ‖g x‖⁻¹ • g x).ofLp i| ≤ B := by
      intro i
      by_cases hi : i = iStar
      · subst hi
        have hr_iStar : r.ofLp iStar = gdeSign O L Δ x iStar := by
          dsimp [r]
          rw [gdeRawAlpha_apply]
          change gdeSign O L Δ x iStar * (if iStar = iStar then 1 else _) = _
          simp
        have hzero : (u - ‖g x‖⁻¹ • g x).ofLp iStar = 0 := by
          change c * r.ofLp iStar - ‖g x‖⁻¹ * (g x).ofLp iStar = 0
          rw [hr_iStar]
          dsimp [c, gStar]
          have hs2 : (gdeSign O L Δ x iStar) ^ 2 = 1 := gdeSign_sq hO L Δ x iStar
          field_simp [hgx_pos.ne']
          linear_combination (g x).ofLp iStar * hs2
        rw [hzero, abs_zero]
        exact hB_nonneg
      · have hinv := gdeBinarySearchInterval_invariant hn hf hL hΔ hO x hi (gdeBinarySteps n δ)
        set lu := gdeBinarySearchInterval O L Δ x
          (gdeSign O L Δ x iStar) (gdeSign O L Δ x i) iStar i (gdeBinarySteps n δ)
        obtain ⟨_, _, _, hwidth, hub, hlb⟩ := hinv
        set α : ℝ := gdeAlpha hn O L δ γ x i
        have hα_eq : α = (lu.1 + lu.2) / 2 := rfl
        have hlu1 : lu.1 = α - (lu.2 - lu.1) / 2 := by rw [hα_eq]; ring
        have hlu2 : lu.2 = α + (lu.2 - lu.1) / 2 := by rw [hα_eq]; ring
        have hhalf_pow :
            (lu.2 - lu.1) / 2 = (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ gdeBinarySteps n δ) := by
          rw [hwidth, one_div_pow]
          ring
        have hpow_le : (1 : ℝ) / (2 : ℝ) ^ gdeBinarySteps n δ ≤ Δ / (2 * γ) :=
          inv_two_pow_gdeBinarySteps_le hn hδ hγ
        have hterm1 :
            (lu.2 - lu.1) / 2 * gStar / ‖g x‖ ≤ δ / (16 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
          have h1 : (lu.2 - lu.1) / 2 * gStar / ‖g x‖ = (lu.2 - lu.1) / 2 * c := by
            dsimp [c]; ring
          rw [h1, hhalf_pow]
          calc (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ gdeBinarySteps n δ) * c
              ≤ (1 / 2 : ℝ) * (Δ / (2 * γ)) * 1 := by
                have hinner : (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ gdeBinarySteps n δ) ≤
                    (1 / 2 : ℝ) * (Δ / (2 * γ)) :=
                  mul_le_mul_of_nonneg_left hpow_le (by norm_num)
                calc (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ gdeBinarySteps n δ) * c
                    ≤ (1 / 2 : ℝ) * (Δ / (2 * γ)) * c :=
                      mul_le_mul_of_nonneg_right hinner hc_pos.le
                  _ ≤ (1 / 2 : ℝ) * (Δ / (2 * γ)) * 1 :=
                      mul_le_mul_of_nonneg_left hc_le_one (by positivity)
            _ = δ / (16 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
                dsimp [Δ]
                rw [gdeDelta_def, rpow_three_halves_eq_mul_sqrt hn]
                field_simp [hγ.ne', hn_pos.ne', hsqrt_n_pos.ne']
                ring
        have hterm2 : ((n : ℝ) - 1) * Real.sqrt 2 * Δ / ‖g x‖ ≤
            Real.sqrt 2 / 4 * δ / Real.sqrt (n : ℝ) := by
          have hΔ_div : Δ / ‖g x‖ ≤ δ / (4 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
            calc Δ / ‖g x‖ ≤ Δ / γ := div_le_div_of_nonneg_left hΔ.le hγ hgrad
              _ = δ / (4 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
                  dsimp [Δ]
                  rw [gdeDelta_def, rpow_three_halves_eq_mul_sqrt hn]
                  field_simp [hγ.ne', hn_pos.ne', hsqrt_n_pos.ne']
          have hcoeff_nonneg : 0 ≤ ((n : ℝ) - 1) * Real.sqrt 2 := by
            have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
            positivity
          calc ((n : ℝ) - 1) * Real.sqrt 2 * Δ / ‖g x‖
              = ((n : ℝ) - 1) * Real.sqrt 2 * (Δ / ‖g x‖) := by ring
            _ ≤ ((n : ℝ) - 1) * Real.sqrt 2 * (δ / (4 * (n : ℝ) * Real.sqrt (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hΔ_div hcoeff_nonneg
            _ ≤ (n : ℝ) * Real.sqrt 2 * (δ / (4 * (n : ℝ) * Real.sqrt (n : ℝ))) := by
                have h1 : ((n : ℝ) - 1) * Real.sqrt 2 ≤ (n : ℝ) * Real.sqrt 2 := by
                  nlinarith [Real.sqrt_nonneg 2]
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = Real.sqrt 2 / 4 * δ / Real.sqrt (n : ℝ) := by
                field_simp [hn_pos.ne', hsqrt_n_pos.ne']
        have hterm1' : δ / (16 * (n : ℝ) * Real.sqrt (n : ℝ)) ≤
            (1 / 32) * δ / Real.sqrt (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hsqrt_n_pos]
          have hmul : (2 : ℝ) * (δ * Real.sqrt (n : ℝ)) ≤
              (n : ℝ) * (δ * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hn_ge2 (by positivity)
          linarith
        have hcoord_eq :
            |(u - ‖g x‖⁻¹ • g x).ofLp i| =
              |α * gStar - gdeSign O L Δ x i * (g x).ofLp i| / ‖g x‖ := by
          have hs_sq : (gdeSign O L Δ x i) ^ 2 = 1 := gdeSign_sq hO L Δ x i
          have hr_i : r.ofLp i = gdeSign O L Δ x i * α := by
            dsimp [r]
            rw [gdeRawAlpha_apply]
            change gdeSign O L Δ x i * (if i = iStar then 1 else α) = _
            simp [hi]
          have hval : (u - ‖g x‖⁻¹ • g x).ofLp i =
              gdeSign O L Δ x i * ((α * gStar - gdeSign O L Δ x i * (g x).ofLp i) / ‖g x‖) := by
            change c * r.ofLp i - ‖g x‖⁻¹ * (g x).ofLp i = _
            rw [hr_i]
            dsimp [c]
            field_simp [hgx_pos.ne']
            linear_combination (g x).ofLp i * hs_sq
          rw [hval, abs_mul, abs_div, abs_of_pos hgx_pos]
          rcases gdeSign_eq_one_or_neg_one hO L Δ x i with h | h
          · rw [h]; norm_num
          · rw [h]; norm_num
        rw [hcoord_eq]
        have habs_diff : |α * gStar - gdeSign O L Δ x i * (g x).ofLp i| ≤
            (lu.2 - lu.1) / 2 * gStar + ((n : ℝ) - 1) * Real.sqrt 2 * Δ := by
          rw [abs_le]
          have h1_le_nm1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
          have hsqrt2_le : Real.sqrt 2 * Δ ≤ ((n : ℝ) - 1) * Real.sqrt 2 * Δ := by
            have hmul : (1 : ℝ) * (Real.sqrt 2 * Δ) ≤ ((n : ℝ) - 1) * (Real.sqrt 2 * Δ) :=
              mul_le_mul_of_nonneg_right h1_le_nm1 (by positivity)
            linarith
          constructor
          · rw [hlu2] at hub
            linarith
          · rw [hlu1] at hlb
            linarith
        calc |α * gStar - gdeSign O L Δ x i * (g x).ofLp i| / ‖g x‖
            ≤ ((lu.2 - lu.1) / 2 * gStar + ((n : ℝ) - 1) * Real.sqrt 2 * Δ) / ‖g x‖ :=
              div_le_div_of_nonneg_right habs_diff hgx_pos.le
          _ = (lu.2 - lu.1) / 2 * gStar / ‖g x‖ + ((n : ℝ) - 1) * Real.sqrt 2 * Δ / ‖g x‖ := by
              ring
          _ ≤ (1 / 32) * δ / Real.sqrt (n : ℝ) + Real.sqrt 2 / 4 * δ / Real.sqrt (n : ℝ) :=
              add_le_add (hterm1.trans hterm1') hterm2
          _ = B := by dsimp [B]; ring
    have hnorm_uw : ‖u - ‖g x‖⁻¹ • g x‖ ≤ (Real.sqrt 2 / 4 + 1 / 32) * δ := by
      have hsq : ‖u - ‖g x‖⁻¹ • g x‖ ^ 2 ≤ ((Real.sqrt 2 / 4 + 1 / 32) * δ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ i : Fin n, ‖(u - ‖g x‖⁻¹ • g x).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin n, B ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_bound i) 2
          _ = (n : ℝ) * B ^ 2 := by simp
          _ = ((Real.sqrt 2 / 4 + 1 / 32) * δ) ^ 2 := by
              dsimp [B]
              rw [div_pow, Real.sq_sqrt hn_pos.le]
              field_simp [hn_pos.ne']
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
      exact h1
    have hconst : 2 * (Real.sqrt 2 / 4 + 1 / 32) ≤ 1 := by
      have hsqrt2_le : Real.sqrt 2 ≤ 15 / 8 := by
        have hsq : Real.sqrt 2 ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    rw [← hu_unit]
    calc ‖‖u‖⁻¹ • u - ‖g x‖⁻¹ • g x‖
        ≤ 2 * ‖u - ‖g x‖⁻¹ • g x‖ := norm_normalize_sub_unit_le hu_ne hw_norm
      _ ≤ 2 * ((Real.sqrt 2 / 4 + 1 / 32) * δ) :=
          mul_le_mul_of_nonneg_left hnorm_uw (by norm_num)
      _ = (2 * (Real.sqrt 2 / 4 + 1 / 32)) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hconst hδ.le
      _ = δ := one_mul δ

/-- Query complexity upper bound (`thm:Comparison-GDE`): for `1 ≤ n` and `0 < δ ≤ 1`,
`Comparison-GDE` uses at most `6 * n * (log₂(n / δ) + 1)` comparison oracle queries. -/
theorem comparisonGDEQueries_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (comparisonGDEQueries n δ : ℝ) ≤ 6 * (n : ℝ) * (Real.logb 2 ((n : ℝ) / δ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) / δ := (one_le_div hδ).2 (hδ1.trans hn1)
  have hlog_nd_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) / δ) :=
    Real.logb_nonneg (by norm_num) hnd_ge1
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have harg_ge1 : (1 : ℝ) ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 2) / δ := by
    have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow hn1 (by norm_num)
    rw [one_le_div hδ]
    linarith
  have hlog_arg_nonneg : 0 ≤ Real.logb 2 (4 * (n : ℝ) ^ ((3 : ℝ) / 2) / δ) :=
    Real.logb_nonneg (by norm_num) harg_ge1
  have hlog_arg_le :
      Real.logb 2 (4 * (n : ℝ) ^ ((3 : ℝ) / 2) / δ) ≤
        2 + (3 / 2 : ℝ) * Real.logb 2 ((n : ℝ) / δ) := by
    rw [Real.logb_div (by positivity) hδ.ne', Real.logb_mul (by norm_num) hrpow_pos.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_div hn_pos.ne' hδ.ne']
    have hlog4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hlogδ_nonpos : Real.logb 2 δ ≤ 0 :=
      Real.logb_nonpos (by norm_num) hδ.le hδ1
    linarith
  have hsteps_le : (gdeBinarySteps n δ : ℝ) ≤ 4 + (3 / 2 : ℝ) * Real.logb 2 ((n : ℝ) / δ) := by
    rw [gdeBinarySteps_def]
    have hceil := (Nat.ceil_lt_add_one (by linarith : 0 ≤
      Real.logb 2 (4 * (n : ℝ) ^ ((3 : ℝ) / 2) / δ) + 1)).le
    linarith
  have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [comparisonGDEQueries_def]
  push_cast
  rw [hsub_cast]
  have hnm1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hprod : ((n : ℝ) - 1) * (gdeBinarySteps n δ : ℝ) ≤
      (n : ℝ) * (4 + (3 / 2 : ℝ) * Real.logb 2 ((n : ℝ) / δ)) := by
    calc ((n : ℝ) - 1) * (gdeBinarySteps n δ : ℝ)
        ≤ ((n : ℝ) - 1) * (4 + (3 / 2 : ℝ) * Real.logb 2 ((n : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left hsteps_le hnm1_nonneg
      _ ≤ (n : ℝ) * (4 + (3 / 2 : ℝ) * Real.logb 2 ((n : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

end TheoremComparisonGDE

end Papers.arxiv_2411_16745
