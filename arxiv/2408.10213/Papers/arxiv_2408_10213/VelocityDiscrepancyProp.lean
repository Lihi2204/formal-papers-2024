module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, and Wook Yoon, "Mono-cluster flocking and
uniform-in-time stability of the discrete Motsch-Tadmor model", arXiv:2408.10213,
https://arxiv.org/abs/2408.10213. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_10213/README.md. -/

public import Papers.arxiv_2408_10213.DiscreteFlocking

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Propagation of Velocity Shape Discrepancy for the Discrete Motsch–Tadmor Model

This module formalizes Section 4.1 of `arXiv:2408.10213`: extremal communication weight quantities
`λ_{ij}`, `λ`, `α_{ij}`, and `α`, velocity discrepancy coupling terms `ℐ₁^{ij}` and `ℐ₂^{ij}`,
propagation coefficients `𝒞₁`, `𝒞₂`, and `𝒞₃`, the one-step algebraic velocity discrepancy
decomposition, quadratic Frobenius bounds on `ℐ₁` and `ℐ₂`, and the squared Frobenius step bound.

## Main declarations

- `mtLambdaPair`, `mtLambdaMin`, `mtAlphaPair`, `mtAlphaMax`: extremal weight quantities.
- `velDiscrepancyI1`, `velDiscrepancyI2`: coupling terms `ℐ₁^{ij}` and `ℐ₂^{ij}`.
- `propCoeffC1`, `propCoeffC2`, `propCoeffC3`: propagation coefficients `𝒞₁`, `𝒞₂`, and `𝒞₃`.
- `discreteMT_vel_discrepancy_decomp_eq`, `discreteMT_vel_discrepancy_decomp`: one-step
  algebraic velocity shape discrepancy decomposition.
- `sum_norm_sq_velDiscrepancyI1_le_of_le_threshold`, `sum_norm_sq_velDiscrepancyI1_le`,
  `sum_norm_sq_velDiscrepancyI2_le_of_le_threshold`, `sum_norm_sq_velDiscrepancyI2_le`:
  quadratic Frobenius bounds on `∑_{i, j} ‖ℐ₁^{ij}‖²` and `∑_{i, j} ‖ℐ₂^{ij}‖²`.
- `discreteMT_vel_discrepancy_sq_step_of_le_threshold`, `discreteMT_vel_discrepancy_sq_step`:
  one-step squared Frobenius propagation bound under framework `(ℱ1)–(ℱ2)`.

## Source correspondence

- `main.tex` (`arXiv:2408.10213`), Sections 4 & 4.1.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2408_10213

variable {N d : ℕ}

section WeightQuantities

/-- Symmetrized pairwise communication weight `λ_{ij}(X̄) = φ_{ij}(X̄) + φ_{ji}(X̄)`. -/
noncomputable def mtLambdaPair (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) (i j : Fin N) : ℝ :=
  commWeight a Xbar i j + commWeight a Xbar j i
lemma mtLambdaPair_def (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) (i j : Fin N) :
    mtLambdaPair a Xbar i j = commWeight a Xbar i j + commWeight a Xbar j i := by rfl
@[simp, grind =] lemma mtLambdaPair_apply (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) (i j : Fin N) :
    mtLambdaPair a Xbar i j = commWeight a Xbar i j + commWeight a Xbar j i := by rfl
/-- Symmetry `λ_{ij}(X̄) = λ_{ji}(X̄)`. -/
theorem mtLambdaPair_comm (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) (i j : Fin N) :
    mtLambdaPair a Xbar i j = mtLambdaPair a Xbar j i := by simp [add_comm]

/-- Minimum symmetrized communication weight `λ(X̄) = min_{i, j} (φ_{ij}(X̄) + φ_{ji}(X̄))`. -/
noncomputable def mtLambdaMin [NeZero N] (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) : ℝ :=
  univ.inf' univ_nonempty fun p : Fin N × Fin N ↦ mtLambdaPair a Xbar p.1 p.2
lemma mtLambdaMin_def [NeZero N] (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) : mtLambdaMin a Xbar =
    univ.inf' univ_nonempty fun p : Fin N × Fin N ↦ mtLambdaPair a Xbar p.1 p.2 := by rfl
@[grind =] lemma mtLambdaMin_apply [NeZero N] (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) :
    mtLambdaMin a Xbar =
      univ.inf' univ_nonempty fun p : Fin N × Fin N ↦ mtLambdaPair a Xbar p.1 p.2 := by rfl

/-- Residual squared row-weight quantity `α_{ij}(X̄) = (1 - φ_{ij}(X̄) - φ_{ii}(X̄))²`. -/
noncomputable def mtAlphaPair (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) (i j : Fin N) : ℝ :=
  (1 - commWeight a Xbar i j - commWeight a Xbar i i) ^ 2
lemma mtAlphaPair_def (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) (i j : Fin N) :
    mtAlphaPair a Xbar i j = (1 - commWeight a Xbar i j - commWeight a Xbar i i) ^ 2 := by rfl
@[simp, grind =] lemma mtAlphaPair_apply (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) (i j : Fin N) :
    mtAlphaPair a Xbar i j = (1 - commWeight a Xbar i j - commWeight a Xbar i i) ^ 2 := by rfl

/-- Maximum residual squared row-weight `α(X̄) = max_{i, j} (1 - φ_{ij}(X̄) - φ_{ii}(X̄))²`. -/
noncomputable def mtAlphaMax [NeZero N] (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) : ℝ :=
  univ.sup' univ_nonempty fun p : Fin N × Fin N ↦ mtAlphaPair a Xbar p.1 p.2
lemma mtAlphaMax_def [NeZero N] (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) : mtAlphaMax a Xbar =
    univ.sup' univ_nonempty fun p : Fin N × Fin N ↦ mtAlphaPair a Xbar p.1 p.2 := by rfl
@[grind =] lemma mtAlphaMax_apply [NeZero N] (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) :
    mtAlphaMax a Xbar =
      univ.sup' univ_nonempty fun p : Fin N × Fin N ↦ mtAlphaPair a Xbar p.1 p.2 := by rfl

/-- Every `mtLambdaPair` dominates `mtLambdaMin`. -/
theorem mtLambdaMin_le_mtLambdaPair [NeZero N] (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d)
    (i j : Fin N) : mtLambdaMin a Xbar ≤ mtLambdaPair a Xbar i j :=
  mtLambdaMin_def a Xbar ▸ inf'_le (fun p : Fin N × Fin N ↦ mtLambdaPair a Xbar p.1 p.2)
    (mem_univ (i, j))
/-- Uniform positive lower bound `2 * c₁ / (N * c₂) ≤ λ_{ij}(X̄)` under `IsMTKernel`. -/
theorem two_mul_div_le_mtLambdaPair [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Xbar : ParticleEnsemble N d) (i j : Fin N) :
    2 * c₁ / ((N : ℝ) * c₂) ≤ mtLambdaPair a Xbar i j := by
  rw [mtLambdaPair_apply]; linarith [(commWeight_bounds ha Xbar i j).1,
    (commWeight_bounds ha Xbar j i).1,
    show 2 * c₁ / ((N : ℝ) * c₂) = c₁ / ((N : ℝ) * c₂) + c₁ / ((N : ℝ) * c₂) by ring]
/-- Uniform positive lower bound `2 * c₁ / (N * c₂) ≤ λ(X̄)` under `IsMTKernel`. -/
theorem two_mul_div_le_mtLambdaMin [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Xbar : ParticleEnsemble N d) :
    2 * c₁ / ((N : ℝ) * c₂) ≤ mtLambdaMin a Xbar :=
  mtLambdaMin_def a Xbar ▸ le_inf' univ_nonempty _ fun p _ ↦
    two_mul_div_le_mtLambdaPair ha Xbar p.1 p.2
/-- Strict positivity `0 < λ(X̄)` under `IsMTKernel`. -/
theorem mtLambdaMin_pos [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Xbar : ParticleEnsemble N d) : 0 < mtLambdaMin a Xbar := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc₁ := ha.c₁_pos; have hc₂ := ha.c₂_pos
  exact (by positivity : 0 < 2 * c₁ / ((N : ℝ) * c₂)).trans_le (two_mul_div_le_mtLambdaMin ha Xbar)
/-- Strict positivity `0 < λ_{ij}(X̄)` under `IsMTKernel`. -/
theorem mtLambdaPair_pos [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Xbar : ParticleEnsemble N d) (i j : Fin N) :
    0 < mtLambdaPair a Xbar i j :=
  (mtLambdaMin_pos ha Xbar).trans_le (mtLambdaMin_le_mtLambdaPair a Xbar i j)
/-- Upper bound `λ_{ij}(X̄) ≤ 2` under `IsMTKernel`. -/
theorem mtLambdaPair_le_two {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ)
    (Xbar : ParticleEnsemble N d) (i j : Fin N) : mtLambdaPair a Xbar i j ≤ 2 := by
  have ha_nn : ∀ r, 0 ≤ r → 0 ≤ a r := fun r hr ↦ ha.c₁_pos.le.trans (ha.bounds r hr).1
  rw [mtLambdaPair_apply]
  linarith [commWeight_le_one ha_nn Xbar i j, commWeight_le_one ha_nn Xbar j i]
/-- Upper bound `λ(X̄) ≤ 2` under `IsMTKernel`. -/
theorem mtLambdaMin_le_two [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Xbar : ParticleEnsemble N d) : mtLambdaMin a Xbar ≤ 2 :=
  (mtLambdaMin_le_mtLambdaPair a Xbar 0 0).trans (mtLambdaPair_le_two ha Xbar 0 0)

private lemma commWeight_add_self_le_one [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Xbar : ParticleEnsemble N d) {i j : Fin N} (hij : i ≠ j) :
    commWeight a Xbar i j + commWeight a Xbar i i ≤ 1 := by
  have ha_pos : ∀ r, 0 ≤ r → 0 < a r := fun r hr ↦ ha.c₁_pos.trans_le (ha.bounds r hr).1
  rw [← sum_pair (Ne.symm hij), ← sum_commWeight_eq_one ha_pos Xbar i]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun k _ _ ↦ commWeight_nonneg (fun r hr ↦ (ha_pos r hr).le) Xbar i k
/-- Off-diagonal sum bound `λ(X̄) + λ_{ij}(X̄) ≤ 2` for distinct particles `i ≠ j`. -/
theorem mtLambdaMin_add_mtLambdaPair_le_two [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Xbar : ParticleEnsemble N d) {i j : Fin N} (hij : i ≠ j) :
    mtLambdaMin a Xbar + mtLambdaPair a Xbar i j ≤ 2 := by
  have h_ii := mtLambdaMin_le_mtLambdaPair a Xbar i i
  have h_jj := mtLambdaMin_le_mtLambdaPair a Xbar j j
  rw [mtLambdaPair_apply] at h_ii h_jj ⊢
  linarith [commWeight_add_self_le_one ha Xbar hij,
    commWeight_add_self_le_one ha Xbar (Ne.symm hij)]
/-- Contraction bound `|1 - h * κ * λ_{ij}(X̄)| ≤ 1 - h * κ * λ(X̄)` for `i ≠ j`,
`0 ≤ h * κ ≤ 1`. -/
theorem abs_one_sub_mul_mtLambdaPair_le [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ h : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Xbar : ParticleEnsemble N d) {i j : Fin N} (hij : i ≠ j)
    (hhκ₀ : 0 ≤ h * κ) (hhκ₁ : h * κ ≤ 1) :
    |1 - h * κ * mtLambdaPair a Xbar i j| ≤ 1 - h * κ * mtLambdaMin a Xbar := by
  have hmin_le := mtLambdaMin_le_mtLambdaPair a Xbar i j
  have hsum_le := mtLambdaMin_add_mtLambdaPair_le_two ha Xbar hij
  have hsum_nn := add_nonneg (mtLambdaMin_pos ha Xbar).le (mtLambdaPair_pos ha Xbar i j).le
  exact abs_le.mpr ⟨by linarith [mul_le_mul hhκ₁ hsum_le hsum_nn zero_le_one],
    by linarith [mul_le_mul_of_nonneg_left hmin_le hhκ₀]⟩

/-- Non-negativity `0 ≤ α_{ij}(X̄)`. -/
theorem mtAlphaPair_nonneg (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) (i j : Fin N) :
    0 ≤ mtAlphaPair a Xbar i j := by rw [mtAlphaPair_apply]; exact sq_nonneg _
/-- Every `mtAlphaPair` is bounded above by `mtAlphaMax`. -/
theorem mtAlphaPair_le_mtAlphaMax [NeZero N] (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d)
    (i j : Fin N) : mtAlphaPair a Xbar i j ≤ mtAlphaMax a Xbar :=
  mtAlphaMax_def a Xbar ▸ le_sup' (fun p : Fin N × Fin N ↦ mtAlphaPair a Xbar p.1 p.2)
    (mem_univ (i, j))
/-- Non-negativity `0 ≤ α(X̄)`. -/
theorem mtAlphaMax_nonneg [NeZero N] (a : ℝ → ℝ) (Xbar : ParticleEnsemble N d) :
    0 ≤ mtAlphaMax a Xbar :=
  (mtAlphaPair_nonneg a Xbar 0 0).trans (mtAlphaPair_le_mtAlphaMax a Xbar 0 0)
/-- Upper bound `α_{ij}(X̄) ≤ 1` for all `i, j : Fin N` under `IsMTKernel`. -/
theorem mtAlphaPair_le_one [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Xbar : ParticleEnsemble N d) (i j : Fin N) :
    mtAlphaPair a Xbar i j ≤ 1 := by
  have ha_nn : ∀ r, 0 ≤ r → 0 ≤ a r := fun r hr ↦ ha.c₁_pos.le.trans (ha.bounds r hr).1
  have h_ij := commWeight_nonneg ha_nn Xbar i j; have h_ii := commWeight_nonneg ha_nn Xbar i i
  have h_le := commWeight_le_one ha_nn Xbar i i; rw [mtAlphaPair_apply]
  by_cases hij : i = j
  · subst hij; nlinarith
  · nlinarith [commWeight_add_self_le_one ha Xbar hij]
/-- Upper bound `α(X̄) ≤ 1` under `IsMTKernel`. -/
theorem mtAlphaMax_le_one [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Xbar : ParticleEnsemble N d) : mtAlphaMax a Xbar ≤ 1 :=
  mtAlphaMax_def a Xbar ▸ sup'_le univ_nonempty _ fun p _ ↦ mtAlphaPair_le_one ha Xbar p.1 p.2

/-- Cross-ensemble communication weight discrepancy coupling term `ℐ₁^{ij}`. -/
noncomputable def velDiscrepancyI1 (a : ℝ → ℝ) (κ h : ℝ)
    (X V Xbar : ParticleEnsemble N d) (i j : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ((h * κ) • ∑ l : Fin N, (commWeight a X i l - commWeight a Xbar i l) • (V l - V i)) -
    ((h * κ) • ∑ l : Fin N, (commWeight a X j l - commWeight a Xbar j l) • (V l - V j))
lemma velDiscrepancyI1_def (a : ℝ → ℝ) (κ h : ℝ) (X V Xbar : ParticleEnsemble N d) (i j : Fin N) :
    velDiscrepancyI1 a κ h X V Xbar i j =
      ((h * κ) • ∑ l : Fin N, (commWeight a X i l - commWeight a Xbar i l) • (V l - V i)) -
        ((h * κ) • ∑ l : Fin N, (commWeight a X j l - commWeight a Xbar j l) • (V l - V j)) := by
  rfl
@[simp, grind =] lemma velDiscrepancyI1_apply (a : ℝ → ℝ) (κ h : ℝ)
    (X V Xbar : ParticleEnsemble N d) (i j : Fin N) : velDiscrepancyI1 a κ h X V Xbar i j =
      ((h * κ) • ∑ l : Fin N, (commWeight a X i l - commWeight a Xbar i l) • (V l - V i)) -
        ((h * κ) • ∑ l : Fin N, (commWeight a X j l - commWeight a Xbar j l) • (V l - V j)) := by
  rfl

/-- Off-diagonal velocity discrepancy coupling term `ℐ₂^{ij}`. -/
noncomputable def velDiscrepancyI2 (a : ℝ → ℝ) (κ h : ℝ)
    (Xbar V Vbar : ParticleEnsemble N d) (i j : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (h * κ) • ∑ l ∈ (univ.erase i).erase j,
    (commWeight a Xbar i l • ((V l - V i) - (Vbar l - Vbar i)) -
      commWeight a Xbar j l • ((V l - V j) - (Vbar l - Vbar j)))
lemma velDiscrepancyI2_def (a : ℝ → ℝ) (κ h : ℝ) (Xbar V Vbar : ParticleEnsemble N d)
    (i j : Fin N) : velDiscrepancyI2 a κ h Xbar V Vbar i j = (h * κ) •
      ∑ l ∈ (univ.erase i).erase j, (commWeight a Xbar i l • ((V l - V i) - (Vbar l - Vbar i)) -
        commWeight a Xbar j l • ((V l - V j) - (Vbar l - Vbar j))) := by rfl
@[simp, grind =] lemma velDiscrepancyI2_apply (a : ℝ → ℝ) (κ h : ℝ)
    (Xbar V Vbar : ParticleEnsemble N d) (i j : Fin N) : velDiscrepancyI2 a κ h Xbar V Vbar i j =
      (h * κ) • ∑ l ∈ (univ.erase i).erase j,
        (commWeight a Xbar i l • ((V l - V i) - (Vbar l - Vbar i)) -
          commWeight a Xbar j l • ((V l - V j) - (Vbar l - Vbar j))) := by rfl

/-- Leading propagation coefficient `𝒞₁(n, h)` in the squared velocity discrepancy step bound. -/
noncomputable def propCoeffC1 [NeZero N] (a : ℝ → ℝ) (c₁ c₂ Lₐ κ h : ℝ)
    (Xbar : ParticleEnsemble N d) : ℝ :=
  (1 - h * κ * mtLambdaMin a Xbar) ^ 2 + 4 * h ^ 2 * κ ^ 2 * (mtAlphaMax a Xbar +
      (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / ((N : ℝ) * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2) +
    2 * √2 * h * κ * (1 - h * κ * mtLambdaMin a Xbar) * √(mtAlphaMax a Xbar +
      (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2)
lemma propCoeffC1_def [NeZero N] (a : ℝ → ℝ) (c₁ c₂ Lₐ κ h : ℝ) (Xbar : ParticleEnsemble N d) :
    propCoeffC1 a c₁ c₂ Lₐ κ h Xbar = (1 - h * κ * mtLambdaMin a Xbar) ^ 2 +
      4 * h ^ 2 * κ ^ 2 * (mtAlphaMax a Xbar +
        (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / ((N : ℝ) * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2) +
      2 * √2 * h * κ * (1 - h * κ * mtLambdaMin a Xbar) * √(mtAlphaMax a Xbar +
        (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2) := by rfl
@[simp, grind =] lemma propCoeffC1_apply [NeZero N] (a : ℝ → ℝ) (c₁ c₂ Lₐ κ h : ℝ)
    (Xbar : ParticleEnsemble N d) : propCoeffC1 a c₁ c₂ Lₐ κ h Xbar =
      (1 - h * κ * mtLambdaMin a Xbar) ^ 2 + 4 * h ^ 2 * κ ^ 2 * (mtAlphaMax a Xbar +
        (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / ((N : ℝ) * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2) +
      2 * √2 * h * κ * (1 - h * κ * mtLambdaMin a Xbar) * √(mtAlphaMax a Xbar +
        (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2) := by rfl

/-- Cross propagation coefficient `𝒞₂(n, h)` in the squared velocity discrepancy step bound. -/
noncomputable def propCoeffC2 [NeZero N] (a : ℝ → ℝ) (c₁ c₂ Lₐ κ h : ℝ)
    (Xbar : ParticleEnsemble N d) : ℝ :=
  (8 * h * κ * Lₐ * flockingThreshold c₁ c₂ Lₐ N / c₁) *
    (1 - h * κ * mtLambdaMin a Xbar) * (1 + c₂ / c₁)
lemma propCoeffC2_def [NeZero N] (a : ℝ → ℝ) (c₁ c₂ Lₐ κ h : ℝ) (Xbar : ParticleEnsemble N d) :
    propCoeffC2 a c₁ c₂ Lₐ κ h Xbar = (8 * h * κ * Lₐ * flockingThreshold c₁ c₂ Lₐ N / c₁) *
      (1 - h * κ * mtLambdaMin a Xbar) * (1 + c₂ / c₁) := by rfl
@[simp, grind =] lemma propCoeffC2_apply [NeZero N] (a : ℝ → ℝ) (c₁ c₂ Lₐ κ h : ℝ)
    (Xbar : ParticleEnsemble N d) : propCoeffC2 a c₁ c₂ Lₐ κ h Xbar =
      (8 * h * κ * Lₐ * flockingThreshold c₁ c₂ Lₐ N / c₁) *
        (1 - h * κ * mtLambdaMin a Xbar) * (1 + c₂ / c₁) := by rfl

/-- Velocity fluctuation source coefficient `𝒞₃(n, h)` in the squared discrepancy step bound. -/
noncomputable def propCoeffC3 (c₁ c₂ Lₐ κ h : ℝ) (N : ℕ) : ℝ :=
  (32 * h ^ 2 * κ ^ 2 * Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2
lemma propCoeffC3_def (c₁ c₂ Lₐ κ h : ℝ) (N : ℕ) : propCoeffC3 c₁ c₂ Lₐ κ h N =
    (32 * h ^ 2 * κ ^ 2 * Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) *
      (1 + c₂ / c₁) ^ 2 := by rfl
@[simp, grind =] lemma propCoeffC3_apply (c₁ c₂ Lₐ κ h : ℝ) (N : ℕ) : propCoeffC3 c₁ c₂ Lₐ κ h N =
    (32 * h ^ 2 * κ ^ 2 * Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) *
      (1 + c₂ / c₁) ^ 2 := by rfl

end WeightQuantities

section VelocityDecomposition

/-- Exact one-step algebraic decomposition of the pairwise velocity shape discrepancy between any
two discrete Motsch–Tadmor trajectories. -/
theorem discreteMT_vel_discrepancy_decomp_eq {a : ℝ → ℝ} {κ h : ℝ}
    {X V Xbar Vbar : ℕ → ParticleEnsemble N d}
    (hsol : IsDiscreteMTSol a κ h X V) (hsol_bar : IsDiscreteMTSol a κ h Xbar Vbar)
    (n : ℕ) (i j : Fin N) :
    (V (n + 1) i - V (n + 1) j) - (Vbar (n + 1) i - Vbar (n + 1) j) =
      (1 - h * κ * mtLambdaPair a (Xbar n) i j) •
          ((V n i - V n j) - (Vbar n i - Vbar n j)) +
        velDiscrepancyI1 a κ h (X n) (V n) (Xbar n) i j +
        velDiscrepancyI2 a κ h (Xbar n) (V n) (Vbar n) i j := by
  by_cases hij : i = j
  · subst hij; simp
  · have hfor := isDiscreteMTSol_iff_forall.mp hsol n
    have hfor_bar := isDiscreteMTSol_iff_forall.mp hsol_bar n
    let δ : Fin N → Fin N → EuclideanSpace ℝ (Fin d) := fun r s ↦
      (V n r - V n s) - (Vbar n r - Vbar n s)
    have hδ_self : ∀ r : Fin N, δ r r = 0 := fun r ↦ by simp [δ]
    have hδ_ji : δ j i = -δ i j := by dsimp [δ]; abel
    have hcoord : ∀ r : Fin N, V (n + 1) r - Vbar (n + 1) r = (V n r - Vbar n r) +
        (h * κ) • ∑ l : Fin N, (commWeight a (X n) r l - commWeight a (Xbar n) r l) •
          (V n l - V n r) + (h * κ) • ∑ l : Fin N, commWeight a (Xbar n) r l • δ l r := fun r ↦ by
      rw [(hfor r).2, (hfor_bar r).2, add_assoc, ← smul_add, ← Finset.sum_add_distrib,
        show ∀ A B : EuclideanSpace ℝ (Fin d), (V n r + A) - (Vbar n r + B) =
          (V n r - Vbar n r) + (A - B) from fun A B ↦ by abel, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 2; exact sum_congr rfl fun l _ ↦ by dsimp [δ]; simp only [sub_smul, smul_sub]; abel
    have hsplit_i : ∑ l : Fin N, commWeight a (Xbar n) i l • δ l i =
        -(commWeight a (Xbar n) i j • δ i j) +
          ∑ l ∈ (univ.erase i).erase j, commWeight a (Xbar n) i l • δ l i := by
      rw [← add_sum_erase univ (fun l ↦ commWeight a (Xbar n) i l • δ l i) (mem_univ i),
        hδ_self i, smul_zero, zero_add, ← add_sum_erase (univ.erase i) _
        (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩), hδ_ji, smul_neg]
    have hsplit_j : ∑ l : Fin N, commWeight a (Xbar n) j l • δ l j =
        commWeight a (Xbar n) j i • δ i j +
          ∑ l ∈ (univ.erase i).erase j, commWeight a (Xbar n) j l • δ l j := by
      rw [← add_sum_erase univ (fun l ↦ commWeight a (Xbar n) j l • δ l j) (mem_univ j),
        hδ_self j, smul_zero, zero_add, ← add_sum_erase (univ.erase j) _
        (mem_erase.mpr ⟨hij, mem_univ i⟩), erase_right_comm]
    rw [show (V (n + 1) i - V (n + 1) j) - (Vbar (n + 1) i - Vbar (n + 1) j) =
        (V (n + 1) i - Vbar (n + 1) i) - (V (n + 1) j - Vbar (n + 1) j) by abel,
      hcoord i, hcoord j, hsplit_i, hsplit_j, velDiscrepancyI1_apply, velDiscrepancyI2_apply,
      mtLambdaPair_apply, Finset.sum_sub_distrib]
    dsimp [δ]; simp only [smul_add, smul_sub, smul_neg, sub_smul, add_smul, mul_smul, one_smul]
    abel

/-- One-step pairwise velocity shape discrepancy decomposition with positive symmetrized weight
`0 < λ_{ij}(X̄(n))` for discrete Motsch–Tadmor trajectories under `IsMTKernel`. -/
theorem discreteMT_vel_discrepancy_decomp [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ h : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) {X V Xbar Vbar : ℕ → ParticleEnsemble N d}
    (hsol : IsDiscreteMTSol a κ h X V) (hsol_bar : IsDiscreteMTSol a κ h Xbar Vbar)
    (n : ℕ) (i j : Fin N) :
    (V (n + 1) i - V (n + 1) j) - (Vbar (n + 1) i - Vbar (n + 1) j) =
        (1 - h * κ * mtLambdaPair a (Xbar n) i j) •
            ((V n i - V n j) - (Vbar n i - Vbar n j)) +
          velDiscrepancyI1 a κ h (X n) (V n) (Xbar n) i j +
          velDiscrepancyI2 a κ h (Xbar n) (V n) (Vbar n) i j ∧
      0 < mtLambdaPair a (Xbar n) i j :=
  ⟨discreteMT_vel_discrepancy_decomp_eq hsol hsol_bar n i j, mtLambdaPair_pos ha (Xbar n) i j⟩

end VelocityDecomposition

section CouplingBounds

private lemma norm_sum_smul_sq_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d)) :
    ‖∑ l ∈ s, w l • u l‖ ^ 2 ≤ (∑ l ∈ s, w l ^ 2) * ∑ l ∈ s, ‖u l‖ ^ 2 := by
  have h1 : ‖∑ l ∈ s, w l • u l‖ ≤ ∑ l ∈ s, |w l| * ‖u l‖ :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun l _ ↦ by rw [norm_smul, Real.norm_eq_abs])
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (by simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq s (fun l ↦ |w l|) (fun l ↦ ‖u l‖))

private lemma norm_smul_add_sq_le (h κ : ℝ) {A B : ℝ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ ^ 2 ≤ A) (hv : ‖v‖ ^ 2 ≤ B) :
    ‖(h * κ) • (u + v)‖ ^ 2 ≤ 2 * h ^ 2 * κ ^ 2 * (A + B) := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have h2 : ‖u + v‖ ^ 2 ≤ 2 * (A + B) := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring)

private lemma sq_commWeight_sub_le [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (Y : ParticleEnsemble N d) (i j l : Fin N) :
    (commWeight a Y i l - commWeight a Y j l) ^ 2 ≤
      phiLip c₁ c₂ Lₐ N ^ 2 * ‖Y i - Y j‖ ^ 2 := by
  rw [← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (commWeight_sub_le_phiLip ha Y i j l) 2

private lemma frobPairNorm_le_threshold_of_flocking [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ h : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h) (hh₁ : h < min 1 (1 / κ))
    {X V : ℕ → ParticleEnsemble N d} (hsol : IsDiscreteMTSol a κ h X V)
    (hx0 : frobPairNorm (X 0) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (n : ℕ) : frobPairNorm (X n) ≤ flockingThreshold c₁ c₂ Lₐ N :=
  (discreteMT_flocking_sharp ha hκ hh₀ hh₁ hsol hx0 hv0 ⟨zero_lt_one, le_rfl⟩).1.2.2 n

/-- Pointwise cross-ensemble Lipschitz bound for normalized communication weights `φ_{il}`. -/
theorem abs_commWeight_sub_commWeight_le [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (X Xbar : ParticleEnsemble N d) (i l : Fin N) :
    |commWeight a X i l - commWeight a Xbar i l| ≤
      (Lₐ / ((N : ℝ) * c₁)) * ‖(X i - X l) - (Xbar i - Xbar l)‖ +
        (c₂ * Lₐ / ((N : ℝ) ^ 2 * c₁ ^ 2)) *
          ∑ k : Fin N, ‖(X i - X k) - (Xbar i - Xbar k)‖ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc₁ := ha.c₁_pos; have hc₂ := ha.c₂_pos; have hLₐ := ha.Lₐ_pos
  let d_i : Fin N → ℝ := fun k ↦ ‖(X i - X k) - (Xbar i - Xbar k)‖
  have hpair : ∀ k : Fin N, |a ‖X i - X k‖ - a ‖Xbar i - Xbar k‖| ≤ Lₐ * d_i k := fun k ↦
    (ha.lipschitz _ (norm_nonneg _) _ (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hLₐ.le)
  let Si : ℝ := ∑ k : Fin N, a ‖X i - X k‖; let Sbar : ℝ := ∑ k : Fin N, a ‖Xbar i - Xbar k‖
  have hlo : ∀ Y : ParticleEnsemble N d, (N : ℝ) * c₁ ≤ ∑ k : Fin N, a ‖Y i - Y k‖ := fun Y ↦
    (by simp [Finset.sum_const, nsmul_eq_mul] : (N : ℝ) * c₁ = ∑ _k : Fin N, c₁).trans_le
      (sum_le_sum fun k _ ↦ (ha.bounds _ (norm_nonneg _)).1)
  have hSi_lo : (N : ℝ) * c₁ ≤ Si := hlo X; have hSbar_lo : (N : ℝ) * c₁ ≤ Sbar := hlo Xbar
  have hSi_pos : 0 < Si := (mul_pos hN hc₁).trans_le hSi_lo
  have hSbar_pos : 0 < Sbar := (mul_pos hN hc₁).trans_le hSbar_lo
  have hS_diff : |Sbar - Si| ≤ Lₐ * ∑ k : Fin N, d_i k := by
    rw [show Sbar - Si = ∑ k : Fin N, (a ‖Xbar i - Xbar k‖ - a ‖X i - X k‖) by
      dsimp [Si, Sbar]; rw [Finset.sum_sub_distrib], Finset.mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k _ ↦ by simpa only [abs_sub_comm] using hpair k)
  have hid : commWeight a X i l - commWeight a Xbar i l =
      (a ‖X i - X l‖ - a ‖Xbar i - Xbar l‖) / Si +
        a ‖Xbar i - Xbar l‖ * (Sbar - Si) / (Si * Sbar) := by
    rw [commWeight_def, commWeight_def]
    change a ‖X i - X l‖ / Si - a ‖Xbar i - Xbar l‖ / Sbar = _
    field_simp [hSi_pos.ne', hSbar_pos.ne']; ring
  rw [hid]; refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos hSi_pos, abs_div, abs_mul,
    abs_of_nonneg (hc₁.le.trans (ha.bounds _ (norm_nonneg _)).1),
    abs_of_pos (mul_pos hSi_pos hSbar_pos)]
  refine (add_le_add (div_le_div₀ (by positivity) (hpair l) (mul_pos hN hc₁) hSi_lo)
    (div_le_div₀ (by positivity)
      (mul_le_mul (ha.bounds _ (norm_nonneg _)).2 hS_diff (abs_nonneg _) hc₂.le)
      (mul_pos (mul_pos hN hc₁) (mul_pos hN hc₁))
      (mul_le_mul hSi_lo hSbar_lo (mul_pos hN hc₁).le hSi_pos.le))).trans_eq ?_
  dsimp [d_i]; ring

/-- Row-sum quadratic cross-ensemble Lipschitz bound for normalized communication weights. -/
theorem sum_sq_commWeight_sub_commWeight_le [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (X Xbar : ParticleEnsemble N d) (i : Fin N) :
    ∑ l : Fin N, |commWeight a X i l - commWeight a Xbar i l| ^ 2 ≤
      (Lₐ ^ 2 / ((N : ℝ) ^ 2 * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2 *
        ∑ l : Fin N, ‖(X i - X l) - (Xbar i - Xbar l)‖ ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc₁ := ha.c₁_pos; have hc₂ := ha.c₂_pos; have hLₐ := ha.Lₐ_pos
  let d_i : Fin N → ℝ := fun l ↦ ‖(X i - X l) - (Xbar i - Xbar l)‖
  let D : ℝ := ∑ k : Fin N, d_i k; let S : ℝ := ∑ l : Fin N, d_i l ^ 2
  have hD_div : D ^ 2 / (N : ℝ) ≤ S := (div_le_iff₀ hN).mpr (by
    simpa only [D, S, one_mul, one_pow, Finset.sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm (N : ℝ)] using
      sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N)) (fun _ ↦ 1) d_i)
  refine (sum_le_sum fun l _ ↦ pow_le_pow_left₀ (abs_nonneg _)
    (abs_commWeight_sub_commWeight_le ha X Xbar i l) 2).trans ?_
  have hexp : ∑ l : Fin N, ((Lₐ / ((N : ℝ) * c₁)) * d_i l +
      (c₂ * Lₐ / ((N : ℝ) ^ 2 * c₁ ^ 2)) * D) ^ 2 = (Lₐ ^ 2 / ((N : ℝ) ^ 2 * c₁ ^ 2)) *
      (S + (2 * (c₂ / c₁) + (c₂ / c₁) ^ 2) * (D ^ 2 / (N : ℝ))) := by
    trans ∑ l : Fin N, ((Lₐ ^ 2 / ((N : ℝ) ^ 2 * c₁ ^ 2)) * d_i l ^ 2 +
      (2 * c₂ * Lₐ ^ 2 / ((N : ℝ) ^ 3 * c₁ ^ 3)) * D * d_i l +
      (c₂ ^ 2 * Lₐ ^ 2 / ((N : ℝ) ^ 4 * c₁ ^ 4)) * D ^ 2)
    · exact sum_congr rfl fun l _ ↦ by ring
    · simp only [S, D, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN.ne', hc₁.ne']; ring
  rw [hexp]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hD_div (by positivity))) (by positivity)).trans_eq (by ring)

/-- Single-step quadratic Frobenius bound on `velDiscrepancyI1` whenever `‖Δ^x‖_F ≤ M` and
`‖Δ^{\bar x}‖_F ≤ M`. -/
theorem sum_norm_sq_velDiscrepancyI1_le_of_le_threshold [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (κ h : ℝ) (X V Xbar : ParticleEnsemble N d)
    (hx : frobPairNorm X ≤ flockingThreshold c₁ c₂ Lₐ N)
    (hxbar : frobPairNorm Xbar ≤ flockingThreshold c₁ c₂ Lₐ N) :
    ∑ i : Fin N, ∑ j : Fin N, ‖velDiscrepancyI1 a κ h X V Xbar i j‖ ^ 2 ≤
      (16 * h ^ 2 * κ ^ 2 * Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) *
        (1 + c₂ / c₁) ^ 2 * frobPairNorm V ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hc₁ := ha.c₁_pos; have hc₂ := ha.c₂_pos; have hLₐ := ha.Lₐ_pos
  set M := flockingThreshold c₁ c₂ Lₐ N; set K := (Lₐ ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  let P₁ : Fin N → Fin N → ℝ := fun i j ↦
    (∑ l : Fin N, |commWeight a X i l - commWeight a Xbar i l| ^ 2) * ((N : ℝ) * ‖V j - V i‖ ^ 2)
  let P₂ : Fin N → Fin N → ℝ := fun i j ↦ 2 * (N : ℝ) * phiLip c₁ c₂ Lₐ N ^ 2 *
    (‖X i - X j‖ ^ 2 + ‖Xbar i - Xbar j‖ ^ 2) * frobPairNorm V ^ 2
  have hpoint : ∀ i j : Fin N,
      ‖velDiscrepancyI1 a κ h X V Xbar i j‖ ^ 2 ≤ 2 * h ^ 2 * κ ^ 2 * (P₁ i j + P₂ i j) := by
    intro i j
    have hsplit : (∑ l : Fin N, (commWeight a X i l - commWeight a Xbar i l) • (V l - V i)) -
          ∑ l : Fin N, (commWeight a X j l - commWeight a Xbar j l) • (V l - V j) =
        (∑ l : Fin N, (commWeight a X i l - commWeight a Xbar i l) • (V j - V i)) +
          ∑ l : Fin N, ((commWeight a X i l - commWeight a X j l) -
            (commWeight a Xbar i l - commWeight a Xbar j l)) • (V l - V j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by
        rw [show V l - V i = (V j - V i) + (V l - V j) by abel]
        simp only [smul_add, sub_smul, smul_sub]; abel
    have hU1 : ‖∑ l : Fin N, (commWeight a X i l - commWeight a Xbar i l) • (V j - V i)‖ ^ 2 ≤
        P₁ i j := by
      simpa only [P₁, sq_abs, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
        norm_sum_smul_sq_le univ (fun l ↦ commWeight a X i l - commWeight a Xbar i l)
          (fun _ ↦ V j - V i)
    have hU2 : ‖∑ l : Fin N, ((commWeight a X i l - commWeight a X j l) -
        (commWeight a Xbar i l - commWeight a Xbar j l)) • (V l - V j)‖ ^ 2 ≤ P₂ i j := by
      have h_each : ∀ l : Fin N, ((commWeight a X i l - commWeight a X j l) -
            (commWeight a Xbar i l - commWeight a Xbar j l)) ^ 2 ≤
          2 * phiLip c₁ c₂ Lₐ N ^ 2 * (‖X i - X j‖ ^ 2 + ‖Xbar i - Xbar j‖ ^ 2) := fun l ↦ by
        have hx_l := sq_commWeight_sub_le ha X i j l
        have hxbar_l := sq_commWeight_sub_le ha Xbar i j l
        nlinarith [sq_nonneg ((commWeight a X i l - commWeight a X j l) +
          (commWeight a Xbar i l - commWeight a Xbar j l))]
      have hw : ∑ l : Fin N, ((commWeight a X i l - commWeight a X j l) -
            (commWeight a Xbar i l - commWeight a Xbar j l)) ^ 2 ≤
          2 * (N : ℝ) * phiLip c₁ c₂ Lₐ N ^ 2 * (‖X i - X j‖ ^ 2 + ‖Xbar i - Xbar j‖ ^ 2) :=
        (sum_le_sum fun l _ ↦ h_each l).trans_eq (by
          simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      have hv : ∑ l : Fin N, ‖V l - V j‖ ^ 2 ≤ frobPairNorm V ^ 2 := by
        rw [frobPairNorm_sq, Finset.sum_comm]
        exact single_le_sum (f := fun s : Fin N ↦ ∑ r : Fin N, ‖V r - V s‖ ^ 2)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ j)
      exact (norm_sum_smul_sq_le univ _ _).trans
        (mul_le_mul hw hv (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    rw [velDiscrepancyI1_apply, ← smul_sub, hsplit]
    exact norm_smul_add_sq_le h κ hU1 hU2
  have hpart1 : ∑ i : Fin N, ∑ j : Fin N, P₁ i j ≤
      K * frobPairDiffNorm X Xbar ^ 2 * frobPairNorm V ^ 2 := by
    have hrow : ∀ i : Fin N,
        ∑ l : Fin N, ‖(X i - X l) - (Xbar i - Xbar l)‖ ^ 2 ≤ frobPairDiffNorm X Xbar ^ 2 :=
      fun i ↦ by
        rw [frobPairDiffNorm_sq]
        exact single_le_sum (f := fun r ↦ ∑ s : Fin N, ‖(X r - X s) - (Xbar r - Xbar s)‖ ^ 2)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ i)
    refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      ((sum_sq_commWeight_sub_commWeight_le ha X Xbar i).trans
        (mul_le_mul_of_nonneg_left (hrow i) (by positivity))) (by positivity)).trans ?_
    simp only [← Finset.mul_sum, show ∑ i : Fin N, ∑ j : Fin N, ‖V j - V i‖ ^ 2 =
      frobPairNorm V ^ 2 by rw [frobPairNorm_sq, Finset.sum_comm]]
    rw [show ((Lₐ ^ 2 / ((N : ℝ) ^ 2 * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2 *
          frobPairDiffNorm X Xbar ^ 2) * ((N : ℝ) * frobPairNorm V ^ 2) =
        (K / (N : ℝ)) * frobPairDiffNorm X Xbar ^ 2 * frobPairNorm V ^ 2 by
      dsimp [K]; field_simp [hN.ne', hc₁.ne']]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_self hK_nn hN1) (sq_nonneg _)) (sq_nonneg _)
  have hpart2 : ∑ i : Fin N, ∑ j : Fin N, P₂ i j ≤
      2 * K * (frobPairNorm X ^ 2 + frobPairNorm Xbar ^ 2) * frobPairNorm V ^ 2 := by
    have hK_phi : (N : ℝ) * phiLip c₁ c₂ Lₐ N ^ 2 ≤ K :=
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _) :
        (N : ℝ) * phiLip c₁ c₂ Lₐ N ^ 2 ≤ ((N : ℝ) * phiLip c₁ c₂ Lₐ N) ^ 2).trans_eq
        (by rw [mul_phiLip]; dsimp [K]; ring)
    simp only [P₂, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← frobPairNorm_sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg _)
  have hsum_x : frobPairNorm X ^ 2 + frobPairNorm Xbar ^ 2 ≤ 2 * M ^ 2 := by
    linarith [pow_le_pow_left₀ (frobPairNorm_nonneg X) hx 2,
      pow_le_pow_left₀ (frobPairNorm_nonneg Xbar) hxbar 2]
  have hdiff_x : frobPairDiffNorm X Xbar ^ 2 ≤ 4 * M ^ 2 := by
    linarith [frobPairDiffNorm_sq_le X Xbar]
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hpoint i j).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_x hK_nn)
    (sq_nonneg (frobPairNorm V))
  have hb2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum_x (by positivity : 0 ≤ 2 * K)) (sq_nonneg (frobPairNorm V))
  exact (mul_le_mul_of_nonneg_left ((add_le_add hpart1 hpart2).trans (add_le_add hb1 hb2))
    (by positivity)).trans_eq (by dsimp [K]; ring)

/-- Quadratic Frobenius bound on `velDiscrepancyI1` along two discrete Motsch–Tadmor trajectories
satisfying the stability framework `(ℱ1)–(ℱ2)`. -/
theorem sum_norm_sq_velDiscrepancyI1_le [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ h : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h) (hh₁ : h < min 1 (1 / κ))
    {X V Xbar Vbar : ℕ → ParticleEnsemble N d}
    (hsol : IsDiscreteMTSol a κ h X V) (hsol_bar : IsDiscreteMTSol a κ h Xbar Vbar)
    (hx0 : max (frobPairNorm (X 0)) (frobPairNorm (Xbar 0)) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (hvbar0 : frobPairNorm (Vbar 0) <
      κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (n : ℕ) :
    ∑ i : Fin N, ∑ j : Fin N, ‖velDiscrepancyI1 a κ h (X n) (V n) (Xbar n) i j‖ ^ 2 ≤
      (16 * h ^ 2 * κ ^ 2 * Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) *
        (1 + c₂ / c₁) ^ 2 * frobPairNorm (V n) ^ 2 :=
  sum_norm_sq_velDiscrepancyI1_le_of_le_threshold ha κ h (X n) (V n) (Xbar n)
    (frobPairNorm_le_threshold_of_flocking ha hκ hh₀ hh₁ hsol
      ((le_max_left _ _).trans_lt hx0) hv0 n)
    (frobPairNorm_le_threshold_of_flocking ha hκ hh₀ hh₁ hsol_bar
      ((le_max_right _ _).trans_lt hx0) hvbar0 n)

/-- Single-step quadratic Frobenius bound on `velDiscrepancyI2` whenever `‖Δ^{\bar x}‖_F ≤ M`. -/
theorem sum_norm_sq_velDiscrepancyI2_le_of_le_threshold [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (κ h : ℝ) (Xbar V Vbar : ParticleEnsemble N d)
    (hxbar : frobPairNorm Xbar ≤ flockingThreshold c₁ c₂ Lₐ N) :
    ∑ i : Fin N, ∑ j : Fin N, ‖velDiscrepancyI2 a κ h Xbar V Vbar i j‖ ^ 2 ≤
      2 * h ^ 2 * κ ^ 2 *
        (mtAlphaMax a Xbar +
          (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / ((N : ℝ) * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2) *
        frobPairDiffNorm V Vbar ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); have hc₁ := ha.c₁_pos
  have ha_pos : ∀ r, 0 ≤ r → 0 < a r := fun r hr ↦ hc₁.trans_le (ha.bounds r hr).1
  let δ : Fin N → Fin N → EuclideanSpace ℝ (Fin d) := fun r s ↦ (V r - V s) - (Vbar r - Vbar s)
  set K := (Lₐ ^ 2 / ((N : ℝ) * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hpoint : ∀ i j : Fin N, ‖velDiscrepancyI2 a κ h Xbar V Vbar i j‖ ^ 2 ≤ 2 * h ^ 2 * κ ^ 2 *
      (mtAlphaPair a Xbar i j * ‖δ j i‖ ^ 2 +
        K * ‖Xbar i - Xbar j‖ ^ 2 * frobPairDiffNorm V Vbar ^ 2) := by
    intro i j
    let S : Finset (Fin N) := (univ.erase i).erase j
    have hsplit : ∑ l ∈ S, (commWeight a Xbar i l • δ l i - commWeight a Xbar j l • δ l j) =
        (∑ l ∈ S, commWeight a Xbar i l • δ j i) +
          ∑ l ∈ S, (commWeight a Xbar i l - commWeight a Xbar j l) • δ l j := by
      rw [← Finset.sum_add_distrib]; exact sum_congr rfl fun l _ ↦ by
        rw [show δ l i = δ j i + δ l j by dsimp [δ]; abel, smul_add, sub_smul]; abel
    have hterm1 : ‖∑ l ∈ S, commWeight a Xbar i l • δ j i‖ ^ 2 =
        mtAlphaPair a Xbar i j * ‖δ j i‖ ^ 2 := by
      by_cases hij : i = j
      · subst hij; simp [δ]
      · have h1 := sum_commWeight_eq_one ha_pos Xbar i
        rw [← add_sum_erase univ (fun l ↦ commWeight a Xbar i l) (mem_univ i),
          ← add_sum_erase (univ.erase i) _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)] at h1
        rw [← Finset.sum_smul, show ∑ l ∈ S, commWeight a Xbar i l =
          1 - commWeight a Xbar i j - commWeight a Xbar i i by dsimp [S]; linarith,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mtAlphaPair_apply]
    have hterm2 : ‖∑ l ∈ S, (commWeight a Xbar i l - commWeight a Xbar j l) • δ l j‖ ^ 2 ≤
        K * ‖Xbar i - Xbar j‖ ^ 2 * frobPairDiffNorm V Vbar ^ 2 := by
      have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin N)
      have hsum_w : ∑ l ∈ S, (commWeight a Xbar i l - commWeight a Xbar j l) ^ 2 ≤
          K * ‖Xbar i - Xbar j‖ ^ 2 := by
        refine (sum_le_sum fun l _ ↦ sq_commWeight_sub_le ha Xbar i j l).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcard
          (sq_nonneg _)).trans_eq ?_) (sq_nonneg _)
        dsimp [K]; rw [phiLip_def]; field_simp [hN.ne', hc₁.ne']
      have hsum_δ : ∑ l ∈ S, ‖δ l j‖ ^ 2 ≤ frobPairDiffNorm V Vbar ^ 2 := by
        rw [frobPairDiffNorm_sq, Finset.sum_comm]
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ ↦ sq_nonneg _).trans
          (single_le_sum (f := fun s : Fin N ↦ ∑ r : Fin N, ‖(V r - V s) - (Vbar r - Vbar s)‖ ^ 2)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ j))
      exact (norm_sum_smul_sq_le S _ _).trans (mul_le_mul hsum_w hsum_δ
        (sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hK_nn (sq_nonneg _)))
    rw [velDiscrepancyI2_apply]
    change ‖(h * κ) • ∑ l ∈ S, (commWeight a Xbar i l • δ l i -
      commWeight a Xbar j l • δ l j)‖ ^ 2 ≤ _
    rw [hsplit]; exact norm_smul_add_sq_le h κ hterm1.le hterm2
  have hxbar_sq := pow_le_pow_left₀ (frobPairNorm_nonneg Xbar) hxbar 2
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    (hpoint i j).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mtAlphaPair_le_mtAlphaMax a Xbar i j) (sq_nonneg _))
      le_rfl) (by positivity))).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    show ∑ i : Fin N, ∑ j : Fin N, ‖δ j i‖ ^ 2 = frobPairDiffNorm V Vbar ^ 2 by
      rw [frobPairDiffNorm_sq, Finset.sum_comm], ← frobPairNorm_sq]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hxbar_sq hK_nn) (sq_nonneg _)))
    (by positivity)).trans_eq (by dsimp [K]; ring)

/-- Quadratic Frobenius bound on `velDiscrepancyI2` along discrete Motsch–Tadmor trajectories
satisfying the stability framework `(ℱ1)–(ℱ2)` on `(X̄, V̄)`. -/
theorem sum_norm_sq_velDiscrepancyI2_le [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ h : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h) (hh₁ : h < min 1 (1 / κ))
    (V : ℕ → ParticleEnsemble N d) {Xbar Vbar : ℕ → ParticleEnsemble N d}
    (hsol_bar : IsDiscreteMTSol a κ h Xbar Vbar)
    (hxbar0 : frobPairNorm (Xbar 0) < flockingThreshold c₁ c₂ Lₐ N)
    (hvbar0 : frobPairNorm (Vbar 0) <
      κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (n : ℕ) :
    ∑ i : Fin N, ∑ j : Fin N, ‖velDiscrepancyI2 a κ h (Xbar n) (V n) (Vbar n) i j‖ ^ 2 ≤
      2 * h ^ 2 * κ ^ 2 *
        (mtAlphaMax a (Xbar n) +
          (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / ((N : ℝ) * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2) *
        frobPairDiffNorm (V n) (Vbar n) ^ 2 :=
  sum_norm_sq_velDiscrepancyI2_le_of_le_threshold ha κ h (Xbar n) (V n) (Vbar n)
    (frobPairNorm_le_threshold_of_flocking ha hκ hh₀ hh₁ hsol_bar hxbar0 hvbar0 n)

end CouplingBounds

section VelocityPropagation

private lemma sum_prod_mul_le {f g : Fin N × Fin N → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ∑ p : Fin N × Fin N, f p ^ 2 = A ^ 2)
    (hg : ∑ i : Fin N, ∑ j : Fin N, g (i, j) ^ 2 ≤ B ^ 2) :
    ∑ p : Fin N × Fin N, f p * g p ≤ A * B := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N × Fin N)) f g
  have hg' : ∑ p : Fin N × Fin N, g p ^ 2 ≤ B ^ 2 := (Fintype.sum_prod_type _).trans_le hg
  have hsq : (∑ p : Fin N × Fin N, f p * g p) ^ 2 ≤ (A * B) ^ 2 := by
    rw [mul_pow, ← hf]; exact hcs.trans (mul_le_mul_of_nonneg_left hg' (hf ▸ sq_nonneg A))
  exact le_of_sq_le_sq hsq (mul_nonneg hA hB)

/-- Single-step squared Frobenius propagation inequality for the velocity shape discrepancy
whenever `0 ≤ κ`, `0 ≤ h`, `h * κ ≤ 1`, `‖Δ^x(n)‖_F ≤ M`, and `‖Δ^{\bar x}(n)‖_F ≤ M`. -/
theorem discreteMT_vel_discrepancy_sq_step_of_le_threshold [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ h : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 ≤ κ) (hh : 0 ≤ h)
    (hhκ : h * κ ≤ 1) {X V Xbar Vbar : ℕ → ParticleEnsemble N d}
    (hsol : IsDiscreteMTSol a κ h X V) (hsol_bar : IsDiscreteMTSol a κ h Xbar Vbar) (n : ℕ)
    (hx : frobPairNorm (X n) ≤ flockingThreshold c₁ c₂ Lₐ N)
    (hxbar : frobPairNorm (Xbar n) ≤ flockingThreshold c₁ c₂ Lₐ N) :
    frobPairDiffNorm (V (n + 1)) (Vbar (n + 1)) ^ 2 ≤
      propCoeffC1 a c₁ c₂ Lₐ κ h (Xbar n) * frobPairDiffNorm (V n) (Vbar n) ^ 2 +
        propCoeffC2 a c₁ c₂ Lₐ κ h (Xbar n) * frobPairDiffNorm (V n) (Vbar n) *
          frobPairNorm (V n) +
        propCoeffC3 c₁ c₂ Lₐ κ h N * frobPairNorm (V n) ^ 2 := by
  rcases (show N = 1 ∨ 2 ≤ N by have := NeZero.pos N; omega) with hN1 | hN2
  · subst hN1
    have hz : ∀ W : ParticleEnsemble 1 d, frobPairNorm W = 0 := fun W ↦ by simp [frobPairNorm_def]
    simp [frobPairDiffNorm_eq_frobPairNorm_sub, hz]
  · have hc₁ := ha.c₁_pos; have hc₂ := ha.c₂_pos; have hLₐ := ha.Lₐ_pos
    set M := flockingThreshold c₁ c₂ Lₐ N
    set lam := mtLambdaMin a (Xbar n); set alp := mtAlphaMax a (Xbar n)
    have hM_nn : 0 ≤ M := (flockingThreshold_pos hc₁ hc₂ hLₐ).le
    have hV_nn := frobPairNorm_nonneg (V n); have hVd_nn := frobPairDiffNorm_nonneg (V n) (Vbar n)
    have hN1_le : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hhκ_nn : 0 ≤ h * κ := mul_nonneg hh hκ
    have h1lam_nn : 0 ≤ 1 - h * κ * lam := by
      let i₀ : Fin N := ⟨0, by omega⟩; let j₀ : Fin N := ⟨1, by omega⟩
      exact (abs_nonneg _).trans
        (abs_one_sub_mul_mtLambdaPair_le ha (Xbar n) (by simp [i₀, j₀] : i₀ ≠ j₀) hhκ_nn hhκ)
    let δ : Fin N × Fin N → ℝ := fun p ↦ ‖(V n p.1 - V n p.2) - (Vbar n p.1 - Vbar n p.2)‖
    let I₁ : Fin N × Fin N → ℝ := fun p ↦ ‖velDiscrepancyI1 a κ h (X n) (V n) (Xbar n) p.1 p.2‖
    let I₂ : Fin N × Fin N → ℝ := fun p ↦ ‖velDiscrepancyI2 a κ h (Xbar n) (V n) (Vbar n) p.1 p.2‖
    have hstep_pair : ∀ i j : Fin N,
        ‖(V (n + 1) i - V (n + 1) j) - (Vbar (n + 1) i - Vbar (n + 1) j)‖ ^ 2 ≤
          (1 - h * κ * lam) ^ 2 * δ (i, j) ^ 2 + 2 * I₁ (i, j) ^ 2 + 2 * I₂ (i, j) ^ 2 +
            2 * (1 - h * κ * lam) * (δ (i, j) * I₁ (i, j) + δ (i, j) * I₂ (i, j)) := fun i j ↦ by
      have hlam_δ : |1 - h * κ * mtLambdaPair a (Xbar n) i j| * δ (i, j) ≤
          (1 - h * κ * lam) * δ (i, j) := by
        by_cases hij : i = j
        · subst hij; simp [δ]
        · exact mul_le_mul_of_nonneg_right
            (abs_one_sub_mul_mtLambdaPair_le ha (Xbar n) hij hhκ_nn hhκ) (norm_nonneg _)
      have htri : ‖(V (n + 1) i - V (n + 1) j) - (Vbar (n + 1) i - Vbar (n + 1) j)‖ ≤
          (1 - h * κ * lam) * δ (i, j) + (I₁ (i, j) + I₂ (i, j)) := by
        rw [discreteMT_vel_discrepancy_decomp_eq hsol hsol_bar n i j, add_assoc]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]; exact add_le_add hlam_δ (norm_add_le _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (by nlinarith [sq_nonneg (I₁ (i, j) - I₂ (i, j))])
    have hδ_sq : ∑ p : Fin N × Fin N, δ p ^ 2 = frobPairDiffNorm (V n) (Vbar n) ^ 2 := by
      rw [frobPairDiffNorm_sq, Fintype.sum_prod_type]
    have hI1 :=
      sum_norm_sq_velDiscrepancyI1_le_of_le_threshold ha κ h (X n) (V n) (Xbar n) hx hxbar
    have hI2 :=
      sum_norm_sq_velDiscrepancyI2_le_of_le_threshold ha κ h (Xbar n) (V n) (Vbar n) hxbar
    set B₁ := (4 * h * κ * Lₐ * M / c₁) * (1 + c₂ / c₁) * frobPairNorm (V n)
    have hcs1 : ∑ p : Fin N × Fin N, δ p * I₁ p ≤ frobPairDiffNorm (V n) (Vbar n) * B₁ :=
      sum_prod_mul_le hVd_nn (by dsimp [B₁]; positivity) hδ_sq
        (hI1.trans_eq (by dsimp [B₁, M]; ring))
    set R := alp + (Lₐ ^ 2 * M ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2
    have hR_nn : 0 ≤ R := add_nonneg (mtAlphaMax_nonneg a (Xbar n)) (by positivity)
    set B₂ := √2 * h * κ * √R * frobPairDiffNorm (V n) (Vbar n)
    have hcs2 : ∑ p : Fin N × Fin N, δ p * I₂ p ≤ frobPairDiffNorm (V n) (Vbar n) * B₂ := by
      have hdiv : Lₐ ^ 2 * M ^ 2 / ((N : ℝ) * c₁ ^ 2) ≤ Lₐ ^ 2 * M ^ 2 / c₁ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc₁)
          (le_mul_of_one_le_left (sq_nonneg _) hN1_le)
      have hB₂_sq : B₂ ^ 2 = 2 * h ^ 2 * κ ^ 2 * R * frobPairDiffNorm (V n) (Vbar n) ^ 2 := by
        dsimp [B₂]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hR_nn]
      exact sum_prod_mul_le hVd_nn (by dsimp [B₂]; positivity) hδ_sq
        ((hI2.trans (by dsimp [R, alp, M]; gcongr)).trans_eq hB₂_sq.symm)
    rw [frobPairDiffNorm_sq]
    refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hstep_pair i j).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Fintype.sum_prod_type (fun p ↦ δ p ^ 2), hδ_sq,
      ← Fintype.sum_prod_type (fun p ↦ δ p * I₁ p), ← Fintype.sum_prod_type (fun p ↦ δ p * I₂ p)]
    refine (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hI1 zero_le_two))
      (mul_le_mul_of_nonneg_left hI2 zero_le_two))
      (mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2) (mul_nonneg zero_le_two h1lam_nn))).trans_eq
      ?_
    rw [propCoeffC1_apply, propCoeffC2_apply, propCoeffC3_apply]
    dsimp [B₁, B₂, R, M, lam, alp]; ring

/-- One-step squared Frobenius propagation inequality for the velocity shape discrepancy along two
discrete Motsch–Tadmor trajectories satisfying the stability framework `(ℱ1)–(ℱ2)`. -/
theorem discreteMT_vel_discrepancy_sq_step [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ h : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h) (hh₁ : h < min 1 (1 / κ))
    {X V Xbar Vbar : ℕ → ParticleEnsemble N d}
    (hsol : IsDiscreteMTSol a κ h X V) (hsol_bar : IsDiscreteMTSol a κ h Xbar Vbar)
    (hx0 : max (frobPairNorm (X 0)) (frobPairNorm (Xbar 0)) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (hvbar0 : frobPairNorm (Vbar 0) <
      κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (n : ℕ) :
    frobPairDiffNorm (V (n + 1)) (Vbar (n + 1)) ^ 2 ≤
      propCoeffC1 a c₁ c₂ Lₐ κ h (Xbar n) * frobPairDiffNorm (V n) (Vbar n) ^ 2 +
        propCoeffC2 a c₁ c₂ Lₐ κ h (Xbar n) * frobPairDiffNorm (V n) (Vbar n) *
          frobPairNorm (V n) +
        propCoeffC3 c₁ c₂ Lₐ κ h N * frobPairNorm (V n) ^ 2 :=
  discreteMT_vel_discrepancy_sq_step_of_le_threshold ha hκ.le hh₀.le
    ((lt_div_iff₀ hκ).mp (hh₁.trans_le (min_le_right _ _))).le hsol hsol_bar n
    (frobPairNorm_le_threshold_of_flocking ha hκ hh₀ hh₁ hsol
      ((le_max_left _ _).trans_lt hx0) hv0 n)
    (frobPairNorm_le_threshold_of_flocking ha hκ hh₀ hh₁ hsol_bar
      ((le_max_right _ _).trans_lt hx0) hvbar0 n)

end VelocityPropagation

end Papers.arxiv_2408_10213
