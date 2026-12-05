module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2410_14811.FunctionSetLimit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Epismooth Functions, Epismooth Gradient Methods, and Local Hessian Criterion

Formalization of the first half of Section 6 of `EpiSmooth.tex` from
`arXiv:2410.14811`:

1. **Epismooth gradient method (`Eqn:Epi-GM`, `Fig:EpiSmoothGD_Diagram`)**: normalized iterates
   `epiGMNext` / `IsEpiGMTrajectory`, uniform step bound `‖(h / (L √(‖g‖^2 + 1))) • g‖ ≤ |h| / L`
   independent of `‖g‖`, and unique minimization of `epiBallUB` at the ball-center step `h = 1`.
2. **Closed-form `(I + g gᵀ)^{-1/2}` & `M(x)` (`Eqn:epismooth-hessian`)**: explicit rank-1 formulas
   `epiSmoothHalf` and `epiSmoothInvSqrt` matching `CFC.sqrt`, symmetric matrix
   `epiSmoothMatrix`, and exact Rayleigh/max-eigenvalue equivalence.
3. **Second-order local characterization & boundary counterexample (`Prop:EpiSmooth-Properties`)**:
   - Necessity: `IsLocallyBallEpiSmoothAt L f g x → hM.maxEigenvalue ≤ L`.
   - Sharp repaired sufficiency: `0 < L → hM.maxEigenvalue < L → IsLocallyBallEpiSmoothAt L f g x`.
   - Boundary counterexample: `f(y) = (1 / 2) * ‖y‖^2 + ‖y‖^4` at `x = 0`,
     `L = 1 = λ_max(M(0))` is not locally `1`-epismooth (`README.md#formalization-notes`).
4. **`-log x` example (`EpiSmooth.tex`, lines 41–49)**: convexity of `negLogEReal`, sharp bound
   `x⁻² / (1 + x⁻²)^(3/2) ≤ 2 / (3 * √3)` on `(0, ∞)`, and local `(2 / (3 * √3))`-epismoothness at
   every `x > 0` (including `x = 1 / √2`).

## Formalization Notes

- `Prop:EpiSmooth-Properties` (`EpiSmooth.tex:21-27`) claims `L ≥ λ_max(M(x))` is both necessary
  and sufficient for local `L`-epismoothness at `x`. Equality `L = λ_max(M(x))` does not suffice
  because higher-order terms of `f - b_x(·; L)` can be strictly positive
  (`prop_epiSmooth_boundary_counterexample`).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2410_14811

section EpiGMAndBallMin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step of the normalized epigraph gradient method (`Eqn:Epi-GM`):
`x_{i+1} = x_i - L⁻¹ • ∑ j ≤ i, (H i j / √(‖g j‖^2 + 1)) • g j`. -/
noncomputable def epiGMNext {N : ℕ} (x g : Fin (N + 1) → E) (H : Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ) (i : Fin N) : E :=
  x i.castSucc - L⁻¹ • ∑ j ∈ Finset.Iic i,
    (H i j / Real.sqrt (‖g j.castSucc‖ ^ 2 + 1)) • g j.castSucc

/-- Definitional unfolding of `epiGMNext`. -/
theorem epiGMNext_def {N : ℕ} (x g : Fin (N + 1) → E) (H : Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ) (i : Fin N) :
    epiGMNext x g H L i = x i.castSucc - L⁻¹ • ∑ j ∈ Finset.Iic i,
      (H i j / Real.sqrt (‖g j.castSucc‖ ^ 2 + 1)) • g j.castSucc := by rfl

/-- Predicate expressing that `x : Fin (N + 1) → E` follows `Epi-GM` with gradients `g`,
step-size matrix `H`, and smoothness parameter `L`. -/
def IsEpiGMTrajectory {N : ℕ} (x g : Fin (N + 1) → E) (H : Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ) : Prop :=
  ∀ i : Fin N, x i.succ = epiGMNext x g H L i

/-- Definitional unfolding of `IsEpiGMTrajectory`. -/
theorem isEpiGMTrajectory_def {N : ℕ} (x g : Fin (N + 1) → E) (H : Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ) : IsEpiGMTrajectory x g H L = ∀ i : Fin N, x i.succ = epiGMNext x g H L i := by rfl

/-- Normalized gradient norm bound: `‖(1 / √(‖g‖^2 + 1)) • g‖ < 1` for all `g : E`. -/
theorem norm_normalizedEpiGrad_lt_one (g : E) :
    ‖(1 / Real.sqrt (‖g‖ ^ 2 + 1)) • g‖ < 1 := by
  have hs_pos : 0 < Real.sqrt (‖g‖ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div, div_lt_one hs_pos]
  calc ‖g‖ = Real.sqrt (‖g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg g)).symm
    _ < Real.sqrt (‖g‖ ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- Step-length bound for diagonal `Epi-GM` (`EpiSmooth.tex`, line 11):
even as `‖g‖ → ∞`, the step `‖(h / (L √(‖g‖^2 + 1))) • g‖` stays bounded by `|h| / L` (`L > 0`). -/
theorem epiGM_diag_step_norm_le {h L : ℝ} (hL : 0 < L) (g : E) :
    ‖(h / (L * Real.sqrt (‖g‖ ^ 2 + 1))) • g‖ ≤ |h| / L := by
  have hs_pos : 0 < Real.sqrt (‖g‖ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have h1 : (h / (L * Real.sqrt (‖g‖ ^ 2 + 1))) • g =
      (h / L) • ((1 / Real.sqrt (‖g‖ ^ 2 + 1)) • g) := by
    rw [smul_smul]; congr 1; field_simp [hL.ne', hs_pos.ne']
  rw [h1, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hL]
  calc (|h| / L) * ‖(1 / Real.sqrt (‖g‖ ^ 2 + 1)) • g‖
      ≤ (|h| / L) * 1 := mul_le_mul_of_nonneg_left (norm_normalizedEpiGrad_lt_one g).le
        (div_nonneg (abs_nonneg h) hL.le)
    _ = |h| / L := mul_one _

/-- **Minimizer of `epiBallUB` (`EpiSmooth.tex`, line 11 & `Tikz_EpiSmoothFunctions.tex`)**:
for `0 < L`, `epiBallUB f g x L y ≥ f x + 1 / (L √(‖g x‖^2 + 1)) - 1 / L` for all `y : E`. -/
theorem epiBallUB_ge_min {L : ℝ} (hL : 0 < L) (f : E → ℝ) (g : E → E) (x y : E) :
    ((f x + 1 / (L * Real.sqrt (‖g x‖ ^ 2 + 1)) - 1 / L : ℝ) : EReal) ≤
      epiBallUB f g x L y := by
  rw [epiBallUB_def]; dsimp only
  set s : ℝ := Real.sqrt (‖g x‖ ^ 2 + 1)
  set r2 : ℝ := (1 / L) ^ 2 - ‖y - x + (1 / (L * s)) • g x‖ ^ 2
  by_cases hr2 : 0 ≤ r2
  · simp only [hr2, ↓reduceIte, EReal.coe_le_coe_iff]
    have hr2_le : r2 ≤ (1 / L) ^ 2 := sub_le_self _ (sq_nonneg _)
    have hsqrt_le : Real.sqrt r2 ≤ 1 / L :=
      (Real.sqrt_le_sqrt hr2_le).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  · simp only [hr2, ↓reduceIte, le_top]

/-- Equality characterization for `epiBallUB_ge_min`: achieved uniquely at the ball-center
projection `x - (1 / (L √(‖g x‖^2 + 1))) • g x` (diagonal `Epi-GM` step `h = 1`). -/
theorem epiBallUB_eq_min_iff {L : ℝ} (hL : 0 < L) (f : E → ℝ) (g : E → E) (x y : E) :
    epiBallUB f g x L y =
      ((f x + 1 / (L * Real.sqrt (‖g x‖ ^ 2 + 1)) - 1 / L : ℝ) : EReal) ↔
      y = x - (1 / (L * Real.sqrt (‖g x‖ ^ 2 + 1))) • g x := by
  rw [epiBallUB_def]; dsimp only
  set s : ℝ := Real.sqrt (‖g x‖ ^ 2 + 1)
  set r2 : ℝ := (1 / L) ^ 2 - ‖y - x + (1 / (L * s)) • g x‖ ^ 2
  constructor
  · intro hEq
    by_cases hr2 : 0 ≤ r2
    · simp only [hr2, ↓reduceIte, EReal.coe_eq_coe_iff] at hEq
      have hsqrt_eq : Real.sqrt r2 = 1 / L := by linarith
      have hr2_eq : r2 = (1 / L) ^ 2 := by rw [← hsqrt_eq, Real.sq_sqrt hr2]
      have hnorm0 : ‖y - x + (1 / (L * s)) • g x‖ = 0 :=
        sq_eq_zero_iff.1 (by dsimp only [r2] at hr2_eq; linarith)
      have hvec : y - x + (1 / (L * s)) • g x = 0 := norm_eq_zero.1 hnorm0
      calc y = (y - x + (1 / (L * s)) • g x) + (x - (1 / (L * s)) • g x) := by abel
        _ = x - (1 / (L * s)) • g x := by rw [hvec, zero_add]
    · simp only [hr2, ↓reduceIte] at hEq; exact absurd hEq (EReal.top_ne_coe _)
  · intro hy; subst hy
    have hdiff : x - (1 / (L * s)) • g x - x + (1 / (L * s)) • g x = 0 := by abel
    have hr2_eq : r2 = (1 / L) ^ 2 := by
      dsimp only [r2]; rw [hdiff, norm_zero, zero_pow two_ne_zero, sub_zero]
    have hnn : 0 ≤ (1 / L) ^ 2 := sq_nonneg _
    rw [hr2_eq]
    simp only [hnn, ↓reduceIte, Real.sqrt_sq (by positivity : 0 ≤ 1 / L)]

end EpiGMAndBallMin

section LocalTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local epismoothness at `x` (`EpiSmooth.tex`, lines 26, 31–38):
`f` is bounded above by `epiBallUB f g x L` on some open ball around `x` (`0 < L`). -/
def IsLocallyBallEpiSmoothAt (L : ℝ) (f : E → ℝ) (g : E → E) (x : E) : Prop :=
  0 < L ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, (f y : EReal) ≤ epiBallUB f g x L y

/-- Definitional unfolding of `IsLocallyBallEpiSmoothAt`. -/
theorem isLocallyBallEpiSmoothAt_def (L : ℝ) (f : E → ℝ) (g : E → E) (x : E) :
    IsLocallyBallEpiSmoothAt L f g x =
      (0 < L ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, (f y : EReal) ≤ epiBallUB f g x L y) := by
  rfl

private lemma epiBallUB_rad_sq_diff_local {L s : ℝ} (hL : 0 < L) {g h : E}
    (hs : s = Real.sqrt (‖g‖ ^ 2 + 1)) :
    (1 / L) ^ 2 - ‖h + (1 / (L * s)) • g‖ ^ 2 =
      1 / (L * s) ^ 2 - (2 / (L * s)) * ⟪g, h⟫_ℝ - ‖h‖ ^ 2 := by
  have hs_pos : 0 < s := hs ▸ Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = ‖g‖ ^ 2 + 1 := hs ▸ Real.sq_sqrt (by positivity)
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_of_nonneg (by positivity), real_inner_comm h g]
  field_simp [hL.ne', hs_pos.ne']
  linear_combination hs_sq

private lemma epiBallUB_cubic_identity {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (u nh2 r2 : ℝ)
    (hr2 : r2 = 1 / (L * s) ^ 2 - (2 / (L * s)) * u - nh2) :
    let B := 1 / (L * s) - u - (L * s / 2) * (nh2 + u ^ 2)
    B ^ 2 - r2 = L * s * u * (nh2 + u ^ 2) + ((L * s) ^ 2 / 4) * (nh2 + u ^ 2) ^ 2 := by
  intro B; dsimp only [B]; rw [hr2]; field_simp [hL.ne', hs.ne']; ring

/-- **Second-order expansion of `epiBallUB` (`EpiSmooth.tex`, line 38)**:
for `0 < L`, `epiBallUB f g x L (x + h)` equals
`f x + ⟪g x, h⟫_ℝ + (L * √(‖g x‖^2 + 1) / 2) * (‖h‖^2 + ⟪g x, h⟫_ℝ^2) + O(‖h‖^3)` near `h = 0`. -/
theorem epiBallUB_second_order_approx {L : ℝ} (hL : 0 < L) (f : E → ℝ) (g : E → E) (x : E) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ h : E, ‖h‖ < r →
      ∃ b : ℝ, epiBallUB f g x L (x + h) = (b : EReal) ∧
        |b - (f x + ⟪g x, h⟫_ℝ +
          (L * Real.sqrt (‖g x‖ ^ 2 + 1) / 2) * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2))| ≤
          C * ‖h‖ ^ 3 := by
  set s : ℝ := Real.sqrt (‖g x‖ ^ 2 + 1)
  have hs_ge1 : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖g x‖])
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  set A : ℝ := L * s
  have hA_pos : 0 < A := mul_pos hL hs_pos
  set K : ℝ := ‖g x‖ + 1
  have hK_pos : 0 < K := by positivity
  set Q : ℝ := 1 + ‖g x‖ ^ 2
  have hQ_pos : 0 < Q := by positivity
  set r : ℝ := min (1 / (8 * A * K)) (min (1 / (2 * A)) (min 1 (1 / (4 * A * A * Q))))
  have hr_pos : 0 < r :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min one_pos (by positivity)))
  have hr_K : r ≤ 1 / (8 * A * K) := min_le_left _ _
  have hr_A : r ≤ 1 / (2 * A) := (min_le_right _ _).trans (min_le_left _ _)
  have hr_one : r ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_Q : r ≤ 1 / (4 * A * A * Q) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set C : ℝ := 2 * A * (A * ‖g x‖ * Q + (A ^ 2 / 4) * Q ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨r, C, hr_pos, hC_nn, fun h hh ↦ ?_⟩
  have h_le1 : ‖h‖ ≤ 1 := hh.le.trans hr_one
  set u : ℝ := ⟪g x, h⟫_ℝ
  have hu_abs : |u| ≤ ‖g x‖ * ‖h‖ := abs_real_inner_le_norm (g x) h
  have hKr : K * r ≤ 1 / (8 * A) := by
    calc K * r ≤ K * (1 / (8 * A * K)) := mul_le_mul_of_nonneg_left hr_K hK_pos.le
      _ = 1 / (8 * A) := by field_simp [hK_pos.ne', hA_pos.ne']
  have hu_bd : |u| ≤ 1 / (8 * A) := by
    calc |u| ≤ ‖g x‖ * ‖h‖ := hu_abs
      _ ≤ K * r := mul_le_mul (by linarith) hh.le (norm_nonneg h) hK_pos.le
      _ ≤ 1 / (8 * A) := hKr
  have hquad_le : ‖h‖ ^ 2 + u ^ 2 ≤ Q * ‖h‖ ^ 2 := by
    have hsq : u ^ 2 ≤ (‖g x‖ * ‖h‖) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
    dsimp only [Q]; nlinarith
  have hnorm_h_sq : ‖h‖ ^ 2 ≤ 1 / (4 * A ^ 2) := by
    have h2 : ‖h‖ ≤ 1 / (2 * A) := hh.le.trans hr_A
    calc ‖h‖ ^ 2 ≤ (1 / (2 * A)) ^ 2 := pow_le_pow_left₀ (norm_nonneg h) h2 2
      _ = 1 / (4 * A ^ 2) := by ring
  have hquad_bd : (A / 2) * (‖h‖ ^ 2 + u ^ 2) ≤ 1 / (8 * A) := by
    have hQr : A * Q * r ≤ 1 / (4 * A) := by
      calc A * Q * r ≤ A * Q * (1 / (4 * A * A * Q)) :=
            mul_le_mul_of_nonneg_left hr_Q (by positivity)
        _ = 1 / (4 * A) := by field_simp [hA_pos.ne', hQ_pos.ne']
    have hq1 : Q * ‖h‖ ^ 2 ≤ Q * r := by
      refine mul_le_mul_of_nonneg_left ?_ hQ_pos.le
      nlinarith [norm_nonneg h, hh]
    calc (A / 2) * (‖h‖ ^ 2 + u ^ 2)
        ≤ (A / 2) * (Q * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hquad_le (by positivity)
      _ ≤ (A / 2) * (Q * r) := mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ = (1 / 2) * (A * Q * r) := by ring
      _ ≤ (1 / 2) * (1 / (4 * A)) := mul_le_mul_of_nonneg_left hQr (by positivity)
      _ = 1 / (8 * A) := by ring
  set r2 : ℝ := (1 / L) ^ 2 - ‖(x + h) - x + (1 / (L * s)) • g x‖ ^ 2
  have hr2_exp : r2 = 1 / A ^ 2 - (2 / A) * u - ‖h‖ ^ 2 := by
    dsimp only [r2, A, u]; rw [add_sub_cancel_left]
    exact epiBallUB_rad_sq_diff_local hL (rfl : s = _)
  have hr2_nn : 0 ≤ r2 := by
    have h2u : (2 / A) * u ≤ (2 / A) * (1 / (8 * A)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self u).trans hu_bd) (by positivity)
    have h2u' : (2 / A) * u ≤ 1 / (4 * A ^ 2) :=
      h2u.trans_eq (by field_simp [hA_pos.ne']; ring)
    have hpos_r2 : 1 / (2 * A ^ 2) ≤ 1 / A ^ 2 - (2 / A) * u - ‖h‖ ^ 2 := by
      have : 1 / A ^ 2 = 1 / (2 * A ^ 2) + 1 / (4 * A ^ 2) + 1 / (4 * A ^ 2) := by
        field_simp [hA_pos.ne']; ring
      linarith
    have hpos0 : 0 ≤ 1 / (2 * A ^ 2) := by positivity
    linarith [hr2_exp]
  set B : ℝ := 1 / A - u - (A / 2) * (‖h‖ ^ 2 + u ^ 2)
  have hB_ge : 1 / (2 * A) ≤ B := by
    have hu_le : u ≤ 1 / (8 * A) := (le_abs_self u).trans hu_bd
    have hsum : (1 : ℝ) / (2 * A) ≤ 1 / A - 1 / (8 * A) - 1 / (8 * A) := by
      field_simp [hA_pos.ne']; norm_num
    dsimp only [B]; linarith only [hu_le, hquad_bd, hsum]
  have hden_ge : 1 / (2 * A) ≤ B + Real.sqrt r2 := by linarith [Real.sqrt_nonneg r2]
  have hden_pos : 0 < B + Real.sqrt r2 := lt_of_lt_of_le (by positivity) hden_ge
  have hcub : B ^ 2 - r2 = A * u * (‖h‖ ^ 2 + u ^ 2) + (A ^ 2 / 4) * (‖h‖ ^ 2 + u ^ 2) ^ 2 :=
    epiBallUB_cubic_identity hL hs_pos u (‖h‖ ^ 2) r2 hr2_exp
  have hcub_abs : |B ^ 2 - r2| ≤ (A * ‖g x‖ * Q + (A ^ 2 / 4) * Q ^ 2) * ‖h‖ ^ 3 := by
    have h1 : |A * u * (‖h‖ ^ 2 + u ^ 2)| ≤ A * ‖g x‖ * Q * ‖h‖ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos hA_pos, abs_of_nonneg (by positivity : 0 ≤ ‖h‖ ^ 2 + u ^ 2)]
      calc A * |u| * (‖h‖ ^ 2 + u ^ 2)
          ≤ A * (‖g x‖ * ‖h‖) * (Q * ‖h‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu_abs hA_pos.le) hquad_le (by positivity)
              (by positivity)
        _ = A * ‖g x‖ * Q * ‖h‖ ^ 3 := by ring
    have h2 : |(A ^ 2 / 4) * (‖h‖ ^ 2 + u ^ 2) ^ 2| ≤ (A ^ 2 / 4) * Q ^ 2 * ‖h‖ ^ 3 := by
      rw [abs_of_nonneg (by positivity)]
      have hsq : (‖h‖ ^ 2 + u ^ 2) ^ 2 ≤ (Q * ‖h‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hquad_le 2
      have hpow4 : ‖h‖ ^ 4 ≤ ‖h‖ ^ 3 := by
        calc ‖h‖ ^ 4 = ‖h‖ ^ 3 * ‖h‖ := by ring
          _ ≤ ‖h‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left h_le1 (by positivity)
          _ = ‖h‖ ^ 3 := mul_one _
      calc (A ^ 2 / 4) * (‖h‖ ^ 2 + u ^ 2) ^ 2
          ≤ (A ^ 2 / 4) * (Q ^ 2 * ‖h‖ ^ 4) := by
            refine mul_le_mul_of_nonneg_left (hsq.trans_eq (by ring)) (by positivity)
        _ ≤ (A ^ 2 / 4) * (Q ^ 2 * ‖h‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow4 (by positivity))
              (by positivity)
        _ = (A ^ 2 / 4) * Q ^ 2 * ‖h‖ ^ 3 := by ring
    calc |B ^ 2 - r2|
        = |A * u * (‖h‖ ^ 2 + u ^ 2) + (A ^ 2 / 4) * (‖h‖ ^ 2 + u ^ 2) ^ 2| := by rw [hcub]
      _ ≤ |A * u * (‖h‖ ^ 2 + u ^ 2)| + |(A ^ 2 / 4) * (‖h‖ ^ 2 + u ^ 2) ^ 2| := abs_add_le _ _
      _ ≤ A * ‖g x‖ * Q * ‖h‖ ^ 3 + (A ^ 2 / 4) * Q ^ 2 * ‖h‖ ^ 3 := add_le_add h1 h2
      _ = (A * ‖g x‖ * Q + (A ^ 2 / 4) * Q ^ 2) * ‖h‖ ^ 3 := by ring
  set b : ℝ := f x + 1 / A - Real.sqrt r2
  refine ⟨b, ?_, ?_⟩
  · rw [epiBallUB_def]; dsimp only
    change (if 0 ≤ r2 then ((f x + 1 / A - Real.sqrt r2 : ℝ) : EReal) else ⊤) = (b : EReal)
    simp only [hr2_nn, ↓reduceIte]; rfl
  · have hdiff_eq : b - (f x + u + (A / 2) * (‖h‖ ^ 2 + u ^ 2)) = B - Real.sqrt r2 := by
      dsimp only [b, B]; ring
    have hfrac : B - Real.sqrt r2 = (B ^ 2 - r2) / (B + Real.sqrt r2) := by
      have hsq : B ^ 2 - (Real.sqrt r2) ^ 2 = B ^ 2 - r2 := by rw [Real.sq_sqrt hr2_nn]
      field_simp [hden_pos.ne']; linarith [hsq]
    rw [hdiff_eq, hfrac, abs_div, abs_of_pos hden_pos]
    calc |B ^ 2 - r2| / (B + Real.sqrt r2)
        ≤ ((A * ‖g x‖ * Q + (A ^ 2 / 4) * Q ^ 2) * ‖h‖ ^ 3) / (1 / (2 * A)) :=
          div_le_div₀ (by positivity) hcub_abs (by positivity) hden_ge
      _ = C * ‖h‖ ^ 3 := by
          dsimp only [C]; rw [div_div_eq_mul_div, div_one]; ring

/-- Second-order Taylor expansion for a function `f` with neighborhood derivative `innerSL ℝ (g y)`
and Hessian `T : E →L[ℝ] E` at `x`. -/
theorem f_second_order_approx {f : E → ℝ} {g : E → E} {x : E} {T : E →L[ℝ] E}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (innerSL ℝ (g y)) y) (hg : HasFDerivAt g T x) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ h : E, ‖h‖ < r →
      |f (x + h) - f x - ⟪g x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪T h, h⟫_ℝ| ≤ ε * ‖h‖ ^ 2 := by
  intro ε hε
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.1 hf
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.1 <|
    (hg.isLittleO.bound hε).mono fun y hy ↦ hy
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun h hh ↦ ?_⟩
  have hh1 : ‖h‖ < r₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : ‖h‖ < r₂ := lt_of_lt_of_le hh (min_le_right _ _)
  let φ : ℝ → ℝ := fun t ↦ f (x + t • h) - f x - t * ⟪g x, h⟫_ℝ - (t ^ 2 / 2) * ⟪T h, h⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪g (x + t • h) - g x - T (t • h), h⟫_ℝ
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hnorm_t : dist (x + t • h) x < r₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hh1
    have hft : HasFDerivAt f (innerSL ℝ (g (x + t • h))) (x + t • h) := hr₁ hnorm_t
    have hline : HasDerivAt (fun u : ℝ ↦ x + u • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hf_comp : HasDerivAt (fun u : ℝ ↦ f (x + u • h)) (⟪g (x + t • h), h⟫_ℝ) t := by
      simpa [Function.comp_def] using (hft.comp_hasDerivAt t hline)
    have hlin : HasDerivAt (fun u : ℝ ↦ u * ⟪g x, h⟫_ℝ) (1 * ⟪g x, h⟫_ℝ) t :=
      (hasDerivAt_id t).mul_const _
    have hquad : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2) * ⟪T h, h⟫_ℝ) (t * ⟪T h, h⟫_ℝ) t := by
      refine (((hasDerivAt_pow 2 t).div_const 2).mul_const (⟪T h, h⟫_ℝ)).congr_deriv ?_
      simp
    have htot := ((hf_comp.sub_const (f x)).sub hlin).sub hquad
    refine htot.hasDerivWithinAt.congr_deriv ?_
    dsimp only [φ']
    rw [inner_sub_left, inner_sub_left, map_smul, real_inner_smul_left]; ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ ε * ‖h‖ ^ 2 := fun t ht ↦ by
    dsimp only [φ']
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2.le
    have hball : dist (x + t • h) x < r₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht1).trans_lt hh2
    have hg_bd := hr₂ hball
    simp only [add_sub_cancel_left] at hg_bd
    have hnorm_th : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0]; exact mul_le_of_le_one_left (norm_nonneg h) ht1
    rw [Real.norm_eq_abs]
    calc |⟪g (x + t • h) - g x - T (t • h), h⟫_ℝ|
        ≤ ‖g (x + t • h) - g x - T (t • h)‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ (ε * ‖t • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hg_bd (norm_nonneg h)
      _ ≤ (ε * ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_th hε.le) (norm_nonneg h)
      _ = ε * ‖h‖ ^ 2 := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = f (x + h) - f x - ⟪g x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪T h, h⟫_ℝ := by simp [φ]
  simpa only [hφ0, hφ1, sub_zero, Real.norm_eq_abs] using hmv

end LocalTaylor

section HessianCriterion

variable {d : ℕ}

/-- Explicit positive-definite symmetric square root `(I + g gᵀ)^{1/2} = I + (1/(s+1)) g gᵀ`,
where `s = √(‖g‖^2 + 1)`. -/
noncomputable def epiSmoothHalf (g : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + (1 / (Real.sqrt (dotProduct g g + 1) + 1)) • Matrix.vecMulVec g g

/-- Explicit inverse square root `(I + g gᵀ)^{-1/2} = I - (1/(s(s+1))) g gᵀ`,
where `s = √(‖g‖^2 + 1)`. -/
noncomputable def epiSmoothInvSqrt (g : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (1 / (Real.sqrt (dotProduct g g + 1) * (Real.sqrt (dotProduct g g + 1) + 1))) •
    Matrix.vecMulVec g g

/-- Normalized epigraph Hessian matrix `M(x)` (`Eqn:epismooth-hessian`, `EpiSmooth.tex:24`):
`M = ((I + g gᵀ)^{-1/2} * A * (I + g gᵀ)^{-1/2}) / √(‖g‖^2 + 1)`. -/
noncomputable def epiSmoothMatrix (g : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / Real.sqrt (dotProduct g g + 1)) •
    ((CFC.sqrt ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec g g))⁻¹ * A *
      (CFC.sqrt ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec g g))⁻¹)

/-- Definitional unfolding of `epiSmoothMatrix`. -/
theorem epiSmoothMatrix_def (g : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    epiSmoothMatrix g A =
      (1 / Real.sqrt (dotProduct g g + 1)) •
        ((CFC.sqrt ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec g g))⁻¹ * A *
          (CFC.sqrt ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec g g))⁻¹) := by rfl

private lemma dotProduct_self_eq_norm_sq (v : Fin d → ℝ) :
    dotProduct v v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma dotProduct_self_nonneg (v : Fin d → ℝ) : 0 ≤ dotProduct v v := by
  rw [dotProduct_self_eq_norm_sq]; exact sq_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v v := by
  rw [dotProduct_self_eq_norm_sq]
  refine sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ hv ?_)
  exact congrArg WithLp.ofLp h0

private lemma vecMulVec_mul_self (g : Fin d → ℝ) :
    Matrix.vecMulVec g g * Matrix.vecMulVec g g = dotProduct g g • Matrix.vecMulVec g g := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc ∑ k : Fin d, g i * g k * (g k * g j)
      = ∑ k : Fin d, (g k * g k) * (g i * g j) := Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k : Fin d, g k * g k) * (g i * g j) := (Finset.sum_mul _ _ _).symm

private lemma vecMulVec_mulVec (g v : Fin d → ℝ) :
    Matrix.vecMulVec g g *ᵥ v = (dotProduct g v) • g := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  calc ∑ j : Fin d, g i * g j * v j
      = ∑ j : Fin d, (g j * v j) * g i := Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin d, g j * v j) * g i := (Finset.sum_mul _ _ _).symm

private lemma dotProduct_vecMulVec_mulVec (g v : Fin d → ℝ) :
    dotProduct v (Matrix.vecMulVec g g *ᵥ v) = (dotProduct g v) ^ 2 := by
  rw [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v g]; ring

private lemma dotProduct_symm_mulVec_comm {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (u v : Fin d → ℝ) :
    dotProduct u (S *ᵥ v) = dotProduct (S *ᵥ u) v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : S j i = S i j := by
    have h := congr_fun (congr_fun hS.eq j) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [hji]; ring

private lemma isHermitian_vecMulVec (g : Fin d → ℝ) : (Matrix.vecMulVec g g).IsHermitian := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma isHermitian_smul_real {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (c : ℝ) : (c • M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
  have h := congr_fun (congr_fun hM.eq j) i
  simp only [Matrix.conjTranspose_apply, star_trivial] at h
  rw [h]

theorem epiSmoothHalf_isHermitian (g : Fin d → ℝ) : (epiSmoothHalf g).IsHermitian :=
  Matrix.isHermitian_one.add (isHermitian_smul_real (isHermitian_vecMulVec g) _)

theorem epiSmoothInvSqrt_isHermitian (g : Fin d → ℝ) : (epiSmoothInvSqrt g).IsHermitian :=
  Matrix.isHermitian_one.sub (isHermitian_smul_real (isHermitian_vecMulVec g) _)

theorem epiSmoothHalf_posDef (g : Fin d → ℝ) : (epiSmoothHalf g).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (epiSmoothHalf_isHermitian g) fun v hv ↦ ?_
  rw [star_trivial]
  have hv_pos : 0 < dotProduct v v := dotProduct_self_pos_of_ne_zero hv
  have hs_pos : 0 < Real.sqrt (dotProduct g g + 1) :=
    Real.sqrt_pos.2 (by linarith [dotProduct_self_nonneg g])
  dsimp only [epiSmoothHalf]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec]
  exact lt_of_lt_of_le hv_pos (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))

theorem epiSmoothInvSqrt_posDef (g : Fin d → ℝ) : (epiSmoothInvSqrt g).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (epiSmoothInvSqrt_isHermitian g) fun v hv ↦ ?_
  rw [star_trivial]
  have hv_pos : 0 < dotProduct v v := dotProduct_self_pos_of_ne_zero hv
  set s : ℝ := Real.sqrt (dotProduct g g + 1)
  have hs_ge1 : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [dotProduct_self_nonneg g])
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hs_sq : s ^ 2 = dotProduct g g + 1 := Real.sq_sqrt (by linarith [dotProduct_self_nonneg g])
  have hcs : (dotProduct g v) ^ 2 ≤ dotProduct g g * dotProduct v v := by
    have h2 : |⟪(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d)), WithLp.toLp 2 v⟫_ℝ| ^ 2 ≤
        (‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d))‖ *
          ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    rw [sq_abs, mul_pow, ← dotProduct_self_eq_norm_sq g, ← dotProduct_self_eq_norm_sq v] at h2
    have hid : ⟪(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d)), WithLp.toLp 2 v⟫_ℝ =
        dotProduct g v := by
      rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
    rwa [hid] at h2
  have hc_eq : (dotProduct g g) / (s * (s + 1)) = 1 - 1 / s := by
    calc (dotProduct g g) / (s * (s + 1))
        = ((s - 1) * (s + 1)) / (s * (s + 1)) := by
            congr 1; linarith only [hs_sq]
      _ = (s - 1) / s := mul_div_mul_right _ _ (by linarith : s + 1 ≠ 0)
      _ = 1 - 1 / s := by rw [sub_div, div_self hs_pos.ne']
  have hquad : dotProduct v (epiSmoothInvSqrt g *ᵥ v) =
      dotProduct v v - (1 / (s * (s + 1))) * (dotProduct g v) ^ 2 := by
    dsimp only [epiSmoothInvSqrt]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec]
  have hle : (1 / (s * (s + 1))) * (dotProduct g v) ^ 2 ≤ (1 - 1 / s) * dotProduct v v := by
    calc (1 / (s * (s + 1))) * (dotProduct g v) ^ 2
        ≤ (1 / (s * (s + 1))) * (dotProduct g g * dotProduct v v) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((dotProduct g g) / (s * (s + 1))) * dotProduct v v := by ring
      _ = (1 - 1 / s) * dotProduct v v := by rw [hc_eq]
  have hlow : (1 / s) * dotProduct v v ≤ dotProduct v (epiSmoothInvSqrt g *ᵥ v) := by linarith
  exact lt_of_lt_of_le (mul_pos (by positivity) hv_pos) hlow

theorem epiSmoothHalf_mul_self (g : Fin d → ℝ) :
    epiSmoothHalf g * epiSmoothHalf g = (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec g g := by
  set s : ℝ := Real.sqrt (dotProduct g g + 1)
  have hs_ge1 : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [dotProduct_self_nonneg g])
  have hs1 : s + 1 ≠ 0 := by linarith
  have hs_sq : s ^ 2 = dotProduct g g + 1 := Real.sq_sqrt (by linarith [dotProduct_self_nonneg g])
  have hc : 1 / (s + 1) + (1 / (s + 1) + 1 / (s + 1) * (1 / (s + 1) * dotProduct g g)) = 1 := by
    rw [show dotProduct g g = s ^ 2 - 1 by linarith only [hs_sq]]
    calc 1 / (s + 1) + (1 / (s + 1) + 1 / (s + 1) * (1 / (s + 1) * (s ^ 2 - 1)))
        = (2 * (s + 1) + (s ^ 2 - 1)) / (s + 1) ^ 2 := by field_simp [hs1]; ring
      _ = (s + 1) ^ 2 / (s + 1) ^ 2 := by congr 1; ring
      _ = 1 := div_self (pow_ne_zero 2 hs1)
  dsimp only [epiSmoothHalf]
  rw [show Real.sqrt (dotProduct g g + 1) = s from rfl]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, vecMulVec_mul_self]
  rw [add_assoc, ← add_smul, ← add_smul, hc, one_smul]

theorem epiSmoothHalf_mul_invSqrt (g : Fin d → ℝ) :
    epiSmoothHalf g * epiSmoothInvSqrt g = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  set s : ℝ := Real.sqrt (dotProduct g g + 1)
  have hs_ge1 : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [dotProduct_self_nonneg g])
  have hs_pos : 0 < s := by linarith
  have hs1 : s + 1 ≠ 0 := by linarith
  have hs_sq : s ^ 2 = dotProduct g g + 1 := Real.sq_sqrt (by linarith [dotProduct_self_nonneg g])
  have hc : -(1 / (s * (s + 1))) +
      (1 / (s + 1) + -(1 / (s + 1) * (1 / (s * (s + 1)) * dotProduct g g))) = 0 := by
    rw [show dotProduct g g = s ^ 2 - 1 by linarith only [hs_sq]]
    calc -(1 / (s * (s + 1))) +
          (1 / (s + 1) + -(1 / (s + 1) * (1 / (s * (s + 1)) * (s ^ 2 - 1))))
        = (-(s + 1) + s * (s + 1) - (s ^ 2 - 1)) / (s * (s + 1) ^ 2) := by
          field_simp [hs_pos.ne', hs1]; ring
      _ = 0 / (s * (s + 1) ^ 2) := by congr 1; ring
      _ = 0 := zero_div _
  dsimp only [epiSmoothHalf, epiSmoothInvSqrt]
  rw [show Real.sqrt (dotProduct g g + 1) = s from rfl]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, vecMulVec_mul_self]
  rw [show 1 + (1 / (s + 1)) • Matrix.vecMulVec g g -
      ((1 / (s * (s + 1))) • Matrix.vecMulVec g g +
        (1 / (s * (s + 1)) * (1 / (s + 1) * dotProduct g g)) • Matrix.vecMulVec g g) =
    1 + (-(1 / (s * (s + 1))) +
      (1 / (s + 1) + -(1 / (s + 1) * (1 / (s * (s + 1)) * dotProduct g g)))) •
      Matrix.vecMulVec g g by module, hc, zero_smul, add_zero]

theorem cfc_sqrt_one_add_vecMulVec (g : Fin d → ℝ) :
    CFC.sqrt ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec g g) = epiSmoothHalf g := by
  have h0 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ epiSmoothHalf g :=
    Matrix.nonneg_iff_posSemidef.2 (epiSmoothHalf_posDef g).posSemidef
  rw [← epiSmoothHalf_mul_self g]
  exact CFC.sqrt_mul_self (epiSmoothHalf g) h0

theorem cfc_sqrt_one_add_vecMulVec_inv (g : Fin d → ℝ) :
    (CFC.sqrt ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec g g))⁻¹ = epiSmoothInvSqrt g := by
  rw [cfc_sqrt_one_add_vecMulVec]
  exact Matrix.inv_eq_right_inv (epiSmoothHalf_mul_invSqrt g)

theorem epiSmoothMatrix_eq (g : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    epiSmoothMatrix g A =
      (1 / Real.sqrt (dotProduct g g + 1)) •
        (epiSmoothInvSqrt g * A * epiSmoothInvSqrt g) := by
  rw [epiSmoothMatrix_def, cfc_sqrt_one_add_vecMulVec_inv]

theorem epiSmoothMatrix_isHermitian (g : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : (epiSmoothMatrix g A).IsHermitian := by
  rw [epiSmoothMatrix_eq]
  have hS : (epiSmoothInvSqrt g)ᴴ = epiSmoothInvSqrt g := (epiSmoothInvSqrt_isHermitian g).eq
  have hconj : (epiSmoothInvSqrt g * A * epiSmoothInvSqrt g).IsHermitian := by
    simpa only [hS] using Matrix.isHermitian_conjTranspose_mul_mul (epiSmoothInvSqrt g) hA
  exact isHermitian_smul_real hconj _

/-- **Rayleigh-quotient equivalence (`Eqn:epismooth-hessian`, `Prop:EpiSmooth-Properties`)**:
for symmetric `A` on `Fin d` (`[NeZero d]`),
`(epiSmoothMatrix g A).maxEigenvalue ≤ L` iff
`∀ h : EuclideanSpace ℝ (Fin d), ⟪h, A.toEuclideanLin h⟫_ℝ ≤ L * s * (‖h‖^2 + ⟪g, h⟫_ℝ^2)`
(with `s = √(‖g‖^2 + 1)`). -/
theorem epiSmoothMatrix_maxEigenvalue_le_iff [NeZero d] {g : EuclideanSpace ℝ (Fin d)}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (L : ℝ) :
    (epiSmoothMatrix_isHermitian g.ofLp hA).maxEigenvalue ≤ L ↔
      ∀ h : EuclideanSpace ℝ (Fin d),
        ⟪h, A.toEuclideanLin h⟫_ℝ ≤
          L * Real.sqrt (‖g‖ ^ 2 + 1) * (‖h‖ ^ 2 + ⟪g, h⟫_ℝ ^ 2) := by
  set s : ℝ := Real.sqrt (dotProduct g.ofLp g.ofLp + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by linarith [dotProduct_self_nonneg g.ofLp])
  have hs_eq : Real.sqrt (‖g‖ ^ 2 + 1) = s := by
    dsimp only [s]; rw [← dotProduct_self_eq_norm_sq g.ofLp]
  have hquad_M : ∀ v : Fin d → ℝ,
      dotProduct v (epiSmoothMatrix g.ofLp A *ᵥ v) =
        (1 / s) * dotProduct (epiSmoothInvSqrt g.ofLp *ᵥ v)
          (A *ᵥ (epiSmoothInvSqrt g.ofLp *ᵥ v)) := fun v ↦ by
    rw [epiSmoothMatrix_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    exact dotProduct_symm_mulVec_comm (epiSmoothInvSqrt_isHermitian g.ofLp) v
      (A *ᵥ (epiSmoothInvSqrt g.ofLp *ᵥ v))
  have hnorm_half : ∀ w : Fin d → ℝ,
      dotProduct (epiSmoothHalf g.ofLp *ᵥ w) (epiSmoothHalf g.ofLp *ᵥ w) =
        dotProduct w w + (dotProduct g.ofLp w) ^ 2 := fun w ↦ by
    rw [← dotProduct_symm_mulVec_comm (epiSmoothHalf_isHermitian g.ofLp) w,
      Matrix.mulVec_mulVec, epiSmoothHalf_mul_self, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_vecMulVec_mulVec]
  have hdot_inner : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪w, A.toEuclideanLin w⟫_ℝ = dotProduct w.ofLp (A *ᵥ w.ofLp) := fun w ↦ by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  have hg_inner : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪g, w⟫_ℝ = dotProduct g.ofLp w.ofLp := fun w ↦ by
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  have hinv_half : ∀ w : Fin d → ℝ,
      epiSmoothInvSqrt g.ofLp *ᵥ (epiSmoothHalf g.ofLp *ᵥ w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec]
    have hcomm : epiSmoothInvSqrt g.ofLp * epiSmoothHalf g.ofLp = 1 := by
      have h1 := congrArg Matrix.transpose (epiSmoothHalf_mul_invSqrt g.ofLp)
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h1
      have htr1 : (epiSmoothInvSqrt g.ofLp)ᵀ = epiSmoothInvSqrt g.ofLp := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (epiSmoothInvSqrt_isHermitian g.ofLp).eq
      have htr2 : (epiSmoothHalf g.ofLp)ᵀ = epiSmoothHalf g.ofLp := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (epiSmoothHalf_isHermitian g.ofLp).eq
      rwa [htr1, htr2] at h1
    rw [hcomm, Matrix.one_mulVec]
  have hhalf_inv : ∀ v : Fin d → ℝ,
      epiSmoothHalf g.ofLp *ᵥ (epiSmoothInvSqrt g.ofLp *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, epiSmoothHalf_mul_invSqrt, Matrix.one_mulVec]
  set hM := epiSmoothMatrix_isHermitian g.ofLp hA
  constructor
  · intro hmax w
    have hv := hM.dotProduct_le_maxEigenvalue_mul (epiSmoothHalf g.ofLp *ᵥ w.ofLp)
    have h1 : dotProduct (epiSmoothHalf g.ofLp *ᵥ w.ofLp)
        (epiSmoothMatrix g.ofLp A *ᵥ (epiSmoothHalf g.ofLp *ᵥ w.ofLp)) =
        (1 / s) * dotProduct w.ofLp (A *ᵥ w.ofLp) := by
      rw [hquad_M, hinv_half w.ofLp]
    rw [h1, hnorm_half w.ofLp] at hv
    have hv2 : (1 / s) * dotProduct w.ofLp (A *ᵥ w.ofLp) ≤
        L * (dotProduct w.ofLp w.ofLp + (dotProduct g.ofLp w.ofLp) ^ 2) := by
      refine hv.trans (mul_le_mul_of_nonneg_right hmax ?_)
      linarith [dotProduct_self_nonneg w.ofLp, sq_nonneg (dotProduct g.ofLp w.ofLp)]
    have hmul := mul_le_mul_of_nonneg_left hv2 hs_pos.le
    rw [← mul_assoc, mul_one_div_cancel hs_pos.ne', one_mul] at hmul
    rw [hdot_inner w, hg_inner w, hs_eq, ← dotProduct_self_eq_norm_sq w.ofLp]
    exact hmul.trans_eq (by ring)
  · intro hquad
    obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
    set v : EuclideanSpace ℝ (Fin d) := hM.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
    have hv_eig : epiSmoothMatrix g.ofLp A *ᵥ v.ofLp = hM.eigenvalues i • v.ofLp := by
      have h1 := hM.mulVec_eigenvectorBasis i
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using h1
    have hdot_v : dotProduct v.ofLp v.ofLp = 1 := by
      rw [dotProduct_self_eq_norm_sq, WithLp.toLp_ofLp, hv_norm, one_pow]
    have hlhs : dotProduct v.ofLp (epiSmoothMatrix g.ofLp A *ᵥ v.ofLp) = hM.maxEigenvalue := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hdot_v, mul_one, ← hi]
    set w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (epiSmoothInvSqrt g.ofLp *ᵥ v.ofLp)
    have hqw := hquad w
    rw [hdot_inner w, hg_inner w, hs_eq, ← dotProduct_self_eq_norm_sq w.ofLp] at hqw
    have hw_norm : dotProduct w.ofLp w.ofLp + (dotProduct g.ofLp w.ofLp) ^ 2 = 1 := by
      rw [← hnorm_half w.ofLp]; change dotProduct (epiSmoothHalf g.ofLp *ᵥ
        (epiSmoothInvSqrt g.ofLp *ᵥ v.ofLp)) _ = 1
      rw [hhalf_inv v.ofLp, hdot_v]
    rw [hw_norm, mul_one] at hqw
    have hdiv : (1 / s) * dotProduct (epiSmoothInvSqrt g.ofLp *ᵥ v.ofLp)
        (A *ᵥ (epiSmoothInvSqrt g.ofLp *ᵥ v.ofLp)) ≤ L := by
      have h1 := mul_le_mul_of_nonneg_left hqw (by positivity : 0 ≤ 1 / s)
      have h2 : (1 / s) * (L * s) = L := by field_simp [hs_pos.ne']
      rw [h2] at h1
      simpa only [w] using h1
    rwa [← hquad_M v.ofLp, hlhs] at hdiv

/-- Strict inequality variant of `epiSmoothMatrix_maxEigenvalue_le_iff`. -/
theorem epiSmoothMatrix_maxEigenvalue_lt_iff [NeZero d] {g : EuclideanSpace ℝ (Fin d)}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (L : ℝ) :
    (epiSmoothMatrix_isHermitian g.ofLp hA).maxEigenvalue < L ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ h : EuclideanSpace ℝ (Fin d),
        ⟪h, A.toEuclideanLin h⟫_ℝ ≤
          (L - ε) * Real.sqrt (‖g‖ ^ 2 + 1) * (‖h‖ ^ 2 + ⟪g, h⟫_ℝ ^ 2) := by
  constructor
  · intro hlt
    refine ⟨L - (epiSmoothMatrix_isHermitian g.ofLp hA).maxEigenvalue, sub_pos.2 hlt, ?_⟩
    rw [sub_sub_cancel]
    exact (epiSmoothMatrix_maxEigenvalue_le_iff hA _).1 le_rfl
  · rintro ⟨ε, hε, hquad⟩
    have hle := (epiSmoothMatrix_maxEigenvalue_le_iff hA (L - ε)).2 hquad
    linarith

/-- **Necessary condition of `Prop:EpiSmooth-Properties` (`EpiSmooth.tex`, line 26)**:
if `f` is `C^2` at `x` with Hessian `A` (`A.IsHermitian`) and locally `L`-epismooth at `x`, then
`λ_max(M(x)) ≤ L`. -/
theorem epiSmoothMatrix_maxEigenvalue_le_of_isLocallyBallEpiSmoothAt [NeZero d]
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : HasFDerivAt g A.toEuclideanLin.toContinuousLinearMap x)
    (hloc : IsLocallyBallEpiSmoothAt L f g x) :
    (epiSmoothMatrix_isHermitian (g x).ofLp hA).maxEigenvalue ≤ L := by
  rcases hloc with ⟨hL, r_loc, hr_loc, hloc_ub⟩
  obtain ⟨r_b, C_b, hr_b, hC_b, hb_approx⟩ := epiBallUB_second_order_approx hL f g x
  rw [epiSmoothMatrix_maxEigenvalue_le_iff hA L]
  intro h
  set s : ℝ := Real.sqrt (‖g x‖ ^ 2 + 1)
  have hineq_eps : ∀ ε : ℝ, 0 < ε →
      ⟪h, A.toEuclideanLin h⟫_ℝ ≤ L * s * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2) + 4 * ε * ‖h‖ ^ 2 := by
    intro ε hε
    by_cases hh0 : h = 0
    · subst hh0; simp
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.2 hh0
    obtain ⟨r_f, hr_f, hf_approx⟩ :=
      f_second_order_approx hf hg ε hε
    set r_min : ℝ := min r_loc (min r_b r_f)
    have hr_min : 0 < r_min := lt_min hr_loc (lt_min hr_b hr_f)
    have hC1_pos : 0 < C_b * ‖h‖ + 1 := by positivity
    set t : ℝ := min (r_min / (2 * ‖h‖)) (ε / (C_b * ‖h‖ + 1))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    set k : EuclideanSpace ℝ (Fin d) := t • h
    have hk_norm : ‖k‖ = t * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hk_lt_min : ‖k‖ < r_min := by
      have ht1 : t ≤ r_min / (2 * ‖h‖) := min_le_left _ _
      calc ‖k‖ = t * ‖h‖ := hk_norm
        _ ≤ (r_min / (2 * ‖h‖)) * ‖h‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg h)
        _ = r_min / 2 := by field_simp [hh_pos.ne']
        _ < r_min := half_lt_self hr_min
    have hk_loc : x + k ∈ Metric.ball x r_loc := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hk_lt_min.trans_le (min_le_left _ _)
    have hk_b : ‖k‖ < r_b := hk_lt_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hk_f : ‖k‖ < r_f := hk_lt_min.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hfb := hloc_ub (x + k) hk_loc
    obtain ⟨b, hb_eq, hb_err⟩ := hb_approx k hk_b
    rw [hb_eq, EReal.coe_le_coe_iff] at hfb
    have hf_err := hf_approx k hk_f
    have hT_k : ⟪A.toEuclideanLin.toContinuousLinearMap k, k⟫_ℝ = ⟪k, A.toEuclideanLin k⟫_ℝ := by
      exact real_inner_comm _ _
    have hf_low : f x + ⟪g x, k⟫_ℝ + (1 / 2 : ℝ) * ⟪k, A.toEuclideanLin k⟫_ℝ - ε * ‖k‖ ^ 2 ≤
        f (x + k) := by
      have := (abs_le.1 hf_err).1; linarith
    have hb_hi : b ≤ f x + ⟪g x, k⟫_ℝ + (L * s / 2) * (‖k‖ ^ 2 + ⟪g x, k⟫_ℝ ^ 2) +
        C_b * ‖k‖ ^ 3 := by
      have := (abs_le.1 hb_err).2; linarith
    have hC_step : C_b * ‖k‖ ^ 3 ≤ ε * ‖k‖ ^ 2 := by
      have ht2 : t ≤ ε / (C_b * ‖h‖ + 1) := min_le_right _ _
      have hCk : C_b * ‖k‖ ≤ ε := by
        calc C_b * ‖k‖ = t * (C_b * ‖h‖) := by rw [hk_norm]; ring
          _ ≤ (ε / (C_b * ‖h‖ + 1)) * (C_b * ‖h‖) :=
            mul_le_mul_of_nonneg_right ht2 (by positivity)
          _ ≤ (ε / (C_b * ‖h‖ + 1)) * (C_b * ‖h‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε := by field_simp [hC1_pos.ne']
      calc C_b * ‖k‖ ^ 3 = (C_b * ‖k‖) * ‖k‖ ^ 2 := by ring
        _ ≤ ε * ‖k‖ ^ 2 := mul_le_mul_of_nonneg_right hCk (sq_nonneg _)
    have hquad_k : (1 / 2 : ℝ) * ⟪k, A.toEuclideanLin k⟫_ℝ ≤
        (L * s / 2) * (‖k‖ ^ 2 + ⟪g x, k⟫_ℝ ^ 2) + 2 * ε * ‖k‖ ^ 2 := by linarith
    have hscale_A : ⟪k, A.toEuclideanLin k⟫_ℝ = t ^ 2 * ⟪h, A.toEuclideanLin h⟫_ℝ := by
      dsimp only [k]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hscale_g : ‖k‖ ^ 2 + ⟪g x, k⟫_ℝ ^ 2 = t ^ 2 * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2) := by
      dsimp only [k]; rw [hk_norm, real_inner_smul_right]; ring
    rw [hscale_A, hscale_g, hk_norm] at hquad_k
    have ht2_pos : 0 < t ^ 2 / 2 := by positivity
    have hmul : (t ^ 2 / 2) * ⟪h, A.toEuclideanLin h⟫_ℝ ≤
        (t ^ 2 / 2) * (L * s * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2) + 4 * ε * ‖h‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hmul ht2_pos
  by_contra hnot
  push Not at hnot
  set diff : ℝ := ⟪h, A.toEuclideanLin h⟫_ℝ - L * s * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2)
  have hdiff_pos : 0 < diff := sub_pos.2 hnot
  have hh_pos : 0 < ‖h‖ ^ 2 := by
    by_contra h0
    have hnorm0 : ‖h‖ = 0 := by nlinarith [norm_nonneg h]
    have hh0 : h = 0 := norm_eq_zero.1 hnorm0
    subst hh0; simp [diff] at hdiff_pos
  have h1 := hineq_eps (diff / (8 * ‖h‖ ^ 2)) (by positivity)
  have h2 : 4 * (diff / (8 * ‖h‖ ^ 2)) * ‖h‖ ^ 2 = diff / 2 := by
    calc 4 * (diff / (8 * ‖h‖ ^ 2)) * ‖h‖ ^ 2
        = (diff / 2) * (‖h‖ ^ 2 / ‖h‖ ^ 2) := by ring
      _ = diff / 2 := by rw [div_self hh_pos.ne', mul_one]
  rw [h2] at h1; linarith

/-- **Sharp sufficient condition of `Prop:EpiSmooth-Properties` (repaired `EpiSmooth.tex:26`)**:
if `0 < L`, `f` is `C^2` at `x` with Hessian `A` (`A.IsHermitian`), and `λ_max(M(x)) < L`, then
`f` is locally `L`-epismooth at `x`. -/
theorem isLocallyBallEpiSmoothAt_of_maxEigenvalue_lt [NeZero d]
    {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : HasFDerivAt g A.toEuclideanLin.toContinuousLinearMap x)
    (hlt : (epiSmoothMatrix_isHermitian (g x).ofLp hA).maxEigenvalue < L) :
    IsLocallyBallEpiSmoothAt L f g x := by
  obtain ⟨ε, hε, hquad⟩ := (epiSmoothMatrix_maxEigenvalue_lt_iff hA L).1 hlt
  set s : ℝ := Real.sqrt (‖g x‖ ^ 2 + 1)
  have hs_ge1 : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖g x‖])
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  set δ : ℝ := ε * s / 4
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨r_b, C_b, hr_b, hC_b, hb_approx⟩ := epiBallUB_second_order_approx hL f g x
  obtain ⟨r_f, hr_f, hf_approx⟩ := f_second_order_approx hf hg δ hδ_pos
  set r : ℝ := min r_b (min r_f (δ / (C_b + 1)))
  have hr_pos : 0 < r := lt_min hr_b (lt_min hr_f (by positivity))
  refine ⟨hL, r, hr_pos, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  set h : EuclideanSpace ℝ (Fin d) := y - x
  have hh_lt : ‖h‖ < r := hy
  have hy_eq : y = x + h := (add_sub_cancel x y).symm
  have hh_b : ‖h‖ < r_b := hh_lt.trans_le (min_le_left _ _)
  have hh_f : ‖h‖ < r_f := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_C : ‖h‖ < δ / (C_b + 1) :=
    hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b, hb_eq, hb_err⟩ := hb_approx h hh_b
  have hf_err := hf_approx h hh_f
  have hf_hi : f (x + h) ≤ f x + ⟪g x, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, A.toEuclideanLin h⟫_ℝ +
      δ * ‖h‖ ^ 2 := by
    have hcomm : ⟪A.toEuclideanLin.toContinuousLinearMap h, h⟫_ℝ = ⟪h, A.toEuclideanLin h⟫_ℝ :=
      real_inner_comm _ _
    rw [hcomm] at hf_err
    have := (abs_le.1 hf_err).2; linarith
  have hb_low : f x + ⟪g x, h⟫_ℝ + (L * s / 2) * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2) - C_b * ‖h‖ ^ 3 ≤
      b := by
    have := (abs_le.1 hb_err).1; linarith
  have hC_bd : C_b * ‖h‖ ^ 3 ≤ δ * ‖h‖ ^ 2 := by
    have h1 : C_b * ‖h‖ ≤ δ := by
      calc C_b * ‖h‖ ≤ C_b * (δ / (C_b + 1)) := mul_le_mul_of_nonneg_left hh_C.le hC_b
        _ ≤ (C_b + 1) * (δ / (C_b + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = δ := by field_simp [(by positivity : C_b + 1 ≠ 0)]
    calc C_b * ‖h‖ ^ 3 = (C_b * ‖h‖) * ‖h‖ ^ 2 := by ring
      _ ≤ δ * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hqh2 : (1 / 2 : ℝ) * ⟪h, A.toEuclideanLin h⟫_ℝ ≤
      (1 / 2 : ℝ) * ((L - ε) * s * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hquad h) (by positivity)
  have hmul_eq : (1 / 2 : ℝ) * ((L - ε) * s * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2)) =
      (L * s / 2) * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2) -
        (ε * s / 2) * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2) := by ring
  have hs_gap : (ε * s / 2) * ‖h‖ ^ 2 ≤ (ε * s / 2) * (‖h‖ ^ 2 + ⟪g x, h⟫_ℝ ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have hcomp : f (x + h) ≤ b := by
    have h2δ : 2 * (δ * ‖h‖ ^ 2) = (ε * s / 2) * ‖h‖ ^ 2 := by dsimp only [δ]; ring
    linarith only [hf_hi, hb_low, hC_bd, hqh2, hmul_eq, hs_gap, h2δ]
  rw [hy_eq, hb_eq, EReal.coe_le_coe_iff]
  exact hcomp

/-- **Erratum counterexample for `Prop:EpiSmooth-Properties` (`EpiSmooth.tex:21-27`)**:
on `EuclideanSpace ℝ (Fin 1)`, the smooth convex polynomial `f(y) = (1/2) * ‖y‖^2 + ‖y‖^4` has
gradient `g(y) = (1 + 4 ‖y‖^2) • y`, Hessian `A = Matrix.of (fun _ _ ↦ 1)` at `x = 0`, and
`M(0) = I₁` with `λ_max(M(0)) = 1`. Thus `L = 1 ≥ λ_max(M(0))` holds at the boundary, yet `f` is
**not** locally `1`-epismooth at `0` (in fact `b_0(y; 1) < f(y)` for every `0 < ‖y‖ ≤ 1 / 2`). -/
theorem prop_epiSmooth_boundary_counterexample :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let f : E1 → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖y‖ ^ 4
    let g : E1 → E1 := fun y ↦ (1 + 4 * ‖y‖ ^ 2) • y
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    have hA : A.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [A]
    ConvexOn ℝ univ f ∧
    (∀ y : E1, HasFDerivAt f (innerSL ℝ (g y)) y) ∧
    HasFDerivAt g A.toEuclideanLin.toContinuousLinearMap 0 ∧
    (epiSmoothMatrix_isHermitian (g 0).ofLp hA).maxEigenvalue = 1 ∧
    ¬ IsLocallyBallEpiSmoothAt 1 f g 0 := by
  intro E1 f g A hA
  have hf_cv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [f]
    have hnorm2 : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
        calc a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 -
              ((a * ‖u‖) ^ 2 + 2 * (a * (b * ⟪u, v⟫_ℝ)) + (b * ‖v‖) ^ 2)
            = a * (a + b) * ‖u‖ ^ 2 + b * (a + b) * ‖v‖ ^ 2 -
                ((a * ‖u‖) ^ 2 + 2 * (a * (b * ⟪u, v⟫_ℝ)) + (b * ‖v‖) ^ 2) := by
              rw [hab, mul_one, mul_one]
          _ = a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by ring
      have hnn : 0 ≤ a * b * ‖u - v‖ ^ 2 := by positivity
      linarith only [hdiff, hnn]
    have hnorm4 : ‖a • u + b • v‖ ^ 4 ≤ a * ‖u‖ ^ 4 + b * ‖v‖ ^ 4 := by
      have hsq : ‖a • u + b • v‖ ^ 4 ≤ (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) ^ 2 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hnorm2 2
      have hdiff4 : a * ‖u‖ ^ 4 + b * ‖v‖ ^ 4 - (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) ^ 2 =
          a * b * (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 := by
        calc a * ‖u‖ ^ 4 + b * ‖v‖ ^ 4 - (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) ^ 2
            = a * (a + b) * ‖u‖ ^ 4 + b * (a + b) * ‖v‖ ^ 4 -
                (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) ^ 2 := by
              rw [hab, mul_one, mul_one]
          _ = a * b * (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 := by positivity
      linarith only [hsq, hdiff4, hnn]
    simp only [smul_eq_mul]
    linarith only [hnorm2, hnorm4]
  have hf_deriv : ∀ y : E1, HasFDerivAt f (innerSL ℝ (g y)) y := fun y ↦ by
    have hns : HasFDerivAt (fun u : E1 ↦ ‖u‖ ^ 2) (innerSL ℝ ((2 : ℝ) • y)) y := by
      have h1 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
      refine h1.congr_fderiv ?_
      ext w; simp [innerSL_apply_apply]
    have h2 : HasFDerivAt (fun u : E1 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ y) y := by
      refine (hns.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext w; simp [innerSL_apply_apply]
    have h4 : HasFDerivAt (fun u : E1 ↦ ‖u‖ ^ 4) (innerSL ℝ ((4 * ‖y‖ ^ 2) • y)) y := by
      have hsq := (hasDerivAt_pow 2 (‖y‖ ^ 2)).comp_hasFDerivAt y hns
      refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
      · dsimp only [Function.comp_def]; ring
      · ext w
        simp only [smul_apply, smul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
          real_inner_smul_left]
        ring
    refine (h2.add h4).congr_fderiv ?_
    ext w
    simp only [add_apply, innerSL_apply_apply, g, add_smul, one_smul, inner_add_left]
  have hA_eq : A.toEuclideanLin = LinearMap.id := by
    ext v i; fin_cases i
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp [A, Matrix.mulVec, dotProduct]
  have hg_deriv : HasFDerivAt g A.toEuclideanLin.toContinuousLinearMap 0 := by
    have hid : HasFDerivAt (fun u : E1 ↦ u) (ContinuousLinearMap.id ℝ E1) 0 := hasFDerivAt_id 0
    have hcub : HasFDerivAt (fun u : E1 ↦ (4 * ‖u‖ ^ 2) • u) (0 : E1 →L[ℝ] E1) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E1)
        (Real.sqrt_pos.2 (div_pos hc (by norm_num : (0 : ℝ) < 4)))] with u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hu2 : 4 * ‖u‖ ^ 2 ≤ c := by
        have hlt : ‖u‖ ^ 2 < c / 4 := by
          have h1 := pow_lt_pow_left₀ hu (norm_nonneg u) two_ne_zero
          rwa [Real.sq_sqrt (by positivity)] at h1
        linarith
      simp only [zero_add, zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_smul, sub_zero, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 4 * ‖u‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hu2 (norm_nonneg u)
    refine ((hid.add hcub).congr_fderiv (by ext w; simp [hA_eq])).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only [g]; rw [add_smul, one_smul]; rfl
  have hM_eig : (epiSmoothMatrix_isHermitian (g 0).ofLp hA).maxEigenvalue = 1 := by
    have hg0 : g 0 = 0 := by simp [g]
    have hM_eq : epiSmoothMatrix (g 0).ofLp A = 1 := by
      rw [hg0, epiSmoothMatrix_eq]
      ext i j; fin_cases i; fin_cases j; simp [epiSmoothInvSqrt, A]
    have hM_max : (epiSmoothMatrix_isHermitian (g 0).ofLp hA).maxEigenvalue =
        (Matrix.isHermitian_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian).maxEigenvalue :=
      Matrix.IsHermitian.minEigenvalue_congr (A := -epiSmoothMatrix (g 0).ofLp A) (B := -1)
        (by rw [hM_eq]) _ _ |> fun h ↦ by
        rw [Matrix.IsHermitian.minEigenvalue_neg, Matrix.IsHermitian.minEigenvalue_neg] at h
        linarith
    rwa [Matrix.IsHermitian.maxEigenvalue_one] at hM_max
  refine ⟨hf_cv, hf_deriv, hg_deriv, hM_eig, fun hloc ↦ ?_⟩
  rcases hloc with ⟨_, r, hr_pos, hball⟩
  set t : ℝ := min (r / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by norm_num)
  have ht_le : t ≤ 1 / 2 := min_le_right _ _
  have ht_lt_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  let y : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have hy_norm : ‖y‖ = t := by
    have hsq : ‖y‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [y, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg y]
  have hy_mem : y ∈ Metric.ball (0 : E1) r := by
    rw [Metric.mem_ball, dist_zero_right, hy_norm]; exact ht_lt_r
  have hle := hball y hy_mem
  have hg0 : g 0 = 0 := by simp [g]
  have hf0 : f 0 = 0 := by simp [f]
  rw [epiBallUB_def] at hle; dsimp only at hle
  simp only [hg0, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_one, mul_one, one_div,
    inv_one, one_pow, smul_zero, add_zero, sub_zero, hf0, zero_add, hy_norm] at hle
  have hr2_pos : 0 ≤ 1 - t ^ 2 := by nlinarith [ht_le]
  change (f y : EReal) ≤
    (if 0 ≤ 1 - t ^ 2 then ((1 - Real.sqrt (1 - t ^ 2) : ℝ) : EReal) else ⊤) at hle
  simp only [hr2_pos, ↓reduceIte, EReal.coe_le_coe_iff] at hle
  have hft_eq : f y = t ^ 2 / 2 + t ^ 4 := by dsimp only [f]; rw [hy_norm]; ring
  rw [hft_eq] at hle
  have hpos_lhs : 0 ≤ 1 - (t ^ 2 / 2 + t ^ 4) := by nlinarith [ht_le]
  have hsqrt_le : Real.sqrt (1 - t ^ 2) ≤ 1 - (t ^ 2 / 2 + t ^ 4) := by linarith
  have hsq : 1 - t ^ 2 ≤ (1 - (t ^ 2 / 2 + t ^ 4)) ^ 2 := by
    rw [← Real.sq_sqrt hr2_pos]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hpoly : (1 - (t ^ 2 / 2 + t ^ 4)) ^ 2 - (1 - t ^ 2) =
      -(t ^ 4 * ((7 / 4 : ℝ) - t ^ 2 - t ^ 4)) := by ring
  have hinner_pos : 0 < (7 / 4 : ℝ) - t ^ 2 - t ^ 4 := by nlinarith [ht_le]
  have ht4_pos : 0 < t ^ 4 := pow_pos ht_pos 4
  nlinarith

end HessianCriterion

section NegLogExample

/-- The extended-real negative logarithm `f(x) = -log x` for `x > 0` (`⊤` for `x ≤ 0`),
featured in `EpiSmooth.tex`, lines 41–49. -/
noncomputable def negLogEReal (x : ℝ) : EReal :=
  if 0 < x then ((-Real.log x : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `negLogEReal`. -/
theorem negLogEReal_def (x : ℝ) :
    negLogEReal x = if 0 < x then ((-Real.log x : ℝ) : EReal) else ⊤ := by rfl

/-- On `(0, ∞)`, `negLogEReal x` reduces to `-Real.log x`. -/
@[simp] theorem negLogEReal_of_pos {x : ℝ} (hx : 0 < x) :
    negLogEReal x = ((-Real.log x : ℝ) : EReal) := by
  simp only [negLogEReal_def, hx, ↓reduceIte]

/-- On `(-∞, 0]`, `negLogEReal x = ⊤`. -/
@[simp] theorem negLogEReal_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    negLogEReal x = ⊤ := by
  simp only [negLogEReal_def, not_lt.2 hx, ↓reduceIte]

/-- Convexity of `-log` on `(0, ∞)` (`EpiSmooth.tex`, lines 41–49). -/
theorem negLog_convexOn : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ -Real.log x) :=
  (StrictConcaveOn.concaveOn _root_.strictConcaveOn_log_Ioi).neg

/-- Closedness of the epigraph of `negLogEReal` in `WithLp 2 (ℝ × ℝ)`. -/
theorem isClosed_epiSet_negLogEReal : IsClosed (epiSet negLogEReal) := by
  have hsub : epiSet negLogEReal =
      {p : WithLp 2 (ℝ × ℝ) | 0 < p.fst ∧ -Real.log p.fst ≤ p.snd} := by
    ext p; rw [mem_epiSet_iff]
    by_cases hp : 0 < p.fst
    · rw [negLogEReal_of_pos hp, EReal.coe_le_coe_iff]; simp [hp]
    · rw [negLogEReal_of_nonpos (not_lt.1 hp)]; simp [hp]
  rw [← isSeqClosed_iff_isClosed, hsub]
  intro u a hu hua
  have hp_fst : Tendsto (fun n ↦ (u n).fst) atTop (𝓝 a.fst) :=
    (WithLp.fstL 2 ℝ ℝ ℝ).continuous.tendsto a |>.comp hua
  have hp_snd : Tendsto (fun n ↦ (u n).snd) atTop (𝓝 a.snd) :=
    (WithLp.sndL 2 ℝ ℝ ℝ).continuous.tendsto a |>.comp hua
  have ha_nn : 0 ≤ a.fst :=
    ge_of_tendsto hp_fst (Eventually.of_forall fun n ↦ (hu n).1.le)
  rcases ha_nn.eq_or_lt with h0 | ha_pos
  · exfalso
    have hlog_neg : Tendsto (fun n ↦ -Real.log (u n).fst) atTop atTop := by
      have hpos : ∀ n, (u n).fst ∈ Set.Ioi (0 : ℝ) := fun n ↦ (hu n).1
      have h0' : Tendsto (fun n ↦ (u n).fst) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h0 ▸ hp_fst)
          (Eventually.of_forall hpos)
      exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h0')
    have hsnd_le : ∀ n, -Real.log (u n).fst ≤ (u n).snd := fun n ↦ (hu n).2
    have htop := tendsto_atTop_mono hsnd_le hlog_neg
    exact not_tendsto_atTop_of_tendsto_nhds hp_snd htop
  · refine ⟨ha_pos, ?_⟩
    have hlog_t : Tendsto (fun n ↦ -Real.log (u n).fst) atTop (𝓝 (-Real.log a.fst)) :=
      (Real.continuousAt_log ha_pos.ne').neg.tendsto.comp hp_fst
    exact le_of_tendsto_of_tendsto hlog_t hp_snd (Eventually.of_forall fun n ↦ (hu n).2)

/-- **Eigenvalue bound for `-log x` (`EpiSmooth.tex`, line 48)**:
for every `x > 0`, `λ_max(M(x)) = x⁻² / (1 + x⁻²)^(3/2) ≤ 2 / (3 * √3)`, with strict inequality
whenever `x ≠ 1 / √2`. -/
theorem negLog_hessian_eigenvalue_le {x : ℝ} (hx : 0 < x) :
    (x⁻¹ ^ 2) / ((1 + x⁻¹ ^ 2) * Real.sqrt (1 + x⁻¹ ^ 2)) ≤ 2 / (3 * Real.sqrt 3) ∧
    (x ≠ 1 / Real.sqrt 2 →
      (x⁻¹ ^ 2) / ((1 + x⁻¹ ^ 2) * Real.sqrt (1 + x⁻¹ ^ 2)) < 2 / (3 * Real.sqrt 3)) := by
  set t : ℝ := x⁻¹ ^ 2
  have ht_pos : 0 < t := by positivity
  have hpoly : (1 + t) ^ 3 - (27 / 4 : ℝ) * t ^ 2 = (t - 2) ^ 2 * (t + 1 / 4) := by ring
  have hge : (27 / 4 : ℝ) * t ^ 2 ≤ (1 + t) ^ 3 := by
    have hnn : 0 ≤ (t - 2) ^ 2 * (t + 1 / 4) := mul_nonneg (sq_nonneg _) (by positivity)
    linarith [hpoly]
  have hden_pos : 0 < (1 + t) * Real.sqrt (1 + t) := by positivity
  have hsq_den : ((1 + t) * Real.sqrt (1 + t)) ^ 2 = (1 + t) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsq_rhs : ((3 * Real.sqrt 3 / 2) * t) ^ 2 = (27 / 4 : ℝ) * t ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hden_ge : (3 * Real.sqrt 3 / 2) * t ≤ (1 + t) * Real.sqrt (1 + t) := by
    nlinarith [hden_pos, (by positivity : 0 ≤ (3 * Real.sqrt 3 / 2) * t)]
  have hle : t / ((1 + t) * Real.sqrt (1 + t)) ≤ 2 / (3 * Real.sqrt 3) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    linarith
  refine ⟨hle, fun hne ↦ ?_⟩
  have ht_ne2 : t ≠ 2 := fun ht2 ↦ hne <| by
    have hx2 : x⁻¹ = Real.sqrt 2 := by
      have : (x⁻¹) ^ 2 = (Real.sqrt 2) ^ 2 := by
        rw [show x⁻¹ ^ 2 = 2 from ht2, Real.sq_sqrt zero_le_two]
      nlinarith [inv_pos.2 hx, Real.sqrt_nonneg 2]
    calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
      _ = 1 / Real.sqrt 2 := by rw [hx2, one_div]
  have hgt : (27 / 4 : ℝ) * t ^ 2 < (1 + t) ^ 3 := by
    have hpos : 0 < (t - 2) ^ 2 * (t + 1 / 4) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 ht_ne2)) (by positivity)
    linarith [hpoly]
  have hden_gt : (3 * Real.sqrt 3 / 2) * t < (1 + t) * Real.sqrt (1 + t) := by
    nlinarith [hden_pos, (by positivity : 0 ≤ (3 * Real.sqrt 3 / 2) * t)]
  rw [div_lt_div_iff₀ hden_pos (by positivity)]
  linarith

/-- For every `L > 2 / (3 * √3)` and every `x > 0`, `y ↦ -Real.log y` is locally
`L`-epismooth at `x` (`EpiSmooth.tex`, line 49). -/
theorem negLog_isLocallyBallEpiSmoothAt_of_gt {x L : ℝ} (hx : 0 < x)
    (hL : 2 / (3 * Real.sqrt 3) < L) :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let f : E1 → ℝ := fun u ↦ -Real.log (u 0)
    let g : E1 → E1 := fun u ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -(u 0)⁻¹)
    IsLocallyBallEpiSmoothAt L f g (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) := by
  intro E1 f g
  set x0 : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  have hx0_coord : x0 0 = x := rfl
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ x⁻¹ ^ 2
  have hA : A.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [A]
  let L_proj : E1 →L[ℝ] ℝ :=
    ((LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toLinearMap).toContinuousLinearMap
  have hL_proj_apply : ∀ u : E1, L_proj u = u 0 := fun _ ↦ rfl
  let φ : ℝ →L[ℝ] E1 :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun _ : Fin 1 ↦ LinearMap.id)).toContinuousLinearMap
  have hφ_apply : ∀ r : ℝ, (φ r) 0 = r := fun _ ↦ rfl
  have hf_deriv : ∀ᶠ y in 𝓝 x0, HasFDerivAt f (innerSL ℝ (g y)) y := by
    have hmem : ∀ᶠ y in 𝓝 x0, 0 < y 0 :=
      (isOpen_Ioi.preimage L_proj.continuous).mem_nhds
        (by simpa [hL_proj_apply, hx0_coord] using hx)
    filter_upwards [hmem] with y hy_pos
    have hlog := (Real.hasDerivAt_log hy_pos.ne').neg.comp_hasFDerivAt y L_proj.hasFDerivAt
    refine hlog.congr_fderiv ?_
    ext w
    rw [smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply]
    simp [g, hL_proj_apply, mul_comm]
  have hg_deriv : HasFDerivAt g A.toEuclideanLin.toContinuousLinearMap x0 := by
    have hinv : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x⁻¹ ^ 2) x :=
      (hasDerivAt_inv hx.ne').neg.congr_deriv (by rw [neg_neg, inv_pow])
    have hcomp := hinv.comp_hasFDerivAt x0
      (by simpa [hx0_coord, hL_proj_apply] using L_proj.hasFDerivAt)
    have htot := φ.hasFDerivAt.comp x0 hcomp
    refine htot.congr_fderiv ?_
    ext w i; fin_cases i
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
    change (φ ((x⁻¹ ^ 2) * L_proj w)) 0 = (A *ᵥ w.ofLp) 0
    rw [hφ_apply, hL_proj_apply]
    simp [A, Matrix.mulVec, dotProduct]
  have hM_lt : (epiSmoothMatrix_isHermitian (g x0).ofLp hA).maxEigenvalue < L := by
    refine (epiSmoothMatrix_maxEigenvalue_lt_iff hA L).2 ?_
    set lam : ℝ := (x⁻¹ ^ 2) / ((1 + x⁻¹ ^ 2) * Real.sqrt (1 + x⁻¹ ^ 2))
    have hlam_le := (negLog_hessian_eigenvalue_le hx).1
    refine ⟨L - lam, sub_pos.2 (hlam_le.trans_lt hL), fun h ↦ ?_⟩
    rw [sub_sub_cancel]
    have hg_norm : ‖g x0‖ ^ 2 = x⁻¹ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [g, hx0_coord, Real.norm_eq_abs, sq_abs]
    have hgh : ⟪g x0, h⟫_ℝ ^ 2 = x⁻¹ ^ 2 * (h 0) ^ 2 := by
      rw [PiLp.inner_apply]; simp [g, hx0_coord]; ring
    have hh_sq : ‖h‖ ^ 2 = (h 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hAh : ⟪h, A.toEuclideanLin h⟫_ℝ = x⁻¹ ^ 2 * (h 0) ^ 2 := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply]
      simp [A, Matrix.mulVec, dotProduct]; ring
    rw [hAh, hg_norm, hh_sq, hgh]
    have hs_pos : 0 < Real.sqrt (x⁻¹ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
    have hl : lam * Real.sqrt (x⁻¹ ^ 2 + 1) * ((h 0) ^ 2 + x⁻¹ ^ 2 * (h 0) ^ 2) =
        x⁻¹ ^ 2 * (h 0) ^ 2 := by
      dsimp only [lam]
      have heq : 1 + x⁻¹ ^ 2 = x⁻¹ ^ 2 + 1 := add_comm 1 _
      rw [← heq]
      field_simp [hs_pos.ne', (by positivity : 1 + x⁻¹ ^ 2 ≠ 0)]
    exact hl.ge
  have hL_pos : 0 < L := lt_trans (by positivity) hL
  exact isLocallyBallEpiSmoothAt_of_maxEigenvalue_lt hL_pos hA hf_deriv hg_deriv hM_lt

/-- **Local `(2 / (3 * √3))`-epismoothness of `-log x` at every `x > 0` (`EpiSmooth.tex:49`)**:
covers both `x ≠ 1 / √2` (via `λ_max(M(x)) < 2 / (3 * √3)`) and the critical point
`x = 1 / √2` (via fourth-order logarithmic lower bound). -/
theorem negLog_isLocallyBallEpiSmoothAt {x : ℝ} (hx : 0 < x) :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let f : E1 → ℝ := fun u ↦ -Real.log (u 0)
    let g : E1 → E1 := fun u ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -(u 0)⁻¹)
    IsLocallyBallEpiSmoothAt (2 / (3 * Real.sqrt 3)) f g
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) := by
  intro E1 f g
  set L0 : ℝ := 2 / (3 * Real.sqrt 3)
  have hL0_pos : 0 < L0 := by positivity
  by_cases hne : x ≠ 1 / Real.sqrt 2
  · set x0 : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
    have hx0_coord : x0 0 = x := rfl
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ x⁻¹ ^ 2
    have hA : A.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [A]
    let L_proj : E1 →L[ℝ] ℝ :=
      ((LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).comp
        (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toLinearMap).toContinuousLinearMap
    have hL_proj_apply : ∀ u : E1, L_proj u = u 0 := fun _ ↦ rfl
    let φ : ℝ →L[ℝ] E1 :=
      ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toLinearMap.comp
        (LinearMap.pi fun _ : Fin 1 ↦ LinearMap.id)).toContinuousLinearMap
    have hφ_apply : ∀ r : ℝ, (φ r) 0 = r := fun _ ↦ rfl
    have hf_deriv : ∀ᶠ y in 𝓝 x0, HasFDerivAt f (innerSL ℝ (g y)) y := by
      have hmem : ∀ᶠ y in 𝓝 x0, 0 < y 0 :=
        (isOpen_Ioi.preimage L_proj.continuous).mem_nhds
          (by simpa [hL_proj_apply, hx0_coord] using hx)
      filter_upwards [hmem] with y hy_pos
      have hlog := (Real.hasDerivAt_log hy_pos.ne').neg.comp_hasFDerivAt y L_proj.hasFDerivAt
      refine hlog.congr_fderiv ?_
      ext w
      rw [smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply]
      simp [g, hL_proj_apply, mul_comm]
    have hg_deriv : HasFDerivAt g A.toEuclideanLin.toContinuousLinearMap x0 := by
      have hinv : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x⁻¹ ^ 2) x :=
        (hasDerivAt_inv hx.ne').neg.congr_deriv (by rw [neg_neg, inv_pow])
      have hcomp := hinv.comp_hasFDerivAt x0
        (by simpa [hx0_coord, hL_proj_apply] using L_proj.hasFDerivAt)
      refine (φ.hasFDerivAt.comp x0 hcomp).congr_fderiv ?_
      ext w i; fin_cases i
      rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
      change (φ ((x⁻¹ ^ 2) * L_proj w)) 0 = (A *ᵥ w.ofLp) 0
      rw [hφ_apply, hL_proj_apply]
      simp [A, Matrix.mulVec, dotProduct]
    have hM_lt : (epiSmoothMatrix_isHermitian (g x0).ofLp hA).maxEigenvalue < L0 := by
      refine (epiSmoothMatrix_maxEigenvalue_lt_iff hA L0).2 ?_
      set lam : ℝ := (x⁻¹ ^ 2) / ((1 + x⁻¹ ^ 2) * Real.sqrt (1 + x⁻¹ ^ 2))
      have hlam_lt := (negLog_hessian_eigenvalue_le hx).2 hne
      refine ⟨L0 - lam, sub_pos.2 hlam_lt, fun h ↦ ?_⟩
      rw [sub_sub_cancel]
      have hg_norm : ‖g x0‖ ^ 2 = x⁻¹ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [g, hx0_coord, Real.norm_eq_abs, sq_abs]
      have hgh : ⟪g x0, h⟫_ℝ ^ 2 = x⁻¹ ^ 2 * (h 0) ^ 2 := by
        rw [PiLp.inner_apply]; simp [g, hx0_coord]; ring
      have hh_sq : ‖h‖ ^ 2 = (h 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      have hAh : ⟪h, A.toEuclideanLin h⟫_ℝ = x⁻¹ ^ 2 * (h 0) ^ 2 := by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply]
        simp [A, Matrix.mulVec, dotProduct]; ring
      rw [hAh, hg_norm, hh_sq, hgh]
      have hs_pos : 0 < Real.sqrt (x⁻¹ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
      have hl : lam * Real.sqrt (x⁻¹ ^ 2 + 1) * ((h 0) ^ 2 + x⁻¹ ^ 2 * (h 0) ^ 2) =
          x⁻¹ ^ 2 * (h 0) ^ 2 := by
        dsimp only [lam]
        have heq : 1 + x⁻¹ ^ 2 = x⁻¹ ^ 2 + 1 := add_comm 1 _
        rw [← heq]
        field_simp [hs_pos.ne', (by positivity : 1 + x⁻¹ ^ 2 ≠ 0)]
      exact hl.ge
    exact isLocallyBallEpiSmoothAt_of_maxEigenvalue_lt hL0_pos hA hf_deriv hg_deriv hM_lt
  · push Not at hne
    subst hne
    set r : ℝ := 1 / (20 * Real.sqrt 2)
    refine ⟨hL0_pos, r, by positivity, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    set u : ℝ := Real.sqrt 2 * (y 0 - 1 / Real.sqrt 2)
    have hnorm_y : ‖y - WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / Real.sqrt 2)‖ =
        |y 0 - 1 / Real.sqrt 2| := by
      have h0 : (y - WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / Real.sqrt 2)) 0 =
          y 0 - 1 / Real.sqrt 2 := rfl
      have hsq : ‖y - WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / Real.sqrt 2)‖ ^ 2 =
          (y 0 - 1 / Real.sqrt 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Real.norm_eq_abs, sq_abs]
        exact congrArg (· ^ 2) h0
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    have hu_abs : |u| < 1 / 20 := by
      rw [hnorm_y] at hy
      dsimp only [u]
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.2 zero_lt_two)]
      calc Real.sqrt 2 * |y 0 - 1 / Real.sqrt 2| < Real.sqrt 2 * (1 / (20 * Real.sqrt 2)) :=
            mul_lt_mul_of_pos_left hy (Real.sqrt_pos.2 zero_lt_two)
        _ = 1 / 20 := by field_simp [(Real.sqrt_pos.2 zero_lt_two).ne']
    have hu_le : |u| ≤ 1 / 20 := hu_abs.le
    have hy0_eq : y 0 = (1 / Real.sqrt 2) * (1 + u) := by
      dsimp only [u]; field_simp [(Real.sqrt_pos.2 zero_lt_two).ne']; ring
    have hlog_ge : u - u ^ 2 / 2 + u ^ 3 / 3 - (17 / 60 : ℝ) * u ^ 4 ≤ Real.log (1 + u) := by
      let p : ℝ → ℝ :=
        fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - (17 / 60 : ℝ) * t ^ 4)
      have hp0 : p 0 = 0 := by simp [p]
      have hp_deriv : ∀ t : ℝ, -(1 / 10 : ℝ) ≤ t → t ≤ 1 / 10 →
          HasDerivAt p (1 / (1 + t) - (1 - t + t ^ 2 - (17 / 15 : ℝ) * t ^ 3)) t := by
        intro t ht0 _
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add 1
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
          simpa using hlin.log (by linarith)
        have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3 - (17 / 60 : ℝ) * s ^ 4)
            (1 - t + t ^ 2 - (17 / 15 : ℝ) * t ^ 3) t := by
          have hd1 := hasDerivAt_id t
          have hd2 := (hasDerivAt_pow 2 t).div_const 2
          have hd3 := (hasDerivAt_pow 3 t).div_const 3
          have hd4 := (hasDerivAt_pow 4 t).const_mul (17 / 60 : ℝ)
          refine (((hd1.sub hd2).add hd3).sub hd4).congr_deriv ?_; ring
        exact h1.sub h2
      have hp_div : ∀ t : ℝ, -(1 / 10 : ℝ) ≤ t →
          1 / (1 + t) - (1 - t + t ^ 2 - (17 / 15 : ℝ) * t ^ 3) =
            (t ^ 3 * ((2 / 15 : ℝ) + (17 / 15 : ℝ) * t)) / (1 + t) := by
        intro t ht0; field_simp [(by linarith : 1 + t ≠ 0)]; ring
      rcases le_or_gt 0 u with hu_nn | hu_neg
      · have hp_mono : MonotoneOn p (Icc 0 (1 / 20)) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 20))
          · exact fun t ht ↦
              (hp_deriv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
          · exact fun t ht ↦
              (hp_deriv t (by linarith [interior_subset ht |>.1])
                (by linarith [interior_subset ht |>.2])).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            rw [(hp_deriv t (by linarith [ht.1]) (by linarith [ht.2])).deriv,
              hp_div t (by linarith [ht.1])]
            exact div_nonneg (mul_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.1]))
              (by linarith [ht.1])
        have hu_mem : u ∈ Icc (0 : ℝ) (1 / 20) := ⟨hu_nn, (le_abs_self u).trans hu_le⟩
        have hle0 := hp_mono ⟨le_rfl, by norm_num⟩ hu_mem hu_nn
        rw [hp0] at hle0; exact sub_nonneg.1 hle0
      · have hp_anti : AntitoneOn p (Icc (-1 / 20) 0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 20) 0)
          · exact fun t ht ↦
              (hp_deriv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
          · exact fun t ht ↦
              (hp_deriv t (by linarith [interior_subset ht |>.1])
                (by linarith [interior_subset ht |>.2])).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            rw [(hp_deriv t (by linarith [ht.1]) (by linarith [ht.2])).deriv,
              hp_div t (by linarith [ht.1])]
            have ht3_nonpos : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t, ht.2]
            have hfac_pos : 0 < (2 / 15 : ℝ) + (17 / 15 : ℝ) * t := by linarith [ht.1]
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg ht3_nonpos hfac_pos.le) (by linarith [ht.1])
        have hu_mem : u ∈ Icc (-1 / 20 : ℝ) 0 := ⟨by linarith [neg_le_abs u], hu_neg.le⟩
        have hle0 := hp_anti hu_mem ⟨by norm_num, le_rfl⟩ hu_neg.le
        rw [hp0] at hle0; exact sub_nonneg.1 hle0
    set q : ℝ := u - u ^ 2 / 2 + u ^ 3 / 3 - (17 / 60 : ℝ) * u ^ 4
    have hq_nn : 0 ≤ 1 + (2 / 3 : ℝ) * q := by
      have hu_lo : -(1 / 20 : ℝ) ≤ u := by linarith only [neg_le_abs u, hu_le]
      have hu_hi : u ≤ 1 / 20 := (le_abs_self u).trans hu_le
      have hu2_hi : u ^ 2 ≤ 1 / 400 := by
        rw [← sq_abs u]; exact (pow_le_pow_left₀ (abs_nonneg u) hu_le 2).trans_eq (by norm_num)
      have hu3_lo : -(1 / 8000 : ℝ) ≤ u ^ 3 := by
        have h1 : |u ^ 3| ≤ 1 / 8000 := by
          rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg u) hu_le 3).trans_eq (by norm_num)
        linarith only [neg_le_abs (u ^ 3), h1]
      have hu4_hi : u ^ 4 ≤ 1 / 160000 := by
        have h1 : |u ^ 4| ≤ 1 / 160000 := by
          rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg u) hu_le 4).trans_eq (by norm_num)
        linarith only [le_abs_self (u ^ 4), h1]
      dsimp only [q]; linarith only [hu_lo, hu_hi, hu2_hi, hu3_lo, hu4_hi]
    have hlog_nn : 0 ≤ 1 + (2 / 3 : ℝ) * Real.log (1 + u) := by linarith only [hq_nn, hlog_ge]
    have hpoly_sq :
        (1 + (2 / 3 : ℝ) * q) ^ 2 - (1 + (4 / 3 : ℝ) * u - (2 / 9 : ℝ) * u ^ 2) =
          u ^ 4 * ((4 / 135 - (2 / 5 : ℝ) * u) +
            (u ^ 2 / 405) * (71 - 34 * u) + (289 / 8100 : ℝ) * u ^ 4) := by
      dsimp only [q]; ring
    have hu_hi : u ≤ 1 / 20 := (le_abs_self u).trans hu_le
    have hterm1 : 0 ≤ 4 / 135 - (2 / 5 : ℝ) * u := by linarith
    have hterm2 : 0 ≤ (u ^ 2 / 405) * (71 - 34 * u) :=
      mul_nonneg (div_nonneg (sq_nonneg u) (by norm_num)) (by linarith)
    have hterm3 : 0 ≤ (289 / 8100 : ℝ) * u ^ 4 := by positivity
    have hquad_le_sq : 1 + (4 / 3 : ℝ) * u - (2 / 9 : ℝ) * u ^ 2 ≤
        (1 + (2 / 3 : ℝ) * Real.log (1 + u)) ^ 2 := by
      have h1 : 1 + (4 / 3 : ℝ) * u - (2 / 9 : ℝ) * u ^ 2 ≤ (1 + (2 / 3 : ℝ) * q) ^ 2 := by
        have hpos_prod : 0 ≤ u ^ 4 * ((4 / 135 - (2 / 5 : ℝ) * u) +
            (u ^ 2 / 405) * (71 - 34 * u) + (289 / 8100 : ℝ) * u ^ 4) :=
          mul_nonneg (by positivity) (by linarith)
        linarith only [hpoly_sq, hpos_prod]
      have h2 : (1 + (2 / 3 : ℝ) * q) ^ 2 ≤ (1 + (2 / 3 : ℝ) * Real.log (1 + u)) ^ 2 :=
        pow_le_pow_left₀ hq_nn (by linarith only [hlog_ge]) 2
      exact h1.trans h2
    have hsqrt_le : Real.sqrt (1 + (4 / 3 : ℝ) * u - (2 / 9 : ℝ) * u ^ 2) ≤
        1 + (2 / 3 : ℝ) * Real.log (1 + u) :=
      Real.sqrt_le_iff.2 ⟨hlog_nn, hquad_le_sq⟩
    set x0 : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / Real.sqrt 2)
    have hx0_val : x0 0 = 1 / Real.sqrt 2 := rfl
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hg0_val : (g x0) 0 = -Real.sqrt 2 := by simp [g, x0]
    have hgnorm : ‖g x0‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [hg0_val, Real.norm_eq_abs, sq_abs]
    have hs_eq : Real.sqrt (‖g x0‖ ^ 2 + 1) = Real.sqrt 3 := by rw [hgnorm]; norm_num
    have hL0s : L0 * Real.sqrt (‖g x0‖ ^ 2 + 1) = 2 / 3 := by
      rw [hs_eq]; dsimp only [L0]; field_simp [hs3_pos.ne']
    have hshift0 : (y - x0 + (1 / (L0 * Real.sqrt (‖g x0‖ ^ 2 + 1))) • g x0) 0 =
        (u - 3) / Real.sqrt 2 := by
      have h0 : (y - x0 + (1 / (L0 * Real.sqrt (‖g x0‖ ^ 2 + 1))) • g x0) 0 =
          y 0 - x0 0 + (1 / (L0 * Real.sqrt (‖g x0‖ ^ 2 + 1))) * (g x0) 0 := rfl
      rw [h0, hL0s, hy0_eq, hx0_val, hg0_val]
      field_simp [hs2_pos.ne']; rw [Real.sq_sqrt zero_le_two]; ring
    have hnorm_shift : ‖y - x0 + (1 / (L0 * Real.sqrt (‖g x0‖ ^ 2 + 1))) • g x0‖ ^ 2 =
        (u - 3) ^ 2 / 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, hshift0, div_pow, Real.sq_sqrt zero_le_two]
    have hL0_inv_sq : (1 / L0) ^ 2 = 27 / 4 := by
      dsimp only [L0]
      rw [one_div_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    set r2 : ℝ :=
      (1 / L0) ^ 2 - ‖y - x0 + (1 / (L0 * Real.sqrt (‖g x0‖ ^ 2 + 1))) • g x0‖ ^ 2
    have hr2_eq : r2 = (9 / 4 : ℝ) * (1 + (4 / 3 : ℝ) * u - (2 / 9 : ℝ) * u ^ 2) := by
      dsimp only [r2]; rw [hL0_inv_sq, hnorm_shift]; ring
    have hquad_nn : 0 ≤ 1 + (4 / 3 : ℝ) * u - (2 / 9 : ℝ) * u ^ 2 := by
      have hu_lo : -(1 / 20 : ℝ) ≤ u := by linarith only [neg_le_abs u, hu_le]
      have hu2_hi : u ^ 2 ≤ 1 / 400 := by
        rw [← sq_abs u]; exact (pow_le_pow_left₀ (abs_nonneg u) hu_le 2).trans_eq (by norm_num)
      linarith only [hu_lo, hu2_hi]
    have hr2_nn : 0 ≤ r2 := by rw [hr2_eq]; positivity
    have hsqrt_r2 : Real.sqrt r2 =
        (3 / 2 : ℝ) * Real.sqrt (1 + (4 / 3 : ℝ) * u - (2 / 9 : ℝ) * u ^ 2) := by
      rw [hr2_eq, Real.sqrt_mul (by norm_num),
        show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hf_eq : f y = f x0 - Real.log (1 + u) := by
      dsimp only [f]
      rw [hy0_eq, hx0_val, Real.log_mul (by positivity) (by linarith only [neg_le_abs u, hu_le])]
      ring
    have hgoal_real : f y ≤
        f x0 + 1 / (L0 * Real.sqrt (‖g x0‖ ^ 2 + 1)) - Real.sqrt r2 := by
      rw [hf_eq, hL0s, hsqrt_r2]
      calc f x0 - Real.log (1 + u)
          ≤ f x0 + 3 / 2 - (3 / 2 : ℝ) *
              Real.sqrt (1 + (4 / 3 : ℝ) * u - (2 / 9 : ℝ) * u ^ 2) := by
            linarith only [hsqrt_le]
        _ = f x0 + 1 / (2 / 3 : ℝ) - (3 / 2 : ℝ) *
              Real.sqrt (1 + (4 / 3 : ℝ) * u - (2 / 9 : ℝ) * u ^ 2) := by
            norm_num
    rw [epiBallUB_def]; dsimp only
    change (f y : EReal) ≤
      if 0 ≤ r2 then ((f x0 + 1 / (L0 * Real.sqrt (‖g x0‖ ^ 2 + 1)) - Real.sqrt r2 : ℝ) : EReal)
      else ⊤
    simp only [hr2_nn, ↓reduceIte, EReal.coe_le_coe_iff]
    exact hgoal_real

end NegLogExample

end Papers.arxiv_2410_14811
