module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yurii Nesterov, "Local and Global Convergence of Greedy Parabolic Target-Following Methods for
Linear Programming", arXiv:2412.14934 (v1), https://arxiv.org/abs/2412.14934. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.SelfConcordant
public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import PaperLib.Optimization.LinearProgramming.StandardForm

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Parabolic Target Space, Functional Proximity Measures, and Universal Tangent Directions

Foundational objects, proximity bounds, and Universal Tangent Direction (UTD) identities for
Nesterov's Parabolic Target-Following Methods for standard-form linear programming
(`arXiv:2412.14934v1`, Sections 1, 2, 4, and 5):

1. **Vector norm helpers**: `l1Norm`, `l4Norm`, `linfNorm`, Hadamard product estimates
   `vecNorm_mul_le_l4` and `vecNorm_mul_le`, `l4Norm_le_vecNorm`, `vecNorm_le_l1Norm`, and
   `vecNorm_sq_eq_sum_sq`.
2. **Primal–dual LP strict feasibility & parabolic target space**: `IsStrictPrimalDualFeasible`,
   `IsStrictPrimalDualFeasible.duality_gap_eq`, `IsParabolicTarget`, `targetRho`, `targetMuStar`,
   `targetAlphaBar`, `IsFeasibleTargetPair`, `barrierF`, `barrierOptPhi`, `funcProxPsi`,
   `residualVec`, `funcProxPsi_nonneg`, `funcProxPsi_eq_zero_iff`, and canonical initialization
   (`initSigma`, `initV0`, `initV`).
3. **Proximity measures & greedy target decay**: `chiZero`, `chiOne`, `chiTwo`, `proxDelta`,
   two-sided residual and complementarity bounds (`residualVec_ge_of_proxDelta_le`,
   `residualVec_le_of_proxDelta_le`, `xs_ge_of_proxDelta_le`, `xs_le_of_proxDelta_le`),
   `chiOne_le_of_proxDelta_le`, `chiZero_le_of_proxDelta_le`, `targetRho_greedy_eq`, and geometric
   decay (`targetMuStar_greedy_decay`, `targetMuStar_greedy_decay_of_targetAlphaBar`).
4. **Universal Tangent Direction & step lower bound**: `IsUTD`, `IsUTD.dotProduct_eq_zero`,
   `existsUnique_isUTD`, `IsUTD.energy_eq`, `two_mul_sum_abs_mul_le_energy`,
   `two_mul_vecNorm_mul_le_energy`, and `r_le_vecNorm_div_of_neg_sum_log_eq`.
5. **Non-vacuity witness**: concrete `Fin 1 × Fin 2` witness
   `exists_parabolicTarget_witness_fin1_fin2`.

## Main declarations

- `l1Norm`, `l4Norm`, `linfNorm`, `vecNorm_sq_eq_sum_sq`, `l4Norm_le_vecNorm`, `vecNorm_mul_le_l4`,
  `vecNorm_mul_le`, `vecNorm_le_l1Norm`.
- `IsStrictPrimalDualFeasible`, `IsStrictPrimalDualFeasible.duality_gap_eq`, `IsParabolicTarget`,
  `targetRho`, `targetMuStar`, `targetAlphaBar`, `IsFeasibleTargetPair`, `barrierF`,
  `barrierOptPhi`, `funcProxPsi`, `residualVec`, `sum_residualVec`, `funcProxPsi_eq_neg_sum_log`,
  `funcProxPsi_nonneg`, `funcProxPsi_eq_zero_iff`, `initSigma`, `initV0`, `initV`,
  `isFeasibleTargetPair_init`, `funcProxPsi_init`, `targetMuStar_init`.
- `chiZero`, `chiOne`, `chiTwo`, `proxDelta`, `residualVec_ge_of_proxDelta_le`,
  `residualVec_le_of_proxDelta_le`, `xs_ge_of_proxDelta_le`, `xs_le_of_proxDelta_le`,
  `chiOne_le_of_proxDelta_le`, `chiZero_le_of_proxDelta_le`, `targetRho_greedy_eq`,
  `targetMuStar_greedy_decay`, `targetMuStar_greedy_decay_of_targetAlphaBar`.
- `IsUTD`, `IsUTD.dotProduct_eq_zero`, `existsUnique_isUTD`, `IsUTD.energy_eq`,
  `two_mul_sum_abs_mul_le_energy`, `two_mul_vecNorm_mul_le_energy`,
  `r_le_vecNorm_div_of_neg_sum_log_eq`, `exists_parabolicTarget_witness_fin1_fin2`.

## Source correspondence

Corresponds to `arXiv:2412.14934v1` (`main.tex`):
- `\label{eq-Prod}`: `vecNorm_mul_le_l4`, `l4Norm_le_vecNorm`, `vecNorm_mul_le`.
- `\label{eq-SFeas}`, `\label{eq-cost}`: `IsStrictPrimalDualFeasible`,
  `IsStrictPrimalDualFeasible.dualSlack_eq`, `IsStrictPrimalDualFeasible.duality_gap_eq`.
- `\label{def-UW}`, `\label{def-FProx}`: `IsParabolicTarget`,
  `targetRho`, `IsFeasibleTargetPair`, `barrierF`, `barrierOptPhi`, `funcProxPsi`,
  `funcProxPsi_nonneg`, `funcProxPsi_eq_zero_iff`.
- `\label{eq-Start}`: `initSigma`, `initV0`, `initV`, `isFeasibleTargetPair_init`,
  `residualVec_init`, `targetRho_init`, `funcProxPsi_init`, `targetMuStar_init`.
- `\label{eq-Sum}`, `\label{def-Rho}`: `residualVec`, `sum_residualVec`, `chiZero`, `chiOne`,
  `chiTwo`, `proxDelta`.
- `\label{def-ASK}`: `IsUTD`, `IsUTD.dotProduct_eq_zero`, `existsUnique_isUTD`, `IsUTD.energy_eq`.
- `\label{eq-Prop}`, `\label{eq-Rho}`: `residualVec_ge_of_proxDelta_le`,
  `residualVec_le_of_proxDelta_le`, `xs_ge_of_proxDelta_le`, `xs_le_of_proxDelta_le`,
  `chiOne_le_of_proxDelta_le`, `chiZero_le_of_proxDelta_le`.
- `\label{eq-OLow}`, `\label{eq-OAlpha}`: `targetRho_greedy_eq`, `targetRho_greedy_ge`.
- `\label{eq-TL1}`: `two_mul_sum_abs_mul_le_energy`, `two_mul_vecNorm_mul_le_energy`.
- `\label{eq-Rate}`: `targetMuStar`, `targetAlphaBar`, `targetMuStar_greedy_decay`,
  `targetMuStar_greedy_decay_of_targetAlphaBar`.
- `\label{eq-Size}`, `\label{lm-LStep}`: `r_le_vecNorm_div_of_neg_sum_log_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_14934

open scoped Matrix
open Optimization

/-! ### 1. Vector Norm Helpers -/

section VectorNorms

variable {ι : Type*} [Fintype ι]

private lemma sum_sq_le_sq_sum {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i ^ 2 ≤ (∑ i, a i) ^ 2 := by
  calc ∑ i, a i ^ 2 = ∑ i, a i * a i := by simp only [sq]
    _ ≤ ∑ i, a i * ∑ j, a j := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)) (ha i)
    _ = (∑ i, a i) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- The $\ell_1$ norm `∑ i, |x i|` of a vector `x : ι → ℝ`. -/
def l1Norm (x : ι → ℝ) : ℝ := ∑ i, |x i|
theorem l1Norm_def (x : ι → ℝ) : l1Norm x = ∑ i, |x i| := rfl
@[simp, grind =] theorem l1Norm_zero : l1Norm (0 : ι → ℝ) = 0 := by simp [l1Norm_def]
/-- `l1Norm x` is always nonnegative. -/
theorem l1Norm_nonneg (x : ι → ℝ) : 0 ≤ l1Norm x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell_4$ norm `(∑ i, |x i| ^ 4) ^ (1 / 4 : ℝ)` of a vector `x : ι → ℝ`. -/
noncomputable def l4Norm (x : ι → ℝ) : ℝ := (∑ i, |x i| ^ 4) ^ (1 / 4 : ℝ)
theorem l4Norm_def (x : ι → ℝ) : l4Norm x = (∑ i, |x i| ^ 4) ^ (1 / 4 : ℝ) := rfl
@[simp, grind =] theorem l4Norm_zero : l4Norm (0 : ι → ℝ) = 0 := by simp [l4Norm_def]
/-- `l4Norm x` is always nonnegative. -/
theorem l4Norm_nonneg (x : ι → ℝ) : 0 ≤ l4Norm x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 4) _
/-- The fourth power of `l4Norm x` equals `∑ i, |x i| ^ 4`. -/
theorem l4Norm_pow_four (x : ι → ℝ) : l4Norm x ^ 4 = ∑ i, |x i| ^ 4 := by
  have hS : 0 ≤ ∑ i, |x i| ^ 4 := Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 4
  rw [l4Norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num

/-- The $\ell_\infty$ norm `max_i |x i|` (defaulting to `0` on an empty index type). -/
def linfNorm (x : ι → ℝ) : ℝ := Finset.univ.fold max 0 (fun i ↦ |x i|)
theorem linfNorm_def (x : ι → ℝ) : linfNorm x = Finset.univ.fold max 0 (fun i ↦ |x i|) := rfl
/-- `linfNorm x` is always nonnegative. -/
theorem linfNorm_nonneg (x : ι → ℝ) : 0 ≤ linfNorm x :=
  ((Finset.fold_max_le (s := Finset.univ) (b := (0 : ℝ)) (f := fun i ↦ |x i|)
    (c := linfNorm x)).mp le_rfl).1
@[simp, grind =] theorem linfNorm_zero : linfNorm (0 : ι → ℝ) = 0 := by
  refine le_antisymm ?_ (linfNorm_nonneg 0)
  rw [linfNorm_def, Finset.fold_max_le]; exact ⟨le_rfl, fun _ _ ↦ by simp⟩
/-- Every coordinate magnitude `|x i|` is bounded above by `linfNorm x`. -/
theorem abs_le_linfNorm (x : ι → ℝ) (i : ι) : |x i| ≤ linfNorm x :=
  ((Finset.fold_max_le (s := Finset.univ) (b := (0 : ℝ)) (f := fun j ↦ |x j|)
    (c := linfNorm x)).mp le_rfl).2 i (Finset.mem_univ i)
/-- For `0 ≤ C`, `linfNorm x ≤ C` holds if and only if `|x i| ≤ C` for all `i`. -/
theorem linfNorm_le_iff {x : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    linfNorm x ≤ C ↔ ∀ i, |x i| ≤ C := by
  rw [linfNorm_def, Finset.fold_max_le]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hC, fun i _ ↦ h i⟩⟩

/-- Square of the Euclidean norm `InteriorPoint.vecNorm x` equals `∑ i, x i ^ 2`. -/
theorem vecNorm_sq_eq_sum_sq (x : ι → ℝ) : InteriorPoint.vecNorm x ^ 2 = ∑ i, x i ^ 2 := by
  rw [InteriorPoint.vecNorm_sq, dotProduct]; simp only [sq]

/-- The $\ell_4$ norm is bounded above by the Euclidean norm: `l4Norm x ≤ vecNorm x`. -/
theorem l4Norm_le_vecNorm (x : ι → ℝ) : l4Norm x ≤ InteriorPoint.vecNorm x := by
  have hpow : l4Norm x ^ 4 ≤ InteriorPoint.vecNorm x ^ 4 := by
    have h4 : ∑ i, |x i| ^ 4 = ∑ i, (x i ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    rw [l4Norm_pow_four, h4, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, vecNorm_sq_eq_sum_sq]
    exact sum_sq_le_sq_sum fun i ↦ sq_nonneg (x i)
  exact le_of_pow_le_pow_left₀ (by norm_num) (InteriorPoint.vecNorm_nonneg x) hpow

/-- Cauchy–Schwarz Hadamard product bound in $\ell_4$:
`vecNorm (fun i ↦ x i * y i) ≤ l4Norm x * l4Norm y`. -/
theorem vecNorm_mul_le_l4 (x y : ι → ℝ) :
    InteriorPoint.vecNorm (fun i ↦ x i * y i) ≤ l4Norm x * l4Norm y := by
  have hsq_l4 : ∀ z : ι → ℝ, Real.sqrt (∑ i, (z i ^ 2) ^ 2) = l4Norm z ^ 2 := fun z ↦ by
    have h4 : ∑ i, (z i ^ 2) ^ 2 = (l4Norm z ^ 2) ^ 2 := by
      rw [← pow_mul, l4Norm_pow_four]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← sq_abs (z i), ← pow_mul]
    rw [h4, Real.sqrt_sq (sq_nonneg _)]
  have hsq : InteriorPoint.vecNorm (fun i ↦ x i * y i) ^ 2 ≤ (l4Norm x * l4Norm y) ^ 2 := by
    rw [vecNorm_sq_eq_sum_sq, mul_pow, ← hsq_l4 x, ← hsq_l4 y]
    simpa only [mul_pow] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ x i ^ 2) (fun i ↦ y i ^ 2)
  exact le_of_sq_le_sq hsq (mul_nonneg (l4Norm_nonneg x) (l4Norm_nonneg y))

/-- Hadamard product norm bound: `vecNorm (fun i ↦ x i * y i) ≤ vecNorm x * vecNorm y`. -/
theorem vecNorm_mul_le (x y : ι → ℝ) :
    InteriorPoint.vecNorm (fun i ↦ x i * y i) ≤
      InteriorPoint.vecNorm x * InteriorPoint.vecNorm y :=
  (vecNorm_mul_le_l4 x y).trans <|
    mul_le_mul (l4Norm_le_vecNorm x) (l4Norm_le_vecNorm y) (l4Norm_nonneg y)
      (InteriorPoint.vecNorm_nonneg x)

/-- The Euclidean norm is bounded above by the $\ell_1$ norm: `vecNorm x ≤ l1Norm x`. -/
theorem vecNorm_le_l1Norm (x : ι → ℝ) : InteriorPoint.vecNorm x ≤ l1Norm x := by
  have hsq : InteriorPoint.vecNorm x ^ 2 ≤ l1Norm x ^ 2 := by
    rw [vecNorm_sq_eq_sum_sq, l1Norm_def, show ∑ i, x i ^ 2 = ∑ i, |x i| ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ (sq_abs (x i)).symm]
    exact sum_sq_le_sq_sum fun i ↦ abs_nonneg (x i)
  exact le_of_sq_le_sq hsq (l1Norm_nonneg x)

end VectorNorms

/-! ### 2. Primal–Dual LP Strict Feasibility and Parabolic Target Space -/

section ParabolicTargetSpace

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Strict primal–dual feasibility for a standard-form linear program: `x` is strictly primal
feasible (`A *ᵥ x = b`, `x > 0`), `s + Aᵀ *ᵥ y = c`, and `s > 0`. -/
def IsStrictPrimalDualFeasible (A : Matrix m n ℝ) (b : m → ℝ) (c x s : n → ℝ) (y : m → ℝ) : Prop :=
  LinearProgramming.IsStrictPrimalFeasible A b x ∧ s + Aᵀ *ᵥ y = c ∧ ∀ j, 0 < s j

theorem isStrictPrimalDualFeasible_def (A : Matrix m n ℝ) (b : m → ℝ) (c x s : n → ℝ)
    (y : m → ℝ) :
    IsStrictPrimalDualFeasible A b c x s y =
      (LinearProgramming.IsStrictPrimalFeasible A b x ∧ s + Aᵀ *ᵥ y = c ∧ ∀ j, 0 < s j) := rfl

variable {A : Matrix m n ℝ} {b : m → ℝ} {c x s : n → ℝ} {y : m → ℝ}

@[simp, grind =] theorem isStrictPrimalDualFeasible_iff :
    IsStrictPrimalDualFeasible A b c x s y ↔
      LinearProgramming.IsStrictPrimalFeasible A b x ∧ s + Aᵀ *ᵥ y = c ∧ ∀ j, 0 < s j := Iff.rfl
/-- Strict primal feasibility projection from `IsStrictPrimalDualFeasible`. -/
theorem IsStrictPrimalDualFeasible.isStrictPrimalFeasible
    (h : IsStrictPrimalDualFeasible A b c x s y) :
    LinearProgramming.IsStrictPrimalFeasible A b x := h.1
/-- Primal equality constraint `A *ᵥ x = b` for a strictly primal–dual feasible triple. -/
theorem IsStrictPrimalDualFeasible.primal_eq (h : IsStrictPrimalDualFeasible A b c x s y) :
    A *ᵥ x = b := h.1.mulVec_eq
/-- Strict positivity of every primal coordinate `x j`. -/
theorem IsStrictPrimalDualFeasible.x_pos (h : IsStrictPrimalDualFeasible A b c x s y) (j : n) :
    0 < x j := h.1.pos j
/-- Dual equality constraint `s + Aᵀ *ᵥ y = c` for a strictly primal–dual feasible triple. -/
theorem IsStrictPrimalDualFeasible.dual_eq (h : IsStrictPrimalDualFeasible A b c x s y) :
    s + Aᵀ *ᵥ y = c := h.2.1
/-- Strict positivity of every dual slack coordinate `s j`. -/
theorem IsStrictPrimalDualFeasible.s_pos (h : IsStrictPrimalDualFeasible A b c x s y) (j : n) :
    0 < s j := h.2.2 j
/-- The canonical dual slack `LinearProgramming.dualSlack A c y` equals `s`. -/
theorem IsStrictPrimalDualFeasible.dualSlack_eq (h : IsStrictPrimalDualFeasible A b c x s y) :
    LinearProgramming.dualSlack A c y = s := by
  rw [LinearProgramming.dualSlack_def, ← h.dual_eq, add_sub_cancel_right]
/-- Every strictly primal–dual feasible triple is dual feasible. -/
theorem IsStrictPrimalDualFeasible.to_isDualFeasible (h : IsStrictPrimalDualFeasible A b c x s y) :
    LinearProgramming.IsDualFeasible A c y :=
  LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr fun j ↦ by
    rw [h.dualSlack_eq]; exact (h.s_pos j).le
/-- Exact primal–dual duality gap identity `c ⬝ᵥ x - b ⬝ᵥ y = s ⬝ᵥ x`. -/
theorem IsStrictPrimalDualFeasible.duality_gap_eq (h : IsStrictPrimalDualFeasible A b c x s y) :
    c ⬝ᵥ x - b ⬝ᵥ y = s ⬝ᵥ x := by
  rw [LinearProgramming.primalObj_sub_dualObj_eq y h.isStrictPrimalFeasible.to_isPrimalFeasible,
    h.dualSlack_eq]

end ParabolicTargetSpace

section TargetParameters

variable {n : Type*} [Fintype n]

/-- Membership of control variable `(v0, v)` in the parabolic target set `v ⬝ᵥ v < v0`. -/
def IsParabolicTarget (v0 : ℝ) (v : n → ℝ) : Prop := v ⬝ᵥ v < v0
theorem isParabolicTarget_def (v0 : ℝ) (v : n → ℝ) :
    IsParabolicTarget v0 v = (v ⬝ᵥ v < v0) := rfl
@[simp, grind =] theorem isParabolicTarget_iff {v0 : ℝ} {v : n → ℝ} :
    IsParabolicTarget v0 v ↔ v ⬝ᵥ v < v0 := Iff.rfl
/-- Every parabolic target `(v0, v)` has strictly positive scalar component `0 < v0`. -/
theorem pos_of_isParabolicTarget {v0 : ℝ} {v : n → ℝ} (h : IsParabolicTarget v0 v) : 0 < v0 :=
  lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) h

/-- Parabolic target scaling parameter `ρ(v0, v) = (v0 - v ⬝ᵥ v) / (n + 1)`. -/
noncomputable def targetRho (v0 : ℝ) (v : n → ℝ) : ℝ :=
  (v0 - v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1)
theorem targetRho_def (v0 : ℝ) (v : n → ℝ) :
    targetRho v0 v = (v0 - v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) := rfl
/-- `targetRho v0 v` is strictly positive on the parabolic target set. -/
theorem targetRho_pos {v0 : ℝ} {v : n → ℝ} (h : IsParabolicTarget v0 v) : 0 < targetRho v0 v :=
  div_pos (sub_pos.mpr h) (by positivity)

/-- Parabolic target potential `μ^*(v0, v) = v0 ^ 2 / (v0 - v ⬝ᵥ v)`. -/
noncomputable def targetMuStar (v0 : ℝ) (v : n → ℝ) : ℝ := v0 ^ 2 / (v0 - v ⬝ᵥ v)
theorem targetMuStar_def (v0 : ℝ) (v : n → ℝ) : targetMuStar v0 v = v0 ^ 2 / (v0 - v ⬝ᵥ v) := rfl
/-- On the parabolic target set, `v0 ≤ targetMuStar v0 v`. -/
theorem le_targetMuStar {v0 : ℝ} {v : n → ℝ} (h : IsParabolicTarget v0 v) :
    v0 ≤ targetMuStar v0 v := by
  have hv0 : 0 < v0 := pos_of_isParabolicTarget h
  have hden : 0 < v0 - v ⬝ᵥ v := sub_pos.mpr h
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [targetMuStar_def, le_div_iff₀ hden]; nlinarith
/-- `targetMuStar v0 v` is strictly positive on the parabolic target set. -/
theorem targetMuStar_pos {v0 : ℝ} {v : n → ℝ} (h : IsParabolicTarget v0 v) :
    0 < targetMuStar v0 v := lt_of_lt_of_le (pos_of_isParabolicTarget h) (le_targetMuStar h)

/-- Parabolic aspect ratio `ᾱ(v0, v) = v0 / (v ⬝ᵥ v)`. -/
noncomputable def targetAlphaBar (v0 : ℝ) (v : n → ℝ) : ℝ := v0 / (v ⬝ᵥ v)
theorem targetAlphaBar_def (v0 : ℝ) (v : n → ℝ) : targetAlphaBar v0 v = v0 / (v ⬝ᵥ v) := rfl
/-- For a nonzero target vector `v ≠ 0` in the parabolic target set, `1 < targetAlphaBar v0 v`. -/
theorem one_lt_targetAlphaBar {v0 : ℝ} {v : n → ℝ} (h : IsParabolicTarget v0 v) (hv : v ≠ 0) :
    1 < targetAlphaBar v0 v := by
  have hvv : 0 < v ⬝ᵥ v := by
    rw [← InteriorPoint.vecNorm_sq]; exact sq_pos_of_pos (InteriorPoint.vecNorm_pos_iff.mpr hv)
  rw [targetAlphaBar_def, one_lt_div hvv]; exact h

end TargetParameters

section BarrierAndProximity

variable {m n : Type*} [Fintype n]

/-- Strict interior feasibility of a primal–dual point `(x, s, y)` together with a parabolic target
`(v0, v)`. -/
def IsFeasibleTargetPair [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (c x s : n → ℝ) (y : m → ℝ)
    (v0 : ℝ) (v : n → ℝ) : Prop :=
  IsStrictPrimalDualFeasible A b c x s y ∧ IsParabolicTarget v0 v ∧
    (∀ i, v i ^ 2 < x i * s i) ∧ s ⬝ᵥ x < v0

theorem isFeasibleTargetPair_def [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (c x s : n → ℝ)
    (y : m → ℝ) (v0 : ℝ) (v : n → ℝ) :
    IsFeasibleTargetPair A b c x s y v0 v =
      (IsStrictPrimalDualFeasible A b c x s y ∧ IsParabolicTarget v0 v ∧
        (∀ i, v i ^ 2 < x i * s i) ∧ s ⬝ᵥ x < v0) := rfl

section FeasibleTargetPairProj
variable [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {c x s : n → ℝ} {y : m → ℝ}
  {v0 : ℝ} {v : n → ℝ}

@[simp, grind =] theorem isFeasibleTargetPair_iff :
    IsFeasibleTargetPair A b c x s y v0 v ↔
      IsStrictPrimalDualFeasible A b c x s y ∧ IsParabolicTarget v0 v ∧
        (∀ i, v i ^ 2 < x i * s i) ∧ s ⬝ᵥ x < v0 := Iff.rfl
/-- Strict primal–dual feasibility projection from `IsFeasibleTargetPair`. -/
theorem IsFeasibleTargetPair.isStrictPrimalDualFeasible
    (h : IsFeasibleTargetPair A b c x s y v0 v) : IsStrictPrimalDualFeasible A b c x s y := h.1
/-- Parabolic target membership projection from `IsFeasibleTargetPair`. -/
theorem IsFeasibleTargetPair.isParabolicTarget
    (h : IsFeasibleTargetPair A b c x s y v0 v) : IsParabolicTarget v0 v := h.2.1
/-- Coordinatewise hyperbolic inequality `v i ^ 2 < x i * s i` from `IsFeasibleTargetPair`. -/
theorem IsFeasibleTargetPair.sq_lt_mul
    (h : IsFeasibleTargetPair A b c x s y v0 v) (i : n) : v i ^ 2 < x i * s i := h.2.2.1 i
/-- Upper duality-gap bound `s ⬝ᵥ x < v0` from `IsFeasibleTargetPair`. -/
theorem IsFeasibleTargetPair.dotProduct_lt
    (h : IsFeasibleTargetPair A b c x s y v0 v) : s ⬝ᵥ x < v0 := h.2.2.2

end FeasibleTargetPairProj

/-- Self-concordant barrier `F(x, s, v0, v) = -∑ i, log (x i * s i - v i ^ 2) - log (v0 - s ⬝ᵥ x)`
for the parabolic target feasible region. -/
noncomputable def barrierF (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : ℝ :=
  -∑ i, Real.log (x i * s i - v i ^ 2) - Real.log (v0 - s ⬝ᵥ x)
theorem barrierF_def (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    barrierF x s v0 v = -∑ i, Real.log (x i * s i - v i ^ 2) - Real.log (v0 - s ⬝ᵥ x) := rfl

/-- Closed-form minimum barrier value `φ(v0, v) = -(n + 1) * log (targetRho v0 v)`. -/
noncomputable def barrierOptPhi (v0 : ℝ) (v : n → ℝ) : ℝ :=
  -((Fintype.card n : ℝ) + 1) * Real.log (targetRho v0 v)
theorem barrierOptPhi_def (v0 : ℝ) (v : n → ℝ) :
    barrierOptPhi v0 v = -((Fintype.card n : ℝ) + 1) * Real.log (targetRho v0 v) := rfl

/-- Functional proximity measure `Ψ(x, s, v0, v) = barrierF x s v0 v - barrierOptPhi v0 v`. -/
noncomputable def funcProxPsi (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : ℝ :=
  barrierF x s v0 v - barrierOptPhi v0 v
theorem funcProxPsi_def (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    funcProxPsi x s v0 v = barrierF x s v0 v - barrierOptPhi v0 v := rfl

/-- Augmented `(n + 1)`-dimensional residual vector `r(z)` indexed by `Option n`, with
`none ↦ v0 - s ⬝ᵥ x` and `some i ↦ x i * s i - v i ^ 2`. -/
def residualVec (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : Option n → ℝ
  | none => v0 - s ⬝ᵥ x
  | some i => x i * s i - v i ^ 2
theorem residualVec_def (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    residualVec x s v0 v = fun | none => v0 - s ⬝ᵥ x | some i => x i * s i - v i ^ 2 := rfl
@[simp, grind =] theorem residualVec_none (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    residualVec x s v0 v none = v0 - s ⬝ᵥ x := rfl
@[simp, grind =] theorem residualVec_some (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) (i : n) :
    residualVec x s v0 v (some i) = x i * s i - v i ^ 2 := rfl

/-- All coordinates of `residualVec` are strictly positive for a feasible target pair. -/
theorem IsFeasibleTargetPair.residualVec_pos [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ}
    {c x s : n → ℝ} {y : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    (h : IsFeasibleTargetPair A b c x s y v0 v) (i : Option n) : 0 < residualVec x s v0 v i := by
  cases i with
  | none => exact sub_pos.mpr h.dotProduct_lt
  | some j => exact sub_pos.mpr (h.sq_lt_mul j)

/-- Sum of all `(n + 1)` residual coordinates equals `(n + 1) * targetRho v0 v`. -/
theorem sum_residualVec (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    ∑ i : Option n, residualVec x s v0 v i = ((Fintype.card n : ℝ) + 1) * targetRho v0 v := by
  have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  rw [Fintype.sum_option, residualVec_none, targetRho_def, mul_div_cancel₀ _ hden]
  simp only [residualVec_some, Finset.sum_sub_distrib, dotProduct]
  rw [show ∑ i : n, x i * s i = ∑ i : n, s i * x i from
      Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (s i),
    show ∑ i : n, v i ^ 2 = ∑ i : n, v i * v i from Finset.sum_congr rfl fun i _ ↦ sq (v i)]
  ring

/-- Positivity of all coordinates of `residualVec` implies `0 < targetRho v0 v`. -/
theorem targetRho_pos_of_residualVec_pos {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) : 0 < targetRho v0 v := by
  have hsum : 0 < ∑ i : Option n, residualVec x s v0 v i :=
    Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  rw [sum_residualVec] at hsum; exact pos_of_mul_pos_right hsum (by positivity)

/-- Representation of `funcProxPsi` as `-∑ i : Option n, log (r i / ρ)` whenever all residuals are
strictly positive. -/
theorem funcProxPsi_eq_neg_sum_log {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) :
    funcProxPsi x s v0 v =
      -∑ i : Option n, Real.log (residualVec x s v0 v i / targetRho v0 v) := by
  have hρ : 0 < targetRho v0 v := targetRho_pos_of_residualVec_pos hr
  have hlog : ∑ i : Option n, Real.log (residualVec x s v0 v i / targetRho v0 v) =
      (∑ i : Option n, Real.log (residualVec x s v0 v i)) -
        ((Fintype.card n : ℝ) + 1) * Real.log (targetRho v0 v) := by
    calc ∑ i : Option n, Real.log (residualVec x s v0 v i / targetRho v0 v)
        = ∑ i : Option n, (Real.log (residualVec x s v0 v i) - Real.log (targetRho v0 v)) :=
          Finset.sum_congr rfl fun i _ ↦ Real.log_div (hr i).ne' hρ.ne'
      _ = (∑ i : Option n, Real.log (residualVec x s v0 v i)) -
            ((Fintype.card n : ℝ) + 1) * Real.log (targetRho v0 v) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_option, Nat.cast_add, Nat.cast_one]
  rw [hlog, Fintype.sum_option, residualVec_none, funcProxPsi_def, barrierF_def, barrierOptPhi_def]
  simp only [residualVec_some]; ring

private lemma funcProxPsi_eq_sum_sub_log {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) :
    funcProxPsi x s v0 v =
      ∑ i : Option n, (residualVec x s v0 v i / targetRho v0 v - 1 -
        Real.log (residualVec x s v0 v i / targetRho v0 v)) := by
  have hρ : 0 < targetRho v0 v := targetRho_pos_of_residualVec_pos hr
  have hzero : ∑ i : Option n, (residualVec x s v0 v i / targetRho v0 v - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_residualVec,
      mul_div_cancel_right₀ _ hρ.ne', Finset.sum_const, Finset.card_univ, Fintype.card_option,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, sub_self]
  rw [funcProxPsi_eq_neg_sum_log hr, Finset.sum_sub_distrib, hzero, zero_sub]

/-- Nonnegativity of the functional proximity measure `Ψ(z) ≥ 0` on the interior of the feasible
target set. -/
theorem funcProxPsi_nonneg {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) : 0 ≤ funcProxPsi x s v0 v := by
  have hρ : 0 < targetRho v0 v := targetRho_pos_of_residualVec_pos hr
  rw [funcProxPsi_eq_sum_sub_log hr]
  exact Finset.sum_nonneg fun i _ ↦
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos (hr i) hρ))

/-- The functional proximity measure `Ψ(z)` vanishes if and only if every residual coordinate
equals `targetRho v0 v`. -/
theorem funcProxPsi_eq_zero_iff {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) :
    funcProxPsi x s v0 v = 0 ↔ ∀ i : Option n, residualVec x s v0 v i = targetRho v0 v := by
  have hρ : 0 < targetRho v0 v := targetRho_pos_of_residualVec_pos hr
  rw [funcProxPsi_eq_sum_sub_log hr, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos (hr i) hρ))]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i, div_self hρ.ne']⟩
  have hi := (sub_eq_zero.mp (h i (Finset.mem_univ i))).symm
  have hdiv : residualVec x s v0 v i / targetRho v0 v = 1 := by
    by_contra hne; linarith [Real.log_lt_sub_one_of_pos (div_pos (hr i) hρ) hne]
  exact (div_eq_one_iff_eq hρ.ne').mp hdiv

end BarrierAndProximity

section Initialization

variable {m n : Type*} [Fintype n] [Nonempty n]

/-- Minimal complementarity product `σ(x, s) = min_i (x i * s i)` used for canonical parabolic
target initialization. -/
def initSigma (x s : n → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i * s i)
theorem initSigma_def (x s : n → ℝ) :
    initSigma x s = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i * s i) := rfl
/-- `initSigma x s` lower-bounds every complementarity product `x i * s i`. -/
theorem initSigma_le (x s : n → ℝ) (i : n) : initSigma x s ≤ x i * s i :=
  Finset.inf'_le (fun j ↦ x j * s j) (Finset.mem_univ i)
/-- `initSigma x s` is strictly positive whenever `x` and `s` are coordinatewise positive. -/
theorem initSigma_pos {x s : n → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) :
    0 < initSigma x s := by
  rw [initSigma_def, Finset.lt_inf'_iff]; exact fun i _ ↦ mul_pos (hx i) (hs i)

/-- Initial scalar target `v0_*(x, s) = s ⬝ᵥ x + initSigma x s`. -/
def initV0 (x s : n → ℝ) : ℝ := s ⬝ᵥ x + initSigma x s
theorem initV0_def (x s : n → ℝ) : initV0 x s = s ⬝ᵥ x + initSigma x s := rfl

/-- Initial target vector `v_*(x, s) i = √(x i * s i - initSigma x s)`. -/
noncomputable def initV (x s : n → ℝ) : n → ℝ := fun i ↦ Real.sqrt (x i * s i - initSigma x s)
theorem initV_def (x s : n → ℝ) :
    initV x s = fun i ↦ Real.sqrt (x i * s i - initSigma x s) := rfl
@[simp, grind =] theorem initV_apply (x s : n → ℝ) (i : n) :
    initV x s i = Real.sqrt (x i * s i - initSigma x s) := rfl

private lemma initV_sq (x s : n → ℝ) (i : n) : initV x s i ^ 2 = x i * s i - initSigma x s :=
  Real.sq_sqrt (sub_nonneg.mpr (initSigma_le x s i))

private lemma initV0_sub_dotProduct_initV (x s : n → ℝ) :
    initV0 x s - initV x s ⬝ᵥ initV x s = ((Fintype.card n : ℝ) + 1) * initSigma x s := by
  have hdot : initV x s ⬝ᵥ initV x s = s ⬝ᵥ x - (Fintype.card n : ℝ) * initSigma x s := by
    calc initV x s ⬝ᵥ initV x s = ∑ i, initV x s i ^ 2 := by simp only [dotProduct, sq]
      _ = ∑ i, (x i * s i - initSigma x s) := Finset.sum_congr rfl fun i _ ↦ initV_sq x s i
      _ = s ⬝ᵥ x - (Fintype.card n : ℝ) * initSigma x s := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (s i)
  rw [initV0_def, hdot]; ring

/-- Every residual coordinate at the canonical initial target `(initV0 x s, initV x s)` equals
`initSigma x s`. -/
theorem residualVec_init (x s : n → ℝ) (i : Option n) :
    residualVec x s (initV0 x s) (initV x s) i = initSigma x s := by
  cases i with
  | none => rw [residualVec_none, initV0_def]; ring
  | some j => rw [residualVec_some, initV_sq]; ring

/-- The scaling parameter `targetRho` at the canonical initial target equals `initSigma x s`. -/
theorem targetRho_init (x s : n → ℝ) : targetRho (initV0 x s) (initV x s) = initSigma x s := by
  have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  rw [targetRho_def, initV0_sub_dotProduct_initV, mul_div_cancel_left₀ _ hden]

/-- Any strictly primal–dual feasible point `(x, s, y)` paired with its canonical initial target
`(initV0 x s, initV x s)` forms a feasible target pair. -/
theorem isFeasibleTargetPair_init [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {c x s : n → ℝ}
    {y : m → ℝ} (h : IsStrictPrimalDualFeasible A b c x s y) :
    IsFeasibleTargetPair A b c x s y (initV0 x s) (initV x s) := by
  have hσ : 0 < initSigma x s := initSigma_pos h.x_pos h.s_pos
  refine ⟨h, ?_, fun i ↦ ?_, ?_⟩
  · rw [isParabolicTarget_iff, ← sub_pos, initV0_sub_dotProduct_initV]; positivity
  · rw [initV_sq]; linarith
  · rw [initV0_def]; linarith

/-- The functional proximity measure `funcProxPsi` vanishes at the canonical initial target. -/
theorem funcProxPsi_init {x s : n → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) :
    funcProxPsi x s (initV0 x s) (initV x s) = 0 := by
  have hr : ∀ i : Option n, 0 < residualVec x s (initV0 x s) (initV x s) i := fun i ↦ by
    rw [residualVec_init]; exact initSigma_pos hx hs
  rw [funcProxPsi_eq_zero_iff hr]; intro i; rw [residualVec_init, targetRho_init]

/-- Closed-form initial potential `targetMuStar (initV0 x s) (initV x s) =
(s ⬝ᵥ x + σ) ^ 2 / ((n + 1) * σ)`. -/
theorem targetMuStar_init (x s : n → ℝ) :
    targetMuStar (initV0 x s) (initV x s) =
      (s ⬝ᵥ x + initSigma x s) ^ 2 / (((Fintype.card n : ℝ) + 1) * initSigma x s) := by
  rw [targetMuStar_def, initV0_sub_dotProduct_initV, initV0_def]

end Initialization

/-! ### 3. Proximity Measures and Greedy Target Decay -/

section ProximityMeasures

variable {n : Type*} [Fintype n]

/-- Proximity measure `χ₀(z) = √(∑ i : Option n, (r i - ρ) ^ 2 / ρ ^ 2)`. -/
noncomputable def chiZero (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Option n, (residualVec x s v0 v i - targetRho v0 v) ^ 2 / targetRho v0 v ^ 2)
theorem chiZero_def (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    chiZero x s v0 v = Real.sqrt (∑ i : Option n,
      (residualVec x s v0 v i - targetRho v0 v) ^ 2 / targetRho v0 v ^ 2) := rfl
/-- `chiZero` is always nonnegative. -/
theorem chiZero_nonneg (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : 0 ≤ chiZero x s v0 v :=
  Real.sqrt_nonneg _
/-- For `0 < targetRho v0 v`, `chiZero` equals `‖r(z) - ρ e‖₂ / ρ`. -/
theorem chiZero_eq_vecNorm_div {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ} (hρ : 0 < targetRho v0 v) :
    chiZero x s v0 v =
      InteriorPoint.vecNorm (fun i ↦ residualVec x s v0 v i - targetRho v0 v) /
        targetRho v0 v := by
  rw [chiZero_def, ← Finset.sum_div, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_sq hρ.le, ← vecNorm_sq_eq_sum_sq, Real.sqrt_sq (InteriorPoint.vecNorm_nonneg _)]

/-- Proximity measure `χ₁(z) = √(∑ i : Option n, (r i - ρ) ^ 2 / (r i * ρ))`. -/
noncomputable def chiOne (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Option n,
    (residualVec x s v0 v i - targetRho v0 v) ^ 2 / (residualVec x s v0 v i * targetRho v0 v))
theorem chiOne_def (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    chiOne x s v0 v = Real.sqrt (∑ i : Option n,
      (residualVec x s v0 v i - targetRho v0 v) ^ 2 /
        (residualVec x s v0 v i * targetRho v0 v)) := rfl
/-- `chiOne` is always nonnegative. -/
theorem chiOne_nonneg (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : 0 ≤ chiOne x s v0 v :=
  Real.sqrt_nonneg _

/-- Proximity measure `χ₂(z) = √(∑ i : Option n, (r i - ρ) ^ 2 / r i ^ 2)`. -/
noncomputable def chiTwo (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Option n,
    (residualVec x s v0 v i - targetRho v0 v) ^ 2 / residualVec x s v0 v i ^ 2)
theorem chiTwo_def (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    chiTwo x s v0 v = Real.sqrt (∑ i : Option n,
      (residualVec x s v0 v i - targetRho v0 v) ^ 2 / residualVec x s v0 v i ^ 2) := rfl
/-- `chiTwo` is always nonnegative. -/
theorem chiTwo_nonneg (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : 0 ≤ chiTwo x s v0 v :=
  Real.sqrt_nonneg _

/-- Ratio proximity measure `δ(z) = χ₁(z) ^ 2 / χ₂(z)` (evaluating to `0` when `χ₂(z) = 0`). -/
noncomputable def proxDelta (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : ℝ :=
  chiOne x s v0 v ^ 2 / chiTwo x s v0 v
theorem proxDelta_def (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    proxDelta x s v0 v = chiOne x s v0 v ^ 2 / chiTwo x s v0 v := rfl
/-- `proxDelta` is always nonnegative. -/
theorem proxDelta_nonneg (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : 0 ≤ proxDelta x s v0 v :=
  div_nonneg (sq_nonneg _) (chiTwo_nonneg x s v0 v)

@[simp, grind =] theorem chiZero_init [Nonempty n] (x s : n → ℝ) :
    chiZero x s (initV0 x s) (initV x s) = 0 := by
  simp [chiZero_def, residualVec_init, targetRho_init]
@[simp, grind =] theorem chiOne_init [Nonempty n] (x s : n → ℝ) :
    chiOne x s (initV0 x s) (initV x s) = 0 := by
  simp [chiOne_def, residualVec_init, targetRho_init]
@[simp, grind =] theorem chiTwo_init [Nonempty n] (x s : n → ℝ) :
    chiTwo x s (initV0 x s) (initV x s) = 0 := by
  simp [chiTwo_def, residualVec_init, targetRho_init]
@[simp, grind =] theorem proxDelta_init [Nonempty n] (x s : n → ℝ) :
    proxDelta x s (initV0 x s) (initV x s) = 0 := by simp [proxDelta_def]

private lemma proxDelta_bounds_aux {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ} {β : ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : proxDelta x s v0 v ≤ β) :
    (∀ i : Option n, (1 - β) * targetRho v0 v ≤ residualVec x s v0 v i ∧
        residualVec x s v0 v i ≤ targetRho v0 v / (1 - β)) ∧
      chiOne x s v0 v ≤ β / Real.sqrt (1 - β) ∧ chiZero x s v0 v ≤ β / (1 - β) := by
  set r : Option n → ℝ := residualVec x s v0 v
  set ρ : ℝ := targetRho v0 v
  have hρ : 0 < ρ := targetRho_pos_of_residualVec_pos hr
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsum2_nn : 0 ≤ ∑ i : Option n, (r i - ρ) ^ 2 / r i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum1_nn : 0 ≤ ∑ i : Option n, (r i - ρ) ^ 2 / (r i * ρ) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hr i) hρ).le
  have hsum0_nn : 0 ≤ ∑ i : Option n, (r i - ρ) ^ 2 / ρ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases eq_or_lt_of_le (chiTwo_nonneg x s v0 v) with hc2_zero | hc2_pos
  · have hsum2_zero : ∑ i : Option n, (r i - ρ) ^ 2 / r i ^ 2 = 0 := by
      have hsq : chiTwo x s v0 v ^ 2 = 0 := by rw [← hc2_zero]; norm_num
      rwa [chiTwo_def, Real.sq_sqrt hsum2_nn] at hsq
    have hreq : ∀ i : Option n, r i = ρ := fun i ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        div_nonneg (sq_nonneg (r j - ρ)) (sq_nonneg (r j))).mp hsum2_zero i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((div_eq_zero_iff.mp hterm).resolve_right (pow_ne_zero 2 (hr i).ne')))
    have hc1_zero : chiOne x s v0 v = 0 := by rw [chiOne_def]; simp [r, ρ, hreq]
    have hc0_zero : chiZero x s v0 v = 0 := by rw [chiZero_def]; simp [r, ρ, hreq]
    refine ⟨fun i ↦ ⟨by rw [hreq i]; nlinarith, by rw [hreq i, le_div_iff₀ h1β]; nlinarith⟩,
      by rw [hc1_zero]; positivity, by rw [hc0_zero]; positivity⟩
  · set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Option n ↦ r i / ρ)
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Option n ↦ r i / ρ)
    have hm_eq : m = r j₀ / ρ := hj₀
    have hm_le : ∀ i : Option n, m ≤ r i / ρ := fun i ↦
      Finset.inf'_le (fun j ↦ r j / ρ) (Finset.mem_univ i)
    have hm_pos : 0 < m := by rw [hm_eq]; exact div_pos (hr j₀) hρ
    have hm_chi2_sq : m * chiTwo x s v0 v ^ 2 ≤ chiOne x s v0 v ^ 2 := by
      rw [chiTwo_def, chiOne_def, Real.sq_sqrt hsum2_nn, Real.sq_sqrt hsum1_nn, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_right (hm_le i)
        (div_nonneg (sq_nonneg (r i - ρ)) (sq_nonneg (r i)))
      have heq : (r i / ρ) * ((r i - ρ) ^ 2 / r i ^ 2) = (r i - ρ) ^ 2 / (r i * ρ) := by
        field_simp [(hr i).ne', hρ.ne']
      exact heq ▸ hmul
    have hm_chi2 : m * chiTwo x s v0 v ≤ β := le_trans (by
      rw [proxDelta_def, le_div_iff₀ hc2_pos]; simpa only [sq, mul_assoc] using hm_chi2_sq) hδ
    have hterm_j0 : |m - 1| / m ≤ chiTwo x s v0 v := by
      have hsingle : (r j₀ - ρ) ^ 2 / r j₀ ^ 2 ≤ chiTwo x s v0 v ^ 2 := by
        rw [chiTwo_def, Real.sq_sqrt hsum2_nn]
        exact Finset.single_le_sum (f := fun j : Option n ↦ (r j - ρ) ^ 2 / r j ^ 2)
          (fun j _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j₀)
      have hrew : (|m - 1| / m) ^ 2 = (r j₀ - ρ) ^ 2 / r j₀ ^ 2 := by
        rw [div_pow, sq_abs, hm_eq]; field_simp [hρ.ne', (hr j₀).ne']
      exact le_of_sq_le_sq (hrew.trans_le hsingle) hc2_pos.le
    have h1β_le_m : 1 - β ≤ m := by
      have habs : |m - 1| ≤ m * chiTwo x s v0 v := by
        have := mul_le_mul_of_nonneg_left hterm_j0 hm_pos.le
        rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
      linarith [neg_le_abs (m - 1)]
    have hc2_le : chiTwo x s v0 v ≤ β / (1 - β) := by
      rw [le_div_iff₀ h1β, mul_comm]
      exact (mul_le_mul_of_nonneg_right h1β_le_m hc2_pos.le).trans hm_chi2
    have hc1_sq : chiOne x s v0 v ^ 2 ≤ β ^ 2 / (1 - β) := by
      rw [show chiOne x s v0 v ^ 2 = proxDelta x s v0 v * chiTwo x s v0 v by
        rw [proxDelta_def, div_mul_cancel₀ _ hc2_pos.ne']]
      calc proxDelta x s v0 v * chiTwo x s v0 v ≤ β * (β / (1 - β)) :=
            mul_le_mul hδ hc2_le hc2_pos.le hβ0
        _ = β ^ 2 / (1 - β) := by ring
    have hc1_le : chiOne x s v0 v ≤ β / Real.sqrt (1 - β) :=
      le_of_sq_le_sq (by rw [div_pow, Real.sq_sqrt h1β.le]; exact hc1_sq)
        (div_nonneg hβ0 (Real.sqrt_nonneg _))
    have hres_bounds : ∀ i : Option n, (1 - β) * ρ ≤ r i ∧ r i ≤ ρ / (1 - β) := fun i ↦ by
      set t : ℝ := r i / ρ
      have ht_pos : 0 < t := div_pos (hr i) hρ
      have hlow : 1 - β ≤ t := h1β_le_m.trans (hm_le i)
      have hsingle : (t - 1) ^ 2 / t ≤ β ^ 2 / (1 - β) := by
        have h1 : (r i - ρ) ^ 2 / (r i * ρ) ≤ chiOne x s v0 v ^ 2 := by
          rw [chiOne_def, Real.sq_sqrt hsum1_nn]
          exact Finset.single_le_sum (f := fun j : Option n ↦ (r j - ρ) ^ 2 / (r j * ρ))
            (fun j _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hr j) hρ).le) (Finset.mem_univ i)
        have hrew : (t - 1) ^ 2 / t = (r i - ρ) ^ 2 / (r i * ρ) := by
          dsimp only [t]; field_simp [hρ.ne', (hr i).ne']
        exact (hrew.trans_le h1).trans hc1_sq
      have hquad : (t - (1 - β)) * ((1 - β) * t - 1) ≤ 0 := by
        have := (div_le_div_iff₀ ht_pos h1β).mp hsingle; linarith
      have hhigh : t ≤ 1 / (1 - β) := by
        rcases eq_or_lt_of_le hlow with heq | hlt
        · rw [← heq, le_div_iff₀ h1β]; nlinarith
        · rw [le_div_iff₀ h1β]; linarith [nonpos_of_mul_nonpos_right hquad (sub_pos.mpr hlt)]
      refine ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right hlow hρ.le; rwa [div_mul_cancel₀ _ hρ.ne'] at this
      · have := mul_le_mul_of_nonneg_right hhigh hρ.le
        rw [div_mul_cancel₀ _ hρ.ne'] at this; simpa only [one_div_mul_eq_div] using this
    have hc0_le : chiZero x s v0 v ≤ β / (1 - β) := by
      have hc0_sq : chiZero x s v0 v ^ 2 ≤ (β / (1 - β)) ^ 2 := by
        rw [chiZero_def, Real.sq_sqrt hsum0_nn]
        calc ∑ i : Option n, (r i - ρ) ^ 2 / ρ ^ 2
            = ∑ i : Option n, (r i / ρ) * ((r i - ρ) ^ 2 / (r i * ρ)) :=
              Finset.sum_congr rfl fun i _ ↦ by field_simp [(hr i).ne', hρ.ne']
          _ ≤ ∑ i : Option n, (1 / (1 - β)) * ((r i - ρ) ^ 2 / (r i * ρ)) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
                (div_nonneg (sq_nonneg _) (mul_pos (hr i) hρ).le)
              rw [div_le_div_iff₀ hρ h1β]; linarith [(le_div_iff₀ h1β).mp (hres_bounds i).2]
          _ = (1 / (1 - β)) * chiOne x s v0 v ^ 2 := by
              rw [← Finset.mul_sum, chiOne_def, Real.sq_sqrt hsum1_nn]
          _ ≤ (1 / (1 - β)) * (β ^ 2 / (1 - β)) :=
              mul_le_mul_of_nonneg_left hc1_sq (by positivity)
          _ = (β / (1 - β)) ^ 2 := by ring
      exact le_of_sq_le_sq hc0_sq (div_nonneg hβ0 h1β.le)
    exact ⟨hres_bounds, hc1_le, hc0_le⟩

/-- Lower residual bound from proximity: `(1 - β) * targetRho v0 v ≤ residualVec x s v0 v i`
whenever `proxDelta x s v0 v ≤ β < 1` and `0 ≤ β`. -/
theorem residualVec_ge_of_proxDelta_le {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ} {β : ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : proxDelta x s v0 v ≤ β) (i : Option n) :
    (1 - β) * targetRho v0 v ≤ residualVec x s v0 v i :=
  ((proxDelta_bounds_aux hr hβ0 hβ1 hδ).1 i).1

/-- Upper residual bound from proximity: `residualVec x s v0 v i ≤ targetRho v0 v / (1 - β)`
whenever `proxDelta x s v0 v ≤ β < 1` and `0 ≤ β`. -/
theorem residualVec_le_of_proxDelta_le {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ} {β : ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : proxDelta x s v0 v ≤ β) (i : Option n) :
    residualVec x s v0 v i ≤ targetRho v0 v / (1 - β) :=
  ((proxDelta_bounds_aux hr hβ0 hβ1 hδ).1 i).2

/-- Lower complementarity product bound from proximity:
`(1 - β) * (v i ^ 2 + targetRho v0 v) ≤ x i * s i`. -/
theorem xs_ge_of_proxDelta_le {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ} {β : ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : proxDelta x s v0 v ≤ β) (i : n) :
    (1 - β) * (v i ^ 2 + targetRho v0 v) ≤ x i * s i := by
  have hge := residualVec_ge_of_proxDelta_le hr hβ0 hβ1 hδ (some i)
  rw [residualVec_some] at hge; nlinarith [sq_nonneg (v i)]

/-- Upper complementarity product bound from proximity:
`x i * s i ≤ (v i ^ 2 + targetRho v0 v) / (1 - β)`. -/
theorem xs_le_of_proxDelta_le {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ} {β : ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : proxDelta x s v0 v ≤ β) (i : n) :
    x i * s i ≤ (v i ^ 2 + targetRho v0 v) / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hle := residualVec_le_of_proxDelta_le hr hβ0 hβ1 hδ (some i)
  rw [residualVec_some, le_div_iff₀ h1β] at hle; rw [le_div_iff₀ h1β]; nlinarith [sq_nonneg (v i)]

/-- Upper bound `χ₁(z) ≤ β / √(1 - β)` whenever `proxDelta z ≤ β < 1` and `0 ≤ β`. -/
theorem chiOne_le_of_proxDelta_le {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ} {β : ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : proxDelta x s v0 v ≤ β) :
    chiOne x s v0 v ≤ β / Real.sqrt (1 - β) := (proxDelta_bounds_aux hr hβ0 hβ1 hδ).2.1

/-- Upper bound `χ₀(z) ≤ β / (1 - β)` whenever `proxDelta z ≤ β < 1` and `0 ≤ β`. -/
theorem chiZero_le_of_proxDelta_le {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ} {β : ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : proxDelta x s v0 v ≤ β) :
    chiZero x s v0 v ≤ β / (1 - β) := (proxDelta_bounds_aux hr hβ0 hβ1 hδ).2.2

/-- Exact greedy target update formula for `targetRho`:
`ρ((1 - α) w) = (1 - α) ρ(w) + α (1 - α) / (n + 1) * (v ⬝ᵥ v)`. -/
theorem targetRho_greedy_eq (v0 : ℝ) (v : n → ℝ) (α : ℝ) :
    targetRho ((1 - α) * v0) ((1 - α) • v) =
      (1 - α) * targetRho v0 v + α * (1 - α) / ((Fintype.card n : ℝ) + 1) * (v ⬝ᵥ v) := by
  have hdot : ((1 - α) • v) ⬝ᵥ ((1 - α) • v) = (1 - α) ^ 2 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [targetRho_def, targetRho_def, hdot]; ring

/-- Greedy target scaling lower bound: `(1 - α) * targetRho v0 v ≤ targetRho ((1 - α) * v0)
((1 - α) • v)` for `0 ≤ α ≤ 1`. -/
theorem targetRho_greedy_ge (v0 : ℝ) (v : n → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) * targetRho v0 v ≤ targetRho ((1 - α) * v0) ((1 - α) • v) := by
  rw [targetRho_greedy_eq]
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  linarith [show 0 ≤ α * (1 - α) / ((Fintype.card n : ℝ) + 1) * (v ⬝ᵥ v) by positivity]

/-- Geometric decay of `targetMuStar` under a greedy step `w ↦ (1 - α) w`: if `0 ≤ γ`, `0 ≤ α < 1`,
`IsParabolicTarget v0 v`, and `γ * (v0 - v ⬝ᵥ v) ≤ α * v0`, then
`targetMuStar ((1 - α) * v0) ((1 - α) • v) ≤ targetMuStar v0 v / (1 + γ)`. -/
theorem targetMuStar_greedy_decay {v0 : ℝ} {v : n → ℝ} {α γ : ℝ}
    (hγ : 0 ≤ γ) (hα0 : 0 ≤ α) (hα1 : α < 1) (ht : IsParabolicTarget v0 v)
    (hstep : γ * (v0 - v ⬝ᵥ v) ≤ α * v0) :
    targetMuStar ((1 - α) * v0) ((1 - α) • v) ≤ targetMuStar v0 v / (1 + γ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1γ : 0 < 1 + γ := by linarith
  have hsub : 0 < v0 - v ⬝ᵥ v := sub_pos.mpr ht
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hdot : ((1 - α) • v) ⬝ᵥ ((1 - α) • v) = (1 - α) ^ 2 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hden_pos : 0 < v0 - (1 - α) * (v ⬝ᵥ v) := by nlinarith
  have hlhs : targetMuStar ((1 - α) * v0) ((1 - α) • v) =
      (1 - α) * v0 ^ 2 / (v0 - (1 - α) * (v ⬝ᵥ v)) := by
    rw [targetMuStar_def, hdot,
      show (1 - α) * v0 - (1 - α) ^ 2 * (v ⬝ᵥ v) = (1 - α) * (v0 - (1 - α) * (v ⬝ᵥ v)) by ring,
      mul_pow]
    field_simp [h1α.ne', hden_pos.ne']
  rw [hlhs, targetMuStar_def, div_div, div_le_div_iff₀ hden_pos (mul_pos hsub h1γ)]
  have hkey : (1 - α) * ((v0 - v ⬝ᵥ v) * (1 + γ)) ≤ v0 - (1 - α) * (v ⬝ᵥ v) := by
    have hdiff : v0 - (1 - α) * (v ⬝ᵥ v) - (1 - α) * ((v0 - v ⬝ᵥ v) * (1 + γ)) =
        (α * v0 - γ * (v0 - v ⬝ᵥ v)) + α * γ * (v0 - v ⬝ᵥ v) := by ring
    linarith [sub_nonneg.mpr hstep, show 0 ≤ α * γ * (v0 - v ⬝ᵥ v) by positivity]
  nlinarith [sq_nonneg v0]

/-- Corollary of `targetMuStar_greedy_decay` stated in terms of `targetAlphaBar v0 v`: when `v ≠ 0`
and `γ * (targetAlphaBar v0 v - 1) / targetAlphaBar v0 v ≤ α`, the potential `targetMuStar` decays
by at least `1 / (1 + γ)`. -/
theorem targetMuStar_greedy_decay_of_targetAlphaBar {v0 : ℝ} {v : n → ℝ} {α γ : ℝ}
    (hγ : 0 ≤ γ) (hα0 : 0 ≤ α) (hα1 : α < 1) (ht : IsParabolicTarget v0 v) (hv : v ≠ 0)
    (hstep : γ * (targetAlphaBar v0 v - 1) / targetAlphaBar v0 v ≤ α) :
    targetMuStar ((1 - α) * v0) ((1 - α) • v) ≤ targetMuStar v0 v / (1 + γ) := by
  have hv0 : 0 < v0 := pos_of_isParabolicTarget ht
  have hvv : 0 < v ⬝ᵥ v := by
    rw [← InteriorPoint.vecNorm_sq]; exact sq_pos_of_pos (InteriorPoint.vecNorm_pos_iff.mpr hv)
  have hratio : γ * (targetAlphaBar v0 v - 1) / targetAlphaBar v0 v = γ * (v0 - v ⬝ᵥ v) / v0 := by
    rw [targetAlphaBar_def]; field_simp [hv0.ne', hvv.ne']
  rw [hratio, div_le_iff₀ hv0] at hstep
  exact targetMuStar_greedy_decay hγ hα0 hα1 ht hstep

/-- Corollary of `targetMuStar` scaling monotonicity: whenever `0 ≤ γ`, `0 ≤ α < 1`,
`IsParabolicTarget v0 v`, and `1 - α ≤ 1 / (1 + γ)`, the potential `targetMuStar` decays by at
least `1 / (1 + γ)`. -/
theorem targetMuStar_greedy_decay_of_one_sub_le {v0 : ℝ} {v : n → ℝ} {α γ : ℝ}
    (hγ : 0 ≤ γ) (hα0 : 0 ≤ α) (hα1 : α < 1) (ht : IsParabolicTarget v0 v)
    (hstep : 1 - α ≤ 1 / (1 + γ)) :
    targetMuStar ((1 - α) * v0) ((1 - α) • v) ≤ targetMuStar v0 v / (1 + γ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1γ : 0 < 1 + γ := by linarith
  have hsub : 0 < v0 - v ⬝ᵥ v := sub_pos.mpr ht
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hdot : ((1 - α) • v) ⬝ᵥ ((1 - α) • v) = (1 - α) ^ 2 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hden_pos : 0 < v0 - (1 - α) * (v ⬝ᵥ v) := by nlinarith
  have hlhs : targetMuStar ((1 - α) * v0) ((1 - α) • v) =
      (1 - α) * v0 ^ 2 / (v0 - (1 - α) * (v ⬝ᵥ v)) := by
    rw [targetMuStar_def, hdot,
      show (1 - α) * v0 - (1 - α) ^ 2 * (v ⬝ᵥ v) = (1 - α) * (v0 - (1 - α) * (v ⬝ᵥ v)) by ring,
      mul_pow]
    field_simp [h1α.ne', hden_pos.ne']
  rw [hlhs, targetMuStar_def, div_div, div_le_div_iff₀ hden_pos (mul_pos hsub h1γ)]
  have h1αγ : (1 - α) * (1 + γ) ≤ 1 := (le_div_iff₀ h1γ).mp hstep
  have hkey : (1 - α) * ((v0 - v ⬝ᵥ v) * (1 + γ)) ≤ v0 - (1 - α) * (v ⬝ᵥ v) := by
    calc (1 - α) * ((v0 - v ⬝ᵥ v) * (1 + γ))
        = ((1 - α) * (1 + γ)) * (v0 - v ⬝ᵥ v) := by ring
      _ ≤ 1 * (v0 - v ⬝ᵥ v) := mul_le_mul_of_nonneg_right h1αγ hsub.le
      _ ≤ v0 - (1 - α) * (v ⬝ᵥ v) := by nlinarith
  nlinarith [sq_nonneg v0]

end ProximityMeasures

/-! ### 4. Universal Tangent Direction and Logarithmic Step Lower Bound -/

section UniversalTangentDirection

variable {m n : Type*}

section UTDSystem

variable [Fintype m] [Fintype n]

/-- Universal Tangent Direction (UTD) `(dx, ds, dy)` associated with point `(x, s)` and right-hand
side `d`: `x i * ds i + s i * dx i = d i`, `A *ᵥ dx = 0`, and `ds + Aᵀ *ᵥ dy = 0`. -/
def IsUTD (A : Matrix m n ℝ) (x s d dx ds : n → ℝ) (dy : m → ℝ) : Prop :=
  (∀ i, x i * ds i + s i * dx i = d i) ∧ A *ᵥ dx = 0 ∧ ds + Aᵀ *ᵥ dy = 0

theorem isUTD_def (A : Matrix m n ℝ) (x s d dx ds : n → ℝ) (dy : m → ℝ) :
    IsUTD A x s d dx ds dy =
      ((∀ i, x i * ds i + s i * dx i = d i) ∧ A *ᵥ dx = 0 ∧ ds + Aᵀ *ᵥ dy = 0) := rfl

variable {A : Matrix m n ℝ} {x s d dx ds : n → ℝ} {dy : m → ℝ}

@[simp, grind =] theorem isUTD_iff :
    IsUTD A x s d dx ds dy ↔
      (∀ i, x i * ds i + s i * dx i = d i) ∧ A *ᵥ dx = 0 ∧ ds + Aᵀ *ᵥ dy = 0 := Iff.rfl
/-- Complementarity linearization equation `x i * ds i + s i * dx i = d i` of a UTD. -/
theorem IsUTD.comp_eq (h : IsUTD A x s d dx ds dy) (i : n) : x i * ds i + s i * dx i = d i := h.1 i
/-- Primal nullspace equation `A *ᵥ dx = 0` of a UTD. -/
theorem IsUTD.primal_eq (h : IsUTD A x s d dx ds dy) : A *ᵥ dx = 0 := h.2.1
/-- Dual subspace equation `ds + Aᵀ *ᵥ dy = 0` of a UTD. -/
theorem IsUTD.dual_eq (h : IsUTD A x s d dx ds dy) : ds + Aᵀ *ᵥ dy = 0 := h.2.2

/-- Equivalence between `IsUTD` and the linear-programming specialization (`Q = 0`, `rP = 0`,
`rD = 0`) of `Optimization.InteriorPoint.IsUnreducedNewtonStep`. -/
theorem isUTD_iff_isUnreducedNewtonStep :
    IsUTD A x s d dx ds dy ↔
      InteriorPoint.IsUnreducedNewtonStep 0 A x s 0 0 d dx dy ds := by
  rw [isUTD_iff, InteriorPoint.isUnreducedNewtonStep_iff]
  simp only [neg_zero, Matrix.zero_mulVec, zero_add, add_comm (Aᵀ *ᵥ dy) ds, funext_iff,
    add_comm (s _ * dx _)]
  tauto

/-- Primal–dual orthogonality of a Universal Tangent Direction: `ds ⬝ᵥ dx = 0`. -/
theorem IsUTD.dotProduct_eq_zero (h : IsUTD A x s d dx ds dy) : ds ⬝ᵥ dx = 0 := by
  have hds : ds = -(Aᵀ *ᵥ dy) := eq_neg_of_add_eq_zero_left h.dual_eq
  calc ds ⬝ᵥ dx = (-(Aᵀ *ᵥ dy)) ⬝ᵥ dx := by rw [hds]
    _ = -((Aᵀ *ᵥ dy) ⬝ᵥ dx) := neg_dotProduct _ _
    _ = -((dy ᵥ* A) ⬝ᵥ dx) := by rw [Matrix.mulVec_transpose]
    _ = -(dy ⬝ᵥ (A *ᵥ dx)) := by rw [Matrix.dotProduct_mulVec]
    _ = 0 := by rw [h.primal_eq, dotProduct_zero, neg_zero]

/-- Existence and uniqueness of the Universal Tangent Direction when `A` has full row rank and
`x`, `s` are coordinatewise strictly positive. -/
theorem existsUnique_isUTD (hA : A.HasFullRowRank) (hxs : ∀ i, 0 < x i ∧ 0 < s i) (d : n → ℝ) :
    ∃! sol : (n → ℝ) × (n → ℝ) × (m → ℝ), IsUTD A x s d sol.1 sol.2.1 sol.2.2 := by
  obtain ⟨⟨dx, dy, ds⟩, hstep, huniq⟩ :=
    InteriorPoint.existsUnique_isUnreducedNewtonStep Matrix.PosSemidef.zero hA hxs 0 0 d
  refine ⟨(dx, ds, dy), isUTD_iff_isUnreducedNewtonStep.mpr hstep, ?_⟩
  rintro ⟨dx', ds', dy'⟩ h'
  have heq := huniq (dx', dy', ds') (isUTD_iff_isUnreducedNewtonStep.mp h')
  simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.1, heq.2.2, heq.2.1⟩

/-- Scaled energy identity for a Universal Tangent Direction:
`∑ i, (s i / x i) * dx i ^ 2 + ∑ i, (x i / s i) * ds i ^ 2 = ∑ i, d i ^ 2 / (x i * s i)`. -/
theorem IsUTD.energy_eq (h : IsUTD A x s d dx ds dy) (hxs : ∀ i, x i ≠ 0 ∧ s i ≠ 0) :
    ∑ i, (s i / x i) * dx i ^ 2 + ∑ i, (x i / s i) * ds i ^ 2 = ∑ i, d i ^ 2 / (x i * s i) := by
  have hterm : ∀ i, d i ^ 2 / (x i * s i) =
      (s i / x i) * dx i ^ 2 + (x i / s i) * ds i ^ 2 + 2 * (ds i * dx i) := fun i ↦ by
    have ⟨hx, hs⟩ := hxs i; rw [← h.comp_eq i]; field_simp [hx, hs]; ring
  calc ∑ i, (s i / x i) * dx i ^ 2 + ∑ i, (x i / s i) * ds i ^ 2
      = ∑ i, (s i / x i) * dx i ^ 2 + ∑ i, (x i / s i) * ds i ^ 2 + 2 * (ds ⬝ᵥ dx) := by
        rw [h.dotProduct_eq_zero, mul_zero, add_zero]
    _ = ∑ i, ((s i / x i) * dx i ^ 2 + (x i / s i) * ds i ^ 2 + 2 * (ds i * dx i)) := by
        rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = ∑ i, d i ^ 2 / (x i * s i) := Finset.sum_congr rfl fun i _ ↦ (hterm i).symm

end UTDSystem

/-- AM–GM bound relating the $\ell_1$ norm of the Hadamard product `dx * ds` to the scaled energy
`∑ i, (s i / x i) * dx i ^ 2 + ∑ i, (x i / s i) * ds i ^ 2`. -/
theorem two_mul_sum_abs_mul_le_energy [Fintype n] {x s dx ds : n → ℝ}
    (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    2 * ∑ i, |dx i * ds i| ≤ ∑ i, (s i / x i) * dx i ^ 2 + ∑ i, (x i / s i) * ds i ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ⟨hx, hs⟩ := hxs i
  have hsq : 0 ≤ (Real.sqrt (s i / x i) * |dx i| - Real.sqrt (x i / s i) * |ds i|) ^ 2 :=
    sq_nonneg _
  have hprod : Real.sqrt (s i / x i) * Real.sqrt (x i / s i) = 1 := by
    rw [← Real.sqrt_mul (div_pos hs hx).le,
      show (s i / x i) * (x i / s i) = 1 by field_simp [hx.ne', hs.ne'], Real.sqrt_one]
  have hcross : 2 * (Real.sqrt (s i / x i) * |dx i|) * (Real.sqrt (x i / s i) * |ds i|) =
      2 * |dx i * ds i| := by
    calc 2 * (Real.sqrt (s i / x i) * |dx i|) * (Real.sqrt (x i / s i) * |ds i|)
        = 2 * (Real.sqrt (s i / x i) * Real.sqrt (x i / s i)) * (|dx i| * |ds i|) := by ring
      _ = 2 * |dx i * ds i| := by rw [hprod, mul_one, abs_mul]
  have ha : (Real.sqrt (s i / x i) * |dx i|) ^ 2 = (s i / x i) * dx i ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_pos hs hx).le, sq_abs]
  have hb : (Real.sqrt (x i / s i) * |ds i|) ^ 2 = (x i / s i) * ds i ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_pos hx hs).le, sq_abs]
  nlinarith

/-- Euclidean Hadamard product bound via the scaled energy:
`2 * vecNorm (fun i ↦ dx i * ds i) ≤ ∑ i, (s i / x i) * dx i ^ 2 + ∑ i, (x i / s i) * ds i ^ 2`. -/
theorem two_mul_vecNorm_mul_le_energy [Fintype n] {x s dx ds : n → ℝ}
    (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    2 * InteriorPoint.vecNorm (fun i ↦ dx i * ds i) ≤
      ∑ i, (s i / x i) * dx i ^ 2 + ∑ i, (x i / s i) * ds i ^ 2 :=
  (mul_le_mul_of_nonneg_left (vecNorm_le_l1Norm (fun i ↦ dx i * ds i)) (by norm_num)).trans
    (two_mul_sum_abs_mul_le_energy hxs)

/-- Lower bound on the normalized Euclidean norm of a zero-sum perturbation `B` whose negative
logarithmic sum attains `Conic.nesterovOmegaStar r`: `r ≤ vecNorm B / ρ`. -/
theorem r_le_vecNorm_div_of_neg_sum_log_eq {ι : Type*} [Fintype ι] {B : ι → ℝ} {ρ r : ℝ}
    (hρ : 0 < ρ) (hr : r < 1) (hsum : ∑ i, B i = 0)
    (heq : -∑ i, Real.log (1 + B i / ρ) = Conic.nesterovOmegaStar r) :
    r ≤ InteriorPoint.vecNorm B / ρ := by
  by_contra hnot
  have hlt : InteriorPoint.vecNorm B / ρ < r := lt_of_not_ge hnot
  have hnn : 0 ≤ InteriorPoint.vecNorm B / ρ := div_nonneg (InteriorPoint.vecNorm_nonneg B) hρ.le
  have hb_sum : ∑ i, B i / ρ = 0 := by rw [← Finset.sum_div, hsum, zero_div]
  have hb_sq_eq : ∑ i, (B i / ρ) ^ 2 = (InteriorPoint.vecNorm B / ρ) ^ 2 := by
    simp only [div_pow, ← Finset.sum_div, vecNorm_sq_eq_sum_sq]
  have hb_sq_lt : ∑ i, (B i / ρ) ^ 2 < 1 := by rw [hb_sq_eq]; nlinarith [hlt.trans hr]
  have hub := Conic.neg_sum_log_one_add_le_nesterovOmegaStar hb_sq_lt hb_sum
  rw [hb_sq_eq, Real.sqrt_sq hnn, heq] at hub
  exact (lt_of_le_of_lt hub (Conic.strictMonoOn_nesterovOmegaStar
    ⟨hnn, hlt.trans hr⟩ ⟨hnn.trans hlt.le, hr⟩ hlt)).false

end UniversalTangentDirection

/-! ### 5. Concrete `Fin 1 × Fin 2` Non-Vacuity Witness -/

section Witness

/-- Concrete non-degenerate `Fin 1 × Fin 2` witness showing that `IsFeasibleTargetPair`,
canonical initialization `(initV0, initV)` with `initV ≠ 0`, `proxDelta = 0`, `funcProxPsi = 0`,
and `IsUTD` with nonzero `(dx, ds, dy)` are jointly inhabited. -/
theorem exists_parabolicTarget_witness_fin1_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c x s d dx ds : Fin 2 → ℝ)
      (y dy : Fin 1 → ℝ),
      A.HasFullRowRank ∧ IsFeasibleTargetPair A b c x s y (initV0 x s) (initV x s) ∧
      initV x s ≠ 0 ∧ proxDelta x s (initV0 x s) (initV x s) = 0 ∧
      funcProxPsi x s (initV0 x s) (initV x s) = 0 ∧
      IsUTD A x s d dx ds dy ∧ dx ≠ 0 ∧ ds ≠ 0 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 3
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 3
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
  let s : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
  let y : Fin 1 → ℝ := fun _ ↦ 1; let d : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 0
  let dx : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else -1
  let ds : Fin 2 → ℝ := fun _ ↦ 1; let dy : Fin 1 → ℝ := fun _ ↦ -1
  have hA : A.HasFullRowRank := Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun u ↦
    ⟨fun j ↦ if j = 0 then u 0 else 0, by ext i; fin_cases i; simp [A, Matrix.mulVec, dotProduct]⟩
  have hfeas : IsStrictPrimalDualFeasible A b c x s y := by
    refine ⟨⟨?_, fun j ↦ by fin_cases j <;> simp [x]⟩, ?_, fun j ↦ by fin_cases j <;> simp [s]⟩
    · ext i; fin_cases i; simp [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · ext j; fin_cases j <;> simp [A, c, s, y, Matrix.mulVec, dotProduct] <;> norm_num
  have hv_ne : initV x s ≠ 0 := fun h0 ↦ by
    have hle0 : initSigma x s ≤ 1 := by simpa [x, s] using initSigma_le x s 0
    have hpos : 0 < x 1 * s 1 - initSigma x s := by
      have : x 1 * s 1 = 4 := by simp [x, s]; norm_num
      linarith
    have h1 := congrFun h0 1
    rw [initV_apply, Pi.zero_apply] at h1; exact (Real.sqrt_pos.mpr hpos).ne' h1
  have hutd : IsUTD A x s d dx ds dy := by
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · fin_cases j
      · simp [x, s, d, dx, ds]; norm_num
      · simp [x, s, d, dx, ds]
    · ext i; fin_cases i; simp [A, dx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j <;> simp [A, ds, dy, Matrix.mulVec, dotProduct]
  exact ⟨A, b, c, x, s, d, dx, ds, y, dy, hA, isFeasibleTargetPair_init hfeas, hv_ne,
    proxDelta_init x s, funcProxPsi_init hfeas.x_pos hfeas.s_pos, hutd,
    fun h ↦ by have h0 := congrFun h 0; simp [dx] at h0,
    fun h ↦ by have h0 := congrFun h 0; simp [ds] at h0⟩

end Witness

end Papers.arxiv_2412_14934
