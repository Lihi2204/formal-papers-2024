module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Variance-Reduced Fast
   Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems", arXiv:2406.02413 (v4),
   https://arxiv.org/abs/2406.02413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import PaperLib.Probability.StochasticApproximation.VarianceReduction

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.Holder

/-!
# Core Definitions for Variance-Reduced Fast Krasnoselskii–Mann Methods

This module defines the shared problem classes, algorithmic recursion `(VFKM)`, and unbiased
variance-reduced estimator interface from Quoc Tran-Dinh, *Variance-Reduced Fast
Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems* (`arXiv:2406.02413v4`), together
with Lipschitz, measurability, integrability, and conditional-expectation APIs.

## Main declarations

- `finiteSumOp`: empirical average $G x := \frac{1}{n} \sum_{i=0}^{n-1} G_i x$.
- `IsAveragedCocoercive`: averaged $\frac{1}{L}$-cocoercivity condition across summands $G_i$.
- `IsStronglyQuasiMonotoneAt`: $\sigma$-strong quasi-monotonicity of an operator at a zero.
- `xPrev`, `exactSOp`, `stepDiffAvgSq`: boundary-convention predecessor $x^{k-1}$ ($x^{-1}=x^0$),
  exact operator difference $S^k$, and average squared component change $U_k$.
- `IsVFKM`: adaptedness, initial condition $\widetilde{S}^0 = S^0$, and `(VFKM)` recursion.
- `IsVarianceReducedEstimator`: unbiasedness, conditional variance dominance by $\Delta_k$, and
  coupled $(1 - \gamma_k)^{-2}$-weighted variance-reduction recursion.

## Source correspondence

- `AVFR4NE_MOR2025_R2.tex`, `(CE)` (`eq:ME`), `as:A1` (`eq:co-coerciveness_of_G`), `(VFKM)`
  (`eq:VRKM4ME`), `de:ub_SG_estimator` (`eq:ub_SG_estimator`), and `as:A3`.
-/

namespace Papers.arxiv_2406_02413

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

public section

/-! ### Finite-Sum Equation and Operator Regularity -/

/-- Empirical finite-sum operator $G x := \frac{1}{n} \sum_{i=0}^{n-1} G_i x$. -/
noncomputable def finiteSumOp {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (x : E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, G i x

theorem finiteSumOp_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) :
    finiteSumOp G = fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, G i x := by rfl

theorem finiteSumOp_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (x : E) :
    finiteSumOp G x = (n : ℝ)⁻¹ • ∑ i : Fin n, G i x := by rfl

theorem finiteSumOp_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (x y : E) :
    finiteSumOp G x - finiteSumOp G y = (n : ℝ)⁻¹ • ∑ i : Fin n, (G i x - G i y) := by
  simp only [finiteSumOp_apply, ← smul_sub, Finset.sum_sub_distrib]

theorem mem_zeroSet_finiteSumOp_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    {G : Fin n → E → E} {x : E} :
    x ∈ MonotoneEquation.zeroSet (finiteSumOp G) ↔ finiteSumOp G x = 0 :=
  MonotoneEquation.mem_zeroSet_iff

/-- Averaged $L^{-1}$-cocoercivity across a finite family $\{G_i\}_{i=0}^{n-1}$: $0 < L$ and
$\frac{1}{L n} \sum_{i=0}^{n-1} \|G_i x - G_i y\|^2 \le
\frac{1}{n} \sum_{i=0}^{n-1} \langle G_i x - G_i y, x - y \rangle$ for all $x, y$. -/
def IsAveragedCocoercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (L : ℝ) (G : Fin n → E → E) : Prop :=
  0 < L ∧ ∀ x y : E,
    L⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ

theorem isAveragedCocoercive_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (L : ℝ) (G : Fin n → E → E) :
    IsAveragedCocoercive L G = (0 < L ∧ ∀ x y : E,
      L⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ) := by rfl

@[simp]
theorem isAveragedCocoercive_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {L : ℝ} {G : Fin n → E → E} :
    IsAveragedCocoercive L G ↔ (0 < L ∧ ∀ x y : E,
      L⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ) := by exact Iff.rfl

section AveragedCocoerciveAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem IsAveragedCocoercive.pos {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) : 0 < L :=
  (isAveragedCocoercive_iff.mp hG).1

theorem IsAveragedCocoercive.ineq {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (x y : E) :
    L⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ :=
  (isAveragedCocoercive_iff.mp hG).2 x y

theorem IsAveragedCocoercive.sum_norm_sq_le {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (hn : 0 < n) (x y : E) :
    L⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2 ≤ ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := mul_le_mul_of_nonneg_left (hG.ineq x y) hn_pos.le
  have h1 : (n : ℝ) * (L⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2)) =
      L⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2 := by
    field_simp [hn_pos.ne']
  have h2 : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ) =
      ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ := by
    field_simp [hn_pos.ne']
  linarith

theorem IsAveragedCocoercive.of_isCocoercive {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hL : 0 < L) (hG : ∀ i : Fin n, IsCocoercive L⁻¹ (G i)) :
    IsAveragedCocoercive L G := by
  refine isAveragedCocoercive_iff.mpr ⟨hL, fun x y ↦ ?_⟩
  have hsum : L⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2 ≤
      ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hG i x y
  have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc
    L⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2)
      = (n : ℝ)⁻¹ * (L⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2) := by ring
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ :=
      mul_le_mul_of_nonneg_left hsum hinv

theorem norm_inv_card_smul_sum_sq_le {n : ℕ} (hn : 0 < n) (v : Fin n → E) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_norm : ‖∑ i : Fin n, v i‖ ≤ ∑ i : Fin n, ‖v i‖ := norm_sum_le _ _
  have hsq_sum : (∑ i : Fin n, ‖v i‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ ‖v i‖)
  have hnorm_sq : ‖∑ i : Fin n, v i‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    have h1 : ‖∑ i : Fin n, v i‖ ^ 2 ≤ (∑ i : Fin n, ‖v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
    exact h1.trans hsq_sum
  calc
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2
      = ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, v i‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by field_simp [hn_pos.ne']

theorem IsAveragedCocoercive.isCocoercive_finiteSumOp {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (hn : 0 < n) :
    IsCocoercive L⁻¹ (finiteSumOp G) := by
  intro x y
  have hL_inv : 0 ≤ L⁻¹ := inv_nonneg.mpr hG.pos.le
  have hnorm := norm_inv_card_smul_sum_sq_le hn (fun i ↦ G i x - G i y)
  have hinner :
      ⟪finiteSumOp G x - finiteSumOp G y, x - y⟫_ℝ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ := by
    rw [finiteSumOp_sub, real_inner_smul_left, sum_inner]
  calc
    L⁻¹ * ‖finiteSumOp G x - finiteSumOp G y‖ ^ 2
      = L⁻¹ * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (G i x - G i y)‖ ^ 2 := by rw [finiteSumOp_sub]
    _ ≤ L⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm hL_inv
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪G i x - G i y, x - y⟫_ℝ := hG.ineq x y
    _ = ⟪finiteSumOp G x - finiteSumOp G y, x - y⟫_ℝ := hinner.symm

theorem IsAveragedCocoercive.norm_finiteSumOp_sub_le {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (hn : 0 < n) (x y : E) :
    ‖finiteSumOp G x - finiteSumOp G y‖ ≤ L * ‖x - y‖ := by
  have h := (hG.isCocoercive_finiteSumOp hn).norm_sub_le (inv_pos.mpr hG.pos) x y
  simpa [inv_inv] using h

theorem IsAveragedCocoercive.continuous_finiteSumOp {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (hn : 0 < n) : Continuous (finiteSumOp G) :=
  ((hG.isCocoercive_finiteSumOp hn).lipschitzWith (inv_pos.mpr hG.pos)).continuous

theorem IsAveragedCocoercive.norm_component_sub_le {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (i : Fin n) (x y : E) :
    ‖G i x - G i y‖ ≤ Real.sqrt n * L * ‖x - y‖ := by
  have hn : 0 < n := Fin.pos i
  set S : ℝ := ∑ j : Fin n, ‖G j x - G j y‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hi_le : ‖G i x - G i y‖ ^ 2 ≤ S :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖G j x - G j y‖)) (Finset.mem_univ i)
  have hS_le : S ≤ (n : ℝ) * L ^ 2 * ‖x - y‖ ^ 2 := by
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
    · rw [← hS0]; positivity
    · have h1 : L⁻¹ * S ≤ ∑ j : Fin n, ⟪G j x - G j y, x - y⟫_ℝ := hG.sum_norm_sq_le hn x y
      have h2 : ∑ j : Fin n, ⟪G j x - G j y, x - y⟫_ℝ ≤
          (∑ j : Fin n, ‖G j x - G j y‖) * ‖x - y‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ real_inner_le_norm _ _
      have h3 : L⁻¹ * S ≤ (∑ j : Fin n, ‖G j x - G j y‖) * ‖x - y‖ := h1.trans h2
      have hL_inv_nonneg : 0 ≤ L⁻¹ * S := mul_nonneg (inv_pos.mpr hG.pos).le hS_nonneg
      have hsq : (L⁻¹ * S) ^ 2 ≤ ((∑ j : Fin n, ‖G j x - G j y‖) * ‖x - y‖) ^ 2 :=
        pow_le_pow_left₀ hL_inv_nonneg h3 2
      have hcs : (∑ j : Fin n, ‖G j x - G j y‖) ^ 2 ≤ (n : ℝ) * S := by
        simpa [S, Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
            (f := fun j ↦ ‖G j x - G j y‖)
      have hsq2 : (L⁻¹) ^ 2 * S ^ 2 ≤ (n : ℝ) * ‖x - y‖ ^ 2 * S := by
        calc
          (L⁻¹) ^ 2 * S ^ 2 = (L⁻¹ * S) ^ 2 := by ring
          _ ≤ (∑ j : Fin n, ‖G j x - G j y‖) ^ 2 * ‖x - y‖ ^ 2 := by
            simpa [mul_pow] using hsq
          _ ≤ ((n : ℝ) * S) * ‖x - y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
          _ = (n : ℝ) * ‖x - y‖ ^ 2 * S := by ring
      have hdiv : (L⁻¹) ^ 2 * S ≤ (n : ℝ) * ‖x - y‖ ^ 2 := by
        nlinarith [hSpos]
      have hL2 : 0 < L ^ 2 := sq_pos_of_pos hG.pos
      calc
        S = L ^ 2 * ((L⁻¹) ^ 2 * S) := by field_simp [hG.pos.ne']
        _ ≤ L ^ 2 * ((n : ℝ) * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left hdiv hL2.le
        _ = (n : ℝ) * L ^ 2 * ‖x - y‖ ^ 2 := by ring
  have hi_sq : ‖G i x - G i y‖ ^ 2 ≤ (Real.sqrt n * L * ‖x - y‖) ^ 2 := by
    calc
      ‖G i x - G i y‖ ^ 2 ≤ S := hi_le
      _ ≤ (n : ℝ) * L ^ 2 * ‖x - y‖ ^ 2 := hS_le
      _ = (Real.sqrt n * L * ‖x - y‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hrhs : 0 ≤ Real.sqrt n * L * ‖x - y‖ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hG.pos.le) (norm_nonneg _)
  exact le_of_sq_le_sq hi_sq hrhs

theorem IsAveragedCocoercive.lipschitzWith_component {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (i : Fin n) :
    LipschitzWith (Real.toNNReal (Real.sqrt n * L)) (G i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hnonneg : 0 ≤ Real.sqrt n * L := mul_nonneg (Real.sqrt_nonneg _) hG.pos.le
  rw [Real.coe_toNNReal _ hnonneg, dist_eq_norm, dist_eq_norm]
  exact hG.norm_component_sub_le i x y

theorem IsAveragedCocoercive.continuous_component {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (i : Fin n) : Continuous (G i) :=
  (hG.lipschitzWith_component i).continuous

theorem IsAveragedCocoercive.stronglyMeasurable_component {Ω : Type*} {m : MeasurableSpace Ω}
    {n : ℕ} {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) (i : Fin n)
    {f : Ω → E} (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun ω ↦ G i (f ω)) :=
  (hG.continuous_component i).comp_stronglyMeasurable hf

theorem IsAveragedCocoercive.stronglyMeasurable_finiteSumOp {Ω : Type*} {m : MeasurableSpace Ω}
    {n : ℕ} {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G)
    {f : Ω → E} (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun ω ↦ finiteSumOp G (f ω)) := by
  simp only [finiteSumOp_apply]
  refine StronglyMeasurable.const_smul ?_ _
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    hG.stronglyMeasurable_component i hf

theorem IsAveragedCocoercive.memLp_component {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (i : Fin n) {f : Ω → E} (hf : MemLp f 2 μ) :
    MemLp (fun ω ↦ G i (f ω)) 2 μ := by
  set C : ℝ := Real.sqrt n * L
  have hg : MemLp (fun ω ↦ C * ‖f ω‖ + ‖G i 0‖) 2 μ :=
    (hf.norm.const_mul C).add (memLp_const _)
  have hae : AEStronglyMeasurable (fun ω ↦ G i (f ω)) μ :=
    (hG.continuous_component i).comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine hg.mono' hae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsub : ‖G i (f ω) - G i 0‖ ≤ C * ‖f ω‖ := by
    simpa [C] using hG.norm_component_sub_le i (f ω) 0
  have htri : ‖G i (f ω)‖ ≤ ‖G i (f ω) - G i 0‖ + ‖G i 0‖ := by
    calc
      ‖G i (f ω)‖ = ‖(G i (f ω) - G i 0) + G i 0‖ := by abel_nf
      _ ≤ ‖G i (f ω) - G i 0‖ + ‖G i 0‖ := norm_add_le _ _
  linarith

theorem IsAveragedCocoercive.memLp_finiteSumOp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {f : Ω → E} (hf : MemLp f 2 μ) :
    MemLp (fun ω ↦ finiteSumOp G (f ω)) 2 μ := by
  simp only [finiteSumOp_apply]
  refine MemLp.const_smul ?_ _
  exact memLp_finsetSum Finset.univ fun i _ ↦ hG.memLp_component i hf

theorem IsAveragedCocoercive.integrable_inner_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {f : Ω → E} (hf : MemLp f 2 μ) (xStar : E) :
    Integrable (fun ω ↦ ⟪finiteSumOp G (f ω), f ω - xStar⟫_ℝ) μ := by
  have h1 : MemLp (fun ω ↦ finiteSumOp G (f ω)) 2 μ := hG.memLp_finiteSumOp hf
  have h2 : MemLp (fun ω ↦ f ω - xStar) 2 μ := hf.sub (memLp_const xStar)
  exact memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 h1 h2)

end AveragedCocoerciveAPI

/-! ### Strong Quasi-Monotonicity (`as:A3`) -/

/-- $\sigma$-strong quasi-monotonicity of $F$ at a root $x^\star \in \mathrm{zer}(F)$:
$0 < \sigma$, $F(x^\star) = 0$, and $\sigma \|x - x^\star\|^2 \le \langle F x, x - x^\star \rangle$
for all $x \in E$. -/
def IsStronglyQuasiMonotoneAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) (F : E → E) (xStar : E) : Prop :=
  0 < σ ∧ xStar ∈ MonotoneEquation.zeroSet F ∧
    ∀ x : E, σ * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ

theorem isStronglyQuasiMonotoneAt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) (F : E → E) (xStar : E) :
    IsStronglyQuasiMonotoneAt σ F xStar =
      (0 < σ ∧ xStar ∈ MonotoneEquation.zeroSet F ∧
        ∀ x : E, σ * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ) := by rfl

@[simp]
theorem isStronglyQuasiMonotoneAt_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} {F : E → E} {xStar : E} :
    IsStronglyQuasiMonotoneAt σ F xStar ↔
      (0 < σ ∧ xStar ∈ MonotoneEquation.zeroSet F ∧
        ∀ x : E, σ * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ) := by exact Iff.rfl

section StronglyQuasiMonotoneAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem IsStronglyQuasiMonotoneAt.pos {σ : ℝ} {F : E → E} {xStar : E}
    (h : IsStronglyQuasiMonotoneAt σ F xStar) : 0 < σ :=
  (isStronglyQuasiMonotoneAt_iff.mp h).1

theorem IsStronglyQuasiMonotoneAt.mem_zeroSet {σ : ℝ} {F : E → E} {xStar : E}
    (h : IsStronglyQuasiMonotoneAt σ F xStar) : xStar ∈ MonotoneEquation.zeroSet F :=
  (isStronglyQuasiMonotoneAt_iff.mp h).2.1

theorem IsStronglyQuasiMonotoneAt.ineq {σ : ℝ} {F : E → E} {xStar : E}
    (h : IsStronglyQuasiMonotoneAt σ F xStar) (x : E) :
    σ * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ :=
  (isStronglyQuasiMonotoneAt_iff.mp h).2.2 x

theorem IsStronglyQuasiMonotoneAt.unique_zero {σ : ℝ} {F : E → E} {xStar y : E}
    (h : IsStronglyQuasiMonotoneAt σ F xStar) (hy : y ∈ MonotoneEquation.zeroSet F) :
    y = xStar := by
  have h1 : σ * ‖y - xStar‖ ^ 2 ≤ ⟪F y, y - xStar⟫_ℝ := h.ineq y
  have hy0 : F y = 0 := MonotoneEquation.mem_zeroSet_iff.mp hy
  rw [hy0, inner_zero_left] at h1
  have hnorm0 : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith [h.pos]
  have hsq : ‖y - xStar‖ ^ 2 = 0 := le_antisymm hnorm0 (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

theorem IsStronglyQuasiMonotoneAt.cocoercive_lower_bound {L σ β : ℝ} {F : E → E} {xStar : E}
    (hF : IsCocoercive L⁻¹ F) (hS : IsStronglyQuasiMonotoneAt σ F xStar) (x : E) :
    ((2 * L)⁻¹ - β) * ‖F x‖ ^ 2 + (σ / 2) * ‖x - xStar‖ ^ 2 ≤
      ⟪F x, x - xStar⟫_ℝ - β * ‖F x‖ ^ 2 := by
  have hxStar : F xStar = 0 := MonotoneEquation.mem_zeroSet_iff.mp hS.mem_zeroSet
  have h1 : L⁻¹ * ‖F x‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ := by
    simpa [hxStar, sub_zero] using hF x xStar
  have h2 : σ * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ := hS.ineq x
  have h2L : (2 * L)⁻¹ = L⁻¹ / 2 := by ring
  rw [h2L]
  linarith

end StronglyQuasiMonotoneAPI

/-! ### Algorithmic Sequences, `(VFKM)`, and Unbiased Variance-Reduced Estimators -/

/-- Predecessor iterate with the paper's boundary convention $x^{-1} = x^0$:
`xPrev x 0 = x 0` and `xPrev x (k + 1) = x k`. -/
def xPrev {α : Type*} (x : ℕ → α) (k : ℕ) : α :=
  match k with
  | 0 => x 0
  | m + 1 => x m

theorem xPrev_def {α : Type*} (x : ℕ → α) :
    xPrev x = fun k ↦ match k with | 0 => x 0 | m + 1 => x m := by rfl

@[simp]
theorem xPrev_zero {α : Type*} (x : ℕ → α) : xPrev x 0 = x 0 := by rfl

@[simp]
theorem xPrev_succ {α : Type*} (x : ℕ → α) (k : ℕ) : xPrev x (k + 1) = x k := by rfl

theorem xPrev_apply {Ω E : Type*} (x : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    xPrev x k ω = xPrev (fun m ↦ x m ω) k := by
  cases k <;> rfl

theorem stronglyMeasurable_xPrev {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → E}
    (hx : ∀ k, StronglyMeasurable[ℱ k] (x k)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (xPrev x k) := by
  cases k with
  | zero => exact hx 0
  | succ m => exact (hx m).mono (ℱ.mono (Nat.le_succ m))

theorem memLp_xPrev {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {x : ℕ → Ω → E}
    (hx : ∀ k, MemLp (x k) p μ) (k : ℕ) : MemLp (xPrev x k) p μ := by
  cases k with
  | zero => exact hx 0
  | succ m => exact hx m

/-- Exact forward-reflected operator difference $S^k := F x^k - \gamma_k F x^{k-1}$. -/
def exactSOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (γ : ℕ → ℝ) (x : ℕ → E) (k : ℕ) : E :=
  F (x k) - γ k • F (xPrev x k)

theorem exactSOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (γ : ℕ → ℝ) (x : ℕ → E) :
    exactSOp F γ x = fun k ↦ F (x k) - γ k • F (xPrev x k) := by rfl

theorem exactSOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (γ : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    exactSOp F γ x k = F (x k) - γ k • F (xPrev x k) := by rfl

theorem exactSOp_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (γ : ℕ → ℝ) (x : ℕ → E) :
    exactSOp F γ x 0 = (1 - γ 0) • F (x 0) := by
  simp only [exactSOp_apply, xPrev_zero, sub_smul, one_smul]

theorem exactSOp_zero_of_gamma_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) {γ : ℕ → ℝ} (hγ0 : γ 0 = 0) (x : ℕ → E) :
    exactSOp F γ x 0 = F (x 0) := by
  simp [exactSOp_zero, hγ0]

/-- Average squared change of summands
$U_k := \frac{1}{n} \sum_{i=0}^{n-1} \|G_i x^k - G_i x^{k-1}\|^2$. -/
noncomputable def stepDiffAvgSq {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (G : Fin n → E → E) (x : ℕ → E) (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i (x k) - G i (xPrev x k)‖ ^ 2

theorem stepDiffAvgSq_def {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (G : Fin n → E → E) (x : ℕ → E) :
    stepDiffAvgSq G x = fun k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i (x k) - G i (xPrev x k)‖ ^ 2 := by
  rfl

theorem stepDiffAvgSq_apply {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (G : Fin n → E → E) (x : ℕ → E) (k : ℕ) :
    stepDiffAvgSq G x k = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i (x k) - G i (xPrev x k)‖ ^ 2 := by rfl

@[simp]
theorem stepDiffAvgSq_zero {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (G : Fin n → E → E) (x : ℕ → E) : stepDiffAvgSq G x 0 = 0 := by
  simp [stepDiffAvgSq_apply]

theorem stepDiffAvgSq_nonneg {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (G : Fin n → E → E) (x : ℕ → E) (k : ℕ) : 0 ≤ stepDiffAvgSq G x k := by
  rw [stepDiffAvgSq_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem norm_finiteSumOp_sub_sq_le_stepDiffAvgSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) (G : Fin n → E → E) (x : ℕ → E) (k : ℕ) :
    ‖finiteSumOp G (x k) - finiteSumOp G (xPrev x k)‖ ^ 2 ≤ stepDiffAvgSq G x k := by
  rw [finiteSumOp_sub, stepDiffAvgSq_apply]
  exact norm_inv_card_smul_sum_sq_le hn (fun i ↦ G i (x k) - G i (xPrev x k))

theorem stepDiffAvgSq_le_of_isAveragedCocoercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (x : ℕ → E) (k : ℕ) :
    L⁻¹ * stepDiffAvgSq G x k ≤
      ⟪finiteSumOp G (x k) - finiteSumOp G (xPrev x k), x k - xPrev x k⟫_ℝ := by
  have hinner :
      ⟪finiteSumOp G (x k) - finiteSumOp G (xPrev x k), x k - xPrev x k⟫_ℝ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪G i (x k) - G i (xPrev x k), x k - xPrev x k⟫_ℝ := by
    rw [finiteSumOp_sub, real_inner_smul_left, sum_inner]
  have _ := hn
  rw [hinner, stepDiffAvgSq_apply]
  exact hG.ineq (x k) (xPrev x k)

section StochasticExactOps

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stronglyMeasurable_exactSOp {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ) {x : ℕ → Ω → E}
    (hx : ∀ k, StronglyMeasurable[ℱ k] (x k)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k) := by
  simp only [exactSOp_apply, ← xPrev_apply]
  refine (hG.stronglyMeasurable_finiteSumOp (hx k)).sub ?_
  have hGxPrev := hG.stronglyMeasurable_finiteSumOp (stronglyMeasurable_xPrev hx k)
  exact hGxPrev.const_smul (γ k)

theorem memLp_exactSOp [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ) {x : ℕ → Ω → E}
    (hx : ∀ k, MemLp (x k) 2 μ) (k : ℕ) :
    MemLp (fun ω ↦ exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k) 2 μ := by
  simp only [exactSOp_apply, ← xPrev_apply]
  refine (hG.memLp_finiteSumOp (hx k)).sub ?_
  have hGxPrev := hG.memLp_finiteSumOp (memLp_xPrev hx k)
  exact hGxPrev.const_smul (γ k)

theorem stronglyMeasurable_stepDiffAvgSq {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {x : ℕ → Ω → E}
    (hx : ∀ k, StronglyMeasurable[ℱ k] (x k)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) := by
  simp only [stepDiffAvgSq_apply, ← xPrev_apply]
  refine StronglyMeasurable.const_mul ?_ _
  refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
  have hx1 := hG.stronglyMeasurable_component i (hx k)
  have hx0 := hG.stronglyMeasurable_component i (stronglyMeasurable_xPrev hx k)
  exact (hx1.sub hx0).norm.pow 2

theorem integrable_stepDiffAvgSq [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {x : ℕ → Ω → E}
    (hx : ∀ k, MemLp (x k) 2 μ) (k : ℕ) :
    Integrable (fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) μ := by
  simp only [stepDiffAvgSq_apply, ← xPrev_apply]
  refine Integrable.const_mul ?_ _
  refine integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
  have h1 := hG.memLp_component i (hx k)
  have h0 := hG.memLp_component i (memLp_xPrev hx k)
  exact (h1.sub h0).integrable_norm_pow (by norm_num)

end StochasticExactOps

/-- Adapted stochastic sequence generated by the Variance-Reduced Fast Krasnoselskii–Mann
iteration `(VFKM)` for operator `F`: `x k` is `ℱ k`-measurable, `sTilde k` is
`ℱ (k + 1)`-measurable, `sTilde 0 = S^0`, and
$x^{k+1} = x^k + \theta_k(x^k - x^{k-1}) - \eta_k \widetilde{S}^k$. -/
structure IsVFKM {E Ω : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {mΩ : MeasurableSpace Ω} (F : E → E) (θ γ η : ℕ → ℝ)
    (ℱ : Filtration ℕ mΩ) (x sTilde : ℕ → Ω → E) : Prop where
  adapted_x : ∀ k, StronglyMeasurable[ℱ k] (x k)
  adapted_sTilde : ∀ k, StronglyMeasurable[ℱ (k + 1)] (sTilde k)
  init_sTilde : ∀ ω, sTilde 0 ω = exactSOp F γ (fun m ↦ x m ω) 0
  step : ∀ k ω, x (k + 1) ω = x k ω + θ k • (x k ω - xPrev x k ω) - η k • sTilde k ω

section IsVFKMAPI

variable {E Ω : Type*} [NormedAddCommGroup E] [Module ℝ E] {mΩ : MeasurableSpace Ω}

theorem IsVFKM.step_sub {F : E → E} {θ γ η : ℕ → ℝ} {ℱ : Filtration ℕ mΩ}
    {x sTilde : ℕ → Ω → E} (h : IsVFKM F θ γ η ℱ x sTilde) (k : ℕ) (ω : Ω) :
    x (k + 1) ω - x k ω = θ k • (x k ω - xPrev x k ω) - η k • sTilde k ω := by
  rw [h.step k ω]
  abel

theorem IsVFKM.step_zero {F : E → E} {θ γ η : ℕ → ℝ} {ℱ : Filtration ℕ mΩ}
    {x sTilde : ℕ → Ω → E} (h : IsVFKM F θ γ η ℱ x sTilde) (hγ0 : γ 0 = 0) (ω : Ω) :
    x 1 ω - x 0 ω = -(η 0 • F (x 0 ω)) := by
  rw [h.step_sub 0 ω, xPrev_zero, sub_self, smul_zero, zero_sub, h.init_sTilde ω,
    exactSOp_zero_of_gamma_zero F hγ0]

end IsVFKMAPI

theorem IsVFKM.memLp_iterate {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {F : E → E} {θ γ η : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {x sTilde : ℕ → Ω → E}
    (hVFKM : IsVFKM F θ γ η ℱ x sTilde) (hx0 : MemLp (x 0) 2 μ)
    (hsTilde : ∀ k, MemLp (sTilde k) 2 μ) (k : ℕ) : MemLp (x k) 2 μ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact hx0
    | succ m =>
      have hxm : MemLp (x m) 2 μ := ih m (Nat.lt_succ_self m)
      have hxprev : MemLp (xPrev x m) 2 μ := by
        cases m with
        | zero => exact hx0
        | succ j => exact ih j (by omega)
      have hstep : x (m + 1) =
          fun ω ↦ x m ω + θ m • (x m ω - xPrev x m ω) - η m • sTilde m ω :=
        funext (hVFKM.step m)
      rw [hstep]
      exact (hxm.add ((hxm.sub hxprev).const_smul (θ m))).sub
        ((hsTilde m).const_smul (η m))

/-- Unbiased variance-reduced estimator class (`de:ub_SG_estimator`): $\widetilde{S}^k$ is
an unbiased $L^2$ estimator of $S^k = G x^k - \gamma_k G x^{k-1}$ given $\mathcal{F}_k$,
its conditional variance is bounded by $\mathbb{E}[\Delta_k \mid \mathcal{F}_k]$, and the
nonnegative adapted integrable process $\Delta_k$ satisfies the coupled $(1 - \gamma_k)^{-2}$
variance-reduction recursion with parameters $\rho \in (0, 1]$, $\Theta > 0$, and
$\hat{\Theta} \ge 0$. -/
structure IsVarianceReducedEstimator {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {mΩ : MeasurableSpace Ω} {n : ℕ} (G : Fin n → E → E) (γ : ℕ → ℝ)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (x sTilde : ℕ → Ω → E)
    (rho theta thetaHat : ℝ) (delta : ℕ → Ω → ℝ) : Prop where
  rho_pos : 0 < rho
  rho_le_one : rho ≤ 1
  theta_pos : 0 < theta
  thetaHat_nonneg : 0 ≤ thetaHat
  gamma_ne_one : ∀ k, γ k ≠ 1
  adapted_x : ∀ k, StronglyMeasurable[ℱ k] (x k)
  adapted_sTilde : ∀ k, StronglyMeasurable[ℱ (k + 1)] (sTilde k)
  adapted_delta : ∀ k, StronglyMeasurable[ℱ (k + 1)] (delta k)
  nonneg_delta : ∀ k, 0 ≤ᵐ[μ] delta k
  memLp_x : ∀ k, MemLp (x k) 2 μ
  memLp_sTilde : ∀ k, MemLp (sTilde k) 2 μ
  integrable_delta : ∀ k, Integrable (delta k) μ
  unbiased : ∀ k ≥ 1,
    μ[(fun ω ↦ sTilde k ω - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k) | ℱ k] =ᵐ[μ] 0
  var_le : ∀ k ≥ 1,
    μ[(fun ω ↦ ‖sTilde k ω - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k‖ ^ 2) | ℱ k] ≤ᵐ[μ]
      μ[delta k | ℱ k]
  rec_le : ∀ k ≥ 1,
    ((1 - γ k) ^ 2)⁻¹ • μ[delta k | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 - rho) / (1 - γ (k - 1)) ^ 2 * delta (k - 1) ω +
        theta / (1 - γ k) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k +
        thetaHat / (1 - γ (k - 1)) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k - 1)

section VarianceReducedEstimatorAPI

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

theorem IsVarianceReducedEstimator.memLp_exactSOp {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E}
    {rho theta thetaHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta) (k : ℕ) :
    MemLp (fun ω ↦ exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k) 2 μ :=
  Papers.arxiv_2406_02413.memLp_exactSOp hG γ hVR.memLp_x k

theorem IsVarianceReducedEstimator.integrable_stepDiffAvgSq {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E}
    {rho theta thetaHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta) (k : ℕ) :
    Integrable (fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) μ :=
  Papers.arxiv_2406_02413.integrable_stepDiffAvgSq hG hVR.memLp_x k

theorem IsVarianceReducedEstimator.condExp_sTilde_eq {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E}
    {rho theta thetaHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[sTilde k | ℱ k] =ᵐ[μ] fun ω ↦ exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k := by
  let S : Ω → E := fun ω ↦ exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k
  have hS_meas : StronglyMeasurable[ℱ k] S := stronglyMeasurable_exactSOp hG γ hVR.adapted_x k
  have hS_int : Integrable S μ := (hVR.memLp_exactSOp hG k).integrable one_le_two
  have hs_int : Integrable (sTilde k) μ := (hVR.memLp_sTilde k).integrable one_le_two
  have hadd : sTilde k = S + (sTilde k - S) := by ext ω; simp
  have hcond_S : μ[S | ℱ k] = S := condExp_of_stronglyMeasurable (ℱ.le k) hS_meas hS_int
  have hcond_sub : μ[sTilde k | ℱ k] =ᵐ[μ] μ[S | ℱ k] + μ[sTilde k - S | ℱ k] := by
    conv_lhs => rw [hadd]
    exact condExp_add hS_int (hs_int.sub hS_int) (ℱ k)
  have hsub : μ[sTilde k - S | ℱ k] =ᵐ[μ] 0 := by
    simpa [Pi.sub_def, S] using hVR.unbiased k hk
  filter_upwards [hcond_sub, hsub] with ω h1 h2
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
  rw [hcond_S] at h1
  rw [h1, h2, add_zero]

theorem IsVarianceReducedEstimator.condExp_inner_sTilde_eq {n : ℕ} {L : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E}
    {rho theta thetaHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    {k : ℕ} (hk : 1 ≤ k) {Z : Ω → E}
    (hZ_meas : StronglyMeasurable[ℱ k] Z) (hZ_L2 : MemLp Z 2 μ) :
    μ[(fun ω ↦ ⟪sTilde k ω, Z ω⟫_ℝ) | ℱ k] =ᵐ[μ]
      fun ω ↦ ⟪exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k, Z ω⟫_ℝ := by
  have hinner_int : Integrable (fun ω ↦ ⟪sTilde k ω, Z ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hVR.memLp_sTilde k) hZ_L2)
  have hs_int : Integrable (sTilde k) μ := (hVR.memLp_sTilde k).integrable one_le_two
  have hpull : μ[(fun ω ↦ ⟪sTilde k ω, Z ω⟫_ℝ) | ℱ k] =ᵐ[μ]
      fun ω ↦ ⟪μ[sTilde k | ℱ k] ω, Z ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hZ_meas hinner_int hs_int
  filter_upwards [hpull, hVR.condExp_sTilde_eq hG hk] with ω h1 h2
  rw [h1, h2]

theorem IsVarianceReducedEstimator.condExp_norm_sTilde_sq_eq {n : ℕ} {L : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E}
    {rho theta thetaHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[(fun ω ↦ ‖sTilde k ω‖ ^ 2) | ℱ k] =ᵐ[μ]
      (fun ω ↦ ‖exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k‖ ^ 2) +
        μ[(fun ω ↦ ‖sTilde k ω - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k‖ ^ 2) | ℱ k] := by
  let S : Ω → E := fun ω ↦ exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k
  let e : Ω → E := fun ω ↦ sTilde k ω - S ω
  have hS_meas : StronglyMeasurable[ℱ k] S := stronglyMeasurable_exactSOp hG γ hVR.adapted_x k
  have hS_L2 : MemLp S 2 μ := hVR.memLp_exactSOp hG k
  have he_L2 : MemLp e 2 μ := (hVR.memLp_sTilde k).sub hS_L2
  have hs_eq : sTilde k =ᵐ[μ] S + e := Filter.Eventually.of_forall fun ω ↦ by simp [e]
  exact condExp_norm_add_sq_ae_eq_of_condExp_zero hS_meas hS_L2 he_L2 (hVR.unbiased k hk) hs_eq

end VarianceReducedEstimatorAPI

section VarianceReducedEstimatorOrder

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

theorem IsVarianceReducedEstimator.condExp_delta_le {n : ℕ} {G : Fin n → E → E}
    {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E} {rho theta thetaHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[delta k | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - γ k) ^ 2 *
        ((1 - rho) / (1 - γ (k - 1)) ^ 2 * delta (k - 1) ω +
          theta / (1 - γ k) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k +
          thetaHat / (1 - γ (k - 1)) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k - 1)) := by
  have hsq : 0 < (1 - γ k) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hVR.gamma_ne_one k).symm)
  filter_upwards [hVR.rec_le k hk] with ω hω
  simp only [Pi.smul_apply, smul_eq_mul] at hω
  have hmul := mul_le_mul_of_nonneg_left hω hsq.le
  rw [← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul] at hmul
  exact hmul

theorem IsVarianceReducedEstimator.mono_theta {n : ℕ} {G : Fin n → E → E}
    {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E} {rho theta thetaHat theta' thetaHat' : ℝ}
    {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    (ht : theta ≤ theta') (htH : thetaHat ≤ thetaHat') :
    IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta' thetaHat' delta where
  rho_pos := hVR.rho_pos
  rho_le_one := hVR.rho_le_one
  theta_pos := lt_of_lt_of_le hVR.theta_pos ht
  thetaHat_nonneg := le_trans hVR.thetaHat_nonneg htH
  gamma_ne_one := hVR.gamma_ne_one
  adapted_x := hVR.adapted_x
  adapted_sTilde := hVR.adapted_sTilde
  adapted_delta := hVR.adapted_delta
  nonneg_delta := hVR.nonneg_delta
  memLp_x := hVR.memLp_x
  memLp_sTilde := hVR.memLp_sTilde
  integrable_delta := hVR.integrable_delta
  unbiased := hVR.unbiased
  var_le := hVR.var_le
  rec_le := fun k hk ↦ by
    filter_upwards [hVR.rec_le k hk] with ω hω
    have hUk : 0 ≤ stepDiffAvgSq G (fun m ↦ x m ω) k := stepDiffAvgSq_nonneg _ _ _
    have hUk1 : 0 ≤ stepDiffAvgSq G (fun m ↦ x m ω) (k - 1) := stepDiffAvgSq_nonneg _ _ _
    have hdiv1 : theta / (1 - γ k) ^ 2 ≤ theta' / (1 - γ k) ^ 2 :=
      div_le_div_of_nonneg_right ht (sq_nonneg _)
    have hdiv2 : thetaHat / (1 - γ (k - 1)) ^ 2 ≤ thetaHat' / (1 - γ (k - 1)) ^ 2 :=
      div_le_div_of_nonneg_right htH (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hdiv1 hUk
    have h2 := mul_le_mul_of_nonneg_right hdiv2 hUk1
    linarith

end VarianceReducedEstimatorOrder

/-! ### With-Replacement Empirical Mini-Batch Average -/

section SampleBatchAvg

/-- Empirical average of a vector family `v : Fin n → E` over a with-replacement mini-batch
`s : Fin b → Fin n`: `b⁻¹ • ∑ j : Fin b, v (s j)`. -/
noncomputable def sampleBatchAvg {E : Type*} [AddCommMonoid E] [Module ℝ E] {n b : ℕ}
    (v : Fin n → E) (s : Fin b → Fin n) : E :=
  (b : ℝ)⁻¹ • ∑ j : Fin b, v (s j)

theorem sampleBatchAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {n b : ℕ}
    (v : Fin n → E) (s : Fin b → Fin n) :
    sampleBatchAvg v s = (b : ℝ)⁻¹ • ∑ j : Fin b, v (s j) := by rfl

@[simp]
theorem sampleBatchAvg_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {n b : ℕ}
    (v : Fin n → E) (s : Fin b → Fin n) :
    sampleBatchAvg v s = (b : ℝ)⁻¹ • ∑ j : Fin b, v (s j) := by rfl

theorem sampleBatchAvg_add {E : Type*} [AddCommMonoid E] [Module ℝ E] {n b : ℕ}
    (u v : Fin n → E) (s : Fin b → Fin n) :
    sampleBatchAvg (fun i ↦ u i + v i) s = sampleBatchAvg u s + sampleBatchAvg v s := by
  simp only [sampleBatchAvg_def, Finset.sum_add_distrib, smul_add]

theorem sampleBatchAvg_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (u v : Fin n → E) (s : Fin b → Fin n) :
    sampleBatchAvg (fun i ↦ u i - v i) s = sampleBatchAvg u s - sampleBatchAvg v s := by
  simp only [sampleBatchAvg_def, Finset.sum_sub_distrib, smul_sub]

theorem sampleBatchAvg_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] {n b : ℕ}
    (c : ℝ) (v : Fin n → E) (s : Fin b → Fin n) :
    sampleBatchAvg (fun i ↦ c • v i) s = c • sampleBatchAvg v s := by
  rw [sampleBatchAvg_def, sampleBatchAvg_def, ← Finset.smul_sum, smul_comm]

theorem sampleBatchAvg_const {E : Type*} [AddCommMonoid E] [Module ℝ E] {n b : ℕ}
    (hb : 1 ≤ b) (c : E) (s : Fin b → Fin n) :
    sampleBatchAvg (fun _ ↦ c) s = c := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sampleBatchAvg_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]

private def piSplit1_equiv {n b : ℕ} (j : Fin b) :
    (Fin b → Fin n) ≃ Fin n × ({k : Fin b // k ≠ j} → Fin n) where
  toFun s := (s j, fun k ↦ s k.1)
  invFun p k := if h : k = j then p.1 else p.2 ⟨k, h⟩
  left_inv s := funext fun k ↦ by by_cases h : k = j <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun k ↦ by simp [k.2])

private def piSplit2_equiv {n b : ℕ} {j₁ j₂ : Fin b} (hj : j₁ ≠ j₂) :
    (Fin b → Fin n) ≃ Fin n × Fin n × ({k : Fin b // k ≠ j₁ ∧ k ≠ j₂} → Fin n) where
  toFun s := (s j₁, s j₂, fun k ↦ s k.1)
  invFun p k :=
    if h₁ : k = j₁ then p.1 else if h₂ : k = j₂ then p.2.1 else p.2.2 ⟨k, h₁, h₂⟩
  left_inv s := funext fun k ↦ by
    by_cases h₁ : k = j₁ <;> by_cases h₂ : k = j₂ <;> simp [h₁, h₂, hj.symm]
  right_inv p := Prod.ext (by simp) (Prod.ext (by simp [hj.symm])
    (funext fun k ↦ by simp [k.2.1, k.2.2]))

private lemma sum_pi_eval_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {n b : ℕ} (v : Fin n → E) (j : Fin b) :
    ∑ s : Fin b → Fin n, v (s j) = ((n : ℝ) ^ (b - 1)) • ∑ i : Fin n, v i := by
  rw [Fintype.sum_equiv (piSplit1_equiv j) (fun s ↦ v (s j)) (fun p ↦ v p.1) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  have hcard : Fintype.card ({k : Fin b // k ≠ j} → Fin n) = n ^ (b - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {k : Fin b // k = j} = 1 := by simp [Fintype.card_unique]
    rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_pow, Finset.smul_sum]

theorem sampleBatchAvg_unif_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {n b : ℕ} (hn1 : 1 ≤ n) (hb1 : 1 ≤ b) (v : Fin n → E) :
    ((n : ℝ) ^ b)⁻¹ • ∑ s : Fin b → Fin n, sampleBatchAvg v s =
      (n : ℝ)⁻¹ • ∑ i : Fin n, v i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (n : ℝ) ^ b = (n : ℝ) * (n : ℝ) ^ (b - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb1, pow_succ']
  simp only [sampleBatchAvg_def, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_pi_eval_eq v]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, smul_smul, hpow, mul_inv]
  congr 1
  field_simp [hn_ne, hb_ne]

theorem inv_pow_mul_sum_sampleBatchAvg_sub_sq_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n b : ℕ} (hn1 : 1 ≤ n) (hb1 : 1 ≤ b)
    (v : Fin n → E) :
    ((n : ℝ) ^ b)⁻¹ *
        ∑ s : Fin b → Fin n, ‖sampleBatchAvg v s - (n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2 ≤
      ((n : ℝ) * b)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let meanV : E := (n : ℝ)⁻¹ • ∑ i : Fin n, v i
  let y : Fin n → E := fun i ↦ v i - meanV
  have hsum_y : ∑ i : Fin n, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [meanV]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_ne, one_smul, sub_self]
  have hsub_eq : ∀ s : Fin b → Fin n, sampleBatchAvg v s - meanV = sampleBatchAvg y s := by
    intro s
    rw [show y = fun i ↦ v i - meanV from rfl, sampleBatchAvg_sub, sampleBatchAvg_const hb1]
  have hnorm_eq : ∀ s : Fin b → Fin n,
      ‖sampleBatchAvg y s‖ ^ 2 =
        (b : ℝ)⁻¹ ^ 2 * ∑ j₁ : Fin b, ∑ j₂ : Fin b, ⟪y (s j₁), y (s j₂)⟫_ℝ := by
    intro s
    rw [sampleBatchAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg b)),
      mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  have hcross : ∀ j₁ j₂ : Fin b, j₁ ≠ j₂ →
      ∑ s : Fin b → Fin n, ⟪y (s j₁), y (s j₂)⟫_ℝ = 0 := by
    intro j₁ j₂ hj
    rw [Fintype.sum_equiv (piSplit2_equiv hj) (fun s ↦ ⟪y (s j₁), y (s j₂)⟫_ℝ)
      (fun p ↦ ⟪y p.1, y p.2.1⟫_ℝ) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hzero : ∑ i₁ : Fin n, ∑ i₂ : Fin n, ⟪y i₁, y i₂⟫_ℝ = 0 := by
      simp_rw [← inner_sum]
      rw [← sum_inner, hsum_y, inner_zero_left]
    rw [hzero, mul_zero]
  have hdiag : ∀ j : Fin b,
      ∑ s : Fin b → Fin n, ⟪y (s j), y (s j)⟫_ℝ =
        (n : ℝ) ^ (b - 1) * ∑ i : Fin n, ‖y i‖ ^ 2 := by
    intro j
    simp_rw [real_inner_self_eq_norm_sq]
    have h := sum_pi_eval_eq (fun i ↦ ‖y i‖ ^ 2) j
    simpa only [smul_eq_mul] using h
  have hsum_s : ∑ s : Fin b → Fin n, ‖sampleBatchAvg y s‖ ^ 2 =
      (b : ℝ)⁻¹ * (n : ℝ) ^ (b - 1) * ∑ i : Fin n, ‖y i‖ ^ 2 := by
    simp_rw [hnorm_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∑ j₁ : Fin b, ∑ s : Fin b → Fin n, ∑ j₂ : Fin b, ⟪y (s j₁), y (s j₂)⟫_ℝ =
        (b : ℝ) * ((n : ℝ) ^ (b - 1) * ∑ i : Fin n, ‖y i‖ ^ 2) := by
      have hterm : ∀ j₁ : Fin b,
          (∑ s : Fin b → Fin n, ∑ j₂ : Fin b, ⟪y (s j₁), y (s j₂)⟫_ℝ) =
            (n : ℝ) ^ (b - 1) * ∑ i : Fin n, ‖y i‖ ^ 2 := fun j₁ ↦ by
        rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
        rw [Finset.sum_eq_zero fun j₂ hj₂ ↦ hcross j₁ j₂ (Finset.mem_erase.mp hj₂).1.symm,
          add_zero, hdiag j₁]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hinner]
    field_simp [hb_ne]
  have hpow : (n : ℝ) ^ b = (n : ℝ) * (n : ℝ) ^ (b - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb1, pow_succ']
  have hvar_eq : ((n : ℝ) ^ b)⁻¹ *
      ∑ s : Fin b → Fin n, ‖sampleBatchAvg v s - meanV‖ ^ 2 =
      ((n : ℝ) * b)⁻¹ * ∑ i : Fin n, ‖v i - meanV‖ ^ 2 := by
    simp_rw [hsub_eq, hsum_s]
    dsimp only [y]
    have hpow_ne : (n : ℝ) ^ (b - 1) ≠ 0 := pow_ne_zero _ hn_ne
    rw [hpow, mul_inv]
    field_simp [hn_ne, hb_ne, hpow_ne]
  have hvar_le : ∑ i : Fin n, ‖v i - meanV‖ ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := by
    simpa only [meanV, miniBatchAvg_def, Finset.card_univ, Fintype.card_fin] using
      sum_norm_sub_miniBatchAvg_sq_le Finset.univ v
  rw [hvar_eq]
  exact mul_le_mul_of_nonneg_left hvar_le (by positivity)

end SampleBatchAvg

end

end Papers.arxiv_2406_02413
