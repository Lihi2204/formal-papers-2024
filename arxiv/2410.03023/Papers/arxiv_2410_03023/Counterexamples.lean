module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilgam Latypov, Yuriy Dorn,
   "$\gamma$-Competitiveness: An Approach to Multi-Objective Optimization with High Computation
   Costs in Lipschitz Functions", arXiv:2410.03023, https://arxiv.org/abs/2410.03023v2, DOI:
   https://doi.org/10.1007/s43069-024-00411-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2410_03023.Basic
public import Papers.arxiv_2410_03023.ClippingAndSmoothness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Sharpness Witnesses for $\gamma$-Competitiveness

This module formalizes concrete non-degenerate counterexamples and sharpness witnesses for Latypov
and Dorn (arXiv:2410.03023v2), using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Theorem 2 (Stability) two-sided absolute value fails for `(CAoLF)`**: On `[0, 1]^2` with
  globally positive, globally Lipschitz, globally monotone criteria and `κ_i = 1`, the unique
  `(CAoLF)` optimum `(1/2, (0, 1/2))` violates `|f_0(x^*) - f_0(x_0)| ≤ (κ_max/κ_0) γ^* v_0`.
- **Theorem 1 (Feasibility) fails under domain-only Lipschitzness**: On `{x ∈ [0, 1]^2 |
  x_0 + x_1 = 1}` with globally positive, globally monotone criteria Lipschitz on `K`, the
  `(CAoLF)` optimum `(10/11, (10/11, 1/11))` violates `(SWCM)` because `projGray` exits `K`.
- **Strict inequalities in Section 3.1**: `(T_2)`-feasible witnesses on `[0, 2]` attaining
  equality in `f_i(x) ≤ (1 + γ) v_i` and `f_i(x) ≤ v_i ≤ (1 + γ) v_i`.
- **Clipping projection sign discrepancy**: A globally decreasing 1D function showing
  `x - clipLiteral dir x xref ≠ projGray dir xref x`, leaving `InGrayRegion`, and raising `f`.
- **Sharpness of `0 < γStar` in `(SWCM)`**: At `γStar = 0`, an `(SWCM)` optimum need not be
  weakly Pareto efficient, and `(SWCM)` optimality diverges from Gembicki–Haimes goal attainment.
-/

public section

namespace Papers.arxiv_2410_03023

@[elab_as_elim]
private theorem fin_two_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

@[elab_as_elim]
private theorem fin_three_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private theorem abs_ofLp_sub_le_norm (x y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |x.ofLp j - y.ofLp j| ≤ ‖x - y‖ := by
  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) j

private theorem fin2_l2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-! ### Counterexample 1: Two-sided absolute value fails in Stability Theorem -/

section StabilityCounterexample

/-- Compact convex feasible box `[0, 1]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def stabilityCounterK : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, x.ofLp j ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization for `stabilityCounterK`. -/
@[simp, grind =] theorem stabilityCounterK_mem_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stabilityCounterK ↔ ∀ j : Fin 2, x.ofLp j ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Nonemptiness of `stabilityCounterK`. -/
theorem stabilityCounterK_nonempty : stabilityCounterK.Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Compactness of `stabilityCounterK`. -/
theorem stabilityCounterK_isCompact : IsCompact stabilityCounterK := by
  have himg : stabilityCounterK =
      (WithLp.toLp 2) '' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [stabilityCounterK_mem_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨u, hu, hux⟩ ↦ by simpa [← hux] using hu⟩
  rw [himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- Convexity of `stabilityCounterK`. -/
theorem stabilityCounterK_convex : Convex ℝ stabilityCounterK := by
  intro x hx y hy a b ha hb hab
  rw [stabilityCounterK_mem_iff] at hx hy ⊢
  intro j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [(hx j).1, (hy j).1], by nlinarith [(hx j).2, (hy j).2]⟩

/-- Monotonicity directions for the three criteria in the stability counterexample. -/
def stabilityCounterDir : Fin 3 → Fin 2 → CoordMonotonicity
  | 0 => ![.increasing, .increasing]
  | 1 => ![.increasing, .increasing]
  | 2 => ![.decreasing, .decreasing]

/-- Evaluation of `stabilityCounterDir 0`. -/
@[simp, grind =] theorem stabilityCounterDir_zero :
    stabilityCounterDir 0 = ![.increasing, .increasing] := (rfl)
/-- Evaluation of `stabilityCounterDir 1`. -/
@[simp, grind =] theorem stabilityCounterDir_one :
    stabilityCounterDir 1 = ![.increasing, .increasing] := (rfl)
/-- Evaluation of `stabilityCounterDir 2`. -/
@[simp, grind =] theorem stabilityCounterDir_two :
    stabilityCounterDir 2 = ![.decreasing, .decreasing] := (rfl)

/-- Reference points in `[0, 1]^2` for the stability counterexample. -/
def stabilityCounterXref : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1]
  | 1 => WithLp.toLp 2 ![0, 0]
  | 2 => WithLp.toLp 2 ![0, 1]

/-- Evaluation of `stabilityCounterXref 0`. -/
@[simp, grind =] theorem stabilityCounterXref_zero :
    stabilityCounterXref 0 = WithLp.toLp 2 ![1, 1] := (rfl)
/-- Evaluation of `stabilityCounterXref 1`. -/
@[simp, grind =] theorem stabilityCounterXref_one :
    stabilityCounterXref 1 = WithLp.toLp 2 ![0, 0] := (rfl)
/-- Evaluation of `stabilityCounterXref 2`. -/
@[simp, grind =] theorem stabilityCounterXref_two :
    stabilityCounterXref 2 = WithLp.toLp 2 ![0, 1] := (rfl)

/-- Three globally positive, globally Lipschitz, globally monotone criteria on `ℝ^2`. -/
def stabilityCounterF : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun u ↦ 1 + 10 * max (u.ofLp 0) 0
  | 1 => fun u ↦ 1 + max (u.ofLp 1) 0
  | 2 => fun u ↦ 1 + max (1 - u.ofLp 1) 0

/-- Evaluation of `stabilityCounterF 0`. -/
@[simp, grind =] theorem stabilityCounterF_zero (u : EuclideanSpace ℝ (Fin 2)) :
    stabilityCounterF 0 u = 1 + 10 * max (u.ofLp 0) 0 := (rfl)
/-- Evaluation of `stabilityCounterF 1`. -/
@[simp, grind =] theorem stabilityCounterF_one (u : EuclideanSpace ℝ (Fin 2)) :
    stabilityCounterF 1 u = 1 + max (u.ofLp 1) 0 := (rfl)
/-- Evaluation of `stabilityCounterF 2`. -/
@[simp, grind =] theorem stabilityCounterF_two (u : EuclideanSpace ℝ (Fin 2)) :
    stabilityCounterF 2 u = 1 + max (1 - u.ofLp 1) 0 := (rfl)

/-- Benchmark values `v = (11, 1, 1)` for the stability counterexample. -/
def stabilityCounterV : Fin 3 → ℝ | 0 => 11 | 1 => 1 | 2 => 1
/-- Exact Lipschitz constants `M = (10, 1, 1)` for the stability counterexample. -/
def stabilityCounterM : Fin 3 → ℝ | 0 => 10 | 1 => 1 | 2 => 1
/-- Unit Lipschitz approximation multipliers `κ = 1`. -/
def stabilityCounterKappa : Fin 3 → ℝ := fun _ ↦ 1

/-- Evaluation of `stabilityCounterV 0`. -/
@[simp, grind =] theorem stabilityCounterV_zero : stabilityCounterV 0 = 11 := (rfl)
/-- Evaluation of `stabilityCounterV 1`. -/
@[simp, grind =] theorem stabilityCounterV_one : stabilityCounterV 1 = 1 := (rfl)
/-- Evaluation of `stabilityCounterV 2`. -/
@[simp, grind =] theorem stabilityCounterV_two : stabilityCounterV 2 = 1 := (rfl)
/-- Evaluation of `stabilityCounterM 0`. -/
@[simp, grind =] theorem stabilityCounterM_zero : stabilityCounterM 0 = 10 := (rfl)
/-- Evaluation of `stabilityCounterM 1`. -/
@[simp, grind =] theorem stabilityCounterM_one : stabilityCounterM 1 = 1 := (rfl)
/-- Evaluation of `stabilityCounterM 2`. -/
@[simp, grind =] theorem stabilityCounterM_two : stabilityCounterM 2 = 1 := (rfl)
/-- Evaluation of `stabilityCounterKappa`. -/
@[simp, grind =] theorem stabilityCounterKappa_apply (i : Fin 3) :
    stabilityCounterKappa i = 1 := (rfl)

/-- Unique `(CAoLF)`-optimal point `xStar = (0, 1 / 2)`. -/
noncomputable def stabilityCounterXStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1 / 2]

/-- Definitional equality for `stabilityCounterXStar`. -/
theorem stabilityCounterXStar_def :
    stabilityCounterXStar = WithLp.toLp 2 ![0, 1 / 2] := (rfl)

/-- Every criterion in the stability counterexample is globally strictly positive. -/
theorem stabilityCounter_f_pos (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < stabilityCounterF i x := by
  induction i using fin_three_cases
  · rw [stabilityCounterF_zero]; positivity
  · rw [stabilityCounterF_one]; positivity
  · rw [stabilityCounterF_two]; positivity

/-- Every reference point belongs to `stabilityCounterK`, `v i = f i (xref i)`, and
`0 < v i, M i, κ i`. -/
theorem stabilityCounter_standing (i : Fin 3) :
    stabilityCounterXref i ∈ stabilityCounterK ∧
      stabilityCounterV i = stabilityCounterF i (stabilityCounterXref i) ∧
      0 < stabilityCounterV i ∧ 0 < stabilityCounterM i ∧ 0 < stabilityCounterKappa i := by
  induction i using fin_three_cases <;>
    refine ⟨stabilityCounterK_mem_iff.mpr fun j ↦ ?_, by norm_num, by norm_num, by norm_num,
      by simp⟩ <;>
    exact (by induction j using fin_two_cases <;> simp)

/-- Each criterion in the stability counterexample is globally `M i`-Lipschitz. -/
theorem stabilityCounter_lipschitzWith (i : Fin 3) :
    LipschitzWith (Real.toNNReal (stabilityCounterM i)) (stabilityCounterF i) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  induction i using fin_three_cases
  · rw [stabilityCounterF_zero, stabilityCounterF_zero, stabilityCounterM_zero,
      Real.coe_toNNReal _ (by norm_num),
      show 1 + 10 * max (x.ofLp 0) 0 - (1 + 10 * max (y.ofLp 0) 0) =
        10 * (max (x.ofLp 0) 0 - max (y.ofLp 0) 0) by ring, abs_mul,
      show |(10 : ℝ)| = 10 by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((abs_max_sub_max_le_abs _ _ _).trans (abs_ofLp_sub_le_norm x y 0)) (by norm_num)
  · rw [stabilityCounterF_one, stabilityCounterF_one, stabilityCounterM_one,
      Real.coe_toNNReal _ zero_le_one, one_mul,
      show 1 + max (x.ofLp 1) 0 - (1 + max (y.ofLp 1) 0) =
        max (x.ofLp 1) 0 - max (y.ofLp 1) 0 by ring]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_ofLp_sub_le_norm x y 1)
  · rw [stabilityCounterF_two, stabilityCounterF_two, stabilityCounterM_two,
      Real.coe_toNNReal _ zero_le_one, one_mul,
      show 1 + max (1 - x.ofLp 1) 0 - (1 + max (1 - y.ofLp 1) 0) =
        max (1 - x.ofLp 1) 0 - max (1 - y.ofLp 1) 0 by ring]
    have h2 : |(1 - x.ofLp 1) - (1 - y.ofLp 1)| = |x.ofLp 1 - y.ofLp 1| := by
      rw [show 1 - x.ofLp 1 - (1 - y.ofLp 1) = -(x.ofLp 1 - y.ofLp 1) by ring, abs_neg]
    exact (abs_max_sub_max_le_abs _ _ _).trans (h2 ▸ abs_ofLp_sub_le_norm x y 1)

/-- Each criterion has global coordinatewise monotonicity matching `stabilityCounterDir i`. -/
theorem stabilityCounter_coordMono (i : Fin 3) :
    HasCoordMonotonicityPiLp 2 (stabilityCounterDir i) Set.univ (stabilityCounterF i) := by
  rw [hasCoordMonotonicityPiLp_iff]
  intro j x _ y _ heq hle
  induction i using fin_three_cases
  · rw [stabilityCounterDir_zero, stabilityCounterF_zero, stabilityCounterF_zero]
    induction j using fin_two_cases
    · exact ⟨fun _ ↦ by gcongr, fun h ↦ by simp at h⟩
    · exact ⟨fun _ ↦ by rw [heq 0 (by decide)], fun h ↦ by simp at h⟩
  · rw [stabilityCounterDir_one, stabilityCounterF_one, stabilityCounterF_one]
    induction j using fin_two_cases
    · exact ⟨fun _ ↦ by rw [heq 1 (by decide)], fun h ↦ by simp at h⟩
    · exact ⟨fun _ ↦ by gcongr, fun h ↦ by simp at h⟩
  · rw [stabilityCounterDir_two, stabilityCounterF_two, stabilityCounterF_two]
    induction j using fin_two_cases
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ by rw [heq 1 (by decide)]⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ by gcongr⟩

/-- `(1 / 2, (0, 1 / 2))` is `(CAoLF)`-optimal for the stability counterexample. -/
theorem stabilityCounter_isCaolfOptimal :
    IsCaolfOptimal 2 stabilityCounterK stabilityCounterDir stabilityCounterXref
      stabilityCounterV stabilityCounterM (1 / 2) stabilityCounterXStar := by
  rw [isCaolfOptimal_iff]
  constructor
  · rw [caolfFeasible_iff]
    refine ⟨?_, by norm_num, fun i ↦ ?_⟩
    · rw [stabilityCounterK_mem_iff]
      intro j
      induction j using fin_two_cases <;> simp [stabilityCounterXStar_def]; norm_num
    · induction i using fin_three_cases
      · have h0 : WithLp.toLp 2 (clipLiteral (stabilityCounterDir 0)
            stabilityCounterXStar.ofLp (stabilityCounterXref 0).ofLp) = 0 := by
          ext j
          induction j using fin_two_cases <;>
            simp [clipLiteral_apply, stabilityCounterXStar_def]; norm_num
        rw [h0, norm_zero]; norm_num
      · have hsq : ‖WithLp.toLp 2 (clipLiteral (stabilityCounterDir 1)
            stabilityCounterXStar.ofLp (stabilityCounterXref 1).ofLp)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [fin2_l2_norm_sq]; simp [clipLiteral_apply, stabilityCounterXStar_def]
        exact ((Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))).trans_eq
          (by norm_num)
      · have hsq : ‖WithLp.toLp 2 (clipLiteral (stabilityCounterDir 2)
            stabilityCounterXStar.ofLp (stabilityCounterXref 2).ofLp)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [fin2_l2_norm_sq]; simp [clipLiteral_apply, stabilityCounterXStar_def]; norm_num
        exact ((Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))).trans_eq
          (by norm_num)
  · intro x γ hfeas
    rw [caolfFeasible_iff] at hfeas
    have h1 := hfeas.2.2 1
    have h2 := hfeas.2.2 2
    have hc1 := PiLp.norm_apply_le (WithLp.toLp 2
      (clipLiteral (stabilityCounterDir 1) x.ofLp (stabilityCounterXref 1).ofLp)) 1
    have hc2 := PiLp.norm_apply_le (WithLp.toLp 2
      (clipLiteral (stabilityCounterDir 2) x.ofLp (stabilityCounterXref 2).ofLp)) 1
    simp only [Real.norm_eq_abs, clipLiteral_apply, stabilityCounterDir_one,
      stabilityCounterDir_two, stabilityCounterXref_one, stabilityCounterXref_two,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at hc1 hc2
    simp only [stabilityCounterV_one, stabilityCounterV_two, stabilityCounterM_one,
      stabilityCounterM_two, mul_one, div_one] at h1 h2
    have hx1 : x.ofLp 1 ≤ γ := (le_max_left _ _).trans ((le_abs_self _).trans (hc1.trans h1))
    have hx2 : 1 - x.ofLp 1 ≤ γ := (le_max_left _ _).trans ((le_abs_self _).trans (hc2.trans h2))
    linarith

/-- With `κ = 1`, `(1 / 2, (0, 1 / 2))` is also `(CAoLF)`-optimal for `\widetilde{M} = κ * M`. -/
theorem stabilityCounter_isCaolfOptimal_approx :
    IsCaolfOptimal 2 stabilityCounterK stabilityCounterDir stabilityCounterXref
      stabilityCounterV (fun i ↦ stabilityCounterKappa i * stabilityCounterM i) (1 / 2)
      stabilityCounterXStar := by
  have heq : (fun i ↦ stabilityCounterKappa i * stabilityCounterM i) = stabilityCounterM := by
    ext i; simp
  rw [heq]
  exact stabilityCounter_isCaolfOptimal

/-- Moreover, `(1 / 2, (0, 1 / 2))` is the unique optimal solution to `\widetilde{T_3}`. -/
theorem stabilityCounter_approx_unique {γ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hopt : IsCaolfOptimal 2 stabilityCounterK stabilityCounterDir stabilityCounterXref
      stabilityCounterV (fun i ↦ stabilityCounterKappa i * stabilityCounterM i) γ x) :
    x = stabilityCounterXStar ∧ γ = 1 / 2 := by
  have hγ : γ = 1 / 2 := hopt.gamma_unique stabilityCounter_isCaolfOptimal_approx
  subst hγ
  refine ⟨?_, rfl⟩
  have hfeas := hopt.feasible
  rw [caolfFeasible_iff] at hfeas
  have h1 : ‖WithLp.toLp 2 (clipLiteral (stabilityCounterDir 1) x.ofLp
      (stabilityCounterXref 1).ofLp)‖ ≤ 1 / 2 := by simpa using hfeas.2.2 1
  have h2 : ‖WithLp.toLp 2 (clipLiteral (stabilityCounterDir 2) x.ofLp
      (stabilityCounterXref 2).ofLp)‖ ≤ 1 / 2 := by simpa using hfeas.2.2 2
  have hc2 := PiLp.norm_apply_le (WithLp.toLp 2
    (clipLiteral (stabilityCounterDir 2) x.ofLp (stabilityCounterXref 2).ofLp)) 1
  simp only [Real.norm_eq_abs, clipLiteral_apply, stabilityCounterDir_two,
    stabilityCounterXref_two, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc2
  have hx1_ge : 1 / 2 ≤ x.ofLp 1 := by
    have : 1 - x.ofLp 1 ≤ 1 / 2 :=
      (le_max_left _ _).trans ((le_abs_self _).trans (hc2.trans h2))
    linarith
  have hsq1 : ‖WithLp.toLp 2 (clipLiteral (stabilityCounterDir 1) x.ofLp
      (stabilityCounterXref 1).ofLp)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [fin2_l2_norm_sq] at hsq1
  simp only [clipLiteral_apply, stabilityCounterDir_one, stabilityCounterXref_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at hsq1
  have hx0_nn : 0 ≤ x.ofLp 0 := ((stabilityCounterK_mem_iff.mp hfeas.1) 0).1
  rw [max_eq_left hx0_nn, max_eq_left (by linarith : 0 ≤ x.ofLp 1)] at hsq1
  have hx0 : x.ofLp 0 = 0 := by nlinarith
  have hx1 : x.ofLp 1 = 1 / 2 := by nlinarith
  ext j
  induction j using fin_two_cases
  · simpa [stabilityCounterXStar_def] using hx0
  · simpa [stabilityCounterXStar_def] using hx1

/-- The unique `(CAoLF)` optimum `(0, 1 / 2)` violates the two-sided absolute value bound in
Theorem 2 (`|f_0(x^*) - f_0(x_0)| = 10 > 11 / 2`). -/
theorem stabilityCounter_not_abs_le :
    ¬ (|stabilityCounterF 0 stabilityCounterXStar -
        stabilityCounterF 0 (stabilityCounterXref 0)| ≤
      (1 / stabilityCounterKappa 0) * (1 / 2) * stabilityCounterV 0) := by
  simp [stabilityCounterXStar_def]; norm_num

/-- Existential summary: even on a nonempty compact convex box with globally positive, globally
Lipschitz, globally coordinatewise monotone criteria, the two-sided absolute value conclusion of
Theorem 2 fails at the unique `(CAoLF)` optimum. -/
theorem exists_caolf_stability_abs_counterexample :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (dir : Fin 3 → Fin 2 → CoordMonotonicity)
      (xref : Fin 3 → EuclideanSpace ℝ (Fin 2)) (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (v M κ : Fin 3 → ℝ) (γStar : ℝ) (xStar : EuclideanSpace ℝ (Fin 2)),
      K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
      (∀ i x, 0 < f i x) ∧ (∀ i, xref i ∈ K) ∧ (∀ i, v i = f i (xref i)) ∧
      (∀ i, 0 < M i) ∧ (∀ i, 0 < κ i) ∧
      (∀ i, LipschitzWith (Real.toNNReal (M i)) (f i)) ∧
      (∀ i, HasCoordMonotonicityPiLp 2 (dir i) Set.univ (f i)) ∧
      IsCaolfOptimal 2 K dir xref v M γStar xStar ∧
      IsCaolfOptimal 2 K dir xref v (fun i ↦ κ i * M i) γStar xStar ∧
      ¬ (|f 0 xStar - f 0 (xref 0)| ≤
        (Finset.univ.sup' Finset.univ_nonempty κ / κ 0) * γStar * v 0) := by
  refine ⟨stabilityCounterK, stabilityCounterDir, stabilityCounterXref, stabilityCounterF,
    stabilityCounterV, stabilityCounterM, stabilityCounterKappa, 1 / 2, stabilityCounterXStar,
    stabilityCounterK_nonempty, stabilityCounterK_isCompact, stabilityCounterK_convex,
    stabilityCounter_f_pos, fun i ↦ (stabilityCounter_standing i).1,
    fun i ↦ (stabilityCounter_standing i).2.1, fun i ↦ (stabilityCounter_standing i).2.2.2.1,
    fun i ↦ (stabilityCounter_standing i).2.2.2.2, stabilityCounter_lipschitzWith,
    stabilityCounter_coordMono, stabilityCounter_isCaolfOptimal,
    stabilityCounter_isCaolfOptimal_approx, ?_⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty stabilityCounterKappa = 1 :=
    le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty stabilityCounterKappa).mpr fun _ _ ↦
      by simp)
      (Finset.le_sup' stabilityCounterKappa (Finset.mem_univ 0))
  rw [hsup]
  exact stabilityCounter_not_abs_le

end StabilityCounterexample

/-! ### Counterexample 2: Theorem 1 fails if `f_i` is only Lipschitz on `K` -/

section FeasibilityCounterexample

/-- Diagonal compact convex segment `K = {x ∈ ℝ^2 | x_0 ∈ [0, 1] ∧ x_0 + x_1 = 1}`. -/
def feasibilityCounterK : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x.ofLp 0 + x.ofLp 1 = 1}

/-- Membership characterization for `feasibilityCounterK`. -/
@[simp, grind =] theorem feasibilityCounterK_mem_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ feasibilityCounterK ↔ x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x.ofLp 0 + x.ofLp 1 = 1 :=
  Iff.rfl

/-- Nonemptiness of `feasibilityCounterK`. -/
theorem feasibilityCounterK_nonempty : feasibilityCounterK.Nonempty :=
  ⟨WithLp.toLp 2 ![0, 1], by simp⟩

/-- Compactness of `feasibilityCounterK`. -/
theorem feasibilityCounterK_isCompact : IsCompact feasibilityCounterK := by
  have himg : feasibilityCounterK =
      (fun t : ℝ ↦ WithLp.toLp 2 ![t, 1 - t]) '' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [feasibilityCounterK_mem_iff, Set.mem_image]
    constructor
    · rintro ⟨hx0, hsum⟩
      refine ⟨x.ofLp 0, hx0, ?_⟩
      ext j
      induction j using fin_two_cases
      · rfl
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · rintro ⟨t, ht, rfl⟩; simp [ht]
  rw [himg]
  refine isCompact_Icc.image
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_))
  induction j using fin_two_cases
  · exact continuous_id
  · exact continuous_const.sub continuous_id

/-- Convexity of `feasibilityCounterK`. -/
theorem feasibilityCounterK_convex : Convex ℝ feasibilityCounterK := by
  intro x hx y hy a b ha hb hab
  rw [feasibilityCounterK_mem_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
    by nlinarith [hx.2, hy.2]⟩

/-- Monotonicity directions for the two criteria in the local-Lipschitz counterexample. -/
def feasibilityCounterDir : Fin 2 → Fin 2 → CoordMonotonicity
  | 0 => ![.increasing, .increasing]
  | 1 => ![.decreasing, .decreasing]

/-- Evaluation of `feasibilityCounterDir 0`. -/
@[simp, grind =] theorem feasibilityCounterDir_zero :
    feasibilityCounterDir 0 = ![.increasing, .increasing] := (rfl)
/-- Evaluation of `feasibilityCounterDir 1`. -/
@[simp, grind =] theorem feasibilityCounterDir_one :
    feasibilityCounterDir 1 = ![.decreasing, .decreasing] := (rfl)

/-- Reference points in `feasibilityCounterK`. -/
def feasibilityCounterXref : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 1]
  | 1 => WithLp.toLp 2 ![1, 0]

/-- Evaluation of `feasibilityCounterXref 0`. -/
@[simp, grind =] theorem feasibilityCounterXref_zero :
    feasibilityCounterXref 0 = WithLp.toLp 2 ![0, 1] := (rfl)
/-- Evaluation of `feasibilityCounterXref 1`. -/
@[simp, grind =] theorem feasibilityCounterXref_one :
    feasibilityCounterXref 1 = WithLp.toLp 2 ![1, 0] := (rfl)

/-- Two globally positive, globally monotone criteria Lipschitz on `feasibilityCounterK`. -/
noncomputable def feasibilityCounterF : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun u ↦ 1 + (7 / 5) * max (u.ofLp 0) 0
  | 1 => fun u ↦ 1 + 10 * max (1 - u.ofLp 0) 0

/-- Evaluation of `feasibilityCounterF 0`. -/
@[simp, grind =] theorem feasibilityCounterF_zero (u : EuclideanSpace ℝ (Fin 2)) :
    feasibilityCounterF 0 u = 1 + (7 / 5) * max (u.ofLp 0) 0 := (rfl)
/-- Evaluation of `feasibilityCounterF 1`. -/
@[simp, grind =] theorem feasibilityCounterF_one (u : EuclideanSpace ℝ (Fin 2)) :
    feasibilityCounterF 1 u = 1 + 10 * max (1 - u.ofLp 0) 0 := (rfl)

/-- Benchmark values `v = (1, 1)` for the local-Lipschitz counterexample. -/
def feasibilityCounterV : Fin 2 → ℝ | 0 => 1 | 1 => 1
/-- Domain-restricted Lipschitz constants `M = (1, 10)` on `feasibilityCounterK`. -/
def feasibilityCounterM : Fin 2 → ℝ | 0 => 1 | 1 => 10

/-- Evaluation of `feasibilityCounterV 0`. -/
@[simp, grind =] theorem feasibilityCounterV_zero : feasibilityCounterV 0 = 1 := (rfl)
/-- Evaluation of `feasibilityCounterV 1`. -/
@[simp, grind =] theorem feasibilityCounterV_one : feasibilityCounterV 1 = 1 := (rfl)
/-- Evaluation of `feasibilityCounterM 0`. -/
@[simp, grind =] theorem feasibilityCounterM_zero : feasibilityCounterM 0 = 1 := (rfl)
/-- Evaluation of `feasibilityCounterM 1`. -/
@[simp, grind =] theorem feasibilityCounterM_one : feasibilityCounterM 1 = 10 := (rfl)

/-- Unique `(CAoLF)`-optimal point `xStar = (10 / 11, 1 / 11)`. -/
noncomputable def feasibilityCounterXStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![10 / 11, 1 / 11]

/-- Definitional equality for `feasibilityCounterXStar`. -/
theorem feasibilityCounterXStar_def :
    feasibilityCounterXStar = WithLp.toLp 2 ![10 / 11, 1 / 11] := (rfl)

/-- Both criteria are globally strictly positive. -/
theorem feasibilityCounter_f_pos (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < feasibilityCounterF i x := by
  induction i using fin_two_cases
  · rw [feasibilityCounterF_zero]; positivity
  · rw [feasibilityCounterF_one]; positivity

/-- Both reference points belong to `K`, `v i = f i (xref i)`, and `0 < M i`. -/
theorem feasibilityCounter_params (i : Fin 2) :
    feasibilityCounterXref i ∈ feasibilityCounterK ∧
      feasibilityCounterV i = feasibilityCounterF i (feasibilityCounterXref i) ∧
      0 < feasibilityCounterM i := by
  induction i using fin_two_cases <;> simp

/-- Both criteria have global coordinatewise monotonicity matching `feasibilityCounterDir`. -/
theorem feasibilityCounter_coordMono (i : Fin 2) :
    HasCoordMonotonicityPiLp 2 (feasibilityCounterDir i) Set.univ (feasibilityCounterF i) := by
  rw [hasCoordMonotonicityPiLp_iff]
  intro j x _ y _ heq hle
  induction i using fin_two_cases
  · rw [feasibilityCounterDir_zero, feasibilityCounterF_zero, feasibilityCounterF_zero]
    induction j using fin_two_cases
    · exact ⟨fun _ ↦ by gcongr, fun h ↦ by simp at h⟩
    · exact ⟨fun _ ↦ by rw [heq 0 (by decide)], fun h ↦ by simp at h⟩
  · rw [feasibilityCounterDir_one, feasibilityCounterF_one, feasibilityCounterF_one]
    induction j using fin_two_cases
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ by gcongr⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ by rw [heq 0 (by decide)]⟩

/-- Exact Euclidean distance identity `‖x - y‖ = √2 * |x_0 - y_0|` for `x, y ∈ K`. -/
theorem feasibilityCounter_norm_sub_eq {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ feasibilityCounterK) (hy : y ∈ feasibilityCounterK) :
    ‖x - y‖ = Real.sqrt 2 * |x.ofLp 0 - y.ofLp 0| := by
  have hxsum : x.ofLp 0 + x.ofLp 1 = 1 := (feasibilityCounterK_mem_iff.mp hx).2
  have hysum : y.ofLp 0 + y.ofLp 1 = 1 := (feasibilityCounterK_mem_iff.mp hy).2
  have hsq : ‖x - y‖ ^ 2 = 2 * |x.ofLp 0 - y.ofLp 0| ^ 2 := by
    rw [fin2_l2_norm_sq, PiLp.sub_apply, PiLp.sub_apply,
      show x.ofLp 1 - y.ofLp 1 = -(x.ofLp 0 - y.ofLp 0) by linarith, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (abs_nonneg _)]

/-- Each criterion `feasibilityCounterF i` is `feasibilityCounterM i`-Lipschitz on `K`. -/
theorem feasibilityCounter_lipschitzOnWith (i : Fin 2) :
    LipschitzOnWith (Real.toNNReal (feasibilityCounterM i))
      (feasibilityCounterF i) feasibilityCounterK := by
  rw [lipschitzOnWith_iff_abs_sub_le (feasibilityCounter_params i).2.2.le]
  intro x hx y hy
  induction i using fin_two_cases
  · rw [feasibilityCounterF_zero, feasibilityCounterF_zero, feasibilityCounterM_zero, one_mul]
    have hx0 : 0 ≤ x.ofLp 0 := (feasibilityCounterK_mem_iff.mp hx).1.1
    have hy0 : 0 ≤ y.ofLp 0 := (feasibilityCounterK_mem_iff.mp hy).1.1
    rw [max_eq_left hx0, max_eq_left hy0,
      show 1 + 7 / 5 * x.ofLp 0 - (1 + 7 / 5 * y.ofLp 0) = 7 / 5 * (x.ofLp 0 - y.ofLp 0) by ring,
      abs_mul, show |(7 / 5 : ℝ)| = 7 / 5 by norm_num]
    have hsq : ((7 / 5 : ℝ) * |x.ofLp 0 - y.ofLp 0|) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [feasibilityCounter_norm_sub_eq hx hy, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg |x.ofLp 0 - y.ofLp 0|]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
  · rw [feasibilityCounterF_one, feasibilityCounterF_one, feasibilityCounterM_one,
      show 1 + 10 * max (1 - x.ofLp 0) 0 - (1 + 10 * max (1 - y.ofLp 0) 0) =
        10 * (max (1 - x.ofLp 0) 0 - max (1 - y.ofLp 0) 0) by ring, abs_mul,
      show |(10 : ℝ)| = 10 by norm_num]
    have h2 : |(1 - x.ofLp 0) - (1 - y.ofLp 0)| = |x.ofLp 0 - y.ofLp 0| := by
      rw [show 1 - x.ofLp 0 - (1 - y.ofLp 0) = -(x.ofLp 0 - y.ofLp 0) by ring, abs_neg]
    exact mul_le_mul_of_nonneg_left
      ((abs_max_sub_max_le_abs _ _ _).trans (h2 ▸ abs_ofLp_sub_le_norm x y 0)) (by norm_num)

/-- `(10 / 11, (10 / 11, 1 / 11))` is `(CAoLF)`-optimal for the local-Lipschitz counterexample. -/
theorem feasibilityCounter_isCaolfOptimal :
    IsCaolfOptimal 2 feasibilityCounterK feasibilityCounterDir feasibilityCounterXref
      feasibilityCounterV feasibilityCounterM (10 / 11) feasibilityCounterXStar := by
  rw [isCaolfOptimal_iff]
  constructor
  · rw [caolfFeasible_iff]
    refine ⟨by simp [feasibilityCounterXStar_def]; norm_num, by norm_num, fun i ↦ ?_⟩
    induction i using fin_two_cases
    · have hsq : ‖WithLp.toLp 2 (clipLiteral (feasibilityCounterDir 0)
          feasibilityCounterXStar.ofLp (feasibilityCounterXref 0).ofLp)‖ ^ 2 ≤
          (10 / 11 : ℝ) ^ 2 := by
        rw [fin2_l2_norm_sq]; simp [clipLiteral_apply, feasibilityCounterXStar_def]; norm_num
      exact ((Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))).trans_eq
        (by norm_num)
    · have hsq : ‖WithLp.toLp 2 (clipLiteral (feasibilityCounterDir 1)
          feasibilityCounterXStar.ofLp (feasibilityCounterXref 1).ofLp)‖ ^ 2 ≤
          (1 / 11 : ℝ) ^ 2 := by
        rw [fin2_l2_norm_sq]; simp [clipLiteral_apply, feasibilityCounterXStar_def]; norm_num
      exact ((Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))).trans_eq
        (by norm_num)
  · intro x γ hfeas
    rw [caolfFeasible_iff] at hfeas
    have h0 := hfeas.2.2 0
    have h1 := hfeas.2.2 1
    have hc0 := PiLp.norm_apply_le (WithLp.toLp 2
      (clipLiteral (feasibilityCounterDir 0) x.ofLp (feasibilityCounterXref 0).ofLp)) 0
    have hc1 := PiLp.norm_apply_le (WithLp.toLp 2
      (clipLiteral (feasibilityCounterDir 1) x.ofLp (feasibilityCounterXref 1).ofLp)) 0
    simp only [Real.norm_eq_abs, clipLiteral_apply, feasibilityCounterDir_zero,
      feasibilityCounterDir_one, feasibilityCounterXref_zero, feasibilityCounterXref_one,
      Matrix.cons_val_zero, sub_zero] at hc0 hc1
    simp only [feasibilityCounterV_zero, feasibilityCounterV_one, feasibilityCounterM_zero,
      feasibilityCounterM_one, mul_one, div_one] at h0 h1
    have hx0 : x.ofLp 0 ≤ γ := (le_max_left _ _).trans ((le_abs_self _).trans (hc0.trans h0))
    have hx1 : 1 - x.ofLp 0 ≤ γ / 10 :=
      (le_max_left _ _).trans ((le_abs_self _).trans (hc1.trans h1))
    linarith

/-- Moreover, `(10 / 11, (10 / 11, 1 / 11))` is the unique optimal solution to `(CAoLF)` in the
local-Lipschitz counterexample. -/
theorem feasibilityCounter_unique {γ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hopt : IsCaolfOptimal 2 feasibilityCounterK feasibilityCounterDir feasibilityCounterXref
      feasibilityCounterV feasibilityCounterM γ x) :
    x = feasibilityCounterXStar ∧ γ = 10 / 11 := by
  have hγ : γ = 10 / 11 := hopt.gamma_unique feasibilityCounter_isCaolfOptimal
  subst hγ
  refine ⟨?_, rfl⟩
  have hfeas := hopt.feasible
  rw [caolfFeasible_iff] at hfeas
  have h0 : ‖WithLp.toLp 2 (clipLiteral (feasibilityCounterDir 0) x.ofLp
      (feasibilityCounterXref 0).ofLp)‖ ≤ 10 / 11 := by simpa using hfeas.2.2 0
  have h1 : ‖WithLp.toLp 2 (clipLiteral (feasibilityCounterDir 1) x.ofLp
      (feasibilityCounterXref 1).ofLp)‖ ≤ 1 / 11 := by
    have := hfeas.2.2 1
    simp only [feasibilityCounterV_one, feasibilityCounterM_one] at this
    linarith
  have hc0 := PiLp.norm_apply_le (WithLp.toLp 2
    (clipLiteral (feasibilityCounterDir 0) x.ofLp (feasibilityCounterXref 0).ofLp)) 0
  have hc1 := PiLp.norm_apply_le (WithLp.toLp 2
    (clipLiteral (feasibilityCounterDir 1) x.ofLp (feasibilityCounterXref 1).ofLp)) 0
  simp only [Real.norm_eq_abs, clipLiteral_apply, feasibilityCounterDir_zero,
    feasibilityCounterDir_one, feasibilityCounterXref_zero, feasibilityCounterXref_one,
    Matrix.cons_val_zero, sub_zero] at hc0 hc1
  have hx0_le : x.ofLp 0 ≤ 10 / 11 :=
    (le_max_left _ _).trans ((le_abs_self _).trans (hc0.trans h0))
  have hx0_ge : 10 / 11 ≤ x.ofLp 0 := by
    have : 1 - x.ofLp 0 ≤ 1 / 11 :=
      (le_max_left _ _).trans ((le_abs_self _).trans (hc1.trans h1))
    linarith
  have hx0 : x.ofLp 0 = 10 / 11 := le_antisymm hx0_le hx0_ge
  have hxsum : x.ofLp 0 + x.ofLp 1 = 1 := (feasibilityCounterK_mem_iff.mp hfeas.1).2
  have hx1 : x.ofLp 1 = 1 / 11 := by linarith
  ext j
  induction j using fin_two_cases
  · simpa [feasibilityCounterXStar_def] using hx0
  · simpa [feasibilityCounterXStar_def] using hx1

/-- The `(CAoLF)` optimum `(10 / 11, xStar)` is NOT `(SWCM)`-feasible (`25 / 11 > 21 / 11`). -/
theorem feasibilityCounter_not_swcmFeasible :
    ¬ SwcmFeasible feasibilityCounterK feasibilityCounterF feasibilityCounterV (10 / 11)
        feasibilityCounterXStar := by
  intro hswcm
  rw [swcmFeasible_iff] at hswcm
  have h0 := hswcm.2.2 0
  simp only [feasibilityCounterF_zero, feasibilityCounterXStar_def, Matrix.cons_val_zero,
    feasibilityCounterV_zero] at h0
  norm_num at h0

/-- Geometric diagnosis: for criterion `0` at `xStar`, `projGray` lands at `(0, 1 / 11) ∉ K`. -/
theorem feasibilityCounter_projGray_not_mem :
    WithLp.toLp 2 (projGray (feasibilityCounterDir 0) (feasibilityCounterXref 0).ofLp
      feasibilityCounterXStar.ofLp) ∉ feasibilityCounterK := by
  rw [feasibilityCounterK_mem_iff]
  intro hmem
  simp only [projGray_apply, feasibilityCounterDir_zero, feasibilityCounterXref_zero,
    feasibilityCounterXStar_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hmem
  norm_num at hmem

/-- Existential summary: Theorem 1 fails if `f_i` is only Lipschitz on `K` (even when `K` is
nonempty, compact, convex and each `f_i` is globally positive and globally monotone). -/
theorem exists_caolf_local_lipschitz_not_swcmFeasible :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (dir : Fin 2 → Fin 2 → CoordMonotonicity)
      (xref : Fin 2 → EuclideanSpace ℝ (Fin 2)) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (v M : Fin 2 → ℝ) (γStar : ℝ) (xStar : EuclideanSpace ℝ (Fin 2)),
      K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
      (∀ i x, 0 < f i x) ∧ (∀ i, xref i ∈ K) ∧ (∀ i, v i = f i (xref i)) ∧
      (∀ i, 0 < M i) ∧
      (∀ i, HasCoordMonotonicityPiLp 2 (dir i) Set.univ (f i)) ∧
      (∀ i, LipschitzOnWith (Real.toNNReal (M i)) (f i) K) ∧
      IsCaolfOptimal 2 K dir xref v M γStar xStar ∧
      ¬ SwcmFeasible K f v γStar xStar :=
  ⟨feasibilityCounterK, feasibilityCounterDir, feasibilityCounterXref, feasibilityCounterF,
    feasibilityCounterV, feasibilityCounterM, 10 / 11, feasibilityCounterXStar,
    feasibilityCounterK_nonempty, feasibilityCounterK_isCompact, feasibilityCounterK_convex,
    feasibilityCounter_f_pos, fun i ↦ (feasibilityCounter_params i).1,
    fun i ↦ (feasibilityCounter_params i).2.1, fun i ↦ (feasibilityCounter_params i).2.2,
    feasibilityCounter_coordMono, feasibilityCounter_lipschitzOnWith,
    feasibilityCounter_isCaolfOptimal, feasibilityCounter_not_swcmFeasible⟩

end FeasibilityCounterexample

/-! ### Counterexample 3: Strict `<` inequalities in Section 3.1 -/

section StrictInequalityCounterexample

/-- Feasible interval `[0, 2] ⊂ ℝ` for the strict-inequality witness. -/
def strictIneqK : Set ℝ := Set.Icc (0 : ℝ) 2
/-- Affine criterion `f 0 x = 1 + x` on `ℝ`. -/
def strictIneqF : Fin 1 → ℝ → ℝ := fun _ x ↦ 1 + x
/-- Reference point `xref 0 = 0` in `[0, 2]`. -/
def strictIneqXref : Fin 1 → ℝ := fun _ ↦ 0
/-- Benchmark `v 0 = 1` for the strict-inequality witness. -/
def strictIneqV : Fin 1 → ℝ := fun _ ↦ 1
/-- Lipschitz constant `M 0 = 1` for the strict-inequality witness. -/
def strictIneqM : Fin 1 → ℝ := fun _ ↦ 1

/-- Membership characterization for `strictIneqK`. -/
@[simp, grind =] theorem strictIneqK_mem_iff {x : ℝ} :
    x ∈ strictIneqK ↔ x ∈ Set.Icc (0 : ℝ) 2 := Iff.rfl
/-- Evaluation rule for `strictIneqF`. -/
@[simp, grind =] theorem strictIneqF_apply (i : Fin 1) (x : ℝ) : strictIneqF i x = 1 + x := (rfl)
/-- Evaluation rule for `strictIneqXref`. -/
@[simp, grind =] theorem strictIneqXref_apply (i : Fin 1) : strictIneqXref i = 0 := (rfl)
/-- Evaluation rule for `strictIneqV`. -/
@[simp, grind =] theorem strictIneqV_apply (i : Fin 1) : strictIneqV i = 1 := (rfl)
/-- Evaluation rule for `strictIneqM`. -/
@[simp, grind =] theorem strictIneqM_apply (i : Fin 1) : strictIneqM i = 1 := (rfl)

/-- Standing assumptions hold on `strictIneqK = [0, 2]`. -/
theorem strictIneq_standing :
    strictIneqK.Nonempty ∧ IsCompact strictIneqK ∧ Convex ℝ strictIneqK ∧
      (∀ i, ∀ x ∈ strictIneqK, 0 < strictIneqF i x) ∧
      (∀ i, LipschitzWith (Real.toNNReal (strictIneqM i)) (strictIneqF i)) ∧
      (∀ i, strictIneqXref i ∈ strictIneqK) ∧
      (∀ i, strictIneqV i = strictIneqF i (strictIneqXref i)) := by
  refine ⟨⟨0, le_rfl, by norm_num⟩, isCompact_Icc, convex_Icc 0 2, fun i x hx ↦ ?_,
    fun i ↦ ?_, fun i ↦ by simp, fun i ↦ by simp⟩
  · simp only [strictIneqF_apply]; linarith [hx.1]
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [strictIneqF_apply, strictIneqM_apply, Real.coe_toNNReal _ zero_le_one, one_mul,
      Real.dist_eq, show 1 + x - (1 + y) = x - y by ring, le_refl]

/-- Case 1 (`v_i ≤ f_i(x)`): at `γ = 1, x = 1`, `(1, 1)` is `(T_2)`-feasible and `v 0 ≤ f 0 1`,
yet `f 0 1 = (1 + 1) * v 0`, falsifying `f_i(x) < (1 + γ) v_i`. -/
theorem strictIneq_case1_counterexample :
    T2Feasible strictIneqK strictIneqXref strictIneqV strictIneqM 1 1 ∧
      strictIneqV 0 ≤ strictIneqF 0 1 ∧
      strictIneqF 0 1 = (1 + 1) * strictIneqV 0 ∧
      ¬ (strictIneqF 0 1 < (1 + 1) * strictIneqV 0) := by
  rw [t2Feasible_iff]
  exact ⟨⟨by simp, by norm_num, fun _ ↦ by simp⟩, by simp, by norm_num, by norm_num⟩

/-- Case 2 (`v_i ≥ f_i(x)`): at `γ = 0, x = 0`, `(0, 0)` is `(T_2)`-feasible and `f 0 0 ≤ v 0`,
yet `f 0 0 = v 0 = (1 + 0) * v 0`, falsifying both `f_i(x) < v_i` and `v_i < (1 + γ) v_i`. -/
theorem strictIneq_case2_counterexample :
    T2Feasible strictIneqK strictIneqXref strictIneqV strictIneqM 0 0 ∧
      strictIneqF 0 0 ≤ strictIneqV 0 ∧
      strictIneqF 0 0 = strictIneqV 0 ∧
      ¬ (strictIneqF 0 0 < strictIneqV 0) ∧
      ¬ (strictIneqV 0 < (1 + 0) * strictIneqV 0) := by
  rw [t2Feasible_iff]
  exact ⟨⟨by simp, le_rfl, fun _ ↦ by simp⟩, by simp, by simp, by simp, by simp⟩

/-- Even with `0 < γ` (`γ = 1, x = 0`), `(T_2)` feasibility and `f 0 0 ≤ v 0` hold while
`f 0 0 < v 0` fails. -/
theorem strictIneq_case2_pos_gamma_counterexample :
    T2Feasible strictIneqK strictIneqXref strictIneqV strictIneqM 1 0 ∧
      strictIneqF 0 0 ≤ strictIneqV 0 ∧
      ¬ (strictIneqF 0 0 < strictIneqV 0) := by
  rw [t2Feasible_iff]
  exact ⟨⟨by simp, by norm_num, fun _ ↦ by simp⟩, by simp, by simp⟩

end StrictInequalityCounterexample

/-! ### Counterexample 4: Projection formula sign discrepancy for `clipLiteral` -/

section ProjectionSignCounterexample

/-- Single decreasing coordinate direction on `Fin 1`. -/
def projCounterDir : Fin 1 → CoordMonotonicity := fun _ ↦ .decreasing
/-- Globally positive, globally decreasing 1D function `f u = 1 + max (1 - u 0) 0`. -/
def projCounterF : (Fin 1 → ℝ) → ℝ := fun u ↦ 1 + max (1 - u 0) 0
/-- Reference point `xref = ![1]` for the projection sign counterexample. -/
def projCounterXref : Fin 1 → ℝ := fun _ ↦ 1
/-- Test point `x = ![0]` for the projection sign counterexample. -/
def projCounterX : Fin 1 → ℝ := fun _ ↦ 0

/-- Evaluation rule for `projCounterDir`. -/
@[simp, grind =] theorem projCounterDir_apply (j : Fin 1) :
    projCounterDir j = .decreasing := (rfl)
/-- Evaluation rule for `projCounterF`. -/
@[simp, grind =] theorem projCounterF_apply (u : Fin 1 → ℝ) :
    projCounterF u = 1 + max (1 - u 0) 0 := (rfl)
/-- Evaluation rule for `projCounterXref`. -/
@[simp, grind =] theorem projCounterXref_apply (j : Fin 1) : projCounterXref j = 1 := (rfl)
/-- Evaluation rule for `projCounterX`. -/
@[simp, grind =] theorem projCounterX_apply (j : Fin 1) : projCounterX j = 0 := (rfl)

/-- `projCounterF` is globally strictly positive and globally coordinatewise decreasing. -/
theorem projCounter_pos_and_mono :
    (∀ u, 0 < projCounterF u) ∧
      HasCoordMonotonicity projCounterDir Set.univ projCounterF := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [projCounterF_apply]; positivity
  · rw [hasCoordMonotonicity_iff]
    intro j x _ y _ _ hle
    rw [Subsingleton.elim j 0] at hle ⊢
    refine ⟨fun hinc ↦ by simp at hinc, fun _ ↦ ?_⟩
    simp only [projCounterF_apply]; gcongr

/-- For decreasing coordinates, `x - clipLiteral dir x xref` disagrees with `projGray dir xref x`,
exits `InGrayRegion dir xref`, and raises `f` above `f xref` (`3 > 1`). -/
theorem projCounter_literal_sign_discrepancy :
    projCounterX - clipLiteral projCounterDir projCounterX projCounterXref ≠
        projGray projCounterDir projCounterXref projCounterX ∧
      ¬ InGrayRegion projCounterDir projCounterXref
        (projCounterX - clipLiteral projCounterDir projCounterX projCounterXref) ∧
      projCounterF projCounterXref <
        projCounterF (projCounterX - clipLiteral projCounterDir projCounterX projCounterXref) ∧
      projCounterX - clipSigned projCounterDir projCounterX projCounterXref =
        projGray projCounterDir projCounterXref projCounterX := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    simp only [Pi.sub_apply, projCounterX_apply, clipLiteral_apply, projCounterDir_apply,
      projCounterXref_apply, sub_zero, max_eq_left zero_le_one, projGray_apply, zero_sub,
      max_eq_right zero_le_one] at h0
    norm_num at h0
  · rw [inGrayRegion_iff]
    intro hin
    have h0 := hin 0
    simp only [projCounterDir_apply, Pi.sub_apply, projCounterX_apply, clipLiteral_apply,
      projCounterXref_apply, sub_zero, max_eq_left zero_le_one] at h0
    norm_num at h0
  · simp [clipLiteral_apply]
  · exact (projGray_eq_sub_clipSigned projCounterDir projCounterXref projCounterX).symm

end ProjectionSignCounterexample

/-! ### Sharpness examples for `Basic.lean` (`γStar = 0` Pareto & Goal Attainment) -/

section BasicSharpness

/-- Compact convex feasible box `[0, 1]^2` for the `γStar = 0` sharpness witnesses. -/
def sharpnessK : Set (EuclideanSpace ℝ (Fin 2)) := stabilityCounterK

/-- Two strictly positive affine criteria `f_i(x) = 1 + x_i` on `sharpnessK`. -/
def sharpnessF : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ 1 + x.ofLp 0
  | 1 => fun x ↦ 1 + x.ofLp 1

/-- Benchmark vector `v = (2, 2)` for the `γStar = 0` sharpness witnesses. -/
def sharpnessV : Fin 2 → ℝ | 0 => 2 | 1 => 2
/-- Interior `(SWCM)`-optimal point `xStar = (1 / 2, 1 / 2)`. -/
noncomputable def sharpnessXStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
/-- Strictly dominating point `u = (0, 0)` in `sharpnessK`. -/
def sharpnessU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]

/-- Membership characterization for `sharpnessK`. -/
@[simp, grind =] theorem sharpnessK_mem_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sharpnessK ↔ ∀ j : Fin 2, x.ofLp j ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl
/-- Evaluation of `sharpnessF 0`. -/
@[simp, grind =] theorem sharpnessF_zero (x : EuclideanSpace ℝ (Fin 2)) :
    sharpnessF 0 x = 1 + x.ofLp 0 := (rfl)
/-- Evaluation of `sharpnessF 1`. -/
@[simp, grind =] theorem sharpnessF_one (x : EuclideanSpace ℝ (Fin 2)) :
    sharpnessF 1 x = 1 + x.ofLp 1 := (rfl)
/-- Evaluation of `sharpnessV 0`. -/
@[simp, grind =] theorem sharpnessV_zero : sharpnessV 0 = 2 := (rfl)
/-- Evaluation of `sharpnessV 1`. -/
@[simp, grind =] theorem sharpnessV_one : sharpnessV 1 = 2 := (rfl)
/-- Definitional equality for `sharpnessXStar`. -/
theorem sharpnessXStar_def : sharpnessXStar = WithLp.toLp 2 ![1 / 2, 1 / 2] := (rfl)
/-- Definitional equality for `sharpnessU`. -/
theorem sharpnessU_def : sharpnessU = WithLp.toLp 2 ![0, 0] := (rfl)

/-- Positivity of `sharpnessF` on `sharpnessK`. -/
theorem sharpness_f_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sharpnessK) (i : Fin 2) :
    0 < sharpnessF i x := by
  rw [sharpnessK_mem_iff] at hx
  induction i using fin_two_cases
  · rw [sharpnessF_zero]; linarith [(hx 0).1]
  · rw [sharpnessF_one]; linarith [(hx 1).1]

/-- `(0, (1 / 2, 1 / 2))` is `(SWCM)`-optimal because `SwcmFeasible` enforces `0 ≤ γ`. -/
theorem sharpness_isSwcmOptimal :
    IsSwcmOptimal sharpnessK sharpnessF sharpnessV 0 sharpnessXStar := by
  rw [isSwcmOptimal_iff, swcmFeasible_iff]
  refine ⟨⟨?_, le_rfl, fun i ↦ ?_⟩, fun _ _ hfeas ↦ hfeas.nonneg⟩
  · rw [sharpnessK_mem_iff]
    intro j
    induction j using fin_two_cases <;> simp [sharpnessXStar_def] <;> norm_num
  · induction i using fin_two_cases <;> simp [sharpnessXStar_def] <;> norm_num

/-- Sharpness of `0 < γStar` in `IsSwcmOptimal.isWeaklyEfficient`: at `γStar = 0`,
`sharpnessXStar` is `(SWCM)`-optimal yet NOT weakly Pareto efficient. -/
theorem sharpness_zero_not_isWeaklyEfficient :
    ¬ Multiobjective.IsWeaklyEfficient sharpnessK (fun x i ↦ sharpnessF i x) sharpnessXStar := by
  rw [Multiobjective.isWeaklyEfficient_iff]
  rintro ⟨_, hnd⟩
  have hu : sharpnessU ∈ sharpnessK := by
    rw [sharpnessK_mem_iff]
    intro j
    induction j using fin_two_cases <;> simp [sharpnessU_def]
  refine hnd sharpnessU hu fun i ↦ ?_
  induction i using fin_two_cases <;> simp [sharpnessU_def, sharpnessXStar_def]

/-- Sharpness of `0 < γStar` in `isSwcmOptimal_iff_isGoalAttainmentOptimal_of_pos`:
`GoalAttainmentFeasible` achieves negative `γ = -1 / 2` optimally at `sharpnessU`, so
`(0, sharpnessXStar)` is `(SWCM)`-optimal without being goal-attainment optimal. -/
theorem sharpness_goalAttainment_neg_gamma :
    IsGoalAttainmentOptimal sharpnessK sharpnessF sharpnessV sharpnessV (-1 / 2) sharpnessU ∧
      ¬ IsGoalAttainmentOptimal sharpnessK sharpnessF sharpnessV sharpnessV 0 sharpnessXStar := by
  have hu : sharpnessU ∈ sharpnessK := by
    rw [sharpnessK_mem_iff]
    intro j
    induction j using fin_two_cases <;> simp [sharpnessU_def]
  have hgaOpt : IsGoalAttainmentOptimal sharpnessK sharpnessF sharpnessV sharpnessV (-1 / 2)
      sharpnessU := by
    rw [isGoalAttainmentOptimal_iff]
    refine ⟨goalAttainmentFeasible_iff.mpr ⟨hu, fun i ↦ ?_⟩, fun x γ hfeas ↦ ?_⟩
    · induction i using fin_two_cases <;> simp [sharpnessU_def] <;> norm_num
    · rw [goalAttainmentFeasible_iff] at hfeas
      have h0 := hfeas.2 0
      have hx0 : 0 ≤ x.ofLp 0 := (sharpnessK_mem_iff.mp hfeas.1 0).1
      simp only [sharpnessF_zero, sharpnessV_zero] at h0
      linarith
  refine ⟨hgaOpt, fun hzero ↦ ?_⟩
  have hle : (0 : ℝ) ≤ -1 / 2 :=
    (isGoalAttainmentOptimal_iff.mp hzero).2 sharpnessU (-1 / 2)
      (isGoalAttainmentOptimal_iff.mp hgaOpt).1
  norm_num at hle

end BasicSharpness

end Papers.arxiv_2410_03023
