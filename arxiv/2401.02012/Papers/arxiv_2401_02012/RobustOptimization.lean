module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen Minch, Hung Anh Vu, Anne Marie
   Warren, "Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in Machine
   Learning", arXiv:2401.02012, https://arxiv.org/abs/2401.02012. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Robust Optimization, Inner KKT Conditions, and Linear Margin Geometry (`arXiv:2401.02012v1`)

Formalization of Sections 2.1, 2.2, and Figure 1 (`robust_opt5-1.pdf`) of Allen Minch, Hung Anh Vu,
and Anne Marie Warren, *Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in
Machine Learning* (`arXiv:2401.02012v1`, `02_01_notation.tex` and
`02_02_robust_optimization.tex`):

1. **Empirical risk (`02_01_notation.tex`, eq. `eq:bg-nonrobustOptimization`)**: `empiricalRisk`,
   `empiricalRisk_nonneg`, and `empiricalRisk_le_of_forall`.
2. **Smooth quadratic constraint equivalence (`02_02_robust_optimization.tex`, line 26)**:
   `norm_le_iff_half_sq_sub_nonpos`, `norm_eq_iff_half_sq_sub_eq_zero`, and
   `norm_lt_iff_half_sq_sub_neg`.
3. **Minimax robust optimization (`eq:bg-robustOptimization`)**: `IsAdversarialMaximizer`,
   `robustRisk`, `robustRisk_eq_of_isAdversarialMaximizer`, and `empiricalRisk_le_robustRisk`.
4. **Inner Lagrangian & KKT necessity (`eq:LagrangianTrue`, `eq:kkt`, line 27)**:
   `innerAdvLagrangian`, `hasGradientAt_innerAdvLagrangian`, `IsInnerAdvKKT`,
   `isInnerAdvKKT_of_isLocalMaxOn`, and `exists_isInnerAdvKKT_of_isAdversarialMaximizer`.
5. **Parameter gradient expansion & envelope theorem (`eq:bg-gradexpansion`, lines 38–51)**:
   `hasFDerivAt_comp_perturbation`, `gradient_comp_perturbation`, `adjoint_gradient_eq_zero_of_kkt`,
   `gradient_comp_perturbation_eq_partial_of_kkt`, and `gradient_loss_comp_perturbation_eq_of_kkt`.
6. **Linear classifier margin channel (`fig:robust`, `robust_opt5-1.pdf`)**: `signedMarginDist`,
   `abs_signedMarginDist_eq_infDist_hyperplane`, `linear_perturbation_bounds`,
   `linear_normal_perturbation_attains`, `sign_preserved_outside_margin_channel`, and
   `exists_sign_flip_inside_margin_channel`.
7. **Concrete 2D witness**: `robustOpt_fin2_witness` on `EuclideanSpace ℝ (Fin 2)`.

-/

public section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2401_02012
namespace Optimization

/-! ### 1. Empirical Risk -/

section EmpiricalRisk

/-- Empirical risk `(1 / |T|) ∑_{(x, y) ∈ T} L (g x) y` of a predictor `g : X → Y` over a
finite dataset `T : Finset (X × Y)` with loss `L : Y → Y → ℝ`. Defaults to `0` when `T = ∅`. -/
@[expose] noncomputable def empiricalRisk {X Y : Type*}
    (T : Finset (X × Y)) (g : X → Y) (L : Y → Y → ℝ) : ℝ :=
  (∑ p ∈ T, L (g p.1) p.2) / T.card

lemma empiricalRisk_def {X Y : Type*} (T : Finset (X × Y)) (g : X → Y) (L : Y → Y → ℝ) :
    empiricalRisk T g L = (∑ p ∈ T, L (g p.1) p.2) / T.card := rfl

@[simp, grind =]
lemma empiricalRisk_empty {X Y : Type*} (g : X → Y) (L : Y → Y → ℝ) :
    empiricalRisk (∅ : Finset (X × Y)) g L = 0 := by simp [empiricalRisk]

@[simp, grind =]
lemma empiricalRisk_singleton {X Y : Type*} (x : X) (y : Y) (g : X → Y) (L : Y → Y → ℝ) :
    empiricalRisk ({(x, y)} : Finset (X × Y)) g L = L (g x) y := by simp [empiricalRisk]

/-- Nonnegativity of `empiricalRisk` when `L` is nonnegative on `T`. -/
theorem empiricalRisk_nonneg {X Y : Type*} {T : Finset (X × Y)} {g : X → Y}
    {L : Y → Y → ℝ} (hL : ∀ p ∈ T, 0 ≤ L (g p.1) p.2) :
    0 ≤ empiricalRisk T g L :=
  div_nonneg (Finset.sum_nonneg hL) (Nat.cast_nonneg _)

/-- Pointwise upper bound on `empiricalRisk` over a nonempty finite dataset `T`. -/
theorem empiricalRisk_le_of_forall {X Y : Type*} {T : Finset (X × Y)} (hT : T.Nonempty)
    {g : X → Y} {L : Y → Y → ℝ} {M : ℝ} (hM : ∀ p ∈ T, L (g p.1) p.2 ≤ M) :
    empiricalRisk T g L ≤ M := by
  rw [empiricalRisk_def, div_le_iff₀ (Nat.cast_pos.mpr hT.card_pos)]
  exact (Finset.sum_le_sum hM).trans (by simp [mul_comm])

end EmpiricalRisk

/-! ### 2. Smooth Quadratic Constraint Equivalence -/

section ConstraintEquivalence

/-- Equivalence between `‖δ‖ ≤ r` and `(1 / 2) * ‖δ‖ ^ 2 - (1 / 2) * r ^ 2 ≤ 0` for `0 ≤ r`. -/
theorem norm_le_iff_half_sq_sub_nonpos {X : Type*} [NormedAddCommGroup X]
    (δ : X) {r : ℝ} (hr : 0 ≤ r) :
    ‖δ‖ ≤ r ↔ (1 / 2 : ℝ) * ‖δ‖ ^ 2 - (1 / 2 : ℝ) * r ^ 2 ≤ 0 := by
  rw [← sq_le_sq₀ (norm_nonneg δ) hr]; constructor <;> intro h <;> linarith

/-- Equivalence between `‖δ‖ = r` and `(1 / 2) * ‖δ‖ ^ 2 - (1 / 2) * r ^ 2 = 0` for `0 ≤ r`. -/
theorem norm_eq_iff_half_sq_sub_eq_zero {X : Type*} [NormedAddCommGroup X]
    (δ : X) {r : ℝ} (hr : 0 ≤ r) :
    ‖δ‖ = r ↔ (1 / 2 : ℝ) * ‖δ‖ ^ 2 - (1 / 2 : ℝ) * r ^ 2 = 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg δ) hr]; constructor <;> intro h <;> linarith

/-- Equivalence between `‖δ‖ < r` and `(1 / 2) * ‖δ‖ ^ 2 - (1 / 2) * r ^ 2 < 0` for `0 ≤ r`. -/
theorem norm_lt_iff_half_sq_sub_neg {X : Type*} [NormedAddCommGroup X]
    (δ : X) {r : ℝ} (hr : 0 ≤ r) :
    ‖δ‖ < r ↔ (1 / 2 : ℝ) * ‖δ‖ ^ 2 - (1 / 2 : ℝ) * r ^ 2 < 0 := by
  rw [← sq_lt_sq₀ (norm_nonneg δ) hr]; constructor <;> intro h <;> linarith

end ConstraintEquivalence

/-! ### 3. Minimax Robust Optimization -/

section RobustRisk

/-- Predicate stating that `δStar : X` solves `argmax_{‖δ‖ ≤ r} L (g (x + δ)) y`. -/
@[expose] def IsAdversarialMaximizer {X Y : Type*} [NormedAddCommGroup X]
    (g : X → Y) (L : Y → Y → ℝ) (x : X) (y : Y) (r : ℝ) (δStar : X) : Prop :=
  δStar ∈ Metric.closedBall 0 r ∧
    IsMaxOn (fun δ ↦ L (g (x + δ)) y) (Metric.closedBall 0 r) δStar

lemma isAdversarialMaximizer_def {X Y : Type*} [NormedAddCommGroup X]
    (g : X → Y) (L : Y → Y → ℝ) (x : X) (y : Y) (r : ℝ) (δStar : X) :
    IsAdversarialMaximizer g L x y r δStar =
      (δStar ∈ Metric.closedBall 0 r ∧
        IsMaxOn (fun δ ↦ L (g (x + δ)) y) (Metric.closedBall 0 r) δStar) := rfl

@[grind =]
lemma isAdversarialMaximizer_iff {X Y : Type*} [NormedAddCommGroup X]
    (g : X → Y) (L : Y → Y → ℝ) (x : X) (y : Y) (r : ℝ) (δStar : X) :
    IsAdversarialMaximizer g L x y r δStar ↔
      δStar ∈ Metric.closedBall 0 r ∧
        ∀ δ ∈ Metric.closedBall 0 r, L (g (x + δ)) y ≤ L (g (x + δStar)) y := Iff.rfl

namespace IsAdversarialMaximizer

variable {X Y : Type*} [NormedAddCommGroup X]
  {g : X → Y} {L : Y → Y → ℝ} {x : X} {y : Y} {r : ℝ} {δStar : X}

lemma mem_closedBall (h : IsAdversarialMaximizer g L x y r δStar) :
    δStar ∈ Metric.closedBall 0 r := h.1

lemma norm_le (h : IsAdversarialMaximizer g L x y r δStar) : ‖δStar‖ ≤ r :=
  mem_closedBall_zero_iff.mp h.1

lemma nonneg_radius (h : IsAdversarialMaximizer g L x y r δStar) : 0 ≤ r :=
  le_trans (norm_nonneg δStar) h.norm_le

lemma le_of_norm_le (h : IsAdversarialMaximizer g L x y r δStar) {δ : X} (hδ : ‖δ‖ ≤ r) :
    L (g (x + δ)) y ≤ L (g (x + δStar)) y :=
  h.2 (mem_closedBall_zero_iff.mpr hδ)

lemma le_self (h : IsAdversarialMaximizer g L x y r δStar) :
    L (g x) y ≤ L (g (x + δStar)) y := by
  have h0 := h.le_of_norm_le (by rw [norm_zero]; exact h.nonneg_radius)
  rwa [add_zero] at h0

lemma csSup_eq (h : IsAdversarialMaximizer g L x y r δStar) :
    sSup ((fun δ ↦ L (g (x + δ)) y) '' Metric.closedBall 0 r) = L (g (x + δStar)) y :=
  IsGreatest.csSup_eq ⟨⟨δStar, h.1, rfl⟩, fun _ ⟨_δ, hδ, heq⟩ ↦ heq ▸ h.2 hδ⟩

end IsAdversarialMaximizer

/-- Minimax robust empirical risk `(1 / |T|) ∑_{(x, y) ∈ T} sup_{‖δ‖ ≤ r} L (g (x + δ)) y`.
Defaults to `0` when `T = ∅` or when an inner perturbed loss image is unbounded above. -/
@[expose] noncomputable def robustRisk {X Y : Type*} [NormedAddCommGroup X]
    (T : Finset (X × Y)) (g : X → Y) (L : Y → Y → ℝ) (r : ℝ) : ℝ :=
  (∑ p ∈ T, sSup ((fun δ ↦ L (g (p.1 + δ)) p.2) '' Metric.closedBall 0 r)) / T.card

lemma robustRisk_def {X Y : Type*} [NormedAddCommGroup X]
    (T : Finset (X × Y)) (g : X → Y) (L : Y → Y → ℝ) (r : ℝ) :
    robustRisk T g L r =
      (∑ p ∈ T, sSup ((fun δ ↦ L (g (p.1 + δ)) p.2) '' Metric.closedBall 0 r)) / T.card := rfl

@[simp, grind =]
lemma robustRisk_empty {X Y : Type*} [NormedAddCommGroup X]
    (g : X → Y) (L : Y → Y → ℝ) (r : ℝ) :
    robustRisk (∅ : Finset (X × Y)) g L r = 0 := by simp [robustRisk]

@[simp, grind =]
lemma robustRisk_singleton {X Y : Type*} [NormedAddCommGroup X]
    (x : X) (y : Y) (g : X → Y) (L : Y → Y → ℝ) (r : ℝ) :
    robustRisk ({(x, y)} : Finset (X × Y)) g L r =
      sSup ((fun δ ↦ L (g (x + δ)) y) '' Metric.closedBall 0 r) := by simp [robustRisk]

/-- When `δMap p.1 p.2` solves the inner maximization problem for every `(x, y) ∈ T`,
`robustRisk` equals `(1 / |T|) ∑_{(x, y) ∈ T} L (g (x + δMap x y)) y`. -/
theorem robustRisk_eq_of_isAdversarialMaximizer {X Y : Type*} [NormedAddCommGroup X]
    {T : Finset (X × Y)} {g : X → Y} {L : Y → Y → ℝ} {r : ℝ} (δMap : X → Y → X)
    (hMax : ∀ p ∈ T, IsAdversarialMaximizer g L p.1 p.2 r (δMap p.1 p.2)) :
    robustRisk T g L r = (∑ p ∈ T, L (g (p.1 + δMap p.1 p.2)) p.2) / T.card := by
  rw [robustRisk_def]
  exact congrArg (· / (T.card : ℝ)) (Finset.sum_congr rfl fun p hp ↦ (hMax p hp).csSup_eq)

/-- Upper bound on `robustRisk` when every sample in a nonempty dataset `T` admits an
adversarial maximizer with worst-case loss at most `M`. -/
theorem robustRisk_le_of_isAdversarialMaximizer {X Y : Type*} [NormedAddCommGroup X]
    {T : Finset (X × Y)} (hT : T.Nonempty) {g : X → Y} {L : Y → Y → ℝ} {r M : ℝ}
    (hMax : ∀ p ∈ T, ∃ δStar,
      IsAdversarialMaximizer g L p.1 p.2 r δStar ∧ L (g (p.1 + δStar)) p.2 ≤ M) :
    robustRisk T g L r ≤ M := by
  rw [robustRisk_def, div_le_iff₀ (Nat.cast_pos.mpr hT.card_pos)]
  refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  obtain ⟨δStar, hmax, hle⟩ := hMax p hp
  exact hmax.csSup_eq.le.trans hle

/-- Empirical risk is bounded above by robust risk for `0 ≤ r` whenever each sample's inner
perturbed loss image on `closedBall 0 r` is bounded above. -/
theorem empiricalRisk_le_robustRisk {X Y : Type*} [NormedAddCommGroup X]
    (T : Finset (X × Y)) (g : X → Y) (L : Y → Y → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hbdd : ∀ p ∈ T, BddAbove ((fun δ ↦ L (g (p.1 + δ)) p.2) '' Metric.closedBall 0 r)) :
    empiricalRisk T g L ≤ robustRisk T g L r := by
  rw [empiricalRisk_def, robustRisk_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp ↦ ?_) (Nat.cast_nonneg _)
  simpa using le_csSup (hbdd p hp) ⟨0, Metric.mem_closedBall_self hr, rfl⟩

/-- Empirical risk is bounded above by robust risk whenever every sample in `T` admits an
inner adversarial maximizer. -/
theorem empiricalRisk_le_robustRisk_of_isAdversarialMaximizer
    {X Y : Type*} [NormedAddCommGroup X] (T : Finset (X × Y)) (g : X → Y)
    (L : Y → Y → ℝ) (r : ℝ)
    (hMax : ∀ p ∈ T, ∃ δStar, IsAdversarialMaximizer g L p.1 p.2 r δStar) :
    empiricalRisk T g L ≤ robustRisk T g L r := by
  rw [empiricalRisk_def, robustRisk_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp ↦ ?_) (Nat.cast_nonneg _)
  obtain ⟨δStar, hmax⟩ := hMax p hp
  rw [hmax.csSup_eq]; exact hmax.le_self

end RobustRisk

/-! ### 4. Inner Lagrangian and KKT Conditions -/

section InnerKKT

private lemma hasGradientAt_half_norm_sq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (x : X) :
    HasGradientAt (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  ring

/-- Inner minimization Lagrangian
`Lcal(δ, λ) = -loss δ + λ * ((1 / 2) * ‖δ‖ ^ 2 - (1 / 2) * r ^ 2)`. -/
@[expose] noncomputable def innerAdvLagrangian {X : Type*} [NormedAddCommGroup X]
    (loss : X → ℝ) (r : ℝ) (δ : X) (lam : ℝ) : ℝ :=
  -loss δ + lam * ((1 / 2 : ℝ) * ‖δ‖ ^ 2 - (1 / 2 : ℝ) * r ^ 2)

lemma innerAdvLagrangian_def {X : Type*} [NormedAddCommGroup X]
    (loss : X → ℝ) (r : ℝ) (δ : X) (lam : ℝ) :
    innerAdvLagrangian loss r δ lam =
      -loss δ + lam * ((1 / 2 : ℝ) * ‖δ‖ ^ 2 - (1 / 2 : ℝ) * r ^ 2) := rfl

@[simp, grind =]
lemma innerAdvLagrangian_zero_lam {X : Type*} [NormedAddCommGroup X]
    (loss : X → ℝ) (r : ℝ) (δ : X) :
    innerAdvLagrangian loss r δ 0 = -loss δ := by simp [innerAdvLagrangian]

/-- Riesz gradient of `δ ↦ innerAdvLagrangian loss r δ lam` at `δ` is `-g + lam • δ`. -/
theorem hasGradientAt_innerAdvLagrangian {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {loss : X → ℝ} {g δ : X}
    (hloss : HasGradientAt loss g δ) (r lam : ℝ) :
    HasGradientAt (fun z ↦ innerAdvLagrangian loss r z lam) (-g + lam • δ) δ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcon : HasFDerivAt (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * r ^ 2)
      (InnerProductSpace.toDual ℝ X δ) δ :=
    (hasGradientAt_half_norm_sq δ).hasFDerivAt.sub_const ((1 / 2 : ℝ) * r ^ 2)
  refine (hloss.hasFDerivAt.neg.add (hcon.const_mul lam)).congr_fderiv ?_
  ext v
  simp only [add_apply, neg_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    inner_add_left, inner_neg_left, inner_smul_left, conj_trivial, smul_eq_mul]

/-- Gradient formula for `innerAdvLagrangian` in a real Hilbert space. -/
theorem gradient_innerAdvLagrangian {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {loss : X → ℝ} {δ : X}
    (hloss : DifferentiableAt ℝ loss δ) (r lam : ℝ) :
    gradient (fun z ↦ innerAdvLagrangian loss r z lam) δ = -gradient loss δ + lam • δ :=
  (hasGradientAt_innerAdvLagrangian hloss.hasGradientAt r lam).gradient

/-- First-order Karush–Kuhn–Tucker optimality conditions for the inner adversarial maximization
problem over `‖δ‖ ≤ r`. -/
@[expose]
def IsInnerAdvKKT {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (loss : X → ℝ) (r : ℝ) (δ : X) (lam : ℝ) : Prop :=
  DifferentiableAt ℝ loss δ ∧ -gradient loss δ + lam • δ = 0 ∧ ‖δ‖ ≤ r ∧ 0 ≤ lam ∧
    lam * (‖δ‖ - r) = 0

lemma isInnerAdvKKT_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (loss : X → ℝ) (r : ℝ) (δ : X) (lam : ℝ) :
    IsInnerAdvKKT loss r δ lam =
      (DifferentiableAt ℝ loss δ ∧ -gradient loss δ + lam • δ = 0 ∧ ‖δ‖ ≤ r ∧ 0 ≤ lam ∧
        lam * (‖δ‖ - r) = 0) := rfl

@[grind =]
lemma isInnerAdvKKT_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (loss : X → ℝ) (r : ℝ) (δ : X) (lam : ℝ) :
    IsInnerAdvKKT loss r δ lam ↔
      DifferentiableAt ℝ loss δ ∧ -gradient loss δ + lam • δ = 0 ∧ ‖δ‖ ≤ r ∧ 0 ≤ lam ∧
        lam * (‖δ‖ - r) = 0 := Iff.rfl

namespace IsInnerAdvKKT

section Accessors

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {loss : X → ℝ} {r : ℝ} {δ : X} {lam : ℝ}

lemma differentiableAt (h : IsInnerAdvKKT loss r δ lam) : DifferentiableAt ℝ loss δ := h.1
lemma stationarity (h : IsInnerAdvKKT loss r δ lam) : -gradient loss δ + lam • δ = 0 := h.2.1
lemma primal_feas (h : IsInnerAdvKKT loss r δ lam) : ‖δ‖ ≤ r := h.2.2.1
lemma dual_feas (h : IsInnerAdvKKT loss r δ lam) : 0 ≤ lam := h.2.2.2.1
lemma compl_slackness (h : IsInnerAdvKKT loss r δ lam) : lam * (‖δ‖ - r) = 0 := h.2.2.2.2

lemma norm_eq_of_lam_pos (h : IsInnerAdvKKT loss r δ lam) (hlam : 0 < lam) : ‖δ‖ = r := by
  rcases mul_eq_zero.mp h.compl_slackness with h0 | hsub
  · exact absurd h0 hlam.ne'
  · exact sub_eq_zero.mp hsub

end Accessors

private lemma compl_slackness_half_sq_iff {X : Type*} [NormedAddCommGroup X]
    {r : ℝ} (hr : 0 ≤ r) (δ : X) (lam : ℝ) :
    lam * ((1 / 2 : ℝ) * ‖δ‖ ^ 2 - (1 / 2 : ℝ) * r ^ 2) = 0 ↔ lam * (‖δ‖ - r) = 0 := by
  rw [mul_eq_zero, mul_eq_zero, sub_eq_zero (a := ‖δ‖), ← norm_eq_iff_half_sq_sub_eq_zero δ hr]

lemma compl_slackness_half_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {loss : X → ℝ} {r : ℝ} {δ : X} {lam : ℝ}
    (h : IsInnerAdvKKT loss r δ lam) :
    lam * ((1 / 2 : ℝ) * ‖δ‖ ^ 2 - (1 / 2 : ℝ) * r ^ 2) = 0 :=
  (compl_slackness_half_sq_iff (le_trans (norm_nonneg δ) h.primal_feas) δ lam).mpr
    h.compl_slackness

end IsInnerAdvKKT

end InnerKKT

/-! ### 5. First-Order KKT Necessity for Inner Maximization -/

section InnerKKTNecessity

private lemma inner_gradient_neg_self_nonpos
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {loss : X → ℝ} {r : ℝ} {δStar : X} (hr : 0 < r) (heq : ‖δStar‖ = r)
    (hdiff : DifferentiableAt ℝ loss δStar)
    (hmax : IsLocalMaxOn loss (Metric.closedBall 0 r) δStar) :
    ⟪gradient loss δStar, -δStar⟫_ℝ ≤ 0 := by
  let c : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)
  let d : ℕ → X := fun n ↦ (n + 1 : ℝ)⁻¹ • (-δStar)
  have hd₀ : Tendsto d atTop (𝓝 0) := by
    have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [d] using hcast.inv_tendsto_atTop.smul_const (-δStar)
  have hd : ∀ᶠ n : ℕ in atTop, δStar + d n ∈ Metric.closedBall 0 r := by
    refine Eventually.of_forall fun n ↦ ?_
    rw [mem_closedBall_zero_iff]
    have hrew : δStar + d n = (1 - (n + 1 : ℝ)⁻¹) • δStar := by
      dsimp only [d]; rw [smul_neg, sub_smul, one_smul, sub_eq_add_neg]
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    rw [hrew, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))),
      heq]
    nlinarith [inv_pos.mpr hn_pos]
  have hcd : Tendsto (fun n : ℕ ↦ c n • d n) atTop (𝓝 (-δStar)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    dsimp only [c, d]; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hlim : Tendsto (fun n : ℕ ↦ c n • (loss (δStar + d n) - loss δStar)) atTop
      (𝓝 ⟪gradient loss δStar, -δStar⟫_ℝ) := by
    simpa [InnerProductSpace.toDual_apply_apply] using
      hdiff.hasGradientAt.hasFDerivAt.hasFDerivWithinAt.lim hd₀ hd hcd
  have htend_ball : Tendsto (fun n : ℕ ↦ δStar + d n) atTop (𝓝[Metric.closedBall 0 r] δStar) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hd₀, hd⟩
  exact le_of_tendsto hlim (by
    filter_upwards [htend_ball.eventually hmax] with n hn
    exact smul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hn))

/-- First-order KKT necessity for local maxima of a differentiable loss on `closedBall 0 r`
(`0 < r`) in a real Hilbert space. -/
theorem isInnerAdvKKT_of_isLocalMaxOn {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {loss : X → ℝ} {r : ℝ} {δStar : X}
    (hr : 0 < r) (hmem : δStar ∈ Metric.closedBall 0 r)
    (hdiff : DifferentiableAt ℝ loss δStar)
    (hmax : IsLocalMaxOn loss (Metric.closedBall 0 r) δStar) :
    ∃ lam, IsInnerAdvKKT loss r δStar lam := by
  have hnorm_le : ‖δStar‖ ≤ r := mem_closedBall_zero_iff.mp hmem
  rcases lt_or_eq_of_le hnorm_le with hlt | heq
  · have hnhds : Metric.closedBall (0 : X) r ∈ 𝓝 δStar :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))
        Metric.ball_subset_closedBall
    have hloc : IsLocalMax loss δStar := by
      rwa [IsLocalMaxOn, nhdsWithin_eq_nhds.mpr hnhds] at hmax
    have hg0 : gradient loss δStar = 0 := (InnerProductSpace.toDual ℝ X).injective
      (by simpa using hloc.hasFDerivAt_eq_zero hdiff.hasGradientAt.hasFDerivAt)
    exact ⟨0, hdiff, by simp [hg0], hnorm_le, le_rfl, zero_mul _⟩
  · set g := gradient loss δStar
    set lam := ⟪g, δStar⟫_ℝ / r ^ 2
    have hinner_neg : ⟪g, -δStar⟫_ℝ ≤ 0 := inner_gradient_neg_self_nonpos hr heq hdiff hmax
    have hlam_nonneg : 0 ≤ lam := by
      rw [inner_neg_right] at hinner_neg; exact div_nonneg (by linarith) (sq_nonneg r)
    set w := g - lam • δStar
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    have hw_orth : ⟪δStar, w⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, heq, real_inner_comm]
      dsimp only [lam]; field_simp; ring
    set c := ‖w‖ ^ 2 / r ^ 2
    let eta : ℝ → X := fun t ↦ (1 - c * t ^ 2) • δStar + t • w
    have heta0 : eta 0 = δStar := by simp [eta]
    have heta_ball : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), eta t ∈ Metric.closedBall 0 r := by
      have hcont : ContinuousAt (fun t : ℝ ↦ c * t ^ 2) 0 := by fun_prop
      filter_upwards [hcont.eventually (gt_mem_nhds (show c * (0 : ℝ) ^ 2 < 1 by simp))]
        with t ht
      rw [mem_closedBall_zero_iff]
      refine le_of_sq_le_sq ?_ hr.le
      rw [← real_inner_self_eq_norm_sq]
      have hexp : ⟪eta t, eta t⟫_ℝ = (1 - c * t ^ 2) ^ 2 * ⟪δStar, δStar⟫_ℝ +
          2 * (1 - c * t ^ 2) * t * ⟪δStar, w⟫_ℝ + t ^ 2 * ⟪w, w⟫_ℝ := by
        simp only [eta, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial]
        rw [real_inner_comm w δStar]; ring
      rw [hexp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, heq, hw_orth]
      have hid : (1 - c * t ^ 2) ^ 2 * r ^ 2 + 2 * (1 - c * t ^ 2) * t * 0 + t ^ 2 * ‖w‖ ^ 2 =
          r ^ 2 - t ^ 2 * ‖w‖ ^ 2 * (1 - c * t ^ 2) := by
        dsimp only [c]; field_simp; ring
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖w‖)) (sub_nonneg.mpr ht.le)]
    have heta_fderiv : HasFDerivAt eta ((ContinuousLinearMap.id ℝ ℝ).smulRight w) 0 := by
      have hpoly : HasFDerivAt (fun t : ℝ ↦ 1 - c * t ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
        simpa using (((hasFDerivAt_id (0 : ℝ)).pow 2).const_mul c).const_sub 1
      have h1 : HasFDerivAt (fun t : ℝ ↦ (1 - c * t ^ 2) • δStar) (0 : ℝ →L[ℝ] X) 0 := by
        simpa using hpoly.smul_const δStar
      exact (h1.fun_add ((hasFDerivAt_id (0 : ℝ)).smul_const w)).congr_fderiv (by rw [zero_add])
    have htend_eta : Tendsto eta (𝓝 (0 : ℝ)) (𝓝[Metric.closedBall 0 r] δStar) :=
      tendsto_nhdsWithin_iff.mpr ⟨heta0 ▸ heta_fderiv.continuousAt, heta_ball⟩
    have hloc_eta : IsLocalMax (fun t : ℝ ↦ loss (eta t)) 0 := by
      simpa [IsLocalMax, IsMaxFilter, heta0] using htend_eta.eventually hmax
    have hcomp_eta : HasDerivAt (fun t : ℝ ↦ loss (eta t)) ⟪g, w⟫_ℝ 0 := by
      have hf : HasFDerivAt loss (InnerProductSpace.toDual ℝ X g) (eta 0) :=
        heta0 ▸ hdiff.hasGradientAt.hasFDerivAt
      refine (hf.comp 0 heta_fderiv).hasDerivAt.congr_deriv ?_
      simp [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    have hgw_zero : ⟪g, w⟫_ℝ = 0 := hloc_eta.hasDerivAt_eq_zero hcomp_eta
    have hw_zero : w = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
      calc
        ⟪w, w⟫_ℝ = ⟪g, w⟫_ℝ - lam * ⟪δStar, w⟫_ℝ := by
          simp only [w, inner_sub_left, inner_smul_left, conj_trivial]
        _ = 0 := by rw [hgw_zero, hw_orth, mul_zero, sub_zero]
    have hstat : -g + lam • δStar = 0 := by
      have hgw : g = lam • δStar := sub_eq_zero.mp hw_zero; rw [hgw, neg_add_cancel]
    exact ⟨lam, hdiff, hstat, hnorm_le, hlam_nonneg, by rw [heq, sub_self, mul_zero]⟩

/-- Every differentiable inner adversarial maximizer `δStar` of `L (f θ (x + ·)) y` on
`closedBall 0 r` (`0 < r`) satisfies `IsInnerAdvKKT`. -/
theorem exists_isInnerAdvKKT_of_isAdversarialMaximizer
    {Θ X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (f : Θ → X → Y) (L : Y → Y → ℝ) (θ : Θ) (x : X) (y : Y) {r : ℝ} (hr : 0 < r)
    {δStar : X} (hmax : IsAdversarialMaximizer (f θ) L x y r δStar)
    (hdiff : DifferentiableAt ℝ (fun δ ↦ L (f θ (x + δ)) y) δStar) :
    ∃ lam, IsInnerAdvKKT (fun δ ↦ L (f θ (x + δ)) y) r δStar lam :=
  isInnerAdvKKT_of_isLocalMaxOn hr hmax.mem_closedBall hdiff (hmax.2.filter_mono inf_le_right)

end InnerKKTNecessity

/-! ### 6. Total Parameter Gradient Expansion and Envelope Theorem -/

section EnvelopeTheorem

/-- Chain-rule Fréchet derivative expansion for `θ ↦ Φ θ (δMap θ)` at `θ₀` into partial
parameter derivative plus inner perturbation composition. -/
theorem hasFDerivAt_comp_perturbation
    {Θ X : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : Θ → X → ℝ} {δMap : Θ → X} {θ₀ : Θ}
    {D : Θ × X →L[ℝ] ℝ} {Dδ : Θ →L[ℝ] X}
    (hΦ : HasFDerivAt (Function.uncurry Φ) D (θ₀, δMap θ₀))
    (hδ : HasFDerivAt δMap Dδ θ₀) :
    HasFDerivAt (fun θ ↦ Φ θ (δMap θ))
      (D.comp (ContinuousLinearMap.inl ℝ Θ X) +
        (D.comp (ContinuousLinearMap.inr ℝ Θ X)).comp Dδ) θ₀ := by
  refine (hΦ.comp θ₀ ((hasFDerivAt_id θ₀).prodMk hδ)).congr_fderiv ?_
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [← map_add]; simp

/-- Hilbert-space gradient expansion for `θ ↦ Φ θ (δMap θ)` at `θ₀`. -/
theorem gradient_comp_perturbation
    {Θ X : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {Φ : Θ → X → ℝ} {δMap : Θ → X} {θ₀ : Θ}
    {D : Θ × X →L[ℝ] ℝ} {Dδ : Θ →L[ℝ] X}
    (hΦ : HasFDerivAt (Function.uncurry Φ) D (θ₀, δMap θ₀))
    (hδ : HasFDerivAt δMap Dδ θ₀) :
    gradient (fun θ ↦ Φ θ (δMap θ)) θ₀ =
      gradient (fun θ ↦ Φ θ (δMap θ₀)) θ₀ +
        ContinuousLinearMap.adjoint Dδ (gradient (fun δ ↦ Φ θ₀ δ) (δMap θ₀)) := by
  have hinl : ContinuousLinearMap.inl ℝ Θ X =
      (ContinuousLinearMap.id ℝ Θ).prod (0 : Θ →L[ℝ] X) := rfl
  have hinr : ContinuousLinearMap.inr ℝ Θ X =
      (0 : X →L[ℝ] Θ).prod (ContinuousLinearMap.id ℝ X) := rfl
  have hfst : HasFDerivAt (fun θ ↦ Φ θ (δMap θ₀))
      (D.comp (ContinuousLinearMap.inl ℝ Θ X)) θ₀ := by
    rw [hinl]
    exact hΦ.comp θ₀
      ((hasFDerivAt_id (𝕜 := ℝ) θ₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) (δMap θ₀) θ₀))
  have hsnd : HasFDerivAt (fun δ ↦ Φ θ₀ δ)
      (D.comp (ContinuousLinearMap.inr ℝ Θ X)) (δMap θ₀) := by
    rw [hinr]
    exact hΦ.comp (δMap θ₀)
      ((hasFDerivAt_const (𝕜 := ℝ) θ₀ (δMap θ₀)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (δMap θ₀)))
  have hgrad_fst : InnerProductSpace.toDual ℝ Θ (gradient (fun θ ↦ Φ θ (δMap θ₀)) θ₀) =
      D.comp (ContinuousLinearMap.inl ℝ Θ X) :=
    hfst.differentiableAt.hasGradientAt.hasFDerivAt.unique hfst
  have hgrad_snd : InnerProductSpace.toDual ℝ X (gradient (fun δ ↦ Φ θ₀ δ) (δMap θ₀)) =
      D.comp (ContinuousLinearMap.inr ℝ Θ X) :=
    hsnd.differentiableAt.hasGradientAt.hasFDerivAt.unique hsnd
  have htotal : HasGradientAt (fun θ ↦ Φ θ (δMap θ))
      (gradient (fun θ ↦ Φ θ (δMap θ₀)) θ₀ +
        ContinuousLinearMap.adjoint Dδ (gradient (fun δ ↦ Φ θ₀ δ) (δMap θ₀))) θ₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_comp_perturbation hΦ hδ).congr_fderiv ?_
    ext u
    simp only [add_apply, InnerProductSpace.toDual_apply_apply, inner_add_left]
    rw [← hgrad_fst, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ← hgrad_snd, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  exact htotal.gradient

/-- Under local primal feasibility `‖δMap θ‖ ≤ r` near `θ₀` and inner KKT optimality of
`δMap θ₀`, the envelope-theorem second term `Dδ.adjoint (gradient loss (δMap θ₀))` vanishes. -/
theorem adjoint_gradient_eq_zero_of_kkt
    {Θ X : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {loss : X → ℝ} {δMap : Θ → X} {θ₀ : Θ} {Dδ : Θ →L[ℝ] X}
    (hδ : HasFDerivAt δMap Dδ θ₀) {r : ℝ} (hr : 0 ≤ r)
    (hfeas : ∀ᶠ θ in 𝓝 θ₀, ‖δMap θ‖ ≤ r)
    (hkkt : ∃ lam, IsInnerAdvKKT loss r (δMap θ₀) lam) :
    ContinuousLinearMap.adjoint Dδ (gradient loss (δMap θ₀)) = 0 := by
  obtain ⟨lam, hK⟩ := hkkt
  rw [neg_add_eq_zero.mp hK.stationarity, map_smul]
  rcases eq_or_lt_of_le hK.dual_feas with rfl | hlam_pos
  · simp
  · have hnorm_eq : ‖δMap θ₀‖ = r := hK.norm_eq_of_lam_pos hlam_pos
    have hloc_max : IsLocalMax (fun θ ↦ (1 / 2 : ℝ) * ‖δMap θ‖ ^ 2) θ₀ := by
      filter_upwards [hfeas] with θ hθ
      have hsq : ‖δMap θ‖ ^ 2 ≤ ‖δMap θ₀‖ ^ 2 :=
        hnorm_eq ▸ (sq_le_sq₀ (norm_nonneg (δMap θ)) hr).mpr hθ
      linarith
    have hfderiv_zero := hloc_max.hasFDerivAt_eq_zero
      ((hasGradientAt_half_norm_sq (δMap θ₀)).hasFDerivAt.comp θ₀ hδ)
    have hadj_zero : ContinuousLinearMap.adjoint Dδ (δMap θ₀) = 0 := by
      refine ext_inner_right ℝ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      simpa [InnerProductSpace.toDual_apply_apply] using DFunLike.congr_fun hfderiv_zero u
    rw [hadj_zero, smul_zero]

/-- Envelope theorem for inner KKT perturbations: when `δMap θ` stays feasible near `θ₀` and
`δMap θ₀` satisfies `IsInnerAdvKKT`, the total parameter gradient reduces to the partial
parameter gradient `gradient (fun θ ↦ Φ θ (δMap θ₀)) θ₀`. -/
theorem gradient_comp_perturbation_eq_partial_of_kkt
    {Θ X : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {Φ : Θ → X → ℝ} {δMap : Θ → X} {θ₀ : Θ}
    {D : Θ × X →L[ℝ] ℝ} {Dδ : Θ →L[ℝ] X}
    (hΦ : HasFDerivAt (Function.uncurry Φ) D (θ₀, δMap θ₀))
    (hδ : HasFDerivAt δMap Dδ θ₀) {r : ℝ} (hr : 0 ≤ r)
    (hfeas : ∀ᶠ θ in 𝓝 θ₀, ‖δMap θ‖ ≤ r)
    (hkkt : ∃ lam, IsInnerAdvKKT (Φ θ₀) r (δMap θ₀) lam) :
    gradient (fun θ ↦ Φ θ (δMap θ)) θ₀ =
      gradient (fun θ ↦ Φ θ (δMap θ₀)) θ₀ := by
  rw [gradient_comp_perturbation hΦ hδ,
    adjoint_gradient_eq_zero_of_kkt hδ hr hfeas hkkt, add_zero]

/-- Parameter gradient expansion for `θ ↦ L (f θ (x + δMap θ)) y` (`eq:bg-gradexpansion`) and its
reduction to `Df.adjoint gL` under inner KKT optimality. -/
theorem gradient_loss_comp_perturbation_eq_of_kkt
    {Θ X Y : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : Θ → X → Y} {L : Y → Y → ℝ} {x : X} {y : Y} {δMap : Θ → X} {θ₀ : Θ}
    {D : Θ × X →L[ℝ] ℝ} {Df : Θ →L[ℝ] Y} {Dδ : Θ →L[ℝ] X} {gL : Y}
    (hΦ : HasFDerivAt (fun p : Θ × X ↦ L (f p.1 (x + p.2)) y) D (θ₀, δMap θ₀))
    (hf : HasFDerivAt (fun θ ↦ f θ (x + δMap θ₀)) Df θ₀)
    (hL : HasGradientAt (fun yHat ↦ L yHat y) gL (f θ₀ (x + δMap θ₀)))
    (hδ : HasFDerivAt δMap Dδ θ₀) {r : ℝ} (hr : 0 ≤ r)
    (hfeas : ∀ᶠ θ in 𝓝 θ₀, ‖δMap θ‖ ≤ r)
    (hkkt : ∃ lam, IsInnerAdvKKT (fun δ ↦ L (f θ₀ (x + δ)) y) r (δMap θ₀) lam) :
    gradient (fun θ ↦ L (f θ (x + δMap θ)) y) θ₀ = ContinuousLinearMap.adjoint Df gL := by
  rw [gradient_comp_perturbation_eq_partial_of_kkt (Φ := fun θ δ ↦ L (f θ (x + δ)) y)
    hΦ hδ hr hfeas hkkt]
  have hpart : HasGradientAt (fun θ ↦ L (f θ (x + δMap θ₀)) y)
      (ContinuousLinearMap.adjoint Df gL) θ₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hL.hasFDerivAt.comp θ₀ hf).congr_fderiv ?_
    ext u
    simp [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
  exact hpart.gradient

end EnvelopeTheorem

/-! ### 7. Linear Classifier Margin Channel and Normal Perturbation -/

section MarginChannel

/-- Signed Euclidean margin distance `(⟪w, z⟫_ℝ + b) / ‖w‖` from `z` to `{u | ⟪w, u⟫_ℝ + b = 0}`.
Defaults to `0` if `w = 0`. -/
@[expose]
noncomputable def signedMarginDist {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (w : X) (b : ℝ) (z : X) : ℝ :=
  (⟪w, z⟫_ℝ + b) / ‖w‖

lemma signedMarginDist_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (w : X) (b : ℝ) (z : X) :
    signedMarginDist w b z = (⟪w, z⟫_ℝ + b) / ‖w‖ := rfl

@[simp]
lemma signedMarginDist_zero_left {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : ℝ) (z : X) : signedMarginDist (0 : X) b z = 0 := by simp [signedMarginDist]

@[simp]
lemma abs_signedMarginDist {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (w : X) (b : ℝ) (z : X) :
    |signedMarginDist w b z| = |⟪w, z⟫_ℝ + b| / ‖w‖ := by
  rw [signedMarginDist_def, abs_div, abs_of_nonneg (norm_nonneg w)]

/-- For `w ≠ 0`, `|⟪w, z⟫_ℝ + b| / ‖w‖` equals `Metric.infDist z {u | ⟪w, u⟫_ℝ + b = 0}`. -/
theorem abs_signedMarginDist_eq_infDist_hyperplane
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {w : X} (hw : w ≠ 0) (b : ℝ) (z : X) :
    |⟪w, z⟫_ℝ + b| / ‖w‖ = Metric.infDist z {u | ⟪w, u⟫_ℝ + b = 0} := by
  set H : Set X := {u | ⟪w, u⟫_ℝ + b = 0}
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hH_ne : H.Nonempty := ⟨(-b / ‖w‖ ^ 2) • w, by
    rw [Set.mem_ofPred_eq, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hw_pos.ne']; ring⟩
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hH_ne).mpr fun u hu ↦ ?_
    rw [Set.mem_ofPred_eq] at hu
    have hdiff : ⟪w, z⟫_ℝ + b = ⟪w, z - u⟫_ℝ := by rw [inner_sub_right]; linarith
    have hcs : |⟪w, z⟫_ℝ + b| ≤ ‖w‖ * dist z u := by
      rw [hdiff, dist_eq_norm]; exact abs_real_inner_le_norm w (z - u)
    exact (div_le_iff₀ hw_pos).mpr (by simpa [mul_comm] using hcs)
  · set uStar : X := z - ((⟪w, z⟫_ℝ + b) / ‖w‖ ^ 2) • w
    have huStar : uStar ∈ H := by
      rw [Set.mem_ofPred_eq, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hw_pos.ne']; ring
    have hdist : dist z uStar = |⟪w, z⟫_ℝ + b| / ‖w‖ := by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (sq_nonneg ‖w‖)]
      field_simp [hw_pos.ne']
    exact hdist ▸ Metric.infDist_le_dist_of_mem huStar

/-- Distance-to-hyperplane formula in terms of `|signedMarginDist w b z|` for `w ≠ 0`. -/
theorem abs_signedMarginDist_eq_infDist
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {w : X} (hw : w ≠ 0) (b : ℝ) (z : X) :
    |signedMarginDist w b z| = Metric.infDist z {u | ⟪w, u⟫_ℝ + b = 0} := by
  rw [abs_signedMarginDist, abs_signedMarginDist_eq_infDist_hyperplane hw b z]

/-- Sharp two-sided bounds on `⟪w, z + δ⟫_ℝ + b` over all perturbations `‖δ‖ ≤ r`. -/
theorem linear_perturbation_bounds {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (w : X) (b : ℝ) (z δ : X) {r : ℝ} (hδ : ‖δ‖ ≤ r) :
    ⟪w, z⟫_ℝ + b - r * ‖w‖ ≤ ⟪w, z + δ⟫_ℝ + b ∧
      ⟪w, z + δ⟫_ℝ + b ≤ ⟪w, z⟫_ℝ + b + r * ‖w‖ := by
  have habs : |⟪w, δ⟫_ℝ| ≤ r * ‖w‖ :=
    (abs_real_inner_le_norm w δ).trans
      ((mul_le_mul_of_nonneg_left hδ (norm_nonneg w)).trans_eq (mul_comm _ _))
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  rw [inner_add_right]; constructor <;> linarith

/-- Perturbations along `±(r / ‖w‖) • w` have norm `r` and attain the extremal linear scores
`⟪w, z⟫_ℝ + b ± r * ‖w‖` on `closedBall 0 r`. -/
theorem linear_normal_perturbation_attains
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {w : X} (hw : w ≠ 0) (b : ℝ) (z : X) {r : ℝ} (hr : 0 ≤ r) :
    let δPos : X := (r / ‖w‖) • w
    let δNeg : X := -(r / ‖w‖) • w
    ‖δPos‖ = r ∧ ⟪w, z + δPos⟫_ℝ + b = ⟪w, z⟫_ℝ + b + r * ‖w‖ ∧
      IsMaxOn (fun δ ↦ ⟪w, z + δ⟫_ℝ + b) (Metric.closedBall 0 r) δPos ∧
    ‖δNeg‖ = r ∧ ⟪w, z + δNeg⟫_ℝ + b = ⟪w, z⟫_ℝ + b - r * ‖w‖ ∧
      IsMinOn (fun δ ↦ ⟪w, z + δ⟫_ℝ + b) (Metric.closedBall 0 r) δNeg := by
  intro δPos δNeg
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnorm_pos : ‖δPos‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hw_pos.le), div_mul_cancel₀ r hw_pos.ne']
  have hnorm_neg : ‖δNeg‖ = r := by
    have hneg : δNeg = -δPos := by simp [δPos, δNeg]
    rw [hneg, norm_neg, hnorm_pos]
  have hval_pos : ⟪w, z + δPos⟫_ℝ + b = ⟪w, z⟫_ℝ + b + r * ‖w‖ := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hw_pos.ne']; ring
  have hval_neg : ⟪w, z + δNeg⟫_ℝ + b = ⟪w, z⟫_ℝ + b - r * ‖w‖ := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hw_pos.ne']; ring
  have hmax_pos : IsMaxOn (fun δ ↦ ⟪w, z + δ⟫_ℝ + b) (Metric.closedBall 0 r) δPos := fun δ hδ ↦ by
    change ⟪w, z + δ⟫_ℝ + b ≤ ⟪w, z + δPos⟫_ℝ + b
    rw [hval_pos]; exact (linear_perturbation_bounds w b z δ (mem_closedBall_zero_iff.mp hδ)).2
  have hmin_neg : IsMinOn (fun δ ↦ ⟪w, z + δ⟫_ℝ + b) (Metric.closedBall 0 r) δNeg := fun δ hδ ↦ by
    change ⟪w, z + δNeg⟫_ℝ + b ≤ ⟪w, z + δ⟫_ℝ + b
    rw [hval_neg]; exact (linear_perturbation_bounds w b z δ (mem_closedBall_zero_iff.mp hδ)).1
  exact ⟨hnorm_pos, hval_pos, hmax_pos, hnorm_neg, hval_neg, hmin_neg⟩

/-- Points strictly outside the margin channel (`r < |signedMarginDist w b z|`) preserve their
strict classifier score sign under every perturbation `‖δ‖ ≤ r`. -/
theorem sign_preserved_outside_margin_channel
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (w : X) (b : ℝ) (z : X) {r : ℝ} (hchan : r < |signedMarginDist w b z|) :
    ∀ δ : X, ‖δ‖ ≤ r → 0 < (⟪w, z⟫_ℝ + b) * (⟪w, z + δ⟫_ℝ + b) := by
  intro δ hδ
  have hr : 0 ≤ r := le_trans (norm_nonneg δ) hδ
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle
    have hw_zero : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
    rw [abs_signedMarginDist, hw_zero, div_zero] at hchan; linarith
  rw [abs_signedMarginDist, lt_div_iff₀ hw_pos] at hchan
  rcases linear_perturbation_bounds w b z δ hδ with ⟨hlo, hhi⟩
  rcases lt_abs.mp hchan with hpos | hneg
  · exact mul_pos (by linarith [mul_nonneg hr hw_pos.le]) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith [mul_nonneg hr hw_pos.le]) (by linarith)

/-- Points strictly inside the margin channel (`|signedMarginDist w b z| < r`) and off the
hyperplane admit a perturbation `‖δ‖ ≤ r` that strictly flips the classifier score sign. -/
theorem exists_sign_flip_inside_margin_channel
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {w : X} (hw : w ≠ 0) (b : ℝ) (z : X) {r : ℝ}
    (hz : ⟪w, z⟫_ℝ + b ≠ 0) (hchan : |signedMarginDist w b z| < r) :
    ∃ δ : X, ‖δ‖ ≤ r ∧ (⟪w, z⟫_ℝ + b) * (⟪w, z + δ⟫_ℝ + b) < 0 := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hr : 0 ≤ r := le_trans (abs_nonneg _) hchan.le
  rw [abs_signedMarginDist, div_lt_iff₀ hw_pos] at hchan
  have hbounds := abs_lt.mp hchan
  obtain ⟨hnorm_pos, hval_pos, -, hnorm_neg, hval_neg, -⟩ :=
    linear_normal_perturbation_attains hw b z hr
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · refine ⟨(r / ‖w‖) • w, hnorm_pos.le, ?_⟩
    rw [hval_pos]; exact mul_neg_of_neg_of_pos hz_neg (by linarith)
  · refine ⟨-(r / ‖w‖) • w, hnorm_neg.le, ?_⟩
    rw [hval_neg]; exact mul_neg_of_pos_of_neg hz_pos (by linarith)

/-- Points strictly inside the margin channel (`|signedMarginDist w b z| < r`) admit a
perturbation `‖δ‖ ≤ r` that flips the binary threshold prediction `0 ≤ ⟪w, z⟫_ℝ + b`. -/
theorem exists_class_flip_inside_margin_channel
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {w : X} (hw : w ≠ 0) (b : ℝ) (z : X) {r : ℝ}
    (hchan : |signedMarginDist w b z| < r) :
    ∃ δ : X, ‖δ‖ ≤ r ∧ decide (0 ≤ ⟪w, z + δ⟫_ℝ + b) ≠ decide (0 ≤ ⟪w, z⟫_ℝ + b) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hr : 0 ≤ r := le_trans (abs_nonneg _) hchan.le
  rw [abs_signedMarginDist, div_lt_iff₀ hw_pos] at hchan
  have hbounds := abs_lt.mp hchan
  obtain ⟨hnorm_pos, hval_pos, -, hnorm_neg, hval_neg, -⟩ :=
    linear_normal_perturbation_attains hw b z hr
  by_cases hz : 0 ≤ ⟪w, z⟫_ℝ + b
  · exact ⟨-(r / ‖w‖) • w, hnorm_neg.le, by
      rw [hval_neg]; simp [hz, show ¬ (0 ≤ ⟪w, z⟫_ℝ + b - r * ‖w‖) by linarith]⟩
  · exact ⟨(r / ‖w‖) • w, hnorm_pos.le, by
      rw [hval_pos]; simp [hz, show 0 ≤ ⟪w, z⟫_ℝ + b + r * ‖w‖ by linarith]⟩

end MarginChannel

/-! ### 8. Non-Degenerate Intended-Domain Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private lemma fin2_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, pow_two]

private lemma fin2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, mul_comm]

private lemma fin2_quad_adv_max (w x δStar : EuclideanSpace ℝ (Fin 2)) (y r : ℝ)
    (hw : ‖w‖ = 5) (hr : r = 1 / 5) (hnorm : ‖δStar‖ = r) (hδs : ⟪w, δStar⟫_ℝ = 1)
    (hnonneg : 0 ≤ ⟪w, x⟫_ℝ - y - 1) :
    IsAdversarialMaximizer (fun z ↦ ⟪w, z⟫_ℝ) (fun yHat y' ↦ (1 / 2 : ℝ) * (yHat - y') ^ 2)
      x y r δStar := by
  refine ⟨mem_closedBall_zero_iff.mpr hnorm.le, fun δ hδ ↦ ?_⟩
  change (1 / 2 : ℝ) * (⟪w, x + δ⟫_ℝ - y) ^ 2 ≤ (1 / 2 : ℝ) * (⟪w, x + δStar⟫_ℝ - y) ^ 2
  have hbd := linear_perturbation_bounds w 0 x δ (mem_closedBall_zero_iff.mp hδ)
  rw [hr, hw] at hbd
  simp only [add_zero] at hbd
  rw [inner_add_right w x δStar, hδs]
  nlinarith

/-- Non-degenerate 2D linear-quadratic witness on `EuclideanSpace ℝ (Fin 2)` with `w = (3, 4)`
(`‖w‖ = 5`) and `r = 0.2` (`1 / 5`), instantiating `IsAdversarialMaximizer`, `IsInnerAdvKKT`,
`empiricalRisk ≤ robustRisk`, and the hyperplane margin channel. -/
theorem robustOpt_fin2_witness :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ⟪w, z⟫_ℝ
    let L : ℝ → ℝ → ℝ := fun yHat y ↦ (1 / 2 : ℝ) * (yHat - y) ^ 2
    let r : ℝ := 1 / 5
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 0]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let T : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) := {(x₁, -2 / 5), (x₂, 1)}
    let δStar : EuclideanSpace ℝ (Fin 2) := (r / ‖w‖) • w
    let δNeg : EuclideanSpace ℝ (Fin 2) := -(r / ‖w‖) • w
    ‖w‖ = 5 ∧ ‖δStar‖ = r ∧
    IsAdversarialMaximizer g L x₁ (-2 / 5) r δStar ∧
    IsAdversarialMaximizer g L x₂ 1 r δStar ∧
    IsInnerAdvKKT (fun δ ↦ L (g (x₁ + δ)) (-2 / 5)) r δStar 50 ∧
    empiricalRisk T g L = 5 / 4 ∧ robustRisk T g L r = 13 / 4 ∧
    empiricalRisk T g L ≤ robustRisk T g L r ∧
    Metric.infDist x₁ {u | ⟪w, u⟫_ℝ = 0} = 3 / 25 ∧
    Metric.infDist x₂ {u | ⟪w, u⟫_ℝ = 0} = 3 / 5 ∧
    (‖δNeg‖ ≤ r ∧ (⟪w, x₁⟫_ℝ) * (⟪w, x₁ + δNeg⟫_ℝ) < 0) ∧
    (∀ δ : EuclideanSpace ℝ (Fin 2), ‖δ‖ ≤ r → 0 < (⟪w, x₂⟫_ℝ) * (⟪w, x₂ + δ⟫_ℝ)) := by
  intro w g L r x₁ x₂ T δStar δNeg
  have hw_norm : ‖w‖ = 5 := by
    have hsq : ‖w‖ ^ 2 = 25 := by rw [fin2_norm_sq]; simp [w]; norm_num
    nlinarith [norm_nonneg w]
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [hw_norm]; norm_num)
  have hr : 0 ≤ r := by norm_num [r]
  have hδStar_norm : ‖δStar‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr (norm_nonneg w)), hw_norm]; norm_num [r]
  have hδNeg_norm : ‖δNeg‖ = r := by
    have hneg : δNeg = -δStar := by simp [δStar, δNeg]
    rw [hneg, norm_neg, hδStar_norm]
  have hx₁_inner : ⟪w, x₁⟫_ℝ = 3 / 5 := by rw [fin2_inner]; simp [w, x₁]; norm_num
  have hx₂_inner : ⟪w, x₂⟫_ℝ = 3 := by rw [fin2_inner]; simp [w, x₂]
  have hδStar_inner : ⟪w, δStar⟫_ℝ = 1 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hw_norm]; norm_num [r]
  have hmax₁ : IsAdversarialMaximizer g L x₁ (-2 / 5) r δStar :=
    fin2_quad_adv_max w x₁ δStar (-2 / 5) r hw_norm rfl hδStar_norm hδStar_inner
      (by rw [hx₁_inner]; norm_num)
  have hmax₂ : IsAdversarialMaximizer g L x₂ 1 r δStar :=
    fin2_quad_adv_max w x₂ δStar 1 r hw_norm rfl hδStar_norm hδStar_inner
      (by rw [hx₂_inner]; norm_num)
  have hkkt₁ : IsInnerAdvKKT (fun δ ↦ L (g (x₁ + δ)) (-2 / 5)) r δStar 50 := by
    have hfun : (fun δ ↦ L (g (x₁ + δ)) (-2 / 5)) =
        fun δ ↦ (1 / 2 : ℝ) * (⟪w, δ⟫_ℝ + 1) ^ 2 := by
      ext δ; simp only [L, g, inner_add_right, hx₁_inner]; ring_nf
    have hgrad : HasGradientAt (fun δ ↦ L (g (x₁ + δ)) (-2 / 5)) ((2 : ℝ) • w) δStar := by
      rw [hfun, hasGradientAt_iff_hasFDerivAt]
      have hlin := ((innerSL ℝ w).hasFDerivAt (x := δStar)).add_const (1 : ℝ)
      have hsq := (hasFDerivAt_pow (𝕜 := ℝ) (𝔸 := ℝ) 2 (x := ⟪w, δStar⟫_ℝ + 1)).const_mul
        (1 / 2 : ℝ)
      refine (hsq.comp δStar hlin).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      rw [hδStar_inner]; ring
    refine ⟨hgrad.differentiableAt, ?_, hδStar_norm.le, by norm_num, by rw [hδStar_norm]; norm_num⟩
    rw [hgrad.gradient]
    have h50 : (50 : ℝ) • δStar = (2 : ℝ) • w := by
      simp only [δStar, hw_norm, smul_smul]; norm_num [r]
    rw [h50, neg_add_cancel]
  have hne_pts : (x₁, (-2 / 5 : ℝ)) ≠ (x₂, 1) := by
    intro h; have h0 := congrArg (fun v ↦ v 0) (Prod.ext_iff.mp h).1; simp [x₁, x₂] at h0
  have hemp : empiricalRisk T g L = 5 / 4 := by
    rw [empiricalRisk_def]
    simp only [T, Finset.sum_insert (Finset.notMem_singleton.mpr hne_pts), Finset.sum_singleton,
      Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne_pts), Finset.card_singleton,
      L, g, hx₁_inner, hx₂_inner]
    norm_num
  have hrob : robustRisk T g L r = 13 / 4 := by
    rw [robustRisk_def]
    simp only [T, Finset.sum_insert (Finset.notMem_singleton.mpr hne_pts), Finset.sum_singleton,
      Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne_pts), Finset.card_singleton]
    rw [hmax₁.csSup_eq, hmax₂.csSup_eq]
    simp only [L, g, inner_add_right, hx₁_inner, hx₂_inner, hδStar_inner]; norm_num
  have hdist₁ : Metric.infDist x₁ {u | ⟪w, u⟫_ℝ = 0} = 3 / 25 := by
    have h := abs_signedMarginDist_eq_infDist_hyperplane hw_ne 0 x₁
    simp only [add_zero, hx₁_inner, hw_norm] at h; norm_num at h; exact h.symm
  have hdist₂ : Metric.infDist x₂ {u | ⟪w, u⟫_ℝ = 0} = 3 / 5 := by
    have h := abs_signedMarginDist_eq_infDist_hyperplane hw_ne 0 x₂
    simp only [add_zero, hx₂_inner, hw_norm] at h; norm_num at h; exact h.symm
  have hflip₁ : ‖δNeg‖ ≤ r ∧ (⟪w, x₁⟫_ℝ) * (⟪w, x₁ + δNeg⟫_ℝ) < 0 := by
    refine ⟨hδNeg_norm.le, ?_⟩
    have hδNeg_inner : ⟪w, δNeg⟫_ℝ = -1 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hw_norm]; norm_num [r]
    rw [inner_add_right, hx₁_inner, hδNeg_inner]; norm_num
  have hpres₂ : ∀ δ : EuclideanSpace ℝ (Fin 2), ‖δ‖ ≤ r →
      0 < (⟪w, x₂⟫_ℝ) * (⟪w, x₂ + δ⟫_ℝ) := by
    intro δ hδ
    have hchan : r < |signedMarginDist w 0 x₂| := by
      rw [abs_signedMarginDist, add_zero, hx₂_inner, hw_norm]; norm_num [r]
    simpa using sign_preserved_outside_margin_channel w 0 x₂ hchan δ hδ
  exact ⟨hw_norm, hδStar_norm, hmax₁, hmax₂, hkkt₁, hemp, hrob, by linarith,
    hdist₁, hdist₂, hflip₁, hpres₂⟩

/-- Concrete 2D envelope-theorem witness on `EuclideanSpace ℝ (Fin 2)` with a non-constant
feasible perturbation curve `δMap θ = (1 - θ ^ 2) • e₀ + θ • e₁` (`Dδ ≠ 0`), active unit-ball
constraint `‖δMap 0‖ = 1` (`lam = 1`), and `IsInnerAdvKKT (Φ 0) 1 (δMap 0) 1`, instantiating
`gradient_comp_perturbation_eq_partial_of_kkt`. -/
theorem envelope_kkt_fin2_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun θ δ ↦ (1 + θ) * ⟪e₀, δ⟫_ℝ + θ ^ 2
    let δMap : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun θ ↦ (1 - θ ^ 2) • e₀ + θ • e₁
    let Dδ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight e₁
    Dδ 1 = e₁ ∧ e₁ ≠ 0 ∧
    IsInnerAdvKKT (Φ 0) 1 (δMap 0) 1 ∧
    HasFDerivAt δMap Dδ 0 ∧
    (∀ᶠ θ in 𝓝 (0 : ℝ), ‖δMap θ‖ ≤ 1) ∧
    gradient (fun θ ↦ Φ θ (δMap θ)) 0 = gradient (fun θ ↦ Φ θ (δMap 0)) 0 ∧
    gradient (fun θ ↦ Φ θ (δMap 0)) 0 = 1 := by
  intro e₀ e₁ Φ δMap Dδ
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [fin2_norm_sq]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [e₁] at h1
  have hDδ1 : Dδ 1 = e₁ := by simp [Dδ]
  have hδ0 : δMap 0 = e₀ := by simp [δMap]
  have hgrad_Φ0 : HasGradientAt (Φ 0) e₀ (δMap 0) := by
    rw [hasGradientAt_iff_hasFDerivAt, hδ0]
    have hfun : Φ 0 = fun δ ↦ ⟪e₀, δ⟫_ℝ := by
      ext δ; simp [Φ]
    rw [hfun]
    exact (innerSL ℝ e₀).hasFDerivAt
  have hkkt : IsInnerAdvKKT (Φ 0) 1 (δMap 0) 1 := by
    rw [isInnerAdvKKT_iff, hgrad_Φ0.gradient, hδ0, he₀_norm, one_smul, neg_add_cancel]
    exact ⟨hδ0 ▸ hgrad_Φ0.differentiableAt, rfl, le_rfl, zero_le_one, by norm_num⟩
  have hδ : HasFDerivAt δMap Dδ 0 := by
    have hpoly : HasFDerivAt (fun θ : ℝ ↦ 1 - θ ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
      simpa using (((hasFDerivAt_id (0 : ℝ)).pow 2).const_sub 1)
    have h1 : HasFDerivAt (fun θ : ℝ ↦ (1 - θ ^ 2) • e₀)
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
      simpa using hpoly.smul_const e₀
    have h2 : HasFDerivAt (fun θ : ℝ ↦ θ • e₁) Dδ 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const e₁
    exact (h1.fun_add h2).congr_fderiv (by rw [zero_add])
  have hfeas : ∀ᶠ θ in 𝓝 (0 : ℝ), ‖δMap θ‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
    have habs : |θ| < 1 := by simpa [Real.dist_eq] using hθ
    have hθ2 : θ ^ 2 < 1 := by nlinarith [abs_lt.mp habs]
    refine le_of_sq_le_sq ?_ zero_le_one
    have hsq : ‖δMap θ‖ ^ 2 = (1 - θ ^ 2) ^ 2 + θ ^ 2 := by
      rw [fin2_norm_sq]
      simp [δMap, e₀, e₁]
    rw [hsq, one_pow]
    nlinarith [sq_nonneg θ]
  have hfst : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ 1 + p.1)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) (0, δMap 0) :=
    hasFDerivAt_fst.const_add 1
  have hsnd : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, p.2⟫_ℝ)
      ((innerSL ℝ e₀).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))))
      (0, δMap 0) :=
    (innerSL ℝ e₀).hasFDerivAt.comp (0, δMap 0) hasFDerivAt_snd
  have hmul := hfst.mul hsnd
  have hsq : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.1 ^ 2)
      ((2 • (0 : ℝ) ^ 1) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) (0, δMap 0) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 2)) (p := (0, δMap 0))).pow 2
  have henv := gradient_comp_perturbation_eq_partial_of_kkt
    (hmul.add hsq) hδ zero_le_one hfeas ⟨1, hkkt⟩
  have hpart : gradient (fun θ ↦ Φ θ (δMap 0)) 0 = 1 := by
    have hfun : (fun θ ↦ Φ θ (δMap 0)) = fun θ ↦ 1 + θ + θ ^ 2 := by
      ext θ
      have hin : ⟪e₀, δMap 0⟫_ℝ = 1 := by
        rw [hδ0, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      simp [Φ, hin]
    have hd : HasDerivAt (fun θ : ℝ ↦ 1 + θ + θ ^ 2) 1 0 := by
      have h1 : HasDerivAt (fun θ : ℝ ↦ 1 + θ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h2 : HasDerivAt (fun θ : ℝ ↦ θ ^ 2) ((2 : ℕ) * (0 : ℝ) ^ 1) 0 :=
        hasDerivAt_pow 2 (0 : ℝ)
      simpa using h1.fun_add h2
    have hg : HasGradientAt (fun θ : ℝ ↦ 1 + θ + θ ^ 2) 1 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    rw [hfun]
    exact hg.gradient
  exact ⟨hDδ1, he₁_ne, hkkt, hδ, hfeas, henv, hpart⟩

end Witness

end Optimization
end Papers.arxiv_2401_02012
