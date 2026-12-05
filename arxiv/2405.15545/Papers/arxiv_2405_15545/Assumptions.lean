module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Finite-Sum Smoothness, Assumptions, and Function Class for Freya PAGE

Core optimization assumptions and structural inequalities for nonconvex finite-sum optimization
on a real Hilbert space `E`, stated directly on the canonical finite-sum carrier
`TauCeti.finiteSumObj` and Lipschitz-gradient predicate `TauCeti.HasLipschitzGrad`:
global smoothness and lower-boundedness, mean-squared smoothness, bounded Hessian variance,
componentwise smoothness, componentwise lower bounds, the Khaled–Richtárik ABC second-moment
bound, all five smoothness constant inequalities, the finite-sum lower-bound function class, and
concrete non-vacuity and index-mismatch witnesses.

## Main declarations

* **Finite-sum objective**: `Papers.arxiv_2405_15545.differentiable_finiteSumObj`,
  `Papers.arxiv_2405_15545.gradient_finiteSumObj`,
  `Papers.arxiv_2405_15545.gradient_finiteSumObj_sub`.
* **Assumptions**: `Papers.arxiv_2405_15545.IsSmoothLowerBounded`,
  `Papers.arxiv_2405_15545.IsMeanSquaredSmooth`,
  `Papers.arxiv_2405_15545.IsHessianVarianceBounded`,
  `Papers.arxiv_2405_15545.IsComponentSmooth`, `Papers.arxiv_2405_15545.avgSmoothConst`,
  `Papers.arxiv_2405_15545.maxSmoothConst`, `Papers.arxiv_2405_15545.IsComponentLowerBounded`,
  `Papers.arxiv_2405_15545.deltaStar`, and
  `Papers.arxiv_2405_15545.avg_norm_gradient_sq_le_abc`.
* **Smoothness constant relations**: implication transfers and infimal smoothness constant bounds
  (`exactSmoothConst`, `exactMeanSqSmoothConst`, `exactHessianVarConst`, and all five inequalities
  relating them).
* **Function class**: `Papers.arxiv_2405_15545.InFuncClass`,
  `Papers.arxiv_2405_15545.inFuncClass_def`, `Papers.arxiv_2405_15545.inFuncClass_iff`.
* **Non-vacuity & sharpness witnesses**: `Papers.arxiv_2405_15545.witnessQuad` and
  `Papers.arxiv_2405_15545.not_hasLipschitzGrad_of_index_mismatch`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545`):

* `\label{eq:problem}`: `TauCeti.finiteSumObj`, `gradient_finiteSumObj`.
* `\label{as:smooth_lower_bdd}`: `IsSmoothLowerBounded`.
* `\label{as:L+}`: `IsMeanSquaredSmooth`.
* `\label{as:L_pm}`: `IsHessianVarianceBounded`.
* `\label{as:worker_smooth}`: `IsComponentSmooth`, `avgSmoothConst`, `maxSmoothConst`.
* `\label{ass:local_lower_bound}`: `IsComponentLowerBounded`, `deltaStar`,
  `avg_norm_gradient_sq_le_abc`.
* `\label{lemma:smoothness_consts}`: `exactSmoothConst`, `exactMeanSqSmoothConst`,
  `exactHessianVarConst`, and the five smoothness constant inequalities.
* `\label{def:func_class}`: `InFuncClass`.

## Formalization Notes

In `neurips_2024.tex`, Assumptions `\label{as:worker_smooth}` and
`\label{ass:local_lower_bound}` write the component index range as `[n]` (number of workers)
rather than `[m]` (number of data samples). Formal definitions here index components over `Fin m`;
`not_hasLipschitzGrad_of_index_mismatch` shows that bounding only the first `n < m` components
fails to control global smoothness.
-/

public section

open Finset
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2405_15545

/-! ### Finite-sum objective derivatives -/

section FiniteSum

/-- The finite-sum objective of globally differentiable components is differentiable. -/
theorem differentiable_finiteSumObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {f : Fin m → E → ℝ} (hd : ∀ i : Fin m, Differentiable ℝ (f i)) :
    Differentiable ℝ (TauCeti.finiteSumObj f) := fun x ↦ by
  have heq : TauCeti.finiteSumObj f = fun y ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, f i y :=
    funext fun y ↦ TauCeti.finiteSumObj_def f y
  rw [heq]
  exact (DifferentiableAt.fun_sum fun i _ ↦ hd i x).const_mul (m : ℝ)⁻¹

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The gradient of `TauCeti.finiteSumObj f` at `x` equals the average of component gradients. -/
theorem gradient_finiteSumObj {m : ℕ} {f : Fin m → E → ℝ} {x : E}
    (hd : ∀ i : Fin m, DifferentiableAt ℝ (f i) x) :
    gradient (TauCeti.finiteSumObj f) x = (m : ℝ)⁻¹ • ∑ i : Fin m, gradient (f i) x := by
  have heq : TauCeti.finiteSumObj f = fun y ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, f i y :=
    funext fun y ↦ TauCeti.finiteSumObj_def f y
  rw [heq]
  exact PaperLib.Optimization.gradient_avg f hd

/-- Difference of gradients of `TauCeti.finiteSumObj f` at `x` and `y`. -/
theorem gradient_finiteSumObj_sub {m : ℕ} {f : Fin m → E → ℝ} {x y : E}
    (hdx : ∀ i : Fin m, DifferentiableAt ℝ (f i) x)
    (hdy : ∀ i : Fin m, DifferentiableAt ℝ (f i) y) :
    gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y =
      (m : ℝ)⁻¹ • ∑ i : Fin m, (gradient (f i) x - gradient (f i) y) := by
  rw [gradient_finiteSumObj hdx, gradient_finiteSumObj hdy, ← smul_sub, ← Finset.sum_sub_distrib]

end Hilbert
end FiniteSum

/-! ### Assumptions on the finite-sum problem -/

section Assumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global `L_minus`-smoothness and global lower bound `f_star` for `TauCeti.finiteSumObj f`. -/
def IsSmoothLowerBounded {m : ℕ} (f : Fin m → E → ℝ) (L_minus f_star : ℝ) : Prop :=
  TauCeti.HasLipschitzGrad L_minus (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f)) ∧
    ∀ x : E, f_star ≤ TauCeti.finiteSumObj f x

/-- Defining condition for `IsSmoothLowerBounded`. -/
theorem isSmoothLowerBounded_def {m : ℕ} (f : Fin m → E → ℝ) (L_minus f_star : ℝ) :
    IsSmoothLowerBounded f L_minus f_star =
      (TauCeti.HasLipschitzGrad L_minus (TauCeti.finiteSumObj f)
          (gradient (TauCeti.finiteSumObj f)) ∧
        ∀ x : E, f_star ≤ TauCeti.finiteSumObj f x) := by rfl

/-- Characterization of `IsSmoothLowerBounded`. -/
@[simp, grind =]
theorem isSmoothLowerBounded_iff {m : ℕ} {f : Fin m → E → ℝ} {L_minus f_star : ℝ} :
    IsSmoothLowerBounded f L_minus f_star ↔
      TauCeti.HasLipschitzGrad L_minus (TauCeti.finiteSumObj f)
          (gradient (TauCeti.finiteSumObj f)) ∧
        ∀ x : E, f_star ≤ TauCeti.finiteSumObj f x := by exact Iff.rfl

/-- Suboptimality gap `TauCeti.finiteSumObj f x - f_star` is nonnegative. -/
theorem IsSmoothLowerBounded.sub_nonneg {m : ℕ} {f : Fin m → E → ℝ} {L_minus f_star : ℝ}
    (h : IsSmoothLowerBounded f L_minus f_star) (x : E) :
    0 ≤ TauCeti.finiteSumObj f x - f_star := _root_.sub_nonneg.2 (h.2 x)

/-- Mean-squared smoothness with constant `L_plus ≥ 0`. -/
def IsMeanSquaredSmooth {m : ℕ} (f : Fin m → E → ℝ) (L_plus : ℝ) : Prop :=
  0 ≤ L_plus ∧ (∀ i : Fin m, Differentiable ℝ (f i)) ∧
    ∀ x y : E,
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (f i) y‖ ^ 2 ≤
        L_plus ^ 2 * ‖x - y‖ ^ 2

/-- Defining condition for `IsMeanSquaredSmooth`. -/
theorem isMeanSquaredSmooth_def {m : ℕ} (f : Fin m → E → ℝ) (L_plus : ℝ) :
    IsMeanSquaredSmooth f L_plus = (0 ≤ L_plus ∧ (∀ i : Fin m, Differentiable ℝ (f i)) ∧
      ∀ x y : E, (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (f i) y‖ ^ 2 ≤
        L_plus ^ 2 * ‖x - y‖ ^ 2) := by rfl

/-- Characterization of `IsMeanSquaredSmooth`. -/
@[simp, grind =]
theorem isMeanSquaredSmooth_iff {m : ℕ} {f : Fin m → E → ℝ} {L_plus : ℝ} :
    IsMeanSquaredSmooth f L_plus ↔ 0 ≤ L_plus ∧ (∀ i : Fin m, Differentiable ℝ (f i)) ∧
      ∀ x y : E, (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (f i) y‖ ^ 2 ≤
        L_plus ^ 2 * ‖x - y‖ ^ 2 := by exact Iff.rfl

/-- Monotonicity of `IsMeanSquaredSmooth` in `L_plus`. -/
theorem IsMeanSquaredSmooth.mono {m : ℕ} {f : Fin m → E → ℝ} {L_plus L_plus' : ℝ}
    (h : IsMeanSquaredSmooth f L_plus) (hL : L_plus ≤ L_plus') :
    IsMeanSquaredSmooth f L_plus' :=
  ⟨h.1.trans hL, h.2.1, fun x y ↦
    (h.2.2 x y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hL 2) (sq_nonneg _))⟩

/-- Hessian variance bound with constant `L_pm ≥ 0`. -/
def IsHessianVarianceBounded {m : ℕ} (f : Fin m → E → ℝ) (L_pm : ℝ) : Prop :=
  0 ≤ L_pm ∧ (∀ i : Fin m, Differentiable ℝ (f i)) ∧
    ∀ x y : E, (m : ℝ)⁻¹ * ∑ i : Fin m,
        ‖gradient (f i) x - gradient (f i) y -
          (gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y)‖ ^ 2 ≤
      L_pm ^ 2 * ‖x - y‖ ^ 2

/-- Defining condition for `IsHessianVarianceBounded`. -/
theorem isHessianVarianceBounded_def {m : ℕ} (f : Fin m → E → ℝ) (L_pm : ℝ) :
    IsHessianVarianceBounded f L_pm = (0 ≤ L_pm ∧ (∀ i : Fin m, Differentiable ℝ (f i)) ∧
      ∀ x y : E, (m : ℝ)⁻¹ * ∑ i : Fin m,
          ‖gradient (f i) x - gradient (f i) y -
            (gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y)‖ ^ 2 ≤
        L_pm ^ 2 * ‖x - y‖ ^ 2) := by rfl

/-- Characterization of `IsHessianVarianceBounded`. -/
@[simp, grind =]
theorem isHessianVarianceBounded_iff {m : ℕ} {f : Fin m → E → ℝ} {L_pm : ℝ} :
    IsHessianVarianceBounded f L_pm ↔ 0 ≤ L_pm ∧ (∀ i : Fin m, Differentiable ℝ (f i)) ∧
      ∀ x y : E, (m : ℝ)⁻¹ * ∑ i : Fin m,
          ‖gradient (f i) x - gradient (f i) y -
            (gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y)‖ ^ 2 ≤
        L_pm ^ 2 * ‖x - y‖ ^ 2 := by exact Iff.rfl

/-- Monotonicity of `IsHessianVarianceBounded` in `L_pm`. -/
theorem IsHessianVarianceBounded.mono {m : ℕ} {f : Fin m → E → ℝ} {L_pm L_pm' : ℝ}
    (h : IsHessianVarianceBounded f L_pm) (hL : L_pm ≤ L_pm') :
    IsHessianVarianceBounded f L_pm' :=
  ⟨h.1.trans hL, h.2.1, fun x y ↦
    (h.2.2 x y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hL 2) (sq_nonneg _))⟩

/-- Componentwise smoothness: each component `f i` has `L i`-Lipschitz gradient. -/
def IsComponentSmooth {m : ℕ} (f : Fin m → E → ℝ) (L : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i))

/-- Defining condition for `IsComponentSmooth`. -/
theorem isComponentSmooth_def {m : ℕ} (f : Fin m → E → ℝ) (L : Fin m → ℝ) :
    IsComponentSmooth f L =
      (∀ i : Fin m, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i))) := by rfl

/-- Characterization of `IsComponentSmooth`. -/
@[simp, grind =]
theorem isComponentSmooth_iff {m : ℕ} {f : Fin m → E → ℝ} {L : Fin m → ℝ} :
    IsComponentSmooth f L ↔
      ∀ i : Fin m, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)) := by exact Iff.rfl

/-- Average component smoothness constant `(m : ℝ)⁻¹ * ∑ i : Fin m, L i`. -/
noncomputable def avgSmoothConst {m : ℕ} (L : Fin m → ℝ) : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, L i

/-- Defining formula for `avgSmoothConst`. -/
theorem avgSmoothConst_def {m : ℕ} (L : Fin m → ℝ) :
    avgSmoothConst L = (m : ℝ)⁻¹ * ∑ i : Fin m, L i := by rfl

/-- Maximum component smoothness constant `max_{i : Fin m} L i` for `0 < m`. -/
def maxSmoothConst {m : ℕ} (hm : 0 < m) (L : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩) L

/-- Defining formula for `maxSmoothConst`. -/
theorem maxSmoothConst_def {m : ℕ} (hm : 0 < m) (L : Fin m → ℝ) :
    maxSmoothConst hm L = Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩) L := by rfl

/-- Each component smoothness constant is bounded above by `maxSmoothConst`. -/
theorem le_maxSmoothConst {m : ℕ} (hm : 0 < m) (L : Fin m → ℝ) (i : Fin m) :
    L i ≤ maxSmoothConst hm L := Finset.le_sup' L (Finset.mem_univ i)

/-- `avgSmoothConst L` is nonnegative when every `L i` is nonnegative. -/
theorem avgSmoothConst_nonneg {m : ℕ} {L : Fin m → ℝ} (hL : ∀ i : Fin m, 0 ≤ L i) :
    0 ≤ avgSmoothConst L :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun i _ ↦ hL i)

/-- `maxSmoothConst hm L` is nonnegative when every `L i` is nonnegative. -/
theorem maxSmoothConst_nonneg {m : ℕ} (hm : 0 < m) {L : Fin m → ℝ} (hL : ∀ i : Fin m, 0 ≤ L i) :
    0 ≤ maxSmoothConst hm L := (hL ⟨0, hm⟩).trans (le_maxSmoothConst hm L ⟨0, hm⟩)

/-- The average smoothness constant does not exceed the maximum smoothness constant. -/
theorem avgSmoothConst_le_maxSmoothConst {m : ℕ} (hm : 0 < m) (L : Fin m → ℝ) :
    avgSmoothConst L ≤ maxSmoothConst hm L := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [avgSmoothConst_def]
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, L i
      ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, maxSmoothConst hm L :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ le_maxSmoothConst hm L i) (inv_nonneg.2 hm_pos.le)
    _ = maxSmoothConst hm L := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

/-- Every component of a component-smooth finite sum has `maxSmoothConst hm L`-Lipschitz
gradient. -/
theorem IsComponentSmooth.hasLipschitzGrad_max {m : ℕ} (hm : 0 < m) {f : Fin m → E → ℝ}
    {L : Fin m → ℝ} (h : IsComponentSmooth f L) (i : Fin m) :
    TauCeti.HasLipschitzGrad (maxSmoothConst hm L) (f i) (gradient (f i)) :=
  (h i).mono (le_maxSmoothConst hm L i)

/-- Componentwise lower-boundedness: each component `f i` is bounded below by `f_star_comp i`. -/
def IsComponentLowerBounded {E : Type*} {m : ℕ} (f : Fin m → E → ℝ)
    (f_star_comp : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, ∀ x : E, f_star_comp i ≤ f i x

/-- Defining condition for `IsComponentLowerBounded`. -/
theorem isComponentLowerBounded_def {E : Type*} {m : ℕ} (f : Fin m → E → ℝ)
    (f_star_comp : Fin m → ℝ) :
    IsComponentLowerBounded f f_star_comp =
      (∀ i : Fin m, ∀ x : E, f_star_comp i ≤ f i x) := by rfl

/-- Characterization of `IsComponentLowerBounded`. -/
@[simp, grind =]
theorem isComponentLowerBounded_iff {E : Type*} {m : ℕ} {f : Fin m → E → ℝ}
    {f_star_comp : Fin m → ℝ} :
    IsComponentLowerBounded f f_star_comp ↔
      ∀ i : Fin m, ∀ x : E, f_star_comp i ≤ f i x := by exact Iff.rfl

/-- Component lower-bound gap `(m : ℝ)⁻¹ * ∑ i : Fin m, (f_star - f_star_comp i)`. -/
noncomputable def deltaStar {m : ℕ} (f_star : ℝ) (f_star_comp : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, (f_star - f_star_comp i)

/-- Defining formula for `deltaStar`. -/
theorem deltaStar_def {m : ℕ} (f_star : ℝ) (f_star_comp : Fin m → ℝ) :
    deltaStar f_star f_star_comp = (m : ℝ)⁻¹ * ∑ i : Fin m, (f_star - f_star_comp i) := by rfl

/-- Khaled–Richtárik ABC second-moment bound for component gradients under componentwise
smoothness and componentwise lower bounds (`0 < m`). -/
theorem avg_norm_gradient_sq_le_abc {m : ℕ} (hm : 0 < m) {f : Fin m → E → ℝ} {L : Fin m → ℝ}
    {f_star : ℝ} {f_star_comp : Fin m → ℝ}
    (hsmooth : IsComponentSmooth f L) (hlow : IsComponentLowerBounded f f_star_comp) (x : E) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x‖ ^ 2 ≤
      2 * maxSmoothConst hm L * (TauCeti.finiteSumObj f x - f_star) +
        2 * maxSmoothConst hm L * deltaStar f_star f_star_comp := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hsum : ∑ i : Fin m, ‖gradient (f i) x‖ ^ 2 ≤
      ∑ i : Fin m, 2 * maxSmoothConst hm L * (f i x - f_star_comp i) :=
    Finset.sum_le_sum fun i _ ↦
      PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub
        (hsmooth.hasLipschitzGrad_max hm i) (hlow i) x
  have hsplit : ∑ i : Fin m, (f i x - f_star_comp i) =
      (∑ i : Fin m, f i x) - (m : ℝ) * f_star + ∑ i : Fin m, (f_star - f_star_comp i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x‖ ^ 2
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, 2 * maxSmoothConst hm L * (f i x - f_star_comp i) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hm_pos.le)
    _ = 2 * maxSmoothConst hm L * ((m : ℝ)⁻¹ * ∑ i : Fin m, (f i x - f_star_comp i)) := by
        rw [← Finset.mul_sum]; ring
    _ = 2 * maxSmoothConst hm L * (TauCeti.finiteSumObj f x - f_star) +
          2 * maxSmoothConst hm L * deltaStar f_star f_star_comp := by
        rw [hsplit, TauCeti.finiteSumObj_def, deltaStar_def]; field_simp [hm_pos.ne']

end Assumptions

/-! ### Smoothness constant relations -/

section SmoothnessRelations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Variance decomposition for finite-sum gradient differences (`0 < m`). -/
theorem avg_norm_grad_diff_sub_sq_add_eq {m : ℕ} (hm : 0 < m) {f : Fin m → E → ℝ}
    (hd : ∀ i : Fin m, Differentiable ℝ (f i)) (x y : E) :
    (m : ℝ)⁻¹ *
        ∑ i : Fin m,
          ‖gradient (f i) x - gradient (f i) y -
            (gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y)‖ ^ 2 +
      ‖gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y‖ ^ 2 =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (f i) y‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [gradient_finiteSumObj_sub (fun i ↦ hd i x) (fun i ↦ hd i y),
    PaperLib.Optimization.sum_norm_sub_avg_sq (fun i : Fin m ↦ gradient (f i) x - gradient (f i) y)]
  field_simp [hm_pos.ne']; ring

/-- Mean-squared smoothness implies global smoothness of `TauCeti.finiteSumObj f` (`0 < m`). -/
theorem IsMeanSquaredSmooth.hasLipschitzGrad {m : ℕ} (hm : 0 < m) {f : Fin m → E → ℝ}
    {L_plus : ℝ} (h : IsMeanSquaredSmooth f L_plus) :
    TauCeti.HasLipschitzGrad L_plus
      (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f)) := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨h.1, differentiable_finiteSumObj h.2.1, fun x y ↦ ?_⟩
  have hdecomp := avg_norm_grad_diff_sub_sq_add_eq hm h.2.1 x y
  have hvar_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
      ‖gradient (f i) x - gradient (f i) y -
        (gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : ‖gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y‖ ^ 2 ≤
      (L_plus * ‖x - y‖) ^ 2 := by rw [mul_pow]; linarith [h.2.2 x y]
  have hrhs_nn : 0 ≤ L_plus * ‖x - y‖ := mul_nonneg h.1 (norm_nonneg _)
  nlinarith
    [norm_nonneg (gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y)]

/-- Mean-squared smoothness with `L_plus` implies Hessian variance bounded by `L_plus` (`0 < m`). -/
theorem IsMeanSquaredSmooth.isHessianVarianceBounded {m : ℕ} (hm : 0 < m) {f : Fin m → E → ℝ}
    {L_plus : ℝ} (h : IsMeanSquaredSmooth f L_plus) :
    IsHessianVarianceBounded f L_plus := by
  refine ⟨h.1, h.2.1, fun x y ↦ ?_⟩
  have hdecomp := avg_norm_grad_diff_sub_sq_add_eq hm h.2.1 x y
  linarith [h.2.2 x y,
    sq_nonneg ‖gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y‖]

/-- Componentwise smoothness implies global smoothness of `TauCeti.finiteSumObj f`. -/
theorem IsComponentSmooth.hasLipschitzGrad_finiteSumObj {m : ℕ} {f : Fin m → E → ℝ}
    {L : Fin m → ℝ} (h : IsComponentSmooth f L) :
    TauCeti.HasLipschitzGrad (avgSmoothConst L)
      (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f)) := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  have hd : ∀ i : Fin m, Differentiable ℝ (f i) :=
    fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (h i)
  refine ⟨avgSmoothConst_nonneg (fun i ↦ (h i).nonneg), differentiable_finiteSumObj hd,
    fun x y ↦ ?_⟩
  rw [gradient_finiteSumObj_sub (fun i ↦ hd i x) (fun i ↦ hd i y), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)), avgSmoothConst_def]
  calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, (gradient (f i) x - gradient (f i) y)‖
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (f i) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg m))
    _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, L i * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ (h i).lipschitz x y) (inv_nonneg.2 (Nat.cast_nonneg m))
    _ = ((m : ℝ)⁻¹ * ∑ i : Fin m, L i) * ‖x - y‖ := by rw [← Finset.sum_mul, mul_assoc]

/-- Componentwise smoothness implies mean-squared smoothness with quadratic RMS constant. -/
theorem IsComponentSmooth.isMeanSquaredSmooth {m : ℕ} {f : Fin m → E → ℝ} {L : Fin m → ℝ}
    (h : IsComponentSmooth f L) :
    IsMeanSquaredSmooth f (Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, L i ^ 2)) := by
  have havg_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, L i ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨Real.sqrt_nonneg _,
    fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (h i), fun x y ↦ ?_⟩
  rw [Real.sq_sqrt havg_nn]
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (f i) y‖ ^ 2
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (L i * ‖x - y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((h i).lipschitz x y) 2)
          (inv_nonneg.2 (Nat.cast_nonneg m))
    _ = ((m : ℝ)⁻¹ * ∑ i : Fin m, L i ^ 2) * ‖x - y‖ ^ 2 := by
        simp only [mul_pow, ← Finset.sum_mul, mul_assoc]

/-- Global smoothness `L_minus` together with Hessian variance bound `L_pm` implies
mean-squared smoothness with constant `Real.sqrt (L_minus ^ 2 + L_pm ^ 2)` (`0 < m`). -/
theorem isMeanSquaredSmooth_of_hasLipschitzGrad_and_hessianVariance {m : ℕ} (hm : 0 < m)
    {f : Fin m → E → ℝ} {L_minus L_pm : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_minus
      (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f)))
    (hvar : IsHessianVarianceBounded f L_pm) :
    IsMeanSquaredSmooth f (Real.sqrt (L_minus ^ 2 + L_pm ^ 2)) := by
  refine ⟨Real.sqrt_nonneg _, hvar.2.1, fun x y ↦ ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  have hdecomp := avg_norm_grad_diff_sub_sq_add_eq hm hvar.2.1 x y
  have hlip_sq : ‖gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y‖ ^ 2 ≤
      L_minus ^ 2 * ‖x - y‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hsmooth.lipschitz x y) 2
  linarith [hvar.2.2 x y]

/-- Infimal global smoothness constant `L_-` of `TauCeti.finiteSumObj f`. -/
noncomputable def exactSmoothConst {m : ℕ} (f : Fin m → E → ℝ) : ℝ :=
  sInf {L : ℝ |
    TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f))}

/-- Defining formula for `exactSmoothConst`. -/
theorem exactSmoothConst_def {m : ℕ} (f : Fin m → E → ℝ) :
    exactSmoothConst f = sInf {L : ℝ | TauCeti.HasLipschitzGrad L
      (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f))} := by rfl

/-- Infimal mean-squared smoothness constant `L_+` of `f`. -/
noncomputable def exactMeanSqSmoothConst {m : ℕ} (f : Fin m → E → ℝ) : ℝ :=
  sInf {L : ℝ | IsMeanSquaredSmooth f L}

/-- Defining formula for `exactMeanSqSmoothConst`. -/
theorem exactMeanSqSmoothConst_def {m : ℕ} (f : Fin m → E → ℝ) :
    exactMeanSqSmoothConst f = sInf {L : ℝ | IsMeanSquaredSmooth f L} := by rfl

/-- Infimal Hessian variance constant `L_±` of `f`. -/
noncomputable def exactHessianVarConst {m : ℕ} (f : Fin m → E → ℝ) : ℝ :=
  sInf {L : ℝ | IsHessianVarianceBounded f L}

/-- Defining formula for `exactHessianVarConst`. -/
theorem exactHessianVarConst_def {m : ℕ} (f : Fin m → E → ℝ) :
    exactHessianVarConst f = sInf {L : ℝ | IsHessianVarianceBounded f L} := by rfl

private lemma sInf_sq_bound {S : Set ℝ} (hne : S.Nonempty) (hnn : ∀ L ∈ S, 0 ≤ L) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hbound : ∀ L ∈ S, a ≤ L ^ 2 * b) :
    a ≤ (sInf S) ^ 2 * b := by
  have hle : Real.sqrt (a / b) ≤ sInf S := by
    refine le_csInf hne fun L hL ↦ ?_
    calc Real.sqrt (a / b) ≤ Real.sqrt (L ^ 2) :=
        Real.sqrt_le_sqrt ((div_le_iff₀ hb).2 (hbound L hL))
      _ = L := Real.sqrt_sq (hnn L hL)
  have hsq : a / b ≤ (sInf S) ^ 2 := by
    simpa only [Real.sq_sqrt (div_nonneg ha hb.le)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  exact (div_le_iff₀ hb).1 hsq

/-- `exactSmoothConst f` is a valid smoothness constant when the set of constants is nonempty. -/
theorem hasLipschitzGrad_exactSmoothConst {m : ℕ} {f : Fin m → E → ℝ}
    (hex : ∃ L : ℝ, TauCeti.HasLipschitzGrad L
      (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f))) :
    TauCeti.HasLipschitzGrad (exactSmoothConst f)
      (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f)) := by
  obtain ⟨L₀, hL₀⟩ := hex
  have hne : {L : ℝ | TauCeti.HasLipschitzGrad L
      (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f))}.Nonempty := ⟨L₀, hL₀⟩
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨le_csInf hne fun _ hL ↦ hL.nonneg,
    PaperLib.Optimization.HasLipschitzGrad.differentiable hL₀, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnorm : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    exact (div_le_iff₀ hnorm).1 (le_csInf hne fun _ hL ↦ (div_le_iff₀ hnorm).2 (hL.lipschitz x y))

/-- Every valid global smoothness constant bounds `exactSmoothConst f` from above. -/
theorem exactSmoothConst_le {m : ℕ} {f : Fin m → E → ℝ} {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L
      (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f))) :
    exactSmoothConst f ≤ L := csInf_le ⟨0, fun _ h ↦ h.nonneg⟩ hL

/-- `exactMeanSqSmoothConst f` is a valid mean-squared smoothness constant when nonempty. -/
theorem isMeanSquaredSmooth_exactMeanSqSmoothConst {m : ℕ} {f : Fin m → E → ℝ}
    (hex : ∃ L : ℝ, IsMeanSquaredSmooth f L) :
    IsMeanSquaredSmooth f (exactMeanSqSmoothConst f) := by
  obtain ⟨L₀, hL₀⟩ := hex
  have hne : {L : ℝ | IsMeanSquaredSmooth f L}.Nonempty := ⟨L₀, hL₀⟩
  refine ⟨le_csInf hne fun _ hL ↦ hL.1, hL₀.2.1, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · exact sInf_sq_bound hne (fun _ hL ↦ hL.1)
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy))) (fun _ hL ↦ hL.2.2 x y)

/-- Every valid mean-squared smoothness constant bounds `exactMeanSqSmoothConst f` from above. -/
theorem exactMeanSqSmoothConst_le {m : ℕ} {f : Fin m → E → ℝ} {L : ℝ}
    (hL : IsMeanSquaredSmooth f L) : exactMeanSqSmoothConst f ≤ L := csInf_le ⟨0, fun _ h ↦ h.1⟩ hL

/-- `exactHessianVarConst f` is a valid Hessian variance constant when nonempty. -/
theorem isHessianVarianceBounded_exactHessianVarConst {m : ℕ} {f : Fin m → E → ℝ}
    (hex : ∃ L : ℝ, IsHessianVarianceBounded f L) :
    IsHessianVarianceBounded f (exactHessianVarConst f) := by
  obtain ⟨L₀, hL₀⟩ := hex
  have hne : {L : ℝ | IsHessianVarianceBounded f L}.Nonempty := ⟨L₀, hL₀⟩
  refine ⟨le_csInf hne fun _ hL ↦ hL.1, hL₀.2.1, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · exact sInf_sq_bound hne (fun _ hL ↦ hL.1)
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy))) (fun _ hL ↦ hL.2.2 x y)

/-- Every valid Hessian variance constant bounds `exactHessianVarConst f` from above. -/
theorem exactHessianVarConst_le {m : ℕ} {f : Fin m → E → ℝ} {L : ℝ}
    (hL : IsHessianVarianceBounded f L) : exactHessianVarConst f ≤ L :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ hL

/-- Exact smoothness inequality (1): `L_- ≤ L_+` for `0 < m`. -/
theorem exactSmoothConst_le_exactMeanSqSmoothConst {m : ℕ} (hm : 0 < m) {f : Fin m → E → ℝ}
    (hex : ∃ L : ℝ, IsMeanSquaredSmooth f L) :
    exactSmoothConst f ≤ exactMeanSqSmoothConst f :=
  exactSmoothConst_le ((isMeanSquaredSmooth_exactMeanSqSmoothConst hex).hasLipschitzGrad hm)

/-- Exact smoothness inequality (2): `L_- ≤ avgSmoothConst L`. -/
theorem exactSmoothConst_le_avgSmoothConst {m : ℕ} {f : Fin m → E → ℝ} {L : Fin m → ℝ}
    (h : IsComponentSmooth f L) : exactSmoothConst f ≤ avgSmoothConst L :=
  exactSmoothConst_le h.hasLipschitzGrad_finiteSumObj

/-- Exact smoothness inequality (3): `L_+ ^ 2 - L_- ^ 2 ≤ L_± ^ 2` for `0 < m`. -/
theorem sq_exactMeanSqSmoothConst_sub_sq_le {m : ℕ} (hm : 0 < m) {f : Fin m → E → ℝ}
    (hsmooth : ∃ L : ℝ, TauCeti.HasLipschitzGrad L
      (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f)))
    (hvar : ∃ L : ℝ, IsHessianVarianceBounded f L) :
    (exactMeanSqSmoothConst f) ^ 2 - (exactSmoothConst f) ^ 2 ≤ (exactHessianVarConst f) ^ 2 := by
  have hm_eq := isMeanSquaredSmooth_of_hasLipschitzGrad_and_hessianVariance hm
    (hasLipschitzGrad_exactSmoothConst hsmooth) (isHessianVarianceBounded_exactHessianVarConst hvar)
  have hsq := pow_le_pow_left₀ (isMeanSquaredSmooth_exactMeanSqSmoothConst ⟨_, hm_eq⟩).1
    (exactMeanSqSmoothConst_le hm_eq) 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith

/-- Exact smoothness inequality (4): `L_± ^ 2 ≤ L_+ ^ 2` for `0 < m`. -/
theorem sq_exactHessianVarConst_le {m : ℕ} (hm : 0 < m) {f : Fin m → E → ℝ}
    (hex : ∃ L : ℝ, IsMeanSquaredSmooth f L) :
    (exactHessianVarConst f) ^ 2 ≤ (exactMeanSqSmoothConst f) ^ 2 := by
  have hms := isMeanSquaredSmooth_exactMeanSqSmoothConst hex
  exact pow_le_pow_left₀
    (isHessianVarianceBounded_exactHessianVarConst ⟨_, hms.isHessianVarianceBounded hm⟩).1
    (exactHessianVarConst_le (hms.isHessianVarianceBounded hm)) 2

/-- Exact smoothness inequality (5): `L_+ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i, L i ^ 2`. -/
theorem sq_exactMeanSqSmoothConst_le_avg_sq {m : ℕ} {f : Fin m → E → ℝ} {L : Fin m → ℝ}
    (h : IsComponentSmooth f L) :
    (exactMeanSqSmoothConst f) ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, L i ^ 2 := by
  have hms := h.isMeanSquaredSmooth
  have havg_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, L i ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simpa only [Real.sq_sqrt havg_nn] using
    pow_le_pow_left₀ (isMeanSquaredSmooth_exactMeanSqSmoothConst ⟨_, hms⟩).1
      (exactMeanSqSmoothConst_le hms) 2

end SmoothnessRelations

/-! ### Function class for lower bounds -/

section FuncClass

/-- The finite-sum function class `𝓕^m_{δ^0, L_+}` on `EuclideanSpace ℝ (Fin d)`. -/
def InFuncClass (m d : ℕ) (delta0 L_plus : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i : Fin m, Differentiable ℝ (f i)) ∧ IsMeanSquaredSmooth f L_plus ∧
    BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
    TauCeti.finiteSumObj f 0 - sInf (Set.range (TauCeti.finiteSumObj f)) ≤ delta0

/-- Defining condition for `InFuncClass`. -/
theorem inFuncClass_def (m d : ℕ) (delta0 L_plus : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    InFuncClass m d delta0 L_plus f = ((∀ i : Fin m, Differentiable ℝ (f i)) ∧
      IsMeanSquaredSmooth f L_plus ∧ BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      TauCeti.finiteSumObj f 0 - sInf (Set.range (TauCeti.finiteSumObj f)) ≤ delta0) := by rfl

/-- Characterization of `InFuncClass`. -/
@[simp, grind =]
theorem inFuncClass_iff {m d : ℕ} {delta0 L_plus : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} :
    InFuncClass m d delta0 L_plus f ↔ (∀ i : Fin m, Differentiable ℝ (f i)) ∧
      IsMeanSquaredSmooth f L_plus ∧ BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      TauCeti.finiteSumObj f 0 - sInf (Set.range (TauCeti.finiteSumObj f)) ≤ delta0 := by
  exact Iff.rfl

end FuncClass

/-! ### Concrete non-vacuity witness and index-mismatch counterexample -/

section Witnesses
/-- First standard basis vector `e_0` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessBasis0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
/-- Concrete two-component quadratic finite sum on `EuclideanSpace ℝ (Fin 2)`:
`f 0 x = (1 / 2) * ‖x‖ ^ 2 + ⟪e_0, x⟫`, `f 1 x = (3 / 2) * ‖x‖ ^ 2 - ⟪e_0, x⟫`, whose average is
`x ↦ ‖x‖ ^ 2`. -/
noncomputable def witnessQuad : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | ⟨0, _⟩ => fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪witnessBasis0, x⟫
  | ⟨1, _⟩ => fun x ↦ (3 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪witnessBasis0, x⟫
/-- Componentwise smoothness constants `L 0 = 1`, `L 1 = 3` for `witnessQuad`. -/
def witnessSmoothConst : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
/-- Componentwise lower bounds `f_0^* = -1/2`, `f_1^* = -1/6` for `witnessQuad`. -/
noncomputable def witnessCompLower : Fin 2 → ℝ
  | ⟨0, _⟩ => -(1 / 2 : ℝ)
  | ⟨1, _⟩ => -(1 / 6 : ℝ)
private lemma norm_witnessBasis0 : ‖witnessBasis0‖ = 1 := by simp [witnessBasis0]
private lemma hasFDerivAt_const_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ c * ‖y‖ ^ 2) (innerSL ℝ ((2 * c) • x)) x := by
  have h1 : HasFDerivAt (fun y : E ↦ c • ‖y‖ ^ 2) (c • (2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul c
  refine h1.congr_fderiv ?_
  ext v; simp [nsmul_eq_mul, mul_comm, mul_left_comm]
private lemma hasFDerivAt_quad_term (c : ℝ) (u x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * ‖y‖ ^ 2 + ⟪u, y⟫)
      (innerSL ℝ ((2 * c) • x + u)) x := by
  refine ((hasFDerivAt_const_mul_norm_sq c x).add (innerSL ℝ u).hasFDerivAt).congr_fderiv ?_
  ext v; simp
private lemma gradient_witnessQuad_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (witnessQuad 0) x = x + witnessBasis0 := by
  have h := hasFDerivAt_quad_term (1 / 2) witnessBasis0 x
  rw [show (2 * (1 / 2 : ℝ)) • x = x by norm_num] at h
  exact (hasGradientAt_iff_hasFDerivAt.2 (h.congr_fderiv (by ext v; simp))).gradient
private lemma gradient_witnessQuad_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (witnessQuad 1) x = (3 : ℝ) • x - witnessBasis0 := by
  have h := hasFDerivAt_quad_term (3 / 2) (-witnessBasis0) x
  have hfun : witnessQuad 1 =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * ‖y‖ ^ 2 + ⟪-witnessBasis0, y⟫ := by
    ext y; simp [witnessQuad, inner_neg_left, sub_eq_add_neg]
  rw [hfun]
  rw [show (2 * (3 / 2 : ℝ)) • x + -witnessBasis0 = (3 : ℝ) • x - witnessBasis0 by
    rw [show (2 * (3 / 2 : ℝ)) = 3 by norm_num, sub_eq_add_neg]] at h
  exact (hasGradientAt_iff_hasFDerivAt.2 (h.congr_fderiv (by ext v; simp))).gradient
private lemma differentiable_witnessQuad (i : Fin 2) : Differentiable ℝ (witnessQuad i) :=
  fun x ↦ by
    fin_cases i
    · have h := hasFDerivAt_quad_term (1 / 2) witnessBasis0 x
      exact h.differentiableAt
    · change DifferentiableAt ℝ (witnessQuad 1) x
      have hfun : witnessQuad 1 =
          fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * ‖y‖ ^ 2 + ⟪-witnessBasis0, y⟫ := by
        ext y; simp [witnessQuad, inner_neg_left, sub_eq_add_neg]
      rw [hfun]; exact (hasFDerivAt_quad_term (3 / 2) (-witnessBasis0) x).differentiableAt
/-- The finite-sum objective of `witnessQuad` is `x ↦ ‖x‖ ^ 2`. -/
theorem finiteSumObj_witnessQuad (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.finiteSumObj witnessQuad x = ‖x‖ ^ 2 := by
  rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; simp only [witnessQuad, Nat.cast_ofNat]; ring
private lemma gradient_finiteSumObj_witnessQuad (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (TauCeti.finiteSumObj witnessQuad) x = (2 : ℝ) • x := by
  rw [gradient_finiteSumObj (fun i ↦ differentiable_witnessQuad i x), Fin.sum_univ_two,
    gradient_witnessQuad_zero, gradient_witnessQuad_one,
    show (x + witnessBasis0) + ((3 : ℝ) • x - witnessBasis0) = (4 : ℝ) • x by module, smul_smul]
  norm_num
/-- `witnessQuad` satisfies `IsSmoothLowerBounded` with `L_- = 2` and `f^* = 0`. -/
theorem witnessQuad_isSmoothLowerBounded : IsSmoothLowerBounded witnessQuad 2 0 := by
  rw [isSmoothLowerBounded_iff, PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨⟨by norm_num, differentiable_finiteSumObj differentiable_witnessQuad, fun x y ↦ ?_⟩,
    fun x ↦ by rw [finiteSumObj_witnessQuad]; exact sq_nonneg _⟩
  rw [gradient_finiteSumObj_witnessQuad x, gradient_finiteSumObj_witnessQuad y, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (by norm_num)]
/-- `witnessQuad` satisfies `IsMeanSquaredSmooth` with `L_+ = √5`. -/
theorem witnessQuad_isMeanSquaredSmooth : IsMeanSquaredSmooth witnessQuad (Real.sqrt 5) := by
  refine ⟨Real.sqrt_nonneg _, differentiable_witnessQuad, fun x y ↦ ?_⟩
  rw [Fin.sum_univ_two, gradient_witnessQuad_zero, gradient_witnessQuad_zero,
    gradient_witnessQuad_one, gradient_witnessQuad_one, Real.sq_sqrt (by norm_num),
    show (x + witnessBasis0) - (y + witnessBasis0) = x - y by abel,
    show ((3 : ℝ) • x - witnessBasis0) - ((3 : ℝ) • y - witnessBasis0) = (3 : ℝ) • (x - y) by
      rw [smul_sub]; abel,
    norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
  norm_num; linarith
/-- `witnessQuad` satisfies `IsHessianVarianceBounded` with `L_± = 1`. -/
theorem witnessQuad_isHessianVarianceBounded : IsHessianVarianceBounded witnessQuad 1 := by
  refine ⟨zero_le_one, differentiable_witnessQuad, fun x y ↦ ?_⟩
  rw [Fin.sum_univ_two, gradient_witnessQuad_zero, gradient_witnessQuad_zero,
    gradient_witnessQuad_one, gradient_witnessQuad_one, gradient_finiteSumObj_witnessQuad,
    gradient_finiteSumObj_witnessQuad,
    show (x + witnessBasis0) - (y + witnessBasis0) - ((2 : ℝ) • x - (2 : ℝ) • y) = -(x - y) by
      module,
    show ((3 : ℝ) • x - witnessBasis0) - ((3 : ℝ) • y - witnessBasis0) -
        ((2 : ℝ) • x - (2 : ℝ) • y) = x - y by module,
    norm_neg]
  norm_num; linarith
/-- `witnessQuad` satisfies `IsComponentSmooth` with `L 0 = 1`, `L 1 = 3`. -/
theorem witnessQuad_isComponentSmooth : IsComponentSmooth witnessQuad witnessSmoothConst := by
  intro i
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  fin_cases i
  · change 0 ≤ witnessSmoothConst 0 ∧ Differentiable ℝ (witnessQuad 0) ∧
      ∀ x y, ‖gradient (witnessQuad 0) x - gradient (witnessQuad 0) y‖ ≤
        witnessSmoothConst 0 * ‖x - y‖
    refine ⟨zero_le_one, differentiable_witnessQuad 0, fun x y ↦ ?_⟩
    rw [gradient_witnessQuad_zero, gradient_witnessQuad_zero,
      show (x + witnessBasis0) - (y + witnessBasis0) = x - y by abel]
    simp [witnessSmoothConst]
  · change 0 ≤ witnessSmoothConst 1 ∧ Differentiable ℝ (witnessQuad 1) ∧
      ∀ x y, ‖gradient (witnessQuad 1) x - gradient (witnessQuad 1) y‖ ≤
        witnessSmoothConst 1 * ‖x - y‖
    refine ⟨by norm_num [witnessSmoothConst], differentiable_witnessQuad 1, fun x y ↦ ?_⟩
    rw [gradient_witnessQuad_one, gradient_witnessQuad_one,
      show ((3 : ℝ) • x - witnessBasis0) - ((3 : ℝ) • y - witnessBasis0) = (3 : ℝ) • (x - y) by
        rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp [witnessSmoothConst]
/-- `witnessQuad` satisfies `IsComponentLowerBounded` with `f_0^* = -1/2`, `f_1^* = -1/6`. -/
theorem witnessQuad_isComponentLowerBounded :
    IsComponentLowerBounded witnessQuad witnessCompLower := by
  intro i x
  fin_cases i
  · simp only [witnessQuad, witnessCompLower]
    have hsq : 0 ≤ ‖x + witnessBasis0‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_witnessBasis0, real_inner_comm] at hsq; linarith
  · simp only [witnessQuad, witnessCompLower]
    have hsq : 0 ≤ ‖(3 : ℝ) • x - witnessBasis0‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
      norm_witnessBasis0, real_inner_smul_left, real_inner_comm] at hsq; linarith
/-- `witnessQuad` belongs to `InFuncClass 2 2 0 (Real.sqrt 5)`. -/
theorem witnessQuad_inFuncClass : InFuncClass 2 2 0 (Real.sqrt 5) witnessQuad := by
  have hms := witnessQuad_isMeanSquaredSmooth
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj witnessQuad)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; rw [finiteSumObj_witnessQuad]; exact sq_nonneg _⟩
  have hinf : sInf (Set.range (TauCeti.finiteSumObj witnessQuad)) = 0 :=
    le_antisymm (csInf_le hbdd ⟨0, by simp [finiteSumObj_witnessQuad]⟩)
      (le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ by
        rw [← hx, finiteSumObj_witnessQuad]; exact sq_nonneg _)
  refine ⟨hms.2.1, hms, hbdd, ?_⟩; rw [hinf, finiteSumObj_witnessQuad]; simp
/-- Strict separation `L_± = 1 < L_- = 2 < L_+ = √5` on `witnessQuad`. -/
theorem witnessQuad_strict_const_separation : (1 : ℝ) < 2 ∧ (2 : ℝ) < Real.sqrt 5 := by
  refine ⟨by norm_num, ?_⟩
  have h : Real.sqrt 4 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h; exact h
/-- Index-mismatch counterexample (`m = 2`, `n = 1`): `f` satisfies all standing smoothness and
lower-boundedness assumptions, yet bounding only worker `0`'s component smoothness does not
control global smoothness of `TauCeti.finiteSumObj f`. -/
theorem not_hasLipschitzGrad_of_index_mismatch :
    ∃ f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
      IsSmoothLowerBounded f 10 0 ∧ IsComponentSmooth f ![0, 20] ∧
      TauCeti.HasLipschitzGrad 0 (f 0) (gradient (f 0)) ∧
        ¬ TauCeti.HasLipschitzGrad 0
          (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f)) := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ if i = 0 then 0 else 10 * ‖x‖ ^ 2
  have hf0 : f 0 = fun _ ↦ (0 : ℝ) := by ext x; simp [f]
  have hlip0 : TauCeti.HasLipschitzGrad 0 (f 0) (gradient (f 0)) := by
    rw [hf0, PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
    exact ⟨le_refl 0, differentiable_const 0, fun _ _ ↦ by simp⟩
  have hgrad_sq : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ c * ‖y‖ ^ 2) x = (2 * c) • x := fun c x ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((hasFDerivAt_const_mul_norm_sq c x).congr_fderiv (by ext v; simp))).gradient
  have hobj : TauCeti.finiteSumObj f = fun x : EuclideanSpace ℝ (Fin 1) ↦ 5 * ‖x‖ ^ 2 := by
    ext x; rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]
    simp only [f, ↓reduceIte, Fin.one_eq_zero_iff, Nat.cast_ofNat]; norm_num; ring
  have hsmooth : IsSmoothLowerBounded f 10 0 := by
    refine ⟨?_, fun x ↦ by rw [hobj]; positivity⟩
    rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff, hobj]
    refine ⟨by norm_num, (differentiable_id.norm_sq ℝ).const_mul (5 : ℝ), fun x y ↦ ?_⟩
    rw [hgrad_sq 5 x, hgrad_sq 5 y, show (2 : ℝ) * 5 = 10 by norm_num, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hcomp : IsComponentSmooth f ![0, 20] := by
    intro i; fin_cases i
    · simpa using hlip0
    · change TauCeti.HasLipschitzGrad 20 (f 1) (gradient (f 1))
      have hf1 : f 1 = fun x : EuclideanSpace ℝ (Fin 1) ↦ 10 * ‖x‖ ^ 2 := by ext x; simp [f]
      rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff, hf1]
      refine ⟨by norm_num, (differentiable_id.norm_sq ℝ).const_mul (10 : ℝ), fun x y ↦ ?_⟩
      rw [hgrad_sq 10 x, hgrad_sq 10 y, show (2 : ℝ) * 10 = 20 by norm_num, ← smul_sub,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨f, hsmooth, hcomp, hlip0, fun h ↦ ?_⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hlip := h.lipschitz e 0
  rw [hobj, hgrad_sq 5 e, hgrad_sq 5 0, show (2 : ℝ) * 5 = 10 by norm_num, smul_zero, sub_zero,
    sub_zero, zero_mul, norm_smul, Real.norm_of_nonneg (by norm_num),
    show ‖e‖ = 1 by simp [e]] at hlip
  norm_num at hlip

end Witnesses
end Papers.arxiv_2405_15545
