module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.AlgorithmOps

import PaperLib.Optimization.FirstOrder.HolderSmoothness

/-!
# PIHT Accuracy Conditions, Subspace Model Properties, and Acceptance Rules

This module formalizes function estimate accuracy, $(\kappa_f, \kappa_g)$-$\delta$ subspace model
accuracy, first-order model accuracy (including the bridge from global Lipschitz-gradient
smoothness), the restricted subspace error bounds of Proposition 2, and the acceptance tests and
iterate/radius update rules of Algorithm 1 in Lean with standard axioms.

## Main declarations

- **Accuracy conditions and subspace properties**:
  `Papers.arxiv_2409_01413.IsFuncEstimateAccurate`,
  `Papers.arxiv_2409_01413.IsModelAccurate`,
  `Papers.arxiv_2409_01413.IsFirstOrderAccurate`,
  `Papers.arxiv_2409_01413.isFirstOrderAccurate_of_lipschitz_gradient`,
  `Papers.arxiv_2409_01413.norm_subspaceProj_gradient_sub_le_of_isModelAccurate`,
  `Papers.arxiv_2409_01413.abs_sub_subspaceProj_inner_le_of_isModelAccurate`,
  `Papers.arxiv_2409_01413.abs_sub_subspaceProj_inner_glued_le_of_isModelAccurate`.
- **Acceptance tests and iterate/radius updates**:
  `Papers.arxiv_2409_01413.IsAcceptedLiteral`,
  `Papers.arxiv_2409_01413.IsAcceptedModel`,
  `Papers.arxiv_2409_01413.nextRadius`,
  `Papers.arxiv_2409_01413.nextIterate`.

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`), Section 3
(`\label{sec:algorithm}`, lines 453–561):
- `\label{def:facc}` (Definition 3): `IsFuncEstimateAccurate`.
- `\label{def:modelacc}` (Definition 4): `IsModelAccurate`, `IsFirstOrderAccurate`,
  `isFirstOrderAccurate_of_lipschitz_gradient`.
- `\label{prop:accik}` (Proposition 2): `norm_subspaceProj_gradient_sub_le_of_isModelAccurate`,
  `abs_sub_subspaceProj_inner_le_of_isModelAccurate`,
  `abs_sub_subspaceProj_inner_glued_le_of_isModelAccurate`.
- `\label{alg:iht}` (Algorithm 1): `IsAcceptedLiteral`, `IsAcceptedModel`, `nextRadius`,
  `nextIterate`.

## Implementation notes

- In Proposition 2 (`\label{prop:accik}`, lines 487–515), the proof identifies $f(\tilde{y})$ with
  $f(y)$ and $\|\tilde{y} - x_k\|$ with $\|y - x_k\|$. The first inequality holds for all $y$ with
  $\|[y - x_k]_{I_k}\| \le \delta_k$, while the second holds when $y_i = [x_k]_i$ for all
  $i \notin I_k$ (or when evaluated at the glued point $\tilde{y}$).
- In Algorithm 1 line 1 (`\label{alg:iht}`, line 546), the parameter condition states
  $\gamma \in (0, 1)$, whereas Steps 9 and 11 ($\min\{\gamma \delta_k, \delta_{\max}\}$ and
  $\gamma^{-1} \delta_k$) require $\gamma > 1$.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2409_01413

/-! ### 1. Accuracy definitions and subspace properties -/

section AccuracyAndProposition2

/-- Function value estimates $(f^0, f^s)$ are $\varepsilon_f$-accurate at $(x, \hat{x})$ for
radius $\delta$ if $|f^0 - f(x)| \le \varepsilon_f \delta^2$ and
$|f^s - f(\hat{x})| \le \varepsilon_f \delta^2$. -/
def IsFuncEstimateAccurate {n : ℕ} (εf δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (f0 fs : ℝ) : Prop :=
  |f0 - f x| ≤ εf * δ ^ 2 ∧ |fs - f xHat| ≤ εf * δ ^ 2

/-- Definitional unfolding of `IsFuncEstimateAccurate`. -/
lemma isFuncEstimateAccurate_def {n : ℕ} (εf δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (f0 fs : ℝ) :
    IsFuncEstimateAccurate εf δ f x xHat f0 fs =
      (|f0 - f x| ≤ εf * δ ^ 2 ∧ |fs - f xHat| ≤ εf * δ ^ 2) := by rfl

@[grind =]
lemma isFuncEstimateAccurate_iff {n : ℕ} {εf δ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x xHat : EuclideanSpace ℝ (Fin n)} {f0 fs : ℝ} :
    IsFuncEstimateAccurate εf δ f x xHat f0 fs ↔
      |f0 - f x| ≤ εf * δ ^ 2 ∧ |fs - f xHat| ≤ εf * δ ^ 2 := by rfl

/-- The linear model defined by $g$ at $x$ is $(\kappa_f, \kappa_g)$-$\delta$ accurate with
respect to support $I$ when $\|\nabla f(y) - g\| \le \kappa_g \delta$ and
$|f(y) - f(x) - \langle g, y - x \rangle| \le \kappa_f \|y - x\| \delta^2$ for all $y$ with
$\|P_I(y - x)\| \le \delta$. -/
def IsModelAccurate {n : ℕ} (κf κg δ : ℝ) (I : Finset (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x g : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin n), ‖subspaceProj I (y - x)‖ ≤ δ →
    ‖gradient f y - g‖ ≤ κg * δ ∧ |f y - f x - ⟪g, y - x⟫_ℝ| ≤ κf * ‖y - x‖ * δ ^ 2

/-- Definitional unfolding of `IsModelAccurate`. -/
lemma isModelAccurate_def {n : ℕ} (κf κg δ : ℝ) (I : Finset (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x g : EuclideanSpace ℝ (Fin n)) :
    IsModelAccurate κf κg δ I f x g =
      (∀ y : EuclideanSpace ℝ (Fin n), ‖subspaceProj I (y - x)‖ ≤ δ →
        ‖gradient f y - g‖ ≤ κg * δ ∧ |f y - f x - ⟪g, y - x⟫_ℝ| ≤ κf * ‖y - x‖ * δ ^ 2) := by rfl

@[grind =]
lemma isModelAccurate_iff {n : ℕ} {κf κg δ : ℝ} {I : Finset (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)} :
    IsModelAccurate κf κg δ I f x g ↔
      ∀ y : EuclideanSpace ℝ (Fin n), ‖subspaceProj I (y - x)‖ ≤ δ →
        ‖gradient f y - g‖ ≤ κg * δ ∧ |f y - f x - ⟪g, y - x⟫_ℝ| ≤ κf * ‖y - x‖ * δ ^ 2 := by rfl

/-- Smooth-compatible first-order model accuracy on the closed ball of radius $2 \delta$:
$\|\nabla f(y) - g\| \le \kappa_g \delta$ and
$|f(y) - f(x) - \langle g, y - x \rangle| \le \kappa_f \|y - x\| \delta$ for all $y$ with
$\|y - x\| \le 2 \delta$. -/
def IsFirstOrderAccurate {n : ℕ} (κf κg δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin n), ‖y - x‖ ≤ 2 * δ →
    ‖gradient f y - g‖ ≤ κg * δ ∧ |f y - f x - ⟪g, y - x⟫_ℝ| ≤ κf * ‖y - x‖ * δ

/-- Definitional unfolding of `IsFirstOrderAccurate`. -/
lemma isFirstOrderAccurate_def {n : ℕ} (κf κg δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) :
    IsFirstOrderAccurate κf κg δ f x g =
      (∀ y : EuclideanSpace ℝ (Fin n), ‖y - x‖ ≤ 2 * δ →
        ‖gradient f y - g‖ ≤ κg * δ ∧ |f y - f x - ⟪g, y - x⟫_ℝ| ≤ κf * ‖y - x‖ * δ) := by rfl

@[grind =]
lemma isFirstOrderAccurate_iff {n : ℕ} {κf κg δ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g : EuclideanSpace ℝ (Fin n)} :
    IsFirstOrderAccurate κf κg δ f x g ↔
      ∀ y : EuclideanSpace ℝ (Fin n), ‖y - x‖ ≤ 2 * δ →
        ‖gradient f y - g‖ ≤ κg * δ ∧ |f y - f x - ⟪g, y - x⟫_ℝ| ≤ κf * ‖y - x‖ * δ := by rfl

/-- Global $L_f$-Lipschitz gradient smoothness plus gradient estimate accuracy
$\|\nabla f(x) - g\| \le \kappa_0 \delta$ implies `IsFirstOrderAccurate (Lf + κ0) (2 * Lf + κ0)`.
-/
theorem isFirstOrderAccurate_of_lipschitz_gradient {n : ℕ} {Lf κ0 δ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hDiff : Differentiable ℝ f) (hLip : LipschitzWith (Real.toNNReal Lf) (gradient f))
    (hLf : 0 ≤ Lf) (hgrad : ‖gradient f x - g‖ ≤ κ0 * δ) :
    IsFirstOrderAccurate (Lf + κ0) (2 * Lf + κ0) δ f x g := by
  have hSmooth : Optimization.HasHolderGradOn 1 Lf f (gradient f) Set.univ :=
    ⟨zero_le_one, le_rfl, hLf, fun u _ ↦ (hDiff u).hasGradientAt.hasFDerivAt,
      fun u _ v _ ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal Lf hLf] using hLip.dist_le_mul v u⟩
  rw [isFirstOrderAccurate_iff]
  intro y hy
  have hδ : 0 ≤ δ := by linarith [norm_nonneg (y - x)]
  have hlip_y : ‖gradient f y - gradient f x‖ ≤ Lf * ‖y - x‖ := by
    simpa [dist_eq_norm, Real.coe_toNNReal Lf hLf] using hLip.dist_le_mul y x
  refine ⟨?_, ?_⟩
  · calc ‖gradient f y - g‖
        = ‖(gradient f y - gradient f x) + (gradient f x - g)‖ := by congr 1; abel
      _ ≤ ‖gradient f y - gradient f x‖ + ‖gradient f x - g‖ := norm_add_le _ _
      _ ≤ Lf * ‖y - x‖ + κ0 * δ := add_le_add hlip_y hgrad
      _ ≤ Lf * (2 * δ) + κ0 * δ := by linarith [mul_le_mul_of_nonneg_left hy hLf]
      _ = (2 * Lf + κ0) * δ := by ring
  · have hTaylor : |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ (Lf / 2) * ‖y - x‖ ^ 2 := by
      have h0 := hSmooth.abs_sub_sub_inner_le convex_univ (Set.mem_univ x) (Set.mem_univ y)
      have hrpow : (Lf / (1 + (1 : ℝ))) * ‖x - y‖ ^ (1 + (1 : ℝ)) = (Lf / 2) * ‖y - x‖ ^ 2 := by
        rw [norm_sub_rev, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rwa [hrpow] at h0
    have hsplit : f y - f x - ⟪g, y - x⟫_ℝ =
        (f y - f x - ⟪gradient f x, y - x⟫_ℝ) + ⟪gradient f x - g, y - x⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hquad : (Lf / 2) * ‖y - x‖ ^ 2 ≤ Lf * ‖y - x‖ * δ := by
      calc (Lf / 2) * ‖y - x‖ ^ 2
          = (Lf / 2) * ‖y - x‖ * ‖y - x‖ := by ring
        _ ≤ (Lf / 2) * ‖y - x‖ * (2 * δ) := by gcongr
        _ = Lf * ‖y - x‖ * δ := by ring
    have hlin : |⟪gradient f x - g, y - x⟫_ℝ| ≤ κ0 * ‖y - x‖ * δ := by
      calc |⟪gradient f x - g, y - x⟫_ℝ|
          ≤ ‖gradient f x - g‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
        _ ≤ (κ0 * δ) * ‖y - x‖ := mul_le_mul_of_nonneg_right hgrad (norm_nonneg _)
        _ = κ0 * ‖y - x‖ * δ := by ring
    calc |f y - f x - ⟪g, y - x⟫_ℝ|
        ≤ |f y - f x - ⟪gradient f x, y - x⟫_ℝ| + |⟪gradient f x - g, y - x⟫_ℝ| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ (Lf + κ0) * ‖y - x‖ * δ := by linarith

lemma abs_sub_linearModel_le_of_isModelAccurate {n : ℕ} {κf κg δ δmax : ℝ}
    {I : Finset (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g y : EuclideanSpace ℝ (Fin n)}
    (hAcc : IsModelAccurate κf κg δ I f x g) (hδ : 0 ≤ δ) (hδmax : δ ≤ δmax) (hκf : 0 ≤ κf)
    (hy : ‖subspaceProj I (y - x)‖ ≤ δ) :
    |f y - f x - ⟪g, y - x⟫_ℝ| ≤ (κf * δmax) * ‖y - x‖ * δ := by
  calc |f y - f x - ⟪g, y - x⟫_ℝ|
      ≤ κf * ‖y - x‖ * δ ^ 2 := (hAcc y hy).2
    _ = (κf * δ) * ‖y - x‖ * δ := by ring
    _ ≤ (κf * δmax) * ‖y - x‖ * δ := by gcongr

theorem abs_sub_linearModel_pihtTrialPoint_le_of_isModelAccurate {n : ℕ} {α κf κg δ δmax : ℝ}
    {I : Finset (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hAcc : IsModelAccurate κf κg δ I f x g) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hδmax : δ ≤ δmax)
    (hκf : 0 ≤ κf) :
    |f (pihtTrialPoint α δ I x g) - f x - ⟪g, pihtTrialPoint α δ I x g - x⟫_ℝ| ≤
      (κf * δmax) * ‖pihtTrialPoint α δ I x g - x‖ * δ :=
  abs_sub_linearModel_le_of_isModelAccurate hAcc hδ hδmax hκf
    (norm_subspaceProj_pihtTrialPoint_sub_le hα hδ I x g)

theorem abs_sub_linearModel_pihtTrialPoint_le_of_isFirstOrderAccurate {n K : ℕ} (hKn : K ≤ n)
    {α κf κg δ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g)))
    (hAcc : IsFirstOrderAccurate κf κg δ f x g) (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    |f (pihtTrialPoint α δ (topKIndices K σ) x g) - f x -
        ⟪g, pihtTrialPoint α δ (topKIndices K σ) x g - x⟫_ℝ| ≤
      κf * ‖pihtTrialPoint α δ (topKIndices K σ) x g - x‖ * δ :=
  (hAcc _ (norm_pihtTrialPoint_sub_le hKn hα hδ hx hσ)).2

/-- Projected gradient error bound for a $(\kappa_f, \kappa_g)$-$\delta$ accurate model:
$\|P_I(\nabla f(y) - g)\| \le \kappa_g \delta$ whenever $\|P_I(y - x)\| \le \delta$. -/
theorem norm_subspaceProj_gradient_sub_le_of_isModelAccurate {n : ℕ} {κf κg δ : ℝ}
    {I : Finset (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g y : EuclideanSpace ℝ (Fin n)}
    (hAcc : IsModelAccurate κf κg δ I f x g) (hy : ‖subspaceProj I (y - x)‖ ≤ δ) :
    ‖subspaceProj I (gradient f y - g)‖ ≤ κg * δ :=
  (norm_subspaceProj_le I _).trans (hAcc y hy).1

/-- Restricted function-model error bound on the subspace $I$: if $y$ agrees with $x$ outside
$I$ and $\|P_I(y - x)\| \le \delta$, then
$|f(y) - f(x) - \langle P_I(g), P_I(y - x) \rangle| \le \kappa_f \|P_I(y - x)\| \delta^2$. -/
theorem abs_sub_subspaceProj_inner_le_of_isModelAccurate {n : ℕ} {κf κg δ : ℝ}
    {I : Finset (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g y : EuclideanSpace ℝ (Fin n)}
    (hAcc : IsModelAccurate κf κg δ I f x g) (hy : ‖subspaceProj I (y - x)‖ ≤ δ)
    (hout : ∀ i ∉ I, y i = x i) :
    |f y - f x - ⟪subspaceProj I g, subspaceProj I (y - x)⟫_ℝ| ≤
      κf * ‖subspaceProj I (y - x)‖ * δ ^ 2 := by
  have hproj_eq : subspaceProj I (y - x) = y - x := by
    ext i; by_cases hi : i ∈ I <;> simp [hi, hout i]
  have hinner_eq : ⟪subspaceProj I g, subspaceProj I (y - x)⟫_ℝ = ⟪g, y - x⟫_ℝ := by
    calc ⟪subspaceProj I g, subspaceProj I (y - x)⟫_ℝ
        = ⟪subspaceProj I g, y - x⟫_ℝ := inner_subspaceProj_self_eq I g (y - x)
      _ = ⟪g, subspaceProj I (y - x)⟫_ℝ := by
          rw [inner_subspaceProj_left, inner_subspaceProj_right]
      _ = ⟪g, y - x⟫_ℝ := by rw [hproj_eq]
  rw [hinner_eq, hproj_eq]
  exact (hAcc y hy).2

/-- Glued subspace model error bound for an arbitrary point $y$ with $\|P_I(y - x)\| \le \delta$:
replacing coordinates of $y$ outside $I$ by those of $x$ yields the glued point $\tilde{y}$
satisfying $|f(\tilde{y}) - f(x) - \langle P_I(g), P_I(y - x) \rangle| \le
\kappa_f \|P_I(y - x)\| \delta^2$. -/
theorem abs_sub_subspaceProj_inner_glued_le_of_isModelAccurate {n : ℕ} {κf κg δ : ℝ}
    {I : Finset (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g y : EuclideanSpace ℝ (Fin n)}
    (hAcc : IsModelAccurate κf κg δ I f x g) (hy : ‖subspaceProj I (y - x)‖ ≤ δ) :
    let yTilde : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ I then y i else x i)
    |f yTilde - f x - ⟪subspaceProj I g, subspaceProj I (y - x)⟫_ℝ| ≤
      κf * ‖subspaceProj I (y - x)‖ * δ ^ 2 := by
  intro yTilde
  have hproj : subspaceProj I (yTilde - x) = subspaceProj I (y - x) := by
    ext i; by_cases hi : i ∈ I <;> simp [hi, yTilde]
  rw [← hproj]
  exact abs_sub_subspaceProj_inner_le_of_isModelAccurate hAcc (hproj ▸ hy)
    fun i hi ↦ by simp [hi, yTilde]

end AccuracyAndProposition2

/-! ### 2. Acceptance tests and iterate/radius update rules -/

section AlgorithmRules

/-- Literal step-acceptance test of the PIHT algorithm:
$(f^0 - f^s) / (\|P_I(g)\| \delta) \ge \eta_1$ and $\|P_I(g)\| \ge \eta_2 \delta$. -/
def IsAcceptedLiteral {n : ℕ} (η₁ η₂ δ : ℝ) (I : Finset (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (f0 fs : ℝ) : Prop :=
  η₁ ≤ (f0 - fs) / (‖subspaceProj I g‖ * δ) ∧ η₂ * δ ≤ ‖subspaceProj I g‖

/-- Definitional unfolding of `IsAcceptedLiteral`. -/
lemma isAcceptedLiteral_def {n : ℕ} (η₁ η₂ δ : ℝ) (I : Finset (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (f0 fs : ℝ) :
    IsAcceptedLiteral η₁ η₂ δ I g f0 fs =
      (η₁ ≤ (f0 - fs) / (‖subspaceProj I g‖ * δ) ∧ η₂ * δ ≤ ‖subspaceProj I g‖) := by rfl

@[grind =]
lemma isAcceptedLiteral_iff {n : ℕ} {η₁ η₂ δ : ℝ} {I : Finset (Fin n)}
    {g : EuclideanSpace ℝ (Fin n)} {f0 fs : ℝ} :
    IsAcceptedLiteral η₁ η₂ δ I g f0 fs ↔
      η₁ ≤ (f0 - fs) / (‖subspaceProj I g‖ * δ) ∧ η₂ * δ ≤ ‖subspaceProj I g‖ := by rfl

/-- Predicted-decrease acceptance test compatible with support swaps and full-gradient clipping:
$f^0 - f^s \ge \eta_1 \cdot \mathrm{predictedDecrease}(g, x, \hat{x})$ and
$\mathrm{predictedDecrease}(g, x, \hat{x}) \ge \eta_2 \delta^2$. -/
def IsAcceptedModel {n : ℕ} (η₁ η₂ δ : ℝ) (g x xHat : EuclideanSpace ℝ (Fin n))
    (f0 fs : ℝ) : Prop :=
  η₁ * predictedDecrease g x xHat ≤ f0 - fs ∧ η₂ * δ ^ 2 ≤ predictedDecrease g x xHat

/-- Definitional unfolding of `IsAcceptedModel`. -/
lemma isAcceptedModel_def {n : ℕ} (η₁ η₂ δ : ℝ) (g x xHat : EuclideanSpace ℝ (Fin n))
    (f0 fs : ℝ) :
    IsAcceptedModel η₁ η₂ δ g x xHat f0 fs =
      (η₁ * predictedDecrease g x xHat ≤ f0 - fs ∧
        η₂ * δ ^ 2 ≤ predictedDecrease g x xHat) := by rfl

@[grind =]
lemma isAcceptedModel_iff {n : ℕ} {η₁ η₂ δ : ℝ} {g x xHat : EuclideanSpace ℝ (Fin n)}
    {f0 fs : ℝ} :
    IsAcceptedModel η₁ η₂ δ g x xHat f0 fs ↔
      η₁ * predictedDecrease g x xHat ≤ f0 - fs ∧
        η₂ * δ ^ 2 ≤ predictedDecrease g x xHat := by rfl

/-- Trust-region / clipping radius update rule:
$\delta_{k+1} = \min\{\gamma \delta_k, \delta_{\max}\}$ on accepted steps and
$\delta_{k+1} = \gamma^{-1} \delta_k$ on rejected steps. -/
noncomputable def nextRadius (γ δmax δ : ℝ) (acc : Bool) : ℝ :=
  if acc then min (γ * δ) δmax else γ⁻¹ * δ

/-- Definitional unfolding of `nextRadius`. -/
lemma nextRadius_def (γ δmax δ : ℝ) (acc : Bool) :
    nextRadius γ δmax δ acc = if acc then min (γ * δ) δmax else γ⁻¹ * δ := by rfl

@[simp]
lemma nextRadius_true (γ δmax δ : ℝ) : nextRadius γ δmax δ true = min (γ * δ) δmax := by rfl

@[simp]
lemma nextRadius_false (γ δmax δ : ℝ) : nextRadius γ δmax δ false = γ⁻¹ * δ := by rfl

lemma nextRadius_pos {γ δmax δ : ℝ} (hγ : 1 < γ) (hδ : 0 < δ) (hδmax : δ ≤ δmax)
    (acc : Bool) : 0 < nextRadius γ δmax δ acc := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  cases acc <;> [exact mul_pos (inv_pos.mpr hγ_pos) hδ;
    exact lt_min (mul_pos hγ_pos hδ) (lt_of_lt_of_le hδ hδmax)]

lemma nextRadius_le_max {γ δmax δ : ℝ} (hγ : 1 < γ) (hδ : 0 < δ) (hδmax : δ ≤ δmax)
    (acc : Bool) : nextRadius γ δmax δ acc ≤ δmax := by
  cases acc
  · calc γ⁻¹ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hγ.le) hδ.le
      _ ≤ δmax := by linarith
  · exact min_le_right _ _

/-- Iterate update rule: $\hat{x}_k$ when accepted, $x_k$ when rejected. -/
def nextIterate {n : ℕ} (x xHat : EuclideanSpace ℝ (Fin n)) (acc : Bool) :
    EuclideanSpace ℝ (Fin n) :=
  if acc then xHat else x

/-- Definitional unfolding of `nextIterate`. -/
lemma nextIterate_def {n : ℕ} (x xHat : EuclideanSpace ℝ (Fin n)) (acc : Bool) :
    nextIterate x xHat acc = if acc then xHat else x := by rfl

@[simp]
lemma nextIterate_true {n : ℕ} (x xHat : EuclideanSpace ℝ (Fin n)) :
    nextIterate x xHat true = xHat := by rfl

@[simp]
lemma nextIterate_false {n : ℕ} (x xHat : EuclideanSpace ℝ (Fin n)) :
    nextIterate x xHat false = x := by rfl

lemma nextIterate_mem_sparseSet {n K : ℕ} {x xHat : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseSet n K) (hxHat : xHat ∈ sparseSet n K) (acc : Bool) :
    nextIterate x xHat acc ∈ sparseSet n K := by
  cases acc <;> [exact hx; exact hxHat]

end AlgorithmRules

end Papers.arxiv_2409_01413
