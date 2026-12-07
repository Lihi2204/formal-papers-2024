module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin,
   Alexander Gasnikov, Asmaa Abdo, Mohammad Alcheikh, "Higher Degree Inexact Model for
   Optimization problems", arXiv:2405.16140, https://arxiv.org/abs/2405.16140. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16140.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Higher-Degree Inexact Models: Examples, Hölder Smoothness, and Distance Objectives

Formalizes Section 3 examples of higher-degree inexact $(\delta, L, q)$-models and Section 9
non-smooth distance objectives for `arXiv:2405.16140v3` under standard Lean axioms.

## Main declarations
- **Relative gradient inexactness**: `HasRelativeGradErrorOn`,
  `HasRelativeGradErrorOn.norm_sandwich`, `HasRelativeGradErrorOn.norm_grad_le`,
  `isInexactOracleAt_of_relativeGradError`, `isInexactModelAt_of_relativeGradError`.
- **Finite-sum optimization and absolute gradient inexactness**: `isSmoothOn_sum`,
  `miniBatchGrad`, `HasAbsoluteGradErrorOn`, `isInexactOracleAt_of_absoluteGradError`,
  `isInexactModelAt_of_absoluteGradError`.
- **Computations at shifted points**: `isInexactOracleAt_of_shiftedPoint`,
  `isInexactModelAt_of_shiftedPoint`.
- **Hölder-continuous subgradients and weaker smoothness**: `HasHolderSubgradOn`,
  `HasHolderSubgradOn.convexOn`, `HasHolderSubgradOn.apply_le_add_inner_add_rpow`,
  `paperHolderLip`, `repairedHolderLip`, `repairedHolderLip_one`, `repairedHolderLip_zero_eq`,
  `repairedHolderLip_pos`, `holder_rpow_le_repairedHolderLip`,
  `counterexample_example_3_9_paperHolderLip`, `isInexactModelOn_of_hasHolderGradOn`,
  `isInexactModelOn_of_hasHolderSubgradOn`, `isConvexInexactModelOn_of_hasHolderSubgradOn`.
- **Non-smooth distance objectives**: `bestApproxObj`, `fermatTorricelliObj`, `normSubgrad`,
  `norm_normSubgrad_le_one`, `normSubgrad_mem_hilbertSubdiff`, `hasHolderSubgradOn_bestApproxObj`,
  `isConvexInexactModelOn_bestApproxObj`, `isMinOn_bestApproxObj_closedBall`,
  `sInf_bestApproxObj_closedBall`.

## Source correspondence
Formalizes Section 3 Examples and Section 9 test-problem objectives of
`main_arxiv.tex` (`arXiv:2405.16140v3`):
`\label{ex:relative_error}`, `\eqref{relative_noise}`, `\label{ex1_inexact}`,
`\eqref{absolute_error}`, `\label{ex2_inexact}`, `\label{ex4_inexact}`, `\eqref{holder_cond}`,
`\eqref{12021jh}`, `\eqref{ewed45s}`, `\eqref{best_approx_prob}`, and `\eqref{Fermat_prob}`.

## Formalization notes
In Example 3.9, Eq. (3.11) (`arXiv:2405.16140v3`), `paperHolderLip` omits an overall factor of
$2$: weighted AM-GM yields $\frac{L_\nu}{1 + \nu} t^{1 + \nu} \le
L_{\mathrm{paper}}(\delta) t^2 + \delta t^q = \frac{2 L_{\mathrm{paper}}(\delta)}{2} t^2 +
\delta t^q$. We prove `counterexample_example_3_9_paperHolderLip` on `EuclideanSpace ℝ (Fin 1)`
($\nu = q = 1/2$, $L_\nu = 3/2$, $\delta = 1/3$) and prove the repaired bound with
`repairedHolderLip Lν ν q δ = 2 * paperHolderLip Lν ν q δ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16140

open Set Filter Topology BigOperators
open scoped InnerProductSpace

/-! ### 1. Relative gradient inexactness -/

section RelativeGradError

variable {E : Type*} [NormedAddCommGroup E]

/-- Relative gradient inexactness on $Q$: $\alpha \in (0, 1)$ and
$\|\widetilde{\nabla} f(x) - \nabla f(x)\| \le \alpha \|\nabla f(x)\|$ for all $x \in Q$. -/
def HasRelativeGradErrorOn (Q : Set E) (α : ℝ) (g gTilde : E → E) : Prop :=
  α ∈ Ioo (0 : ℝ) 1 ∧ ∀ x ∈ Q, ‖gTilde x - g x‖ ≤ α * ‖g x‖

theorem hasRelativeGradErrorOn_def (Q : Set E) (α : ℝ) (g gTilde : E → E) :
    HasRelativeGradErrorOn Q α g gTilde =
      (α ∈ Ioo (0 : ℝ) 1 ∧ ∀ x ∈ Q, ‖gTilde x - g x‖ ≤ α * ‖g x‖) := by rfl

@[simp, grind =] theorem hasRelativeGradErrorOn_iff {Q : Set E} {α : ℝ} {g gTilde : E → E} :
    HasRelativeGradErrorOn Q α g gTilde ↔
      α ∈ Ioo (0 : ℝ) 1 ∧ ∀ x ∈ Q, ‖gTilde x - g x‖ ≤ α * ‖g x‖ := by rfl

/-- Two-sided norm sandwich $(1 - \alpha) \|g(x)\| \le \|\widetilde{g}(x)\| \le
(1 + \alpha) \|g(x)\|$ on $Q$. -/
theorem HasRelativeGradErrorOn.norm_sandwich {Q : Set E} {α : ℝ} {g gTilde : E → E}
    (h : HasRelativeGradErrorOn Q α g gTilde) {x : E} (hx : x ∈ Q) :
    (1 - α) * ‖g x‖ ≤ ‖gTilde x‖ ∧ ‖gTilde x‖ ≤ (1 + α) * ‖g x‖ := by
  have herr := h.2 x hx
  have h1 := norm_sub_norm_le (g x) (gTilde x); rw [norm_sub_rev] at h1
  exact ⟨by linarith, by linarith [norm_sub_norm_le (gTilde x) (g x)]⟩

/-- Upper bound $\|g(x)\| \le \frac{1}{1 - \alpha} \|\widetilde{g}(x)\|$ on $Q$. -/
theorem HasRelativeGradErrorOn.norm_grad_le {Q : Set E} {α : ℝ} {g gTilde : E → E}
    (h : HasRelativeGradErrorOn Q α g gTilde) {x : E} (hx : x ∈ Q) :
    ‖g x‖ ≤ 1 / (1 - α) * ‖gTilde x‖ := by
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr h.1.2)]
  linarith [(h.norm_sandwich hx).1]

variable [InnerProductSpace ℝ E]

/-- Smoothness and relative gradient inexactness yield a degree-1 inexact oracle at $y \in Q$. -/
theorem isInexactOracleAt_of_relativeGradError {Q : Set E} {Lf α : ℝ} {f : E → ℝ}
    {g gTilde : E → E} (hf : IsSmoothOn Q Lf f g) (herr : HasRelativeGradErrorOn Q α g gTilde)
    {y : E} (hy : y ∈ Q) :
    IsInexactOracleAt Q (α / (1 - α) * ‖gTilde y‖) Lf 1 f (f y) (gTilde y) y := by
  rw [isSmoothOn_iff] at hf; rw [isInexactOracleAt_iff]
  have hα0 : 0 < α := herr.1.1; have h1α : 0 < 1 - α := sub_pos.mpr herr.1.2
  refine ⟨by positivity, hf.1, ⟨zero_le_one, one_lt_two⟩, hy, fun x hx ↦ ?_⟩
  have hsm := hf.2 x hx y hy
  have hinner : ⟪g y, x - y⟫_ℝ = ⟪gTilde y, x - y⟫_ℝ + ⟪g y - gTilde y, x - y⟫_ℝ := by
    rw [inner_sub_left]; ring
  have hcs : ⟪g y - gTilde y, x - y⟫_ℝ ≤ ‖gTilde y - g y‖ * ‖x - y‖ := by
    simpa [norm_sub_rev] using real_inner_le_norm (g y - gTilde y) (x - y)
  have hbound : ‖gTilde y - g y‖ ≤ α / (1 - α) * ‖gTilde y‖ := by
    have hmul := mul_le_mul_of_nonneg_left (herr.norm_grad_le hy) hα0.le
    linarith [herr.2 y hy, show α * (1 / (1 - α) * ‖gTilde y‖) = α / (1 - α) * ‖gTilde y‖ by ring]
  have hprod := mul_le_mul_of_nonneg_right hbound (norm_nonneg (x - y))
  rw [Real.rpow_one]; linarith

/-- Smoothness on convex $Q$ and relative gradient error yield a degree-1 inexact model at $y$. -/
theorem isInexactModelAt_of_relativeGradError {Q : Set E} (hQ : Convex ℝ Q) {Lf α : ℝ}
    {f : E → ℝ} {g gTilde : E → E} (hf : IsSmoothOn Q Lf f g)
    (herr : HasRelativeGradErrorOn Q α g gTilde) {y : E} (hy : y ∈ Q) :
    IsInexactModelAt Q (α / (1 - α) * ‖gTilde y‖) Lf 1 f (f y) (fun x ↦ ⟪gTilde y, x - y⟫_ℝ) y :=
  (isInexactOracleAt_iff_isInexactModelAt hQ).mp
    (isInexactOracleAt_of_relativeGradError hf herr hy)

end RelativeGradError

/-! ### 2. Finite-sum optimization and absolute gradient inexactness -/

section AbsoluteGradError

variable {E : Type*} [NormedAddCommGroup E]

/-- Absolute gradient inexactness on $Q$: $\Delta \ge 0$ and
$\|\nabla f(x) - \widetilde{\nabla} f(x)\| \le \Delta$ for all $x \in Q$. -/
def HasAbsoluteGradErrorOn (Q : Set E) (Δ : ℝ) (g gTilde : E → E) : Prop :=
  0 ≤ Δ ∧ ∀ x ∈ Q, ‖g x - gTilde x‖ ≤ Δ

theorem hasAbsoluteGradErrorOn_def (Q : Set E) (Δ : ℝ) (g gTilde : E → E) :
    HasAbsoluteGradErrorOn Q Δ g gTilde = (0 ≤ Δ ∧ ∀ x ∈ Q, ‖g x - gTilde x‖ ≤ Δ) := by rfl

@[simp, grind =] theorem hasAbsoluteGradErrorOn_iff {Q : Set E} {Δ : ℝ} {g gTilde : E → E} :
    HasAbsoluteGradErrorOn Q Δ g gTilde ↔ 0 ≤ Δ ∧ ∀ x ∈ Q, ‖g x - gTilde x‖ ≤ Δ := by rfl

variable [InnerProductSpace ℝ E]

/-- A nonempty finite sum of $L_i$-smooth functions on $Q$ is $(\sum_i L_i)$-smooth on $Q$. -/
theorem isSmoothOn_sum {ι : Type*} {Q : Set E} (s : Finset ι) (hs : s.Nonempty) (L : ι → ℝ)
    (f : ι → E → ℝ) (g : ι → E → E) (hf : ∀ i ∈ s, IsSmoothOn Q (L i) (f i) (g i)) :
    IsSmoothOn Q (∑ i ∈ s, L i) (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, g i x) := by
  rw [isSmoothOn_iff]
  refine ⟨Finset.sum_pos (fun i hi ↦ (isSmoothOn_iff.mp (hf i hi)).1) hs, fun x hx y hy ↦ ?_⟩
  have hsum := Finset.sum_le_sum fun i hi ↦ (isSmoothOn_iff.mp (hf i hi)).2 x hx y hy
  simpa only [Finset.sum_add_distrib, ← sum_inner, ← Finset.sum_mul, ← Finset.sum_div] using hsum

/-- Mini-batch stochastic gradient estimator
$\widetilde{\nabla} f(x) = \frac{1}{|\mathcal{S}|} \sum_{i \in \mathcal{S}} g_i(x)$. -/
def miniBatchGrad {ι : Type*} (S : Finset ι) (g : ι → E → E) (x : E) : E :=
  ((S.card : ℝ)⁻¹) • ∑ i ∈ S, g i x

theorem miniBatchGrad_def {ι : Type*} (S : Finset ι) (g : ι → E → E) :
    miniBatchGrad S g = fun x ↦ ((S.card : ℝ)⁻¹) • ∑ i ∈ S, g i x := by rfl

@[simp, grind =]
theorem miniBatchGrad_apply {ι : Type*} (S : Finset ι) (g : ι → E → E) (x : E) :
    miniBatchGrad S g x = ((S.card : ℝ)⁻¹) • ∑ i ∈ S, g i x := by rfl

/-- Smoothness and absolute gradient error give a degree-1 $(\Delta, L_f)$-oracle at $y \in Q$. -/
theorem isInexactOracleAt_of_absoluteGradError {Q : Set E} {Lf Δ : ℝ} {f : E → ℝ}
    {g gTilde : E → E} (hf : IsSmoothOn Q Lf f g) (herr : HasAbsoluteGradErrorOn Q Δ g gTilde)
    {y : E} (hy : y ∈ Q) :
    IsInexactOracleAt Q Δ Lf 1 f (f y) (gTilde y) y := by
  rw [isSmoothOn_iff] at hf; rw [isInexactOracleAt_iff]
  refine ⟨herr.1, hf.1, ⟨zero_le_one, one_lt_two⟩, hy, fun x hx ↦ ?_⟩
  have hsm := hf.2 x hx y hy
  have hinner : ⟪g y, x - y⟫_ℝ = ⟪gTilde y, x - y⟫_ℝ + ⟪g y - gTilde y, x - y⟫_ℝ := by
    rw [inner_sub_left]; ring
  have hcs := real_inner_le_norm (g y - gTilde y) (x - y)
  have hprod := mul_le_mul_of_nonneg_right (herr.2 y hy) (norm_nonneg (x - y))
  rw [Real.rpow_one]; linarith

/-- Smoothness on convex $Q$ and absolute error give a $(\Delta, L_f, 1)$-model at $y \in Q$. -/
theorem isInexactModelAt_of_absoluteGradError {Q : Set E} (hQ : Convex ℝ Q) {Lf Δ : ℝ}
    {f : E → ℝ} {g gTilde : E → E} (hf : IsSmoothOn Q Lf f g)
    (herr : HasAbsoluteGradErrorOn Q Δ g gTilde) {y : E} (hy : y ∈ Q) :
    IsInexactModelAt Q Δ Lf 1 f (f y) (fun x ↦ ⟪gTilde y, x - y⟫_ℝ) y :=
  (isInexactOracleAt_iff_isInexactModelAt hQ).mp
    (isInexactOracleAt_of_absoluteGradError hf herr hy)

end AbsoluteGradError

/-! ### 3. Computations at shifted points -/

section ShiftedPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluating an $L_f$-Lipschitz gradient at a shifted point $\widehat{y} \in Q$ with
$\|y - \widehat{y}\| \le \Delta$ gives a $(\Delta L_f, L_f, 1)$-oracle at $y \in Q$. -/
theorem isInexactOracleAt_of_shiftedPoint {Q : Set E} (hQ : Convex ℝ Q) {Lf Δ : ℝ} {f : E → ℝ}
    {g : E → E} (hf : HasLipschitzGradOn Q Lf f g) {y yHat : E} (hy : y ∈ Q) (hyHat : yHat ∈ Q)
    (hΔ : 0 ≤ Δ) (hshift : ‖y - yHat‖ ≤ Δ) :
    IsInexactOracleAt Q (Δ * Lf) Lf 1 f (f y) (g yHat) y := by
  have hsm := isSmoothOn_iff.mp (IsSmoothOn.of_hasLipschitzGradOn hQ hf)
  rw [hasLipschitzGradOn_iff] at hf; rw [isInexactOracleAt_iff]
  refine ⟨mul_nonneg hΔ hf.1.le, hf.1, ⟨zero_le_one, one_lt_two⟩, hy, fun x hx ↦ ?_⟩
  have hub := hsm.2 x hx y hy
  have hinner : ⟪g y, x - y⟫_ℝ = ⟪g yHat, x - y⟫_ℝ + ⟪g y - g yHat, x - y⟫_ℝ := by
    rw [inner_sub_left]; ring
  have hcs := real_inner_le_norm (g y - g yHat) (x - y)
  have hlip : ‖g y - g yHat‖ ≤ Δ * Lf := by
    linarith [hf.2.2 y hy yHat hyHat, mul_le_mul_of_nonneg_left hshift hf.1.le,
      mul_comm Lf Δ]
  have hprod := mul_le_mul_of_nonneg_right hlip (norm_nonneg (x - y))
  rw [Real.rpow_one]; linarith

/-- Evaluating an $L_f$-Lipschitz gradient at a shifted point $\widehat{y} \in Q$ with
$\|y - \widehat{y}\| \le \Delta$ gives a $(\Delta L_f, L_f, 1)$-model at $y \in Q$. -/
theorem isInexactModelAt_of_shiftedPoint {Q : Set E} (hQ : Convex ℝ Q) {Lf Δ : ℝ} {f : E → ℝ}
    {g : E → E} (hf : HasLipschitzGradOn Q Lf f g) {y yHat : E} (hy : y ∈ Q) (hyHat : yHat ∈ Q)
    (hΔ : 0 ≤ Δ) (hshift : ‖y - yHat‖ ≤ Δ) :
    IsInexactModelAt Q (Δ * Lf) Lf 1 f (f y) (fun x ↦ ⟪g yHat, x - y⟫_ℝ) y :=
  (isInexactOracleAt_iff_isInexactModelAt hQ).mp
    (isInexactOracleAt_of_shiftedPoint hQ hf hy hyHat hΔ hshift)

end ShiftedPoint

/-! ### 4. Hölder-continuous subgradients and weaker smoothness -/

section HolderSubgrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hölder continuity of subgradients on $Q$: $\nu \in [0, 1]$, $L_\nu > 0$,
$g(x) \in \partial_Q f(x)$ on $Q$, and $\|g(x) - g(y)\| \le L_\nu \|x - y\|^\nu$ on $Q$. -/
def HasHolderSubgradOn (Q : Set E) (ν Lν : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  ν ∈ Icc (0 : ℝ) 1 ∧ 0 < Lν ∧ (∀ x ∈ Q, g x ∈ Optimization.subdiffOn Q f x) ∧
    ∀ x ∈ Q, ∀ y ∈ Q, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν

theorem hasHolderSubgradOn_def (Q : Set E) (ν Lν : ℝ) (f : E → ℝ) (g : E → E) :
    HasHolderSubgradOn Q ν Lν f g =
      (ν ∈ Icc (0 : ℝ) 1 ∧ 0 < Lν ∧ (∀ x ∈ Q, g x ∈ Optimization.subdiffOn Q f x) ∧
        ∀ x ∈ Q, ∀ y ∈ Q, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν) := by rfl

@[simp, grind =]
theorem hasHolderSubgradOn_iff {Q : Set E} {ν Lν : ℝ} {f : E → ℝ} {g : E → E} :
    HasHolderSubgradOn Q ν Lν f g ↔
      ν ∈ Icc (0 : ℝ) 1 ∧ 0 < Lν ∧ (∀ x ∈ Q, g x ∈ Optimization.subdiffOn Q f x) ∧
        ∀ x ∈ Q, ∀ y ∈ Q, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν := by rfl

/-- Any function admitting a subgradient selection on a convex set $Q$ is convex on $Q$. -/
theorem HasHolderSubgradOn.convexOn {Q : Set E} {ν Lν : ℝ} {f : E → ℝ} {g : E → E}
    (hQ : Convex ℝ Q) (h : HasHolderSubgradOn Q ν Lν f g) : ConvexOn ℝ Q f := by
  refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; set w : E := a • x + b • y; have hw := hQ hx hy ha hb hab
  have hwx := (Optimization.mem_subdiffOn_iff hw).mp (h.2.2.1 w hw) x hx
  have hwy := (Optimization.mem_subdiffOn_iff hw).mp (h.2.2.1 w hw) y hy
  have hinner : a * ⟪g w, x - w⟫_ℝ + b * ⟪g w, y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - w) + b • (y - w) = w - (a + b) • w by dsimp [w]; module,
      hab, one_smul, sub_self, inner_zero_right]
  nlinarith [mul_le_mul_of_nonneg_left hwx ha, mul_le_mul_of_nonneg_left hwy hb,
    show a * f w + b * f w = f w by rw [← add_mul, hab, one_mul]]

private lemma riemann_sum_rpow_le {ν : ℝ} (hν : 0 ≤ ν) {m : ℕ} (hm : 1 ≤ m) :
    (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ ν ≤
      1 / (1 + ν) + 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let pt : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
  rw [Finset.sum_range_succ, div_self hm_pos.ne', Real.one_rpow, mul_add, mul_one]
  have hsum_le : (1 / ((k + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range k, (pt j) ^ ν ≤
      ∑ j ∈ Finset.range k, ∫ t in pt j..pt (j + 1), t ^ ν := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hab : pt j ≤ pt (j + 1) :=
      div_le_div_of_nonneg_right (by push_cast; linarith) hm_pos.le
    rw [show (1 / ((k + 1 : ℕ) : ℝ)) * (pt j) ^ ν = ∫ _ in pt j..pt (j + 1), (pt j) ^ ν by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show pt (j + 1) - pt j = 1 / ((k + 1 : ℕ) : ℝ) by dsimp only [pt]; push_cast; ring]]
    exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      fun t ht ↦ Real.rpow_le_rpow (by positivity) ht.1 hν
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t : ℝ ↦ t ^ ν) (a := pt) (n := k)
    (fun _ _ ↦ intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hint_eval : ∫ t in pt 0..pt k, t ^ ν ≤ 1 / (1 + ν) := by
    rw [show pt k = 1 by dsimp only [pt]; exact div_self hm_pos.ne',
      integral_rpow (Or.inl (by linarith)), Real.one_rpow]
    have hp : 0 ≤ (pt 0) ^ (ν + 1) := Real.rpow_nonneg (by dsimp only [pt]; positivity) _
    have hle : (1 - (pt 0) ^ (ν + 1)) / (ν + 1) ≤ 1 / (ν + 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    simpa [add_comm] using hle
  linarith

/-- Fractional Taylor upper bound for functions with Hölder-continuous subgradients on convex $Q$:
$f(x) \le f(y) + \langle g(y), x - y \rangle + \frac{L_\nu}{1 + \nu} \|x - y\|^{1 + \nu}$
for all $x, y \in Q$ (including non-smooth $\nu = 0$). -/
theorem HasHolderSubgradOn.apply_le_add_inner_add_rpow {Q : Set E} {ν Lν : ℝ} {f : E → ℝ}
    {g : E → E} (hQ : Convex ℝ Q) (h : HasHolderSubgradOn Q ν Lν f g) {x y : E} (hx : x ∈ Q)
    (hy : y ∈ Q) :
    f x ≤ f y + ⟪g y, x - y⟫_ℝ + Lν / (1 + ν) * ‖x - y‖ ^ (1 + ν) := by
  have hν0 : 0 ≤ ν := h.1.1; have hLν : 0 < Lν := h.2.1
  have hstep : ∀ m : ℕ, 1 ≤ m → f x ≤ f y + ⟪g y, x - y⟫_ℝ +
      Lν / (1 + ν) * ‖x - y‖ ^ (1 + ν) + (Lν * ‖x - y‖ ^ (1 + ν)) / (m : ℝ) := by
    intro m hm; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let z : ℕ → E := fun j ↦ y + ((j : ℝ) / (m : ℝ)) • (x - y)
    have hz_mem : ∀ j ≤ m, z j ∈ Q := fun j hj ↦ by
      rw [show z j = (1 - (j : ℝ) / (m : ℝ)) • y + ((j : ℝ) / (m : ℝ)) • x by
        dsimp only [z]; module]
      exact hQ hy hx (sub_nonneg.mpr ((div_le_one hm_pos).mpr (Nat.cast_le.mpr hj)))
        (by positivity) (by ring)
    have hdiff : ∀ j ∈ Finset.range m, f (z (j + 1)) - f (z j) ≤
        (1 / (m : ℝ)) * ⟪g y, x - y⟫_ℝ +
          (1 / (m : ℝ)) * (Lν * (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ ν * ‖x - y‖ ^ (1 + ν)) := by
      intro j hj; have hjm : j < m := Finset.mem_range.mp hj
      have hzj := hz_mem j (le_of_lt hjm); have hzj1 := hz_mem (j + 1) hjm
      have hsub := (Optimization.mem_subdiffOn_iff hzj1).mp (h.2.2.1 (z (j + 1)) hzj1) (z j) hzj
      have hvec : z j - z (j + 1) = -((1 / (m : ℝ)) • (x - y)) := by
        dsimp only [z]
        rw [show y + ((j : ℝ) / (m : ℝ)) • (x - y) -
              (y + (((j + 1 : ℕ) : ℝ) / (m : ℝ)) • (x - y)) =
            ((j : ℝ) / (m : ℝ) - ((j + 1 : ℕ) : ℝ) / (m : ℝ)) • (x - y) by module,
          show (j : ℝ) / (m : ℝ) - ((j + 1 : ℕ) : ℝ) / (m : ℝ) = -(1 / (m : ℝ)) by
            push_cast; ring, neg_smul]
      rw [hvec, inner_neg_right, real_inner_smul_right,
        show ⟪g (z (j + 1)), x - y⟫_ℝ = ⟪g y, x - y⟫_ℝ + ⟪g (z (j + 1)) - g y, x - y⟫_ℝ by
          rw [inner_sub_left]; ring, mul_add] at hsub
      have hhol : ‖g (z (j + 1)) - g y‖ ≤
          Lν * (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ ν * ‖x - y‖ ^ ν := by
        have h1 := h.2.2.2 (z (j + 1)) hzj1 y hy
        have hr : 0 ≤ ((j + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
        rw [show z (j + 1) - y = (((j + 1 : ℕ) : ℝ) / (m : ℝ)) • (x - y) by dsimp only [z]; abel,
          norm_smul, Real.norm_of_nonneg hr, Real.mul_rpow hr (norm_nonneg _)] at h1
        linarith
      have hrpow : ‖x - y‖ ^ ν * ‖x - y‖ = ‖x - y‖ ^ (1 + ν) := by
        rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
        · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
        · rw [add_comm, Real.rpow_add hpos, Real.rpow_one]
      have hprod : ⟪g (z (j + 1)) - g y, x - y⟫_ℝ ≤
          Lν * (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ ν * ‖x - y‖ ^ (1 + ν) := calc
        ⟪g (z (j + 1)) - g y, x - y⟫_ℝ ≤ ‖g (z (j + 1)) - g y‖ * ‖x - y‖ := real_inner_le_norm _ _
        _ ≤ (Lν * (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ ν * ‖x - y‖ ^ ν) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right hhol (norm_nonneg _)
        _ = Lν * (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ ν * ‖x - y‖ ^ (1 + ν) := by rw [← hrpow]; ring
      linarith [mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 1 / m)]
    have hsum := Finset.sum_le_sum hdiff
    rw [Finset.sum_range_sub (fun j ↦ f (z j)) m, show z 0 = y by dsimp only [z]; simp,
      show z m = x by dsimp only [z]; rw [div_self hm_pos.ne', one_smul]; abel,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (m : ℝ) * ((1 / (m : ℝ)) * ⟪g y, x - y⟫_ℝ) = ⟪g y, x - y⟫_ℝ by
        field_simp [hm_pos.ne']] at hsum
    have hrsum : ∑ j ∈ Finset.range m,
        (1 / (m : ℝ)) * (Lν * (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ ν * ‖x - y‖ ^ (1 + ν)) =
        (Lν * ‖x - y‖ ^ (1 + ν)) *
          ((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ ν) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hriem := mul_le_mul_of_nonneg_left (riemann_sum_rpow_le hν0 hm)
      (by positivity : 0 ≤ Lν * ‖x - y‖ ^ (1 + ν))
    have hrhs : Lν * ‖x - y‖ ^ (1 + ν) * (1 / (1 + ν) + 1 / (m : ℝ)) =
        Lν / (1 + ν) * ‖x - y‖ ^ (1 + ν) + (Lν * ‖x - y‖ ^ (1 + ν)) / (m : ℝ) := by ring
    linarith [hrsum ▸ hsum]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set C : ℝ := Lν * ‖x - y‖ ^ (1 + ν); obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
  have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hms : C / ((m + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
    have h1 : C / ε < ((m + 1 : ℕ) : ℝ) := hm.trans (by push_cast; linarith)
    linarith [(div_lt_iff₀ hε).mp h1]
  linarith [hstep (m + 1) hm1]

/-- Literal smoothness constant $L(\delta)$ printed in the source for Hölder smoothness (omits a
factor of $2$; see `repairedHolderLip` and `counterexample_example_3_9_paperHolderLip`). -/
def paperHolderLip (Lν ν q δ : ℝ) : ℝ :=
  (1 + ν - q) / (2 - q) * (Lν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
    ((1 - ν) / (δ * (2 - q))) ^ ((1 - ν) / (1 + ν - q))

theorem paperHolderLip_def (Lν ν q δ : ℝ) :
    paperHolderLip Lν ν q δ =
      (1 + ν - q) / (2 - q) * (Lν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
        ((1 - ν) / (δ * (2 - q))) ^ ((1 - ν) / (1 + ν - q)) := by rfl

@[simp, grind =]
theorem paperHolderLip_apply (Lν ν q δ : ℝ) :
    paperHolderLip Lν ν q δ =
      (1 + ν - q) / (2 - q) * (Lν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
        ((1 - ν) / (δ * (2 - q))) ^ ((1 - ν) / (1 + ν - q)) := by rfl

/-- Corrected smoothness constant $L_{\mathrm{rep}}(\delta) = 2 L_{\mathrm{paper}}(\delta)$. -/
def repairedHolderLip (Lν ν q δ : ℝ) : ℝ := 2 * paperHolderLip Lν ν q δ

theorem repairedHolderLip_def (Lν ν q δ : ℝ) :
    repairedHolderLip Lν ν q δ = 2 * paperHolderLip Lν ν q δ := by rfl

@[simp, grind =]
theorem repairedHolderLip_apply (Lν ν q δ : ℝ) :
    repairedHolderLip Lν ν q δ = 2 * paperHolderLip Lν ν q δ := by rfl

/-- At $\nu = 1$, `repairedHolderLip Lν 1 q δ` simplifies to $L_\nu$ for every $q < 2$. -/
theorem repairedHolderLip_one (Lν : ℝ) {q : ℝ} (δ : ℝ) (hq : q < 2) :
    repairedHolderLip Lν 1 q δ = Lν := by
  have h2q : 2 - q ≠ 0 := (sub_pos.mpr hq).ne'
  rw [repairedHolderLip_def, paperHolderLip_def, show (1 : ℝ) + 1 - q = 2 - q by ring, sub_self,
    show (1 : ℝ) + 1 = 2 by norm_num, div_self h2q, zero_div, zero_div, Real.rpow_zero,
    Real.rpow_one]
  ring

/-- At $q = 0$, `repairedHolderLip` agrees with `Optimization.holderQuadraticScale` at $2\delta$.
-/
theorem repairedHolderLip_zero_eq {Lν ν δ : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) (hLν : 0 ≤ Lν)
    (hδ : 0 < δ) :
    repairedHolderLip Lν ν 0 δ = Optimization.holderQuadraticScale ν Lν (2 * δ) := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν_lt
  · rw [repairedHolderLip_one Lν δ zero_lt_two, Optimization.holderQuadraticScale_one]
  · have h1p : 0 < 1 + ν := by linarith [hν.1]
    have h1m : 0 < 1 - ν := sub_pos.mpr hν_lt
    rw [repairedHolderLip_def, paperHolderLip_def, Optimization.holderQuadraticScale_def]
    simp only [sub_zero]; rw [Real.div_rpow hLν h1p.le,
      show (1 - ν) / (δ * 2) = (1 + ν) * ((1 - ν) / ((1 + ν) * (2 * δ))) by
        field_simp [h1p.ne', hδ.ne'], Real.mul_rpow h1p.le (by positivity)]
    have hcombine : (1 + ν) * (1 + ν) ^ ((1 - ν) / (1 + ν)) = (1 + ν) ^ (2 / (1 + ν)) := by
      rw [← Real.rpow_one_add' h1p.le (by positivity)]
      congr 1; field_simp [h1p.ne']; ring
    have hpow_ne : (1 + ν) ^ (2 / (1 + ν)) ≠ 0 := (Real.rpow_pos_of_pos h1p _).ne'
    calc 2 * ((1 + ν) / 2 * (Lν ^ (2 / (1 + ν)) / (1 + ν) ^ (2 / (1 + ν))) *
            ((1 + ν) ^ ((1 - ν) / (1 + ν)) *
              ((1 - ν) / ((1 + ν) * (2 * δ))) ^ ((1 - ν) / (1 + ν))))
        = ((1 + ν) * (1 + ν) ^ ((1 - ν) / (1 + ν))) / (1 + ν) ^ (2 / (1 + ν)) *
            (((1 - ν) / ((1 + ν) * (2 * δ))) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))) := by
          ring
      _ = ((1 - ν) / ((1 + ν) * (2 * δ))) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
          rw [hcombine, div_self hpow_ne, one_mul]

/-- Positivity of `repairedHolderLip Lν ν q δ` for $\nu \in [0, 1]$, $L_\nu > 0$, $\delta > 0$,
and $q \in [0, 1 + \nu)$. -/
theorem repairedHolderLip_pos {Lν ν q δ : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) (hLν : 0 < Lν)
    (hδ : 0 < δ) (hq : q ∈ Ico (0 : ℝ) (1 + ν)) : 0 < repairedHolderLip Lν ν q δ := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν_lt
  · rw [repairedHolderLip_one Lν δ (by linarith [hq.2])]; exact hLν
  · rw [repairedHolderLip_def, paperHolderLip_def]
    have h1p : 0 < 1 + ν := by linarith [hν.1]
    have h1m : 0 < 1 - ν := sub_pos.mpr hν_lt
    have hnum : 0 < 1 + ν - q := sub_pos.mpr hq.2
    have h2q : 0 < 2 - q := by linarith [hq.2, hν.2]
    positivity

/-- Corrected Young inequality: $\frac{L_\nu}{1 + \nu} t^{1 + \nu} \le
\frac{L_{\mathrm{rep}}(\delta)}{2} t^2 + \delta t^q$ for $t \ge 0$, $\nu \in [0, 1]$,
$L_\nu \ge 0$, $\delta > 0$, and $q \in [0, 1 + \nu)$. -/
theorem holder_rpow_le_repairedHolderLip {Lν ν q δ t : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) (hLν : 0 ≤ Lν)
    (hδ : 0 < δ) (hq : q ∈ Ico (0 : ℝ) (1 + ν)) (ht : 0 ≤ t) :
    Lν / (1 + ν) * t ^ (1 + ν) ≤ repairedHolderLip Lν ν q δ / 2 * t ^ 2 + δ * t ^ q := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν_lt
  · rw [repairedHolderLip_one Lν δ (by linarith [hq.2]),
      show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    linarith [show 0 ≤ δ * t ^ q by positivity]
  · have h1p : 0 < 1 + ν := by linarith [hν.1]
    have h1m : 0 < 1 - ν := sub_pos.mpr hν_lt
    have hnum : 0 < 1 + ν - q := sub_pos.mpr hq.2
    have h2q : 0 < 2 - q := by linarith [hq.2, hν.2]
    set w₁ : ℝ := (1 + ν - q) / (2 - q); set w₂ : ℝ := (1 - ν) / (2 - q)
    set a : ℝ := (Lν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
      ((1 - ν) / (δ * (2 - q))) ^ ((1 - ν) / (1 + ν - q)) * t ^ 2
    set b : ℝ := δ * (2 - q) / (1 - ν) * t ^ q
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁)
      (by positivity : 0 ≤ w₂) (by positivity : 0 ≤ a) (by positivity : 0 ≤ b)
      (by dsimp only [w₁, w₂]; field_simp [h2q.ne']; ring)
    have hprod : a ^ w₁ * b ^ w₂ = Lν / (1 + ν) * t ^ (1 + ν) := by
      have ha_pow : a ^ w₁ =
          Lν / (1 + ν) * ((1 - ν) / (δ * (2 - q))) ^ w₂ * t ^ (2 * w₁) := by
        dsimp only [a]
        rw [Real.mul_rpow (by positivity) (sq_nonneg t),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht,
          show (2 - q) / (1 + ν - q) * w₁ = 1 by dsimp only [w₁]; field_simp [h2q.ne', hnum.ne'],
          show (1 - ν) / (1 + ν - q) * w₁ = w₂ by
            dsimp only [w₁, w₂]; field_simp [h2q.ne', hnum.ne'],
          Real.rpow_one]; push_cast; rfl
      have hb_pow : b ^ w₂ = (δ * (2 - q) / (1 - ν)) ^ w₂ * t ^ (q * w₂) := by
        dsimp only [b]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht _), ← Real.rpow_mul ht]
      have hcancel : ((1 - ν) / (δ * (2 - q))) ^ w₂ * (δ * (2 - q) / (1 - ν)) ^ w₂ = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show (1 - ν) / (δ * (2 - q)) * (δ * (2 - q) / (1 - ν)) = 1 by
            field_simp [h1m.ne', hδ.ne', h2q.ne'], Real.one_rpow]
      have ht_prod : t ^ (2 * w₁) * t ^ (q * w₂) = t ^ (1 + ν) := by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · rw [Real.zero_rpow (by positivity : (0 : ℝ) < 2 * w₁).ne', zero_mul,
            Real.zero_rpow h1p.ne']
        · rw [← Real.rpow_add ht_pos,
            show 2 * w₁ + q * w₂ = 1 + ν by dsimp only [w₁, w₂]; field_simp [h2q.ne']; ring]
      rw [ha_pow, hb_pow]
      calc Lν / (1 + ν) * ((1 - ν) / (δ * (2 - q))) ^ w₂ * t ^ (2 * w₁) *
            ((δ * (2 - q) / (1 - ν)) ^ w₂ * t ^ (q * w₂))
          = Lν / (1 + ν) *
              (((1 - ν) / (δ * (2 - q))) ^ w₂ * (δ * (2 - q) / (1 - ν)) ^ w₂) *
              (t ^ (2 * w₁) * t ^ (q * w₂)) := by ring
        _ = Lν / (1 + ν) * t ^ (1 + ν) := by rw [hcancel, ht_prod, mul_one]
    have hrhs : w₁ * a + w₂ * b = repairedHolderLip Lν ν q δ / 2 * t ^ 2 + δ * t ^ q := by
      rw [repairedHolderLip_def, paperHolderLip_def]; dsimp only [w₁, w₂, a, b]
      have h2t : (1 - ν) / (2 - q) * (δ * (2 - q) / (1 - ν) * t ^ q) = δ * t ^ q := by
        field_simp [h2q.ne', h1m.ne']
      linarith
    linarith

/-- On convex $Q$, `Optimization.HasHolderGradOn ν Lν f g Q` ($L_\nu > 0$) yields a global
$(\delta, L_{\mathrm{rep}}(\delta), q)$-model on $Q$ for $\delta > 0$ and $q \in [0, 1 + \nu)$. -/
theorem isInexactModelOn_of_hasHolderGradOn {Q : Set E} (hQ : Convex ℝ Q) {ν Lν δ q : ℝ}
    {f : E → ℝ} {g : E → E} (hf : Optimization.HasHolderGradOn ν Lν f g Q) (hLν : 0 < Lν)
    (hδ : 0 < δ) (hq : q ∈ Ico (0 : ℝ) (1 + ν)) :
    IsInexactModelOn Q δ (repairedHolderLip Lν ν q δ) q f f (fun x y ↦ ⟪g y, x - y⟫_ℝ) := by
  have hν : ν ∈ Icc (0 : ℝ) 1 := ⟨hf.nu_nonneg, hf.nu_le_one⟩
  have hq2 : q ∈ Ico (0 : ℝ) 2 := ⟨hq.1, lt_of_lt_of_le hq.2 (by linarith [hν.2])⟩
  have hLpos := repairedHolderLip_pos hν hLν hδ hq
  rw [isInexactModelOn_iff]; refine ⟨hδ.le, hLpos, hq2, fun y hy ↦ ?_⟩
  rw [isInexactModelAt_iff]
  refine ⟨hδ.le, hLpos, hq2, hy, convexOn_inner_sub hQ (g y) y, by simp, fun x hx ↦ ?_⟩
  have hcurv := (hf.hasHolderCurvatureOn hQ).apply_le hy hx; rw [norm_sub_rev] at hcurv
  linarith [holder_rpow_le_repairedHolderLip hν hLν.le hδ hq (norm_nonneg (x - y))]

/-- On convex $Q$, `HasHolderSubgradOn Q ν Lν f g` yields a global
$(\delta, L_{\mathrm{rep}}(\delta), q)$-model on $Q$ for $\delta > 0$ and $q \in [0, 1 + \nu)$. -/
theorem isInexactModelOn_of_hasHolderSubgradOn {Q : Set E} (hQ : Convex ℝ Q) {ν Lν δ q : ℝ}
    {f : E → ℝ} {g : E → E} (hf : HasHolderSubgradOn Q ν Lν f g) (hδ : 0 < δ)
    (hq : q ∈ Ico (0 : ℝ) (1 + ν)) :
    IsInexactModelOn Q δ (repairedHolderLip Lν ν q δ) q f f (fun x y ↦ ⟪g y, x - y⟫_ℝ) := by
  have hq2 : q ∈ Ico (0 : ℝ) 2 := ⟨hq.1, lt_of_lt_of_le hq.2 (by linarith [hf.1.2])⟩
  have hLpos := repairedHolderLip_pos hf.1 hf.2.1 hδ hq
  rw [isInexactModelOn_iff]; refine ⟨hδ.le, hLpos, hq2, fun y hy ↦ ?_⟩
  rw [isInexactModelAt_iff]
  refine ⟨hδ.le, hLpos, hq2, hy, convexOn_inner_sub hQ (g y) y, by simp, fun x hx ↦ ?_⟩
  linarith [hf.apply_le_add_inner_add_rpow hQ hx hy,
    holder_rpow_le_repairedHolderLip hf.1 hf.2.1.le hδ hq (norm_nonneg (x - y))]

/-- On convex $Q$, `HasHolderSubgradOn Q ν Lν f g` yields a global convex
$(\delta, L_{\mathrm{rep}}(\delta), q)$-model on $Q$ for $\delta > 0$ and $q \in [0, 1 + \nu)$. -/
theorem isConvexInexactModelOn_of_hasHolderSubgradOn {Q : Set E} (hQ : Convex ℝ Q) {ν Lν δ q : ℝ}
    {f : E → ℝ} {g : E → E} (hf : HasHolderSubgradOn Q ν Lν f g) (hδ : 0 < δ)
    (hq : q ∈ Ico (0 : ℝ) (1 + ν)) :
    IsConvexInexactModelOn Q δ (repairedHolderLip Lν ν q δ) q f f (fun x y ↦ ⟪g y, x - y⟫_ℝ) := by
  have hmod := isInexactModelOn_iff.mp (isInexactModelOn_of_hasHolderSubgradOn hQ hf hδ hq)
  rw [isConvexInexactModelOn_iff]
  refine ⟨hf.convexOn hQ, hmod.1, hmod.2.1, hmod.2.2.1, fun y hy ↦ ?_⟩
  rw [isConvexInexactModelAt_iff]
  refine ⟨hf.convexOn hQ, hmod.2.2.2 y hy, fun x hx ↦ ?_⟩
  linarith [(Optimization.mem_subdiffOn_iff hy).mp (hf.2.2.1 y hy) x hx]

end HolderSubgrad

/-! ### 5. Counterexample to the unscaled formula for $L(\delta)$ -/

section Counterexample

/-- Explicit counterexample to `paperHolderLip` on $Q = [0, 2] \subset \mathbb{R}^1$ with
$\nu = 1/2$, $L_\nu = 3/2$, $q = 1/2$, $\delta = 1/3$, and $f(x) = \max(0, x_0)^{3/2}$ at
$y = 0$, $x = 1$. -/
theorem counterexample_example_3_9_paperHolderLip :
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 2}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (max 0 (x 0)) ^ (3 / 2 : ℝ)
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![(3 / 2 : ℝ) * Real.sqrt (max 0 (x 0))]
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    Convex ℝ Q ∧ IsCompact Q ∧
      HasHolderSubgradOn Q (1 / 2) (3 / 2) f g ∧
      Optimization.HasHolderGradOn (1 / 2) (3 / 2) f g Q ∧
      (0 : ℝ) < 1 / 3 ∧ (1 / 2 : ℝ) ∈ Ico (0 : ℝ) (1 + 1 / 2) ∧
      y ∈ Q ∧ x ∈ Q ∧
      paperHolderLip (3 / 2) (1 / 2) (1 / 2) (1 / 3) / 2 * ‖x - y‖ ^ 2 +
          (1 / 3 : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ) <
        ((3 / 2 : ℝ) / (1 + 1 / 2)) * ‖x - y‖ ^ (1 + 1 / 2 : ℝ) ∧
      ¬ IsInexactModelAt Q (1 / 3) (paperHolderLip (3 / 2) (1 / 2) (1 / 2) (1 / 3)) (1 / 2) f
          (f y) (fun z ↦ ⟪g y, z - y⟫_ℝ) y := by
  intro Q f g y x; set u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hu : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u]
  have hu_in : ∀ z : EuclideanSpace ℝ (Fin 1), ⟪u, z⟫_ℝ = z 0 := fun z ↦ by
    rw [PiLp.inner_apply]; simp [u]
  have hgrad : Optimization.HasHolderGradOn (1 / 2) (3 / 2) f g Q := by
    have hf_eq : f = fun z ↦
        ((3 / 2 : ℝ) / (1 + 1 / 2)) * (max 0 ⟪u, z⟫_ℝ) ^ (1 + 1 / 2 : ℝ) := by
      ext z; dsimp only [f]
      rw [hu_in, show (3 / 2 : ℝ) / (1 + 1 / 2) = 1 by norm_num,
        show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, one_mul]
    have hg_eq : g = fun z ↦ ((3 / 2 : ℝ) * (max 0 ⟪u, z⟫_ℝ) ^ (1 / 2 : ℝ)) • u := by
      ext z i; fin_cases i; rw [hu_in, ← Real.sqrt_eq_rpow]; simp [g, u]
    refine (?_ : Optimization.HasHolderGradOn (1 / 2) (3 / 2) f g Set.univ).subset (subset_univ Q)
    rw [hf_eq, hg_eq]
    exact Optimization.hasHolderGradOn_max_inner_rpow (by norm_num) (by norm_num) (by norm_num) hu
  have hQ_conv : Convex ℝ Q := fun a ha b hb s t hs ht hst ↦ by
    change (s • a + t • b) 0 ∈ Icc (0 : ℝ) 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
  have hQ_comp : IsCompact Q := by
    have heq : Q = (EuclideanSpace.equiv (Fin 1) ℝ).symm ''
        Set.pi Set.univ (fun _ : Fin 1 ↦ Icc (0 : ℝ) 2) := by
      ext z; refine ⟨fun hz ↦ ⟨fun _ ↦ z 0, fun i _ ↦ by fin_cases i; exact hz, ?_⟩, ?_⟩
      · ext i; fin_cases i; rfl
      · rintro ⟨w, hw, rfl⟩; exact hw 0 (mem_univ 0)
    rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
  have hsubgrad : HasHolderSubgradOn Q (1 / 2) (3 / 2) f g := by
    have hconv_f : ConvexOn ℝ Q f := ⟨hQ_conv, fun a ha b hb s t hs ht hst ↦ by
      dsimp only [f]; rw [max_eq_right ha.1, max_eq_right hb.1,
        max_eq_right (show (0 : ℝ) ≤ (s • a + t • b) 0 by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [ha.1, hb.1])]
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        (convexOn_rpow (p := (3 / 2 : ℝ)) (by norm_num)).2 ha.1 hb.1 hs ht hst⟩
    rw [hasHolderSubgradOn_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, fun z hz ↦ ?_, fun a ha b hb ↦
      hgrad.norm_sub_le hb ha⟩
    rw [Optimization.mem_subdiffOn_iff hz]; exact fun w hw ↦ by
      simpa only [innerSL_apply_apply] using convexOn_apply_add_fderivWithin_le hconv_f
        hz hw (hgrad.hasFDerivAt hz).hasFDerivWithinAt
  have hy_mem : y ∈ Q := by change y 0 ∈ Icc (0 : ℝ) 2; simp [y]
  have hx_mem : x ∈ Q := by change x 0 ∈ Icc (0 : ℝ) 2; simp [x]
  have hnorm_xy : ‖x - y‖ = 1 := by simpa [y, x] using hu
  have hpaper : paperHolderLip (3 / 2) (1 / 2) (1 / 2) (1 / 3) = 2 / 3 := by
    rw [paperHolderLip_def, show (3 / 2 : ℝ) / (1 + 1 / 2) = 1 by norm_num,
      show (1 : ℝ) + 1 / 2 - 1 / 2 = 1 by norm_num, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      show (1 - (1 / 2 : ℝ)) / ((1 / 3 : ℝ) * (3 / 2)) = 1 by norm_num,
      Real.one_rpow, Real.one_rpow]; norm_num
  refine ⟨hQ_conv, hQ_comp, hsubgrad, hgrad, by norm_num, ⟨by norm_num, by norm_num⟩,
    hy_mem, hx_mem, by rw [hpaper, hnorm_xy, Real.one_rpow, Real.one_rpow]; norm_num,
    fun hmod ↦ ?_⟩
  have hub := (isInexactModelAt_iff.mp hmod).2.2.2.2.2.2 x hx_mem
  have hfy : f y = 0 := by
    simp only [f, y, PiLp.zero_apply, max_self]; rw [Real.zero_rpow (by norm_num)]
  have hgy : g y = 0 := by ext i; fin_cases i; simp [g, y]
  have hfx : f x = 1 := by simp only [f, x]; norm_num
  rw [hfy, hgy, inner_zero_left, hfx, hpaper, hnorm_xy, Real.one_rpow] at hub; norm_num at hub

end Counterexample

/-! ### 6. Non-smooth distance objectives from Section 9 -/

section DistanceObjectives

variable {E : Type*} [NormedAddCommGroup E]

/-- Best-approximation objective $f(x) = \|x - A\|$. -/
def bestApproxObj (A x : E) : ℝ := ‖x - A‖

theorem bestApproxObj_def (A : E) : bestApproxObj A = fun x ↦ ‖x - A‖ := by rfl

@[simp, grind =]
theorem bestApproxObj_apply (A x : E) : bestApproxObj A x = ‖x - A‖ := by rfl

/-- Averaged Fermat–Torricelli–Steiner objective
$f(x) = \frac{1}{T} \sum_{j = 1}^T \|x - A_j\|$. -/
def fermatTorricelliObj {T : ℕ} (A : Fin T → E) (x : E) : ℝ :=
  (1 / (T : ℝ)) * ∑ j : Fin T, ‖x - A j‖

theorem fermatTorricelliObj_def {T : ℕ} (A : Fin T → E) :
    fermatTorricelliObj A = fun x ↦ (1 / (T : ℝ)) * ∑ j : Fin T, ‖x - A j‖ := by rfl

@[simp, grind =] theorem fermatTorricelliObj_apply {T : ℕ} (A : Fin T → E) (x : E) :
    fermatTorricelliObj A x = (1 / (T : ℝ)) * ∑ j : Fin T, ‖x - A j‖ := by rfl

variable [InnerProductSpace ℝ E]

/-- Canonical unit-vector subgradient selection $(x - A) / \|x - A\|$ for $x \mapsto \|x - A\|$
(vanishing at $x = A$ since $A - A = 0$). -/
def normSubgrad (A x : E) : E := (‖x - A‖⁻¹) • (x - A)

theorem normSubgrad_def (A : E) :
    normSubgrad A = fun x ↦ (‖x - A‖⁻¹) • (x - A) := by rfl

@[simp, grind =] theorem normSubgrad_apply (A x : E) :
    normSubgrad A x = (‖x - A‖⁻¹) • (x - A) := by rfl

/-- At $x = A$, `normSubgrad A A` vanishes. -/
theorem normSubgrad_self (A : E) : normSubgrad A A = 0 := by
  rw [normSubgrad_apply, sub_self, smul_zero]

/-- Every value of `normSubgrad A x` has norm at most $1$. -/
theorem norm_normSubgrad_le_one (A x : E) : ‖normSubgrad A x‖ ≤ 1 := by
  by_cases h : x = A
  · subst h; simp only [normSubgrad_self, norm_zero, zero_le_one]
  · have hpos : 0 < ‖x - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rw [normSubgrad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

/-- `normSubgrad A x` belongs to `Optimization.hilbertSubdiff (bestApproxObj A) x`. -/
theorem normSubgrad_mem_hilbertSubdiff (A x : E) :
    normSubgrad A x ∈ Optimization.hilbertSubdiff (bestApproxObj A) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  by_cases h : x = A
  · subst h; simp only [bestApproxObj_apply, sub_self, norm_zero, normSubgrad_self, inner_zero_left,
      add_zero, norm_nonneg]
  · have hpos : 0 < ‖x - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rw [bestApproxObj_apply, bestApproxObj_apply, normSubgrad_apply]
    rw [real_inner_smul_left, show y - x = (y - A) - (x - A) by abel,
      inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs := real_inner_le_norm (x - A) (y - A)
    have h1 := mul_le_mul_of_nonneg_left (show ⟪x - A, y - A⟫_ℝ - ‖x - A‖ ^ 2 ≤
      ‖x - A‖ * ‖y - A‖ - ‖x - A‖ ^ 2 by linarith) (inv_nonneg.mpr hpos.le)
    have h2 : ‖x - A‖⁻¹ * (‖x - A‖ * ‖y - A‖ - ‖x - A‖ ^ 2) = ‖y - A‖ - ‖x - A‖ := by
      field_simp [hpos.ne']
    linarith

/-- `bestApproxObj A` satisfies `HasHolderSubgradOn Q 0 2` on every subset $Q \subseteq E$. -/
theorem hasHolderSubgradOn_bestApproxObj (Q : Set E) (A : E) :
    HasHolderSubgradOn Q 0 2 (bestApproxObj A) (normSubgrad A) := by
  rw [hasHolderSubgradOn_iff]
  refine ⟨⟨le_rfl, zero_le_one⟩, zero_lt_two, fun x hx ↦
    Optimization.hilbertSubdiff_subset_subdiffOn hx (normSubgrad_mem_hilbertSubdiff A x),
    fun x _ y _ ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  calc ‖normSubgrad A x - normSubgrad A y‖
      ≤ ‖normSubgrad A x‖ + ‖normSubgrad A y‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_normSubgrad_le_one A x) (norm_normSubgrad_le_one A y)
    _ = 2 := by norm_num

/-- Concrete $\nu = 0$ witness: on convex $Q$, `bestApproxObj A` admits a convex
$(\delta, L_{\mathrm{rep}}(2, 0, q, \delta), q)$-model for $\delta > 0$ and $q \in [0, 1)$. -/
theorem isConvexInexactModelOn_bestApproxObj {Q : Set E} (hQ : Convex ℝ Q) (A : E) {δ q : ℝ}
    (hδ : 0 < δ) (hq : q ∈ Ico (0 : ℝ) 1) :
    IsConvexInexactModelOn Q δ (repairedHolderLip 2 0 q δ) q (bestApproxObj A) (bestApproxObj A)
      (fun x y ↦ ⟪normSubgrad A y, x - y⟫_ℝ) :=
  isConvexInexactModelOn_of_hasHolderSubgradOn hQ (hasHolderSubgradOn_bestApproxObj Q A) hδ
    (by simpa only [add_zero] using hq)

/-- Exact minimizer of `bestApproxObj A` on $\overline{B}(0, 1)$ when $\|A\| = 10$:
$x^* = \frac{1}{10} A \in \overline{B}(0, 1)$ achieves minimum value $9$. -/
theorem isMinOn_bestApproxObj_closedBall {A : E} (hA : ‖A‖ = 10) :
    ((1 / 10 : ℝ) • A) ∈ Metric.closedBall (0 : E) 1 ∧
      IsMinOn (bestApproxObj A) (Metric.closedBall (0 : E) 1) ((1 / 10 : ℝ) • A) ∧
      bestApproxObj A ((1 / 10 : ℝ) • A) = 9 := by
  have hmem : ((1 / 10 : ℝ) • A) ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num), hA]
    norm_num
  have hval : bestApproxObj A ((1 / 10 : ℝ) • A) = 9 := by
    rw [bestApproxObj_apply, show (1 / 10 : ℝ) • A - A = (-(9 / 10 : ℝ)) • A by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num), hA]; norm_num
  refine ⟨hmem, fun x hx ↦ ?_, hval⟩
  change bestApproxObj A ((1 / 10 : ℝ) • A) ≤ bestApproxObj A x
  rw [hval, bestApproxObj_apply]; rw [Metric.mem_closedBall, dist_zero_right] at hx
  have htri := norm_sub_norm_le A x; rw [norm_sub_rev, hA] at htri; linarith

/-- Exact optimal value $\inf_{x \in \overline{B}(0, 1)} \|x - A\| = 9$ when $\|A\| = 10$. -/
theorem sInf_bestApproxObj_closedBall {A : E} (hA : ‖A‖ = 10) :
    sInf (bestApproxObj A '' Metric.closedBall (0 : E) 1) = 9 := by
  obtain ⟨hmem, hmin, hval⟩ := isMinOn_bestApproxObj_closedBall hA
  refine le_antisymm
    (csInf_le ⟨9, fun _ ⟨x, hx, h⟩ ↦ h ▸ hval ▸ hmin hx⟩ ⟨(1 / 10 : ℝ) • A, hmem, hval⟩)
    (le_csInf ⟨9, (1 / 10 : ℝ) • A, hmem, hval⟩ fun _ ⟨x, hx, h⟩ ↦ h ▸ hval ▸ hmin hx)

end DistanceObjectives

end Papers.arxiv_2405_16140
