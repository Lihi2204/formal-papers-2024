module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Algebra.Order.Chebyshev

/-!
# Core Distributed Optimization Definitions, Smoothness, and Descent Inequalities

This module formalizes the distributed objective, smoothness and lower-bound assumptions,
quadratic objectives, communication cost accounting, the functional `(L_A, L_B)` inequality,
the Polyak–Łojasiewicz condition (bridged to `TauCeti.IsPolyakLojasiewicz`), and the core
algebraic, PAGE-descent, and step-size inequalities on `EuclideanSpace ℝ (Fin d)` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2402_06412.avgObj`, `Papers.arxiv_2402_06412.avgVec`,
  `Papers.arxiv_2402_06412.quadObj` — distributed empirical risk objective, worker vector mean,
  and quadratic objective $\frac{1}{2} x^\top A x + b^\top x + c$.
* `Papers.arxiv_2402_06412.IsSmooth`, `Papers.arxiv_2402_06412.IsBoundedBelowBy`,
  `Papers.arxiv_2402_06412.HasLowerBound`, `Papers.arxiv_2402_06412.initGap` — global
  $L$-smoothness, lower-boundedness, and initial optimality gap $\delta^0 = f(x^0) - f^*$.
* `Papers.arxiv_2402_06412.IsEpsStationary`, `Papers.arxiv_2402_06412.commCost`,
  `Papers.arxiv_2402_06412.totalCommCost`,
  `Papers.arxiv_2402_06412.bernoulliSparsifierCoords`,
  `Papers.arxiv_2402_06412.vecSupportCard` — expected $\varepsilon$-stationarity,
  directional/total communication cost accounting, and vector support cardinality.
* `Papers.arxiv_2402_06412.IsLocalSmooth`, `Papers.arxiv_2402_06412.avgSmoothSq`,
  `Papers.arxiv_2402_06412.maxSmooth` — worker-wise $L_i$-smoothness, $\widehat{L}^2$, and
  $L_{\max}$.
* `Papers.arxiv_2402_06412.FunctionalInequality` — functional $(L_A, L_B)$ gradient-difference
  inequality and its shifted-point and linear-growth consequences.
* `Papers.arxiv_2402_06412.SatisfiesPLMin`,
  `Papers.arxiv_2402_06412.satisfiesPLMin_iff_exists_isPolyakLojasiewicz` — Polyak–Łojasiewicz
  condition bridged to `TauCeti.IsPolyakLojasiewicz`.
* `Papers.arxiv_2402_06412.norm_add_sq_le_one_add_mul`,
  `Papers.arxiv_2402_06412.one_sub_mul_one_add_half_le`,
  `Papers.arxiv_2402_06412.one_sub_sq_mul_one_add_half_le`,
  `Papers.arxiv_2402_06412.one_sub_mul_one_add_two_div_le`,
  `Papers.arxiv_2402_06412.lemma_page`, `Papers.arxiv_2402_06412.lemma_step_size` — Young/
  momentum inequalities, PAGE descent lemma, and quadratic-linear step-size bound.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{eq:main_task}`, `\label{lemma:step_lemma}`.

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2402_06412

/-! ### 1. Distributed objective, worker averages, and standing assumptions -/

/-- Empirical average objective `(n : ℝ)⁻¹ * ∑ i, f i x` over `n` workers on `ℝ^d`. -/
noncomputable def avgObj {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Unapplied defining equation for `avgObj`. -/
theorem avgObj_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    avgObj f = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := by
  ext x; rfl

@[simp]
theorem avgObj_apply {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    avgObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := by
  unfold avgObj; rfl

/-- Arithmetic mean `(n : ℝ)⁻¹ • ∑ i, v i` of an `n`-tuple of vectors in `ℝ^d`. -/
noncomputable def avgVec {n d : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, v i

/-- Unapplied defining equation for `avgVec`. -/
theorem avgVec_def {n d : ℕ} :
    avgVec (n := n) (d := d) = fun v ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, v i := by
  ext v; rfl

@[simp]
theorem avgVec_apply {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    avgVec v = (n : ℝ)⁻¹ • ∑ i : Fin n, v i := by
  unfold avgVec; rfl

/-- The average of the zero worker tuple is `0`. -/
theorem avgVec_zero {n d : ℕ} :
    avgVec (fun _ : Fin n ↦ (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [avgVec_apply]

/-- The average of a constant worker tuple equals the constant vector when `0 < n`. -/
theorem avgVec_const {n d : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin d)) :
    avgVec (fun _ : Fin n ↦ x) = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [avgVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ n x, smul_smul, inv_mul_cancel₀ hn', one_smul]

/-- Linearity of `avgVec` with respect to addition. -/
theorem avgVec_add {n d : ℕ} (u v : Fin n → EuclideanSpace ℝ (Fin d)) :
    avgVec (fun i ↦ u i + v i) = avgVec u + avgVec v := by
  simp [avgVec_apply, Finset.sum_add_distrib, smul_add]

/-- Linearity of `avgVec` with respect to subtraction. -/
theorem avgVec_sub {n d : ℕ} (u v : Fin n → EuclideanSpace ℝ (Fin d)) :
    avgVec (fun i ↦ u i - v i) = avgVec u - avgVec v := by
  simp [avgVec_apply, Finset.sum_sub_distrib, smul_sub]

/-- Symmetric form of subtraction linearity for `avgVec`. -/
theorem avgVec_sub_avgVec {n d : ℕ} (u v : Fin n → EuclideanSpace ℝ (Fin d)) :
    avgVec u - avgVec v = avgVec (fun i ↦ u i - v i) :=
  (avgVec_sub u v).symm

/-- Linearity of `avgVec` with respect to scalar multiplication. -/
theorem avgVec_smul {n d : ℕ} (c : ℝ) (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    avgVec (fun i ↦ c • v i) = c • avgVec v := by
  rw [avgVec_apply, avgVec_apply, ← Finset.smul_sum, smul_comm]

/-- Averaging `v i - x` shifts `avgVec v` by `-x` when `0 < n`. -/
theorem avgVec_sub_const {n d : ℕ} (hn : 0 < n) (v : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    avgVec (fun i ↦ v i - x) = avgVec v - x := by
  rw [avgVec_sub, avgVec_const hn]

/-- Triangle-inequality bound on the norm of `avgVec v`. -/
theorem norm_avgVec_le {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖avgVec v‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ := by
  rw [avgVec_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ v) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Squared-norm bound `(‖∑ i ∈ s, x i‖) ^ 2 ≤ s.card * ∑ i ∈ s, ‖x i‖ ^ 2` on a finite sum. -/
theorem norm_sum_sq_le_card_mul_sum {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (x : ι → E) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, x i‖ ≤ ∑ i ∈ s, ‖x i‖ := norm_sum_le s x
  have h2 : ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans sq_sum_le_card_mul_sum_sq

/-- Convexity (Jensen) inequality `‖avgVec v‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2`. -/
theorem norm_avgVec_sq_le {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖avgVec v‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [avgVec_apply]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [avgVec_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le), mul_pow]
    have hsum := norm_sum_sq_le_card_mul_sum Finset.univ v
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    calc
      ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, v i‖ ^ 2
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
          field_simp [hn'.ne']

/-- Empirical variance identity `(n : ℝ)⁻¹ * ∑ i, ‖v i - avgVec v‖ ^ 2 =
(n : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2 - ‖avgVec v‖ ^ 2` for `0 < n`. -/
theorem norm_sub_avgVec_sq_sum {n d : ℕ} (hn : 0 < n)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - avgVec v‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 - ‖avgVec v‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp : ∀ i : Fin n,
      ‖v i - avgVec v‖ ^ 2 = ‖v i‖ ^ 2 - 2 * ⟪v i, avgVec v⟫_ℝ + ‖avgVec v‖ ^ 2 :=
    fun i ↦ norm_sub_sq_real (v i) (avgVec v)
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hinner : (n : ℝ)⁻¹ * ⟪∑ i : Fin n, v i, avgVec v⟫_ℝ = ‖avgVec v‖ ^ 2 := by
    rw [← real_inner_smul_left, ← avgVec_apply, real_inner_self_eq_norm_sq]
  calc
    (n : ℝ)⁻¹ * (∑ i : Fin n, ‖v i‖ ^ 2 - 2 * ⟪∑ i : Fin n, v i, avgVec v⟫_ℝ +
        (n : ℝ) * ‖avgVec v‖ ^ 2)
      = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 -
          2 * ((n : ℝ)⁻¹ * ⟪∑ i : Fin n, v i, avgVec v⟫_ℝ) +
          ((n : ℝ)⁻¹ * (n : ℝ)) * ‖avgVec v‖ ^ 2 := by ring
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 - ‖avgVec v‖ ^ 2 := by
          rw [hinner, inv_mul_cancel₀ hn']; ring

/-- Differentiability of `avgObj f` when each worker objective `f i` is differentiable. -/
theorem differentiable_avgObj {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) : Differentiable ℝ (avgObj f) := by
  rw [avgObj_def]
  have hsum : Differentiable ℝ (∑ i : Fin n, f i) :=
    fun x ↦ DifferentiableAt.sum fun i _ ↦ hf i x
  simpa only [Finset.sum_apply] using hsum.const_mul (n : ℝ)⁻¹

/-- The gradient of the empirical objective `avgObj f` equals the average of worker gradients. -/
theorem gradient_avgObj {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (avgObj f) x = avgVec (fun i ↦ gradient (f i) x) := by
  have hsum : HasFDerivAt (∑ i : Fin n, f i)
      (∑ i : Fin n, innerSL ℝ (gradient (f i) x)) x :=
    HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hf i x).hasGradientAt.hasFDerivAt
  have havg : HasFDerivAt (avgObj f)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradient (f i) x)) x := by
    have hmul := hsum.const_mul (n : ℝ)⁻¹
    simpa only [avgObj_def, Finset.sum_apply] using hmul
  have hlin : ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradient (f i) x)) =
      innerSL ℝ (avgVec (fun i ↦ gradient (f i) x)) := by
    rw [avgVec_apply, map_smul, map_sum]
  rw [hlin] at havg
  exact (hasGradientAt_iff_hasFDerivAt.mpr havg).gradient

/-- Global `L`-smoothness of a differentiable function `f : ℝ^d → ℝ`, backed by
`TauCeti.HasLipschitzGrad L f (gradient f)`. -/
def IsSmooth {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  TauCeti.HasLipschitzGrad L f (gradient f)

/-- Defining equation for `IsSmooth`. -/
theorem isSmooth_def {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmooth L f = TauCeti.HasLipschitzGrad L f (gradient f) := by
  unfold IsSmooth; rfl

@[simp]
theorem isSmooth_iff {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmooth L f ↔
      0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  rw [isSmooth_def, TauCeti.hasLipschitzGrad_iff]
  refine ⟨fun ⟨hL, hfd, hlip⟩ ↦ ⟨hL, fun x ↦ (hfd x).differentiableAt, hlip⟩,
    fun ⟨hL, hdiff, hlip⟩ ↦
      ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt.mp (hdiff x).hasGradientAt, hlip⟩⟩

theorem IsSmooth.nonneg {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmooth L f) : 0 ≤ L :=
  (isSmooth_def L f ▸ hf).nonneg

theorem IsSmooth.differentiable {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmooth L f) : Differentiable ℝ f :=
  fun x ↦ ((isSmooth_def L f ▸ hf).hasFDerivAt x).differentiableAt

theorem IsSmooth.norm_gradient_sub_le {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmooth L f) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  (isSmooth_def L f ▸ hf).lipschitz x y

/-- Monotonicity of `IsSmooth` in the Lipschitz parameter `L`. -/
theorem IsSmooth.mono {d : ℕ} {L L' : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : L ≤ L') (hf : IsSmooth L f) : IsSmooth L' f :=
  (isSmooth_def L' f).mpr ((isSmooth_def L f ▸ hf).mono hL)

/-- Standard descent quadratic upper bound for an `L`-smooth function on `ℝ^d`. -/
theorem IsSmooth.apply_le_add_inner_add_half_mul_norm_sq {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmooth L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  (isSmooth_def L f ▸ hf).apply_le_add_inner_add_div_norm_sq x y

/-! ### Quadratic objectives on `ℝ^d` -/

/-- General (possibly nonconvex) quadratic objective
`f(x) = (1 / 2) * ⟪x, A x⟫ + ⟪b, x⟫ + c` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def quadObj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ + ⟪b, x⟫_ℝ + c

/-- Unapplied defining equation for `quadObj`. -/
theorem quadObj_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    quadObj A b c = fun x ↦
      (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ + ⟪b, x⟫_ℝ + c := by
  ext x; rfl

@[simp]
theorem quadObj_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadObj A b c x =
      (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ + ⟪b, x⟫_ℝ + c := by
  unfold quadObj; rfl

/-- Coordinate dot-product representation `(1 / 2) * (x ⬝ᵥ A *ᵥ x) + b ⬝ᵥ x + c` of `quadObj`. -/
theorem quadObj_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadObj A b c x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ A *ᵥ x.ofLp) + b.ofLp ⬝ᵥ x.ofLp + c := by
  rw [quadObj_apply, Matrix.inner_toEuclideanCLM, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm (x.ofLp _)]

/-- Smoothness (`C^n` for any `n`) of `quadObj A b c`. -/
theorem contDiff_quadObj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadObj A b c) := by
  rw [quadObj_def]
  exact ((contDiff_const.mul
    (contDiff_id.inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A).contDiff)).add
    (contDiff_const.inner ℝ contDiff_id)).add contDiff_const

/-- For symmetric `A`, `quadObj A b c` has gradient `A x + b` at every `x ∈ ℝ^d`. -/
theorem hasGradientAt_quadObj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadObj A b c) (Matrix.toEuclideanCLM (𝕜 := ℝ) A x + b) x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪u, L v⟫_ℝ = ⟪L u, v⟫_ℝ := by
    intro u v
    have hadj : L.adjoint = L := by
      rw [Matrix.adjoint_toEuclideanCLM]
      have hconj : Aᴴ = A := by
        ext i j
        simpa using hA.apply i j
      rw [hconj]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  have hquad : HasFDerivAt (fun z ↦ ⟪z, L z⟫_ℝ) (innerSL ℝ (2 • L x)) x := by
    have hf := (hasFDerivAt_id x).inner (𝕜 := ℝ) (L.hasFDerivAt (x := x))
    refine hf.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, innerSL_apply_apply, two_smul,
      inner_add_left]
    rw [hsymm x v, real_inner_comm (L x) v]
  have hlin : HasFDerivAt (fun z ↦ ⟪b, z⟫_ℝ) (innerSL ℝ b) x := by
    simpa using (innerSL ℝ b).hasFDerivAt (x := x)
  have htot : HasFDerivAt (quadObj A b c) (innerSL ℝ (L x + b)) x := by
    have h1 := ((hquad.const_mul (1 / 2 : ℝ)).add hlin).add_const c
    refine (quadObj_def A b c ▸ h1).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, two_smul, inner_add_left]
    ring
  exact hasGradientAt_iff_hasFDerivAt.mpr htot

/-- Differentiability of `quadObj A b c` for symmetric `A`. -/
theorem differentiable_quadObj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Differentiable ℝ (quadObj A b c) :=
  fun x ↦ (hasGradientAt_quadObj hA b c x).differentiableAt

/-- Gradient formula `∇(quadObj A b c)(x) = A x + b` for symmetric `A`. -/
theorem gradient_quadObj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (quadObj A b c) x = Matrix.toEuclideanCLM (𝕜 := ℝ) A x + b :=
  (hasGradientAt_quadObj hA b c x).gradient

/-- Hessian `fderiv ℝ (gradient (quadObj A b c)) x = A` for symmetric `A`. -/
theorem fderiv_gradient_quadObj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gradient (quadObj A b c)) x = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
  have heq : gradient (quadObj A b c) = fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A z + b := by
    ext z i; rw [gradient_quadObj hA b c z]
  rw [heq]
  exact (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt (x := x)).add_const b).fderiv

/-- `quadObj A b c` is `‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖`-smooth when `A` is symmetric. -/
theorem isSmooth_quadObj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsSmooth ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ (quadObj A b c) := by
  refine isSmooth_iff.mpr ⟨norm_nonneg _, differentiable_quadObj hA b c, fun x y ↦ ?_⟩
  rw [gradient_quadObj hA b c x, gradient_quadObj hA b c y, add_sub_add_right_eq_sub, ← map_sub]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (x - y)

/-! ### Lower bounds and initial optimality gap -/

/-- Global lower bound `fStar ≤ f x` for all `x ∈ ℝ^d`. -/
def IsBoundedBelowBy {d : ℕ} (fStar : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, fStar ≤ f x

theorem isBoundedBelowBy_def {d : ℕ} (fStar : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBoundedBelowBy fStar f = (∀ x, fStar ≤ f x) := by
  unfold IsBoundedBelowBy; rfl

@[simp]
theorem isBoundedBelowBy_iff {d : ℕ} {fStar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBoundedBelowBy fStar f ↔ ∀ x, fStar ≤ f x := by
  unfold IsBoundedBelowBy; rfl

theorem IsBoundedBelowBy.le {d : ℕ} {fStar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedBelowBy fStar f) (x : EuclideanSpace ℝ (Fin d)) : fStar ≤ f x :=
  (isBoundedBelowBy_iff.mp hf) x

/-- Existence of a finite global lower bound `fStar ∈ ℝ` for `f`. -/
def HasLowerBound {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ fStar : ℝ, IsBoundedBelowBy fStar f

theorem hasLowerBound_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasLowerBound f = ∃ fStar : ℝ, IsBoundedBelowBy fStar f := by
  unfold HasLowerBound; rfl

@[simp]
theorem hasLowerBound_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasLowerBound f ↔ ∃ fStar : ℝ, IsBoundedBelowBy fStar f := by
  unfold HasLowerBound; rfl

/-- Initial optimality gap `f x0 - fStar` relative to a lower bound `fStar`. -/
noncomputable def initGap {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x0 - fStar

theorem initGap_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ) :
    initGap f fStar = fun x0 ↦ f x0 - fStar := by
  ext x0; rfl

@[simp]
theorem initGap_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    initGap f fStar x0 = f x0 - fStar := by
  unfold initGap; rfl

/-- Nonnegativity of `initGap` when `f` is bounded below by `fStar`. -/
theorem IsBoundedBelowBy.initGap_nonneg {d : ℕ} {fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedBelowBy fStar f)
    (x0 : EuclideanSpace ℝ (Fin d)) : 0 ≤ initGap f fStar x0 :=
  sub_nonneg.mpr (hf.le x0)

/-- Self-bounding gradient inequality `‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - fStar)` for an
`L`-smooth function bounded below by `fStar`. -/
theorem IsSmooth.norm_gradient_sq_le_two_mul_sub {d : ℕ} {L fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmooth L f)
    (hb : IsBoundedBelowBy fStar f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  rcases hf.nonneg.eq_or_lt with rfl | hL
  · by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖gradient f x‖ ^ 2 := by simpa using hlt
    set t := (f x - fStar + 1) / ‖gradient f x‖ ^ 2
    have hstep' := hf.apply_le_add_inner_add_half_mul_norm_sq x (x - t • gradient f x)
    have hlow' := hb.le (x - t • gradient f x)
    simp only [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, zero_div, zero_mul, add_zero] at hstep'
    have ht : t * ‖gradient f x‖ ^ 2 = f x - fStar + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith
  · have hstep := hf.apply_le_add_inner_add_half_mul_norm_sq x (x - L⁻¹ • gradient f x)
    have hlow := hb.le (x - L⁻¹ • gradient f x)
    have hsub : x - L⁻¹ • gradient f x - x = -(L⁻¹ • gradient f x) := sub_sub_cancel_left _ _
    have hnorm : ‖-(L⁻¹ • gradient f x)‖ ^ 2 = (L⁻¹) ^ 2 * ‖gradient f x‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow]
    have hinn : ⟪gradient f x, -(L⁻¹ • gradient f x)⟫_ℝ = -(L⁻¹ * ‖gradient f x‖ ^ 2) := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hsub, hnorm, hinn] at hstep
    have hcalc : f x + -(L⁻¹ * ‖gradient f x‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖gradient f x‖ ^ 2) =
        f x - (2 * L)⁻¹ * ‖gradient f x‖ ^ 2 := by
      field_simp [hL.ne']
      ring
    rw [hcalc] at hstep
    have h1 : (2 * L)⁻¹ * ‖gradient f x‖ ^ 2 ≤ f x - fStar := by linarith
    have h2L : 0 < 2 * L := by positivity
    calc
      ‖gradient f x‖ ^ 2 = 2 * L * ((2 * L)⁻¹ * ‖gradient f x‖ ^ 2) := by
        field_simp [hL.ne']
      _ ≤ 2 * L * (f x - fStar) := mul_le_mul_of_nonneg_left h1 h2L.le

/-! ### Communication complexity and stationarity predicates -/

/-- A random point `xBar : Ω → ℝ^d` is an `ε`-stationary point of `f` under `P` if
`‖gradient f (xBar ·)‖ ^ 2` is integrable and its expectation is at most `ε`. -/
def IsEpsStationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (xBar : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  Integrable (fun ω ↦ ‖gradient f (xBar ω)‖ ^ 2) P ∧ ∫ ω, ‖gradient f (xBar ω)‖ ^ 2 ∂P ≤ ε

theorem isEpsStationary_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (xBar : Ω → EuclideanSpace ℝ (Fin d)) :
    IsEpsStationary P f ε xBar =
      (Integrable (fun ω ↦ ‖gradient f (xBar ω)‖ ^ 2) P ∧
        ∫ ω, ‖gradient f (xBar ω)‖ ^ 2 ∂P ≤ ε) := by
  unfold IsEpsStationary; rfl

@[simp]
theorem isEpsStationary_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} {xBar : Ω → EuclideanSpace ℝ (Fin d)} :
    IsEpsStationary P f ε xBar ↔
      Integrable (fun ω ↦ ‖gradient f (xBar ω)‖ ^ 2) P ∧
        ∫ ω, ‖gradient f (xBar ω)‖ ^ 2 ∂P ≤ ε := by
  unfold IsEpsStationary; rfl

theorem IsEpsStationary.mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε ε' : ℝ} {xBar : Ω → EuclideanSpace ℝ (Fin d)}
    (hε : ε ≤ ε') (h : IsEpsStationary P f ε xBar) : IsEpsStationary P f ε' xBar :=
  isEpsStationary_iff.mpr
    ⟨(isEpsStationary_iff.mp h).1, (isEpsStationary_iff.mp h).2.trans hε⟩

/-- Expected directional communication cost `coordsPerIter * T` over `T` iterations. -/
def commCost (coordsPerIter : ℝ) (T : ℕ) : ℝ :=
  coordsPerIter * (T : ℝ)

theorem commCost_def : commCost = fun coordsPerIter (T : ℕ) ↦ coordsPerIter * (T : ℝ) := by
  ext coordsPerIter T; rfl

@[simp]
theorem commCost_apply (coordsPerIter : ℝ) (T : ℕ) :
    commCost coordsPerIter T = coordsPerIter * (T : ℝ) := by
  unfold commCost; rfl

/-- Total bidirectional communication cost summing downlink (`s2w`) and uplink (`w2s`) costs. -/
def totalCommCost (s2wPerIter w2sPerIter : ℝ) (T : ℕ) : ℝ :=
  commCost s2wPerIter T + commCost w2sPerIter T

theorem totalCommCost_def :
    totalCommCost = fun s2wPerIter w2sPerIter (T : ℕ) ↦
      commCost s2wPerIter T + commCost w2sPerIter T := by
  ext s2wPerIter w2sPerIter T; rfl

@[simp]
theorem totalCommCost_apply (s2wPerIter w2sPerIter : ℝ) (T : ℕ) :
    totalCommCost s2wPerIter w2sPerIter T = commCost s2wPerIter T + commCost w2sPerIter T := by
  unfold totalCommCost; rfl

theorem totalCommCost_eq_add_mul (s2wPerIter w2sPerIter : ℝ) (T : ℕ) :
    totalCommCost s2wPerIter w2sPerIter T = (s2wPerIter + w2sPerIter) * (T : ℝ) := by
  simp [totalCommCost_apply, commCost_apply, add_mul]

/-- Expected coordinates transmitted per iteration by a Bernoulli(`p`) full-sync + `K`-sparsifier
protocol: `p * d + (1 - p) * K`. -/
def bernoulliSparsifierCoords (p : ℝ) (d K : ℕ) : ℝ :=
  p * (d : ℝ) + (1 - p) * (K : ℝ)

theorem bernoulliSparsifierCoords_def :
    bernoulliSparsifierCoords = fun p (d K : ℕ) ↦ p * (d : ℝ) + (1 - p) * (K : ℝ) := by
  ext p d K; rfl

@[simp]
theorem bernoulliSparsifierCoords_apply (p : ℝ) (d K : ℕ) :
    bernoulliSparsifierCoords p d K = p * (d : ℝ) + (1 - p) * (K : ℝ) := by
  unfold bernoulliSparsifierCoords; rfl

/-- Under `p = 1 / n` (`0 < n`) and `K ≤ d / n`, the expected per-iteration coordinate cost is at
most `2 * d / n`. -/
theorem bernoulliSparsifierCoords_le_two_mul_div {n d K : ℕ} {p : ℝ}
    (hn : 0 < n) (hp : p = 1 / (n : ℝ)) (hK : (K : ℝ) ≤ (d : ℝ) / (n : ℝ)) :
    bernoulliSparsifierCoords p d K ≤ 2 * (d : ℝ) / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_le : p ≤ 1 := by
    rw [hp]
    exact div_le_one_of_le₀ hn1 hn0.le
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
  have hdn : 0 ≤ (d : ℝ) / (n : ℝ) := by positivity
  rw [bernoulliSparsifierCoords_apply]
  have hterm2 : (1 - p) * (K : ℝ) ≤ (d : ℝ) / (n : ℝ) := by
    calc
      (1 - p) * (K : ℝ) ≤ (1 - p) * ((d : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hK h1p
      _ ≤ 1 * ((d : ℝ) / (n : ℝ)) := by
        have hp0 : 0 ≤ p := by rw [hp]; positivity
        exact mul_le_mul_of_nonneg_right (by linarith) hdn
      _ = (d : ℝ) / (n : ℝ) := one_mul _
  have hterm1 : p * (d : ℝ) = (d : ℝ) / (n : ℝ) := by
    rw [hp]; ring
  calc
    p * (d : ℝ) + (1 - p) * (K : ℝ) ≤ (d : ℝ) / (n : ℝ) + (d : ℝ) / (n : ℝ) :=
      add_le_add hterm1.le hterm2
    _ = 2 * (d : ℝ) / (n : ℝ) := by ring

/-- Support cardinality `#{m : Fin d | x m ≠ 0}` of a vector `x ∈ ℝ^d`. -/
noncomputable def vecSupportCard {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  (Finset.univ.filter fun m : Fin d ↦ x m ≠ 0).card

/-- Unapplied defining equation for `vecSupportCard`. -/
theorem vecSupportCard_def {d : ℕ} :
    vecSupportCard (d := d) =
      fun x ↦ (Finset.univ.filter fun m : Fin d ↦ x m ≠ 0).card := by
  ext x; rfl

@[simp]
theorem vecSupportCard_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecSupportCard x = (Finset.univ.filter fun m : Fin d ↦ x m ≠ 0).card := by
  unfold vecSupportCard; rfl

/-- The support cardinality of `x ∈ ℝ^d` is bounded by the dimension `d`. -/
theorem vecSupportCard_le_dim {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecSupportCard x ≤ d := by
  rw [vecSupportCard_apply]
  exact (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin d)

/-! ### Worker-wise smoothness, functional `(L_A, L_B)` inequality, and Polyak–Łojasiewicz -/

/-- Worker-wise smoothness: each local objective `f i` is `Li i`-smooth. -/
def IsLocalSmooth {n d : ℕ} (Li : Fin n → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ i, IsSmooth (Li i) (f i)

theorem isLocalSmooth_def {n d : ℕ} (Li : Fin n → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLocalSmooth Li f = ∀ i, IsSmooth (Li i) (f i) := by
  unfold IsLocalSmooth; rfl

@[simp]
theorem isLocalSmooth_iff {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLocalSmooth Li f ↔ ∀ i, IsSmooth (Li i) (f i) := by
  unfold IsLocalSmooth; rfl

/-- Mean squared smoothness constant `(n : ℝ)⁻¹ * ∑ i, (Li i) ^ 2`. -/
noncomputable def avgSmoothSq {n : ℕ} (Li : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (Li i) ^ 2

theorem avgSmoothSq_def {n : ℕ} :
    avgSmoothSq (n := n) = fun Li ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (Li i) ^ 2 := by
  ext Li; rfl

@[simp]
theorem avgSmoothSq_apply {n : ℕ} (Li : Fin n → ℝ) :
    avgSmoothSq Li = (n : ℝ)⁻¹ * ∑ i : Fin n, (Li i) ^ 2 := by
  unfold avgSmoothSq; rfl

theorem avgSmoothSq_nonneg {n : ℕ} (Li : Fin n → ℝ) : 0 ≤ avgSmoothSq Li :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Maximum local smoothness constant `max_{i} Li i` (defaulting to `0` when `n = 0`). -/
noncomputable def maxSmooth {n : ℕ} (Li : Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    @Finset.sup' _ _ _ Finset.univ (@Finset.univ_nonempty _ _ (Fin.pos_iff_nonempty.mp h)) Li
  else 0

theorem maxSmooth_def {n : ℕ} (Li : Fin n → ℝ) :
    maxSmooth Li =
      if h : 0 < n then
        @Finset.sup' _ _ _ Finset.univ (@Finset.univ_nonempty _ _ (Fin.pos_iff_nonempty.mp h)) Li
      else 0 := by
  unfold maxSmooth; rfl

/-- Every worker's smoothness parameter `Li i` is bounded above by `maxSmooth Li`. -/
theorem le_maxSmooth {n : ℕ} (Li : Fin n → ℝ) (i : Fin n) : Li i ≤ maxSmooth Li := by
  have hn : 0 < n := i.pos
  rw [maxSmooth_def]
  simp only [hn, ↓reduceDIte]
  exact @Finset.le_sup' _ _ _ Finset.univ Li i (Finset.mem_univ i)

/-- Least-upper-bound characterization of `maxSmooth Li` when `0 < n`. -/
theorem maxSmooth_le_iff {n : ℕ} (hn : 0 < n) {Li : Fin n → ℝ} {B : ℝ} :
    maxSmooth Li ≤ B ↔ ∀ i, Li i ≤ B := by
  rw [maxSmooth_def]
  simp only [hn, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

theorem maxSmooth_nonneg {n : ℕ} {Li : Fin n → ℝ} (hLi : ∀ i, 0 ≤ Li i) :
    0 ≤ maxSmooth Li := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxSmooth_def]
  · obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hn
    exact (hLi i).trans (le_maxSmooth Li i)

theorem IsLocalSmooth.nonneg {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalSmooth Li f) (i : Fin n) :
    0 ≤ Li i :=
  (isLocalSmooth_iff.mp hf i).nonneg

theorem IsLocalSmooth.differentiable {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalSmooth Li f) (i : Fin n) :
    Differentiable ℝ (f i) :=
  (isLocalSmooth_iff.mp hf i).differentiable

theorem IsLocalSmooth.norm_gradient_sub_le {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalSmooth Li f) (i : Fin n)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (f i) x - gradient (f i) y‖ ≤ Li i * ‖x - y‖ :=
  (isLocalSmooth_iff.mp hf i).norm_gradient_sub_le x y

theorem IsLocalSmooth.maxSmooth_nonneg {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalSmooth Li f) :
    0 ≤ maxSmooth Li :=
  Papers.arxiv_2402_06412.maxSmooth_nonneg hf.nonneg

/-- The arithmetic mean of nonnegative smoothness parameters is at most `maxSmooth Li`. -/
theorem avg_le_maxSmooth {n : ℕ} {Li : Fin n → ℝ} (hLi : ∀ i, 0 ≤ Li i) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, Li i ≤ maxSmooth Li := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using maxSmooth_nonneg hLi
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : ∑ i : Fin n, Li i ≤ (n : ℝ) * maxSmooth Li := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ le_maxSmooth Li i
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, Li i ≤ (n : ℝ)⁻¹ * ((n : ℝ) * maxSmooth Li) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn'.le)
      _ = maxSmooth Li := inv_mul_cancel_left₀ hn'.ne' _

/-- Mean squared smoothness `avgSmoothSq Li` is bounded by `maxSmooth Li ^ 2`. -/
theorem avgSmoothSq_le_maxSmooth_sq {n : ℕ} {Li : Fin n → ℝ} (hLi : ∀ i, 0 ≤ Li i) :
    avgSmoothSq Li ≤ maxSmooth Li ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [avgSmoothSq_apply, sq_nonneg]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : ∑ i : Fin n, (Li i) ^ 2 ≤ (n : ℝ) * maxSmooth Li ^ 2 := by
      have hterm : ∀ i : Fin n, (Li i) ^ 2 ≤ maxSmooth Li ^ 2 := fun i ↦
        pow_le_pow_left₀ (hLi i) (le_maxSmooth Li i) 2
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    calc
      avgSmoothSq Li ≤ (n : ℝ)⁻¹ * ((n : ℝ) * maxSmooth Li ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn'.le)
      _ = maxSmooth Li ^ 2 := inv_mul_cancel_left₀ hn'.ne' _

/-- Cauchy–Schwarz bound `(n : ℝ)⁻¹ * ∑ i, Li i ≤ √(avgSmoothSq Li)`. -/
theorem avg_le_sqrt_avgSmoothSq {n : ℕ} (Li : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, Li i ≤ Real.sqrt (avgSmoothSq Li) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [avgSmoothSq_apply]
  · by_cases hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Li i
    · rw [← Real.sqrt_sq hsum_nn]
      apply Real.sqrt_le_sqrt
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hcs : (∑ i : Fin n, Li i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (Li i) ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := Li))
      calc
        ((n : ℝ)⁻¹ * ∑ i : Fin n, Li i) ^ 2
          = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, Li i) ^ 2 := mul_pow _ _ 2
        _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, (Li i) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = avgSmoothSq Li := by
          rw [avgSmoothSq_apply]; field_simp [hn'.ne']
    · exact (le_of_lt (not_le.mp hsum_nn)).trans (Real.sqrt_nonneg _)

/-- Under `IsLocalSmooth Li f`, the empirical objective `avgObj f` is smooth with parameter
`(n : ℝ)⁻¹ * ∑ i, Li i`. -/
theorem IsLocalSmooth.isSmooth_avgObj_avg {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalSmooth Li f) :
    IsSmooth ((n : ℝ)⁻¹ * ∑ i : Fin n, Li i) (avgObj f) := by
  refine isSmooth_iff.mpr ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ hf.nonneg i), differentiable_avgObj hf.differentiable,
    fun x y ↦ ?_⟩
  rw [gradient_avgObj hf.differentiable x, gradient_avgObj hf.differentiable y, ← avgVec_sub]
  calc
    ‖avgVec (fun i ↦ gradient (f i) x - gradient (f i) y)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) x - gradient (f i) y‖ := norm_avgVec_le _
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Li i * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ hf.norm_gradient_sub_le i x y)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, Li i) * ‖x - y‖ := by
      rw [← Finset.sum_mul, mul_assoc]

/-- Under `IsLocalSmooth Li f`, `avgObj f` is `maxSmooth Li`-smooth. -/
theorem IsLocalSmooth.isSmooth_avgObj_maxSmooth {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalSmooth Li f) :
    IsSmooth (maxSmooth Li) (avgObj f) :=
  hf.isSmooth_avgObj_avg.mono (avg_le_maxSmooth hf.nonneg)

/-- Under `IsLocalSmooth Li f`, `avgObj f` is `√(avgSmoothSq Li)`-smooth. -/
theorem IsLocalSmooth.isSmooth_avgObj_sqrt_avgSmoothSq {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalSmooth Li f) :
    IsSmooth (Real.sqrt (avgSmoothSq Li)) (avgObj f) :=
  hf.isSmooth_avgObj_avg.mono (avg_le_sqrt_avgSmoothSq Li)

/-- Functional `(LA, LB)` gradient-difference inequality on an `n`-worker objective family `f`. -/
def FunctionalInequality {n d : ℕ} (LA LB : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ LA ∧ 0 ≤ LB ∧ (∀ i, Differentiable ℝ (f i)) ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) (u : Fin n → EuclideanSpace ℝ (Fin d)),
      ‖avgVec (fun i ↦ gradient (f i) (x + u i) - gradient (f i) x)‖ ^ 2 ≤
        LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) + LB ^ 2 * ‖avgVec u‖ ^ 2

theorem functionalInequality_def {n d : ℕ} (LA LB : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    FunctionalInequality LA LB f =
      (0 ≤ LA ∧ 0 ≤ LB ∧ (∀ i, Differentiable ℝ (f i)) ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) (u : Fin n → EuclideanSpace ℝ (Fin d)),
          ‖avgVec (fun i ↦ gradient (f i) (x + u i) - gradient (f i) x)‖ ^ 2 ≤
            LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) + LB ^ 2 * ‖avgVec u‖ ^ 2) := by
  unfold FunctionalInequality; rfl

@[simp]
theorem functionalInequality_iff {n d : ℕ} {LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} :
    FunctionalInequality LA LB f ↔
      0 ≤ LA ∧ 0 ≤ LB ∧ (∀ i, Differentiable ℝ (f i)) ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) (u : Fin n → EuclideanSpace ℝ (Fin d)),
          ‖avgVec (fun i ↦ gradient (f i) (x + u i) - gradient (f i) x)‖ ^ 2 ≤
            LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) + LB ^ 2 * ‖avgVec u‖ ^ 2 := by
  unfold FunctionalInequality; rfl

theorem FunctionalInequality.nonneg_left {n d : ℕ} {LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : FunctionalInequality LA LB f) : 0 ≤ LA :=
  (functionalInequality_iff.mp hf).1

theorem FunctionalInequality.nonneg_right {n d : ℕ} {LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : FunctionalInequality LA LB f) : 0 ≤ LB :=
  (functionalInequality_iff.mp hf).2.1

theorem FunctionalInequality.differentiable {n d : ℕ} {LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : FunctionalInequality LA LB f)
    (i : Fin n) : Differentiable ℝ (f i) :=
  (functionalInequality_iff.mp hf).2.2.1 i

theorem FunctionalInequality.norm_avgVec_gradient_sub_sq_le {n d : ℕ} {LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : FunctionalInequality LA LB f)
    (x : EuclideanSpace ℝ (Fin d)) (u : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖avgVec (fun i ↦ gradient (f i) (x + u i) - gradient (f i) x)‖ ^ 2 ≤
      LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) + LB ^ 2 * ‖avgVec u‖ ^ 2 :=
  (functionalInequality_iff.mp hf).2.2.2 x u

/-- Shifted-point form of `FunctionalInequality` bounding `‖avgVec (∇f_i(w_i)) - ∇f(x)‖ ^ 2` for
`0 < n`. -/
theorem FunctionalInequality.norm_avgVec_gradient_sub_gradient_avgObj_sq_le {n d : ℕ}
    (hn : 0 < n) {LA LB : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : FunctionalInequality LA LB f) (x : EuclideanSpace ℝ (Fin d))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖avgVec (fun i ↦ gradient (f i) (w i)) - gradient (avgObj f) x‖ ^ 2 ≤
      LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖w i - x‖ ^ 2) + LB ^ 2 * ‖avgVec w - x‖ ^ 2 := by
  rw [gradient_avgObj hf.differentiable x, ← avgVec_sub]
  have h := hf.norm_avgVec_gradient_sub_sq_le x (fun i ↦ w i - x)
  rw [avgVec_sub_const hn w x] at h
  simpa [add_sub_cancel] using h

/-- Monotonicity of `FunctionalInequality` in both constants `LA` and `LB`. -/
theorem FunctionalInequality.mono {n d : ℕ} {LA LB LA' LB' : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : LA ≤ LA') (hB : LB ≤ LB') (hf : FunctionalInequality LA LB f) :
    FunctionalInequality LA' LB' f := by
  refine functionalInequality_iff.mpr
    ⟨hf.nonneg_left.trans hA, hf.nonneg_right.trans hB, hf.differentiable, fun x u ↦ ?_⟩
  have hA2 : LA ^ 2 ≤ LA' ^ 2 := pow_le_pow_left₀ hf.nonneg_left hA 2
  have hB2 : LB ^ 2 ≤ LB' ^ 2 := pow_le_pow_left₀ hf.nonneg_right hB 2
  exact (hf.norm_avgVec_gradient_sub_sq_le x u).trans (add_le_add
    (mul_le_mul_of_nonneg_right hA2
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (mul_le_mul_of_nonneg_right hB2 (sq_nonneg _)))

/-- Linear-growth bound on the averaged gradient `avgVec (fun i ↦ gradient (f i) (w i))` deduced
from `FunctionalInequality LA LB f`. -/
theorem FunctionalInequality.norm_avgVec_gradient_le {n d : ℕ} {LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : FunctionalInequality LA LB f)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖avgVec (fun i ↦ gradient (f i) (w i))‖ ≤
      ‖avgVec (fun i ↦ gradient (f i) 0)‖ +
        Real.sqrt (LA ^ 2 + LB ^ 2) * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖w i‖ ^ 2) := by
  have hsplit : avgVec (fun i ↦ gradient (f i) (w i)) =
      avgVec (fun i ↦ gradient (f i) 0) +
        avgVec (fun i ↦ gradient (f i) (0 + w i) - gradient (f i) 0) := by
    rw [← avgVec_add]
    congr 1; ext i; simp
  have hdiff_sq :
      ‖avgVec (fun i ↦ gradient (f i) (0 + w i) - gradient (f i) 0)‖ ^ 2 ≤
        (LA ^ 2 + LB ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖w i‖ ^ 2) := by
    calc
      ‖avgVec (fun i ↦ gradient (f i) (0 + w i) - gradient (f i) 0)‖ ^ 2
        ≤ LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖w i‖ ^ 2) + LB ^ 2 * ‖avgVec w‖ ^ 2 :=
          hf.norm_avgVec_gradient_sub_sq_le 0 w
      _ ≤ LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖w i‖ ^ 2) +
            LB ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖w i‖ ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_avgVec_sq_le w) (sq_nonneg LB))
      _ = (LA ^ 2 + LB ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖w i‖ ^ 2) := by ring
  have hdiff :
      ‖avgVec (fun i ↦ gradient (f i) (0 + w i) - gradient (f i) 0)‖ ≤
        Real.sqrt (LA ^ 2 + LB ^ 2) * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖w i‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hdiff_sq
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hdiff)

/-- Polyak–Łojasiewicz condition formulated via global minimizers: `0 < μ` and for every `x`
there exists a global minimizer `xStar` of `f` satisfying
`2 * μ * (f x - f xStar) ≤ ‖gradient f x‖ ^ 2`. -/
def SatisfiesPLMin {d : ℕ} (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < μ ∧ ∀ x, ∃ xStar, IsMinOn f Set.univ xStar ∧ 2 * μ * (f x - f xStar) ≤ ‖gradient f x‖ ^ 2

theorem satisfiesPLMin_def {d : ℕ} (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesPLMin μ f =
      (0 < μ ∧
        ∀ x, ∃ xStar, IsMinOn f Set.univ xStar ∧
          2 * μ * (f x - f xStar) ≤ ‖gradient f x‖ ^ 2) := by
  unfold SatisfiesPLMin; rfl

@[simp]
theorem satisfiesPLMin_iff {d : ℕ} {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesPLMin μ f ↔
      0 < μ ∧
        ∀ x, ∃ xStar, IsMinOn f Set.univ xStar ∧
          2 * μ * (f x - f xStar) ≤ ‖gradient f x‖ ^ 2 := by
  unfold SatisfiesPLMin; rfl

theorem SatisfiesPLMin.pos {d : ℕ} {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpl : SatisfiesPLMin μ f) : 0 < μ :=
  (satisfiesPLMin_iff.mp hpl).1

/-- Equivalence between the minimizer-based `SatisfiesPLMin` formulation and existence of a global
minimizer `xStar` satisfying `TauCeti.IsPolyakLojasiewicz μ (f xStar) f (gradient f)`. -/
theorem satisfiesPLMin_iff_exists_isPolyakLojasiewicz {d : ℕ} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesPLMin μ f ↔
      ∃ xStar, IsMinOn f Set.univ xStar ∧
        TauCeti.IsPolyakLojasiewicz μ (f xStar) f (gradient f) := by
  rw [satisfiesPLMin_iff]
  constructor
  · rintro ⟨hμ, hall⟩
    obtain ⟨xStar, hmin, _⟩ := hall 0
    refine ⟨xStar, hmin, TauCeti.isPolyakLojasiewicz_iff.mpr ⟨hμ, fun x ↦ ?_⟩⟩
    obtain ⟨yStar, hymin, hpl⟩ := hall x
    have hxy : f xStar = f yStar :=
      le_antisymm (hmin (Set.mem_univ yStar)) (hymin (Set.mem_univ xStar))
    exact ⟨hmin (Set.mem_univ x), hxy ▸ hpl⟩
  · rintro ⟨xStar, hmin, hpl⟩
    exact ⟨hpl.pos, fun x ↦ ⟨xStar, hmin, hpl.two_mul_sub_le_norm_sq x⟩⟩

/-- Under `SatisfiesPLMin μ f`, `sInf (Set.range f)` is a global lower bound of `f` satisfying
`2 * μ * (f x - sInf (Set.range f)) ≤ ‖gradient f x‖ ^ 2` for every `x`. -/
theorem SatisfiesPLMin.isPolyakLojasiewicz_sInf {d : ℕ} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hpl : SatisfiesPLMin μ f) :
    IsBoundedBelowBy (sInf (Set.range f)) f ∧
      TauCeti.IsPolyakLojasiewicz μ (sInf (Set.range f)) f (gradient f) := by
  obtain ⟨xStar, hmin, hpl'⟩ := satisfiesPLMin_iff_exists_isPolyakLojasiewicz.mp hpl
  have hb : BddBelow (Set.range f) := by
    refine ⟨f xStar, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hmin (Set.mem_univ x)
  have hEq : sInf (Set.range f) = f xStar :=
    le_antisymm (csInf_le hb ⟨xStar, rfl⟩)
      (le_csInf (Set.range_nonempty f) fun _ ⟨x, hx⟩ ↦ hx ▸ hmin (Set.mem_univ x))
  rw [hEq]
  exact ⟨isBoundedBelowBy_iff.mpr fun x ↦ hmin (Set.mem_univ x), hpl'⟩

/-! ### 2. Algebraic identities, PAGE descent, and step-size bounds -/

/-- Peter–Paul / Young squared-norm inequality `‖x + y‖ ^ 2 ≤ (1 + s) ‖x‖ ^ 2 + (1 + s⁻¹) ‖y‖ ^ 2`
for `0 < s`. -/
theorem norm_add_sq_le_one_add_mul {E : Type*} [SeminormedAddCommGroup E]
    {s : ℝ} (hs : 0 < s) (x y : E) :
    ‖x + y‖ ^ 2 ≤ (1 + s) * ‖x‖ ^ 2 + (1 + s⁻¹) * ‖y‖ ^ 2 := by
  have htri : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have hdiff : 0 ≤ s * ((1 + s) * ‖x‖ ^ 2 + (1 + s⁻¹) * ‖y‖ ^ 2 - (‖x‖ + ‖y‖) ^ 2) := by
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    calc
      0 ≤ (s * ‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
      _ = s * ((1 + s) * ‖x‖ ^ 2 + (1 + s⁻¹) * ‖y‖ ^ 2 - (‖x‖ + ‖y‖) ^ 2) := by
        linear_combination -(‖y‖ ^ 2) * hinv
  have h2 : (‖x‖ + ‖y‖) ^ 2 ≤ (1 + s) * ‖x‖ ^ 2 + (1 + s⁻¹) * ‖y‖ ^ 2 := by
    nlinarith [nonneg_of_mul_nonneg_right hdiff hs]
  exact htri.trans h2

/-- Elementary momentum contraction inequality `(1 - α) * (1 + α / 2) ≤ 1 - α / 2`. -/
theorem one_sub_mul_one_add_half_le (α : ℝ) :
    (1 - α) * (1 + α / 2) ≤ 1 - α / 2 := by
  nlinarith [sq_nonneg α]

/-- Squared-factor momentum contraction inequality `(1 - α) ^ 2 * (1 + α / 2) ≤ 1 - α / 2` for
`0 < α ≤ 1`. -/
theorem one_sub_sq_mul_one_add_half_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    (1 - α) ^ 2 * (1 + α / 2) ≤ 1 - α / 2 := by
  have hsq : (1 - α) ^ 2 ≤ 1 - α := by nlinarith
  have hpos : 0 ≤ 1 + α / 2 := by linarith
  exact (mul_le_mul_of_nonneg_right hsq hpos).trans (one_sub_mul_one_add_half_le α)

/-- Elementary reciprocal momentum inequality `(1 - α) * (1 + 2 / α) ≤ 2 / α` for `0 < α`. -/
theorem one_sub_mul_one_add_two_div_le {α : ℝ} (hα : 0 < α) :
    (1 - α) * (1 + 2 / α) ≤ 2 / α := by
  have hmul : α * (2 / α) = 2 := by field_simp [hα.ne']
  nlinarith

/-- Squared-factor reciprocal momentum inequality `(1 - α) ^ 2 * (1 + 2 / α) ≤ 2 / α` for
`0 < α ≤ 1`. -/
theorem one_sub_sq_mul_one_add_two_div_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    (1 - α) ^ 2 * (1 + 2 / α) ≤ 2 / α := by
  have hsq : (1 - α) ^ 2 ≤ 1 - α := by nlinarith
  have hpos : 0 ≤ 1 + 2 / α := by positivity
  exact (mul_le_mul_of_nonneg_right hsq hpos).trans (one_sub_mul_one_add_two_div_le hα₀)

/-- Inexact gradient step descent inequality (PAGE lemma): for `L`-smooth `f`, `0 < γ`, and
`xNext = x - γ • g`,
`f xNext ≤ f x - γ / 2 * ‖∇f(x)‖ ^ 2 - (1 / (2 * γ) - L / 2) * ‖xNext - x‖ ^ 2 +
γ / 2 * ‖g - ∇f(x)‖ ^ 2`. -/
theorem lemma_page {d : ℕ} {L γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g xNext : EuclideanSpace ℝ (Fin d)}
    (hf : IsSmooth L f) (hγ : 0 < γ) (hxNext : xNext = x - γ • g) :
    f xNext ≤ f x - γ / 2 * ‖gradient f x‖ ^ 2 -
      (1 / (2 * γ) - L / 2) * ‖xNext - x‖ ^ 2 + γ / 2 * ‖g - gradient f x‖ ^ 2 := by
  have hquad := hf.apply_le_add_inner_add_half_mul_norm_sq x xNext
  have hdx : xNext - x = -(γ • g) := by rw [hxNext]; abel
  have hdx_norm : ‖xNext - x‖ ^ 2 = γ ^ 2 * ‖g‖ ^ 2 := by
    rw [hdx, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  have hpol : ‖g - gradient f x‖ ^ 2 =
      ‖g‖ ^ 2 - 2 * ⟪gradient f x, g⟫_ℝ + ‖gradient f x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner : ⟪gradient f x, xNext - x⟫_ℝ = -γ * ⟪gradient f x, g⟫_ℝ := by
    rw [hdx, inner_neg_right, real_inner_smul_right]; ring
  have hg_sq : (1 / (2 * γ)) * ‖xNext - x‖ ^ 2 = γ / 2 * ‖g‖ ^ 2 := by
    rw [hdx_norm]; field_simp [hγ.ne']
  rw [hinner] at hquad
  calc
    f xNext ≤ f x + -γ * ⟪gradient f x, g⟫_ℝ + L / 2 * ‖xNext - x‖ ^ 2 := hquad
    _ = f x - γ / 2 * ‖gradient f x‖ ^ 2 - (1 / (2 * γ) * ‖xNext - x‖ ^ 2) +
          L / 2 * ‖xNext - x‖ ^ 2 +
          γ / 2 * (‖g‖ ^ 2 - 2 * ⟪gradient f x, g⟫_ℝ + ‖gradient f x‖ ^ 2) := by
      rw [hg_sq]; ring
    _ = f x - γ / 2 * ‖gradient f x‖ ^ 2 -
          (1 / (2 * γ) - L / 2) * ‖xNext - x‖ ^ 2 + γ / 2 * ‖g - gradient f x‖ ^ 2 := by
      rw [← hpol]; ring

/-- Quadratic-linear step-size inequality: if `0 ≤ a`, `0 ≤ b`, `0 < √a + b`, and
`0 ≤ γ ≤ 1 / (√a + b)`, then `a * γ ^ 2 + b * γ ≤ 1`. -/
theorem lemma_step_size {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < Real.sqrt a + b) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / (Real.sqrt a + b)) :
    a * γ ^ 2 + b * γ ≤ 1 := by
  have hmul : (Real.sqrt a + b) * γ ≤ 1 := by
    calc
      (Real.sqrt a + b) * γ ≤ (Real.sqrt a + b) * (1 / (Real.sqrt a + b)) :=
        mul_le_mul_of_nonneg_left hγ₁ hab.le
      _ = 1 := mul_one_div_cancel hab.ne'
  have hsa_nn : 0 ≤ Real.sqrt a * γ := mul_nonneg (Real.sqrt_nonneg a) hγ₀
  have hsa_le : Real.sqrt a * γ ≤ 1 := by
    have hbg : 0 ≤ b * γ := mul_nonneg hb hγ₀
    linarith
  have hsq : a * γ ^ 2 ≤ Real.sqrt a * γ := by
    calc
      a * γ ^ 2 = (Real.sqrt a * γ) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha]
      _ ≤ 1 * (Real.sqrt a * γ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hsa_le hsa_nn
      _ = Real.sqrt a * γ := one_mul _
  linarith

/-- Lower tightness of `1 / (√a + b)` against `min (1 / √a) (1 / b)` for `0 < a` and `0 < b`. -/
theorem lemma_step_size_le_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (Real.sqrt a + b) ≤ min (1 / Real.sqrt a) (1 / b) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  exact le_min (one_div_le_one_div_of_le hsa (by linarith))
    (one_div_le_one_div_of_le hb (by linarith))

/-- Upper factor-`2` tightness `min (1 / √a) (1 / b) ≤ 2 / (√a + b)` for `0 < a` and `0 < b`. -/
theorem min_le_two_mul_step_size {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min (1 / Real.sqrt a) (1 / b) ≤ 2 / (Real.sqrt a + b) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hab : 0 < Real.sqrt a + b := by linarith
  rcases le_total (Real.sqrt a) b with h | h
  · calc
      min (1 / Real.sqrt a) (1 / b) ≤ 1 / b := min_le_right _ _
      _ = 2 / (2 * b) := by field_simp [hb.ne']
      _ ≤ 2 / (Real.sqrt a + b) := div_le_div_of_nonneg_left (by norm_num) hab (by linarith)
  · calc
      min (1 / Real.sqrt a) (1 / b) ≤ 1 / Real.sqrt a := min_le_left _ _
      _ = 2 / (2 * Real.sqrt a) := by field_simp [hsa.ne']
      _ ≤ 2 / (Real.sqrt a + b) := div_le_div_of_nonneg_left (by norm_num) hab (by linarith)

end Papers.arxiv_2402_06412
