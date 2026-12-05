module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miltiadis Poursanidis, Patrick Link, Jochen
   Schmid, Uwe Teicher, "Incorporating Shape Knowledge into Regression Models",
   arXiv:2409.17084 (v1), https://arxiv.org/abs/2409.17084v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17084.ShapeConstraints

import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Sequences

/-!
# Shape-Constrained Ridge SIP, Slater Finite Discretization, $\varepsilon$-Relaxation, and ISI

This module formalizes the semi-infinite programming (SIP) formulation of shape-constrained ridge
regression (SIASCOR), strict feasibility (Slater) finite-discretization guarantees,
$\varepsilon$-constraint relaxation stability, the Inspection--Specification--Integration (ISI)
iterative workflow, and cross-validated root-mean-squared error (RMSE) evaluation in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2409_17084.ridgeObj`, `Papers.arxiv_2409_17084.convexOn_ridgeObj`,
  `Papers.arxiv_2409_17084.strictConvexOn_ridgeObj`,
  `Papers.arxiv_2409_17084.shapeConstrainedSIP`,
  `Papers.arxiv_2409_17084.existsUnique_isOptimal_shapeConstrainedSIP`,
  `Papers.arxiv_2409_17084.existsUnique_isOptimal_affineShapeSIP`,
  `Papers.arxiv_2409_17084.ridge_lam_zero_nonunique_witness`: ridge objective, semi-infinite
  program construction, existence and uniqueness for $\lambda > 0$, and non-uniqueness witness at
  $\lambda = 0$.
- `Papers.arxiv_2409_17084.IsStrictlyFeasible`,
  `Papers.arxiv_2409_17084.tightenShapeConstraint`,
  `Papers.arxiv_2409_17084.exists_finite_tightened_feasible_approx_optimal`: Slater strict
  feasibility and finite-discretization tightened SIP guarantee yielding global shape compliance on
  all of $X$ together with arbitrary $\delta > 0$ optimality precision.
- `Papers.arxiv_2409_17084.relaxConstraint`,
  `Papers.arxiv_2409_17084.isStrictlyFeasible_relaxConstraint_of_feasible`,
  `Papers.arxiv_2409_17084.existsUnique_isOptimal_relaxConstraint`,
  `Papers.arxiv_2409_17084.ridgeObj_le_of_relaxConstraint_le`,
  `Papers.arxiv_2409_17084.tendsto_relaxConstraint_optimal`: uniform $\varepsilon$-constraint
  relaxation, automatic strict feasibility for $\varepsilon > 0$, value monotonicity, and
  convergence of relaxed minimizers and optimal values as $\varepsilon \to 0^+$.
- `Papers.arxiv_2409_17084.existsUnique_isOptimal_unconstrainedRidge`,
  `Papers.arxiv_2409_17084.minDistToDataset`,
  `Papers.arxiv_2409_17084.exists_high_and_low_fidelity_points`,
  `Papers.arxiv_2409_17084.isi_ridgeObj_le_and_eq_iff`,
  `Papers.arxiv_2409_17084.modelFoldRMSE`, `Papers.arxiv_2409_17084.cvMeanRMSE`: ISI initial
  unconstrained ridge estimator, dataset-distance inspection points, constraint refinement
  monotonicity with equality characterization, and cross-validated RMSE metrics.

## Source correspondence

Anchored to `author.tex` (`arXiv:2409.17084v1`):

- `\label{sec:SIASCOR}`, `\label{eq:shape-constrained-regression}`: `ridgeObj`,
  `strictConvexOn_ridgeObj`, `shapeConstrainedSIP`, `existsUnique_isOptimal_shapeConstrainedSIP`,
  `existsUnique_isOptimal_affineShapeSIP`, `IsStrictlyFeasible`,
  `exists_finite_tightened_feasible_approx_optimal`, `relaxConstraint`,
  `tendsto_relaxConstraint_optimal`.
- `\label{sec:ISI}`: `existsUnique_isOptimal_unconstrainedRidge`, `minDistToDataset`,
  `exists_high_and_low_fidelity_points`, `isi_ridgeObj_le_and_eq_iff`.
- `\label{sec:realworldexamples}`: `modelFoldRMSE`, `cvMeanRMSE`, `cvMeanRMSE_nonneg`,
  `cvMeanRMSE_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace ProbabilityTheory

/-- Sample root-mean-squared error (RMSE) of residuals `r` over a finite index set `s`. -/
noncomputable def sampleRMSE {ι : Type*} (s : Finset ι) (r : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i ∈ s, r i ^ 2) / (s.card : ℝ))

theorem sampleRMSE_nonneg {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    0 ≤ sampleRMSE s r :=
  Real.sqrt_nonneg _

theorem sampleRMSE_sq {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    sampleRMSE s r ^ 2 = (∑ i ∈ s, r i ^ 2) / (s.card : ℝ) :=
  Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))

theorem sampleRMSE_zero_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (r : ι → ℝ) :
    sampleRMSE s r = 0 ↔ ∀ i ∈ s, r i = 0 := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [sampleRMSE, Real.sqrt_eq_zero (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)), div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i hi ↦ sq_eq_zero_iff.mp (h i hi), fun h i hi ↦ by rw [h i hi, sq, mul_zero]⟩

/-- Sample arithmetic mean of a real-valued function on a finite type. -/
noncomputable def sampleMean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i : ι, f i) / (Fintype.card ι : ℝ)

theorem sampleMean_apply {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    sampleMean f = (∑ i : ι, f i) / (Fintype.card ι : ℝ) := rfl

end ProbabilityTheory

open Filter Set ProbabilityTheory
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2409_17084

/-! ### 1. Ridge Objective and Shape-Constrained Semi-Infinite Program -/

section RidgeSIP

private lemma continuous_finset_sum_real {X α : Type*} [TopologicalSpace X] {s : Finset α}
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Ridge-regularized empirical squared-error objective
$J_\lambda(w) = \sum_{k=1}^n |y^k - \widehat{y}_w(x^k)|^2 + \lambda \|w\|^2$. -/
noncomputable def ridgeObj {n d : ℕ} {ι : Type*} [Fintype ι]
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ)
    (w : EuclideanSpace ℝ ι) : ℝ :=
  (∑ k : Fin n, |yData k - linearModel w φ (xData k)| ^ 2) + lam * ‖w‖ ^ 2

theorem ridgeObj_def {n d : ℕ} {ι : Type*} [Fintype ι]
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ) :
    ridgeObj xData yData φ lam =
      fun w ↦ (∑ k : Fin n, |yData k - linearModel w φ (xData k)| ^ 2) + lam * ‖w‖ ^ 2 := rfl

@[simp, grind =]
theorem ridgeObj_apply {n d : ℕ} {ι : Type*} [Fintype ι]
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ) (w : EuclideanSpace ℝ ι) :
    ridgeObj xData yData φ lam w =
      (∑ k : Fin n, |yData k - linearModel w φ (xData k)| ^ 2) + lam * ‖w‖ ^ 2 := rfl

theorem ridgeObj_nonneg {n d : ℕ} {ι : Type*} [Fintype ι]
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) {lam : ℝ} (hlam : 0 ≤ lam)
    (w : EuclideanSpace ℝ ι) : 0 ≤ ridgeObj xData yData φ lam w :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hlam (sq_nonneg ‖w‖))

/-- Continuity of `ridgeObj xData yData φ lam`. -/
theorem continuous_ridgeObj {n d : ℕ} {ι : Type*} [Fintype ι]
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ) :
    Continuous (ridgeObj xData yData φ lam) :=
  (continuous_finset_sum_real fun _ _ ↦
    ((continuous_const.sub (continuous_id.inner continuous_const)).abs.pow 2)).add
    (continuous_const.mul (continuous_norm.pow 2))

private lemma norm_combo_sq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  have h1 : ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * inner ℝ u v + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have ha2 : a ^ 2 = a - a * b := by
    calc a ^ 2 = a * (a + b) - a * b := by ring
      _ = a - a * b := by rw [hab, mul_one]
  have hb2 : b ^ 2 = b - a * b := by
    calc b ^ 2 = b * (a + b) - a * b := by ring
      _ = b - a * b := by rw [hab, mul_one]
  rw [h1, h2, ha2, hb2]; ring

private lemma strictConvexOn_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : StrictConvexOn ℝ s (fun w : E ↦ ‖w‖ ^ 2) := by
  refine ⟨hs, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [norm_combo_sq u v hab]
  linarith [mul_pos (mul_pos ha hb) (pow_pos (norm_sub_pos_iff.mpr huv) 2)]

private lemma convexOn_residual_sum_sq {n d : ℕ} {ι : Type*} [Fintype ι]
    {s : Set (EuclideanSpace ℝ ι)} (hs : Convex ℝ s)
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    ConvexOn ℝ s (fun w ↦ ∑ k : Fin n, |yData k - linearModel w φ (xData k)| ^ 2) := by
  refine ⟨hs, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [sq_abs, linearModel_apply, inner_add_left, real_inner_smul_left]
  let r₁ : ℝ := yData k - inner ℝ u (φ (xData k))
  let r₂ : ℝ := yData k - inner ℝ v (φ (xData k))
  have hcomb : yData k - (a * inner ℝ u (φ (xData k)) + b * inner ℝ v (φ (xData k))) =
      a * r₁ + b * r₂ := by
    dsimp [r₁, r₂]
    calc yData k - (a * inner ℝ u (φ (xData k)) + b * inner ℝ v (φ (xData k)))
        = (a + b) * yData k - (a * inner ℝ u (φ (xData k)) + b * inner ℝ v (φ (xData k))) := by
          rw [hab, one_mul]
      _ = a * (yData k - inner ℝ u (φ (xData k))) +
          b * (yData k - inner ℝ v (φ (xData k))) := by ring
  rw [hcomb]
  have hid : a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 = a * b * (r₁ - r₂) ^ 2 := by
    calc a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2
        = a * (a + b) * r₁ ^ 2 + b * (a + b) * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (r₁ - r₂) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r₁ - r₂))]

/-- Convexity of `ridgeObj` on any convex set `s` when `0 ≤ lam`. -/
theorem convexOn_ridgeObj {n d : ℕ} {ι : Type*} [Fintype ι] {s : Set (EuclideanSpace ℝ ι)}
    (hs : Convex ℝ s) (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ s (ridgeObj xData yData φ lam) := by
  refine ⟨hs, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hres := (convexOn_residual_sum_sq hs xData yData φ).2 hu hv ha hb hab
  have hnorm : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
    rw [norm_combo_sq u v hab]
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u - v‖)]
  have hreg := mul_le_mul_of_nonneg_left hnorm hlam
  simp only [ridgeObj_apply, smul_eq_mul] at hres ⊢; linarith

/-- Strict convexity of `ridgeObj xData yData φ lam` on any convex set `s` whenever `0 < lam`. -/
theorem strictConvexOn_ridgeObj {n d : ℕ} {ι : Type*} [Fintype ι] {s : Set (EuclideanSpace ℝ ι)}
    (hs : Convex ℝ s) (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ s (ridgeObj xData yData φ lam) := by
  refine ⟨hs, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hres := (convexOn_residual_sum_sq hs xData yData φ).2 hu hv ha.le hb.le hab
  have hnorm := (strictConvexOn_norm_sq hs).2 hu hv huv ha hb hab
  simp only [smul_eq_mul] at hres hnorm
  have hreg := mul_lt_mul_of_pos_left hnorm hlam
  simp only [ridgeObj_apply, smul_eq_mul]; linarith

/-- Semi-infinite program formulation of shape-constrained ridge regression. -/
noncomputable def shapeConstrainedSIP {n d : ℕ} {ι I : Type*} [Fintype ι]
    (W : Set (EuclideanSpace ℝ ι)) (X : Set (EuclideanSpace ℝ (Fin d)))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    Optimization.SemiInfiniteProgram (EuclideanSpace ℝ ι) (I × EuclideanSpace ℝ (Fin d)) where
  baseSet := W
  indexSet := Set.univ ×ˢ X
  obj := ridgeObj xData yData φ lam
  constraint w p := g p.1 w p.2

theorem shapeConstrainedSIP_def {n d : ℕ} {ι I : Type*} [Fintype ι]
    (W : Set (EuclideanSpace ℝ ι)) (X : Set (EuclideanSpace ℝ (Fin d)))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    shapeConstrainedSIP W X xData yData φ lam g =
      { baseSet := W, indexSet := Set.univ ×ˢ X, obj := ridgeObj xData yData φ lam,
        constraint := fun w p ↦ g p.1 w p.2 } := rfl

@[simp, grind =]
theorem shapeConstrainedSIP_baseSet {n d : ℕ} {ι I : Type*} [Fintype ι]
    (W : Set (EuclideanSpace ℝ ι)) (X : Set (EuclideanSpace ℝ (Fin d)))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    (shapeConstrainedSIP W X xData yData φ lam g).baseSet = W := rfl

@[simp, grind =]
theorem shapeConstrainedSIP_indexSet {n d : ℕ} {ι I : Type*} [Fintype ι]
    (W : Set (EuclideanSpace ℝ ι)) (X : Set (EuclideanSpace ℝ (Fin d)))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    (shapeConstrainedSIP W X xData yData φ lam g).indexSet = Set.univ ×ˢ X := rfl

@[simp, grind =]
theorem shapeConstrainedSIP_obj {n d : ℕ} {ι I : Type*} [Fintype ι]
    (W : Set (EuclideanSpace ℝ ι)) (X : Set (EuclideanSpace ℝ (Fin d)))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    (shapeConstrainedSIP W X xData yData φ lam g).obj = ridgeObj xData yData φ lam := rfl

@[simp, grind =]
theorem shapeConstrainedSIP_constraint {n d : ℕ} {ι I : Type*} [Fintype ι]
    (W : Set (EuclideanSpace ℝ ι)) (X : Set (EuclideanSpace ℝ (Fin d)))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ ι) (p : I × EuclideanSpace ℝ (Fin d)) :
    (shapeConstrainedSIP W X xData yData φ lam g).constraint w p = g p.1 w p.2 := rfl

@[grind =]
theorem mem_feasibleSet_shapeConstrainedSIP_iff {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {xData : Fin n → EuclideanSpace ℝ (Fin d)} {yData : Fin n → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {lam : ℝ}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ ι} :
    w ∈ (shapeConstrainedSIP W X xData yData φ lam g).feasibleSet ↔
      w ∈ W ∧ ∀ i : I, ∀ x ∈ X, g i w x ≤ 0 := by
  simp only [Optimization.SemiInfiniteProgram.mem_feasibleSet_iff, shapeConstrainedSIP_baseSet,
    shapeConstrainedSIP_indexSet, shapeConstrainedSIP_constraint, Prod.forall, mem_prod, mem_univ,
    true_and]

private lemma eq_of_isOptimalOn_shapeConstrainedSIP {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {xData : Fin n → EuclideanSpace ℝ (Fin d)} {yData : Fin n → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {lam : ℝ}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (I × EuclideanSpace ℝ (Fin d))} (hW_conv : Convex ℝ W) (hlam : 0 < lam)
    (hg_conv : ∀ p ∈ S, ConvexOn ℝ W (fun w ↦ g p.1 w p.2))
    {w₁ w₂ : EuclideanSpace ℝ ι}
    (hw₁ : (shapeConstrainedSIP W X xData yData φ lam g).IsOptimalOn S w₁)
    (hw₂ : (shapeConstrainedSIP W X xData yData φ lam g).IsOptimalOn S w₂) :
    w₁ = w₂ := by
  let P := shapeConstrainedSIP W X xData yData φ lam g
  by_contra hne
  have hfeas₁ := (P.isOptimalOn_iff.1 hw₁).1
  have hfeas₂ := (P.isOptimalOn_iff.1 hw₂).1
  let m : EuclideanSpace ℝ ι := (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
  have hm_feas : m ∈ P.feasibleOn S :=
    P.convex_feasibleOn hW_conv hg_conv hfeas₁ hfeas₂ (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_ridgeObj hW_conv xData yData φ hlam).2
    (P.feasibleOn_subset_baseSet S hfeas₁) (P.feasibleOn_subset_baseSet S hfeas₂)
    hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ : P.obj w₁ ≤ P.obj m := P.obj_le_of_isOptimalOn hw₁ hm_feas
  have hle₂ : P.obj w₂ ≤ P.obj m := P.obj_le_of_isOptimalOn hw₂ hm_feas
  change ridgeObj xData yData φ lam w₁ ≤ ridgeObj xData yData φ lam m at hle₁
  change ridgeObj xData yData φ lam w₂ ≤ ridgeObj xData yData φ lam m at hle₂
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Global existence and uniqueness of the optimal parameter vector for `shapeConstrainedSIP`
whenever `W` is compact and convex, `0 < lam`, each `w ↦ g i w x` (`x ∈ X`) is continuous and
convex on `W`, and the problem is feasible. -/
theorem existsUnique_isOptimal_shapeConstrainedSIP {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    {lam : ℝ} {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_comp : IsCompact W) (hW_conv : Convex ℝ W) (hlam : 0 < lam)
    (hg_cont : ∀ i : I, ∀ x ∈ X, ContinuousOn (fun w ↦ g i w x) W)
    (hg_conv : ∀ i : I, ∀ x ∈ X, ConvexOn ℝ W (fun w ↦ g i w x))
    (hfeas : ∃ w ∈ W, ∀ i : I, ∀ x ∈ X, g i w x ≤ 0) :
    ∃! wStar, (shapeConstrainedSIP W X xData yData φ lam g).IsOptimal wStar := by
  let P := shapeConstrainedSIP W X xData yData φ lam g
  have hne : P.feasibleSet.Nonempty := by
    obtain ⟨w₀, hw₀W, hw₀g⟩ := hfeas
    exact ⟨w₀, mem_feasibleSet_shapeConstrainedSIP_iff.2 ⟨hw₀W, hw₀g⟩⟩
  obtain ⟨wStar, hwStar⟩ := P.exists_isOptimal_of_isCompact hW_comp
    (continuous_ridgeObj xData yData φ lam).continuousOn
    (by rintro ⟨i, x⟩ ⟨-, hx⟩; exact hg_cont i x hx) hne
  refine ⟨wStar, hwStar, fun w' hw' ↦ ?_⟩
  exact eq_of_isOptimalOn_shapeConstrainedSIP hW_conv hlam
    (by rintro ⟨i, x⟩ ⟨-, hx⟩; exact hg_conv i x hx) hw' hwStar

/-- Existence and uniqueness of the optimal parameter vector for `shapeConstrainedSIP` with
affine-in-parameters shape constraints `g i = affineParamConstraint (ψ i) (c i)` under compact
convex `W`, `0 < lam`, and feasibility. -/
theorem existsUnique_isOptimal_affineShapeSIP {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) {lam : ℝ}
    (ψ : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (c : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (hW_comp : IsCompact W) (hW_conv : Convex ℝ W) (hlam : 0 < lam)
    (hfeas : ∃ w ∈ W, ∀ i : I, ∀ x ∈ X, affineParamConstraint (ψ i) (c i) w x ≤ 0) :
    ∃! wStar, (shapeConstrainedSIP W X xData yData φ lam
      (fun i ↦ affineParamConstraint (ψ i) (c i))).IsOptimal wStar :=
  existsUnique_isOptimal_shapeConstrainedSIP xData yData φ hW_comp hW_conv hlam
    (fun i x _ ↦ (continuous_affineParamConstraint_param (ψ i) (c i) x).continuousOn)
    (fun i x _ ↦ convexOn_affineParamConstraint hW_conv (ψ i) (c i) x) hfeas

/-- Sharpness of `0 < lam` for uniqueness at `lam = 0`: distinct parameters `!₂[1, 0]` and
`!₂[0, 1]` are both globally optimal on `W = [-1, 1]^2`, `X = [0, 1]`. -/
theorem ridge_lam_zero_nonunique_witness :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 2))) (X : Set (EuclideanSpace ℝ (Fin 1)))
      (xData : Fin 1 → EuclideanSpace ℝ (Fin 1)) (yData : Fin 1 → ℝ)
      (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (g : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (w₁ w₂ : EuclideanSpace ℝ (Fin 2)),
      IsCompact W ∧ Convex ℝ W ∧ IsCompact X ∧ Convex ℝ X ∧ w₁ ≠ w₂ ∧
        (shapeConstrainedSIP W X xData yData φ 0 g).IsOptimal w₁ ∧
        (shapeConstrainedSIP W X xData yData φ 0 g).IsOptimal w₂ := by
  let W : Set (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' Set.pi Set.univ (fun _ ↦ Icc (-1 : ℝ) 1)
  let X : Set (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.equiv (Fin 1) ℝ) ⁻¹' Set.pi Set.univ (fun _ ↦ Icc (0 : ℝ) 1)
  let xData : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let yData : Fin 1 → ℝ := fun _ ↦ 1
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
  let g : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ w x ↦ x 0 - (w 0 + w 1)
  let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let w₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hW_comp : IsCompact W :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hW_conv : Convex ℝ W :=
    (convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1).linear_preimage
      (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap
  have hX_comp : IsCompact X :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hX_conv : Convex ℝ X :=
    (convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1).linear_preimage
      (EuclideanSpace.equiv (Fin 1) ℝ).toLinearMap
  have hw_ne : w₁ ≠ w₂ := fun h ↦ by
    have h0 : w₁ 0 = w₂ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [w₁, w₂] at h0
  have hw₁_feas : w₁ ∈ (shapeConstrainedSIP W X xData yData φ 0 g).feasibleSet := by
    rw [mem_feasibleSet_shapeConstrainedSIP_iff]
    refine ⟨fun k _ ↦ by fin_cases k <;> norm_num [w₁], fun _ x hx ↦ ?_⟩
    have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := hx 0 (mem_univ 0)
    norm_num [g, w₁]; exact hx0.2
  have hw₂_feas : w₂ ∈ (shapeConstrainedSIP W X xData yData φ 0 g).feasibleSet := by
    rw [mem_feasibleSet_shapeConstrainedSIP_iff]
    refine ⟨fun k _ ↦ by fin_cases k <;> norm_num [w₂], fun _ x hx ↦ ?_⟩
    have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := hx 0 (mem_univ 0)
    norm_num [g, w₂]; exact hx0.2
  have hw₁_zero : ridgeObj xData yData φ 0 w₁ = 0 := by
    simp [ridgeObj_apply, xData, yData, φ, w₁, linearModel_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
  have hw₂_zero : ridgeObj xData yData φ 0 w₂ = 0 := by
    simp [ridgeObj_apply, xData, yData, φ, w₂, linearModel_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
  refine ⟨W, X, xData, yData, φ, g, w₁, w₂, hW_comp, hW_conv, hX_comp, hX_conv, hw_ne,
    ⟨hw₁_feas, isMinOn_iff.2 fun w _ ↦ ?_⟩, ⟨hw₂_feas, isMinOn_iff.2 fun w _ ↦ ?_⟩⟩
  · simp only [shapeConstrainedSIP_obj]; rw [hw₁_zero]; exact ridgeObj_nonneg xData yData φ le_rfl w
  · simp only [shapeConstrainedSIP_obj]; rw [hw₂_zero]; exact ridgeObj_nonneg xData yData φ le_rfl w

end RidgeSIP

/-! ### 2. Strict Feasibility (Slater Condition) and Finite-Discretization Optimality -/

section StrictFeasibilityAndDiscretization

/-- Slater strict feasibility of `w` for a semi-infinite program `P`. -/
def IsStrictlyFeasible {X_dec Idx : Type*}
    (P : Optimization.SemiInfiniteProgram X_dec Idx) (w : X_dec) : Prop :=
  w ∈ P.baseSet ∧ ∀ u ∈ P.indexSet, P.constraint w u < 0

theorem isStrictlyFeasible_def {X_dec Idx : Type*}
    (P : Optimization.SemiInfiniteProgram X_dec Idx) (w : X_dec) :
    IsStrictlyFeasible P w = (w ∈ P.baseSet ∧ ∀ u ∈ P.indexSet, P.constraint w u < 0) := rfl

@[simp, grind =]
theorem isStrictlyFeasible_iff {X_dec Idx : Type*}
    {P : Optimization.SemiInfiniteProgram X_dec Idx} {w : X_dec} :
    IsStrictlyFeasible P w ↔ w ∈ P.baseSet ∧ ∀ u ∈ P.indexSet, P.constraint w u < 0 := Iff.rfl

theorem IsStrictlyFeasible.isFeasible {X_dec Idx : Type*}
    {P : Optimization.SemiInfiniteProgram X_dec Idx} {w : X_dec} (hw : IsStrictlyFeasible P w) :
    P.IsFeasible w := ⟨hw.1, fun u hu ↦ (hw.2 u hu).le⟩

@[grind =]
theorem isStrictlyFeasible_shapeConstrainedSIP_iff {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {xData : Fin n → EuclideanSpace ℝ (Fin d)} {yData : Fin n → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {lam : ℝ}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ ι} :
    IsStrictlyFeasible (shapeConstrainedSIP W X xData yData φ lam g) w ↔
      w ∈ W ∧ ∀ i : I, ∀ x ∈ X, g i w x < 0 := by
  simp only [isStrictlyFeasible_iff, shapeConstrainedSIP_baseSet, shapeConstrainedSIP_indexSet,
    shapeConstrainedSIP_constraint, Prod.forall, mem_prod, mem_univ, true_and]

/-- Tightened SIP constraint family `g_τ(i, w, x) = g i w x + τ`. -/
def tightenShapeConstraint {d : ℕ} {ι I : Type*} (τ : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : I) (w : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) : ℝ := g i w x + τ

theorem tightenShapeConstraint_def {d : ℕ} {ι I : Type*} (τ : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    tightenShapeConstraint τ g = fun i w x ↦ g i w x + τ := rfl

@[simp, grind =]
theorem tightenShapeConstraint_apply {d : ℕ} {ι I : Type*} (τ : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : I) (w : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) :
    tightenShapeConstraint τ g i w x = g i w x + τ := rfl

private lemma convexOn_add_const_real {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) (c : ℝ) :
    ConvexOn ℝ s (fun w ↦ f w + c) := by
  refine ⟨hf.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have h := hf.2 hu hv ha hb hab; simp only [smul_eq_mul] at h ⊢; linarith [congrArg (· * c) hab]

private lemma exists_uniform_slater_margin {d : ℕ} {ι I : Type*} [Finite I]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hg_cont : ∀ i : I, ContinuousOn
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin d) ↦ g i p.1 p.2) (W ×ˢ X))
    {wStrict : EuclideanSpace ℝ ι} (hwStrictW : wStrict ∈ W)
    (hwStrict_lt : ∀ i : I, ∀ x ∈ X, g i wStrict x < 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ i : I, ∀ x ∈ X, g i wStrict x ≤ -m := by
  classical
  cases nonempty_fintype I
  by_cases hI : Nonempty I
  · have hmax_each : ∀ i : I, ∃ x_i ∈ X, ∀ x ∈ X, g i wStrict x ≤ g i wStrict x_i := fun i ↦ by
      have hcont_i : ContinuousOn (fun x ↦ g i wStrict x) X :=
        (hg_cont i).comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨hwStrictW, hx⟩
      obtain ⟨x_i, hx_i, hmax_i⟩ := hX_comp.exists_isMaxOn hX_ne hcont_i
      exact ⟨x_i, hx_i, isMaxOn_iff.1 hmax_i⟩
    choose xMax hxMax_mem hxMax_le using hmax_each
    let vMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i wStrict (xMax i))
    have hvMax_neg : vMax < 0 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ ↦ hwStrict_lt i (xMax i) (hxMax_mem i)
    refine ⟨-vMax, neg_pos.mpr hvMax_neg, fun i x hx ↦ ?_⟩
    have h1 := hxMax_le i x hx
    have h2 : g i wStrict (xMax i) ≤ vMax :=
      Finset.le_sup' (fun j ↦ g j wStrict (xMax j)) (Finset.mem_univ i)
    linarith
  · exact ⟨1, zero_lt_one, fun i ↦ False.elim (hI ⟨i⟩)⟩

private lemma exists_tightened_convex_comb {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (lam : ℝ)
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_conv : Convex ℝ W) (hg_conv : ∀ i : I, ∀ x ∈ X, ConvexOn ℝ W (fun w ↦ g i w x))
    {wStar wStrict : EuclideanSpace ℝ ι} (hwStarW : wStar ∈ W) (hwStrictW : wStrict ∈ W)
    (hwStar_g : ∀ i : I, ∀ x ∈ X, g i wStar x ≤ 0)
    {m : ℝ} (hm_pos : 0 < m) (hm_le : ∀ i : I, ∀ x ∈ X, g i wStrict x ≤ -m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (τ : ℝ) (w_t : EuclideanSpace ℝ ι), 0 < τ ∧ w_t ∈ W ∧
      (∀ i : I, ∀ x ∈ X, g i w_t x + τ ≤ 0) ∧
      ridgeObj xData yData φ lam w_t < ridgeObj xData yData φ lam wStar + δ := by
  let seg : ℝ → EuclideanSpace ℝ ι := fun t ↦ (1 - t) • wStar + t • wStrict
  have hseg_cont : Continuous (fun t : ℝ ↦ ridgeObj xData yData φ lam (seg t)) :=
    (continuous_ridgeObj xData yData φ lam).comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have htend0 : Tendsto (fun t : ℝ ↦ ridgeObj xData yData φ lam (seg t))
      (𝓝 0) (𝓝 (ridgeObj xData yData φ lam (seg 0))) := hseg_cont.continuousAt.tendsto
  rw [Metric.tendsto_nhds_nhds] at htend0
  obtain ⟨r_t, hr_t_pos, hr_t⟩ := htend0 δ hδ
  let t₀ : ℝ := min (1 / 2) (r_t / 2)
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (half_pos hr_t_pos)
  have ht₀_le_one : t₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht₀_dist : dist t₀ 0 < r_t := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_t_pos)
  have hseg_close : ridgeObj xData yData φ lam (seg t₀) <
      ridgeObj xData yData φ lam wStar + δ := by
    have hd := hr_t ht₀_dist
    have hseg0 : seg 0 = wStar := by simp [seg]
    rw [hseg0, Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
  refine ⟨t₀ * m, seg t₀, mul_pos ht₀_pos hm_pos,
    hW_conv hwStarW hwStrictW (sub_nonneg.mpr ht₀_le_one) ht₀_pos.le (sub_add_cancel 1 t₀),
    fun i x hx ↦ ?_, hseg_close⟩
  have hconv_step := (hg_conv i x hx).2 hwStarW hwStrictW
    (sub_nonneg.mpr ht₀_le_one) ht₀_pos.le (sub_add_cancel 1 t₀)
  simp only [smul_eq_mul] at hconv_step
  have h1 : (1 - t₀) * g i wStar x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht₀_le_one) (hwStar_g i x hx)
  have h2 : t₀ * g i wStrict x ≤ -(t₀ * m) := by
    linarith [mul_le_mul_of_nonneg_left (hm_le i x hx) ht₀_pos.le]
  dsimp [seg]; linarith

private lemma exists_uniform_x_modulus {d : ℕ} {ι I : Type*} [Finite ι] [Finite I]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_comp : IsCompact W) (hX_comp : IsCompact X)
    (hg_cont : ∀ i : I, ContinuousOn
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin d) ↦ g i p.1 p.2) (W ×ˢ X))
    {τ : ℝ} (hτ_pos : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ i : I, ∀ w ∈ W, ∀ x ∈ X, ∀ z ∈ X,
      dist x z < η → |g i w x - g i w z| < τ := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype I
  by_cases hI : Nonempty I
  · have hunif_each : ∀ i : I, ∃ η_i : ℝ, 0 < η_i ∧
        ∀ w ∈ W, ∀ x ∈ X, ∀ z ∈ X, dist x z < η_i → |g i w x - g i w z| < τ := by
      intro i
      have huc : UniformContinuousOn (fun p ↦ g i p.1 p.2) (W ×ˢ X) :=
        (hW_comp.prod hX_comp).uniformContinuousOn_of_continuous (hg_cont i)
      obtain ⟨η_i, hη_i, hball_i⟩ := Metric.uniformContinuousOn_iff.1 huc τ hτ_pos
      refine ⟨η_i, hη_i, fun w hw x hx z hz hxz ↦ ?_⟩
      have hdist : dist (w, x) (w, z) < η_i := by
        simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hxz
      simpa [Real.dist_eq] using hball_i (w, x) ⟨hw, hx⟩ (w, z) ⟨hw, hz⟩ hdist
    choose ηVec hη_pos hη_ball using hunif_each
    let η : ℝ := Finset.univ.inf' Finset.univ_nonempty ηVec
    have hη_gt : 0 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hη_pos i
    exact ⟨η, hη_gt, fun i w hw x hx z hz hxz ↦
      hη_ball i w hw x hx z hz (hxz.trans_le (Finset.inf'_le ηVec (Finset.mem_univ i)))⟩
  · exact ⟨1, zero_lt_one, fun i ↦ False.elim (hI ⟨i⟩)⟩

/-- Adaptive feasible-point finite-discretization theorem under Slater strict feasibility:
for any `0 < δ`, there exist a tightening margin `0 < τ` and a finite discretization `S ⊆ X`
such that the tightened SIP on `S` admits a unique optimal solution `wHat` which is globally
feasible on all of `X` and `δ`-optimal for the original SIP. -/
theorem exists_finite_tightened_feasible_approx_optimal {n d : ℕ} {ι I : Type*}
    [Fintype ι] [Finite I]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    {lam : ℝ} {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_comp : IsCompact W) (hW_conv : Convex ℝ W)
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) (hlam : 0 < lam)
    (hg_cont : ∀ i : I, ContinuousOn
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin d) ↦ g i p.1 p.2) (W ×ˢ X))
    (hg_conv : ∀ i : I, ∀ x ∈ X, ConvexOn ℝ W (fun w ↦ g i w x))
    (hstrict : ∃ wStrict ∈ W, ∀ i : I, ∀ x ∈ X, g i wStrict x < 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (τ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin d))) (wHat : EuclideanSpace ℝ ι),
      0 < τ ∧ (↑S : Set (EuclideanSpace ℝ (Fin d))) ⊆ X ∧
      (∀ w, (shapeConstrainedSIP W (↑S) xData yData φ lam
        (tightenShapeConstraint τ g)).IsOptimal w ↔ w = wHat) ∧
      wHat ∈ (shapeConstrainedSIP W X xData yData φ lam g).feasibleSet ∧
      ∀ w ∈ (shapeConstrainedSIP W X xData yData φ lam g).feasibleSet,
        ridgeObj xData yData φ lam wHat ≤ ridgeObj xData yData φ lam w + δ := by
  let P := shapeConstrainedSIP W X xData yData φ lam g
  obtain ⟨wStrict, hwStrictW, hwStrict_lt⟩ := hstrict
  have hg_cont_slice : ∀ i : I, ∀ x ∈ X, ContinuousOn (fun w ↦ g i w x) W := fun i x hx ↦
    (hg_cont i).comp (continuous_id.prodMk continuous_const).continuousOn fun w hw ↦ ⟨hw, hx⟩
  obtain ⟨wStar, hwStar_opt, _⟩ :=
    existsUnique_isOptimal_shapeConstrainedSIP xData yData φ hW_comp hW_conv hlam hg_cont_slice
      hg_conv ⟨wStrict, hwStrictW, fun i x hx ↦ (hwStrict_lt i x hx).le⟩
  obtain ⟨hwStarW, hwStar_g⟩ := mem_feasibleSet_shapeConstrainedSIP_iff.1 hwStar_opt.1
  obtain ⟨m, hm_pos, hm_le⟩ :=
    exists_uniform_slater_margin hX_comp hX_ne hg_cont hwStrictW hwStrict_lt
  obtain ⟨τ, w_t, hτ_pos, hw_t_W, hw_t_tight, hseg_close⟩ :=
    exists_tightened_convex_comb xData yData φ lam hW_conv hg_conv hwStarW hwStrictW hwStar_g
      hm_pos hm_le hδ
  obtain ⟨η, hη_pos, hη_mod⟩ := exists_uniform_x_modulus hW_comp hX_comp hg_cont hτ_pos
  obtain ⟨S, hS_sub_X, hS_cover⟩ :
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        (↑S : Set (EuclideanSpace ℝ (Fin d))) ⊆ X ∧ X ⊆ ⋃ z ∈ S, Metric.ball z η := by
    obtain ⟨S, hS_sub, hS_cov⟩ := hX_comp.elim_nhds_subcover (fun x ↦ Metric.ball x η)
      fun x _ ↦ Metric.ball_mem_nhds x hη_pos
    exact ⟨S, hS_sub, hS_cov⟩
  let P_disc := shapeConstrainedSIP W (↑S) xData yData φ lam (tightenShapeConstraint τ g)
  have hg_disc_cont : ∀ i : I, ∀ z ∈ (↑S : Set (EuclideanSpace ℝ (Fin d))),
      ContinuousOn (fun w ↦ tightenShapeConstraint τ g i w z) W := fun i z hz ↦
    (hg_cont_slice i z (hS_sub_X hz)).add continuousOn_const
  have hg_disc_conv : ∀ i : I, ∀ z ∈ (↑S : Set (EuclideanSpace ℝ (Fin d))),
      ConvexOn ℝ W (fun w ↦ tightenShapeConstraint τ g i w z) := fun i z hz ↦
    convexOn_add_const_real (hg_conv i z (hS_sub_X hz)) τ
  obtain ⟨wHat, hwHat_opt, hwHat_uniq⟩ :=
    existsUnique_isOptimal_shapeConstrainedSIP xData yData φ hW_comp hW_conv hlam
      hg_disc_cont hg_disc_conv ⟨w_t, hw_t_W, fun i z hz ↦ hw_t_tight i z (hS_sub_X hz)⟩
  obtain ⟨hwHatW, hwHat_S⟩ := mem_feasibleSet_shapeConstrainedSIP_iff.1 hwHat_opt.1
  have hwHat_global_feas : wHat ∈ P.feasibleSet := by
    rw [mem_feasibleSet_shapeConstrainedSIP_iff]
    refine ⟨hwHatW, fun i x hx ↦ ?_⟩
    obtain ⟨z, hzS, hxz_ball⟩ := mem_iUnion₂.1 (hS_cover hx)
    have hdiff := (abs_lt.mp (hη_mod i wHat hwHatW x hx z (hS_sub_X hzS)
      (Metric.mem_ball.1 hxz_ball))).2
    have hS_z := hwHat_S i z hzS
    change g i wHat z + τ ≤ 0 at hS_z
    linarith
  have hw_t_disc_feas : w_t ∈ P_disc.feasibleSet :=
    mem_feasibleSet_shapeConstrainedSIP_iff.2 ⟨hw_t_W, fun i z hz ↦ hw_t_tight i z (hS_sub_X hz)⟩
  have hwHat_le_wt : ridgeObj xData yData φ lam wHat ≤ ridgeObj xData yData φ lam w_t :=
    P_disc.obj_le_of_isOptimal hwHat_opt hw_t_disc_feas
  refine ⟨τ, S, wHat, hτ_pos, hS_sub_X,
    fun w ↦ ⟨fun hw ↦ hwHat_uniq w hw, fun h ↦ h ▸ hwHat_opt⟩,
    hwHat_global_feas, fun w hw ↦ ?_⟩
  have hwStar_le_w : ridgeObj xData yData φ lam wStar ≤ ridgeObj xData yData φ lam w :=
    P.obj_le_of_isOptimal hwStar_opt hw
  linarith

end StrictFeasibilityAndDiscretization

/-! ### 3. Constraint Relaxation by $\varepsilon > 0$ and Stability -/

section ConstraintRelaxation

/-- Uniform $\varepsilon$-relaxed shape constraint family $g_{i,\varepsilon}(w, x) = g_i(w, x) -
\varepsilon$. -/
def relaxConstraint {d : ℕ} {ι I : Type*} (ε : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : I) (w : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) : ℝ := g i w x - ε

theorem relaxConstraint_def {d : ℕ} {ι I : Type*} (ε : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    relaxConstraint ε g = fun i w x ↦ g i w x - ε := rfl

@[simp, grind =]
theorem relaxConstraint_apply {d : ℕ} {ι I : Type*} (ε : ℝ)
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : I) (w : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) :
    relaxConstraint ε g i w x = g i w x - ε := rfl

@[simp]
theorem relaxConstraint_zero {d : ℕ} {ι I : Type*}
    (g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ) : relaxConstraint 0 g = g := by
  ext i w x; simp [relaxConstraint_apply]

@[grind =]
theorem mem_feasibleSet_relaxConstraint_iff {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {xData : Fin n → EuclideanSpace ℝ (Fin d)} {yData : Fin n → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {lam ε : ℝ}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ ι} :
    w ∈ (shapeConstrainedSIP W X xData yData φ lam (relaxConstraint ε g)).feasibleSet ↔
      w ∈ W ∧ ∀ i : I, ∀ x ∈ X, g i w x ≤ ε := by
  simp only [mem_feasibleSet_shapeConstrainedSIP_iff, relaxConstraint_apply, sub_le_iff_le_add,
    zero_add]

/-- Enlarging the relaxation tolerance `ε₁ ≤ ε₂` enlarges the feasible set. -/
theorem feasibleSet_relaxConstraint_mono {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {xData : Fin n → EuclideanSpace ℝ (Fin d)} {yData : Fin n → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {lam ε₁ ε₂ : ℝ}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ} (hε : ε₁ ≤ ε₂) :
    (shapeConstrainedSIP W X xData yData φ lam (relaxConstraint ε₁ g)).feasibleSet ⊆
      (shapeConstrainedSIP W X xData yData φ lam (relaxConstraint ε₂ g)).feasibleSet := by
  intro w hw; rw [mem_feasibleSet_relaxConstraint_iff] at hw ⊢
  exact ⟨hw.1, fun i x hx ↦ (hw.2 i x hx).trans hε⟩

/-- Automatic Slater strict feasibility under $\varepsilon > 0$ relaxation. -/
theorem isStrictlyFeasible_relaxConstraint_of_feasible {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {xData : Fin n → EuclideanSpace ℝ (Fin d)} {yData : Fin n → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {lam ε : ℝ}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ ι}
    (hw : w ∈ (shapeConstrainedSIP W X xData yData φ lam g).feasibleSet) (hε : 0 < ε) :
    IsStrictlyFeasible (shapeConstrainedSIP W X xData yData φ lam (relaxConstraint ε g)) w := by
  rw [mem_feasibleSet_shapeConstrainedSIP_iff] at hw
  rw [isStrictlyFeasible_shapeConstrainedSIP_iff]
  exact ⟨hw.1, fun i x hx ↦ by simp only [relaxConstraint_apply]; linarith [hw.2 i x hx]⟩

/-- Existence and uniqueness of the $\varepsilon$-relaxed optimal parameter vector. -/
theorem existsUnique_isOptimal_relaxConstraint {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    {lam ε : ℝ} {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_comp : IsCompact W) (hW_conv : Convex ℝ W) (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hg_cont : ∀ i : I, ∀ x ∈ X, ContinuousOn (fun w ↦ g i w x) W)
    (hg_conv : ∀ i : I, ∀ x ∈ X, ConvexOn ℝ W (fun w ↦ g i w x))
    (hfeas : ∃ w ∈ W, ∀ i : I, ∀ x ∈ X, g i w x ≤ 0) :
    ∃! wEps, (shapeConstrainedSIP W X xData yData φ lam (relaxConstraint ε g)).IsOptimal wEps := by
  obtain ⟨w₀, hw₀W, hw₀g⟩ := hfeas
  refine existsUnique_isOptimal_shapeConstrainedSIP xData yData φ hW_comp hW_conv hlam
    (fun i x hx ↦ (hg_cont i x hx).sub continuousOn_const)
    (fun i x hx ↦ by
      simpa [relaxConstraint_apply, sub_eq_add_neg] using
        convexOn_add_const_real (hg_conv i x hx) (-ε))
    ⟨w₀, hw₀W, fun i x hx ↦ by simp only [relaxConstraint_apply]; linarith [hw₀g i x hx]⟩

/-- Objective monotonicity under constraint relaxation: for `ε₁ ≤ ε₂`, the optimal ridge objective
at `ε₂` never exceeds the optimal ridge objective at `ε₁`. -/
theorem ridgeObj_le_of_relaxConstraint_le {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {xData : Fin n → EuclideanSpace ℝ (Fin d)} {yData : Fin n → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {lam ε₁ ε₂ : ℝ}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {w₁ w₂ : EuclideanSpace ℝ ι} (hε : ε₁ ≤ ε₂)
    (hw₁ : (shapeConstrainedSIP W X xData yData φ lam (relaxConstraint ε₁ g)).IsOptimal w₁)
    (hw₂ : (shapeConstrainedSIP W X xData yData φ lam (relaxConstraint ε₂ g)).IsOptimal w₂) :
    ridgeObj xData yData φ lam w₂ ≤ ridgeObj xData yData φ lam w₁ :=
  (shapeConstrainedSIP W X xData yData φ lam (relaxConstraint ε₂ g)).obj_le_of_isOptimal
    hw₂ (feasibleSet_relaxConstraint_mono hε hw₁.1)

/-- Vanishing-relaxation stability: as `εSeq k → 0` with `0 ≤ εSeq k`, relaxed optimal
solutions `wSeq k` converge to `wStar` and their objectives converge to `ridgeObj ... wStar`. -/
theorem tendsto_relaxConstraint_optimal {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {xData : Fin n → EuclideanSpace ℝ (Fin d)} {yData : Fin n → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {lam : ℝ}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_comp : IsCompact W) (hW_conv : Convex ℝ W) (hlam : 0 < lam)
    (hg_cont : ∀ i : I, ∀ x ∈ X, ContinuousOn (fun w ↦ g i w x) W)
    (hg_conv : ∀ i : I, ∀ x ∈ X, ConvexOn ℝ W (fun w ↦ g i w x))
    {wStar : EuclideanSpace ℝ ι}
    (hwStar : (shapeConstrainedSIP W X xData yData φ lam g).IsOptimal wStar)
    {εSeq : ℕ → ℝ} (hε_nn : ∀ k, 0 ≤ εSeq k) (hε_lim : Tendsto εSeq atTop (𝓝 0))
    {wSeq : ℕ → EuclideanSpace ℝ ι}
    (hwSeq : ∀ k,
      (shapeConstrainedSIP W X xData yData φ lam (relaxConstraint (εSeq k) g)).IsOptimal
        (wSeq k)) :
    Tendsto wSeq atTop (𝓝 wStar) ∧
      Tendsto (fun k ↦ ridgeObj xData yData φ lam (wSeq k)) atTop
        (𝓝 (ridgeObj xData yData φ lam wStar)) := by
  let P := shapeConstrainedSIP W X xData yData φ lam g
  have hwSeq_W : ∀ k, wSeq k ∈ W := fun k ↦ (mem_feasibleSet_relaxConstraint_iff.1 (hwSeq k).1).1
  obtain ⟨hwStar_W, hwStar_g⟩ := mem_feasibleSet_shapeConstrainedSIP_iff.1 hwStar.1
  have hsubseq_eq : ∀ (w₀ : EuclideanSpace ℝ ι) (ψ : ℕ → ℕ),
      w₀ ∈ W → StrictMono ψ → Tendsto (wSeq ∘ ψ) atTop (𝓝 w₀) → w₀ = wStar := by
    intro w₀ ψ hw₀W hψ hlim
    have hw₀_feas : w₀ ∈ P.feasibleSet := by
      rw [mem_feasibleSet_shapeConstrainedSIP_iff]
      refine ⟨hw₀W, fun i x hx ↦ ?_⟩
      have htend_W : Tendsto (wSeq ∘ ψ) atTop (𝓝[W] w₀) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun m ↦ hwSeq_W (ψ m)⟩
      have htend_g : Tendsto (fun m ↦ g i (wSeq (ψ m)) x) atTop (𝓝 (g i w₀ x)) :=
        (hg_cont i x hx w₀ hw₀W).tendsto.comp htend_W
      exact le_of_tendsto_of_tendsto htend_g (hε_lim.comp hψ.tendsto_atTop)
        (Eventually.of_forall fun m ↦
          (mem_feasibleSet_relaxConstraint_iff.1 (hwSeq (ψ m)).1).2 i x hx)
    have hw₀_le_wStar : ridgeObj xData yData φ lam w₀ ≤ ridgeObj xData yData φ lam wStar := by
      refine le_of_tendsto (((continuous_ridgeObj xData yData φ lam).tendsto w₀).comp hlim)
        (Eventually.of_forall fun m ↦ ?_)
      have hwStar_feas_m : wStar ∈
          (shapeConstrainedSIP W X xData yData φ lam
            (relaxConstraint (εSeq (ψ m)) g)).feasibleSet :=
        mem_feasibleSet_relaxConstraint_iff.2
          ⟨hwStar_W, fun i x hx ↦ (hwStar_g i x hx).trans (hε_nn (ψ m))⟩
      exact (shapeConstrainedSIP W X xData yData φ lam
        (relaxConstraint (εSeq (ψ m)) g)).obj_le_of_isOptimal (hwSeq (ψ m)) hwStar_feas_m
    have hw₀_opt : P.IsOptimal w₀ :=
      ⟨hw₀_feas, isMinOn_iff.2 fun y hy ↦ hw₀_le_wStar.trans (P.obj_le_of_isOptimal hwStar hy)⟩
    exact eq_of_isOptimalOn_shapeConstrainedSIP hW_conv hlam
      (by rintro ⟨i, x⟩ ⟨-, hx⟩; exact hg_conv i x hx) hw₀_opt hwStar
  have htend_w : Tendsto wSeq atTop (𝓝 wStar) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨r, hr_pos, hbad⟩ := hnot
    let ψ : ℕ → ℕ := fun m ↦ Nat.recOn m (Classical.choose (hbad 0))
      (fun _ prev ↦ Classical.choose (hbad (prev + 1)))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦ by
      have hge := (Classical.choose_spec (hbad (ψ m + 1))).1
      change ψ m < Classical.choose (hbad (ψ m + 1)); omega
    have hψ_dist : ∀ m, r ≤ dist (wSeq (ψ m)) wStar := fun m ↦ by
      cases m with
      | zero => exact (Classical.choose_spec (hbad 0)).2
      | succ m' => exact (Classical.choose_spec (hbad (ψ m' + 1))).2
    obtain ⟨w₀, hw₀W, θ, hθ, hlim⟩ := hW_comp.tendsto_subseq fun m ↦ hwSeq_W (ψ m)
    have hw₀_eq : w₀ = wStar := hsubseq_eq w₀ (ψ ∘ θ) hw₀W (hψ_mono.comp hθ) hlim
    subst hw₀_eq; rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim r hr_pos
    exact (not_lt_of_ge (hψ_dist (θ N))) (hN N le_rfl)
  exact ⟨htend_w, ((continuous_ridgeObj xData yData φ lam).tendsto wStar).comp htend_w⟩

end ConstraintRelaxation

/-! ### 4. ISI Methodology and Cross-Validated RMSE Evaluation -/

section ISIMethodologyAndCV

/-- Existence and uniqueness of the initial unconstrained ridge parameter `w₀ ∈ W`
(`I = PEmpty`). -/
theorem existsUnique_isOptimal_unconstrainedRidge {n d : ℕ} {ι : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) {lam : ℝ}
    (hW_comp : IsCompact W) (hW_conv : Convex ℝ W) (hW_ne : W.Nonempty) (hlam : 0 < lam) :
    ∃! w₀, (shapeConstrainedSIP W X xData yData φ lam
      (fun i : PEmpty ↦ PEmpty.elim i)).IsOptimal w₀ := by
  obtain ⟨w_init, hw_init⟩ := hW_ne
  exact existsUnique_isOptimal_shapeConstrainedSIP xData yData φ hW_comp hW_conv hlam
    (fun i ↦ PEmpty.elim i) (fun i ↦ PEmpty.elim i) ⟨w_init, hw_init, fun i ↦ PEmpty.elim i⟩

/-- Minimum Euclidean distance $\min_{1 \le k \le n} \mathrm{dist}(x, x^k)$ to dataset `xData`. -/
noncomputable def minDistToDataset {n d : ℕ} [NeZero n]
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ dist x (xData k))

theorem minDistToDataset_def {n d : ℕ} [NeZero n] (xData : Fin n → EuclideanSpace ℝ (Fin d)) :
    minDistToDataset xData =
      fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ dist x (xData k)) := rfl

@[simp, grind =]
theorem minDistToDataset_apply {n d : ℕ} [NeZero n] (xData : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    minDistToDataset xData x =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ dist x (xData k)) := rfl

theorem minDistToDataset_nonneg {n d : ℕ} [NeZero n] (xData : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ minDistToDataset xData x := by
  rw [minDistToDataset_apply, Finset.le_inf'_iff]; exact fun _ _ ↦ dist_nonneg

/-- `minDistToDataset xData x = 0` iff `x` coincides with one of the dataset points `xData k`. -/
theorem minDistToDataset_eq_zero_iff {n d : ℕ} [NeZero n]
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    minDistToDataset xData x = 0 ↔ ∃ k : Fin n, x = xData k := by
  constructor
  · intro hz
    obtain ⟨k, _, hk_eq⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin n ↦ dist x (xData j))
    rw [← minDistToDataset_apply, hz] at hk_eq
    exact ⟨k, dist_eq_zero.mp hk_eq.symm⟩
  · rintro ⟨k, rfl⟩
    refine le_antisymm ?_ (minDistToDataset_nonneg xData (xData k))
    exact (Finset.inf'_le (fun j : Fin n ↦ dist (xData k) (xData j))
      (Finset.mem_univ k)).trans_eq (dist_self _)

/-- Continuity of `minDistToDataset xData` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_minDistToDataset {n d : ℕ} [NeZero n]
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) : Continuous (minDistToDataset xData) := by
  rw [minDistToDataset_def]
  exact Continuous.finset_inf'_apply Finset.univ_nonempty
    fun _ _ ↦ continuous_id.dist continuous_const

/-- Existence of ISI inspection points `xLow, xHigh ∈ X` attaining minimum and maximum distance
to the dataset on a nonempty compact domain `X`. -/
theorem exists_high_and_low_fidelity_points {n d : ℕ} [NeZero n]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) :
    (∃ xLow ∈ X, IsMinOn (minDistToDataset xData) X xLow ∧
      ((∃ k : Fin n, xData k ∈ X) → minDistToDataset xData xLow = 0)) ∧
    (∃ xHigh ∈ X, IsMaxOn (minDistToDataset xData) X xHigh) := by
  have hcont : ContinuousOn (minDistToDataset xData) X :=
    (continuous_minDistToDataset xData).continuousOn
  obtain ⟨xLow, hxLowX, hxLow_min⟩ := hX_comp.exists_isMinOn hX_ne hcont
  obtain ⟨xHigh, hxHighX, hxHigh_max⟩ := hX_comp.exists_isMaxOn hX_ne hcont
  refine ⟨⟨xLow, hxLowX, hxLow_min, ?_⟩, ⟨xHigh, hxHighX, hxHigh_max⟩⟩
  rintro ⟨k, hkX⟩
  have hle : minDistToDataset xData xLow ≤ minDistToDataset xData (xData k) :=
    isMinOn_iff.1 hxLow_min (xData k) hkX
  have hk0 : minDistToDataset xData (xData k) = 0 :=
    (minDistToDataset_eq_zero_iff xData (xData k)).2 ⟨k, rfl⟩
  exact le_antisymm (hle.trans_eq hk0) (minDistToDataset_nonneg xData xLow)

/-- Monotonicity and strict-convexity equality characterization across ISI constraint refinement or
removal iterations `S₁ ⊆ S₂`. -/
theorem isi_ridgeObj_le_and_eq_iff {n d : ℕ} {ι I : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {xData : Fin n → EuclideanSpace ℝ (Fin d)} {yData : Fin n → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} {lam : ℝ}
    {g : I → EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {S₁ S₂ : Set (I × EuclideanSpace ℝ (Fin d))} (hS : S₁ ⊆ S₂)
    (hW_conv : Convex ℝ W) (hlam : 0 < lam)
    (hg_conv : ∀ p ∈ S₂, ConvexOn ℝ W (fun w ↦ g p.1 w p.2))
    {w₁ w₂ : EuclideanSpace ℝ ι}
    (hw₁ : (shapeConstrainedSIP W X xData yData φ lam g).IsOptimalOn S₁ w₁)
    (hw₂ : (shapeConstrainedSIP W X xData yData φ lam g).IsOptimalOn S₂ w₂) :
    (shapeConstrainedSIP W X xData yData φ lam g).feasibleOn S₂ ⊆
        (shapeConstrainedSIP W X xData yData φ lam g).feasibleOn S₁ ∧
      ridgeObj xData yData φ lam w₁ ≤ ridgeObj xData yData φ lam w₂ ∧
      (ridgeObj xData yData φ lam w₁ = ridgeObj xData yData φ lam w₂ ↔
        w₁ ∈ (shapeConstrainedSIP W X xData yData φ lam g).feasibleOn S₂) ∧
      (w₁ ∈ (shapeConstrainedSIP W X xData yData φ lam g).feasibleOn S₂ ↔ w₁ = w₂) := by
  let P := shapeConstrainedSIP W X xData yData φ lam g
  have hsub : P.feasibleOn S₂ ⊆ P.feasibleOn S₁ := P.feasibleOn_anti hS
  have hle : ridgeObj xData yData φ lam w₁ ≤ ridgeObj xData yData φ lam w₂ :=
    P.obj_le_of_isOptimalOn_of_subset hS hw₁ hw₂.1
  have hfeas_iff_eq : w₁ ∈ P.feasibleOn S₂ ↔ w₁ = w₂ :=
    ⟨fun hfeas₁ ↦ eq_of_isOptimalOn_shapeConstrainedSIP hW_conv hlam hg_conv
      (P.isOptimalOn_of_subset hS hw₁ hfeas₁) hw₂, fun heq ↦ heq ▸ hw₂.1⟩
  have hobj_eq_iff :
      ridgeObj xData yData φ lam w₁ = ridgeObj xData yData φ lam w₂ ↔ w₁ ∈ P.feasibleOn S₂ := by
    refine ⟨fun hobj_eq ↦ ?_, fun hfeas₁ ↦ by rw [hfeas_iff_eq.1 hfeas₁]⟩
    have hw₂_opt1 : P.IsOptimalOn S₁ w₂ :=
      ⟨hsub hw₂.1, isMinOn_iff.2 fun y hy ↦ by
        change ridgeObj xData yData φ lam w₂ ≤ ridgeObj xData yData φ lam y
        rw [← hobj_eq]; exact P.obj_le_of_isOptimalOn hw₁ hy⟩
    have heq : w₁ = w₂ := eq_of_isOptimalOn_shapeConstrainedSIP hW_conv hlam
      (fun p hp ↦ hg_conv p (hS hp)) hw₁ hw₂_opt1
    exact heq ▸ hw₂.1
  exact ⟨hsub, hle, hobj_eq_iff, hfeas_iff_eq⟩

/-- Test-fold root-mean-squared error (RMSE) on `testIdx : Finset (Fin n)`. -/
noncomputable def modelFoldRMSE {n d : ℕ} (testIdx : Finset (Fin n))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sampleRMSE testIdx (fun k ↦ f (xData k) - yData k)

theorem modelFoldRMSE_def {n d : ℕ} (testIdx : Finset (Fin n))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    modelFoldRMSE testIdx xData yData f = sampleRMSE testIdx (fun k ↦ f (xData k) - yData k) := rfl

@[simp, grind =]
theorem modelFoldRMSE_apply {n d : ℕ} (testIdx : Finset (Fin n))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    modelFoldRMSE testIdx xData yData f = sampleRMSE testIdx (fun k ↦ f (xData k) - yData k) := rfl

theorem modelFoldRMSE_nonneg {n d : ℕ} (testIdx : Finset (Fin n))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ modelFoldRMSE testIdx xData yData f :=
  sampleRMSE_nonneg _ _

theorem modelFoldRMSE_eq_zero_iff {n d : ℕ} {testIdx : Finset (Fin n)} (htest : testIdx.Nonempty)
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    modelFoldRMSE testIdx xData yData f = 0 ↔ ∀ k ∈ testIdx, f (xData k) = yData k := by
  rw [modelFoldRMSE_apply, sampleRMSE_zero_iff htest]; simp only [sub_eq_zero]

/-- Cross-validated mean test RMSE across `K` folds. -/
noncomputable def cvMeanRMSE {K n d : ℕ} (folds : Fin K → Finset (Fin n))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (models : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sampleMean (fun m : Fin K ↦ modelFoldRMSE (folds m) xData yData (models m))

theorem cvMeanRMSE_def {K n d : ℕ} (folds : Fin K → Finset (Fin n))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (models : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    cvMeanRMSE folds xData yData models =
      sampleMean (fun m : Fin K ↦ modelFoldRMSE (folds m) xData yData (models m)) := rfl

@[simp, grind =]
theorem cvMeanRMSE_apply {K n d : ℕ} (folds : Fin K → Finset (Fin n))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (models : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    cvMeanRMSE folds xData yData models =
      (∑ m : Fin K, modelFoldRMSE (folds m) xData yData (models m)) / (K : ℝ) := by
  simp [cvMeanRMSE_def, sampleMean_apply]

theorem cvMeanRMSE_nonneg {K n d : ℕ} (folds : Fin K → Finset (Fin n))
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (models : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ cvMeanRMSE folds xData yData models := by
  rw [cvMeanRMSE_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ modelFoldRMSE_nonneg _ _ _ _) (Nat.cast_nonneg K)

theorem cvMeanRMSE_eq_zero_iff {K n d : ℕ} [NeZero K]
    {folds : Fin K → Finset (Fin n)} (hfolds : ∀ m : Fin K, (folds m).Nonempty)
    (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ)
    (models : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    cvMeanRMSE folds xData yData models = 0 ↔
      ∀ m : Fin K, ∀ k ∈ folds m, models m (xData k) = yData k := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [cvMeanRMSE_apply, div_eq_zero_iff, or_iff_left hK,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ modelFoldRMSE_nonneg _ _ _ _]
  exact ⟨fun h m k hk ↦ (modelFoldRMSE_eq_zero_iff (hfolds m) xData yData (models m)).mp
      (h m (Finset.mem_univ m)) k hk,
    fun h m _ ↦ (modelFoldRMSE_eq_zero_iff (hfolds m) xData yData (models m)).mpr (h m)⟩

end ISIMethodologyAndCV

end Papers.arxiv_2409_17084
