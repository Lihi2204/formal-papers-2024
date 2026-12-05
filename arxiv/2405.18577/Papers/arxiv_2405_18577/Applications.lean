module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao
   Yang, "Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex
   Functions", arXiv:2405.18577, https://arxiv.org/abs/2405.18577. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.SupportVectorMachine.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2405_18577.MoreauBounds

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Applications (PU Learning, OPAUC with Fairness) and Joint Non-Vacuity Witnesses

Formalization of Section 4 (`Applications`, `SLDC_arxiv_v3.tex` L655--717) together with joint
non-vacuity witnesses on a nontrivial `Measure.infinitePi` Bernoulli--Rademacher probability space:

1. **Positive-Unlabeled (PU) Learning (`\label{prob:pu}`, L662--666)**:
   `puObj`, `puPhi`, `puPsi`, exact difference decomposition `puObj_eq_sub`, general weak-convexity
   theorem `isWeaklyConvex_pu_decomposition`, and linear hinge-loss convexity `convexOn_pu_hinge`.
2. **One-Way Partial AUC Maximization (`\label{prob:opauc}`, L691--695)**:
   `opaucObj`, `opaucPairwiseSqLoss`, `opaucPairwiseSqHingeLoss` on the `L²` product Hilbert space
   `WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))`, weak convexity `isWeaklyConvex_opauc`, and linear
   surrogate convexity `convexOn_opauc_linear`.
3. **Adversarial Fairness Regularized OPAUC (`\label{prob:opauc_fair}`, L700--716)**:
   - Explicit disproof `not_strongConcaveOn_opaucFairObjLiteral` of the literal `+ (λ₀ / 2) ‖wₐ‖²`
     term in Eq. `(5)` (L714), showing the literal objective fails `StrongConcaveOn Set.univ μ`
     for every `μ ≥ 0`, `λ₀ > 0`, and `α ≥ 0`.
   - Repaired WCSC objective `opaucFairObjRepaired` with `- (λ₀ / 2) ‖wₐ‖²`, proving
     `λ₀`-strong concavity in `wₐ` (`isStrongConcaveOn_opaucFairObjRepaired`) and weak convexity
     in `(w, s)` for bounded linear feature representations (`isWeaklyConvex_opaucFairObjRepaired`).
4. **Joint Non-Vacuity Witnesses**:
   Non-degenerate `DMaxAssumptions`, `DWCAssumptions`, and `WCSCAssumptions` witnesses on
   `Ω = ℕ → Bool` under `Measure.infinitePi` with non-convex smooth `Real.sin` objectives, strictly
   positive strong concavity, strictly positive coupling `L_yx`, nonzero stochastic variance, and
   all standing step-size hypotheses satisfied jointly.

## Main declarations

- `puObj`, `puPhi`, `puPsi`, `puObj_eq_sub`, `isWeaklyConvex_pu_decomposition`,
  `puLinearHingeLoss`, `convexOn_pu_hinge`
- `opaucObj`, `opaucPairwiseSqLoss`, `opaucPairwiseSqHingeLoss`, `isWeaklyConvex_opauc`,
  `convexOn_opauc_linear`
- `fairCrossEntropy`, `fairRegObj`, `opaucFairObjLiteral`, `opaucFairObjRepaired`,
  `not_strongConcaveOn_opaucFairObjLiteral`, `isStrongConcaveOn_opaucFairObjRepaired`,
  `isWeaklyConvex_opaucFairObjRepaired`
- `dmax_joint_nonvacuous`, `dwc_joint_nonvacuous`, `wcsc_joint_nonvacuous`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v3`):
- Section 4.1 (`\label{prob:pu}`, L662--666): `puObj`, `puPhi`, `puPsi`,
  `isWeaklyConvex_pu_decomposition`, `puLinearHingeLoss`, `convexOn_pu_hinge`.
- Section 4.2 (`\label{prob:opauc}`, L691--695): `opaucObj`, `opaucPairwiseSqLoss`,
  `opaucPairwiseSqHingeLoss`, `isWeaklyConvex_opauc`, `convexOn_opauc_linear`.
- Section 4.2 (`\label{prob:opauc_fair}`, L700--716): `fairCrossEntropy`, `fairRegObj`,
  `opaucFairObjLiteral`, `not_strongConcaveOn_opaucFairObjLiteral`, `opaucFairObjRepaired`,
  `isStrongConcaveOn_opaucFairObjRepaired`, `isWeaklyConvex_opaucFairObjRepaired`.

## Formalization Notes

Equation `\eqref{prob:opauc_fair}` (`SLDC_arxiv_v3.tex` L714) prints `+ (λ₀ / 2) ‖wₐ‖₂²` instead
of `- (λ₀ / 2) ‖wₐ‖₂²`; the literal formula is refuted in `not_strongConcaveOn_opaucFairObjLiteral`
and repaired in `opaucFairObjRepaired` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### Reusable Weak Convexity Combinators -/

section WeakConvexHelpers

private lemma convexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
      norm_add_le (a • x) (b • y)
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdiff : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
      ring
    have hprod : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith only [hid, hprod]
  linarith only [hsq, hdiff]

private lemma convexOn_smul_half_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (c / 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq := (convexOn_half_norm_sq (E := E)).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hsq ⊢
  have hm := mul_le_mul_of_nonneg_left hsq hc
  linarith only [hm]

private lemma isWeaklyConvex_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (c : ℝ) :
    NonsmoothOptimization.IsWeaklyConvex ρ (fun _ : E ↦ c) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq := (convexOn_half_norm_sq (E := E)).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hsq ⊢
  have hconst : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  have hm := mul_le_mul_of_nonneg_left hsq hρ
  linarith only [hm, hconst]

private lemma isWeaklyConvex_finset_sum {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) {ρ : ℝ} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, NonsmoothOptimization.IsWeaklyConvex ρ (f i)) :
    NonsmoothOptimization.IsWeaklyConvex ((s.card : ℝ) * ρ) (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty] using
      isWeaklyConvex_const (E := E) le_rfl 0
  | @insert a s ha ih =>
    have hf_a : NonsmoothOptimization.IsWeaklyConvex ρ (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : NonsmoothOptimization.IsWeaklyConvex ((s.card : ℝ) * ρ)
        (fun x ↦ ∑ i ∈ s, f i x) := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := (hf_a.isWeaklyConvexOn convex_univ).add (hf_s.isWeaklyConvexOn convex_univ)
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (s.card * ρ) ρ]
    refine (NonsmoothOptimization.isWeaklyConvex_iff.2 ?_)
    convert (NonsmoothOptimization.isWeaklyConvexOn_iff.1 hadd) using 1
    ext x
    simp [Finset.sum_insert ha]

private lemma isWeaklyConvex_smul_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c ρ : ℝ} (hc : 0 ≤ c) {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) :
    NonsmoothOptimization.IsWeaklyConvex (c * ρ) (fun x ↦ c * f x) := by
  have h := (hf.isWeaklyConvexOn convex_univ).smul hc
  exact NonsmoothOptimization.isWeaklyConvex_iff.2 (NonsmoothOptimization.isWeaklyConvexOn_iff.1 h)

private lemma isWeaklyConvex_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ₁ ρ₂ : ℝ} {f g : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ₁ f)
    (hg : NonsmoothOptimization.IsWeaklyConvex ρ₂ g) :
    NonsmoothOptimization.IsWeaklyConvex (ρ₁ + ρ₂) (fun x ↦ f x + g x) := by
  have h := (hf.isWeaklyConvexOn convex_univ).add (hg.isWeaklyConvexOn convex_univ)
  exact NonsmoothOptimization.isWeaklyConvex_iff.2 (NonsmoothOptimization.isWeaklyConvexOn_iff.1 h)

private lemma isWeaklyConvex_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ₁ f) :
    NonsmoothOptimization.IsWeaklyConvex ρ₂ f :=
  NonsmoothOptimization.isWeaklyConvex_iff.2
    (NonsmoothOptimization.isWeaklyConvexOn_iff.1
      ((hf.isWeaklyConvexOn convex_univ).mono hρ))

private lemma isWeaklyConvex_max_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) :
    NonsmoothOptimization.IsWeaklyConvex ρ (fun x ↦ max 0 (f x)) := by
  have h0 := isWeaklyConvex_const (E := E) hρ 0
  rw [NonsmoothOptimization.isWeaklyConvex_iff] at hf h0 ⊢
  have hsup := h0.sup hf
  convert hsup using 1
  ext x
  rw [Pi.sup_apply, ← max_add_add_right]

private lemma inv_nat_mul_nat_le_one (n : ℕ) : (n : ℝ)⁻¹ * (n : ℝ) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn)]

end WeakConvexHelpers

/-! ### Section 4.1: Positive-Unlabeled (PU) Learning (`prob:pu`) -/

section PULearning

/-- Positive-Unlabeled (PU) empirical risk objective (`\label{prob:pu}` in `SLDC_arxiv_v3.tex`,
L662--664):
`(πₚ / n₊) ∑_{i} [ℓ(w; x_i^+, +1) - ℓ(w; x_i^+, -1)] + (1 / n_u) ∑_{j} ℓ(w; x_j^u, -1)`. -/
@[expose] def puObj {W X : Type*} {nPos nUnlab : ℕ} (πₚ : ℝ)
    (xPos : Fin nPos → X) (xUnlab : Fin nUnlab → X) (ℓ : W → X → ℝ → ℝ) (w : W) : ℝ :=
  (πₚ / (nPos : ℝ)) * ∑ i : Fin nPos, (ℓ w (xPos i) 1 - ℓ w (xPos i) (-1)) +
    (nUnlab : ℝ)⁻¹ * ∑ j : Fin nUnlab, ℓ w (xUnlab j) (-1)

/-- Definitional unfolding of `puObj`. -/
theorem puObj_def {W X : Type*} {nPos nUnlab : ℕ} (πₚ : ℝ)
    (xPos : Fin nPos → X) (xUnlab : Fin nUnlab → X) (ℓ : W → X → ℝ → ℝ) (w : W) :
    puObj πₚ xPos xUnlab ℓ w =
      (πₚ / (nPos : ℝ)) * ∑ i : Fin nPos, (ℓ w (xPos i) 1 - ℓ w (xPos i) (-1)) +
        (nUnlab : ℝ)⁻¹ * ∑ j : Fin nUnlab, ℓ w (xUnlab j) (-1) := rfl

/-- Convex/weakly-convex positive component `Φ_PU(w)` in the DWC decomposition of `puObj`. -/
@[expose] def puPhi {W X : Type*} {nPos nUnlab : ℕ} (πₚ : ℝ)
    (xPos : Fin nPos → X) (xUnlab : Fin nUnlab → X) (ℓ : W → X → ℝ → ℝ) (w : W) : ℝ :=
  (πₚ / (nPos : ℝ)) * ∑ i : Fin nPos, ℓ w (xPos i) 1 +
    (nUnlab : ℝ)⁻¹ * ∑ j : Fin nUnlab, ℓ w (xUnlab j) (-1)

/-- Definitional unfolding of `puPhi`. -/
theorem puPhi_def {W X : Type*} {nPos nUnlab : ℕ} (πₚ : ℝ)
    (xPos : Fin nPos → X) (xUnlab : Fin nUnlab → X) (ℓ : W → X → ℝ → ℝ) (w : W) :
    puPhi πₚ xPos xUnlab ℓ w =
      (πₚ / (nPos : ℝ)) * ∑ i : Fin nPos, ℓ w (xPos i) 1 +
        (nUnlab : ℝ)⁻¹ * ∑ j : Fin nUnlab, ℓ w (xUnlab j) (-1) := rfl

/-- Subtrahend weakly-convex component `Ψ_PU(w)` in the DWC decomposition of `puObj`. -/
@[expose] def puPsi {W X : Type*} {nPos : ℕ} (πₚ : ℝ)
    (xPos : Fin nPos → X) (ℓ : W → X → ℝ → ℝ) (w : W) : ℝ :=
  (πₚ / (nPos : ℝ)) * ∑ i : Fin nPos, ℓ w (xPos i) (-1)

/-- Definitional unfolding of `puPsi`. -/
theorem puPsi_def {W X : Type*} {nPos : ℕ} (πₚ : ℝ)
    (xPos : Fin nPos → X) (ℓ : W → X → ℝ → ℝ) (w : W) :
    puPsi πₚ xPos ℓ w = (πₚ / (nPos : ℝ)) * ∑ i : Fin nPos, ℓ w (xPos i) (-1) := rfl

/-- Exact DWC algebraic identity `puObj = puPhi - puPsi`. -/
theorem puObj_eq_sub {W X : Type*} {nPos nUnlab : ℕ} (πₚ : ℝ)
    (xPos : Fin nPos → X) (xUnlab : Fin nUnlab → X) (ℓ : W → X → ℝ → ℝ) (w : W) :
    puObj πₚ xPos xUnlab ℓ w = puPhi πₚ xPos xUnlab ℓ w - puPsi πₚ xPos ℓ w := by
  rw [puObj_def, puPhi_def, puPsi_def, Finset.sum_sub_distrib, mul_sub]
  ring

/-- **DWC decomposition of PU learning** (`SLDC_arxiv_v3.tex` L665): if `ℓ(·; x, y)` is
`ρ`-weakly convex (`0 ≤ ρ`) and `0 ≤ πₚ`, then `puPhi` is `((πₚ + 1) * ρ)`-weakly convex and
`puPsi` is `(πₚ * ρ)`-weakly convex, so `puObj = puPhi - puPsi` is a DWC problem. -/
theorem isWeaklyConvex_pu_decomposition {W X : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {nPos nUnlab : ℕ} {πₚ ρ : ℝ} (hπ : 0 ≤ πₚ) (hρ : 0 ≤ ρ)
    (xPos : Fin nPos → X) (xUnlab : Fin nUnlab → X) {ℓ : W → X → ℝ → ℝ}
    (hℓ : ∀ x y, NonsmoothOptimization.IsWeaklyConvex ρ (fun w ↦ ℓ w x y)) :
    NonsmoothOptimization.IsWeaklyConvex ((πₚ + 1) * ρ) (puPhi πₚ xPos xUnlab ℓ) ∧
      NonsmoothOptimization.IsWeaklyConvex (πₚ * ρ) (puPsi πₚ xPos ℓ) := by
  have hsum_pos1 : NonsmoothOptimization.IsWeaklyConvex ((nPos : ℝ) * ρ)
      (fun w ↦ ∑ i : Fin nPos, ℓ w (xPos i) 1) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      isWeaklyConvex_finset_sum Finset.univ fun i _ ↦ hℓ (xPos i) 1
  have hsum_posNeg : NonsmoothOptimization.IsWeaklyConvex ((nPos : ℝ) * ρ)
      (fun w ↦ ∑ i : Fin nPos, ℓ w (xPos i) (-1)) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      isWeaklyConvex_finset_sum Finset.univ fun i _ ↦ hℓ (xPos i) (-1)
  have hsum_u : NonsmoothOptimization.IsWeaklyConvex ((nUnlab : ℝ) * ρ)
      (fun w ↦ ∑ j : Fin nUnlab, ℓ w (xUnlab j) (-1)) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      isWeaklyConvex_finset_sum Finset.univ fun j _ ↦ hℓ (xUnlab j) (-1)
  have hpos_coeff : (πₚ / (nPos : ℝ)) * ((nPos : ℝ) * ρ) ≤ πₚ * ρ := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_nat_mul_nat_le_one nPos) hρ) hπ
    linarith only [h1,
      show (πₚ / (nPos : ℝ)) * ((nPos : ℝ) * ρ) =
        πₚ * ((nPos : ℝ)⁻¹ * (nPos : ℝ) * ρ) by ring]
  have hu_coeff : (nUnlab : ℝ)⁻¹ * ((nUnlab : ℝ) * ρ) ≤ ρ := by
    rw [← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (inv_nat_mul_nat_le_one nUnlab) hρ
  have h1 := isWeaklyConvex_mono hpos_coeff
    (isWeaklyConvex_smul_nonneg (div_nonneg hπ (Nat.cast_nonneg nPos)) hsum_pos1)
  have h2 := isWeaklyConvex_mono hu_coeff
    (isWeaklyConvex_smul_nonneg (inv_nonneg.2 (Nat.cast_nonneg nUnlab)) hsum_u)
  have h3 := isWeaklyConvex_mono hpos_coeff
    (isWeaklyConvex_smul_nonneg (div_nonneg hπ (Nat.cast_nonneg nPos)) hsum_posNeg)
  refine ⟨?_, ?_⟩
  · have hsum12 := isWeaklyConvex_add h1 h2
    rw [show πₚ * ρ + ρ = (πₚ + 1) * ρ by ring] at hsum12
    rwa [show puPhi πₚ xPos xUnlab ℓ =
        fun w ↦ (πₚ / (nPos : ℝ)) * ∑ i : Fin nPos, ℓ w (xPos i) 1 +
          (nUnlab : ℝ)⁻¹ * ∑ j : Fin nUnlab, ℓ w (xUnlab j) (-1) from
        funext (puPhi_def πₚ xPos xUnlab ℓ)]
  · rwa [show puPsi πₚ xPos ℓ =
        fun w ↦ (πₚ / (nPos : ℝ)) * ∑ i : Fin nPos, ℓ w (xPos i) (-1) from
        funext (puPsi_def πₚ xPos ℓ)]

/-- Linear-model hinge loss `ℓ(w; x, y) = hingeLoss (y * ⟪w, x⟫)` used in Section 4.1 (`L665`). -/
@[expose] def puLinearHingeLoss {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w x : W) (y : ℝ) : ℝ :=
  Optimization.hingeLoss (y * ⟪w, x⟫)

/-- Definitional unfolding of `puLinearHingeLoss`. -/
theorem puLinearHingeLoss_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w x : W) (y : ℝ) :
    puLinearHingeLoss w x y = Optimization.hingeLoss (y * ⟪w, x⟫) := rfl

/-- `puLinearHingeLoss · x y` is convex on `W` (via `Optimization.convexOn_hingeLoss`). -/
theorem convexOn_puLinearHingeLoss {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (x : W) (y : ℝ) : ConvexOn ℝ Set.univ (fun w ↦ puLinearHingeLoss w x y) := by
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ y * ⟪w, x⟫
      map_add' := fun u v ↦ by rw [inner_add_left, mul_add]
      map_smul' := fun c u ↦ by
        simp only [real_inner_smul_left, smul_eq_mul, RingHom.id_apply]
        ring }
  have heq : (fun w ↦ puLinearHingeLoss w x y) = (Optimization.hingeLoss ∘ ⇑L) := by
    ext w; rfl
  rw [heq]
  simpa only [Set.preimage_univ] using Optimization.convexOn_hingeLoss.comp_linearMap L

/-- For linear models with hinge loss (`SLDC_arxiv_v3.tex` L665), both `puPhi` and `puPsi` are
globally convex (`0`-weakly convex). -/
theorem convexOn_pu_hinge {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {nPos nUnlab : ℕ} {πₚ : ℝ} (hπ : 0 ≤ πₚ)
    (xPos : Fin nPos → W) (xUnlab : Fin nUnlab → W) :
    ConvexOn ℝ Set.univ (puPhi πₚ xPos xUnlab puLinearHingeLoss) ∧
      ConvexOn ℝ Set.univ (puPsi πₚ xPos puLinearHingeLoss) := by
  have h := isWeaklyConvex_pu_decomposition (W := W) hπ le_rfl xPos xUnlab
    fun x y ↦ (convexOn_puLinearHingeLoss x y).isWeaklyConvexOn le_rfl
  rw [mul_zero, mul_zero, NonsmoothOptimization.isWeaklyConvex_iff,
    NonsmoothOptimization.isWeaklyConvex_iff] at h
  simpa only [zero_div, zero_mul, add_zero] using h

end PULearning

/-! ### Section 4.2: One-Way Partial AUC Maximization (`prob:opauc`, `prob:opauc_fair`) -/

section OPAUC

/-- One-Way Partial AUC (OPAUC) objective (`\label{prob:opauc}` in `SLDC_arxiv_v3.tex`, L691--693):
`(1 / n₊) ∑_{i} (sᵢ + (1 / (ρ n₋)) ∑_{j} (L(w; xᵢ^+, xⱼ^-) - sᵢ)₊)` over the `L²` product
Hilbert space `WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))`. -/
@[expose] def opaucObj {W X : Type*}
    {nPos nNeg : ℕ} (xPos : Fin nPos → X) (xNeg : Fin nNeg → X) (ρ : ℝ)
    (L : W → X → X → ℝ) (ws : WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))) : ℝ :=
  (nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
    (ws.snd i + (ρ * (nNeg : ℝ))⁻¹ * ∑ j : Fin nNeg, max 0 (L ws.fst (xPos i) (xNeg j) - ws.snd i))

/-- Definitional unfolding of `opaucObj`. -/
theorem opaucObj_def {W X : Type*}
    {nPos nNeg : ℕ} (xPos : Fin nPos → X) (xNeg : Fin nNeg → X) (ρ : ℝ)
    (L : W → X → X → ℝ) (ws : WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))) :
    opaucObj xPos xNeg ρ L ws =
      (nPos : ℝ)⁻¹ * ∑ i : Fin nPos, (ws.snd i +
        (ρ * (nNeg : ℝ))⁻¹ * ∑ j : Fin nNeg, max 0 (L ws.fst (xPos i) (xNeg j) - ws.snd i)) := rfl

/-- Pairwise quadratic loss `ℓ(t) = (c - t)²` written literally in `SLDC_arxiv_v3.tex` L694. -/
@[expose] def opaucPairwiseSqLoss {W X : Type*} (h : W → X → ℝ) (c : ℝ) (w : W) (x₁ x₂ : X) : ℝ :=
  (c - (h w x₁ - h w x₂)) ^ 2

/-- Definitional unfolding of `opaucPairwiseSqLoss`. -/
theorem opaucPairwiseSqLoss_def {W X : Type*} (h : W → X → ℝ) (c : ℝ) (w : W) (x₁ x₂ : X) :
    opaucPairwiseSqLoss h c w x₁ x₂ = (c - (h w x₁ - h w x₂)) ^ 2 := rfl

/-- Pairwise squared hinge loss `(max 0 (c - (h(w, x₁) - h(w, x₂))))²` (`SLDC_arxiv_v3.tex`
L694). -/
@[expose] def opaucPairwiseSqHingeLoss {W X : Type*} (h : W → X → ℝ) (c : ℝ)
    (w : W) (x₁ x₂ : X) : ℝ :=
  (max 0 (c - (h w x₁ - h w x₂))) ^ 2

/-- Definitional unfolding of `opaucPairwiseSqHingeLoss`. -/
theorem opaucPairwiseSqHingeLoss_def {W X : Type*} (h : W → X → ℝ) (c : ℝ)
    (w : W) (x₁ x₂ : X) :
    opaucPairwiseSqHingeLoss h c w x₁ x₂ = (max 0 (c - (h w x₁ - h w x₂))) ^ 2 := rfl

private lemma isWeaklyConvex_lift_fst {W S : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {δ : ℝ} (hδ : 0 ≤ δ) {f : W → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex δ f) :
    NonsmoothOptimization.IsWeaklyConvex δ (fun ws : WithLp 2 (W × S) ↦ f ws.fst) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff] at hf ⊢
  have hf_lift : ConvexOn ℝ Set.univ
      (fun ws : WithLp 2 (W × S) ↦ f ws.fst + (δ / 2) * ‖ws.fst‖ ^ 2) :=
    hf.comp_linearMap (WithLp.fstL 2 ℝ W S).toLinearMap
  have hs_lift : ConvexOn ℝ Set.univ
      (fun ws : WithLp 2 (W × S) ↦ (δ / 2) * ‖ws.snd‖ ^ 2) :=
    (convexOn_smul_half_norm_sq hδ).comp_linearMap (WithLp.sndL 2 ℝ W S).toLinearMap
  have hsum := hf_lift.add hs_lift
  convert hsum using 1
  ext ws
  have hnorm := WithLp.prod_norm_sq_eq_of_L2 ws
  change _ = (f ws.fst + (δ / 2) * ‖ws.fst‖ ^ 2) + (δ / 2) * ‖ws.snd‖ ^ 2
  rw [hnorm]
  ring

/-- **Weak convexity of OPAUC (`\label{prob:opauc}`, L691--695)**: if `0 < ρ`, `0 ≤ δ`, and
`w ↦ L w (xPos i) (xNeg j)` is `δ`-weakly convex for every pair `(i, j)`, then `opaucObj` is
`(δ / ρ)`-weakly convex on `WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))`. -/
theorem isWeaklyConvex_opauc {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {nPos nNeg : ℕ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (xPos : Fin nPos → X) (xNeg : Fin nNeg → X) {L : W → X → X → ℝ}
    (hL : ∀ i j, NonsmoothOptimization.IsWeaklyConvex δ (fun w ↦ L w (xPos i) (xNeg j))) :
    NonsmoothOptimization.IsWeaklyConvex (δ / ρ) (opaucObj xPos xNeg ρ L) := by
  let S := EuclideanSpace ℝ (Fin nPos)
  have hs_i : ∀ i : Fin nPos,
      NonsmoothOptimization.IsWeaklyConvex 0 (fun ws : WithLp 2 (W × S) ↦ ws.snd i) :=
    fun i ↦ by
      rw [NonsmoothOptimization.isWeaklyConvex_iff]
      refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
      simp only [zero_div, zero_mul, add_zero, smul_eq_mul]
      exact le_rfl
  have h_neg_s_i : ∀ i : Fin nPos,
      NonsmoothOptimization.IsWeaklyConvex 0 (fun ws : WithLp 2 (W × S) ↦ -(ws.snd i)) :=
    fun i ↦ by
      rw [NonsmoothOptimization.isWeaklyConvex_iff]
      refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
      simp only [zero_div, zero_mul, add_zero, smul_eq_mul]
      exact le_of_eq (show -(a • u.snd + b • v.snd).ofLp i =
        a * -(u.snd.ofLp i) + b * -(v.snd.ofLp i) by
          change -(a * u.snd.ofLp i + b * v.snd.ofLp i) = _; ring)
  have h_inner_term : ∀ i j, NonsmoothOptimization.IsWeaklyConvex δ
      (fun ws : WithLp 2 (W × S) ↦ max 0 (L ws.fst (xPos i) (xNeg j) - ws.snd i)) :=
    fun i j ↦ by
      have h1 : NonsmoothOptimization.IsWeaklyConvex δ
          (fun ws : WithLp 2 (W × S) ↦ L ws.fst (xPos i) (xNeg j)) :=
        isWeaklyConvex_lift_fst hδ (hL i j)
      have h12 := isWeaklyConvex_add h1 (h_neg_s_i i)
      rw [add_zero] at h12
      simpa only [sub_eq_add_neg] using isWeaklyConvex_max_zero hδ h12
  have h_outer_term : ∀ i, NonsmoothOptimization.IsWeaklyConvex (δ / ρ)
      (fun ws : WithLp 2 (W × S) ↦ ws.snd i + (ρ * (nNeg : ℝ))⁻¹ *
        ∑ j : Fin nNeg, max 0 (L ws.fst (xPos i) (xNeg j) - ws.snd i)) := fun i ↦ by
    have hsum : NonsmoothOptimization.IsWeaklyConvex ((nNeg : ℝ) * δ)
        (fun ws : WithLp 2 (W × S) ↦
          ∑ j : Fin nNeg, max 0 (L ws.fst (xPos i) (xNeg j) - ws.snd i)) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        isWeaklyConvex_finset_sum Finset.univ fun j _ ↦ h_inner_term i j
    have hscaled : NonsmoothOptimization.IsWeaklyConvex ((ρ * (nNeg : ℝ))⁻¹ * ((nNeg : ℝ) * δ))
        (fun ws : WithLp 2 (W × S) ↦ (ρ * (nNeg : ℝ))⁻¹ *
          ∑ j : Fin nNeg, max 0 (L ws.fst (xPos i) (xNeg j) - ws.snd i)) :=
      isWeaklyConvex_smul_nonneg (inv_nonneg.2 (mul_nonneg hρ.le (Nat.cast_nonneg nNeg))) hsum
    have hcoeff : (ρ * (nNeg : ℝ))⁻¹ * ((nNeg : ℝ) * δ) ≤ δ / ρ := by
      have hbd := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (inv_nat_mul_nat_le_one nNeg) hδ) (inv_nonneg.2 hρ.le)
      linarith only [hbd,
        show (ρ * (nNeg : ℝ))⁻¹ * ((nNeg : ℝ) * δ) =
          ρ⁻¹ * ((nNeg : ℝ)⁻¹ * (nNeg : ℝ) * δ) by rw [mul_inv]; ring,
        show δ / ρ = ρ⁻¹ * (1 * δ) by ring]
    simpa only [zero_add] using isWeaklyConvex_add (hs_i i) (isWeaklyConvex_mono hcoeff hscaled)
  have hsum_pos : NonsmoothOptimization.IsWeaklyConvex ((nPos : ℝ) * (δ / ρ))
      (fun ws : WithLp 2 (W × S) ↦ ∑ i : Fin nPos, (ws.snd i + (ρ * (nNeg : ℝ))⁻¹ *
        ∑ j : Fin nNeg, max 0 (L ws.fst (xPos i) (xNeg j) - ws.snd i))) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      isWeaklyConvex_finset_sum Finset.univ fun i _ ↦ h_outer_term i
  have hcoeff_pos : (nPos : ℝ)⁻¹ * ((nPos : ℝ) * (δ / ρ)) ≤ δ / ρ := by
    rw [← mul_assoc]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (inv_nat_mul_nat_le_one nPos) (div_nonneg hδ hρ.le)
  exact isWeaklyConvex_mono hcoeff_pos
    (isWeaklyConvex_smul_nonneg (inv_nonneg.2 (Nat.cast_nonneg nPos)) hsum_pos)

/-- For linear scores `h w x = ⟪w, feat x⟫`, both `opaucPairwiseSqLoss` and
`opaucPairwiseSqHingeLoss` yield convex (`0`-weakly convex) `opaucObj`. -/
theorem convexOn_opauc_linear {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {nPos nNeg : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (feat : X → W) (c : ℝ)
    (xPos : Fin nPos → X) (xNeg : Fin nNeg → X) :
    ConvexOn ℝ Set.univ (opaucObj xPos xNeg ρ (opaucPairwiseSqLoss (fun w x ↦ ⟪w, feat x⟫) c)) ∧
      ConvexOn ℝ Set.univ
        (opaucObj xPos xNeg ρ (opaucPairwiseSqHingeLoss (fun w x ↦ ⟪w, feat x⟫) c)) := by
  have hlin : ∀ (i : Fin nPos) (j : Fin nNeg),
      ∃ L0 : W →ₗ[ℝ] ℝ, ∀ w, L0 w = ⟪w, feat (xPos i)⟫ - ⟪w, feat (xNeg j)⟫ := fun i j ↦
    ⟨{ toFun := fun w ↦ ⟪w, feat (xPos i)⟫ - ⟪w, feat (xNeg j)⟫
       map_add' := fun u v ↦ by rw [inner_add_left, inner_add_left]; ring
       map_smul' := fun r u ↦ by
         simp only [real_inner_smul_left, smul_eq_mul, RingHom.id_apply]
         ring },
      fun _ ↦ rfl⟩
  have hsq : ∀ i j, NonsmoothOptimization.IsWeaklyConvex 0
      (fun w ↦ opaucPairwiseSqLoss (fun w x ↦ ⟪w, feat x⟫) c w (xPos i) (xNeg j)) :=
    fun i j ↦ by
      obtain ⟨L0, hL0⟩ := hlin i j
      have hc : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (c - t) ^ 2) := by
        refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hid : c - (a * t₁ + b * t₂) = a * (c - t₁) + b * (c - t₂) := by
          conv_lhs => rw [← mul_one c, ← hab]
          ring
        have hsq : a * (c - t₁) ^ 2 + b * (c - t₂) ^ 2 - (a * (c - t₁) + b * (c - t₂)) ^ 2 =
            a * b * ((c - t₁) - (c - t₂)) ^ 2 := by
          conv_lhs => rw [← mul_one (a * _), ← mul_one (b * _), ← hab]
          ring
        have hprod : 0 ≤ a * b * ((c - t₁) - (c - t₂)) ^ 2 :=
          mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
        rw [hid]
        linarith only [hsq, hprod]
      have heq : (fun w ↦ opaucPairwiseSqLoss (fun w x ↦ ⟪w, feat x⟫) c w (xPos i) (xNeg j) +
          (0 / 2) * ‖w‖ ^ 2) = ((fun t : ℝ ↦ (c - t) ^ 2) ∘ ⇑L0) := by
        ext w
        simp only [opaucPairwiseSqLoss_def, Function.comp_apply, hL0, zero_div, zero_mul, add_zero]
      rw [NonsmoothOptimization.isWeaklyConvex_iff, heq]
      simpa only [Set.preimage_univ] using hc.comp_linearMap L0
  have hsqh : ∀ i j, NonsmoothOptimization.IsWeaklyConvex 0
      (fun w ↦ opaucPairwiseSqHingeLoss (fun w x ↦ ⟪w, feat x⟫) c w (xPos i) (xNeg j)) :=
    fun i j ↦ by
      obtain ⟨L0, hL0⟩ := hlin i j
      have hc : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (max 0 (c - t)) ^ 2) := by
        refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hlin_c : 0 ≤ a * max 0 (c - t₁) + b * max 0 (c - t₂) :=
          add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
        have h1 : max 0 (c - (a * t₁ + b * t₂)) ≤ a * max 0 (c - t₁) + b * max 0 (c - t₂) := by
          refine max_le hlin_c ?_
          have hid : c - (a * t₁ + b * t₂) = a * (c - t₁) + b * (c - t₂) := by
            conv_lhs => rw [← mul_one c, ← hab]
            ring
          rw [hid]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        have h2 := pow_le_pow_left₀ (le_max_left 0 _) h1 2
        have hconv_sq : (a * max 0 (c - t₁) + b * max 0 (c - t₂)) ^ 2 ≤
            a * (max 0 (c - t₁)) ^ 2 + b * (max 0 (c - t₂)) ^ 2 := by
          have hid : a * (max 0 (c - t₁)) ^ 2 + b * (max 0 (c - t₂)) ^ 2 -
              (a * max 0 (c - t₁) + b * max 0 (c - t₂)) ^ 2 =
              a * b * (max 0 (c - t₁) - max 0 (c - t₂)) ^ 2 := by
            conv_lhs => rw [← mul_one (a * _), ← mul_one (b * _), ← hab]
            ring
          have hprod : 0 ≤ a * b * (max 0 (c - t₁) - max 0 (c - t₂)) ^ 2 :=
            mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
          linarith only [hid, hprod]
        exact h2.trans hconv_sq
      have heq : (fun w ↦ opaucPairwiseSqHingeLoss (fun w x ↦ ⟪w, feat x⟫) c w (xPos i) (xNeg j) +
          (0 / 2) * ‖w‖ ^ 2) = ((fun t : ℝ ↦ (max 0 (c - t)) ^ 2) ∘ ⇑L0) := by
        ext w
        simp only [opaucPairwiseSqHingeLoss_def, Function.comp_apply, hL0, zero_div, zero_mul,
          add_zero]
      rw [NonsmoothOptimization.isWeaklyConvex_iff, heq]
      simpa only [Set.preimage_univ] using hc.comp_linearMap L0
  have hw1 := isWeaklyConvex_opauc hρ le_rfl xPos xNeg hsq
  have hw2 := isWeaklyConvex_opauc hρ le_rfl xPos xNeg hsqh
  rw [zero_div, NonsmoothOptimization.isWeaklyConvex_iff] at hw1 hw2
  simp only [zero_div, zero_mul, add_zero] at hw1 hw2
  exact ⟨hw1, hw2⟩

/-- Pointwise cross-entropy adversarial fairness integrand in `F_fair(w, wₐ)`
(`SLDC_arxiv_v3.tex` L700):
`I(a = 1) log σ(⟪wₐ, enc x⟫) + I(a = -1) log (1 - σ(⟪wₐ, enc x⟫))`. -/
@[expose] def fairCrossEntropy {X W_a : Type*} [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a]
    (enc : X → W_a) (w_a : W_a) (x : X) (a : ℝ) : ℝ :=
  (if a = 1 then Real.log (Real.sigmoid ⟪w_a, enc x⟫) else 0) +
    (if a = -1 then Real.log (1 - Real.sigmoid ⟪w_a, enc x⟫) else 0)

/-- Definitional unfolding of `fairCrossEntropy`. -/
theorem fairCrossEntropy_def {X W_a : Type*} [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a]
    (enc : X → W_a) (w_a : W_a) (x : X) (a : ℝ) :
    fairCrossEntropy enc w_a x a =
      (if a = 1 then Real.log (Real.sigmoid ⟪w_a, enc x⟫) else 0) +
        (if a = -1 then Real.log (1 - Real.sigmoid ⟪w_a, enc x⟫) else 0) := rfl

/-- Expected fairness regularization objective `F_fair(w, wₐ) = E_{(x, a) ~ Dₐ}[fairCrossEntropy]`
(`SLDC_arxiv_v3.tex` L700). -/
@[expose] def fairRegObj {W X W_a : Type*} [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a]
    [MeasurableSpace X] (Da : Measure (X × ℝ)) (enc : W → X → W_a) (w : W) (w_a : W_a) : ℝ :=
  ∫ p : X × ℝ, fairCrossEntropy (enc w) w_a p.1 p.2 ∂Da

/-- Definitional unfolding of `fairRegObj`. -/
theorem fairRegObj_def {W X W_a : Type*} [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a]
    [MeasurableSpace X] (Da : Measure (X × ℝ)) (enc : W → X → W_a) (w : W) (w_a : W_a) :
    fairRegObj Da enc w w_a = ∫ p : X × ℝ, fairCrossEntropy (enc w) w_a p.1 p.2 ∂Da := rfl

/-- Literal OPAUC-fairness min-max objective from `SLDC_arxiv_v3.tex` L714 with the printed `+
(λ₀ / 2) * ‖wₐ‖²` sign. -/
@[expose] def opaucFairObjLiteral {W X W_a : Type*}
    [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a] [MeasurableSpace X]
    {nPos nNeg : ℕ} (xPos : Fin nPos → X) (xNeg : Fin nNeg → X) (ρ : ℝ)
    (L : W → X → X → ℝ) (Da : Measure (X × ℝ)) (enc : W → X → W_a) (α lam0 : ℝ)
    (ws : WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))) (w_a : W_a) : ℝ :=
  opaucObj xPos xNeg ρ L ws + α * fairRegObj Da enc ws.fst w_a + (lam0 / 2) * ‖w_a‖ ^ 2

/-- Definitional unfolding of `opaucFairObjLiteral`. -/
theorem opaucFairObjLiteral_def {W X W_a : Type*}
    [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a] [MeasurableSpace X]
    {nPos nNeg : ℕ} (xPos : Fin nPos → X) (xNeg : Fin nNeg → X) (ρ : ℝ)
    (L : W → X → X → ℝ) (Da : Measure (X × ℝ)) (enc : W → X → W_a) (α lam0 : ℝ)
    (ws : WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))) (w_a : W_a) :
    opaucFairObjLiteral xPos xNeg ρ L Da enc α lam0 ws w_a =
      opaucObj xPos xNeg ρ L ws + α * fairRegObj Da enc ws.fst w_a +
        (lam0 / 2) * ‖w_a‖ ^ 2 := rfl

/-- Repaired WCSC min-max objective for `\label{prob:opauc_fair}` with the concave penalty
`- (λ₀ / 2) * ‖wₐ‖²`. -/
@[expose] def opaucFairObjRepaired {W X W_a : Type*}
    [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a] [MeasurableSpace X]
    {nPos nNeg : ℕ} (xPos : Fin nPos → X) (xNeg : Fin nNeg → X) (ρ : ℝ)
    (L : W → X → X → ℝ) (Da : Measure (X × ℝ)) (enc : W → X → W_a) (α lam0 : ℝ)
    (ws : WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))) (w_a : W_a) : ℝ :=
  opaucObj xPos xNeg ρ L ws + α * fairRegObj Da enc ws.fst w_a - (lam0 / 2) * ‖w_a‖ ^ 2

/-- Definitional unfolding of `opaucFairObjRepaired`. -/
theorem opaucFairObjRepaired_def {W X W_a : Type*}
    [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a] [MeasurableSpace X]
    {nPos nNeg : ℕ} (xPos : Fin nPos → X) (xNeg : Fin nNeg → X) (ρ : ℝ)
    (L : W → X → X → ℝ) (Da : Measure (X × ℝ)) (enc : W → X → W_a) (α lam0 : ℝ)
    (ws : WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))) (w_a : W_a) :
    opaucFairObjRepaired xPos xNeg ρ L Da enc α lam0 ws w_a =
      opaucObj xPos xNeg ρ L ws + α * fairRegObj Da enc ws.fst w_a -
        (lam0 / 2) * ‖w_a‖ ^ 2 := rfl

/-- **Refutation of the literal sign in Eq. `\eqref{prob:opauc_fair}` (`SLDC_arxiv_v3.tex` L714)**:
for any nontrivial inner product space `W_a`, any `λ₀ > 0`, `α ≥ 0`, `μ ≥ 0`, and point-mass data
measure `Measure.dirac (x₀, 1)` with identity fairness head, the literal objective
`opaucFairObjLiteral` is **not** `μ`-strongly concave (not even concave) in `wₐ` on `Set.univ`. -/
theorem not_strongConcaveOn_opaucFairObjLiteral {W W_a : Type*}
    [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a] [Nontrivial W_a]
    [MeasurableSpace W_a] [MeasurableSingletonClass W_a]
    {nPos nNeg : ℕ} (xPos : Fin nPos → W_a) (xNeg : Fin nNeg → W_a) (ρ : ℝ)
    (L : W → W_a → W_a → ℝ) (x₀ : W_a)
    {α lam0 μ : ℝ} (hα : 0 ≤ α) (hlam0 : 0 < lam0) (hμ : 0 ≤ μ)
    (ws : WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))) :
    ¬ StrongConcaveOn Set.univ μ
      (fun w_a ↦ opaucFairObjLiteral xPos xNeg ρ L (Measure.dirac (x₀, (1 : ℝ)))
        (fun _ x ↦ x) α lam0 ws w_a) := by
  intro hsc
  obtain ⟨u, hu⟩ := exists_ne (0 : W_a)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  let e₀ : W_a := ‖u‖⁻¹ • u
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  let e : W_a := if 0 ≤ ⟪e₀, x₀⟫ then e₀ else -e₀
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    split_ifs <;> simp [he₀_norm]
  have he_inner : 0 ≤ ⟪e, x₀⟫ := by
    dsimp only [e]
    split_ifs with h
    · exact h
    · rw [inner_neg_left]
      linarith only [h]
  let t : ℝ := 1 + Real.sqrt (2 * (α * Real.log 2 + 1) / lam0)
  have ht_pos : 0 < t := add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  have ht_sq : 2 * (α * Real.log 2 + 1) / lam0 < t ^ 2 := by
    have h1 : Real.sqrt (2 * (α * Real.log 2 + 1) / lam0) < t := lt_one_add _
    have h2 : 2 * (α * Real.log 2 + 1) / lam0 ≤
        (Real.sqrt (2 * (α * Real.log 2 + 1) / lam0)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
    exact h2.trans_lt (pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero)
  have hlog_bd : ∀ c : ℝ, 0 ≤ c → -Real.log 2 ≤ Real.log (Real.sigmoid c) ∧
      Real.log (Real.sigmoid c) ≤ 0 := fun c hc ↦ by
    have hsig_lb : (1 / 2 : ℝ) ≤ Real.sigmoid c := by
      simpa only [Real.sigmoid_zero, one_div] using Real.sigmoid_monotone hc
    have hsig_ub : Real.sigmoid c ≤ 1 := Real.sigmoid_le_one c
    refine ⟨?_, Real.log_nonpos (Real.sigmoid_nonneg c) hsig_ub⟩
    calc -Real.log 2 = Real.log (2⁻¹) := by rw [Real.log_inv]
      _ ≤ Real.log (Real.sigmoid c) := Real.log_le_log (by norm_num) (by simpa using hsig_lb)
  have hfair_eval : ∀ w_a : W_a,
      fairRegObj (Measure.dirac (x₀, (1 : ℝ))) (fun _ x ↦ x) ws.fst w_a =
        Real.log (Real.sigmoid ⟪w_a, x₀⟫) := fun w_a ↦ by
    rw [fairRegObj_def, integral_dirac, fairCrossEntropy_def]
    norm_num
  have hineq := hsc.2 (mem_univ (t • e)) (mem_univ ((3 * t) • e))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (t • e) + (1 / 2 : ℝ) • ((3 * t) • e) = (2 * t) • e := by module
  rw [hmid] at hineq
  simp only [opaucFairObjLiteral_def, hfair_eval, smul_eq_mul, real_inner_smul_left,
    norm_smul, Real.norm_of_nonneg ht_pos.le,
    Real.norm_of_nonneg (show 0 ≤ 3 * t by positivity),
    Real.norm_of_nonneg (show 0 ≤ 2 * t by positivity), he_norm, mul_one] at hineq
  obtain ⟨hlb1, _⟩ := hlog_bd (t * ⟪e, x₀⟫) (mul_nonneg ht_pos.le he_inner)
  obtain ⟨hlb3, _⟩ := hlog_bd (3 * t * ⟪e, x₀⟫) (mul_nonneg (by positivity) he_inner)
  obtain ⟨_, hub2⟩ := hlog_bd (2 * t * ⟪e, x₀⟫) (mul_nonneg (by positivity) he_inner)
  have hmu_nn : 0 ≤ (1 / 2 : ℝ) * (1 / 2) * (μ / 2 * ‖t • e - (3 * t) • e‖ ^ 2) := by
    positivity
  have hdiff_sig : -(α * Real.log 2) ≤
      1 / 2 * (α * Real.log (Real.sigmoid (t * ⟪e, x₀⟫))) +
        1 / 2 * (α * Real.log (Real.sigmoid (3 * t * ⟪e, x₀⟫))) -
        α * Real.log (Real.sigmoid (2 * t * ⟪e, x₀⟫)) := by
    linarith only [mul_le_mul_of_nonneg_left hlb1 hα, mul_le_mul_of_nonneg_left hlb3 hα,
      mul_le_mul_of_nonneg_left hub2 hα]
  have hquad : α * Real.log 2 + 1 < (lam0 / 2) * t ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left ht_sq hlam0
    have heq : lam0 * (2 * (α * Real.log 2 + 1) / lam0) = 2 * (α * Real.log 2 + 1) := by
      field_simp [hlam0.ne']
    linarith only [hmul, heq]
  linarith only [hineq, hmu_nn, hdiff_sig, hquad]

private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Real.log (1 + Real.exp u))
      (Real.sigmoid t) t := fun t ↦ by
    have hpos : 0 < ((fun _ : ℝ ↦ (1 : ℝ)) + Real.exp) t := by
      dsimp only [Pi.add_apply]
      positivity
    have hd := ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_exp t)).log hpos.ne'
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ rfl)).congr_deriv ?_
    dsimp only [Pi.add_apply]
    rw [Real.sigmoid_def, Real.exp_neg]
    have hexp : 0 < Real.exp t := Real.exp_pos t
    field_simp [hexp.ne']
    ring
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := fun t ↦
    (hderiv t).differentiableAt
  have hmono : Monotone (deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t))) := by
    have heq : deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t)) = Real.sigmoid := funext fun t ↦
      (hderiv t).deriv
    rw [heq]
    exact Real.sigmoid_monotone
  exact hmono.convexOn_univ_of_deriv hdiff

private lemma convexOn_neg_fairCrossEntropy {X W_a : Type*}
    [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a] (enc : X → W_a) (x : X) (a : ℝ) :
    ConvexOn ℝ Set.univ (fun w_a ↦ -fairCrossEntropy enc w_a x a) := by
  have hlog_sig : ∀ t : ℝ, Real.log (Real.sigmoid t) = -Real.log (1 + Real.exp (-t)) := fun t ↦ by
    rw [Real.sigmoid_def, Real.log_inv]
  have hlog_one_sub : ∀ t : ℝ,
      Real.log (1 - Real.sigmoid t) = -Real.log (1 + Real.exp t) := fun t ↦ by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, Real.log_inv]
  let L_pos : W_a →ₗ[ℝ] ℝ :=
    { toFun := fun w_a ↦ -⟪w_a, enc x⟫
      map_add' := fun u v ↦ by rw [inner_add_left, neg_add]
      map_smul' := fun c u ↦ by
        simp only [real_inner_smul_left, smul_eq_mul, RingHom.id_apply]
        ring }
  let L_neg : W_a →ₗ[ℝ] ℝ :=
    { toFun := fun w_a ↦ ⟪w_a, enc x⟫
      map_add' := fun u v ↦ inner_add_left u v (enc x)
      map_smul' := fun c u ↦ by simp only [real_inner_smul_left, smul_eq_mul, RingHom.id_apply] }
  have hc1 : ConvexOn ℝ Set.univ (fun w_a : W_a ↦
      if a = 1 then Real.log (1 + Real.exp (-⟪w_a, enc x⟫)) else 0) := by
    split_ifs
    · have heq : (fun w_a : W_a ↦ Real.log (1 + Real.exp (-⟪w_a, enc x⟫))) =
          ((fun t : ℝ ↦ Real.log (1 + Real.exp t)) ∘ ⇑L_pos) := by
        ext w_a; rfl
      rw [heq]
      simpa only [Set.preimage_univ] using convexOn_log_one_add_exp.comp_linearMap L_pos
    · exact convexOn_const 0 convex_univ
  have hc2 : ConvexOn ℝ Set.univ (fun w_a : W_a ↦
      if a = -1 then Real.log (1 + Real.exp ⟪w_a, enc x⟫) else 0) := by
    split_ifs
    · have heq : (fun w_a : W_a ↦ Real.log (1 + Real.exp ⟪w_a, enc x⟫)) =
          ((fun t : ℝ ↦ Real.log (1 + Real.exp t)) ∘ ⇑L_neg) := by
        ext w_a; rfl
      rw [heq]
      simpa only [Set.preimage_univ] using convexOn_log_one_add_exp.comp_linearMap L_neg
    · exact convexOn_const 0 convex_univ
  have hsum := hc1.add hc2
  convert hsum using 1
  ext w_a
  rw [Pi.add_apply, fairCrossEntropy_def]
  simp only [hlog_sig, hlog_one_sub]
  split_ifs <;> ring

private lemma concaveOn_fairRegObj {W X W_a : Type*}
    [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a] [MeasurableSpace X]
    {Da : Measure (X × ℝ)} (enc : W → X → W_a) (w : W)
    (h_int : ∀ w_a : W_a, Integrable (fun p : X × ℝ ↦ fairCrossEntropy (enc w) w_a p.1 p.2) Da) :
    ConcaveOn ℝ Set.univ (fun w_a ↦ fairRegObj Da enc w w_a) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, fairRegObj_def]
  have hpt : ∀ p : X × ℝ,
      a * fairCrossEntropy (enc w) u p.1 p.2 + b * fairCrossEntropy (enc w) v p.1 p.2 ≤
        fairCrossEntropy (enc w) (a • u + b • v) p.1 p.2 := fun p ↦ by
    have hconv := (convexOn_neg_fairCrossEntropy (enc w) p.1 p.2).2
      (mem_univ u) (mem_univ v) ha hb hab
    simp only [smul_eq_mul] at hconv
    linarith only [hconv]
  have h1 : Integrable (fun p : X × ℝ ↦ a * fairCrossEntropy (enc w) u p.1 p.2) Da :=
    (h_int u).const_mul a
  have h2 : Integrable (fun p : X × ℝ ↦ b * fairCrossEntropy (enc w) v p.1 p.2) Da :=
    (h_int v).const_mul b
  have hmono := integral_mono (h1.add h2) (h_int (a • u + b • v)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- **Repaired strong concavity of `\label{prob:opauc_fair}`**: replacing `+ (λ₀ / 2) ‖wₐ‖²` with
`- (λ₀ / 2) ‖wₐ‖²` makes `opaucFairObjRepaired` globally `λ₀`-strongly concave in `wₐ` on any
convex set `Y` whenever `0 ≤ α`, `0 ≤ λ₀`, and `fairCrossEntropy` is `Da`-integrable. -/
theorem isStrongConcaveOn_opaucFairObjRepaired {W X W_a : Type*}
    [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a] [MeasurableSpace X]
    {nPos nNeg : ℕ} (xPos : Fin nPos → X) (xNeg : Fin nNeg → X) (ρ : ℝ)
    (L : W → X → X → ℝ) (Da : Measure (X × ℝ)) (enc : W → X → W_a)
    {α lam0 : ℝ} (hα : 0 ≤ α) {Y : Set W_a} (hY : Convex ℝ Y)
    (ws : WithLp 2 (W × EuclideanSpace ℝ (Fin nPos)))
    (h_int : ∀ w_a : W_a,
      Integrable (fun p : X × ℝ ↦ fairCrossEntropy (enc ws.fst) w_a p.1 p.2) Da) :
    StrongConcaveOn Y lam0 (fun w_a ↦ opaucFairObjRepaired xPos xNeg ρ L Da enc α lam0 ws w_a) := by
  have hconc_u := concaveOn_fairRegObj enc ws.fst h_int
  have hconc_Y : ConcaveOn ℝ Y (fun w_a ↦ fairRegObj Da enc ws.fst w_a) :=
    ⟨hY, fun u _ v _ a b ha hb hab ↦ hconc_u.2 (mem_univ u) (mem_univ v) ha hb hab⟩
  have hconcave_fair : ConcaveOn ℝ Y
      (fun w_a ↦ opaucObj xPos xNeg ρ L ws + α * fairRegObj Da enc ws.fst w_a) :=
    (concaveOn_const (opaucObj xPos xNeg ρ L ws) hY).add (ConcaveOn.smul hα hconc_Y)
  rw [strongConcaveOn_iff_convex]
  convert hconcave_fair using 1
  ext w_a
  rw [opaucFairObjRepaired_def]
  ring

private lemma isWeaklyConvex_fairCrossEntropy_linear {W X W_a : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a] [CompleteSpace W_a]
    (L_enc : X → W →L[ℝ] W_a) {B : ℝ} (hB : ∀ x, ‖L_enc x‖ ≤ B)
    {w_a : W_a} {R : ℝ} (hw_a : ‖w_a‖ ≤ R) (x : X) (a : ℝ) :
    NonsmoothOptimization.IsWeaklyConvex ((B * R) ^ 2 / 4)
      (fun w ↦ fairCrossEntropy (fun x' ↦ L_enc x' w) w_a x a) := by
  have h_adj : ∀ w : W, ⟪w_a, L_enc x w⟫ = ⟪(L_enc x).adjoint w_a, w⟫ := fun w ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
  have h_adj_norm : ‖(L_enc x).adjoint w_a‖ ≤ B * R := by
    calc ‖(L_enc x).adjoint w_a‖ ≤ ‖(L_enc x).adjoint‖ * ‖w_a‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖L_enc x‖ * ‖w_a‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ B * R := mul_le_mul (hB x) hw_a (norm_nonneg _) (le_trans (norm_nonneg _) (hB x))
  have h_lg : ∀ b : ℝ, b = 1 ∨ b = -1 →
      Optimization.IsLipschitzGrad ((B * R) ^ 2 / 4)
        (Optimization.logisticLoss ((L_enc x).adjoint w_a) b) := fun b hb ↦ by
    have h := Optimization.isLipschitzGrad_logisticLoss ((L_enc x).adjoint w_a) b
    have hcoeff : (b * ‖(L_enc x).adjoint w_a‖) ^ 2 / 4 ≤ (B * R) ^ 2 / 4 := by
      have hb2 : b ^ 2 = 1 := by rcases hb with rfl | rfl <;> norm_num
      rw [mul_pow, hb2, one_mul]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) h_adj_norm 2) (by norm_num)
    exact h.mono hcoeff
  have h_wc_neg_sig : NonsmoothOptimization.IsWeaklyConvex ((B * R) ^ 2 / 4)
      (fun w ↦ Real.log (Real.sigmoid ⟪w_a, L_enc x w⟫)) := by
    have h1 := h_lg 1 (Or.inl rfl)
    have heq : (fun w ↦ Real.log (Real.sigmoid ⟪w_a, L_enc x w⟫)) =
        fun w ↦ -Optimization.logisticLoss ((L_enc x).adjoint w_a) 1 w := funext fun w ↦ by
      rw [Optimization.logisticLoss_def, Real.sigmoid_def, Real.log_inv, h_adj, neg_one_mul]
    rw [heq]
    exact (NonsmoothOptimization.isWeaklyConcave_of_lipschitz_grad
      (fun w ↦ h1.differentiable.differentiableAt.hasGradientAt)
      h1.norm_gradient_sub_le).neg
  have h_wc_neg_one_sub : NonsmoothOptimization.IsWeaklyConvex ((B * R) ^ 2 / 4)
      (fun w ↦ Real.log (1 - Real.sigmoid ⟪w_a, L_enc x w⟫)) := by
    have h1 := h_lg (-1) (Or.inr rfl)
    have heq : (fun w ↦ Real.log (1 - Real.sigmoid ⟪w_a, L_enc x w⟫)) =
        fun w ↦ -Optimization.logisticLoss ((L_enc x).adjoint w_a) (-1) w := funext fun w ↦ by
      rw [Optimization.logisticLoss_def, ← Real.sigmoid_neg, Real.sigmoid_def,
        Real.log_inv, h_adj]
      ring_nf
    rw [heq]
    exact (NonsmoothOptimization.isWeaklyConcave_of_lipschitz_grad
      (fun w ↦ h1.differentiable.differentiableAt.hasGradientAt)
      h1.norm_gradient_sub_le).neg
  have hnn : 0 ≤ (B * R) ^ 2 / 4 := by positivity
  by_cases ha1 : a = 1
  · have h1_ne : (1 : ℝ) ≠ -1 := by norm_num
    simpa only [fairCrossEntropy_def, ha1, ↓reduceIte, h1_ne, add_zero] using h_wc_neg_sig
  · by_cases ha_neg1 : a = -1
    · have hneg1_ne : (-1 : ℝ) ≠ 1 := by norm_num
      simpa only [fairCrossEntropy_def, ha_neg1, ↓reduceIte, hneg1_ne, zero_add] using
        h_wc_neg_one_sub
    · simpa only [fairCrossEntropy_def, ha1, ↓reduceIte, ha_neg1, add_zero] using
        isWeaklyConvex_const hnn 0

private lemma integral_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (p : ι → α) (f : α → ℝ) :
    Integrable f (∑ k ∈ s, Measure.dirac (p k)) ∧
      ∫ z, f z ∂(∑ k ∈ s, Measure.dirac (p k)) = ∑ k ∈ s, f (p k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨(integrable_dirac eNorm_lt_top).add_measure ih.1, ?_⟩
    rw [integral_add_measure (integrable_dirac eNorm_lt_top) ih.1, integral_dirac, ih.2]

/-- **Weak convexity of `opaucFairObjRepaired` in `(w, s)`** for a bounded linear representation
map `L_enc : X → W →L[ℝ] W_a`, `‖L_enc x‖ ≤ B`, empirical probability measure
`Da = nA⁻¹ • ∑ k, dirac (xA k, aA k)` (`1 ≤ nA`), and `wₐ ∈ Y ⊆ closedBall 0 R`. -/
theorem isWeaklyConvex_opaucFairObjRepaired {W X W_a : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup W_a] [InnerProductSpace ℝ W_a] [CompleteSpace W_a]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {nPos nNeg nA : ℕ} (hnA : 1 ≤ nA) {ρ δ α B R : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (xPos : Fin nPos → X) (xNeg : Fin nNeg → X) {L : W → X → X → ℝ}
    (hL : ∀ i j, NonsmoothOptimization.IsWeaklyConvex δ (fun w ↦ L w (xPos i) (xNeg j)))
    (L_enc : X → W →L[ℝ] W_a) (hB : ∀ x, ‖L_enc x‖ ≤ B)
    (xA : Fin nA → X) (aA : Fin nA → ℝ) (lam0 : ℝ) {w_a : W_a} (hw_a : ‖w_a‖ ≤ R) :
    let Da : Measure (X × ℝ) := ((nA : ℝ≥0∞)⁻¹) • ∑ k : Fin nA, Measure.dirac (xA k, aA k)
    NonsmoothOptimization.IsWeaklyConvex (δ / ρ + α * ((B * R) ^ 2 / 4))
      (fun ws : WithLp 2 (W × EuclideanSpace ℝ (Fin nPos)) ↦
        opaucFairObjRepaired xPos xNeg ρ L Da (fun w x ↦ L_enc x w) α lam0 ws w_a) := by
  intro Da
  have hopauc := isWeaklyConvex_opauc hρ hδ xPos xNeg hL
  have hfair_eval : ∀ w : W, fairRegObj Da (fun w' x' ↦ L_enc x' w') w w_a =
      (nA : ℝ)⁻¹ * ∑ k : Fin nA,
        fairCrossEntropy (fun x' ↦ L_enc x' w) w_a (xA k) (aA k) :=
    fun w ↦ by
      rw [fairRegObj_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        (integral_finset_sum_dirac Finset.univ (fun k ↦ (xA k, aA k)) _).2, smul_eq_mul]
  have hfair_sum := isWeaklyConvex_finset_sum Finset.univ
    fun k _ ↦ isWeaklyConvex_fairCrossEntropy_linear L_enc hB hw_a (xA k) (aA k)
  have hfair_w : NonsmoothOptimization.IsWeaklyConvex ((B * R) ^ 2 / 4)
      (fun w : W ↦ fairRegObj Da (fun w' x' ↦ L_enc x' w') w w_a) := by
    have heq : (fun w : W ↦ fairRegObj Da (fun w' x' ↦ L_enc x' w') w w_a) =
        fun w ↦ (nA : ℝ)⁻¹ * ∑ k : Fin nA,
          fairCrossEntropy (fun x' ↦ L_enc x' w) w_a (xA k) (aA k) := funext hfair_eval
    rw [heq]
    have hscaled := isWeaklyConvex_smul_nonneg (inv_nonneg.2 (Nat.cast_nonneg nA)) hfair_sum
    have hnA' : (nA : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa only [Finset.card_univ, Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ hnA', one_mul]
      using hscaled
  have hfair_ws := isWeaklyConvex_smul_nonneg hα
    (isWeaklyConvex_lift_fst (S := EuclideanSpace ℝ (Fin nPos))
      (by positivity : 0 ≤ (B * R) ^ 2 / 4) hfair_w)
  have hconst : NonsmoothOptimization.IsWeaklyConvex 0
      (fun _ : WithLp 2 (W × EuclideanSpace ℝ (Fin nPos)) ↦ -((lam0 / 2) * ‖w_a‖ ^ 2)) :=
    isWeaklyConvex_const le_rfl _
  have htot := isWeaklyConvex_add (isWeaklyConvex_add hopauc hfair_ws) hconst
  simpa only [add_zero, opaucFairObjRepaired_def, sub_eq_add_neg] using htot

end OPAUC

/-! ### Joint Non-Vacuity Witnesses on `Measure.infinitePi` -/

section NonVacuity

private lemma hasGradientAt_real_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasGradientAt f f' x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [InnerProductSpace.toDual_apply_apply]

private lemma hasGradientAt_mem_frechetSubgradSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E}
    (h : HasGradientAt f g x) : g ∈ frechetSubgradSet f x := by
  rw [mem_frechetSubgradSet_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.mem_nhds_iff.1 ((hasGradientAt_iff_isLittleO.1 h).bound hε)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hsub := hbound (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)
  change ‖f y - f x - ⟪g, y - x⟫‖ ≤ ε * ‖y - x‖ at hsub
  rw [Real.norm_eq_abs, abs_le] at hsub
  linarith only [hsub.1]

/-- Fair Bernoulli measure on `Bool` (`(1 / 2) δ_{true} + (1 / 2) δ_{false}`). -/
private def rademacherBoolMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)

private lemma isProbabilityMeasure_rademacherBool : IsProbabilityMeasure rademacherBoolMeasure := by
  constructor
  rw [rademacherBoolMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ true), Measure.dirac_apply_of_mem (mem_univ false),
    smul_eq_mul, mul_one, one_div, ENNReal.inv_two_add_inv_two]

private lemma integrable_rademacherBool (f : Bool → ℝ) : Integrable f rademacherBoolMeasure := by
  rw [rademacherBoolMeasure]
  exact ((integrable_dirac (a := true) eNorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac (a := false) eNorm_lt_top).smul_measure (by simp))

private lemma integral_rademacherBool (f : Bool → ℝ) :
    ∫ b, f b ∂rademacherBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [rademacherBoolMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]

private lemma dmaxPhi_bdd_witness {Hₓ Hᵧ : Type*} {ϕ : Hₓ → Hᵧ → ℝ} {Y : Set Hᵧ}
    {a b : ℝ} (hne : Y.Nonempty) (hbd : ∀ x, ∀ y ∈ Y, a ≤ ϕ x y ∧ ϕ x y ≤ b) (x : Hₓ) :
    a ≤ dmaxPhi ϕ Y x ∧ dmaxPhi ϕ Y x ≤ b := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hne_im : ((ϕ x) '' Y).Nonempty := ⟨ϕ x y₀, y₀, hy₀, rfl⟩
  have hbd_im : BddAbove ((ϕ x) '' Y) := ⟨b, fun _ ⟨_, hy, heq⟩ ↦ heq ▸ (hbd x _ hy).2⟩
  refine ⟨le_csSup_of_le hbd_im ⟨y₀, hy₀, rfl⟩ (hbd x y₀ hy₀).1, ?_⟩
  exact csSup_le hne_im fun _ ⟨_, hy, heq⟩ ↦ heq ▸ (hbd x _ hy).2

private lemma moreauEnvelope_ge_of_bdd {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ≥0} (hγ : 0 < γ) {Φ : E → ℝ} {a : ℝ}
    (hΦ : ∀ z, a ≤ Φ z) (x : E) :
    a ≤ TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ x := by
  have h1 : (a : EReal) ≤ TauCeti.moreauYosida (fun z ↦ (Φ z : EReal)) γ x := by
    refine TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [hΦ y, show 0 ≤ dist x y ^ 2 / (2 * (γ : ℝ)) by positivity]
  have hnt : TauCeti.moreauYosida (fun z ↦ (Φ z : EReal)) γ x ≠ ⊤ :=
    TauCeti.moreauYosida_ne_top_of_isProper (TauCeti.isProper_coe _) hγ x
  have hnb : TauCeti.moreauYosida (fun z ↦ (Φ z : EReal)) γ x ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe a) h1)
  rw [TauCeti.moreauEnvelope_def, ← EReal.coe_le_coe_iff, EReal.coe_toReal hnt hnb]
  exact h1

private lemma moreauApprox_ge_sub_of_bdd {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ≥0} (hγ : 0 < γ) {Φ Ψ : E → ℝ} {a c b : ℝ}
    (hΦ : ∀ z, a ≤ Φ z) (hΨ_lb : ∀ z, c ≤ Ψ z) (hΨ_ub : ∀ z, Ψ z ≤ b) (x : E) :
    a - b ≤ moreauApprox γ Φ Ψ x := by
  have hΦ_env := moreauEnvelope_ge_of_bdd hγ hΦ x
  have hΨ_lb_my : (c : EReal) ≤ TauCeti.moreauYosida (fun z ↦ (Ψ z : EReal)) γ x := by
    refine TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [hΨ_lb y, show 0 ≤ dist x y ^ 2 / (2 * (γ : ℝ)) by positivity]
  have hΨ_ub_my : TauCeti.moreauYosida (fun z ↦ (Ψ z : EReal)) γ x ≤ (b : EReal) := by
    have hle := TauCeti.moreauYosida_le (fun z ↦ (Ψ z : EReal)) γ (x := x) (y := x)
      (edist_ne_top _ _)
    simp only [edist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.zero_div, EReal.coe_ennreal_zero, add_zero] at hle
    exact hle.trans (EReal.coe_le_coe_iff.2 (hΨ_ub x))
  have hΨ_nt : TauCeti.moreauYosida (fun z ↦ (Ψ z : EReal)) γ x ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top b) hΨ_ub_my
  have hΨ_nb : TauCeti.moreauYosida (fun z ↦ (Ψ z : EReal)) γ x ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe c) hΨ_lb_my)
  have hΨ_env : TauCeti.moreauEnvelope (fun z ↦ (Ψ z : EReal)) γ x ≤ b := by
    rw [TauCeti.moreauEnvelope_def, ← EReal.coe_le_coe_iff, EReal.coe_toReal hΨ_nt hΨ_nb]
    exact hΨ_ub_my
  rw [moreauApprox_def]
  linarith only [hΦ_env, hΨ_env]

private lemma strongConcaveOn_Icc_quadratic {a c μ : ℝ} :
    StrongConcaveOn (Set.Icc (-1 : ℝ) 1) μ (fun y : ℝ ↦ a + c * y - (μ / 2) * y ^ 2) := by
  rw [strongConcaveOn_iff_convex]
  have heq : (fun y : ℝ ↦ (a + c * y - (μ / 2) * y ^ 2) + (μ / 2) * ‖y‖ ^ 2) =
      fun y : ℝ ↦ a + c * y := funext fun y ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  refine ⟨convex_Icc (-1) 1, fun u _ v _ s t _ _ hst ↦ ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq (by
    calc s * (a + c * u) + t * (a + c * v)
        = (s + t) * a + c * (s * u + t * v) := by ring
      _ = a + c * (s * u + t * v) := by rw [hst, one_mul])

private lemma abs_sin_sub_sin_le (x₁ x₂ : ℝ) : |Real.sin x₁ - Real.sin x₂| ≤ |x₁ - x₂| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.sin)
    (fun x _ ↦ (Real.hasDerivAt_sin x).differentiableAt)
    (fun x _ ↦ by
      rw [(Real.hasDerivAt_sin x).deriv, Real.norm_eq_abs]
      exact Real.abs_cos_le_one x)
    convex_univ (mem_univ x₂) (mem_univ x₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma abs_cos_sub_cos_le (x₁ x₂ : ℝ) : |Real.cos x₁ - Real.cos x₂| ≤ |x₁ - x₂| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.cos)
    (fun x _ ↦ (Real.hasDerivAt_cos x).differentiableAt)
    (fun x _ ↦ by
      rw [(Real.hasDerivAt_cos x).deriv, Real.norm_eq_abs, abs_neg]
      exact Real.abs_sin_le_one x)
    convex_univ (mem_univ x₂) (mem_univ x₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private def radBool : Bool → ℝ := fun b ↦ if b then 1 else -1

private lemma abs_radBool (b : Bool) : |radBool b| = 1 := by
  cases b <;> simp [radBool]

private lemma rademacherBool_mean (c : ℝ) :
    ∫ b, (c + radBool b) ∂rademacherBoolMeasure = c := by
  rw [integral_rademacherBool]
  simp only [radBool, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma rademacherBool_sq_le {f : Bool → ℝ} {M : ℝ}
    (hf : ∀ b, |f b| ≤ M) :
    ∫ b, ‖f b‖ ^ 2 ∂rademacherBoolMeasure ≤ M ^ 2 := by
  rw [integral_rademacherBool]
  have h1 : ‖f true‖ ^ 2 ≤ M ^ 2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf true) 2
  have h2 : ‖f false‖ ^ 2 ≤ M ^ 2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf false) 2
  linarith only [h1, h2]

private lemma rademacherBool_var_one (c : ℝ) :
    0 < ∫ η, ‖c + radBool η - ∫ ζ, (c + radBool ζ) ∂rademacherBoolMeasure‖ ^ 2
        ∂rademacherBoolMeasure := by
  rw [rademacherBool_mean, integral_rademacherBool]
  simp only [radBool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel_left, Real.norm_eq_abs]
  norm_num

private noncomputable def sinPhi (x y : ℝ) : ℝ :=
  Real.sin x + Real.sin x * y - (1 / 2 : ℝ) * y ^ 2

private noncomputable def sinGradPhiY (x y : ℝ) : ℝ := Real.sin x - y

private noncomputable def sinGPhiX (x y : ℝ) (b : Bool) : ℝ := (1 + y) * Real.cos x + radBool b

private noncomputable def sinGPhiY (x y : ℝ) (b : Bool) : ℝ := sinGradPhiY x y + radBool b

private lemma sinPhi_branch_props :
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, NonsmoothOptimization.IsWeaklyConvex 2 (fun x ↦ sinPhi x y)) ∧
      (∀ x, StrongConcaveOn (Set.Icc (-1 : ℝ) 1) 1 (sinPhi x)) ∧
      (∀ x, ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasGradientAt (sinPhi x) (sinGradPhiY x y) y) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x₁ x₂, ‖sinGradPhiY x₁ y - sinGradPhiY x₂ y‖ ≤ 1 * ‖x₁ - x₂‖) ∧
      Measurable (fun p : (ℝ × ℝ) × Bool ↦ sinGPhiX p.1.1 p.1.2 p.2) ∧
      Measurable (fun p : (ℝ × ℝ) × Bool ↦ sinGPhiY p.1.1 p.1.2 p.2) ∧
      (∀ x, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        (∫ η, sinGPhiX x y η ∂rademacherBoolMeasure) ∈
          frechetSubgradSet (fun u ↦ sinPhi u y) x) ∧
      (∀ x, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        ∫ η, sinGPhiY x y η ∂rademacherBoolMeasure = sinGradPhiY x y) ∧
      (∀ x, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        ∫ η, ‖sinGPhiX x y η‖ ^ 2 ∂rademacherBoolMeasure ≤ (3 : ℝ) ^ 2) ∧
      (∀ x, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        ∫ η, ‖sinGPhiY x y η‖ ^ 2 ∂rademacherBoolMeasure ≤ (3 : ℝ) ^ 2) ∧
      (∀ x, ∀ y ∈ Set.Icc (-1 : ℝ) 1, -3 ≤ sinPhi x y ∧ sinPhi x y ≤ 3) := by
  have hx_grad : ∀ x y, HasGradientAt (fun u ↦ sinPhi u y) ((1 + y) * Real.cos x) x :=
    fun x y ↦ by
      have hd := ((Real.hasDerivAt_sin x).add
        ((Real.hasDerivAt_sin x).mul_const y)).sub_const ((1 / 2 : ℝ) * y ^ 2)
      have hd' : HasDerivAt (fun u ↦ sinPhi u y) ((1 + y) * Real.cos x) x :=
        (hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          dsimp [sinPhi])).congr_deriv (by ring)
      exact hasGradientAt_real_of_hasDerivAt hd'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    refine NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad (fun x ↦ hx_grad x y)
      fun x₁ x₂ ↦ ?_
    have hy_abs : |1 + y| ≤ 2 := abs_le.2 ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]
    have hmul := mul_le_mul hy_abs (abs_cos_sub_cos_le x₁ x₂) (abs_nonneg _) (by norm_num)
    linarith only [hmul, abs_nonneg (x₁ - x₂)]
  · intro x
    change StrongConcaveOn (Set.Icc (-1 : ℝ) 1) 1 (fun y ↦ sinPhi x y)
    simpa only [sinPhi] using strongConcaveOn_Icc_quadratic (a := Real.sin x) (c := Real.sin x)
      (μ := 1)
  · intro x y _
    have hd := ((hasDerivAt_const y (Real.sin x)).add
      ((hasDerivAt_id y).const_mul (Real.sin x))).sub
      (((hasDerivAt_id y).pow 2).const_mul (1 / 2 : ℝ))
    have hd' : HasDerivAt (sinPhi x) (sinGradPhiY x y) y :=
      (hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
        dsimp [sinPhi])).congr_deriv (by simp [sinGradPhiY])
    exact hasGradientAt_real_of_hasDerivAt hd'
  · intro y _ x₁ x₂
    simp only [sinGradPhiY, Real.norm_eq_abs, one_mul]
    simpa only [sub_sub_sub_cancel_right] using abs_sin_sub_sin_le x₁ x₂
  · exact ((measurable_const.add (measurable_snd.comp measurable_fst)).mul
      (Real.continuous_cos.measurable.comp (measurable_fst.comp measurable_fst))).add
      ((Measurable.of_discrete (f := radBool)).comp measurable_snd)
  · exact (((Real.continuous_sin.measurable.comp (measurable_fst.comp measurable_fst)).sub
      (measurable_snd.comp measurable_fst))).add
      ((Measurable.of_discrete (f := radBool)).comp measurable_snd)
  · intro x y _
    change (∫ η, ((1 + y) * Real.cos x + radBool η) ∂rademacherBoolMeasure) ∈ _
    rw [rademacherBool_mean]
    exact hasGradientAt_mem_frechetSubgradSet (hx_grad x y)
  · intro x y _
    exact rademacherBool_mean (sinGradPhiY x y)
  · intro x y hy
    refine rademacherBool_sq_le (M := 3) fun b ↦ ?_
    have hy_abs : |1 + y| ≤ 2 := abs_le.2 ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
    have hcos : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    calc |(1 + y) * Real.cos x + radBool b|
        ≤ |(1 + y) * Real.cos x| + |radBool b| := abs_add_le _ _
      _ = |1 + y| * |Real.cos x| + 1 := by rw [abs_mul, abs_radBool]
      _ ≤ 2 * 1 + 1 := by gcongr
      _ = 3 := by norm_num
  · intro x y hy
    refine rademacherBool_sq_le (M := 3) fun b ↦ ?_
    have hy_abs : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
    have hsin : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    calc |Real.sin x - y + radBool b|
        ≤ |Real.sin x - y| + |radBool b| := abs_add_le _ _
      _ ≤ |Real.sin x| + |y| + 1 := by
          rw [abs_radBool]; linarith only [abs_sub (Real.sin x) y]
      _ ≤ 1 + 1 + 1 := by gcongr
      _ = 3 := by norm_num
  · intro x y hy
    have hy_abs : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
    have hsin : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    have hy2 : y ^ 2 ≤ 1 := by nlinarith only [hy.1, hy.2]
    have hmul : |Real.sin x * y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hsin hy_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [abs_le] at hsin hmul
    exact ⟨by dsimp only [sinPhi]; linarith only [hsin.1, hmul.1, hy2],
      by dsimp only [sinPhi]; linarith only [hsin.2, hmul.2, sq_nonneg y]⟩

/-- **Joint non-vacuity witness for `DMaxAssumptions`**: constructs non-convex smooth `Real.sin`
coupled objectives on `Y = Z = [-1, 1]` and an i.i.d. Bernoulli--Rademacher noise process on
`Ω = ℕ → Bool` under `Measure.infinitePi`, proving all fields of `DMaxAssumptions`, strict
positivity of `δ_ϕ, δ_ψ, μ_ϕ, μ_ψ, L_ϕyx, L_ψzx, M`, strict step-size margin `0 < 1 - δ * γ`,
and strictly positive oracle variance. -/
theorem dmax_joint_nonvacuous :
    ∃ (ϕ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (Y Z : Set ℝ) (γ : ℝ≥0)
      (δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ)
      (gradPhiY gradPsiZ : ℝ → ℝ → ℝ)
      (gPhiX gPhiY gPsiX gPsiZ : ℝ → ℝ → Bool → ℝ)
      (P : Measure (ℕ → Bool)) (ξ : ℕ → (ℕ → Bool) → Bool) (ν : Measure Bool),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧
        0 < γ ∧ 0 < δ_ϕ ∧ 0 < δ_ψ ∧ 0 < μ_ϕ ∧ 0 < μ_ψ ∧ 0 < L_ϕyx ∧ 0 < L_ψzx ∧ 0 < M ∧
        0 < 1 - δ_ϕ * (γ : ℝ) ∧ 0 < 1 - δ_ψ * (γ : ℝ) ∧
        (0 : ℝ) ∈ Y ∧ (0 : ℝ) ∈ Z ∧
        (∀ x y, 0 < ∫ η, ‖gPhiX x y η - ∫ ζ, gPhiX x y ζ ∂ν‖ ^ 2 ∂ν) ∧
        DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
          gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν := by
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBool
  let ψ : ℝ → ℝ → ℝ := fun x z ↦ (1 / 2 : ℝ) * Real.sin x * z - z ^ 2
  let Y : Set ℝ := Set.Icc (-1 : ℝ) 1
  let Z : Set ℝ := Set.Icc (-1 : ℝ) 1
  let γ : ℝ≥0 := 1 / 4
  let gradPsiZ : ℝ → ℝ → ℝ := fun x z ↦ Real.sin x / 2 - 2 * z
  let gPsiX : ℝ → ℝ → Bool → ℝ := fun x z b ↦ (z / 2) * Real.cos x + radBool b
  let gPsiZ : ℝ → ℝ → Bool → ℝ := fun x z b ↦ gradPsiZ x z + radBool b
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ rademacherBoolMeasure)
  let ξ : ℕ → (ℕ → Bool) → Bool := fun t ω ↦ ω t
  obtain ⟨hϕ_wc, hϕ_sc, hϕ_derivY, hϕ_lipY, h_meas_gPhiX, h_meas_gPhiY,
    h_unb_gPhiX, h_unb_gPhiY, hbd_gPhiX, hbd_gPhiY, hϕ_bdd⟩ := sinPhi_branch_props
  have hψ_gradX : ∀ x z, HasGradientAt (fun u ↦ ψ u z) ((z / 2) * Real.cos x) x := fun x z ↦ by
    have hd := (((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ)).mul_const z).sub_const (z ^ 2)
    have hd' : HasDerivAt (fun u ↦ ψ u z) ((z / 2) * Real.cos x) x :=
      (hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
        dsimp [ψ])).congr_deriv (by ring)
    exact hasGradientAt_real_of_hasDerivAt hd'
  have hψ_bdd : ∀ x, ∀ z ∈ Z, -2 ≤ ψ x z ∧ ψ x z ≤ 2 := fun x z hz ↦ by
    have hz_abs : |z| ≤ 1 := abs_le.2 ⟨hz.1, hz.2⟩
    have hsin : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    have hmul : |(1 / 2 : ℝ) * Real.sin x * z| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      have hprod := mul_le_mul hsin hz_abs (abs_nonneg _) (by norm_num)
      linarith only [hprod]
    have hz2 : z ^ 2 ≤ 1 := by nlinarith only [hz.1, hz.2]
    rw [abs_le] at hmul
    exact ⟨by dsimp only [ψ]; linarith only [hmul.1, hz2],
      by dsimp only [ψ]; linarith only [hmul.2, sq_nonneg z]⟩
  refine ⟨sinPhi, ψ, Y, Z, γ, 2, 1 / 2, 1, 2, 1, 1 / 2, -5, 4,
    sinGradPhiY, gradPsiZ, sinGPhiX, sinGPhiY, gPsiX, gPsiZ, P, ξ, rademacherBoolMeasure,
    inferInstance, isProbabilityMeasure_rademacherBool,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun x y ↦ rademacherBool_var_one ((1 + y) * Real.cos x), ?_⟩
  refine
    { hY_ne := ⟨0, by norm_num, by norm_num⟩
      hY_comp := isCompact_Icc
      hY_conv := convex_Icc (-1) 1
      hZ_ne := ⟨0, by norm_num, by norm_num⟩
      hZ_comp := isCompact_Icc
      hZ_conv := convex_Icc (-1) 1
      hδ_ϕ_nn := by norm_num
      hδ_ψ_nn := by norm_num
      hμ_ϕ_pos := by norm_num
      hμ_ψ_pos := by norm_num
      hL_ϕyx_nn := by norm_num
      hL_ψzx_nn := by norm_num
      hM_nn := by norm_num
      hϕ_wc := hϕ_wc
      hψ_wc := fun z hz ↦ by
        refine NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad (fun x ↦ hψ_gradX x z)
          fun x₁ x₂ ↦ ?_
        have hz_abs : |z / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]
        have hmul := mul_le_mul hz_abs (abs_cos_sub_cos_le x₁ x₂) (abs_nonneg _) (by norm_num)
        linarith only [hmul, abs_nonneg (x₁ - x₂)]
      hϕ_sc := hϕ_sc
      hψ_sc := fun x ↦ by
        have heq : ψ x = fun z ↦ 0 + (1 / 2 * Real.sin x) * z - (2 / 2) * z ^ 2 :=
          funext fun z ↦ by dsimp only [ψ]; ring
        rw [heq]
        exact strongConcaveOn_Icc_quadratic
      hϕ_derivY := hϕ_derivY
      hϕ_lipY := hϕ_lipY
      hψ_derivZ := fun x z _ ↦ by
        have hd := ((hasDerivAt_id z).const_mul ((1 / 2 : ℝ) * Real.sin x)).sub
          ((hasDerivAt_id z).pow 2)
        have hd' : HasDerivAt (ψ x) (gradPsiZ x z) z :=
          (hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
            dsimp [ψ])).congr_deriv (by simp [gradPsiZ]; ring)
        exact hasGradientAt_real_of_hasDerivAt hd'
      hψ_lipZ := fun z _ x₁ x₂ ↦ by
        simp only [gradPsiZ, Real.norm_eq_abs]
        have hsub : Real.sin x₁ / 2 - 2 * z - (Real.sin x₂ / 2 - 2 * z) =
            (1 / 2 : ℝ) * (Real.sin x₁ - Real.sin x₂) := by ring
        rw [hsub, abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le x₁ x₂) (by norm_num)
      hF_lb := fun x ↦ by
        have hΦ := fun u ↦ (dmaxPhi_bdd_witness (Y := Y) ⟨0, by norm_num, by norm_num⟩ hϕ_bdd u).1
        have hΨ1 := fun u ↦ (dmaxPhi_bdd_witness (Y := Z) ⟨0, by norm_num, by norm_num⟩ hψ_bdd u).1
        have hΨ2 := fun u ↦ (dmaxPhi_bdd_witness (Y := Z) ⟨0, by norm_num, by norm_num⟩ hψ_bdd u).2
        exact (show (-5 : ℝ) = -3 - 2 by norm_num) ▸
          moreauApprox_ge_sub_of_bdd (by norm_num : (0 : ℝ≥0) < γ) hΦ hΨ1 hΨ2 x
      hξ_indep := iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
      hξ_law := fun t ↦
        { aemeasurable := (measurable_pi_apply t).aemeasurable
          map_eq := Measure.infinitePi_map_eval (fun _ ↦ rademacherBoolMeasure) t }
      h_meas_gPhiX := h_meas_gPhiX
      h_meas_gPhiY := h_meas_gPhiY
      h_meas_gPsiX := (((measurable_snd.comp measurable_fst).div_const 2).mul
        (Real.continuous_cos.measurable.comp (measurable_fst.comp measurable_fst))).add
        ((Measurable.of_discrete (f := radBool)).comp measurable_snd)
      h_meas_gPsiZ := ((((Real.continuous_sin.measurable.comp
        (measurable_fst.comp measurable_fst)).div_const 2).sub
        ((measurable_snd.comp measurable_fst).const_mul 2))).add
        ((Measurable.of_discrete (f := radBool)).comp measurable_snd)
      h_unbiased_gPhiX := h_unb_gPhiX
      h_unbiased_gPhiY := h_unb_gPhiY
      h_unbiased_gPsiX := fun x z _ ↦ by
        change (∫ η, ((z / 2) * Real.cos x + radBool η) ∂rademacherBoolMeasure) ∈ _
        rw [rademacherBool_mean]
        exact hasGradientAt_mem_frechetSubgradSet (hψ_gradX x z)
      h_unbiased_gPsiZ := fun x z _ ↦ rademacherBool_mean (gradPsiZ x z)
      h_int_gPhiX := fun x y _ ↦ integrable_rademacherBool _
      h_int_gPhiY := fun x y _ ↦ integrable_rademacherBool _
      h_int_gPsiX := fun x z _ ↦ integrable_rademacherBool _
      h_int_gPsiZ := fun x z _ ↦ integrable_rademacherBool _
      h_bd_gPhiX := fun x y hy ↦ (hbd_gPhiX x y hy).trans (by norm_num)
      h_bd_gPhiY := fun x y hy ↦ (hbd_gPhiY x y hy).trans (by norm_num)
      h_bd_gPsiX := fun x z hz ↦ by
        refine (rademacherBool_sq_le (M := 4) fun b ↦ ?_).trans (by norm_num)
        have hz_abs : |z / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
        have hcos : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
        calc |(z / 2) * Real.cos x + radBool b|
            ≤ |(z / 2) * Real.cos x| + |radBool b| := abs_add_le _ _
          _ = |z / 2| * |Real.cos x| + 1 := by rw [abs_mul, abs_radBool]
          _ ≤ (1 / 2) * 1 + 1 := by gcongr
          _ ≤ 4 := by norm_num
      h_bd_gPsiZ := fun x z hz ↦ by
        refine (rademacherBool_sq_le (M := 4) fun b ↦ ?_).trans (by norm_num)
        have hz_abs : |z| ≤ 1 := abs_le.2 ⟨hz.1, hz.2⟩
        have hsin : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
        calc |Real.sin x / 2 - 2 * z + radBool b|
            ≤ |Real.sin x / 2 - 2 * z| + |radBool b| := abs_add_le _ _
          _ ≤ |Real.sin x / 2| + |2 * z| + 1 := by
              rw [abs_radBool]; linarith only [abs_sub (Real.sin x / 2) (2 * z)]
          _ ≤ (1 / 2) + 2 * 1 + 1 := by
              rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              linarith only [hsin, hz_abs]
          _ ≤ 4 := by norm_num }

/-- **Joint non-vacuity witness for `DWCAssumptions`** on `Ω = ℕ → Bool` under
`Measure.infinitePi` with non-convex smooth `Real.sin` objectives, strictly positive weak
convexities and noise bound, and nonzero oracle variance. -/
theorem dwc_joint_nonvacuous :
    ∃ (ϕ ψ : ℝ → ℝ) (γ : ℝ≥0) (δ_ϕ δ_ψ F_star M : ℝ) (gPhi gPsi : ℝ → Bool → ℝ)
      (P : Measure (ℕ → Bool)) (ξ : ℕ → (ℕ → Bool) → Bool) (ν : Measure Bool),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧
        0 < γ ∧ 0 < δ_ϕ ∧ 0 < δ_ψ ∧ 0 < M ∧
        0 < 1 - δ_ϕ * (γ : ℝ) ∧ 0 < 1 - δ_ψ * (γ : ℝ) ∧
        (∀ x, 0 < ∫ η, ‖gPhi x η - ∫ ζ, gPhi x ζ ∂ν‖ ^ 2 ∂ν) ∧
        DWCAssumptions ϕ ψ γ δ_ϕ δ_ψ F_star M gPhi gPsi P ξ ν := by
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBool
  let ϕ : ℝ → ℝ := Real.sin
  let ψ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.sin x
  let γ : ℝ≥0 := 1 / 4
  let gPhi : ℝ → Bool → ℝ := fun x b ↦ Real.cos x + radBool b
  let gPsi : ℝ → Bool → ℝ := fun x b ↦ Real.cos x / 2 + radBool b
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ rademacherBoolMeasure)
  let ξ : ℕ → (ℕ → Bool) → Bool := fun t ω ↦ ω t
  have hϕ_grad : ∀ x, HasGradientAt ϕ (Real.cos x) x := fun x ↦
    hasGradientAt_real_of_hasDerivAt (Real.hasDerivAt_sin x)
  have hψ_grad : ∀ x, HasGradientAt ψ (Real.cos x / 2) x := fun x ↦ by
    refine hasGradientAt_real_of_hasDerivAt ?_
    convert (Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ) using 1; ring
  refine ⟨ϕ, ψ, γ, 1, 1 / 2, -2, 2, gPhi, gPsi, P, ξ, rademacherBoolMeasure,
    inferInstance, isProbabilityMeasure_rademacherBool,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun x ↦ rademacherBool_var_one (Real.cos x), ?_⟩
  refine
    { hδ_ϕ_nn := by norm_num
      hδ_ψ_nn := by norm_num
      hM_nn := by norm_num
      hϕ_wc := NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad hϕ_grad fun x₁ x₂ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
        exact abs_cos_sub_cos_le x₁ x₂
      hψ_wc := NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad hψ_grad fun x₁ x₂ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_div, abs_div,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith only [abs_cos_sub_cos_le x₁ x₂]
      hF_lb := fun x ↦ by
        have h1 : ∀ z, (-1 : ℝ) ≤ ϕ z := fun z ↦ (abs_le.1 (Real.abs_sin_le_one z)).1
        have h2a : ∀ z, (-1 : ℝ) ≤ ψ z := fun z ↦ by
          have hs := (abs_le.1 (Real.abs_sin_le_one z)).1
          dsimp only [ψ]; linarith only [hs]
        have h2b : ∀ z, ψ z ≤ 1 := fun z ↦ by
          have hs := (abs_le.1 (Real.abs_sin_le_one z)).2
          dsimp only [ψ]; linarith only [hs]
        exact (show (-2 : ℝ) = -1 - 1 by norm_num) ▸
          moreauApprox_ge_sub_of_bdd (by norm_num : (0 : ℝ≥0) < γ) h1 h2a h2b x
      hξ_indep := iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
      hξ_law := fun t ↦
        { aemeasurable := (measurable_pi_apply t).aemeasurable
          map_eq := Measure.infinitePi_map_eval (fun _ ↦ rademacherBoolMeasure) t }
      h_meas_gPhi := (Real.continuous_cos.measurable.comp measurable_fst).add
        ((Measurable.of_discrete (f := radBool)).comp measurable_snd)
      h_meas_gPsi := ((Real.continuous_cos.measurable.comp measurable_fst).div_const 2).add
        ((Measurable.of_discrete (f := radBool)).comp measurable_snd)
      h_unbiased_gPhi := fun x ↦ by
        change (∫ η, (Real.cos x + radBool η) ∂rademacherBoolMeasure) ∈ _
        rw [rademacherBool_mean]
        exact hasGradientAt_mem_frechetSubgradSet (hϕ_grad x)
      h_unbiased_gPsi := fun x ↦ by
        change (∫ η, (Real.cos x / 2 + radBool η) ∂rademacherBoolMeasure) ∈ _
        rw [rademacherBool_mean]
        exact hasGradientAt_mem_frechetSubgradSet (hψ_grad x)
      h_int_gPhi := fun _ ↦ integrable_rademacherBool _
      h_int_gPsi := fun _ ↦ integrable_rademacherBool _
      h_bd_gPhi := fun x ↦ rademacherBool_sq_le (M := 2) fun b ↦ by
        calc |Real.cos x + radBool b| ≤ |Real.cos x| + |radBool b| := abs_add_le _ _
          _ ≤ 1 + 1 := by rw [abs_radBool]; gcongr; exact Real.abs_cos_le_one x
          _ = 2 := by norm_num
      h_bd_gPsi := fun x ↦ rademacherBool_sq_le (M := 2) fun b ↦ by
        calc |Real.cos x / 2 + radBool b| ≤ |Real.cos x / 2| + |radBool b| := abs_add_le _ _
          _ ≤ 1 / 2 + 1 := by
              rw [abs_radBool, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              linarith only [Real.abs_cos_le_one x]
          _ ≤ 2 := by norm_num }

/-- **Joint non-vacuity witness for `WCSCAssumptions`** on `Ω = ℕ → Bool` under
`Measure.infinitePi` with non-convex smooth `Real.sin` objective, strictly positive strong
concavity and Lipschitz coupling `L_ϕyx`, strictly positive noise bound, and nonzero variance. -/
theorem wcsc_joint_nonvacuous :
    ∃ (ϕ : ℝ → ℝ → ℝ) (Y : Set ℝ) (γ : ℝ≥0)
      (δ_ϕ μ_ϕ L_ϕyx F_star M : ℝ) (gradPhiY : ℝ → ℝ → ℝ)
      (gPhiX gPhiY : ℝ → ℝ → Bool → ℝ)
      (P : Measure (ℕ → Bool)) (ξ : ℕ → (ℕ → Bool) → Bool) (ν : Measure Bool),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧
        0 < γ ∧ 0 < δ_ϕ ∧ 0 < μ_ϕ ∧ 0 < L_ϕyx ∧ 0 < M ∧
        0 < 1 - δ_ϕ * (γ : ℝ) ∧ (0 : ℝ) ∈ Y ∧
        (∀ x y, 0 < ∫ η, ‖gPhiX x y η - ∫ ζ, gPhiX x y ζ ∂ν‖ ^ 2 ∂ν) ∧
        WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν := by
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBool
  let Y : Set ℝ := Set.Icc (-1 : ℝ) 1
  let γ : ℝ≥0 := 1 / 4
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ rademacherBoolMeasure)
  let ξ : ℕ → (ℕ → Bool) → Bool := fun t ω ↦ ω t
  obtain ⟨hϕ_wc, hϕ_sc, hϕ_derivY, hϕ_lipY, h_meas_gPhiX, h_meas_gPhiY,
    h_unb_gPhiX, h_unb_gPhiY, hbd_gPhiX, hbd_gPhiY, hϕ_bdd⟩ := sinPhi_branch_props
  refine ⟨sinPhi, Y, γ, 2, 1, 1, -3, 3, sinGradPhiY, sinGPhiX, sinGPhiY, P, ξ,
    rademacherBoolMeasure, inferInstance, isProbabilityMeasure_rademacherBool,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, fun x y ↦ rademacherBool_var_one ((1 + y) * Real.cos x), ?_⟩
  exact
    { hY_ne := ⟨0, by norm_num, by norm_num⟩
      hY_comp := isCompact_Icc
      hY_conv := convex_Icc (-1) 1
      hδ_ϕ_nn := by norm_num
      hμ_ϕ_pos := by norm_num
      hL_ϕyx_nn := by norm_num
      hM_nn := by norm_num
      hϕ_wc := hϕ_wc
      hϕ_sc := hϕ_sc
      hϕ_derivY := hϕ_derivY
      hϕ_lipY := hϕ_lipY
      hF_lb := fun x ↦ moreauEnvelope_ge_of_bdd (by norm_num : (0 : ℝ≥0) < γ)
        (fun u ↦ (dmaxPhi_bdd_witness (Y := Y) ⟨0, by norm_num, by norm_num⟩ hϕ_bdd u).1) x
      hξ_indep := iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
      hξ_law := fun t ↦
        { aemeasurable := (measurable_pi_apply t).aemeasurable
          map_eq := Measure.infinitePi_map_eval (fun _ ↦ rademacherBoolMeasure) t }
      h_meas_gPhiX := h_meas_gPhiX
      h_meas_gPhiY := h_meas_gPhiY
      h_unbiased_gPhiX := h_unb_gPhiX
      h_unbiased_gPhiY := h_unb_gPhiY
      h_int_gPhiX := fun x y _ ↦ integrable_rademacherBool _
      h_int_gPhiY := fun x y _ ↦ integrable_rademacherBool _
      h_bd_gPhiX := hbd_gPhiX
      h_bd_gPhiY := hbd_gPhiY }

end NonVacuity

end Papers.arxiv_2405_18577

end
