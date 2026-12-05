module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Miniguano-Trujillo, John W.
   Pearson, Benjamin D. Goddard, "Efficient nonlocal linear image denoising: Bilevel
   optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning",
   arXiv:2407.06834 (v2), https://arxiv.org/abs/2407.06834v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.Multiplier
public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Nonlocal Calculus, ANOVA Kernels, and Lower-Level Variational Denoising

Formalization of Sections 1, 2.2–2.3, 2.4 (lower-level well-posedness, maximum principle, and
Fréchet sensitivity), and 2.5 of Miniguano-Trujillo, Pearson, and Goddard, *"Efficient nonlocal
linear image denoising: Bilevel optimization with Nonequispaced Fast Fourier Transform and
matrix-free preconditioning"* (`arXiv:2407.06834v2`), under standard Lean axioms.

## Main declarations

- **Section 1 & 2.5 (ANOVA, Extended Gaussian ANOVA & Composite Similarity Kernels)**:
  `anovaKernel`, `anovaKernel_zero`, `anovaKernel_symm`, `anovaKernel_top_gaussian`,
  `extendedAnovaSubkernel`, `extendedAnovaKernel`, `extendedAnovaKernel_symm`,
  `extendedAnovaKernel_nonneg`, `extendedAnovaKernel_le_one`, `extendedAnovaKernel_self`,
  `compositeSimilarityKernel`, `compositeSimilarityKernel_yaroslavskyLee`,
  `compositeSimilarityKernel_susan`, `compositeSimilarityKernel_nlm`,
  `compositeSimilarityKernel_extendedAnova`.
- **Section 2.2–2.3 (Continuous Nonlocal Calculus & Nonlocal Energy on $L^2(\nu)$)**:
  `nonlocalDeriv`, `nonlocalGrad`, `nonlocalDiv`, `nonlocalLaplacianPt`,
  `half_nonlocalDiv_nonlocalGrad_eq`, `integral_nonlocalDiv_mul`,
  `integral_nonlocalDiv_eq_zero`, `integral_nonlocalLaplacianPt_mul`,
  `IsBoundedNonlocalKernel`, `nonlocalDegree`, `nonlocalLaplacianCLM`,
  `coeFn_nonlocalLaplacianCLM`, `isSelfAdjoint_neg_nonlocalLaplacianCLM`,
  `nonlocalEnergy`, `nonlocalEnergy_eq_half_inner`, `nonlocalEnergy_nonneg`,
  `nonlocalEnergy_hasFDerivAt`, `nonlocalEnergy_fderiv_eq_integral`,
  `nonlocalEnergy_differentiable`, `nonlocalEnergy_convexOn`, `denoisingEnergy`.
- **Section 2.4 (Lower-Level Well-Posedness, Maximum Principle & Sensitivity)**:
  `nonlocalSystemOp`, `nonlocalSystemBilin_isCoercive`, `lowerLevelSol`, `lowerLevelSol_eq`,
  `existsUnique_lowerLevelSol`, `lowerLevelSol_unique_minimizer`, `lowerLevelSol_mem_Icc_ae`,
  `projInterval`, `projInterval_eq_self_iff`, `lowerLevelSol_hasDerivAt`.

## Source correspondence

- `\label{eq:ANOVA_baseline}`,
  `\label{eq:continuous_ANOVA}`: `anovaKernel`, `anovaKernel_top_gaussian`,
  `extendedAnovaSubkernel`, `extendedAnovaKernel`, `compositeSimilarityKernel` and
  specializations (`compositeSimilarityKernel_yaroslavskyLee`, `compositeSimilarityKernel_susan`,
  `compositeSimilarityKernel_nlm`, `compositeSimilarityKernel_extendedAnova`).
- `\label{eq:nonlocal_derivative}`: `nonlocalDeriv`, `nonlocalGrad`, `nonlocalDiv`,
  `nonlocalLaplacianPt`, and their calculus identities.
- `\label{prop:All_The_Nice_Properties_of_NL_Energy}`,
  `\label{eq:Min_Energy}`: `nonlocalLaplacianCLM`, `nonlocalEnergy`,
  `nonlocalEnergy_hasFDerivAt`, `nonlocalEnergy_fderiv_eq_integral`,
  `nonlocalEnergy_differentiable`, `nonlocalEnergy_convexOn`, `denoisingEnergy`.
- `\label{th:Uniqueness_LLP}`, `\label{eq:Euler-Lagrange}`: `existsUnique_lowerLevelSol`,
  `lowerLevelSol_unique_minimizer`, `lowerLevelSol_mem_Icc_ae`, `projInterval`,
  `projInterval_eq_self_iff`, `lowerLevelSol_hasDerivAt`.

## Formalization Notes

None for the sections formalized in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_06834

open MeasureTheory Filter Finset
open scoped BigOperators InnerProductSpace Topology ENNReal NNReal

/-! ### 1. ANOVA, Extended Gaussian ANOVA & Composite Similarity Kernels (§1, §2.5) -/

section AnovaKernels

/-- The $t$-th order ANOVA (analysis of variance) kernel constructed from one-dimensional base
kernels `γ : Fin d → ℝ → ℝ → ℝ`. -/
def anovaKernel {d : ℕ} (t : ℕ) (γ : Fin d → ℝ → ℝ → ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard t, ∏ i ∈ S, γ i (x i) (y i)

/-- Definitional unfolding lemma for `anovaKernel`. -/
lemma anovaKernel_def {d : ℕ} (t : ℕ) (γ : Fin d → ℝ → ℝ → ℝ) (x y : Fin d → ℝ) :
    anovaKernel t γ x y =
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard t, ∏ i ∈ S, γ i (x i) (y i) :=
  rfl

/-- The $0$-th order ANOVA kernel is identically $1$. -/
@[simp, grind =]
theorem anovaKernel_zero {d : ℕ} (γ : Fin d → ℝ → ℝ → ℝ) (x y : Fin d → ℝ) :
    anovaKernel 0 γ x y = 1 := by
  simp [anovaKernel, Finset.powersetCard_zero]

/-- Symmetry of the $t$-th order ANOVA kernel when every component kernel `γ i` is symmetric. -/
theorem anovaKernel_symm {d : ℕ} (t : ℕ) {γ : Fin d → ℝ → ℝ → ℝ}
    (hγ : ∀ i a b, γ i a b = γ i b a) (x y : Fin d → ℝ) :
    anovaKernel t γ x y = anovaKernel t γ y x := by
  simp only [anovaKernel]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.prod_congr rfl fun i _ ↦ hγ i (x i) (y i)

/-- Power-law identity: when every coordinate kernel is the squared-exponential kernel
$(a, b) \mapsto \exp(-\sigma^{-2}(a - b)^2)$, the $d$-th order ANOVA kernel equals the
$d$-dimensional Gaussian kernel $\exp(-\sigma^{-2} \|x - y\|_2^2)$. -/
theorem anovaKernel_top_gaussian {d : ℕ} (σ : ℝ) (x y : Fin d → ℝ) :
    anovaKernel d (fun _ a b ↦ Real.exp (-σ⁻¹ ^ 2 * (a - b) ^ 2)) x y =
      Real.exp (-σ⁻¹ ^ 2 * ‖WithLp.toLp 2 (x - y)‖ ^ 2) := by
  have huniv : (Finset.univ : Finset (Fin d)).powersetCard d = {Finset.univ} := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), fun h ↦ h ▸ Finset.card_fin d⟩
  rw [anovaKernel, huniv, Finset.sum_singleton, ← Real.exp_sum]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

/-- Single window subkernel of the extended Gaussian ANOVA kernel:
$\gamma_\ell(x, y) = \exp(-\sigma^{-2} \|W_\ell(x) - W_\ell(y)\|_2^2)$. -/
def extendedAnovaSubkernel {X : Type*} {t : ℕ} (σ : ℝ)
    (W : X → EuclideanSpace ℝ (Fin t)) (x y : X) : ℝ :=
  Real.exp (-σ⁻¹ ^ 2 * ‖W x - W y‖ ^ 2)

/-- Definitional unfolding lemma for `extendedAnovaSubkernel`. -/
lemma extendedAnovaSubkernel_def {X : Type*} {t : ℕ} (σ : ℝ)
    (W : X → EuclideanSpace ℝ (Fin t)) (x y : X) :
    extendedAnovaSubkernel σ W x y = Real.exp (-σ⁻¹ ^ 2 * ‖W x - W y‖ ^ 2) :=
  rfl

/-- Symmetry of a single extended Gaussian ANOVA subkernel. -/
theorem extendedAnovaSubkernel_symm {X : Type*} {t : ℕ} (σ : ℝ)
    (W : X → EuclideanSpace ℝ (Fin t)) (x y : X) :
    extendedAnovaSubkernel σ W x y = extendedAnovaSubkernel σ W y x := by
  simp only [extendedAnovaSubkernel, norm_sub_rev]

/-- Nonnegativity of a single extended Gaussian ANOVA subkernel. -/
theorem extendedAnovaSubkernel_nonneg {X : Type*} {t : ℕ} (σ : ℝ)
    (W : X → EuclideanSpace ℝ (Fin t)) (x y : X) :
    0 ≤ extendedAnovaSubkernel σ W x y :=
  (Real.exp_pos _).le

/-- Unit upper bound on a single extended Gaussian ANOVA subkernel. -/
theorem extendedAnovaSubkernel_le_one {X : Type*} {t : ℕ} (σ : ℝ)
    (W : X → EuclideanSpace ℝ (Fin t)) (x y : X) :
    extendedAnovaSubkernel σ W x y ≤ 1 := by
  rw [extendedAnovaSubkernel, Real.exp_le_one_iff]
  nlinarith [sq_nonneg σ⁻¹, sq_nonneg ‖W x - W y‖]

/-- Extended Gaussian ANOVA kernel averaging $L$ low-dimensional window subkernels:
$\gamma_{\mathrm{e-ANOVA}}(x, y) = L^{-1} \sum_{\ell=1}^L
\exp(-\sigma^{-2} \|W_\ell(x) - W_\ell(y)\|_2^2)$. -/
def extendedAnovaKernel {X : Type*} {t : ℕ} (L : ℕ) (σ : ℝ)
    (W : Fin L → X → EuclideanSpace ℝ (Fin t)) (x y : X) : ℝ :=
  (L : ℝ)⁻¹ * ∑ ℓ : Fin L, extendedAnovaSubkernel σ (W ℓ) x y

/-- Definitional unfolding lemma for `extendedAnovaKernel`. -/
lemma extendedAnovaKernel_def {X : Type*} {t : ℕ} (L : ℕ) (σ : ℝ)
    (W : Fin L → X → EuclideanSpace ℝ (Fin t)) (x y : X) :
    extendedAnovaKernel L σ W x y =
      (L : ℝ)⁻¹ * ∑ ℓ : Fin L, extendedAnovaSubkernel σ (W ℓ) x y :=
  rfl

/-- Symmetry of `extendedAnovaKernel`. -/
theorem extendedAnovaKernel_symm {X : Type*} {t : ℕ} (L : ℕ) (σ : ℝ)
    (W : Fin L → X → EuclideanSpace ℝ (Fin t)) (x y : X) :
    extendedAnovaKernel L σ W x y = extendedAnovaKernel L σ W y x := by
  simp only [extendedAnovaKernel, extendedAnovaSubkernel_symm]

/-- Nonnegativity of `extendedAnovaKernel`. -/
theorem extendedAnovaKernel_nonneg {X : Type*} {t : ℕ} (L : ℕ) (σ : ℝ)
    (W : Fin L → X → EuclideanSpace ℝ (Fin t)) (x y : X) :
    0 ≤ extendedAnovaKernel L σ W x y :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun _ _ ↦ extendedAnovaSubkernel_nonneg _ _ _ _)

/-- Unit upper bound `extendedAnovaKernel L σ W x y ≤ 1`. -/
theorem extendedAnovaKernel_le_one {X : Type*} {t : ℕ} (L : ℕ) (σ : ℝ)
    (W : Fin L → X → EuclideanSpace ℝ (Fin t)) (x y : X) :
    extendedAnovaKernel L σ W x y ≤ 1 := by
  by_cases hL : L = 0
  · subst hL; simp [extendedAnovaKernel]
  · have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero hL)
    rw [extendedAnovaKernel]
    calc (L : ℝ)⁻¹ * ∑ ℓ : Fin L, extendedAnovaSubkernel σ (W ℓ) x y
        ≤ (L : ℝ)⁻¹ * ∑ _ℓ : Fin L, (1 : ℝ) := by
          gcongr with ℓ
          exact extendedAnovaSubkernel_le_one σ (W ℓ) x y
      _ = 1 := by simp [hLpos.ne']

/-- On the diagonal $x = y$, `extendedAnovaKernel` evaluates to $1$ whenever $L \ge 1$. -/
@[simp]
theorem extendedAnovaKernel_self {X : Type*} {t : ℕ} {L : ℕ} (hL : 0 < L) (σ : ℝ)
    (W : Fin L → X → EuclideanSpace ℝ (Fin t)) (x : X) :
    extendedAnovaKernel L σ W x x = 1 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  simp [extendedAnovaKernel, extendedAnovaSubkernel, hLpos.ne']

/-- Composite similarity kernel with positive weights $\alpha_\ell$, filtering parameter
$\sigma > 0$, support set `supp`, and window feature distances `dℓ`. -/
def compositeSimilarityKernel {Ω : Type*} (L : ℕ) (α : Fin L → ℝ) (σ : ℝ)
    (supp : Set (Ω × Ω)) (dℓ : Fin L → Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  let _ : Decidable ((x, y) ∈ supp) := Classical.propDecidable _
  if (x, y) ∈ supp then ∑ ℓ : Fin L, α ℓ * Real.exp (-(σ⁻¹ * dℓ ℓ x y) ^ 2) else 0

/-- Definitional unfolding lemma for `compositeSimilarityKernel`. -/
lemma compositeSimilarityKernel_def {Ω : Type*} (L : ℕ) (α : Fin L → ℝ) (σ : ℝ)
    (supp : Set (Ω × Ω)) (dℓ : Fin L → Ω → Ω → ℝ) (x y : Ω) :
    compositeSimilarityKernel L α σ supp dℓ x y =
      let _ : Decidable ((x, y) ∈ supp) := Classical.propDecidable _
      if (x, y) ∈ supp then
        ∑ ℓ : Fin L, α ℓ * Real.exp (-(σ⁻¹ * dℓ ℓ x y) ^ 2)
      else 0 :=
  rfl

/-- Yaroslavsky–Lee (Sigma) neighborhood filter kernel as a `L = 1` specialization of
`compositeSimilarityKernel`. -/
theorem compositeSimilarityKernel_yaroslavskyLee {Ω : Type*} (σ : ℝ) (f : Ω → ℝ) (x y : Ω) :
    compositeSimilarityKernel 1 (fun _ ↦ 1) σ Set.univ (fun _ a b ↦ |f a - f b|) x y =
      Real.exp (-σ⁻¹ ^ 2 * (f x - f y) ^ 2) := by
  classical
  simp only [compositeSimilarityKernel, Set.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, one_mul, nsmul_eq_mul, Nat.cast_one]
  congr 1
  rw [mul_pow, sq_abs]
  ring

/-- SUSAN spatial-intensity kernel as a `L = 1` specialization of `compositeSimilarityKernel`. -/
theorem compositeSimilarityKernel_susan {Ω : Type*} {d₁ : ℕ} (σ ρ : ℝ)
    (f : Ω → ℝ) (pos : Ω → EuclideanSpace ℝ (Fin d₁)) (x y : Ω) :
    compositeSimilarityKernel 1 (fun _ ↦ 1) σ Set.univ
        (fun _ a b ↦ √((f a - f b) ^ 2 + (σ / ρ) ^ 2 * ‖pos a - pos b‖ ^ 2)) x y =
      Real.exp (-σ⁻¹ ^ 2 * ((f x - f y) ^ 2 + (σ / ρ) ^ 2 * ‖pos x - pos y‖ ^ 2)) := by
  classical
  simp only [compositeSimilarityKernel, Set.mem_univ, ↓reduceIte, Fin.sum_univ_one, one_mul]
  have hnn : 0 ≤ (f x - f y) ^ 2 + (σ / ρ) ^ 2 * ‖pos x - pos y‖ ^ 2 := by positivity
  congr 1
  rw [mul_pow, Real.sq_sqrt hnn]
  ring

/-- Extended Gaussian ANOVA kernel as a specialization of `compositeSimilarityKernel` with
`α _ = L⁻¹`, full support `Set.univ`, and Euclidean window feature distances. -/
theorem compositeSimilarityKernel_extendedAnova {Ω : Type*} {t : ℕ} (L : ℕ) (σ : ℝ)
    (W : Fin L → Ω → EuclideanSpace ℝ (Fin t)) (x y : Ω) :
    compositeSimilarityKernel L (fun _ ↦ (L : ℝ)⁻¹) σ Set.univ
        (fun ℓ a b ↦ ‖W ℓ a - W ℓ b‖) x y =
      extendedAnovaKernel L σ W x y := by
  classical
  simp only [compositeSimilarityKernel, Set.mem_univ, ↓reduceIte, extendedAnovaKernel,
    extendedAnovaSubkernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg ((L : ℝ)⁻¹ * ·) ?_
  congr 1
  ring

/-- Non-Local Means (NLM) patch kernel (`ex_article.tex:399`) as an `L = 1` specialization of
`compositeSimilarityKernel` with $L^2(G_a)$ patch norm `‖P x - P y‖`. -/
theorem compositeSimilarityKernel_nlm {Ω E : Type*} [MeasurableSpace E] {Ga : Measure E}
    (σ : ℝ) (P : Ω → Lp ℝ 2 Ga) (x y : Ω) :
    compositeSimilarityKernel 1 (fun _ ↦ 1) σ Set.univ (fun _ a b ↦ ‖P a - P b‖) x y =
      Real.exp (-σ⁻¹ ^ 2 * ∫ z, (P x z - P y z) ^ 2 ∂Ga) := by
  classical
  simp only [compositeSimilarityKernel, Set.mem_univ, ↓reduceIte, Fin.sum_univ_one, one_mul]
  have hsq : ‖P x - P y‖ ^ 2 = ∫ z, (P x z - P y z) ^ 2 ∂Ga := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (P x) (P y)] with z hz
    rw [hz, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
  congr 1
  rw [mul_pow, hsq]
  ring

end AnovaKernels

/-! ### 2. Continuous Nonlocal Calculus & Nonlocal Energy on $L^2(\nu)$ (§2.2–2.3) -/

section NonlocalCalculusPointwise

/-- Pointwise nonlocal directional derivative
$\partial_y u(x) = [u(y) - u(x)] \sqrt{\gamma(x, y)}$. -/
def nonlocalDeriv {Ω : Type*} (γ : Ω → Ω → ℝ) (u : Ω → ℝ) (x y : Ω) : ℝ :=
  (u y - u x) * Real.sqrt (γ x y)

/-- Definitional unfolding lemma for `nonlocalDeriv`. -/
lemma nonlocalDeriv_def {Ω : Type*} (γ : Ω → Ω → ℝ) (u : Ω → ℝ) (x y : Ω) :
    nonlocalDeriv γ u x y = (u y - u x) * Real.sqrt (γ x y) :=
  rfl

/-- Pointwise nonlocal gradient $\nabla_\gamma u(x, y) = [u(y) - u(x)] \sqrt{\gamma(x, y)}$. -/
def nonlocalGrad {Ω : Type*} (γ : Ω → Ω → ℝ) (u : Ω → ℝ) : Ω × Ω → ℝ :=
  fun p ↦ nonlocalDeriv γ u p.1 p.2

/-- Definitional unfolding lemma for `nonlocalGrad`. -/
lemma nonlocalGrad_def {Ω : Type*} (γ : Ω → Ω → ℝ) (u : Ω → ℝ) (p : Ω × Ω) :
    nonlocalGrad γ u p = nonlocalDeriv γ u p.1 p.2 :=
  rfl

/-- Bridge from distance kernel $\delta$ to weight $\gamma(x, y) = \delta(x, y)^{-2}$ when
$0 \le \delta(x, y)$: `(u y - u x) / δ x y = nonlocalDeriv (fun a b ↦ (δ a b)⁻²) u x y`. -/
theorem nonlocalDeriv_inv_sq {Ω : Type*} {δ : Ω → Ω → ℝ} {x y : Ω} (hδ : 0 ≤ δ x y)
    (u : Ω → ℝ) :
    (u y - u x) / δ x y = nonlocalDeriv (fun a b ↦ (δ a b) ^ (-2 : ℤ)) u x y := by
  rw [nonlocalDeriv, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← inv_pow,
    Real.sqrt_sq (inv_nonneg.2 hδ), div_eq_mul_inv]

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- Pointwise nonlocal divergence
$(\mathrm{div}_\gamma v)(x) = \int_\Omega [v(x, y) - v(y, x)] \sqrt{\gamma(x, y)} \, d\nu(y)$. -/
def nonlocalDiv (γ : Ω → Ω → ℝ) (v : Ω × Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, (v (x, y) - v (y, x)) * Real.sqrt (γ x y) ∂ν

/-- Definitional unfolding lemma for `nonlocalDiv`. -/
lemma nonlocalDiv_def (γ : Ω → Ω → ℝ) (v : Ω × Ω → ℝ) (x : Ω) :
    nonlocalDiv ν γ v x = ∫ y, (v (x, y) - v (y, x)) * Real.sqrt (γ x y) ∂ν :=
  rfl

/-- Pointwise nonlocal Laplacian
$\Delta_\gamma u(x) = \int_\Omega [u(y) - u(x)] \gamma(x, y) \, d\nu(y)$. -/
def nonlocalLaplacianPt (γ : Ω → Ω → ℝ) (u : Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, (u y - u x) * γ x y ∂ν

/-- Definitional unfolding lemma for `nonlocalLaplacianPt`. -/
lemma nonlocalLaplacianPt_def (γ : Ω → Ω → ℝ) (u : Ω → ℝ) (x : Ω) :
    nonlocalLaplacianPt ν γ u x = ∫ y, (u y - u x) * γ x y ∂ν :=
  rfl

/-- Identity $\frac{1}{2} \mathrm{div}_\gamma(\nabla_\gamma u)(x) = \Delta_\gamma u(x)$
for symmetric nonnegative weights $\gamma$. -/
theorem half_nonlocalDiv_nonlocalGrad_eq {γ : Ω → Ω → ℝ}
    (hγ_nn : ∀ x y, 0 ≤ γ x y) (hγ_symm : ∀ x y, γ x y = γ y x)
    (u : Ω → ℝ) (x : Ω) :
    (1 / 2 : ℝ) * nonlocalDiv ν γ (nonlocalGrad γ u) x = nonlocalLaplacianPt ν γ u x := by
  rw [nonlocalDiv, nonlocalLaplacianPt, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [nonlocalGrad, nonlocalDeriv, hγ_symm y x]
  have hsq : Real.sqrt (γ x y) * Real.sqrt (γ x y) = γ x y :=
    Real.mul_self_sqrt (hγ_nn x y)
  calc
    (1 / 2 : ℝ) * (((u y - u x) * √(γ x y) - (u x - u y) * √(γ x y)) * √(γ x y))
        = (u y - u x) * (√(γ x y) * √(γ x y)) := by ring
    _ = (u y - u x) * γ x y := by rw [hsq]

private lemma prod_measure_swap_integral {ν : Measure Ω} [SFinite ν]
    {g : Ω × Ω → ℝ} (hg : Integrable g (ν.prod ν)) :
    ∫ p : Ω × Ω, g p.swap ∂(ν.prod ν) = ∫ p : Ω × Ω, g p ∂(ν.prod ν) := by
  have h1 := integral_prod (fun p : Ω × Ω ↦ g p.swap) (by simpa [Function.comp_def] using hg.swap)
  have h2 := integral_prod_symm g hg
  exact h1.trans h2.symm

/-- Adjointness of nonlocal gradient and divergence ($\nabla_\gamma^* = -\mathrm{div}_\gamma$):
$\int_\Omega (\mathrm{div}_\gamma v)(x) w(x) \, d\nu(x) = -\int_{\Omega \times \Omega}
v(x, y) (\nabla_\gamma w)(x, y) \, d(\nu \otimes \nu)(x, y)$. -/
theorem integral_nonlocalDiv_mul [SFinite ν] {γ : Ω → Ω → ℝ} (hγ_symm : ∀ x y, γ x y = γ y x)
    {v : Ω × Ω → ℝ} {w : Ω → ℝ}
    (hint₁ : Integrable (fun p : Ω × Ω ↦ v p * Real.sqrt (γ p.1 p.2) * w p.1) (ν.prod ν))
    (hint₂ : Integrable (fun p : Ω × Ω ↦ v p * Real.sqrt (γ p.1 p.2) * w p.2) (ν.prod ν)) :
    ∫ x, nonlocalDiv ν γ v x * w x ∂ν =
      -∫ p : Ω × Ω, v p * nonlocalGrad γ w p ∂(ν.prod ν) := by
  have hintSwap :
      Integrable (fun p : Ω × Ω ↦ v p.swap * Real.sqrt (γ p.1 p.2) * w p.1) (ν.prod ν) := by
    have h := hint₂.swap
    refine h.congr (.of_forall fun p ↦ ?_)
    change v (Prod.swap p) * √(γ p.2 p.1) * w p.1 = v (Prod.swap p) * √(γ p.1 p.2) * w p.1
    rw [hγ_symm p.2 p.1]
  have hdiff :
      Integrable (fun p : Ω × Ω ↦
        (v p - v p.swap) * Real.sqrt (γ p.1 p.2) * w p.1) (ν.prod ν) :=
    (hint₁.sub hintSwap).congr (.of_forall fun p ↦ by
      change v p * √(γ p.1 p.2) * w p.1 - v p.swap * √(γ p.1 p.2) * w p.1 = _
      ring)
  have hprod :
      ∫ x, nonlocalDiv ν γ v x * w x ∂ν =
        ∫ p : Ω × Ω, (v p - v p.swap) * Real.sqrt (γ p.1 p.2) * w p.1 ∂(ν.prod ν) := by
    rw [integral_prod _ hdiff]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [nonlocalDiv, ← integral_mul_const]
    rfl
  rw [hprod]
  have hsplit :
      ∫ p : Ω × Ω, (v p - v p.swap) * Real.sqrt (γ p.1 p.2) * w p.1 ∂(ν.prod ν) =
        ∫ p : Ω × Ω, v p * Real.sqrt (γ p.1 p.2) * w p.1 ∂(ν.prod ν) -
          ∫ p : Ω × Ω, v p.swap * Real.sqrt (γ p.1 p.2) * w p.1 ∂(ν.prod ν) := by
    rw [← integral_sub hint₁ hintSwap]
    exact integral_congr_ae (.of_forall fun p ↦ by
      change (v p - v p.swap) * √(γ p.1 p.2) * w p.1 =
        v p * √(γ p.1 p.2) * w p.1 - v p.swap * √(γ p.1 p.2) * w p.1
      ring)
  rw [hsplit]
  have hsw :
      ∫ p : Ω × Ω, v p.swap * Real.sqrt (γ p.1 p.2) * w p.1 ∂(ν.prod ν) =
        ∫ p : Ω × Ω, v p * Real.sqrt (γ p.1 p.2) * w p.2 ∂(ν.prod ν) := by
    have hsw' := prod_measure_swap_integral (ν := ν)
      (g := fun p ↦ v p * Real.sqrt (γ p.1 p.2) * w p.2) hint₂
    rw [← hsw']
    exact integral_congr_ae (.of_forall fun p ↦ by simp [hγ_symm p.1 p.2])
  rw [hsw, ← integral_sub hint₁ hint₂, ← integral_neg]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  change v p * √(γ p.1 p.2) * w p.1 - v p * √(γ p.1 p.2) * w p.2 =
    -(v p * nonlocalGrad γ w p)
  simp only [nonlocalGrad, nonlocalDeriv]
  ring

/-- Nonlocal zero-flux divergence theorem:
$\int_\Omega (\mathrm{div}_\gamma v)(x) \, d\nu(x) = 0$. -/
theorem integral_nonlocalDiv_eq_zero [SFinite ν] {γ : Ω → Ω → ℝ} (hγ_symm : ∀ x y, γ x y = γ y x)
    {v : Ω × Ω → ℝ}
    (hint : Integrable (fun p : Ω × Ω ↦ v p * Real.sqrt (γ p.1 p.2)) (ν.prod ν)) :
    ∫ x, nonlocalDiv ν γ v x ∂ν = 0 := by
  have h := integral_nonlocalDiv_mul ν hγ_symm (w := fun _ ↦ 1) (by simpa using hint)
    (by simpa using hint)
  simpa [nonlocalGrad, nonlocalDeriv] using h

/-- Symmetry of the pointwise nonlocal Laplacian:
$\int_\Omega (\Delta_\gamma u)(x) v(x) \, d\nu(x) =
\int_\Omega u(x) (\Delta_\gamma v)(x) \, d\nu(x)$. -/
theorem integral_nonlocalLaplacianPt_mul [SFinite ν] {γ : Ω → Ω → ℝ}
    (hγ_symm : ∀ x y, γ x y = γ y x) {u v : Ω → ℝ}
    (hu : Integrable (fun p : Ω × Ω ↦ u p.2 * γ p.1 p.2 * v p.1) (ν.prod ν))
    (hdiag : Integrable (fun p : Ω × Ω ↦ u p.1 * γ p.1 p.2 * v p.1) (ν.prod ν)) :
    ∫ x, nonlocalLaplacianPt ν γ u x * v x ∂ν =
      ∫ x, u x * nonlocalLaplacianPt ν γ v x ∂ν := by
  have hv : Integrable (fun p : Ω × Ω ↦ u p.1 * γ p.1 p.2 * v p.2) (ν.prod ν) := by
    have h := hu.swap
    refine h.congr (.of_forall fun p ↦ ?_)
    change u p.1 * γ p.2 p.1 * v p.2 = u p.1 * γ p.1 p.2 * v p.2
    rw [hγ_symm p.2 p.1]
  have h1 :
      ∫ x, nonlocalLaplacianPt ν γ u x * v x ∂ν =
        ∫ p : Ω × Ω, (u p.2 - u p.1) * γ p.1 p.2 * v p.1 ∂(ν.prod ν) := by
    rw [integral_prod _ ((hu.sub hdiag).congr (.of_forall fun p ↦ by
      change u p.2 * γ p.1 p.2 * v p.1 - u p.1 * γ p.1 p.2 * v p.1 = _
      ring))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [nonlocalLaplacianPt, ← integral_mul_const]
  have h2 :
      ∫ x, u x * nonlocalLaplacianPt ν γ v x ∂ν =
        ∫ p : Ω × Ω, u p.1 * (v p.2 - v p.1) * γ p.1 p.2 ∂(ν.prod ν) := by
    rw [integral_prod _ ((hv.sub hdiag).congr (.of_forall fun p ↦ by
      change u p.1 * γ p.1 p.2 * v p.2 - u p.1 * γ p.1 p.2 * v p.1 = _
      ring))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change u x * nonlocalLaplacianPt ν γ v x = ∫ y, u x * (v y - v x) * γ x y ∂ν
    rw [nonlocalLaplacianPt, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; ring
  rw [h1, h2]
  have hs1 :
      ∫ p : Ω × Ω, (u p.2 - u p.1) * γ p.1 p.2 * v p.1 ∂(ν.prod ν) =
        ∫ p : Ω × Ω, u p.2 * γ p.1 p.2 * v p.1 ∂(ν.prod ν) -
          ∫ p : Ω × Ω, u p.1 * γ p.1 p.2 * v p.1 ∂(ν.prod ν) := by
    rw [← integral_sub hu hdiag]
    exact integral_congr_ae (.of_forall fun p ↦ by
      change (u p.2 - u p.1) * γ p.1 p.2 * v p.1 =
        u p.2 * γ p.1 p.2 * v p.1 - u p.1 * γ p.1 p.2 * v p.1
      ring)
  have hs2 :
      ∫ p : Ω × Ω, u p.1 * (v p.2 - v p.1) * γ p.1 p.2 ∂(ν.prod ν) =
        ∫ p : Ω × Ω, u p.1 * γ p.1 p.2 * v p.2 ∂(ν.prod ν) -
          ∫ p : Ω × Ω, u p.1 * γ p.1 p.2 * v p.1 ∂(ν.prod ν) := by
    rw [← integral_sub hv hdiag]
    exact integral_congr_ae (.of_forall fun p ↦ by
      change u p.1 * (v p.2 - v p.1) * γ p.1 p.2 =
        u p.1 * γ p.1 p.2 * v p.2 - u p.1 * γ p.1 p.2 * v p.1
      ring)
  rw [hs1, hs2]
  have hswap :
      ∫ p : Ω × Ω, u p.2 * γ p.1 p.2 * v p.1 ∂(ν.prod ν) =
        ∫ p : Ω × Ω, u p.1 * γ p.1 p.2 * v p.2 ∂(ν.prod ν) := by
    have h := prod_measure_swap_integral (ν := ν)
      (g := fun p ↦ u p.1 * γ p.1 p.2 * v p.2) hv
    rw [← h]
    exact integral_congr_ae (.of_forall fun p ↦ by simp [hγ_symm p.1 p.2])
  rw [hswap]

end NonlocalCalculusPointwise

/-! ### 3. Bounded Nonlocal Laplacian & Energy on $L^2(\nu)$ (§2.3) -/

section NonlocalEnergyLp

/-- A symmetric, nonnegative, essentially bounded measurable nonlocal interaction kernel
$\gamma \in L^\infty(\Omega \times \Omega)$. -/
structure IsBoundedNonlocalKernel {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (γ : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ γ x y
  symm : ∀ x y, γ x y = γ y x
  memLp_top : MemLp (Function.uncurry γ) ∞ (ν.prod ν)

lemma IsBoundedNonlocalKernel.aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ) :
    AEStronglyMeasurable (Function.uncurry γ) (ν.prod ν) :=
  hγ.memLp_top.aestronglyMeasurable

/-- Pointwise degree (row-sum) function $\eta(x) = \int_\Omega \gamma(x, y) \, d\nu(y)$. -/
def nonlocalDegree {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (γ : Ω → Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, γ x y ∂ν

/-- Definitional unfolding lemma for `nonlocalDegree`. -/
lemma nonlocalDegree_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (γ : Ω → Ω → ℝ) (x : Ω) :
    nonlocalDegree ν γ x = ∫ y, γ x y ∂ν :=
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

/-- Schur row/column constant `‖γ‖_{L^∞(ν × ν)} · ν(Ω)` for an $L^\infty$ nonlocal kernel. -/
noncomputable def nonlocalSchurConst (γ : Ω → Ω → ℝ) : ℝ≥0 :=
  (eLpNorm (Function.uncurry γ) ∞ (ν.prod ν)).toNNReal * (ν Set.univ).toNNReal

private lemma isBoundedNonlocalKernel_schur_bound {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) :
    ((nonlocalSchurConst ν γ : ℝ≥0) : ℝ≥0∞) =
      eLpNorm (Function.uncurry γ) ∞ (ν.prod ν) * ν Set.univ := by
  rw [nonlocalSchurConst, ENNReal.coe_mul, ENNReal.coe_toNNReal hγ.memLp_top.eLpNorm_lt_top.ne,
    ENNReal.coe_toNNReal (measure_ne_top ν Set.univ)]

private lemma memLp_top_ae_ae_enorm_le {K : Ω → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, ‖K x y‖ₑ ≤ eLpNorm (Function.uncurry K) ∞ (ν.prod ν) := by
  have h : ∀ᵐ z : Ω × Ω ∂(ν.prod ν), ‖K z.1 z.2‖ₑ ≤ eLpNorm (Function.uncurry K) ∞ (ν.prod ν) := by
    rw [eLpNorm_exponent_top hK.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  exact Measure.ae_ae_of_ae_prod h

private lemma memLp_top_ae_ae_norm_le {K : Ω → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, ‖K x y‖ ≤ (eLpNorm (Function.uncurry K) ∞ (ν.prod ν)).toReal := by
  filter_upwards [memLp_top_ae_ae_enorm_le ν hK] with x hx
  filter_upwards [hx] with y hy
  simpa using ENNReal.toReal_mono hK.eLpNorm_lt_top.ne hy

/-- Row Schur integrability bound for a bounded nonlocal kernel. -/
theorem isBoundedNonlocalKernel_schur_row {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) :
    ∀ᵐ x ∂ν, ∫⁻ y, ‖γ x y‖ₑ ∂ν ≤ nonlocalSchurConst ν γ := by
  filter_upwards [memLp_top_ae_ae_enorm_le ν hγ.memLp_top] with x hx
  calc
    ∫⁻ y, ‖γ x y‖ₑ ∂ν ≤ ∫⁻ _y, eLpNorm (Function.uncurry γ) ∞ (ν.prod ν) ∂ν :=
      lintegral_mono_ae hx
    _ = eLpNorm (Function.uncurry γ) ∞ (ν.prod ν) * ν Set.univ := by simp
    _ = nonlocalSchurConst ν γ := (isBoundedNonlocalKernel_schur_bound ν hγ).symm

/-- Column Schur integrability bound for a bounded nonlocal kernel. -/
theorem isBoundedNonlocalKernel_schur_col {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) :
    ∀ᵐ y ∂ν, ∫⁻ x, ‖γ x y‖ₑ ∂ν ≤ nonlocalSchurConst ν γ := by
  filter_upwards [isBoundedNonlocalKernel_schur_row ν hγ] with y hy
  simpa only [hγ.symm _ y] using hy

private lemma aestronglyMeasurable_nonlocalDegree {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) :
    AEStronglyMeasurable (nonlocalDegree ν γ) ν := by
  change AEStronglyMeasurable (fun x ↦ ∫ y, Function.uncurry γ (x, y) ∂ν) ν
  exact hγ.aestronglyMeasurable.integral_prod_right'

omit [IsFiniteMeasure ν] in
private lemma nonlocalDegree_nonneg {γ : Ω → Ω → ℝ}
    {x : Ω} (hγ : IsBoundedNonlocalKernel ν γ) :
    0 ≤ nonlocalDegree ν γ x :=
  integral_nonneg fun y ↦ hγ.nonneg x y

private lemma ae_aestronglyMeasurable_slice {K : Ω → Ω → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν)) :
    ∀ᵐ x ∂ν, AEStronglyMeasurable (K x) ν := by
  filter_upwards [Measure.ae_ae_of_ae_prod hK.ae_eq_mk] with x hx
  exact (hK.stronglyMeasurable_mk.comp_measurable
    measurable_prodMk_left).aestronglyMeasurable.congr (hx.mono fun _ hy ↦ hy.symm)

private lemma ae_nonlocalDegree_le {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) :
    ∀ᵐ x ∂ν, ‖nonlocalDegree ν γ x‖ ≤ (nonlocalSchurConst ν γ : ℝ) := by
  let M : ℝ := (eLpNorm (Function.uncurry γ) ∞ (ν.prod ν)).toReal
  have hint_const : Integrable (fun _y : Ω ↦ M) ν := integrable_const _
  filter_upwards [ae_aestronglyMeasurable_slice ν hγ.aestronglyMeasurable,
    memLp_top_ae_ae_norm_le ν hγ.memLp_top] with x hx hbound
  have hint_x : Integrable (γ x) ν :=
    hint_const.mono hx (hbound.mono fun y hy ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hy)
  rw [Real.norm_of_nonneg (nonlocalDegree_nonneg ν hγ), nonlocalDegree]
  calc
    ∫ y, γ x y ∂ν ≤ ∫ _y : Ω, M ∂ν :=
      integral_mono_ae hint_x hint_const (hbound.mono fun y hy ↦
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hy))
    _ = (nonlocalSchurConst ν γ : ℝ) := by
      rw [integral_const, smul_eq_mul, measureReal_def, nonlocalSchurConst, NNReal.coe_mul,
        ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal, mul_comm]

/-- Membership of `nonlocalDegree ν γ` in `L^∞(ν)`. -/
theorem memLp_top_nonlocalDegree {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ) :
    MemLp (nonlocalDegree ν γ) ∞ ν :=
  memLp_top_of_bound (aestronglyMeasurable_nonlocalDegree ν hγ)
    (nonlocalSchurConst ν γ : ℝ) (ae_nonlocalDegree_le ν hγ)

/-- Bounded $L^\infty(\nu)$ degree multiplier element $\eta(x) = \int_\Omega \gamma(x, y)\,d\nu(y)$.
-/
noncomputable def nonlocalDegreeLp {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) : Lp ℝ ∞ ν :=
  (memLp_top_nonlocalDegree ν hγ).toLp (nonlocalDegree ν γ)

/-- Bounded continuous linear nonlocal Laplacian operator
$\Delta_\gamma : L^2(\nu) \to L^2(\nu)$,
$(\Delta_\gamma u)(x) = \int_\Omega [u(y) - u(x)] \gamma(x, y) \, d\nu(y)$. -/
def nonlocalLaplacianCLM {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  scalarKernelCLM γ 2 hγ.aestronglyMeasurable (isBoundedNonlocalKernel_schur_row ν hγ)
    (isBoundedNonlocalKernel_schur_col ν hγ) - Lp.mulOp (nonlocalDegreeLp ν hγ)

/-- Definitional unfolding lemma for `nonlocalLaplacianCLM`. -/
lemma nonlocalLaplacianCLM_def {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ) :
    nonlocalLaplacianCLM ν hγ =
      scalarKernelCLM γ 2 hγ.aestronglyMeasurable (isBoundedNonlocalKernel_schur_row ν hγ)
        (isBoundedNonlocalKernel_schur_col ν hγ) - Lp.mulOp (nonlocalDegreeLp ν hγ) :=
  rfl

/-- Almost-everywhere evaluation formula for `nonlocalLaplacianCLM`:
`nonlocalLaplacianCLM ν hγ u =ᵐ[ν] fun x ↦ ∫ y, (u y - u x) * γ x y ∂ν`. -/
theorem coeFn_nonlocalLaplacianCLM {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    (u : Lp ℝ 2 ν) :
    (nonlocalLaplacianCLM ν hγ u : Ω → ℝ) =ᵐ[ν] fun x ↦ nonlocalLaplacianPt ν γ u x := by
  have h1 := coeFn_scalarKernelCLM (K := γ) (p := 2)
    (hK := hγ.aestronglyMeasurable) (hA := isBoundedNonlocalKernel_schur_row ν hγ)
    (hB := isBoundedNonlocalKernel_schur_col ν hγ) u
  have h2 := Lp.coeFn_mulOp (E := ℝ) (p := 2) (nonlocalDegreeLp ν hγ) u
  have hdeg : (nonlocalDegreeLp ν hγ : Ω → ℝ) =ᵐ[ν] nonlocalDegree ν γ :=
    MemLp.coeFn_toLp _
  have hint_prod : Integrable (fun p : Ω × Ω ↦ γ p.1 p.2 * u p.2) (ν.prod ν) :=
    memLp_one_iff_integrable.1
      ((hγ.memLp_top.mul ((Lp.memLp u).comp_snd ν)).mono_exponent one_le_two)
  have hae_int₁ : ∀ᵐ x ∂ν, Integrable (fun y ↦ γ x y * u y) ν :=
    hint_prod.prod_right_ae
  have hclm_sub :
      (nonlocalLaplacianCLM ν hγ u : Ω → ℝ) =ᵐ[ν]
        ((scalarKernelCLM γ 2 hγ.aestronglyMeasurable (isBoundedNonlocalKernel_schur_row ν hγ)
          (isBoundedNonlocalKernel_schur_col ν hγ) u : Ω → ℝ) -
          (Lp.mulOp (nonlocalDegreeLp ν hγ) u : Ω → ℝ)) := by
    change ((scalarKernelCLM γ 2 hγ.aestronglyMeasurable (isBoundedNonlocalKernel_schur_row ν hγ)
      (isBoundedNonlocalKernel_schur_col ν hγ) u - Lp.mulOp (nonlocalDegreeLp ν hγ) u :
        Lp ℝ 2 ν) : Ω → ℝ) =ᵐ[ν] _
    exact Lp.coeFn_sub _ _
  let M : ℝ := (eLpNorm (Function.uncurry γ) ∞ (ν.prod ν)).toReal
  filter_upwards [hclm_sub, h1, h2, hdeg, hae_int₁,
    ae_aestronglyMeasurable_slice ν hγ.aestronglyMeasurable,
    memLp_top_ae_ae_norm_le ν hγ.memLp_top] with
    x hsub hx1 hx2 hxdeg hxint₁ hxmeas hbound
  rw [hsub, Pi.sub_apply, hx1, hx2, smul_eq_mul, hxdeg, nonlocalDegree, nonlocalLaplacianPt]
  have hxint₂ : Integrable (fun y ↦ γ x y * u x) ν :=
    (integrable_const (M * |u x|)).mono (hxmeas.mul_const (u x))
      (hbound.mono fun y hy ↦ by
        rw [norm_mul, Real.norm_eq_abs (u x),
          Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right hy (abs_nonneg _))
  rw [← integral_mul_const, ← integral_sub hxint₁ hxint₂]
  exact integral_congr_ae (.of_forall fun y ↦ by ring)

private lemma prod_integrable_nonlocal_term {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) (u v : Lp ℝ 2 ν) :
    Integrable (fun p : Ω × Ω ↦ u p.2 * γ p.1 p.2 * v p.1) (ν.prod ν) := by
  have huK : MemLp (fun p : Ω × Ω ↦ u p.2 * γ p.1 p.2) 2 (ν.prod ν) :=
    (hγ.memLp_top.mul ((Lp.memLp u).comp_snd ν)).ae_eq (.of_forall fun p ↦ by
      change γ p.1 p.2 * u p.2 = u p.2 * γ p.1 p.2
      ring)
  exact huK.integrable_mul ((Lp.memLp v).comp_fst ν)

private lemma prod_integrable_nonlocal_diag {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) (u v : Lp ℝ 2 ν) :
    Integrable (fun p : Ω × Ω ↦ u p.1 * γ p.1 p.2 * v p.1) (ν.prod ν) := by
  have huK : MemLp (fun p : Ω × Ω ↦ u p.1 * γ p.1 p.2) 2 (ν.prod ν) :=
    (hγ.memLp_top.mul ((Lp.memLp u).comp_fst ν)).ae_eq (.of_forall fun p ↦ by
      change γ p.1 p.2 * u p.1 = u p.1 * γ p.1 p.2
      ring)
  exact huK.integrable_mul ((Lp.memLp v).comp_fst ν)

/-- Inner product identity for the negative nonlocal Laplacian:
$\langle -\Delta_\gamma u, v \rangle_{L^2(\nu)} =
\iint_{\Omega \times \Omega} v(x) [u(x) - u(y)] \gamma(x, y) \, d\nu(y)\, d\nu(x)$. -/
theorem inner_neg_nonlocalLaplacianCLM_eq_integral {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) (u v : Lp ℝ 2 ν) :
    ⟪-(nonlocalLaplacianCLM ν hγ u), v⟫_ℝ =
      ∫ p : Ω × Ω, v p.1 * (u p.1 - u p.2) * γ p.1 p.2 ∂(ν.prod ν) := by
  rw [inner_neg_left, L2.inner_def]
  have hint_sub :
      Integrable (fun p : Ω × Ω ↦ v p.1 * (u p.1 - u p.2) * γ p.1 p.2) (ν.prod ν) := by
    have h1 := prod_integrable_nonlocal_diag ν hγ u v
    have h2 := prod_integrable_nonlocal_term ν hγ u v
    exact (h1.sub h2).congr (.of_forall fun p ↦ by
      change u p.1 * γ p.1 p.2 * v p.1 - u p.2 * γ p.1 p.2 * v p.1 = _
      ring)
  have hint_neg :
      ∫ x, ⟪(nonlocalLaplacianCLM ν hγ u : Ω → ℝ) x, v x⟫_ℝ ∂ν =
        ∫ x, nonlocalLaplacianPt ν γ u x * v x ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_nonlocalLaplacianCLM ν hγ u] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint_neg, ← integral_neg]
  have hprod :
      ∫ x, -(nonlocalLaplacianPt ν γ u x * v x) ∂ν =
        ∫ p : Ω × Ω, v p.1 * (u p.1 - u p.2) * γ p.1 p.2 ∂(ν.prod ν) := by
    rw [integral_prod _ hint_sub]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [nonlocalLaplacianPt, ← integral_mul_const, ← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; ring
  exact hprod

/-- Symmetry and self-adjointness of $-\Delta_\gamma$ on $L^2(\nu)$. -/
theorem isSelfAdjoint_neg_nonlocalLaplacianCLM {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) :
    IsSelfAdjoint (-nonlocalLaplacianCLM ν hγ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪-(nonlocalLaplacianCLM ν hγ u), v⟫_ℝ = ⟪u, -(nonlocalLaplacianCLM ν hγ v)⟫_ℝ
  have hL :
      ∫ x, ⟪(nonlocalLaplacianCLM ν hγ u : Ω → ℝ) x, v x⟫_ℝ ∂ν =
        ∫ x, nonlocalLaplacianPt ν γ u x * v x ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_nonlocalLaplacianCLM ν hγ u] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hR :
      ∫ x, ⟪(nonlocalLaplacianCLM ν hγ v : Ω → ℝ) x, u x⟫_ℝ ∂ν =
        ∫ x, u x * nonlocalLaplacianPt ν γ v x ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_nonlocalLaplacianCLM ν hγ v] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
  have hcomm : ⟪u, -(nonlocalLaplacianCLM ν hγ) v⟫_ℝ = ⟪-(nonlocalLaplacianCLM ν hγ) v, u⟫_ℝ :=
    real_inner_comm _ _
  rw [hcomm, inner_neg_left, inner_neg_left, L2.inner_def, L2.inner_def, hL, hR,
    integral_nonlocalLaplacianPt_mul ν hγ.symm (prod_integrable_nonlocal_term ν hγ u v)
      (prod_integrable_nonlocal_diag ν hγ u v)]

/-- The nonlocal regularizer functional on $L^2(\nu)$:
$R_\gamma(u) = \frac{1}{4} \iint_{\Omega \times \Omega} [u(y) - u(x)]^2 \gamma(x, y)
\, d(\nu \otimes \nu)(x, y)$. -/
def nonlocalEnergy (γ : Ω → Ω → ℝ) (u : Lp ℝ 2 ν) : ℝ :=
  (1 / 4 : ℝ) * ∫ p : Ω × Ω, (u p.2 - u p.1) ^ 2 * γ p.1 p.2 ∂(ν.prod ν)

omit [IsFiniteMeasure ν] in
/-- Definitional unfolding lemma for `nonlocalEnergy`. -/
lemma nonlocalEnergy_def (γ : Ω → Ω → ℝ) (u : Lp ℝ 2 ν) :
    nonlocalEnergy ν γ u =
      (1 / 4 : ℝ) * ∫ p : Ω × Ω, (u p.2 - u p.1) ^ 2 * γ p.1 p.2 ∂(ν.prod ν) :=
  rfl

/-- Energy–Laplacian identity: $R_\gamma(u) = \frac{1}{2} \langle -\Delta_\gamma u, u \rangle$. -/
theorem nonlocalEnergy_eq_half_inner {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) (u : Lp ℝ 2 ν) :
    nonlocalEnergy ν γ u = (1 / 2 : ℝ) * ⟪-(nonlocalLaplacianCLM ν hγ u), u⟫_ℝ := by
  rw [inner_neg_nonlocalLaplacianCLM_eq_integral ν hγ u u, nonlocalEnergy]
  have hint_prod : Integrable (fun p : Ω × Ω ↦ u p.1 * (u p.1 - u p.2) * γ p.1 p.2) (ν.prod ν) := by
    have h1 := prod_integrable_nonlocal_diag ν hγ u u
    have h2 := prod_integrable_nonlocal_term ν hγ u u
    exact (h1.sub h2).congr (.of_forall fun p ↦ by
      change u p.1 * γ p.1 p.2 * u p.1 - u p.2 * γ p.1 p.2 * u p.1 = _
      ring)
  have hint_swap :
      ∫ p : Ω × Ω, u p.1 * (u p.1 - u p.2) * γ p.1 p.2 ∂(ν.prod ν) =
        ∫ p : Ω × Ω, u p.2 * (u p.2 - u p.1) * γ p.1 p.2 ∂(ν.prod ν) := by
    have h := prod_measure_swap_integral (ν := ν) hint_prod
    rw [← h]
    exact integral_congr_ae (.of_forall fun p ↦ by simp [hγ.symm p.1 p.2])
  have hint_sq :
      2 * ∫ p : Ω × Ω, u p.1 * (u p.1 - u p.2) * γ p.1 p.2 ∂(ν.prod ν) =
        ∫ p : Ω × Ω, (u p.2 - u p.1) ^ 2 * γ p.1 p.2 ∂(ν.prod ν) := by
    have hint_sw' :
        Integrable (fun p : Ω × Ω ↦ u p.2 * (u p.2 - u p.1) * γ p.1 p.2) (ν.prod ν) := by
      have h := hint_prod.swap
      exact h.congr (.of_forall fun p ↦ by simp [hγ.symm p.2 p.1])
    calc
      2 * ∫ p : Ω × Ω, u p.1 * (u p.1 - u p.2) * γ p.1 p.2 ∂(ν.prod ν)
          = ∫ p : Ω × Ω, u p.1 * (u p.1 - u p.2) * γ p.1 p.2 ∂(ν.prod ν) +
              ∫ p : Ω × Ω, u p.2 * (u p.2 - u p.1) * γ p.1 p.2 ∂(ν.prod ν) := by
            rw [hint_swap]; ring
      _ = ∫ p : Ω × Ω, (u p.2 - u p.1) ^ 2 * γ p.1 p.2 ∂(ν.prod ν) := by
            rw [← integral_add hint_prod hint_sw']
            exact integral_congr_ae (.of_forall fun p ↦ by dsimp only; ring)
  linarith

omit [IsFiniteMeasure ν] in
/-- Nonnegativity of the nonlocal energy $R_\gamma(u) \ge 0$. -/
theorem nonlocalEnergy_nonneg {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) (u : Lp ℝ 2 ν) :
    0 ≤ nonlocalEnergy ν γ u := by
  rw [nonlocalEnergy]
  refine mul_nonneg (by norm_num) (integral_nonneg fun p ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (hγ.nonneg p.1 p.2)

/-- Nonnegativity of $\langle -\Delta_\gamma u, u \rangle$ for bounded symmetric nonnegative
kernels. -/
theorem inner_neg_nonlocalLaplacianCLM_nonneg {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) (u : Lp ℝ 2 ν) :
    0 ≤ ⟪-(nonlocalLaplacianCLM ν hγ u), u⟫_ℝ := by
  have h := nonlocalEnergy_nonneg ν hγ u
  rw [nonlocalEnergy_eq_half_inner ν hγ u] at h
  linarith

/-- Fréchet differentiability of `nonlocalEnergy ν γ` on $L^2(\nu)$ with exact derivative
$R_\gamma'(u) v = \langle -\Delta_\gamma u, v \rangle$. -/
theorem nonlocalEnergy_hasFDerivAt {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) (u : Lp ℝ 2 ν) :
    HasFDerivAt (nonlocalEnergy ν γ)
      (innerSL ℝ (-(nonlocalLaplacianCLM ν hγ u))) u := by
  let Lneg : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := -nonlocalLaplacianCLM ν hγ
  have hsymm : (Lneg : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_neg_nonlocalLaplacianCLM ν hγ)
  have hquad :
      HasFDerivAt (fun x : Lp ℝ 2 ν ↦ (1 / 2 : ℝ) * ⟪Lneg x, x⟫_ℝ)
        (innerSL ℝ (Lneg u)) u := by
    have h1 : HasFDerivAt Lneg Lneg u := Lneg.hasFDerivAt
    have h2 : HasFDerivAt (fun x : Lp ℝ 2 ν ↦ x) (ContinuousLinearMap.id ℝ (Lp ℝ 2 ν)) u :=
      hasFDerivAt_id u
    have hin :
        HasFDerivAt (fun x : Lp ℝ 2 ν ↦ ⟪Lneg x, x⟫_ℝ)
          ((fderivInnerCLM ℝ (Lneg u, u)).comp (Lneg.prod (ContinuousLinearMap.id ℝ _))) u :=
      HasFDerivAt.inner ℝ h1 h2
    have hmul :
        HasFDerivAt (fun x : Lp ℝ 2 ν ↦ (1 / 2 : ℝ) * ⟪Lneg x, x⟫_ℝ)
          ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (Lneg u, u)).comp
            (Lneg.prod (ContinuousLinearMap.id ℝ _)))) u :=
      hin.const_smul (1 / 2 : ℝ)
    convert hmul using 1
    ext v
    simp only [innerSL_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      fderivInnerCLM_apply]
    have hcomm : ⟪u, Lneg v⟫_ℝ = ⟪Lneg u, v⟫_ℝ := (hsymm u v).symm
    have hcomm2 : ⟪Lneg v, u⟫_ℝ = ⟪Lneg u, v⟫_ℝ := by
      rw [real_inner_comm, hcomm]
    linarith [hcomm2]
  have hfun : nonlocalEnergy ν γ = fun x : Lp ℝ 2 ν ↦ (1 / 2 : ℝ) * ⟪Lneg x, x⟫_ℝ := by
    ext x
    exact nonlocalEnergy_eq_half_inner ν hγ x
  rw [hfun]
  exact hquad

/-- Integral formula for the Fréchet derivative of the nonlocal energy:
$R_\gamma'(u) v = \langle -\Delta_\gamma u, v \rangle =
\iint_{\Omega \times \Omega} v(x) [u(x) - u(y)] \gamma(x, y) \, d\nu(y)\, d\nu(x)$. -/
theorem nonlocalEnergy_fderiv_eq_integral {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) (u v : Lp ℝ 2 ν) :
    fderiv ℝ (nonlocalEnergy ν γ) u v =
      ∫ p : Ω × Ω, v p.1 * (u p.1 - u p.2) * γ p.1 p.2 ∂(ν.prod ν) := by
  rw [(nonlocalEnergy_hasFDerivAt ν hγ u).fderiv, innerSL_apply_apply]
  exact inner_neg_nonlocalLaplacianCLM_eq_integral ν hγ u v

/-- Global Fréchet differentiability and derivative continuity of `nonlocalEnergy ν γ` on
$L^2(\nu)$. -/
theorem nonlocalEnergy_differentiable {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) :
    Differentiable ℝ (nonlocalEnergy ν γ) ∧
      Continuous (fun u ↦ fderiv ℝ (nonlocalEnergy ν γ) u) := by
  refine ⟨fun u ↦ (nonlocalEnergy_hasFDerivAt ν hγ u).differentiableAt, ?_⟩
  have hf :
      (fun u ↦ fderiv ℝ (nonlocalEnergy ν γ) u) =
        fun u ↦ innerSL ℝ (-(nonlocalLaplacianCLM ν hγ u)) := by
    ext u v
    rw [(nonlocalEnergy_hasFDerivAt ν hγ u).fderiv]
  rw [hf]
  exact (innerSL ℝ (E := Lp ℝ 2 ν)).continuous.comp (nonlocalLaplacianCLM ν hγ).continuous.neg

/-- Quadratic expansion of `nonlocalEnergy`:
$R_\gamma(u + w) = R_\gamma(u) + \langle -\Delta_\gamma u, w \rangle + R_\gamma(w)$. -/
theorem nonlocalEnergy_add {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    (u w : Lp ℝ 2 ν) :
    nonlocalEnergy ν γ (u + w) =
      nonlocalEnergy ν γ u + ⟪-(nonlocalLaplacianCLM ν hγ u), w⟫_ℝ + nonlocalEnergy ν γ w := by
  rw [nonlocalEnergy_eq_half_inner ν hγ (u + w), nonlocalEnergy_eq_half_inner ν hγ u,
    nonlocalEnergy_eq_half_inner ν hγ w]
  have hsymm :
      ⟪-(nonlocalLaplacianCLM ν hγ w), u⟫_ℝ = ⟪-(nonlocalLaplacianCLM ν hγ u), w⟫_ℝ := by
    have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_neg_nonlocalLaplacianCLM ν hγ)
    have hsuw : ⟪u, -(nonlocalLaplacianCLM ν hγ w)⟫_ℝ =
        ⟪-(nonlocalLaplacianCLM ν hγ u), w⟫_ℝ := (hs u w).symm
    rwa [real_inner_comm] at hsuw
  have hneg : -(nonlocalLaplacianCLM ν hγ (u + w)) =
      -(nonlocalLaplacianCLM ν hγ u) + -(nonlocalLaplacianCLM ν hγ w) := by
    rw [map_add, neg_add]
  rw [hneg, inner_add_left, inner_add_right, inner_add_right, hsymm]
  ring

/-- Convexity of `nonlocalEnergy ν γ` on all of $L^2(\nu)$. -/
theorem nonlocalEnergy_convexOn {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) :
    ConvexOn ℝ Set.univ (nonlocalEnergy ν γ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnn : 0 ≤ (a * b) * nonlocalEnergy ν γ (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (nonlocalEnergy_nonneg ν hγ (x - y))
  have hcomb :
      a • x + b • y = y + a • (x - y) := by
    have hb' : b = 1 - a := by linarith
    rw [hb', sub_smul, one_smul, smul_sub]
    abel
  have hx : x = y + (x - y) := by abel
  have hE1 :
      nonlocalEnergy ν γ (a • x + b • y) =
        nonlocalEnergy ν γ y + a * ⟪-(nonlocalLaplacianCLM ν hγ y), x - y⟫_ℝ +
          a ^ 2 * nonlocalEnergy ν γ (x - y) := by
    rw [hcomb, nonlocalEnergy_add ν hγ y (a • (x - y)), inner_smul_right,
      nonlocalEnergy_eq_half_inner ν hγ (a • (x - y)), map_smul, inner_neg_left,
      ← neg_smul, inner_smul_left, inner_smul_right, conj_trivial,
      nonlocalEnergy_eq_half_inner ν hγ (x - y), inner_neg_left]
    ring
  have hE2 :
      nonlocalEnergy ν γ x =
        nonlocalEnergy ν γ y + ⟪-(nonlocalLaplacianCLM ν hγ y), x - y⟫_ℝ +
          nonlocalEnergy ν γ (x - y) := by
    conv_lhs => rw [hx]
    exact nonlocalEnergy_add ν hγ y (x - y)
  have hb_eq : b = 1 - a := by linarith
  have hcomb_eq :
      a * nonlocalEnergy ν γ x + b * nonlocalEnergy ν γ y -
        nonlocalEnergy ν γ (a • x + b • y) = a * b * nonlocalEnergy ν γ (x - y) := by
    rw [hE1, hE2, hb_eq]
    ring
  change nonlocalEnergy ν γ (a • x + b • y) ≤ a * nonlocalEnergy ν γ x + b * nonlocalEnergy ν γ y
  linarith

omit [IsFiniteMeasure ν] in
/-- Variational nonlocal denoising energy functional
$\mathcal{E}(u; \lambda) = \mu R_\gamma(u) + \frac{\lambda}{2} \|u - f\|_{L^2(\nu)}^2$. -/
def denoisingEnergy (γ : Ω → Ω → ℝ) (μParam lam : ℝ) (f u : Lp ℝ 2 ν) : ℝ :=
  μParam * nonlocalEnergy ν γ u + (lam / 2) * ‖u - f‖ ^ 2

omit [IsFiniteMeasure ν] in
/-- Definitional unfolding lemma for `denoisingEnergy`. -/
lemma denoisingEnergy_def (γ : Ω → Ω → ℝ) (μParam lam : ℝ) (f u : Lp ℝ 2 ν) :
    denoisingEnergy ν γ μParam lam f u =
      μParam * nonlocalEnergy ν γ u + (lam / 2) * ‖u - f‖ ^ 2 :=
  rfl

end NonlocalEnergyLp

/-! ### 4. Lower-Level Well-Posedness, Maximum Principle & Bilevel Optimality (§2.4) -/

section ContinuousBilevel

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

/-- Lower-level linear elliptic operator
$A(\lambda) = -\mu \Delta_\gamma + \lambda I : L^2(\nu) \to L^2(\nu)$. -/
def nonlocalSystemOp {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    (μParam lam : ℝ) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  (-μParam) • nonlocalLaplacianCLM ν hγ + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 ν)

/-- Definitional unfolding lemma for `nonlocalSystemOp`. -/
lemma nonlocalSystemOp_def {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    (μParam lam : ℝ) :
    nonlocalSystemOp ν hγ μParam lam =
      (-μParam) • nonlocalLaplacianCLM ν hγ + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 ν) :=
  rfl

/-- Application identity for `nonlocalSystemOp`:
`nonlocalSystemOp ν hγ μParam lam u = -μParam • nonlocalLaplacianCLM ν hγ u + lam • u`. -/
@[simp, grind =]
theorem nonlocalSystemOp_apply {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    (μParam lam : ℝ) (u : Lp ℝ 2 ν) :
    nonlocalSystemOp ν hγ μParam lam u =
      (-μParam) • nonlocalLaplacianCLM ν hγ u + lam • u :=
  rfl

/-- Bilinear form associated with $A(\lambda) = -\mu \Delta_\gamma + \lambda I$. -/
def nonlocalSystemBilin {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    (μParam lam : ℝ) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν →L[ℝ] ℝ :=
  (ContinuousLinearMap.bilinearComp (innerSL ℝ) (nonlocalSystemOp ν hγ μParam lam)
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 ν))).flip

/-- Self-adjointness of `nonlocalSystemOp ν hγ μParam lam`. -/
theorem isSelfAdjoint_nonlocalSystemOp {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    (μParam lam : ℝ) :
    IsSelfAdjoint (nonlocalSystemOp ν hγ μParam lam) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪nonlocalSystemOp ν hγ μParam lam u, v⟫_ℝ =
    ⟪u, nonlocalSystemOp ν hγ μParam lam v⟫_ℝ
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    (isSelfAdjoint_neg_nonlocalLaplacianCLM ν hγ) u v
  simp only [nonlocalSystemOp_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial]
  have h1 : ⟪(nonlocalLaplacianCLM ν hγ) u, v⟫_ℝ = ⟪u, (nonlocalLaplacianCLM ν hγ) v⟫_ℝ := by
    have hs' : ⟪-(nonlocalLaplacianCLM ν hγ u), v⟫_ℝ =
        ⟪u, -(nonlocalLaplacianCLM ν hγ v)⟫_ℝ := hs
    simpa [inner_neg_left, inner_neg_right] using hs'
  rw [h1]

/-- Coercivity lower bound on `nonlocalSystemOp`:
$\langle A(\lambda) v, v \rangle = 2 \mu R_\gamma(v) + \lambda \|v\|^2 \ge \lambda \|v\|^2$. -/
theorem inner_nonlocalSystemOp_self {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    (μParam lam : ℝ) (v : Lp ℝ 2 ν) :
    ⟪nonlocalSystemOp ν hγ μParam lam v, v⟫_ℝ =
      2 * μParam * nonlocalEnergy ν γ v + lam * ‖v‖ ^ 2 := by
  rw [nonlocalSystemOp_apply, inner_add_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, nonlocalEnergy_eq_half_inner ν hγ v, inner_neg_left]
  simp only [conj_trivial]
  ring

/-- Coercivity of `nonlocalSystemBilin` for $\mu \ge 0$ and $\lambda > 0$. -/
theorem nonlocalSystemBilin_isCoercive {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) :
    IsCoercive (nonlocalSystemBilin ν hγ μParam lam) := by
  refine ⟨lam, hlam, fun u ↦ ?_⟩
  change lam * ‖u‖ * ‖u‖ ≤ ⟪nonlocalSystemOp ν hγ μParam lam u, u⟫_ℝ
  rw [inner_nonlocalSystemOp_self ν hγ μParam lam u]
  have hE : 0 ≤ 2 * μParam * nonlocalEnergy ν γ u :=
    mul_nonneg (mul_nonneg zero_le_two hμ) (nonlocalEnergy_nonneg ν hγ u)
  linarith [show lam * ‖u‖ * ‖u‖ = lam * ‖u‖ ^ 2 by ring]

/-- Lower bound $\lambda \|v\| \le \|A(\lambda) v\|$ from coercivity. -/
theorem mul_norm_le_norm_nonlocalSystemOp {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (v : Lp ℝ 2 ν) :
    lam * ‖v‖ ≤ ‖nonlocalSystemOp ν hγ μParam lam v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hin := inner_nonlocalSystemOp_self ν hγ μParam lam v
    have hE : 0 ≤ 2 * μParam * nonlocalEnergy ν γ v :=
      mul_nonneg (mul_nonneg zero_le_two hμ) (nonlocalEnergy_nonneg ν hγ v)
    have hsq : lam * ‖v‖ ^ 2 ≤ ‖nonlocalSystemOp ν hγ μParam lam v‖ * ‖v‖ := by
      calc
        lam * ‖v‖ ^ 2 ≤ 2 * μParam * nonlocalEnergy ν γ v + lam * ‖v‖ ^ 2 :=
          le_add_of_nonneg_left hE
        _ = ⟪nonlocalSystemOp ν hγ μParam lam v, v⟫_ℝ := hin.symm
        _ ≤ ‖nonlocalSystemOp ν hγ μParam lam v‖ * ‖v‖ := real_inner_le_norm _ _
    have hsq' : (lam * ‖v‖) * ‖v‖ ≤ ‖nonlocalSystemOp ν hγ μParam lam v‖ * ‖v‖ := by
      simpa [sq, mul_assoc] using hsq
    exact (mul_le_mul_iff_left₀ hv_pos).1 hsq'

/-- Unique continuous linear inverse of $A(\lambda) = -\mu \Delta_\gamma + \lambda I$ via
Lax–Milgram. -/
noncomputable def nonlocalSystemEquiv {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) :
    Lp ℝ 2 ν ≃L[ℝ] Lp ℝ 2 ν :=
  IsCoercive.continuousLinearEquivOfBilin (nonlocalSystemBilin_isCoercive ν hγ hμ hlam)

/-- For any right-hand side `rhs : Lp ℝ 2 ν`, there exists a unique solution `u` to
`nonlocalSystemOp ν hγ μParam lam u = rhs`. -/
theorem existsUnique_nonlocalSystemOp {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (rhs : Lp ℝ 2 ν) :
    ∃! u : Lp ℝ 2 ν, nonlocalSystemOp ν hγ μParam lam u = rhs := by
  let E := nonlocalSystemEquiv ν hγ hμ hlam
  have hE : ∀ v w : Lp ℝ 2 ν, ⟪E v, w⟫_ℝ = ⟪nonlocalSystemOp ν hγ μParam lam w, v⟫_ℝ :=
    fun v w ↦ IsCoercive.continuousLinearEquivOfBilin_apply
      (nonlocalSystemBilin_isCoercive ν hγ hμ hlam) v w
  have hEsymm : ∀ v : Lp ℝ 2 ν, E v = nonlocalSystemOp ν hγ μParam lam v := by
    intro v
    apply ext_inner_right ℝ
    intro w
    rw [hE v w]
    have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_nonlocalSystemOp ν hγ μParam lam)
    have hsw : ⟪v, nonlocalSystemOp ν hγ μParam lam w⟫_ℝ =
        ⟪nonlocalSystemOp ν hγ μParam lam v, w⟫_ℝ := (hsymm v w).symm
    rwa [real_inner_comm] at hsw
  refine ⟨E.symm rhs, ?_, ?_⟩
  · change nonlocalSystemOp ν hγ μParam lam (E.symm rhs) = rhs
    rw [← hEsymm]
    exact E.apply_symm_apply rhs
  · intro y hy
    change nonlocalSystemOp ν hγ μParam lam y = rhs at hy
    rw [← hEsymm] at hy
    exact ((E.symm_apply_eq).2 hy.symm).symm

/-- Unique lower-level denoised image $u(\lambda) \in L^2(\nu)$ solving
$(-\mu \Delta_\gamma + \lambda I) u = \lambda f$ when $\mu \ge 0$ and $\lambda > 0$. -/
noncomputable def lowerLevelSol {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (f : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (existsUnique_nonlocalSystemOp ν hγ hμ hlam (lam • f)).choose

/-- Defining Euler–Lagrange equation for `lowerLevelSol`:
`(-μParam • nonlocalLaplacianCLM ν hγ + lam • id) (lowerLevelSol ...) = lam • f`. -/
theorem lowerLevelSol_eq {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (f : Lp ℝ 2 ν) :
    nonlocalSystemOp ν hγ μParam lam (lowerLevelSol ν hγ hμ hlam f) = lam • f :=
  (existsUnique_nonlocalSystemOp ν hγ hμ hlam (lam • f)).choose_spec.1

/-- Uniqueness characterization of `lowerLevelSol`. -/
theorem eq_lowerLevelSol {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) {f u : Lp ℝ 2 ν}
    (hu : nonlocalSystemOp ν hγ μParam lam u = lam • f) :
    u = lowerLevelSol ν hγ hμ hlam f :=
  (existsUnique_nonlocalSystemOp ν hγ hμ hlam (lam • f)).choose_spec.2 u hu

/-- Existence and uniqueness of the lower-level Euler–Lagrange solution: for every
$\lambda \in [\Lambda_{\min}, \Lambda_{\max}]$ with $0 < \Lambda_{\min} \le \Lambda_{\max}$ and
$\mu > 0$, there exists a unique solution to $(-\mu \Delta_\gamma + \lambda I) u = \lambda f$. -/
theorem existsUnique_lowerLevelSol {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam Λmin Λmax lam : ℝ} (hμ : 0 < μParam) (hΛmin : 0 < Λmin)
    (hlam : lam ∈ Set.Icc Λmin Λmax) (f : Lp ℝ 2 ν) :
    ∃! u : Lp ℝ 2 ν, nonlocalSystemOp ν hγ μParam lam u = lam • f :=
  existsUnique_nonlocalSystemOp ν hγ hμ.le (hΛmin.trans_le hlam.1) (lam • f)

/-- Quadratic expansion of the denoising energy around `lowerLevelSol`:
$\mathcal{E}(u + w; \lambda) = \mathcal{E}(u; \lambda) + \mu R_\gamma(w) +
\frac{\lambda}{2} \|w\|_{L^2(\nu)}^2$ when $A(\lambda) u = \lambda f$. -/
theorem denoisingEnergy_add_eq {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (f w : Lp ℝ 2 ν) :
    let u := lowerLevelSol ν hγ hμ hlam f
    denoisingEnergy ν γ μParam lam f (u + w) =
      denoisingEnergy ν γ μParam lam f u +
        (μParam * nonlocalEnergy ν γ w + (lam / 2) * ‖w‖ ^ 2) := by
  intro u
  have hu : nonlocalSystemOp ν hγ μParam lam u = lam • f := lowerLevelSol_eq ν hγ hμ hlam f
  have hEuler :
      μParam * ⟪-(nonlocalLaplacianCLM ν hγ u), w⟫_ℝ + lam * ⟪u - f, w⟫_ℝ = 0 := by
    have h := congrArg (⟪·, w⟫_ℝ) hu
    rw [nonlocalSystemOp_apply, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left] at h
    simp only [conj_trivial] at h
    rw [inner_neg_left, inner_sub_left]
    linarith
  have hnorm :
      ‖(u + w) - f‖ ^ 2 = ‖u - f‖ ^ 2 + 2 * ⟪u - f, w⟫_ℝ + ‖w‖ ^ 2 := by
    rw [show (u + w) - f = (u - f) + w by abel, @norm_add_sq ℝ]
    simp only [RCLike.re_to_real]
  rw [denoisingEnergy, denoisingEnergy, nonlocalEnergy_add ν hγ u w, hnorm]
  linarith

/-- Global strict minimization characterization: `lowerLevelSol` is the unique global minimizer of
`denoisingEnergy ν γ μParam lam f` on $L^2(\nu)$. -/
theorem lowerLevelSol_unique_minimizer {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (f v : Lp ℝ 2 ν)
    (hv : v ≠ lowerLevelSol ν hγ hμ hlam f) :
    denoisingEnergy ν γ μParam lam f (lowerLevelSol ν hγ hμ hlam f) <
      denoisingEnergy ν γ μParam lam f v := by
  set u := lowerLevelSol ν hγ hμ hlam f
  have hw_ne : v - u ≠ 0 := sub_ne_zero.2 hv
  have hw_pos : 0 < ‖v - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw_ne)
  have hE : denoisingEnergy ν γ μParam lam f (u + (v - u)) =
      denoisingEnergy ν γ μParam lam f u +
        (μParam * nonlocalEnergy ν γ (v - u) + (lam / 2) * ‖v - u‖ ^ 2) :=
    denoisingEnergy_add_eq ν hγ hμ hlam f (v - u)
  rw [show u + (v - u) = v by abel] at hE
  have hR : 0 ≤ μParam * nonlocalEnergy ν γ (v - u) :=
    mul_nonneg hμ (nonlocalEnergy_nonneg ν hγ (v - u))
  have hF : 0 < (lam / 2) * ‖v - u‖ ^ 2 := mul_pos (half_pos hlam) hw_pos
  linarith

/-- Nonexpansiveness of clamping to $[c_1, c_2]$: $|p(a) - p(b)| \le |a - b|$. -/
private lemma abs_clamp_sub_clamp_le (c₁ c₂ a b : ℝ) :
    |max c₁ (min c₂ a) - max c₁ (min c₂ b)| ≤ |a - b| := by
  have h1 : |min c₂ a - min c₂ b| ≤ |a - b| := by
    rcases le_total c₂ a with ha | ha <;> rcases le_total c₂ b with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb, sub_self, abs_zero]
    · exact abs_nonneg _
    · rw [abs_of_nonneg (sub_nonneg.2 hb), abs_of_nonneg (sub_nonneg.2 (hb.trans ha))]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.2 ha), abs_of_nonpos (sub_nonpos.2 (ha.trans hb))]
      linarith
    · exact le_rfl
  have h2 : |max c₁ (min c₂ a) - max c₁ (min c₂ b)| ≤ |min c₂ a - min c₂ b| := by
    set u := min c₂ a
    set v := min c₂ b
    rcases le_total c₁ u with hu | hu <;> rcases le_total c₁ v with hv | hv <;>
      simp only [max_eq_left, max_eq_right, hu, hv, sub_self, abs_zero]
    · exact le_rfl
    · rw [abs_of_nonneg (sub_nonneg.2 hu), abs_of_nonneg (sub_nonneg.2 (hv.trans hu))]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.2 hv), abs_of_nonpos (sub_nonpos.2 (hu.trans hv))]
      linarith
    · exact abs_nonneg _
  exact h2.trans h1

/-- Projection onto $[c_1, c_2]$ strictly improves squared distance to any $y \in [c_1, c_2]$:
$(p(x) - y)^2 + (x - p(x))^2 \le (x - y)^2$. -/
private lemma clamp_sq_sub_add_sq_le {c₁ c₂ x y : ℝ} (hc : c₁ ≤ c₂)
    (hy₁ : c₁ ≤ y) (hy₂ : y ≤ c₂) :
    (max c₁ (min c₂ x) - y) ^ 2 + (x - max c₁ (min c₂ x)) ^ 2 ≤ (x - y) ^ 2 := by
  rcases le_total x c₁ with h1 | h1
  · have hm : max c₁ (min c₂ x) = c₁ := by
      rw [min_eq_right (h1.trans hc), max_eq_left h1]
    rw [hm]
    nlinarith [mul_nonneg (sub_nonneg.2 hy₁) (sub_nonneg.2 h1)]
  · rcases le_total x c₂ with h2 | h2
    · have hm : max c₁ (min c₂ x) = x := by
        rw [min_eq_right h2, max_eq_right h1]
      rw [hm]; simp
    · have hm : max c₁ (min c₂ x) = c₂ := by
        rw [min_eq_left h2, max_eq_right hc]
      rw [hm]
      nlinarith [mul_nonneg (sub_nonneg.2 hy₂) (sub_nonneg.2 h2)]

private lemma nonlocalEnergy_integrable_prod {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) (w : Lp ℝ 2 ν) :
    Integrable (fun p : Ω × Ω ↦ (w p.2 - w p.1) ^ 2 * γ p.1 p.2) (ν.prod ν) := by
  have hdiff : MemLp (fun p : Ω × Ω ↦ w p.2 - w p.1) 2 (ν.prod ν) :=
    ((Lp.memLp w).comp_snd ν).sub ((Lp.memLp w).comp_fst ν)
  have hmul : MemLp (fun p : Ω × Ω ↦ (w p.2 - w p.1) * γ p.1 p.2) 2 (ν.prod ν) :=
    (hγ.memLp_top.mul hdiff).ae_eq (.of_forall fun p ↦ by
      change γ p.1 p.2 * (w p.2 - w p.1) = (w p.2 - w p.1) * γ p.1 p.2
      ring)
  exact (hmul.integrable_mul hdiff).congr (.of_forall fun p ↦ by
    change ((w p.2 - w p.1) * γ p.1 p.2) * (w p.2 - w p.1) = _
    ring)

omit [IsFiniteMeasure ν] in
private lemma l2_sub_norm_sq_eq_integral (a b : Lp ℝ 2 ν) :
    ‖a - b‖ ^ 2 = ∫ x, (a x - b x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub a b] with x hx
  rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]

omit [IsFiniteMeasure ν] in
private lemma l2_sub_sq_integrable (a b : Lp ℝ 2 ν) :
    Integrable (fun x ↦ (a x - b x) ^ 2) ν := by
  simpa [sq] using (L2.integrable_inner (𝕜 := ℝ) (a - b) (a - b)).congr
    (by
      filter_upwards [Lp.coeFn_sub a b] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, Pi.sub_apply])

/-- Lower-level essential boundedness (maximum principle): if $c_1 \le f \le c_2$ almost
everywhere for constants $c_1 \le c_2$, then the unique lower-level solution $u(\lambda)$ satisfies
$c_1 \le u \le c_2$ almost everywhere. -/
theorem lowerLevelSol_mem_Icc_ae {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (f : Lp ℝ 2 ν)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hf₁ : ∀ᵐ x ∂ν, c₁ ≤ f x) (hf₂ : ∀ᵐ x ∂ν, f x ≤ c₂) :
    (∀ᵐ x ∂ν, c₁ ≤ lowerLevelSol ν hγ hμ hlam f x) ∧
      (∀ᵐ x ∂ν, lowerLevelSol ν hγ hμ hlam f x ≤ c₂) := by
  set u := lowerLevelSol ν hγ hμ hlam f
  let clampFun : Ω → ℝ := fun x ↦ max c₁ (min c₂ (u x))
  have hclamp_meas : AEStronglyMeasurable clampFun ν :=
    ((continuous_const.max (continuous_const.min continuous_id))).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
  have hclamp_mem : MemLp clampFun 2 ν :=
    memLp_of_bounded (.of_forall fun x ↦ ⟨le_max_left _ _, by
      rcases le_total c₁ (min c₂ (u x)) with h | h
      · rw [max_eq_right h]; exact min_le_left _ _
      · rw [max_eq_left h]; exact hc⟩) hclamp_meas 2
  let uClamp : Lp ℝ 2 ν := hclamp_mem.toLp clampFun
  have huClamp_ae : (uClamp : Ω → ℝ) =ᵐ[ν] clampFun := MemLp.coeFn_toLp hclamp_mem
  have huClamp_prod :
      (fun p : Ω × Ω ↦ (uClamp p.2 - uClamp p.1) ^ 2 * γ p.1 p.2) =ᵐ[ν.prod ν]
        fun p : Ω × Ω ↦ (clampFun p.2 - clampFun p.1) ^ 2 * γ p.1 p.2 := by
    have h1 : (fun p : Ω × Ω ↦ uClamp p.1) =ᵐ[ν.prod ν] fun p : Ω × Ω ↦ clampFun p.1 := by
      have hm : Measure.map Prod.fst (ν.prod ν) = (ν Set.univ) • ν := by simp
      exact ae_of_ae_map measurable_fst.aemeasurable
        (by rw [hm]; exact Measure.ae_smul_measure huClamp_ae _)
    have h2 : (fun p : Ω × Ω ↦ uClamp p.2) =ᵐ[ν.prod ν] fun p : Ω × Ω ↦ clampFun p.2 := by
      have hm : Measure.map Prod.snd (ν.prod ν) = (ν Set.univ) • ν := by simp
      exact ae_of_ae_map measurable_snd.aemeasurable
        (by rw [hm]; exact Measure.ae_smul_measure huClamp_ae _)
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  have hR_int := nonlocalEnergy_integrable_prod ν hγ u
  have hRc_int := nonlocalEnergy_integrable_prod ν hγ uClamp
  have hR_le : nonlocalEnergy ν γ uClamp ≤ nonlocalEnergy ν γ u := by
    rw [nonlocalEnergy, nonlocalEnergy, integral_congr_ae huClamp_prod]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine integral_mono_ae (hRc_int.congr huClamp_prod) hR_int (.of_forall fun p ↦ ?_)
    refine mul_le_mul_of_nonneg_right ?_ (hγ.nonneg p.1 p.2)
    have h := abs_clamp_sub_clamp_le c₁ c₂ (u p.2) (u p.1)
    rw [← sq_abs (clampFun p.2 - clampFun p.1), ← sq_abs (u p.2 - u p.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hnorm_le : ‖uClamp - f‖ ^ 2 + ‖u - uClamp‖ ^ 2 ≤ ‖u - f‖ ^ 2 := by
    have hIntA := l2_sub_sq_integrable ν uClamp f
    have hIntB := l2_sub_sq_integrable ν u uClamp
    have hIntC := l2_sub_sq_integrable ν u f
    rw [l2_sub_norm_sq_eq_integral ν uClamp f, l2_sub_norm_sq_eq_integral ν u uClamp,
      l2_sub_norm_sq_eq_integral ν u f, ← integral_add hIntA hIntB]
    refine integral_mono_ae (hIntA.add hIntB) hIntC ?_
    filter_upwards [huClamp_ae, hf₁, hf₂] with x hx h1 h2
    rw [hx]
    exact clamp_sq_sub_add_sq_le hc h1 h2
  have hE_le :
      denoisingEnergy ν γ μParam lam f uClamp + (lam / 2) * ‖u - uClamp‖ ^ 2 ≤
        denoisingEnergy ν γ μParam lam f u := by
    rw [denoisingEnergy, denoisingEnergy]
    nlinarith [mul_le_mul_of_nonneg_left hR_le hμ,
      mul_le_mul_of_nonneg_left hnorm_le (half_pos hlam).le]
  have hu_eq : uClamp = u := by
    by_contra hne
    have hlt := lowerLevelSol_unique_minimizer ν hγ hμ hlam f uClamp hne
    have hnn : 0 ≤ (lam / 2) * ‖u - uClamp‖ ^ 2 := mul_nonneg (half_pos hlam).le (sq_nonneg _)
    linarith
  have hu_ae : (u : Ω → ℝ) =ᵐ[ν] clampFun := by
    have heq : (u : Ω → ℝ) =ᵐ[ν] (uClamp : Ω → ℝ) := by
      rw [hu_eq]
    exact heq.trans huClamp_ae
  refine ⟨hu_ae.mono fun x hx ↦ ?_, hu_ae.mono fun x hx ↦ ?_⟩
  · rw [hx]; exact le_max_left _ _
  · rw [hx]
    change max c₁ (min c₂ (u x)) ≤ c₂
    rcases le_total c₁ (min c₂ (u x)) with h | h
    · rw [max_eq_right h]; exact min_le_left _ _
    · rw [max_eq_left h]; exact hc

/-- Euclidean/Hilbert projection onto the compact interval $[\Lambda_{\min}, \Lambda_{\max}]$. -/
def projInterval (Λmin Λmax x : ℝ) : ℝ :=
  max Λmin (min Λmax x)

/-- Definitional unfolding lemma for `projInterval`. -/
lemma projInterval_def (Λmin Λmax x : ℝ) :
    projInterval Λmin Λmax x = max Λmin (min Λmax x) :=
  rfl

/-- Nearest-point variational inequality characterization of `projInterval`:
for $\Lambda_{\min} \le \Lambda_{\max}$ and $\lambda \in [\Lambda_{\min}, \Lambda_{\max}]$,
`projInterval Λmin Λmax (lam + c * g) = lam` for all $c > 0$ if and only if
$g \cdot (l - \lambda) \le 0$ for all $l \in [\Lambda_{\min}, \Lambda_{\max}]$. -/
theorem projInterval_eq_self_iff {Λmin Λmax lam g : ℝ} (hΛ : Λmin ≤ Λmax)
    (hlam : lam ∈ Set.Icc Λmin Λmax) :
    (∀ c > 0, projInterval Λmin Λmax (lam + c * g) = lam) ↔
      ∀ l ∈ Set.Icc Λmin Λmax, g * (l - lam) ≤ 0 := by
  constructor
  · intro hp l hl
    have h1 := hp 1 one_pos
    rw [projInterval, one_mul] at h1
    rcases lt_trichotomy g 0 with hg | rfl | hg
    · have hle : lam ≤ l := by
        by_contra hlt
        push Not at hlt
        have hmin : min Λmax (lam + g) = lam + g := min_eq_right (by linarith [hlam.2])
        rw [hmin] at h1
        have hmax : max Λmin (lam + g) = Λmin := by
          rcases le_total Λmin (lam + g) with hm | hm
          · rw [max_eq_right hm] at h1; linarith
          · exact max_eq_left hm
        rw [hmax] at h1
        linarith [hl.1]
      exact mul_nonpos_of_nonpos_of_nonneg hg.le (sub_nonneg.2 hle)
    · simp
    · have hle : l ≤ lam := by
        by_contra hlt
        push Not at hlt
        have hmax : max Λmin (min Λmax (lam + g)) = min Λmax (lam + g) := by
          rw [max_eq_right]
          exact le_min hΛ (by linarith [hlam.1])
        rw [hmax] at h1
        rcases le_total Λmax (lam + g) with hm | hm
        · rw [min_eq_left hm] at h1; linarith [hl.2]
        · rw [min_eq_right hm] at h1; linarith
      exact mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.2 hle)
  · intro hvar c hc
    rw [projInterval]
    rcases lt_trichotomy g 0 with hg | rfl | hg
    · have hmin : min Λmax (lam + c * g) = lam + c * g :=
        min_eq_right (by nlinarith [hlam.2])
      have hlam_eq : lam = Λmin := by
        by_contra hne
        have hlt : Λmin < lam := lt_of_le_of_ne hlam.1 (Ne.symm hne)
        have hbad := hvar Λmin ⟨le_rfl, hΛ⟩
        nlinarith
      rw [hmin, hlam_eq, max_eq_left (by nlinarith)]
    · rw [mul_zero, add_zero, min_eq_right hlam.2, max_eq_right hlam.1]
    · have hlam_eq : lam = Λmax := by
        by_contra hne
        have hlt : lam < Λmax := lt_of_le_of_ne hlam.2 hne
        have hbad := hvar Λmax ⟨hΛ, le_rfl⟩
        nlinarith
      rw [hlam_eq, min_eq_left (by nlinarith), max_eq_right hΛ]

/-- Lipschitz and resolvent identity for `lowerLevelSol`:
$A(\lambda') (u(\lambda') - u(\lambda)) = (\lambda' - \lambda) (f - u(\lambda))$. -/
private lemma nonlocalSystemOp_lowerLevelSol_diff {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) {μParam lam lam' : ℝ} (hμ : 0 ≤ μParam)
    (hlam : 0 < lam) (hlam' : 0 < lam') (f : Lp ℝ 2 ν) :
    nonlocalSystemOp ν hγ μParam lam'
        (lowerLevelSol ν hγ hμ hlam' f - lowerLevelSol ν hγ hμ hlam f) =
      (lam' - lam) • (f - lowerLevelSol ν hγ hμ hlam f) := by
  have hu := lowerLevelSol_eq ν hγ hμ hlam f
  have hu' := lowerLevelSol_eq ν hγ hμ hlam' f
  rw [map_sub, hu']
  have hshift :
      nonlocalSystemOp ν hγ μParam lam' (lowerLevelSol ν hγ hμ hlam f) =
        nonlocalSystemOp ν hγ μParam lam (lowerLevelSol ν hγ hμ hlam f) +
          (lam' - lam) • lowerLevelSol ν hγ hμ hlam f := by
    simp only [nonlocalSystemOp_apply, sub_smul]
    abel
  rw [hshift, hu]
  simp only [smul_sub, sub_smul]
  abel

/-- Fréchet differentiability (and continuity) of $\lambda \mapsto u(\lambda)$ on $(0, \infty)$:
`HasDerivAt (fun l ↦ if hl : 0 < l then lowerLevelSol ... else 0) u' lam` where
`A(lam) u' = f - u(lam)`. -/
theorem lowerLevelSol_hasDerivAt {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (f : Lp ℝ 2 ν) :
    ∃ u' : Lp ℝ 2 ν,
      nonlocalSystemOp ν hγ μParam lam u' = f - lowerLevelSol ν hγ hμ hlam f ∧
      HasDerivAt (fun l ↦ if hl : 0 < l then lowerLevelSol ν hγ hμ hl f else 0) u' lam := by
  obtain ⟨u', hu', _⟩ :=
    existsUnique_nonlocalSystemOp ν hγ hμ hlam (f - lowerLevelSol ν hγ hμ hlam f)
  refine ⟨u', hu', ?_⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have hmem : Set.Ioi (lam / 2) ∈ 𝓝[≠] lam :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (half_lt_self hlam))
  have hbound :
      ∀ᶠ l in 𝓝[≠] lam,
        ‖slope (fun l ↦ if hl : 0 < l then lowerLevelSol ν hγ hμ hl f else 0) lam l - u'‖ ≤
          |l - lam| * (2 * ‖u'‖ / lam) := by
    filter_upwards [hmem, self_mem_nhdsWithin] with l hl hne
    have hl2 : lam / 2 < l := hl
    have hlt : 0 < l := lt_trans (half_pos hlam) hl2
    rw [slope_def_module,
      show (if hl' : 0 < l then lowerLevelSol ν hγ hμ hl' f else 0) =
        lowerLevelSol ν hγ hμ hlt f from dite_eq_left hlt,
      show (if hl' : 0 < lam then lowerLevelSol ν hγ hμ hl' f else 0) =
        lowerLevelSol ν hγ hμ hlam f from dite_eq_left hlam]
    have hdiff := nonlocalSystemOp_lowerLevelSol_diff ν hγ hμ hlam hlt f
    set w := lowerLevelSol ν hγ hμ hlt f - lowerLevelSol ν hγ hμ hlam f
    have hAw :
        nonlocalSystemOp ν hγ μParam l (w - (l - lam) • u') = -(l - lam) ^ 2 • u' := by
      have hsplit :
          nonlocalSystemOp ν hγ μParam l ((l - lam) • u') =
            (l - lam) • nonlocalSystemOp ν hγ μParam lam u' + (l - lam) ^ 2 • u' := by
        rw [map_smul, nonlocalSystemOp_apply, nonlocalSystemOp_apply]
        simp only [smul_add, smul_smul]
        have heq : (l - lam) * l = (l - lam) * lam + (l - lam) ^ 2 := by ring
        rw [heq, add_smul]
        abel
      rw [map_sub, hdiff, hsplit, hu']
      change (l - lam) • (f - lowerLevelSol ν hγ hμ hlam f) -
        ((l - lam) • (f - lowerLevelSol ν hγ hμ hlam f) + (l - lam) ^ 2 • u') =
        -((l - lam) ^ 2) • u'
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
    have hnorm := mul_norm_le_norm_nonlocalSystemOp ν hγ hμ (lam := l) (w - (l - lam) • u')
    rw [hAw, norm_smul, Real.norm_eq_abs, abs_neg, abs_sq] at hnorm
    have hne' : l - lam ≠ 0 := sub_ne_zero.2 hne
    have hinv : ‖(l - lam)⁻¹ • w - u'‖ = |l - lam|⁻¹ * ‖w - (l - lam) • u'‖ := by
      have hw : (l - lam)⁻¹ • w - u' = (l - lam)⁻¹ • (w - (l - lam) • u') := by
        simp only [w, smul_sub, inv_smul_smul₀ hne']
      rw [hw, norm_smul, Real.norm_eq_abs, abs_inv]
    change ‖(l - lam)⁻¹ • w - u'‖ ≤ _
    rw [hinv]
    have hle1 : ‖w - (l - lam) • u'‖ ≤ (l - lam) ^ 2 * ‖u'‖ / l :=
      (le_div_iff₀ hlt).2 (by simpa [mul_comm] using hnorm)
    have hdiv : |l - lam|⁻¹ * ((l - lam) ^ 2 * ‖u'‖ / l) = |l - lam| * (‖u'‖ / l) := by
      have hsq : |l - lam|⁻¹ * (l - lam) ^ 2 = |l - lam| := by
        rw [← sq_abs (l - lam), sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hne'), one_mul]
      rw [mul_div_assoc, ← mul_assoc, hsq]
    have hrec : ‖u'‖ / l ≤ 2 * ‖u'‖ / lam := by
      have hdiv_le : ‖u'‖ / l ≤ ‖u'‖ / (lam / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hl2.le
      exact (show ‖u'‖ / (lam / 2) = 2 * ‖u'‖ / lam by ring) ▸ hdiv_le
    calc
      |l - lam|⁻¹ * ‖w - (l - lam) • u'‖ ≤ |l - lam|⁻¹ * ((l - lam) ^ 2 * ‖u'‖ / l) :=
        mul_le_mul_of_nonneg_left hle1 (inv_nonneg.2 (abs_nonneg _))
      _ = |l - lam| * (‖u'‖ / l) := hdiv
      _ ≤ |l - lam| * (2 * ‖u'‖ / lam) := mul_le_mul_of_nonneg_left hrec (abs_nonneg _)
  have hlim : Tendsto (fun l ↦ |l - lam| * (2 * ‖u'‖ / lam)) (𝓝[≠] lam) (𝓝 0) := by
    have hsub : Tendsto (fun l ↦ |l - lam|) (𝓝[≠] lam) (𝓝 0) := by
      have hc : Continuous (fun l : ℝ ↦ |l - lam|) :=
        continuous_abs.comp (continuous_id.sub continuous_const)
      simpa using (hc.continuousWithinAt (s := {lam}ᶜ) (x := lam)).tendsto
    simpa using hsub.mul_const (2 * ‖u'‖ / lam)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbound hlim

end ContinuousBilevel

end Papers.arxiv_2407_06834

end
