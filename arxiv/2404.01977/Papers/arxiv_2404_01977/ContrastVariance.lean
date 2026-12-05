module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01977.Assumptions
public import Papers.arxiv_2404_01977.PopulationCLT
public import Papers.arxiv_2404_01977.SandwichConsistency
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-!
# Contrast Variance and Truncated Variance Estimator Consistency

Formalization of the linear-contrast weight vector, population contrast variance, truncated
plug-in contrast variance estimator, uniform two-sided positive variance
bounds, and consistency in probability from Section 3 of Jing Lei, Kehui Chen, and Haeun Moon,
"Least Squares Inference for Data with Network Dependency" (`arXiv:2404.01977v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_01977.contrastWeightVec`: contrast weight vector
  $\gamma_a = \sqrt{n} X (X^{\mathsf{T}} X)^{-1} a$.
- `Papers.arxiv_2404_01977.popContrastVar`,
  `Papers.arxiv_2404_01977.popContrastVar_eq_quadForm`: population contrast variance
  $\sigma_a^2 = n a^{\mathsf{T}} (X^{\mathsf{T}} X)^{-1} (X^{\mathsf{T}} \Sigma X)
  (X^{\mathsf{T}} X)^{-1} a = \gamma_a^{\mathsf{T}} \Sigma \gamma_a$.
- `Papers.arxiv_2404_01977.empContrastVar`,
  `Papers.arxiv_2404_01977.empContrastVar_eq_sandwich`,
  `Papers.arxiv_2404_01977.measurable_empContrastVar`: truncated contrast variance estimator
  $\hat{\sigma}_a^2(m)$, exact identity via `sandwichMatrix`, and measurability.
- `Papers.arxiv_2404_01977.popContrastVar_pos_bounds`: uniform positive lower and upper
  bounds on $\sigma_{a,n}^2$ for $n \ge 1$ and $a \ne 0$.
- `Papers.arxiv_2404_01977.tendstoInMeasure_empContrastVar_sub_popContrastVar`: consistency
  in probability $|\hat{\sigma}_{a,n}^2(m_n) - \sigma_{a,n}^2| \to_P 0$ along $m_n = C \log n$.

## Source correspondence

From `OLSnetwork.tex` (`arXiv:2404.01977v1`), Section 3
(lines 359--366 and 404--408):

- `\label{eq:var_a}` variance components: `contrastWeightVec`, `popContrastVar`,
  `popContrastVar_eq_quadForm`, `empContrastVar`, `empContrastVar_eq_sandwich`,
  `popContrastVar_pos_bounds`, `tendstoInMeasure_empContrastVar_sub_popContrastVar`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2404_01977

section ContrastVariance

/-- Contrast weight vector $\gamma_a = \sqrt{n} X (X^{\mathsf{T}} X)^{-1} a \in \mathbb{R}^n$. -/
noncomputable def contrastWeightVec {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (a : Fin p → ℝ) : Fin n → ℝ :=
  Real.sqrt n • (X *ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ a))

lemma contrastWeightVec_def {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (a : Fin p → ℝ) :
    contrastWeightVec X a =
      Real.sqrt n • (X *ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ a)) := rfl

@[simp, grind =]
theorem contrastWeightVec_apply {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (a : Fin p → ℝ) (i : Fin n) :
    contrastWeightVec X a i =
      Real.sqrt n * (X *ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ a)) i := rfl

/-- Asymptotic population variance of $\sqrt{n} a^{\mathsf{T}}(\hat{\beta}_n - \beta)$:
$\sigma_a^2 = n a^{\mathsf{T}} (X_n^{\mathsf{T}} X_n)^{-1}
(X_n^{\mathsf{T}} \Sigma_n X_n) (X_n^{\mathsf{T}} X_n)^{-1} a$. -/
noncomputable def popContrastVar {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (ε : ∀ k, Ω k → Fin k → ℝ) (n : ℕ) (a : Fin p → ℝ) : ℝ :=
  (n : ℝ) * (a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ *
    ((X n)ᵀ * covMatrix P ε n * X n) *
    (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a))

lemma popContrastVar_def {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (ε : ∀ k, Ω k → Fin k → ℝ) (n : ℕ) (a : Fin p → ℝ) :
    popContrastVar P X ε n a =
      (n : ℝ) * (a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ *
        ((X n)ᵀ * covMatrix P ε n * X n) *
        (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a)) := rfl

private lemma mulVec_dotProduct {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin k → ℝ) (y : Fin m → ℝ) :
    (A *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma gramMatrix_transpose_eq {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (ProbabilityTheory.gramMatrix X)ᵀ = ProbabilityTheory.gramMatrix X := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eq]

private lemma inv_gramMatrix_transpose_eq {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    ((ProbabilityTheory.gramMatrix X)⁻¹)ᵀ = (ProbabilityTheory.gramMatrix X)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose_eq X]

/-- Equivalence $\sigma_a^2 = \gamma_a^{\mathsf{T}} \Sigma \gamma_a$ between the matrix
sandwich formula and the contrast-weighted covariance quadratic form. -/
theorem popContrastVar_eq_quadForm {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (ε : ∀ k, Ω k → Fin k → ℝ) (n : ℕ) (a : Fin p → ℝ) :
    popContrastVar P X ε n a =
      contrastWeightVec (X n) a ⬝ᵥ (covMatrix P ε n *ᵥ contrastWeightVec (X n) a) := by
  set u : Fin p → ℝ := (ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ a
  have hQuad : contrastWeightVec (X n) a ⬝ᵥ (covMatrix P ε n *ᵥ contrastWeightVec (X n) a) =
      (n : ℝ) * ((X n *ᵥ u) ⬝ᵥ (covMatrix P ε n *ᵥ (X n *ᵥ u))) := by
    simp only [contrastWeightVec_def, u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hInner : (X n *ᵥ u) ⬝ᵥ (covMatrix P ε n *ᵥ (X n *ᵥ u)) =
      u ⬝ᵥ (((X n)ᵀ * covMatrix P ε n * X n) *ᵥ u) := by
    calc (X n *ᵥ u) ⬝ᵥ (covMatrix P ε n *ᵥ (X n *ᵥ u))
        = u ⬝ᵥ ((X n)ᵀ *ᵥ (covMatrix P ε n *ᵥ (X n *ᵥ u))) :=
          mulVec_dotProduct (X n) u (covMatrix P ε n *ᵥ (X n *ᵥ u))
      _ = u ⬝ᵥ (((X n)ᵀ * covMatrix P ε n * X n) *ᵥ u) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hOuter : u ⬝ᵥ (((X n)ᵀ * covMatrix P ε n * X n) *ᵥ u) =
      a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ *
        ((X n)ᵀ * covMatrix P ε n * X n) *
        (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a) := by
    calc u ⬝ᵥ (((X n)ᵀ * covMatrix P ε n * X n) *ᵥ u)
        = a ⬝ᵥ ((((ProbabilityTheory.gramMatrix (X n))⁻¹)ᵀ *
            ((X n)ᵀ * covMatrix P ε n * X n) *
            (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a) := by
          dsimp [u]
          rw [mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ *
            ((X n)ᵀ * covMatrix P ε n * X n) *
            (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a) := by
          rw [inv_gramMatrix_transpose_eq]
  rw [popContrastVar_def, hQuad, hInner, hOuter]

/-- Truncated empirical variance estimator $\hat{\sigma}_a^2(m) =
\sum_i \sum_{j : d(i, j) \le m} \gamma_{a,i} \gamma_{a,j} \hat{\epsilon}_i \hat{\epsilon}_j$
for a linear contrast $a^{\mathsf{T}} \beta$. -/
noncomputable def empContrastVar {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
    contrastWeightVec (X n) a i * contrastWeightVec (X n) a j *
      ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) i *
      ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) j

lemma empContrastVar_def {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) :
    empContrastVar d X Y m a ω =
      ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
        contrastWeightVec (X n) a i * contrastWeightVec (X n) a j *
          ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) i *
          ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) j := rfl

/-- Exact algebraic equivalence $\hat{\sigma}_a^2(m) = n a^{\mathsf{T}} (X^{\mathsf{T}} X)^{-1}
\widehat{X^{\mathsf{T}} \Sigma X}(m) (X^{\mathsf{T}} X)^{-1} a$ linking `empContrastVar`
with `sandwichMatrix`. -/
theorem empContrastVar_eq_sandwich {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) :
    empContrastVar d X Y m a ω =
      (n : ℝ) * (a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ *
        sandwichMatrix d X Y n m ω *
        (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a)) := by
  set u : Fin p → ℝ := (ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ a
  set res : Fin n → ℝ := ProbabilityTheory.multipleOlsResidual (X n) (Y n ω)
  have hRhs : (n : ℝ) * (a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ *
        sandwichMatrix d X Y n m ω *
        (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a)) =
      (n : ℝ) * (u ⬝ᵥ (sandwichMatrix d X Y n m ω *ᵥ u)) := by
    congr 1; symm
    calc u ⬝ᵥ (sandwichMatrix d X Y n m ω *ᵥ u)
        = a ⬝ᵥ ((((ProbabilityTheory.gramMatrix (X n))⁻¹)ᵀ *
            sandwichMatrix d X Y n m ω *
            (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a) := by
          dsimp [u]
          rw [mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ *
            sandwichMatrix d X Y n m ω *
            (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a) := by
          rw [inv_gramMatrix_transpose_eq]
  rw [hRhs, empContrastVar_def]
  have hLhs : (∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
        contrastWeightVec (X n) a i * contrastWeightVec (X n) a j * res i * res j) =
      (n : ℝ) * ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
        (X n *ᵥ u) i * (X n *ᵥ u) j * res i * res j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [contrastWeightVec_apply, u]
    calc Real.sqrt n * (X n *ᵥ u) i * (Real.sqrt n * (X n *ᵥ u) j) * res i * res j
        = (Real.sqrt n * Real.sqrt n) * ((X n *ᵥ u) i * (X n *ᵥ u) j * res i * res j) := by ring
      _ = (n : ℝ) * ((X n *ᵥ u) i * (X n *ᵥ u) j * res i * res j) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [hLhs]
  congr 1
  have hExpand : u ⬝ᵥ (sandwichMatrix d X Y n m ω *ᵥ u) =
      ∑ r : Fin p, ∑ s : Fin p, u r * u s * sandwichMatrix d X Y n m ω r s := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hExpand]
  simp_rw [sandwichMatrix_apply, Finset.mul_sum]
  calc ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
        (X n *ᵥ u) i * (X n *ᵥ u) j * res i * res j
      = ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
          ∑ r : Fin p, ∑ s : Fin p, u r * u s * (X n i r * X n j s * res i * res j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ i : Fin n, ∑ r : Fin p, ∑ s : Fin p, ∑ j ∈ neighborhoodBall (d n) m i,
          u r * u s * (X n i r * X n j s * res i * res j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    _ = ∑ r : Fin p, ∑ s : Fin p, ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
          u r * u s * (X n i r * X n j s * res i * res j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm

/-- Measurability of `empContrastVar` when coordinates of `Y n` are measurable. -/
theorem measurable_empContrastVar {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    {Y : ∀ k, Ω k → Fin k → ℝ} (n : ℕ) (hY : ∀ i, Measurable (fun ω ↦ Y n ω i))
    (m : ℝ≥0∞) (a : Fin p → ℝ) :
    Measurable (empContrastVar (n := n) d X Y m a) := by
  have hEq : empContrastVar (n := n) d X Y m a = fun ω ↦ (n : ℝ) *
      (a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ *
        sandwichMatrix d X Y n m ω *
        (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a)) :=
    funext (empContrastVar_eq_sandwich d X Y m a)
  rw [hEq]
  have hCont : Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦ (n : ℝ) *
      (a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ * S *
        (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a))) := by
    have hMat : Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦
        ((ProbabilityTheory.gramMatrix (X n))⁻¹ * S *
          (ProbabilityTheory.gramMatrix (X n))⁻¹) *ᵥ a) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mulVec
        continuous_const
    exact continuous_const.mul (continuous_const.dotProduct hMat)
  exact hCont.measurable.comp (measurable_sandwichMatrix d X n hY m)

private lemma scaled_inv_gram_dotProduct_bounds {p n : ℕ}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {X : ∀ k, Matrix (Fin k) (Fin p) ℝ} {ε : ∀ k, Ω k → Fin k → ℝ} {c lamMin : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hlam : 0 < lamMin) (hB : IsBoundedDesignAndMoment P X ε c)
    (hGramLo : ∀ v : Fin p → ℝ,
      lamMin * (v ⬝ᵥ v) ≤ (n : ℝ)⁻¹ * (v ⬝ᵥ (ProbabilityTheory.gramMatrix (X n) *ᵥ v)))
    {a : Fin p → ℝ} (ha : a ≠ 0) :
    let v : Fin p → ℝ := ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ a
    0 < (a ⬝ᵥ a) / ((p : ℝ) ^ 2 * c ^ 4) ∧
      (a ⬝ᵥ a) / ((p : ℝ) ^ 2 * c ^ 4) ≤ v ⬝ᵥ v ∧
      v ⬝ᵥ v ≤ lamMin⁻¹ ^ 2 * (a ⬝ᵥ a) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let G : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X n)
  let v : Fin p → ℝ := G⁻¹ *ᵥ a
  have hGram_pd : (ProbabilityTheory.gramMatrix (X n)).PosDef :=
    gramMatrix_posDef_of_isBoundedDesignAndMoment hn hc hB
  have hG_pd : G.PosDef := hGram_pd.smul (inv_pos.mpr hnPos)
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  have hGv : G *ᵥ v = a := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG_unit, Matrix.one_mulVec]
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp ha
  have haPos : 0 < a ⬝ᵥ a :=
    Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (a k)) ⟨r₀, Finset.mem_univ r₀, mul_self_pos.mpr hr₀⟩
  have hpPos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fin.pos r₀)
  have hG_entry : ∀ r s : Fin p, |G r s| ≤ c ^ 2 := fun r s ↦ by
    have hGramEntry : ProbabilityTheory.gramMatrix (X n) r s =
        ∑ i : Fin n, X n i r * X n i s := by
      simp [ProbabilityTheory.gramMatrix_apply]
    calc |G r s| = (n : ℝ)⁻¹ * |ProbabilityTheory.gramMatrix (X n) r s| := by
          simp only [G, Matrix.smul_apply, smul_eq_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hnPos)]
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X n i r * X n i s| := by
          rw [hGramEntry]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr hnPos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, c ^ 2 := by
          gcongr with i _
          rw [abs_mul, sq]
          exact mul_le_mul (hB.abs_design_le n i r) (hB.abs_design_le n i s) (abs_nonneg _) hc.le
      _ = c ^ 2 := by simp [hnPos.ne']
  have ha_le_v : a ⬝ᵥ a ≤ (p : ℝ) ^ 2 * c ^ 4 * (v ⬝ᵥ v) := by
    have hCoord : ∀ r : Fin p, (a r) ^ 2 ≤ (p : ℝ) * c ^ 4 * (v ⬝ᵥ v) := fun r ↦ by
      have hAr : a r = ∑ s : Fin p, G r s * v s := by
        rw [← hGv]; simp [Matrix.mulVec, dotProduct]
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
        (fun s ↦ G r s) v
      have hSumG : ∑ s : Fin p, G r s ^ 2 ≤ (p : ℝ) * c ^ 4 := by
        calc ∑ s : Fin p, G r s ^ 2 ≤ ∑ _s : Fin p, c ^ 4 := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              have h2 := pow_le_pow_left₀ (abs_nonneg _) (hG_entry r s) 2
              simpa [sq_abs] using h2.trans_eq (by ring)
          _ = (p : ℝ) * c ^ 4 := by simp
      calc (a r) ^ 2 = (∑ s : Fin p, G r s * v s) ^ 2 := by rw [hAr]
        _ ≤ (∑ s : Fin p, G r s ^ 2) * (v ⬝ᵥ v) := by
            simpa only [dotProduct, sq] using hCS
        _ ≤ ((p : ℝ) * c ^ 4) * (v ⬝ᵥ v) :=
            mul_le_mul_of_nonneg_right hSumG (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        _ = (p : ℝ) * c ^ 4 * (v ⬝ᵥ v) := by ring
    calc a ⬝ᵥ a = ∑ r : Fin p, (a r) ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _r : Fin p, (p : ℝ) * c ^ 4 * (v ⬝ᵥ v) := Finset.sum_le_sum fun r _ ↦ hCoord r
      _ = (p : ℝ) ^ 2 * c ^ 4 * (v ⬝ᵥ v) := by simp; ring
  have hv_le_a : v ⬝ᵥ v ≤ lamMin⁻¹ ^ 2 * (a ⬝ᵥ a) := by
    have hLo : lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ a := by
      have h1 := hGramLo v
      have hGdot : v ⬝ᵥ (G *ᵥ v) =
          (n : ℝ)⁻¹ * (v ⬝ᵥ (ProbabilityTheory.gramMatrix (X n) *ᵥ v)) := by
        simp [G, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [← hGdot, hGv] at h1
      exact h1
    have hCS : (v ⬝ᵥ a) ^ 2 ≤ (v ⬝ᵥ v) * (a ⬝ᵥ a) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v a
    have hSq : (lamMin * (v ⬝ᵥ v)) ^ 2 ≤ (v ⬝ᵥ v) * (a ⬝ᵥ a) :=
      (pow_le_pow_left₀ (mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
        hLo 2).trans hCS
    have hvPos : 0 < v ⬝ᵥ v := by
      have hDenPos : (0 : ℝ) < (p : ℝ) ^ 2 * c ^ 4 := by positivity
      exact lt_of_lt_of_le (div_pos haPos hDenPos) ((div_le_iff₀ hDenPos).mpr (by linarith))
    have h1 : lamMin ^ 2 * (v ⬝ᵥ v) ≤ a ⬝ᵥ a := by nlinarith
    calc v ⬝ᵥ v = lamMin⁻¹ ^ 2 * (lamMin ^ 2 * (v ⬝ᵥ v)) := by field_simp [hlam.ne']
      _ ≤ lamMin⁻¹ ^ 2 * (a ⬝ᵥ a) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  refine ⟨div_pos haPos (by positivity), (div_le_iff₀ (by positivity)).mpr ?_, hv_le_a⟩
  linarith

private lemma scaled_inv_gram_quad_eq {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) (hGram : (ProbabilityTheory.gramMatrix X).PosDef)
    (S : Matrix (Fin p) (Fin p) ℝ) (a : Fin p → ℝ) :
    let G : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix X
    let v : Fin p → ℝ := G⁻¹ *ᵥ a
    (n : ℝ) * (a ⬝ᵥ (((ProbabilityTheory.gramMatrix X)⁻¹ * ((n : ℝ) • S) *
      (ProbabilityTheory.gramMatrix X)⁻¹) *ᵥ a)) = v ⬝ᵥ (S *ᵥ v) := by
  intro G v
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hGramUnit : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    isUnit_iff_ne_zero.mpr hGram.det_pos.ne'
  have hG_pd : G.PosDef := hGram.smul (inv_pos.mpr hnPos)
  have hGUnit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  have hGramInv : (ProbabilityTheory.gramMatrix X)⁻¹ = (n : ℝ)⁻¹ • G⁻¹ := by
    have hEq : (n : ℝ) • G = ProbabilityTheory.gramMatrix X := smul_inv_smul₀ hnPos.ne' _
    have hProd : ((n : ℝ)⁻¹ • G⁻¹) * ProbabilityTheory.gramMatrix X = 1 := by
      rw [← hEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hnPos.ne',
        one_smul, Matrix.nonsing_inv_mul _ hGUnit]
    calc (ProbabilityTheory.gramMatrix X)⁻¹
        = 1 * (ProbabilityTheory.gramMatrix X)⁻¹ := (Matrix.one_mul _).symm
      _ = (((n : ℝ)⁻¹ • G⁻¹) * ProbabilityTheory.gramMatrix X) *
            (ProbabilityTheory.gramMatrix X)⁻¹ := by rw [hProd]
      _ = (n : ℝ)⁻¹ • G⁻¹ := Matrix.mul_nonsing_inv_cancel_right _ _ hGramUnit
  have hMat : (ProbabilityTheory.gramMatrix X)⁻¹ * ((n : ℝ) • S) *
      (ProbabilityTheory.gramMatrix X)⁻¹ = (n : ℝ)⁻¹ • (G⁻¹ * S * G⁻¹) := by
    rw [hGramInv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp [hnPos.ne']
  rw [hMat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hnPos.ne', one_mul]
  have hGInv_symm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hG_pd.isHermitian.eq]
  symm
  calc v ⬝ᵥ (S *ᵥ v)
      = a ⬝ᵥ (((G⁻¹)ᵀ * S * G⁻¹) *ᵥ a) := by
        dsimp [v]
        rw [mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = a ⬝ᵥ ((G⁻¹ * S * G⁻¹) *ᵥ a) := by rw [hGInv_symm]

/-- Uniform positive two-sided bounds on `popContrastVar P X ε n a` for `n ≥ 1` and `a ≠ 0`
under bounded design and error moments, exponential correlation decay, sub-exponential neighborhood
growth, and $2 c_1 < \log(\rho^{-1})$. -/
theorem popContrastVar_pos_bounds {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    {a : Fin p → ℝ} (ha : a ≠ 0) :
    ∃ σLo σHi : ℝ, 0 < σLo ∧ σLo ≤ σHi ∧
      ∀ n ≥ 1, σLo ≤ popContrastVar P X ε n a ∧ popContrastVar P X ε n a ≤ σHi := by
  obtain ⟨lamMin, hlamPos, hGramLo⟩ :=
    uniform_gram_lower_bound_of_assumptions hc hc₁ hρ hRate hd hB hD hN
  let σLo : ℝ := c⁻¹ * ((a ⬝ᵥ a) / ((p : ℝ) ^ 2 * c ^ 4))
  let σHi : ℝ := c * (lamMin⁻¹ ^ 2 * (a ⬝ᵥ a))
  have haPos : 0 < a ⬝ᵥ a := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp ha
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (a k))
      ⟨r₀, Finset.mem_univ r₀, mul_self_pos.mpr hr₀⟩
  obtain ⟨r₀, _⟩ := Function.ne_iff.mp ha
  have hpPos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fin.pos r₀)
  have hσLo_pos : 0 < σLo := by positivity
  have hBd : ∀ n ≥ 1, σLo ≤ popContrastVar P X ε n a ∧ popContrastVar P X ε n a ≤ σHi := by
    intro n hn
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let G : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X n)
    let M : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)
    let v : Fin p → ℝ := G⁻¹ *ᵥ a
    have hGram_pd : (ProbabilityTheory.gramMatrix (X n)).PosDef :=
      gramMatrix_posDef_of_isBoundedDesignAndMoment hn hc hB
    have hPopEq : popContrastVar P X ε n a = v ⬝ᵥ (M *ᵥ v) := by
      have hMEq : (X n)ᵀ * covMatrix P ε n * X n = (n : ℝ) • M :=
        (smul_inv_smul₀ hnPos.ne' _).symm
      rw [popContrastVar_def, hMEq]
      exact scaled_inv_gram_quad_eq (X n) hn hGram_pd M a
    have hLowM := (Matrix.le_iff.mp (hB.cov_loewner_lower hn)).dotProduct_mulVec_nonneg v
    have hUpM := (Matrix.le_iff.mp (hB.cov_loewner_upper hn)).dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hLowM hUpM
    have hMv : v ⬝ᵥ (M *ᵥ v) =
        (n : ℝ)⁻¹ * (v ⬝ᵥ (((X n)ᵀ * covMatrix P ε n * X n) *ᵥ v)) := by
      simp [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    obtain ⟨_, hvLo, hvHi⟩ := scaled_inv_gram_dotProduct_bounds hn hc hlamPos hB (hGramLo n hn) ha
    rw [hPopEq]
    constructor
    · calc σLo = c⁻¹ * ((a ⬝ᵥ a) / ((p : ℝ) ^ 2 * c ^ 4)) := rfl
        _ ≤ c⁻¹ * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_left hvLo (inv_pos.mpr hc).le
        _ ≤ v ⬝ᵥ (M *ᵥ v) := by linarith
    · calc v ⬝ᵥ (M *ᵥ v) ≤ c * (v ⬝ᵥ v) := by linarith
        _ ≤ c * (lamMin⁻¹ ^ 2 * (a ⬝ᵥ a)) := mul_le_mul_of_nonneg_left hvHi hc.le
        _ = σHi := rfl
  obtain ⟨hLo1, hHi1⟩ := hBd 1 le_rfl
  exact ⟨σLo, σHi, hσLo_pos, hLo1.trans hHi1, hBd⟩

/-- Consistency in probability of the truncated contrast variance estimator:
`|\hat{\sigma}_{a,n}^2(m_n) - \sigma_{a,n}^2| \to_P 0` under bounded design and error moments,
exponential correlation decay, sub-exponential neighborhood growth, and $2 c_1 < \log(\rho^{-1})$
with $m_n = C \log n$. -/
theorem tendstoInMeasure_empContrastVar_sub_popContrastVar
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε Y : ∀ n, Ω n → Fin n → ℝ} {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) (a : Fin p → ℝ) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω |
      δ ≤ |empContrastVar d X Y (truncRadius ρ c₁ n : ℝ≥0∞) a ω -
        popContrastVar P X ε n a|})
      atTop (𝓝 0) := by
  intro δ hδ
  by_cases ha : a = 0
  · subst ha
    have hZero : ∀ (n : ℕ) (ω : Ω n),
        empContrastVar d X Y (truncRadius ρ c₁ n : ℝ≥0∞) 0 ω -
          popContrastVar P X ε n 0 = 0 := by
      intro n ω
      rw [empContrastVar_eq_sandwich, popContrastVar_def]
      simp
    simp_rw [hZero, abs_zero]
    have hEmpty : ∀ n, {ω : Ω n | δ ≤ 0} = ∅ := fun n ↦
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_le_of_gt hδ h
    simp [hEmpty]
  obtain ⟨lamMin, hlamPos, hGramLo⟩ :=
    uniform_gram_lower_bound_of_assumptions hc hc₁ hρ hRate hd hB hD hN
  have hEntry := tendstoInMeasure_inv_nat_smul_sandwichMatrix_sub hc hc₁ hρ hRate hd hB hD hN hY
  have ha_nn : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  let B : ℝ := (p : ℝ) ^ 2 * lamMin⁻¹ ^ 2 * (a ⬝ᵥ a) + 1
  have hB_pos : 0 < B := by positivity
  let η : ℝ := δ / B
  have hη_pos : 0 < η := div_pos hδ hB_pos
  have hSum : Tendsto (fun n ↦ ∑ idx : Fin p × Fin p, (P n).real {ω |
      η ≤ |((n : ℝ)⁻¹ • sandwichMatrix d X Y n (truncRadius ρ c₁ n) ω) idx.1 idx.2 -
        ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)) idx.1 idx.2|}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin p × Fin p))
        fun idx _ ↦ hEntry idx.1 idx.2 η hη_pos
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hSum
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let G : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X n)
  let M : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)
  let Mhat : Ω n → Matrix (Fin p) (Fin p) ℝ :=
    fun ω ↦ (n : ℝ)⁻¹ • sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω
  let v : Fin p → ℝ := G⁻¹ *ᵥ a
  have hGram_pd : (ProbabilityTheory.gramMatrix (X n)).PosDef :=
    gramMatrix_posDef_of_isBoundedDesignAndMoment hn hc hB
  obtain ⟨_, _, hvHi⟩ := scaled_inv_gram_dotProduct_bounds hn hc hlamPos hB (hGramLo n hn) ha
  have hSumV : (∑ r : Fin p, |v r|) ^ 2 ≤ (p : ℝ) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) (fun _ ↦ (1 : ℝ))
        (fun r ↦ |v r|)
  have hSub : {ω | δ ≤ |empContrastVar d X Y (truncRadius ρ c₁ n : ℝ≥0∞) a ω -
        popContrastVar P X ε n a|} ⊆
      ⋃ idx : Fin p × Fin p, {ω | η ≤ |Mhat ω idx.1 idx.2 - M idx.1 idx.2|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists] at hω ⊢
    by_contra! hlt
    have hEmpEq : empContrastVar d X Y (truncRadius ρ c₁ n : ℝ≥0∞) a ω = v ⬝ᵥ (Mhat ω *ᵥ v) := by
      have hMat : sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω = (n : ℝ) • Mhat ω :=
        (smul_inv_smul₀ hnPos.ne' _).symm
      rw [empContrastVar_eq_sandwich, hMat]
      exact scaled_inv_gram_quad_eq (X n) hn hGram_pd (Mhat ω) a
    have hPopEq : popContrastVar P X ε n a = v ⬝ᵥ (M *ᵥ v) := by
      have hMat : (X n)ᵀ * covMatrix P ε n * X n = (n : ℝ) • M :=
        (smul_inv_smul₀ hnPos.ne' _).symm
      rw [popContrastVar_def, hMat]
      exact scaled_inv_gram_quad_eq (X n) hn hGram_pd M a
    have hDiffLe : |empContrastVar d X Y (truncRadius ρ c₁ n : ℝ≥0∞) a ω -
        popContrastVar P X ε n a| < δ := by
      rw [hEmpEq, hPopEq]
      have hQuadSub : v ⬝ᵥ (Mhat ω *ᵥ v) - v ⬝ᵥ (M *ᵥ v) =
          ∑ r : Fin p, ∑ s : Fin p, v r * v s * (Mhat ω r s - M r s) := by
        have hSubMat : v ⬝ᵥ (Mhat ω *ᵥ v) - v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ ((Mhat ω - M) *ᵥ v) := by
          simp only [Matrix.sub_mulVec, dotProduct_sub]
        rw [hSubMat]
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      calc |v ⬝ᵥ (Mhat ω *ᵥ v) - v ⬝ᵥ (M *ᵥ v)|
          ≤ ∑ r : Fin p, ∑ s : Fin p, |v r * v s * (Mhat ω r s - M r s)| := by
            rw [hQuadSub]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ r : Fin p, ∑ s : Fin p, |v r| * |v s| * η := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hlt r s).le (by positivity)
        _ = η * (∑ r : Fin p, |v r|) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]; simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        _ ≤ η * ((p : ℝ) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hSumV hη_pos.le
        _ ≤ η * ((p : ℝ) * (lamMin⁻¹ ^ 2 * (a ⬝ᵥ a))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvHi (Nat.cast_nonneg p))
              hη_pos.le
        _ < η * B := by
            refine mul_lt_mul_of_pos_left ?_ hη_pos
            have h1 : (p : ℝ) ≤ (p : ℝ) ^ 2 := by
              obtain ⟨r₀, _⟩ := Function.ne_iff.mp ha
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Fin.pos r₀
              nlinarith
            have hNonneg : 0 ≤ lamMin⁻¹ ^ 2 * (a ⬝ᵥ a) :=
              mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
            nlinarith [show B = (p : ℝ) ^ 2 * lamMin⁻¹ ^ 2 * (a ⬝ᵥ a) + 1 from rfl]
        _ = δ := by dsimp [η]; field_simp [hB_pos.ne']
    exact not_le_of_gt hDiffLe hω
  exact (measureReal_mono hSub).trans (measureReal_iUnion_fintype_le _)

end ContrastVariance

end Papers.arxiv_2404_01977
