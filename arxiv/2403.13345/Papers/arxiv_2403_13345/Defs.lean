module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Approximation of Secrecy Capacity",
   arXiv:2403.13345 (v1), https://arxiv.org/abs/2403.13345v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Simplex Perturbations, $\varepsilon$-Regions, and Natural-Logarithm Information Measures

Core probability-simplex carriers and information-measure bridges for `arXiv:2403.13345v1`
(*Local Approximation of Secrecy Capacity*), built on canonical `PMF`,
`InformationTheory.DiscreteChannel`, `InformationTheory.discreteKLDiv`,
`InformationTheory.channelMutualInfoNat`, `InformationTheory.mutualInfo`,
`InformationTheory.chiSqDiv`, `EuclideanSpace`, and `Matrix` carriers:

- Relative-interior probability mass functions `IsStrictlyPositivePMF`, square-root embedding
  `sqrtPMF`, diagonal scaling matrices `sqrtDiagMatrix` and `invSqrtDiagMatrix`, additive and
  spherical perturbations, and marginal-preserving perturbation families.
- Pearson $\chi^2$-divergence `pearsonChiSq` (bridged to `InformationTheory.chiSqDiv`) and the
  $\varepsilon$-region `epsilonRegion` around a strictly positive reference distribution.
- Natural-logarithm discrete Kullback–Leibler divergence `pmfKLDiv` and its bridge
  `channelMutualInfoNat_eq_sum_pmfKLDiv` to canonical `InformationTheory.channelMutualInfoNat`.

## Main declarations

- `Papers.arxiv_2403_13345.IsStrictlyPositivePMF`, `Papers.arxiv_2403_13345.sqrtPMF`,
  `Papers.arxiv_2403_13345.sqrtDiagMatrix`, `Papers.arxiv_2403_13345.invSqrtDiagMatrix`.
- `Papers.arxiv_2403_13345.sphericalPerturbation`,
  `Papers.arxiv_2403_13345.additivePerturbation`,
  `Papers.arxiv_2403_13345.IsValidPerturbationFamily`,
  `Papers.arxiv_2403_13345.IsValidSphericalFamily`.
- `Papers.arxiv_2403_13345.pearsonChiSq`, `Papers.arxiv_2403_13345.epsilonRegion`.
- `Papers.arxiv_2403_13345.pmfKLDiv`,
  `Papers.arxiv_2403_13345.channelMutualInfoNat_eq_sum_pmfKLDiv`.

## Source correspondence

In `manath_LIC.tex` (`arXiv:2403.13345v1`, Section II):
- , , ,
  : `IsStrictlyPositivePMF`, `sqrtPMF`, `sphericalPerturbation`,
  `additivePerturbation`, `IsValidPerturbationFamily`, `IsValidSphericalFamily`,
  `isValidPerturbationFamily_additivePerturbation_iff`.
- ,  (Definition 1): `pearsonChiSq`,
  `chiSqDiv_toMeasure_eq_ofReal_pearsonChiSq`, `epsilonRegion`, `mem_epsilonRegion_iff`.
- : `pmfKLDiv`, `klDiv_toMeasure_eq_ofReal_pmfKLDiv`,
  `channelMutualInfoNat_eq_sum_pmfKLDiv`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2403_13345

/-! ### Relative-interior probability mass functions and square-root scaling -/

section StrictlyPositivePMF

variable {X : Type*}

/-- A probability mass function `p : PMF X` lies in the relative interior of the probability
simplex when every symbol `x : X` has nonzero probability mass. -/
def IsStrictlyPositivePMF (p : PMF X) : Prop :=
  ∀ x : X, p x ≠ 0

/-- Definitional unfolding of `IsStrictlyPositivePMF`. -/
lemma isStrictlyPositivePMF_def (p : PMF X) :
    IsStrictlyPositivePMF p = ∀ x : X, p x ≠ 0 := by rfl

/-- Pointwise nonvanishing characterization of `IsStrictlyPositivePMF`. -/
theorem isStrictlyPositivePMF_iff {p : PMF X} :
    IsStrictlyPositivePMF p ↔ ∀ x : X, p x ≠ 0 := by rfl

/-- `IsStrictlyPositivePMF p` holds if and only if `p.support = Set.univ`. -/
theorem isStrictlyPositivePMF_iff_support_eq_univ {p : PMF X} :
    IsStrictlyPositivePMF p ↔ p.support = Set.univ := by
  simp [isStrictlyPositivePMF_iff, Set.eq_univ_iff_forall, PMF.mem_support_iff]

/-- Every probability `(p x).toReal` of a strictly positive `PMF` is strictly positive. -/
theorem IsStrictlyPositivePMF.toReal_pos {p : PMF X} (hp : IsStrictlyPositivePMF p) (x : X) :
    0 < (p x).toReal :=
  ENNReal.toReal_pos (hp x) (p.apply_ne_top x)

/-- Real-valued characterization of `IsStrictlyPositivePMF`: `∀ x, 0 < (p x).toReal`. -/
theorem isStrictlyPositivePMF_iff_toReal_pos {p : PMF X} :
    IsStrictlyPositivePMF p ↔ ∀ x : X, 0 < (p x).toReal :=
  ⟨fun hp x ↦ hp.toReal_pos x, fun h x hx ↦ by simpa [hx] using h x⟩

/-- The uniform distribution `PMF.uniformFintype X` on a nonempty finite alphabet is strictly
positive. -/
theorem isStrictlyPositivePMF_uniformFintype [Fintype X] [Nonempty X] :
    IsStrictlyPositivePMF (PMF.uniformFintype X) := by
  intro x
  simp [PMF.uniformFintype_apply]

/-- Square-root coordinate vector $\sqrt{P_X} \in \mathbb{R}^X$ in `EuclideanSpace ℝ X` with entries
`√(p x).toReal`. -/
def sqrtPMF (p : PMF X) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 fun x ↦ √(p x).toReal

/-- Definitional unfolding of `sqrtPMF`. -/
lemma sqrtPMF_def (p : PMF X) :
    sqrtPMF p = WithLp.toLp 2 fun x ↦ √(p x).toReal := by rfl

/-- Coordinate evaluation of `sqrtPMF p` at `x`. -/
@[simp, grind =]
theorem sqrtPMF_apply (p : PMF X) (x : X) :
    sqrtPMF p x = √(p x).toReal := by rfl

/-- Coordinates of `sqrtPMF p` are nonnegative. -/
theorem sqrtPMF_apply_nonneg (p : PMF X) (x : X) :
    0 ≤ sqrtPMF p x := by
  rw [sqrtPMF_apply]
  exact Real.sqrt_nonneg _

/-- Coordinates of `sqrtPMF p` are strictly positive when `IsStrictlyPositivePMF p`. -/
theorem IsStrictlyPositivePMF.sqrtPMF_apply_pos {p : PMF X} (hp : IsStrictlyPositivePMF p)
    (x : X) : 0 < sqrtPMF p x := by
  rw [sqrtPMF_apply]
  exact Real.sqrt_pos.mpr (hp.toReal_pos x)

/-- Squared Euclidean norm of `sqrtPMF p` on a finite alphabet equals `1`. -/
theorem norm_sq_sqrtPMF [Fintype X] (p : PMF X) :
    ‖sqrtPMF p‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∀ x : X, ‖sqrtPMF p x‖ ^ 2 = (p x).toReal := fun x ↦ by
    rw [Real.norm_eq_abs, sq_abs, sqrtPMF_apply, Real.sq_sqrt ENNReal.toReal_nonneg]
  simp_rw [hsq]
  exact p.sum_toReal_eq_one

/-- Euclidean norm of `sqrtPMF p` on a finite alphabet equals `1`. -/
@[simp, grind =]
theorem norm_sqrtPMF [Fintype X] (p : PMF X) :
    ‖sqrtPMF p‖ = 1 := by
  have h := norm_sq_sqrtPMF p
  nlinarith [norm_nonneg (sqrtPMF p)]

/-- `sqrtPMF p` is never the zero vector on a finite alphabet. -/
theorem sqrtPMF_ne_zero [Finite X] (p : PMF X) :
    sqrtPMF p ≠ 0 := by
  have _ : Fintype X := Fintype.ofFinite X
  intro h
  have hn := norm_sqrtPMF p
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Diagonal matrix $[\sqrt{P_X}]$ with diagonal entries `√(p x).toReal`. -/
def sqrtDiagMatrix [DecidableEq X] (p : PMF X) : Matrix X X ℝ :=
  Matrix.diagonal fun x ↦ √(p x).toReal

/-- Definitional unfolding of `sqrtDiagMatrix`. -/
lemma sqrtDiagMatrix_def [DecidableEq X] (p : PMF X) :
    sqrtDiagMatrix p = Matrix.diagonal fun x ↦ √(p x).toReal := by rfl

/-- Diagonal entry of `sqrtDiagMatrix p` at `(x, x)`. -/
@[simp, grind =]
theorem sqrtDiagMatrix_apply_same [DecidableEq X] (p : PMF X) (x : X) :
    sqrtDiagMatrix p x x = √(p x).toReal := by
  simp [sqrtDiagMatrix_def]

/-- Off-diagonal entry of `sqrtDiagMatrix p` vanishes. -/
@[simp, grind =]
theorem sqrtDiagMatrix_apply_of_ne [DecidableEq X] (p : PMF X) {x x' : X} (h : x ≠ x') :
    sqrtDiagMatrix p x x' = 0 := by
  simp [sqrtDiagMatrix_def, h]

/-- Inverse square-root diagonal matrix $[\sqrt{P_X}]^{-1}$ with diagonal entries
`(√(p x).toReal)⁻¹`. -/
def invSqrtDiagMatrix [DecidableEq X] (p : PMF X) : Matrix X X ℝ :=
  Matrix.diagonal fun x ↦ (√(p x).toReal)⁻¹

/-- Definitional unfolding of `invSqrtDiagMatrix`. -/
lemma invSqrtDiagMatrix_def [DecidableEq X] (p : PMF X) :
    invSqrtDiagMatrix p = Matrix.diagonal fun x ↦ (√(p x).toReal)⁻¹ := by rfl

/-- Diagonal entry of `invSqrtDiagMatrix p` at `(x, x)`. -/
@[simp, grind =]
theorem invSqrtDiagMatrix_apply_same [DecidableEq X] (p : PMF X) (x : X) :
    invSqrtDiagMatrix p x x = (√(p x).toReal)⁻¹ := by
  simp [invSqrtDiagMatrix_def]

/-- Off-diagonal entry of `invSqrtDiagMatrix p` vanishes. -/
@[simp, grind =]
theorem invSqrtDiagMatrix_apply_of_ne [DecidableEq X] (p : PMF X) {x x' : X} (h : x ≠ x') :
    invSqrtDiagMatrix p x x' = 0 := by
  simp [invSqrtDiagMatrix_def, h]

/-- `invSqrtDiagMatrix p` is a left inverse of `sqrtDiagMatrix p` when `IsStrictlyPositivePMF p`. -/
theorem invSqrtDiagMatrix_mul_sqrtDiagMatrix [Fintype X] [DecidableEq X] {p : PMF X}
    (hp : IsStrictlyPositivePMF p) :
    invSqrtDiagMatrix p * sqrtDiagMatrix p = 1 := by
  rw [invSqrtDiagMatrix_def, sqrtDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := X) (α := ℝ) with x
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hp.toReal_pos x)).ne'

/-- `invSqrtDiagMatrix p` is a right inverse of `sqrtDiagMatrix p` when
`IsStrictlyPositivePMF p`. -/
theorem sqrtDiagMatrix_mul_invSqrtDiagMatrix [Fintype X] [DecidableEq X] {p : PMF X}
    (hp : IsStrictlyPositivePMF p) :
    sqrtDiagMatrix p * invSqrtDiagMatrix p = 1 := by
  rw [invSqrtDiagMatrix_def, sqrtDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := X) (α := ℝ) with x
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp.toReal_pos x)).ne'

/-- Matrix-vector product with `sqrtDiagMatrix p` scales each coordinate `x` by `√(p x).toReal`. -/
@[simp, grind =]
theorem sqrtDiagMatrix_mulVec_apply [Fintype X] [DecidableEq X] (p : PMF X) (v : X → ℝ) (x : X) :
    (sqrtDiagMatrix p *ᵥ v) x = √(p x).toReal * v x := by
  simp [sqrtDiagMatrix_def, Matrix.mulVec_diagonal]

/-- Matrix-vector product with `invSqrtDiagMatrix p` divides each coordinate `x` by
`√(p x).toReal`. -/
@[simp, grind =]
theorem invSqrtDiagMatrix_mulVec_apply [Fintype X] [DecidableEq X] (p : PMF X) (v : X → ℝ)
    (x : X) :
    (invSqrtDiagMatrix p *ᵥ v) x = (√(p x).toReal)⁻¹ * v x := by
  simp [invSqrtDiagMatrix_def, Matrix.mulVec_diagonal]

/-- Full-rank kernel characterization of `sqrtDiagMatrix p` under `IsStrictlyPositivePMF p`:
`sqrtDiagMatrix p *ᵥ v = 0 ↔ v = 0`. -/
theorem sqrtDiagMatrix_mulVec_eq_zero_iff [Fintype X] [DecidableEq X] {p : PMF X}
    (hp : IsStrictlyPositivePMF p) {v : X → ℝ} :
    sqrtDiagMatrix p *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext x
    have hx := congr_fun h x
    simp only [sqrtDiagMatrix_mulVec_apply, Pi.zero_apply, mul_eq_zero] at hx
    exact hx.resolve_left (Real.sqrt_pos.mpr (hp.toReal_pos x)).ne'
  · rintro rfl
    simp

end StrictlyPositivePMF

/-! ### Additive and spherical perturbations -/

section Perturbations

variable {U X : Type*}

/-- Inverse-$P_X$-weighted squared norm $\|J\|_P^2 = \sum_{x \in X} J(x)^2 / P_X(x)$ of an additive
perturbation `J : X → ℝ`. -/
def weightedPerturbationNormSq [Fintype X] (p : PMF X) (J : X → ℝ) : ℝ :=
  ∑ x : X, J x ^ 2 / (p x).toReal

/-- Definitional unfolding of `weightedPerturbationNormSq`. -/
lemma weightedPerturbationNormSq_def [Fintype X] (p : PMF X) (J : X → ℝ) :
    weightedPerturbationNormSq p J = ∑ x : X, J x ^ 2 / (p x).toReal := by rfl

/-- Spherical perturbation vector $L = [\sqrt{P_X}]^{-1} J \in \mathbb{R}^X$ in
`EuclideanSpace ℝ X` with coordinates `J x / √(p x).toReal`. -/
def sphericalPerturbation (p : PMF X) (J : X → ℝ) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 fun x ↦ J x / √(p x).toReal

/-- Definitional unfolding of `sphericalPerturbation`. -/
lemma sphericalPerturbation_def (p : PMF X) (J : X → ℝ) :
    sphericalPerturbation p J = WithLp.toLp 2 fun x ↦ J x / √(p x).toReal := by rfl

/-- Coordinate evaluation of `sphericalPerturbation p J` at `x`. -/
@[simp, grind =]
theorem sphericalPerturbation_apply (p : PMF X) (J : X → ℝ) (x : X) :
    sphericalPerturbation p J x = J x / √(p x).toReal := by rfl

/-- Additive perturbation vector $J = [\sqrt{P_X}] L$ with coordinates `√(p x).toReal * L x`. -/
def additivePerturbation (p : PMF X) (L : EuclideanSpace ℝ X) : X → ℝ :=
  fun x ↦ √(p x).toReal * L x

/-- Definitional unfolding of `additivePerturbation`. -/
lemma additivePerturbation_def (p : PMF X) (L : EuclideanSpace ℝ X) :
    additivePerturbation p L = fun x ↦ √(p x).toReal * L x := by rfl

/-- Coordinate evaluation of `additivePerturbation p L` at `x`. -/
@[simp, grind =]
theorem additivePerturbation_apply (p : PMF X) (L : EuclideanSpace ℝ X) (x : X) :
    additivePerturbation p L x = √(p x).toReal * L x := by rfl

/-- `sphericalPerturbation p` is left inverse to `additivePerturbation p` when
`IsStrictlyPositivePMF p`. -/
@[simp]
theorem sphericalPerturbation_additivePerturbation {p : PMF X} (hp : IsStrictlyPositivePMF p)
    (L : EuclideanSpace ℝ X) :
    sphericalPerturbation p (additivePerturbation p L) = L := by
  ext x
  rw [sphericalPerturbation_apply, additivePerturbation_apply]
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hp.toReal_pos x)).ne'

/-- `additivePerturbation p` is left inverse to `sphericalPerturbation p` when
`IsStrictlyPositivePMF p`. -/
@[simp]
theorem additivePerturbation_sphericalPerturbation {p : PMF X} (hp : IsStrictlyPositivePMF p)
    (J : X → ℝ) :
    additivePerturbation p (sphericalPerturbation p J) = J := by
  ext x
  rw [additivePerturbation_apply, sphericalPerturbation_apply]
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp.toReal_pos x)).ne'

/-- Squared Euclidean norm of `sphericalPerturbation p J` equals `weightedPerturbationNormSq p J`
when `IsStrictlyPositivePMF p`. -/
theorem norm_sq_sphericalPerturbation [Fintype X] {p : PMF X} (hp : IsStrictlyPositivePMF p)
    (J : X → ℝ) :
    ‖sphericalPerturbation p J‖ ^ 2 = weightedPerturbationNormSq p J := by
  rw [EuclideanSpace.norm_sq_eq, weightedPerturbationNormSq_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sphericalPerturbation_apply, div_pow,
    Real.sq_sqrt (hp.toReal_pos x).le]

/-- Coordinate sum of `additivePerturbation p L` equals the Euclidean inner product
`inner ℝ (sqrtPMF p) L`. -/
theorem sum_additivePerturbation_eq_inner [Fintype X] (p : PMF X) (L : EuclideanSpace ℝ X) :
    (∑ x : X, additivePerturbation p L x) = inner ℝ (sqrtPMF p) L := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]

/-- Zero-sum and marginal-preservation conditions on an additive perturbation family
`J : U → X → ℝ` with respect to `pU : PMF U`:
$\sum_x J_u(x) = 0$ for all $u$ and $\sum_u P_U(u) J_u(x) = 0$ for all $x$. -/
def IsValidPerturbationFamily [Fintype U] [Fintype X] (pU : PMF U) (J : U → X → ℝ) : Prop :=
  (∀ u : U, ∑ x : X, J u x = 0) ∧ (∀ x : X, ∑ u : U, (pU u).toReal * J u x = 0)

/-- Definitional unfolding of `IsValidPerturbationFamily`. -/
lemma isValidPerturbationFamily_def [Fintype U] [Fintype X] (pU : PMF U) (J : U → X → ℝ) :
    IsValidPerturbationFamily pU J =
      ((∀ u : U, ∑ x : X, J u x = 0) ∧ (∀ x : X, ∑ u : U, (pU u).toReal * J u x = 0)) := by rfl

/-- Characterization of `IsValidPerturbationFamily`. -/
@[simp, grind =]
theorem isValidPerturbationFamily_iff [Fintype U] [Fintype X] {pU : PMF U} {J : U → X → ℝ} :
    IsValidPerturbationFamily pU J ↔
      (∀ u : U, ∑ x : X, J u x = 0) ∧ (∀ x : X, ∑ u : U, (pU u).toReal * J u x = 0) := by rfl

/-- Orthogonality and zero-mean conditions on a spherical perturbation family
`L : U → EuclideanSpace ℝ X`:
$\langle \sqrt{P_X}, L_u \rangle = 0$ for all $u$ and $\sum_u P_U(u) L_u = 0$. -/
def IsValidSphericalFamily [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    (L : U → EuclideanSpace ℝ X) : Prop :=
  (∀ u : U, inner ℝ (sqrtPMF pX) (L u) = 0) ∧ (∑ u : U, (pU u).toReal • L u = 0)

/-- Definitional unfolding of `IsValidSphericalFamily`. -/
lemma isValidSphericalFamily_def [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    (L : U → EuclideanSpace ℝ X) :
    IsValidSphericalFamily pU pX L =
      ((∀ u : U, inner ℝ (sqrtPMF pX) (L u) = 0) ∧ (∑ u : U, (pU u).toReal • L u = 0)) := by rfl

/-- Characterization of `IsValidSphericalFamily`. -/
@[simp, grind =]
theorem isValidSphericalFamily_iff [Fintype U] [Fintype X] {pU : PMF U} {pX : PMF X}
    {L : U → EuclideanSpace ℝ X} :
    IsValidSphericalFamily pU pX L ↔
      (∀ u : U, inner ℝ (sqrtPMF pX) (L u) = 0) ∧ (∑ u : U, (pU u).toReal • L u = 0) := by rfl

/-- Under `IsStrictlyPositivePMF pX`, the scaled zero-mean constraint
$\sum_u P_U(u) \sqrt{P_X(x)} L_u(x) = 0$ for all $x$ is equivalent to $\sum_u P_U(u) L_u = 0$. -/
theorem sum_smul_sqrt_eq_zero_iff_sum_smul_eq_zero [Fintype U] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (pU : PMF U) (L : U → EuclideanSpace ℝ X) :
    (∀ x : X, ∑ u : U, (pU u).toReal * (√(pX x).toReal * L u x) = 0) ↔
      ∑ u : U, (pU u).toReal • L u = 0 := by
  constructor
  · intro h
    ext x
    have hx := h x
    have hpull : (∑ u : U, (pU u).toReal * (√(pX x).toReal * L u x)) =
        √(pX x).toReal * ∑ u : U, (pU u).toReal * L u x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hpull, mul_eq_zero] at hx
    simpa using hx.resolve_left (Real.sqrt_pos.mpr (hpX.toReal_pos x)).ne'
  · intro h x
    have hx : (∑ u : U, (pU u).toReal • L u) x = 0 := by rw [h]; rfl
    have hsum : (∑ u : U, (pU u).toReal * L u x) = 0 := by simpa using hx
    have hpull : (∑ u : U, (pU u).toReal * (√(pX x).toReal * L u x)) =
        √(pX x).toReal * ∑ u : U, (pU u).toReal * L u x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hpull, hsum, mul_zero]

/-- Equivalence between `IsValidPerturbationFamily` on `J u = additivePerturbation pX (L u)` and
`IsValidSphericalFamily pU pX L` when `IsStrictlyPositivePMF pX`. -/
theorem isValidPerturbationFamily_additivePerturbation_iff [Fintype U] [Fintype X] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (pU : PMF U) (L : U → EuclideanSpace ℝ X) :
    IsValidPerturbationFamily pU (fun u ↦ additivePerturbation pX (L u)) ↔
      IsValidSphericalFamily pU pX L := by
  rw [isValidPerturbationFamily_iff, isValidSphericalFamily_iff]
  simp_rw [sum_additivePerturbation_eq_inner, additivePerturbation_apply]
  rw [sum_smul_sqrt_eq_zero_iff_sum_smul_eq_zero hpX]

end Perturbations

/-! ### Pearson $\chi^2$-divergence and the $\varepsilon$-region -/

section EpsilonRegion

variable {X : Type*} [Fintype X]

/-- Pearson $\chi^2$-divergence $\chi^2(p', p) = \sum_{x \in X} (p'(x) - p(x))^2 / p(x)$ between
probability mass functions on a finite alphabet `X`. -/
def pearsonChiSq (p' p : PMF X) : ℝ :=
  ∑ x : X, ((p' x).toReal - (p x).toReal) ^ 2 / (p x).toReal

/-- Definitional unfolding of `pearsonChiSq`. -/
lemma pearsonChiSq_def (p' p : PMF X) :
    pearsonChiSq p' p = ∑ x : X, ((p' x).toReal - (p x).toReal) ^ 2 / (p x).toReal := by rfl

/-- `pearsonChiSq p p = 0`. -/
@[simp, grind =]
theorem pearsonChiSq_self (p : PMF X) :
    pearsonChiSq p p = 0 := by
  simp [pearsonChiSq_def]

/-- Nonnegativity of `pearsonChiSq`. -/
theorem pearsonChiSq_nonneg (p' p : PMF X) :
    0 ≤ pearsonChiSq p' p := by
  rw [pearsonChiSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

/-- `pearsonChiSq p' p` equals the squared Euclidean norm of
`sphericalPerturbation p (fun x ↦ (p' x).toReal - (p x).toReal)` when `IsStrictlyPositivePMF p`. -/
theorem pearsonChiSq_eq_norm_sq_sphericalPerturbation {p : PMF X} (hp : IsStrictlyPositivePMF p)
    (p' : PMF X) :
    pearsonChiSq p' p = ‖sphericalPerturbation p (fun x ↦ (p' x).toReal - (p x).toReal)‖ ^ 2 :=
  (norm_sq_sphericalPerturbation hp _).symm

/-- For strictly positive `p`, `pearsonChiSq p' p = 0 ↔ p' = p`. -/
theorem pearsonChiSq_eq_zero_iff {p' p : PMF X} (hp : IsStrictlyPositivePMF p) :
    pearsonChiSq p' p = 0 ↔ p' = p := by
  constructor
  · intro h0
    rw [pearsonChiSq_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ ↦ div_nonneg (sq_nonneg _) (hp.toReal_pos x).le)] at h0
    ext x
    have hx := h0 x (Finset.mem_univ x)
    rw [div_eq_zero_iff] at hx
    have hsub : (p' x).toReal - (p x).toReal = 0 :=
      sq_eq_zero_iff.mp (hx.resolve_right (hp.toReal_pos x).ne')
    exact (ENNReal.toReal_eq_toReal_iff' (p'.apply_ne_top x) (p.apply_ne_top x)).mp
      (sub_eq_zero.mp hsub)
  · rintro rfl
    exact pearsonChiSq_self p'

/-- Bridge from `pearsonChiSq p' p` to the measure-theoretic `InformationTheory.chiSqDiv` on a
finite alphabet equipped with a singleton measurable space when `IsStrictlyPositivePMF p`. -/
theorem chiSqDiv_toMeasure_eq_ofReal_pearsonChiSq [MeasurableSpace X] [MeasurableSingletonClass X]
    {p : PMF X} (hp : IsStrictlyPositivePMF p) (p' : PMF X) :
    chiSqDiv p'.toMeasure p.toMeasure = ENNReal.ofReal (pearsonChiSq p' p) := by
  have hp_sing : ∀ x : X, p.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    exact hp x
  have hac : p'.toMeasure ≪ p.toMeasure :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hp_sing
  rw [chiSqDiv_of_ac hac, lintegral_fintype, pearsonChiSq_def]
  have hterm : ∀ x : X,
      ENNReal.ofReal (((p'.toMeasure.rnDeriv p.toMeasure x).toReal - 1) ^ 2) * p.toMeasure {x} =
        ENNReal.ofReal (((p' x).toReal - (p x).toReal) ^ 2 / (p x).toReal) := fun x ↦ by
    have hrn : (p'.toMeasure.rnDeriv p.toMeasure x).toReal =
        (p' x).toReal / (p x).toReal := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hp_sing x) (measure_ne_top p.toMeasure _),
        ENNReal.toReal_div, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    have hp_real : p.toMeasure {x} = ENNReal.ofReal (p x).toReal := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        ENNReal.ofReal_toReal (p.apply_ne_top x)]
    rw [hrn, hp_real, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have hpx : (p x).toReal ≠ 0 := (hp.toReal_pos x).ne'
    field_simp [hpx]
  simp_rw [hterm]
  exact (ENNReal.ofReal_sum_of_nonneg fun x _ ↦
    div_nonneg (sq_nonneg _) (hp.toReal_pos x).le).symm

/-- The $\varepsilon$-region $\mathcal{N}_\varepsilon^X(p) = \{p' \in \mathcal{P}(X) :
\chi^2(p', p) \le \varepsilon^2\}$ around a reference distribution `p : PMF X`. -/
def epsilonRegion (p : PMF X) (ε : ℝ) : Set (PMF X) :=
  {p' : PMF X | pearsonChiSq p' p ≤ ε ^ 2}

/-- Definitional unfolding of `epsilonRegion`. -/
lemma epsilonRegion_def (p : PMF X) (ε : ℝ) :
    epsilonRegion p ε = {p' : PMF X | pearsonChiSq p' p ≤ ε ^ 2} := by rfl

/-- Membership characterization for `epsilonRegion p ε`. -/
@[simp, grind =]
theorem mem_epsilonRegion_iff {p p' : PMF X} {ε : ℝ} :
    p' ∈ epsilonRegion p ε ↔ pearsonChiSq p' p ≤ ε ^ 2 := by rfl

/-- Every reference distribution belongs to its own $\varepsilon$-region for all `ε : ℝ`. -/
theorem self_mem_epsilonRegion (p : PMF X) (ε : ℝ) :
    p ∈ epsilonRegion p ε := by
  simp [sq_nonneg]

end EpsilonRegion

/-! ### Natural-logarithm discrete KL divergence and channel mutual information -/

section MutualInformation

/-- Natural-logarithm discrete Kullback–Leibler divergence
$D(p \Vert q) = \sum_{x \in X} p(x) \log(p(x) / q(x))$ between `PMF`s on a finite alphabet `X`. -/
def pmfKLDiv {X : Type*} [Fintype X] (p q : PMF X) : ℝ :=
  discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)

/-- Definitional unfolding of `pmfKLDiv`. -/
lemma pmfKLDiv_def {X : Type*} [Fintype X] (p q : PMF X) :
    pmfKLDiv p q = discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by rfl

/-- Sum expansion of `pmfKLDiv p q`. -/
theorem pmfKLDiv_eq_sum {X : Type*} [Fintype X] (p q : PMF X) :
    pmfKLDiv p q = ∑ x : X, (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
  rw [pmfKLDiv_def]
  exact discreteKLDiv_eq_sum _ _

/-- `pmfKLDiv p p = 0`. -/
@[simp, grind =]
theorem pmfKLDiv_self {X : Type*} [Fintype X] (p : PMF X) :
    pmfKLDiv p p = 0 := by
  rw [pmfKLDiv_def]
  exact discreteKLDiv_self _

/-- Nonnegativity of `pmfKLDiv p q` when `supp(p) ⊆ supp(q)`. -/
theorem pmfKLDiv_nonneg {X : Type*} [Fintype X] {p q : PMF X}
    (hsupp : ∀ x : X, q x = 0 → p x = 0) :
    0 ≤ pmfKLDiv p q := by
  rw [pmfKLDiv_def]
  refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p.sum_toReal_eq_one q.sum_toReal_eq_one fun x hqx ↦ ?_
  have hq0 : q x = 0 := by
    by_contra hne
    exact (ENNReal.toReal_pos hne (q.apply_ne_top x)).ne' hqx
  simp [hsupp x hq0]

/-- Bridge between `pmfKLDiv p q` and measure-theoretic `InformationTheory.klDiv` when
`IsStrictlyPositivePMF q`. -/
theorem klDiv_toMeasure_eq_ofReal_pmfKLDiv {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) {q : PMF X} (hq : IsStrictlyPositivePMF q) :
    klDiv p.toMeasure q.toMeasure = ENNReal.ofReal (pmfKLDiv p q) := by
  have hq_sing : ∀ x : X, q.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    exact hq x
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq_sing]
  congr 1
  have hp_univ : p.toMeasure.real Set.univ = 1 := by simp
  have hq_univ : q.toMeasure.real Set.univ = 1 := by simp
  rw [hp_univ, hq_univ, add_sub_cancel_right, pmfKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]

/-- Channel mutual information `channelMutualInfoNat` expressed via `pmfKLDiv`. -/
theorem channelMutualInfoNat_eq_sum_pmfKLDiv {U X : Type*} [Fintype U] [Fintype X] (pU : PMF U)
    (W : DiscreteChannel U X) :
    channelMutualInfoNat pU W =
      ∑ u : U, (pU u).toReal * pmfKLDiv (W u) (channelOutputPMF pU W) := by
  simp_rw [pmfKLDiv_def]
  exact channelMutualInfoNat_eq_sum_discreteKLDiv pU W

end MutualInformation

end Papers.arxiv_2403_13345

end
