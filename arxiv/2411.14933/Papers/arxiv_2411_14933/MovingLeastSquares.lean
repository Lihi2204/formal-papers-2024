module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano De Marchi, Giacomo Cappellazzo,
   "Fast-Decaying Polynomial Reproduction", arXiv:2411.14933, https://arxiv.org/abs/2411.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14933.StabilityConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Moving Least Squares Formulation, Optimality, and $C^\infty$ Regularity

This module formalizes the moving least squares (MLS) variational formulation, normal equations,
optimality properties, $C^\infty$ smoothness, and Shepard special case from Section 4 of Giacomo
Cappellazzo and Stefano De Marchi,
*Fast-Decaying Polynomial Reproduction* (`arXiv:2411.14933`):

1. **Weighted polynomial Gram matrix & MLS basis**: the Gram matrix
   $G(x) = (\sum_{x_j \in X} w(x, x_j) p_k(x_j) p_\ell(x_j))_{k,\ell}$, positive definiteness
   under global $\Pi_m(\mathbb{R}^d)$-unisolvency and positive weights, Lagrange multipliers
   $\lambda(x) = G(x)^{-1} p(x)$, MLS basis functions
   $a_j^*(x) = w(x, x_j) \sum_k \lambda_k(x) p_k(x_j)$, exact reproduction of
   $\Pi_m(\mathbb{R}^d)$, constrained quadratic energy minimization
   $\min \sum_i a_i(x)^2 / w(x, x_i)$, and equivalence with primal weighted polynomial least
   squares $\min_{p \in \Pi_m(\mathbb{R}^d)} \sum_i (f(x_i) - p(x_i))^2 w(x, x_i)$.
2. **Gaussian weights, $C^\infty$ smoothness, and the Shepard case $m = 0$**: strict positivity
   and $C^\infty$ regularity of $w(x, y) = e^{-\nu (\|x - y\|_2 / \delta)^2}$, infinite
   differentiability $a_j^*, z_{f,X} \in C^\infty(\mathbb{R}^d)$ for unisolvent node sets, and the
   explicit Shepard formula $a_j^*(x) = w(x, x_j) / \sum_i w(x, x_i)$ when $m = 0$.

## Main declarations

* `mlsGramMatrix`, `isHermitian_mlsGramMatrix`, `posDef_mlsGramMatrix`,
  `mlsLagrangeCoeffs`, `mlsBasis`, `mlsApproximant`,
  `mlsGramMatrix_mulVec_mlsLagrangeCoeffs`, `sum_mul_mlsBasis_eq`: MLS Gram matrix, positive
  definiteness, basis functions, and polynomial reproduction.
* `sum_sq_div_weight_mlsBasis_le`, `eq_mlsBasis_of_sum_sq_div_weight_eq`,
  `mlsPoly`, `mlsPoly_mem_euclideanPolySubspace`, `mlsPoly_apply_self_eq_mlsApproximant`,
  `weighted_lsq_mlsPoly_le`, `eq_mlsPoly_of_weighted_lsq_eq`: constrained quadratic and primal
  weighted polynomial least-squares optimality and uniqueness.
* `gaussianWeight`, `gaussianWeight_pos`, `contDiff_gaussianWeight_left`,
  `contDiff_mlsBasis_gaussianWeight`, `contDiff_mlsApproximant_gaussianWeight`,
  `mlsBasis_zero_eq_shepard`, `mlsApproximant_zero_eq_shepard`: Gaussian $C^\infty$ regularity and
  the Shepard special case $m = 0$.

## Source correspondence

`template.tex` (Section 4,
equations `\label{eq_moving_least_squares_fast_decay}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14933

open Set Filter Matrix RadialBasis
open scoped InnerProductSpace Topology ContDiff Matrix

/-! ### 1. Weighted Polynomial Gram Matrix, MLS Basis, and Optimality -/

/-- Weighted polynomial Gram matrix
$G(x)_{k,\ell} = \sum_{x_j \in X} w(x, x_j) p_k(x_j) p_\ell(x_j)$ with respect to the canonical
monomial basis `euclideanPolyBasis d m` of $\Pi_m(\mathbb{R}^d)$. -/
noncomputable def mlsGramMatrix (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (MvPolynomial.PrincipalLattice d m) (MvPolynomial.PrincipalLattice d m) ℝ :=
  Matrix.of fun k ℓ ↦
    ∑ x_j ∈ X, w x x_j *
      (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
      (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j

/-- Definitional unfolding of `mlsGramMatrix`. -/
theorem mlsGramMatrix_def (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    mlsGramMatrix d m w X x =
      Matrix.of fun k ℓ ↦
        ∑ x_j ∈ X, w x x_j *
          (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
          (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j := rfl

@[simp, grind =]
theorem mlsGramMatrix_apply (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    (k ℓ : MvPolynomial.PrincipalLattice d m) :
    mlsGramMatrix d m w X x k ℓ =
      ∑ x_j ∈ X, w x x_j *
        (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
        (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j := rfl

/-- `mlsGramMatrix d m w X x` is real symmetric (`IsHermitian`). -/
theorem isHermitian_mlsGramMatrix (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    (mlsGramMatrix d m w X x).IsHermitian := by
  ext k ℓ
  simp only [conjTranspose_apply, mlsGramMatrix_apply, star_trivial]
  exact Finset.sum_congr rfl fun x_j _ ↦ by ring

/-- When the weights `w x x_j` are strictly positive on `X` and `X` is globally
$\Pi_m(\mathbb{R}^d)$-unisolvent, `mlsGramMatrix d m w X x` is positive definite. -/
theorem posDef_mlsGramMatrix {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ x_j ∈ X, 0 < w x x_j)
    (huni : IsPolyUnisolventOn d m (Subtype.val : X → EuclideanSpace ℝ (Fin d))) :
    (mlsGramMatrix d m w X x).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_mlsGramMatrix d m w X x, fun c hc ↦ ?_⟩
  let p : euclideanPolySubspace d m := ∑ k, c k • euclideanPolyBasis d m k
  have hp_apply : ∀ y : EuclideanSpace ℝ (Fin d),
      p.1 y = ∑ k, c k * (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) y := by
    intro y
    simp only [p, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hquad :
      star c ⬝ᵥ (mlsGramMatrix d m w X x *ᵥ c) =
        ∑ x_j ∈ X, w x x_j * (p.1 x_j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, mlsGramMatrix_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := X)]
    refine Finset.sum_congr rfl fun x_j _ ↦ ?_
    have hinner :
        (∑ k, ∑ ℓ, c k * (w x x_j *
          (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
          (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j * c ℓ)) =
        w x x_j * (∑ k, c k * (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j) *
          (∑ ℓ, c ℓ * (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [Finset.sum_comm, hinner, ← hp_apply x_j, sq, mul_assoc]
  rw [hquad]
  have hp_ne : p.1 ≠ 0 := by
    intro hp0
    have hp_sub : p = 0 := Subtype.ext hp0
    apply hc
    ext k
    have hk := congrArg (fun q : euclideanPolySubspace d m ↦ (euclideanPolyBasis d m).repr q k)
      hp_sub
    simpa [p, map_sum, map_smul, Finsupp.sum_apply, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply] using hk
  have hex : ∃ x₀ ∈ X, p.1 x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp_ne (isPolyUnisolventOn_iff.mp huni p.1 p.2 fun j ↦ hall j.1 j.2)
  obtain ⟨x₀, hx₀, hpx₀⟩ := hex
  exact Finset.sum_pos' (fun x_j hx_j ↦ mul_nonneg (hw x_j hx_j).le (sq_nonneg _))
    ⟨x₀, hx₀, mul_pos (hw x₀ hx₀) (sq_pos_of_ne_zero hpx₀)⟩

/-- Lagrange multiplier vector $\lambda(x) = G(x)^{-1} p(x)$ solving the MLS normal equations. -/
noncomputable def mlsLagrangeCoeffs (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.PrincipalLattice d m → ℝ :=
  (mlsGramMatrix d m w X x)⁻¹ *ᵥ
    fun ℓ ↦ (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x

/-- Definitional unfolding of `mlsLagrangeCoeffs`. -/
theorem mlsLagrangeCoeffs_def (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    mlsLagrangeCoeffs d m w X x =
      (mlsGramMatrix d m w X x)⁻¹ *ᵥ
        fun ℓ ↦ (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x := rfl

/-- Moving least squares basis function
$a_j^*(x) = w(x, x_j) \sum_k \lambda_k(x) p_k(x_j)$. -/
noncomputable def mlsBasis (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x_j x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  w x x_j *
    ∑ k, mlsLagrangeCoeffs d m w X x k *
      (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j

/-- Definitional unfolding of `mlsBasis`. -/
theorem mlsBasis_def (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x_j x : EuclideanSpace ℝ (Fin d)) :
    mlsBasis d m w X x_j x =
      w x x_j *
        ∑ k, mlsLagrangeCoeffs d m w X x k *
          (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j := rfl

/-- Moving least squares quasi-interpolant
$z_{f,X}(x) = \sum_{x_j \in X} f(x_j) a_j^*(x)$. -/
noncomputable def mlsApproximant (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  quasiInterpolant (mlsBasis d m w) f X x

/-- Definitional unfolding of `mlsApproximant`. -/
theorem mlsApproximant_def (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    mlsApproximant d m w f X x = quasiInterpolant (mlsBasis d m w) f X x := rfl

/-- Normal equations $G(x) \lambda(x) = p(x)$ whenever `mlsGramMatrix d m w X x` is positive
definite. -/
theorem mlsGramMatrix_mulVec_mlsLagrangeCoeffs {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hpd : (mlsGramMatrix d m w X x).PosDef) :
    mlsGramMatrix d m w X x *ᵥ mlsLagrangeCoeffs d m w X x =
      fun ℓ ↦ (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [mlsLagrangeCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
    Matrix.one_mulVec]

/-- Exact reproduction of every polynomial $p \in \Pi_m(\mathbb{R}^d)$ by the MLS basis
`mlsBasis d m w` whenever `mlsGramMatrix d m w X x` is positive definite. -/
theorem sum_mul_mlsBasis_eq {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hpd : (mlsGramMatrix d m w X x).PosDef) :
    ∀ p ∈ euclideanPolySubspace d m, ∑ x_j ∈ X, p x_j * mlsBasis d m w X x_j x = p x := by
  have hbasis : ∀ ℓ : MvPolynomial.PrincipalLattice d m,
      ∑ x_j ∈ X, (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
        mlsBasis d m w X x_j x =
      (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro ℓ
    have hrow := congrFun (mlsGramMatrix_mulVec_mlsLagrangeCoeffs hpd) ℓ
    calc ∑ x_j ∈ X, (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
            mlsBasis d m w X x_j x
        = ∑ x_j ∈ X, ∑ k, w x x_j *
            (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
            (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
            mlsLagrangeCoeffs d m w X x k := by
          refine Finset.sum_congr rfl fun x_j _ ↦ ?_
          rw [mlsBasis_def, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k, (∑ x_j ∈ X, w x x_j *
            (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
            (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j) *
            mlsLagrangeCoeffs d m w X x k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (mlsGramMatrix d m w X x *ᵥ mlsLagrangeCoeffs d m w X x) ℓ := rfl
      _ = (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x := hrow
  intro p hp
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨ℓ, rfl⟩ := hu
    simpa [coe_euclideanPolyBasis] using hbasis ℓ
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu, hv]
  | smul c u _ hu =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu]

private lemma sum_mlsBasis_mul_sub_div_weight_eq_zero {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ x_j ∈ X, w x x_j ≠ 0)
    (hpd : (mlsGramMatrix d m w X x).PosDef)
    {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : ∀ p ∈ euclideanPolySubspace d m, ∑ x_j ∈ X, p x_j * a x_j = p x) :
    ∑ x_j ∈ X, mlsBasis d m w X x_j x * (a x_j - mlsBasis d m w X x_j x) / w x x_j = 0 := by
  have horth : ∀ p ∈ euclideanPolySubspace d m,
      ∑ x_j ∈ X, p x_j * (a x_j - mlsBasis d m w X x_j x) = 0 := fun p hp ↦ by
    simp only [mul_sub, Finset.sum_sub_distrib, ha p hp, sum_mul_mlsBasis_eq hpd p hp, sub_self]
  calc ∑ x_j ∈ X, mlsBasis d m w X x_j x * (a x_j - mlsBasis d m w X x_j x) / w x x_j
      = ∑ x_j ∈ X,
          (∑ k, mlsLagrangeCoeffs d m w X x k *
            (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j) *
            (a x_j - mlsBasis d m w X x_j x) := by
        refine Finset.sum_congr rfl fun x_j hx_j ↦ ?_
        rw [mlsBasis_def, mul_assoc, mul_div_cancel_left₀ _ (hw x_j hx_j)]
    _ = ∑ k, mlsLagrangeCoeffs d m w X x k *
          ∑ x_j ∈ X, (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
            (a x_j - mlsBasis d m w X x_j x) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x_j _ ↦ by ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [horth _ (euclideanPolyBasis d m k).2, mul_zero]

/-- **Quadratic energy optimality of MLS weights**: among all nodal coefficient families `a`
reproducing $\Pi_m(\mathbb{R}^d)$ at `x`, `mlsBasis d m w X · x` uniquely minimizes the
weighted $\ell^2$ energy $\sum_{x_j \in X} a(x_j)^2 / w(x, x_j)$. -/
theorem sum_sq_div_weight_mlsBasis_le {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ x_j ∈ X, 0 < w x x_j)
    (huni : IsPolyUnisolventOn d m (Subtype.val : X → EuclideanSpace ℝ (Fin d)))
    {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : ∀ p ∈ euclideanPolySubspace d m, ∑ x_j ∈ X, p x_j * a x_j = p x) :
    ∑ x_j ∈ X, (mlsBasis d m w X x_j x) ^ 2 / w x x_j ≤
      ∑ x_j ∈ X, (a x_j) ^ 2 / w x x_j := by
  have hpd := posDef_mlsGramMatrix hw huni
  have hcross := sum_mlsBasis_mul_sub_div_weight_eq_zero
    (fun x_j hx_j ↦ (hw x_j hx_j).ne') hpd ha
  have hident :
      (∑ x_j ∈ X,
        ((mlsBasis d m w X x_j x) ^ 2 / w x x_j +
          (a x_j - mlsBasis d m w X x_j x) ^ 2 / w x x_j)) +
        2 * (∑ x_j ∈ X,
          mlsBasis d m w X x_j x * (a x_j - mlsBasis d m w X x_j x) / w x x_j) =
      ∑ x_j ∈ X, (a x_j) ^ 2 / w x x_j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x_j _ ↦ ?_
    ring
  rw [Finset.sum_add_distrib] at hident
  have hrem_nonneg : 0 ≤ ∑ x_j ∈ X, (a x_j - mlsBasis d m w X x_j x) ^ 2 / w x x_j :=
    Finset.sum_nonneg fun x_j hx_j ↦ div_nonneg (sq_nonneg _) (hw x_j hx_j).le
  linarith

/-- Uniqueness of the quadratic energy minimizer `mlsBasis d m w X · x` on `X`. -/
theorem eq_mlsBasis_of_sum_sq_div_weight_eq {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ x_j ∈ X, 0 < w x x_j)
    (huni : IsPolyUnisolventOn d m (Subtype.val : X → EuclideanSpace ℝ (Fin d)))
    {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : ∀ p ∈ euclideanPolySubspace d m, ∑ x_j ∈ X, p x_j * a x_j = p x)
    (heq : ∑ x_j ∈ X, (a x_j) ^ 2 / w x x_j =
      ∑ x_j ∈ X, (mlsBasis d m w X x_j x) ^ 2 / w x x_j) :
    ∀ x_j ∈ X, a x_j = mlsBasis d m w X x_j x := by
  have hpd := posDef_mlsGramMatrix hw huni
  have hcross := sum_mlsBasis_mul_sub_div_weight_eq_zero
    (fun x_j hx_j ↦ (hw x_j hx_j).ne') hpd ha
  have hident :
      (∑ x_j ∈ X,
        ((mlsBasis d m w X x_j x) ^ 2 / w x x_j +
          (a x_j - mlsBasis d m w X x_j x) ^ 2 / w x x_j)) +
        2 * (∑ x_j ∈ X,
          mlsBasis d m w X x_j x * (a x_j - mlsBasis d m w X x_j x) / w x x_j) =
      ∑ x_j ∈ X, (a x_j) ^ 2 / w x x_j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x_j _ ↦ ?_
    ring
  rw [Finset.sum_add_distrib] at hident
  have hrem_zero : ∑ x_j ∈ X, (a x_j - mlsBasis d m w X x_j x) ^ 2 / w x x_j = 0 := by linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x_j hx_j ↦ div_nonneg (sq_nonneg _) (hw x_j hx_j).le)).mp hrem_zero
  intro x_j hx_j
  have hdiv0 := hterm_zero x_j hx_j
  have hsq0 : (a x_j - mlsBasis d m w X x_j x) ^ 2 = 0 := by
    rwa [div_eq_zero_iff, or_iff_left (hw x_j hx_j).ne'] at hdiv0
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Local moving least squares polynomial $p^*_x \in \Pi_m(\mathbb{R}^d)$ minimizing
$\sum_{x_j \in X} (f(x_j) - p(x_j))^2 w(x, x_j)$. -/
noncomputable def mlsPoly (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k, ((mlsGramMatrix d m w X x)⁻¹ *ᵥ
    fun ℓ ↦ ∑ x_j ∈ X, w x x_j * f x_j *
      (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j) k *
    (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) y

/-- For every `x`, `mlsPoly d m w f X x` lies in `euclideanPolySubspace d m`. -/
theorem mlsPoly_mem_euclideanPolySubspace (d m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    mlsPoly d m w f X x ∈ euclideanPolySubspace d m := by
  have heq : mlsPoly d m w f X x =
      (∑ k, (((mlsGramMatrix d m w X x)⁻¹ *ᵥ
        fun ℓ ↦ ∑ x_j ∈ X, w x x_j * f x_j *
          (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j) k) •
        (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    ext y
    simp only [mlsPoly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem (euclideanPolySubspace d m) fun k _ ↦
    (euclideanPolySubspace d m).smul_mem _ (euclideanPolyBasis d m k).2

/-- Evaluating the optimal MLS polynomial $p^*_x$ at $x$ recovers $z_{f,X}(x) =
\sum_{x_j \in X} f(x_j) a_j^*(x)$. -/
theorem mlsPoly_apply_self_eq_mlsApproximant {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hpd : (mlsGramMatrix d m w X x).PosDef) :
    mlsPoly d m w f X x x = mlsApproximant d m w f X x := by
  let pvec : MvPolynomial.PrincipalLattice d m → ℝ :=
    fun ℓ ↦ (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x
  let bvec : MvPolynomial.PrincipalLattice d m → ℝ :=
    fun ℓ ↦ ∑ x_j ∈ X, w x x_j * f x_j *
      (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j
  have hsymm_inv : ((mlsGramMatrix d m w X x)⁻¹)ᵀ = (mlsGramMatrix d m w X x)⁻¹ := by
    have hs : (mlsGramMatrix d m w X x)ᵀ = mlsGramMatrix d m w X x := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isHermitian_mlsGramMatrix d m w X x).eq
    rw [Matrix.transpose_nonsing_inv, hs]
  have hdot :
      dotProduct pvec ((mlsGramMatrix d m w X x)⁻¹ *ᵥ bvec) =
        dotProduct (((mlsGramMatrix d m w X x)⁻¹) *ᵥ pvec) bvec := by
    calc dotProduct pvec ((mlsGramMatrix d m w X x)⁻¹ *ᵥ bvec)
        = dotProduct (vecMul pvec (mlsGramMatrix d m w X x)⁻¹) bvec :=
          Matrix.dotProduct_mulVec pvec _ bvec
      _ = dotProduct (((mlsGramMatrix d m w X x)⁻¹)ᵀ *ᵥ pvec) bvec := by
          rw [Matrix.mulVec_transpose]
      _ = dotProduct (((mlsGramMatrix d m w X x)⁻¹) *ᵥ pvec) bvec := by rw [hsymm_inv]
  have _ := hpd
  calc mlsPoly d m w f X x x
      = dotProduct pvec ((mlsGramMatrix d m w X x)⁻¹ *ᵥ bvec) := by
        simp only [mlsPoly, dotProduct, pvec, bvec, mul_comm]
    _ = dotProduct (((mlsGramMatrix d m w X x)⁻¹) *ᵥ pvec) bvec := hdot
    _ = ∑ k, mlsLagrangeCoeffs d m w X x k *
          ∑ x_j ∈ X, w x x_j * f x_j *
            (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j := rfl
    _ = ∑ x_j ∈ X, f x_j * mlsBasis d m w X x_j x := by
        simp only [Finset.mul_sum, mlsBasis_def]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x_j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = mlsApproximant d m w f X x := rfl

/-- **Primal weighted polynomial least-squares optimality**: `mlsPoly d m w f X x` minimizes
$\sum_{x_j \in X} (f(x_j) - q(x_j))^2 w(x, x_j)$ over all $q \in \Pi_m(\mathbb{R}^d)$. -/
theorem weighted_lsq_mlsPoly_le {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ x_j ∈ X, 0 < w x x_j)
    (huni : IsPolyUnisolventOn d m (Subtype.val : X → EuclideanSpace ℝ (Fin d)))
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ euclideanPolySubspace d m) :
    ∑ x_j ∈ X, (f x_j - mlsPoly d m w f X x x_j) ^ 2 * w x x_j ≤
      ∑ x_j ∈ X, (f x_j - q x_j) ^ 2 * w x x_j := by
  have hpd := posDef_mlsGramMatrix hw huni
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  let c : MvPolynomial.PrincipalLattice d m → ℝ :=
    (mlsGramMatrix d m w X x)⁻¹ *ᵥ
      fun ℓ ↦ ∑ x_j ∈ X, w x x_j * f x_j *
        (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j
  have hnormal : ∀ ℓ : MvPolynomial.PrincipalLattice d m,
      ∑ x_j ∈ X, w x x_j * (f x_j - mlsPoly d m w f X x x_j) *
        (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j = 0 := by
    intro ℓ
    have hmul := congrFun (by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] :
        mlsGramMatrix d m w X x *ᵥ c =
          fun r ↦ ∑ x_j ∈ X, w x x_j * f x_j *
            (euclideanPolyBasis d m r : EuclideanSpace ℝ (Fin d) → ℝ) x_j) ℓ
    have hpoly_sum :
        ∑ x_j ∈ X, w x x_j * mlsPoly d m w f X x x_j *
          (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j =
        (mlsGramMatrix d m w X x *ᵥ c) ℓ := by
      change ∑ x_j ∈ X, w x x_j *
          (∑ k, c k * (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j) *
          (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j =
        ∑ k, (∑ x_j ∈ X, w x x_j *
          (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j *
          (euclideanPolyBasis d m k : EuclideanSpace ℝ (Fin d) → ℝ) x_j) * c k
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x_j _ ↦ by ring
    calc ∑ x_j ∈ X, w x x_j * (f x_j - mlsPoly d m w f X x x_j) *
            (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j
        = (∑ x_j ∈ X, w x x_j * f x_j *
              (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j) -
            (∑ x_j ∈ X, w x x_j * mlsPoly d m w f X x x_j *
              (euclideanPolyBasis d m ℓ : EuclideanSpace ℝ (Fin d) → ℝ) x_j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x_j _ ↦ by ring
      _ = 0 := by rw [hpoly_sum, hmul, sub_self]
  have horth_poly : ∀ r ∈ euclideanPolySubspace d m,
      ∑ x_j ∈ X, w x x_j * (f x_j - mlsPoly d m w f X x x_j) * r x_j = 0 := by
    intro r hr
    rw [euclideanPolySubspace_def] at hr
    induction hr using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨ℓ, rfl⟩ := hu
      simpa [coe_euclideanPolyBasis] using hnormal ℓ
    | zero => simp
    | add u v _ _ hu hv =>
      have hlin : ∑ x_j ∈ X, w x x_j * (f x_j - mlsPoly d m w f X x x_j) * (u + v) x_j =
          (∑ x_j ∈ X, w x x_j * (f x_j - mlsPoly d m w f X x x_j) * u x_j) +
            (∑ x_j ∈ X, w x x_j * (f x_j - mlsPoly d m w f X x x_j) * v x_j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x_j _ ↦ by simp only [Pi.add_apply]; ring
      rw [hlin, hu, hv, add_zero]
    | smul a u _ hu =>
      have hlin : ∑ x_j ∈ X, w x x_j * (f x_j - mlsPoly d m w f X x x_j) * (a • u) x_j =
          a * ∑ x_j ∈ X, w x x_j * (f x_j - mlsPoly d m w f X x x_j) * u x_j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x_j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin, hu, mul_zero]
  have hdiff_mem : mlsPoly d m w f X x - q ∈ euclideanPolySubspace d m :=
    (euclideanPolySubspace d m).sub_mem (mlsPoly_mem_euclideanPolySubspace d m w f X x) hq
  have hcross := horth_poly _ hdiff_mem
  have hpyth :
      (∑ x_j ∈ X, (f x_j - mlsPoly d m w f X x x_j) ^ 2 * w x x_j) +
        (∑ x_j ∈ X, (mlsPoly d m w f X x x_j - q x_j) ^ 2 * w x x_j) +
        2 * (∑ x_j ∈ X, w x x_j * (f x_j - mlsPoly d m w f X x x_j) *
          (mlsPoly d m w f X x - q) x_j) =
      ∑ x_j ∈ X, (f x_j - q x_j) ^ 2 * w x x_j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x_j _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  have hrem_nonneg : 0 ≤ ∑ x_j ∈ X, (mlsPoly d m w f X x x_j - q x_j) ^ 2 * w x x_j :=
    Finset.sum_nonneg fun x_j hx_j ↦ mul_nonneg (sq_nonneg _) (hw x_j hx_j).le
  linarith

/-- Uniqueness of the primal weighted least-squares polynomial `mlsPoly d m w f X x`. -/
theorem eq_mlsPoly_of_weighted_lsq_eq {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ x_j ∈ X, 0 < w x x_j)
    (huni : IsPolyUnisolventOn d m (Subtype.val : X → EuclideanSpace ℝ (Fin d)))
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ euclideanPolySubspace d m)
    (heq : ∑ x_j ∈ X, (f x_j - q x_j) ^ 2 * w x x_j =
      ∑ x_j ∈ X, (f x_j - mlsPoly d m w f X x x_j) ^ 2 * w x x_j) :
    q = mlsPoly d m w f X x := by
  have hdiff_mem : mlsPoly d m w f X x - q ∈ euclideanPolySubspace d m :=
    (euclideanPolySubspace d m).sub_mem (mlsPoly_mem_euclideanPolySubspace d m w f X x) hq
  have hnode : ∀ x_j ∈ X, mlsPoly d m w f X x x_j = q x_j := by
    intro x_j hx_j
    by_contra hne
    let ε : ℝ := 1 / 2
    let p_mid : EuclideanSpace ℝ (Fin d) → ℝ :=
      mlsPoly d m w f X x + ε • (q - mlsPoly d m w f X x)
    have hstep : ∑ x_i ∈ X, (f x_i - p_mid x_i) ^ 2 * w x x_i <
        ∑ x_i ∈ X, (f x_i - q x_i) ^ 2 * w x x_i := by
      have hconv_eq : ∀ x_i ∈ X,
          (f x_i - p_mid x_i) ^ 2 * w x x_i =
            (1 / 2 : ℝ) * ((f x_i - mlsPoly d m w f X x x_i) ^ 2 * w x x_i) +
            (1 / 2 : ℝ) * ((f x_i - q x_i) ^ 2 * w x x_i) -
            (1 / 4 : ℝ) * ((mlsPoly d m w f X x x_i - q x_i) ^ 2 * w x x_i) := by
        intro x_i _
        simp only [p_mid, ε, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [Finset.sum_congr rfl hconv_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hpos_term :
          0 < ∑ x_i ∈ X, (mlsPoly d m w f X x x_i - q x_i) ^ 2 * w x x_i :=
        Finset.sum_pos' (fun x_i hx_i ↦ mul_nonneg (sq_nonneg _) (hw x_i hx_i).le)
          ⟨x_j, hx_j, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (hw x_j hx_j)⟩
      linarith
    have hmem_mid : p_mid ∈ euclideanPolySubspace d m :=
      (euclideanPolySubspace d m).add_mem (mlsPoly_mem_euclideanPolySubspace d m w f X x)
        ((euclideanPolySubspace d m).smul_mem _
          ((euclideanPolySubspace d m).sub_mem hq (mlsPoly_mem_euclideanPolySubspace d m w f X x)))
    linarith [weighted_lsq_mlsPoly_le f hw huni hmem_mid]
  have hzero : mlsPoly d m w f X x - q = 0 :=
    isPolyUnisolventOn_iff.mp huni _ hdiff_mem fun j ↦ sub_eq_zero.mpr (hnode j.1 j.2)
  exact (sub_eq_zero.mp hzero).symm

/-! ### 2. Gaussian Weight Regularity ($C^\infty$) and the Shepard Case $m = 0$ -/

/-- Gaussian moving-least-squares weight
$w(x, y) = \exp(-\nu (\|x - y\|_2 / \delta)^2)$. -/
noncomputable def gaussianWeight {d : ℕ} (ν δ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-ν * (‖x - y‖ / δ) ^ 2)

/-- Definitional unfolding of `gaussianWeight`. -/
theorem gaussianWeight_def {d : ℕ} (ν δ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWeight ν δ x y = Real.exp (-ν * (‖x - y‖ / δ) ^ 2) := rfl

/-- `gaussianWeight ν δ x y` is strictly positive for all `ν, δ, x, y`. -/
theorem gaussianWeight_pos {d : ℕ} (ν δ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianWeight ν δ x y :=
  Real.exp_pos _

/-- For fixed `y`, `x ↦ gaussianWeight ν δ x y` is $C^\infty$ (`ContDiff ℝ ⊤`) on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_gaussianWeight_left {d : ℕ} (ν δ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (fun x ↦ gaussianWeight ν δ x y) := by
  have heq : (fun x ↦ gaussianWeight ν δ x y) =
      fun x ↦ Real.exp ((-ν / δ ^ 2) * ∑ i : Fin d, (x i - y i) ^ 2) := by
    ext x
    rw [gaussianWeight_def, div_pow, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  rw [heq]
  have hcoord : ∀ i : Fin d, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
  exact Real.contDiff_exp.comp (contDiff_const.mul
    (ContDiff.sum fun i _ ↦ (((hcoord i).sub contDiff_const).pow 2)))

private lemma contDiff_matrix_inv_of_isUnit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : E → Matrix ι ι ℝ} (hA : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ A x i j))
    (hunit : ∀ x, IsUnit (A x)) (i j : ι) :
    ContDiff ℝ ⊤ (fun x ↦ (A x)⁻¹ i j) := by
  have hdet_cd : ContDiff ℝ ⊤ (fun x ↦ (A x).det) := by
    simp_rw [Matrix.det_apply]
    exact ContDiff.sum fun σ _ ↦
      (contDiff_prod (𝕜 := ℝ) fun k _ ↦ hA (σ k) k).const_smul _
  have hdet_ne : ∀ x, (A x).det ≠ 0 := fun x ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (A x)).mp (hunit x))
  have hadj_cd : ContDiff ℝ ⊤ (fun x ↦ (A x).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    exact ContDiff.sum fun σ _ ↦
      (contDiff_prod (𝕜 := ℝ) fun k _ ↦ by
        by_cases hjk : σ k = j
        · simp only [hjk, Matrix.updateRow_self]
          exact contDiff_const
        · simp only [hjk, ne_eq, not_false_eq_true, Matrix.updateRow_ne]
          exact hA (σ k) k).const_smul _
  have hinv_eq : (fun x ↦ (A x)⁻¹ i j) = fun x ↦ ((A x).det)⁻¹ * (A x).adjugate i j := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hinv_eq]
  exact (hdet_cd.inv hdet_ne).mul hadj_cd

/-- **$C^\infty$ smoothness of Gaussian MLS basis functions**: when `X` is globally
$\Pi_m(\mathbb{R}^d)$-unisolvent, each Gaussian MLS basis function
$x \mapsto a_j^*(x)$ belongs to $C^\infty(\mathbb{R}^d)$. -/
theorem contDiff_mlsBasis_gaussianWeight {d m : ℕ} (ν δ : ℝ)
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (huni : IsPolyUnisolventOn d m (Subtype.val : X → EuclideanSpace ℝ (Fin d)))
    (x_j : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (fun x ↦ mlsBasis d m (gaussianWeight ν δ) X x_j x) := by
  classical
  have hG_cd : ∀ k ℓ, ContDiff ℝ ⊤ (fun x ↦ mlsGramMatrix d m (gaussianWeight ν δ) X x k ℓ) :=
    fun k ℓ ↦ ContDiff.sum fun x_i _ ↦
      ((contDiff_gaussianWeight_left ν δ x_i).mul contDiff_const).mul contDiff_const
  have hG_unit : ∀ x, IsUnit (mlsGramMatrix d m (gaussianWeight ν δ) X x) := fun x ↦
    (posDef_mlsGramMatrix (fun x_i _ ↦ gaussianWeight_pos ν δ x x_i) huni).isUnit
  have hlam_cd : ∀ k, ContDiff ℝ ⊤ (fun x ↦ mlsLagrangeCoeffs d m (gaussianWeight ν δ) X x k) :=
    fun k ↦ ContDiff.sum fun ℓ _ ↦
      (contDiff_matrix_inv_of_isUnit hG_cd hG_unit k ℓ).mul
        (contDiff_of_mem_euclideanPolySubspace (euclideanPolyBasis d m ℓ).2 ⊤)
  exact (contDiff_gaussianWeight_left ν δ x_j).mul
    (ContDiff.sum fun k _ ↦ (hlam_cd k).mul contDiff_const)

/-- **$C^\infty$ smoothness of the Gaussian MLS approximant**: when `X` is globally
$\Pi_m(\mathbb{R}^d)$-unisolvent, the Gaussian MLS approximant
$z_{f,X}(x) = \sum_{x_j \in X} f(x_j) a_j^*(x)$ belongs to $C^\infty(\mathbb{R}^d)$ for any
function `f`. -/
theorem contDiff_mlsApproximant_gaussianWeight {d m : ℕ} (ν δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (huni : IsPolyUnisolventOn d m (Subtype.val : X → EuclideanSpace ℝ (Fin d))) :
    ContDiff ℝ ⊤ (mlsApproximant d m (gaussianWeight ν δ) f X) := by
  refine ContDiff.sum fun x_j _ ↦ ?_
  exact contDiff_const.mul (contDiff_mlsBasis_gaussianWeight ν δ huni x_j)

/-- **Shepard special case $m = 0$**: for constant polynomial reproduction (`m = 0`) and any
positive weight `w` on a nonempty node set `X`, the MLS basis reduces to normalized Shepard
weights $a_j^*(x) = w(x, x_j) / \sum_{x_i \in X} w(x, x_i)$. -/
theorem mlsBasis_zero_eq_shepard {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hw : ∀ x_i ∈ X, 0 < w x x_i)
    (x_j : EuclideanSpace ℝ (Fin d)) :
    mlsBasis d 0 w X x_j x = w x x_j / ∑ x_i ∈ X, w x x_i := by
  have hsum_pos : 0 < ∑ x_i ∈ X, w x x_i := Finset.sum_pos hw hX
  let k₀ : MvPolynomial.PrincipalLattice d 0 := ⟨0, by simp⟩
  have hk₀_uniq : ∀ k : MvPolynomial.PrincipalLattice d 0, k = k₀ := fun k ↦ by
    ext i
    exact Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans k.2)
  have hk₀_eval : ∀ y : EuclideanSpace ℝ (Fin d),
      (euclideanPolyBasis d 0 k₀ : EuclideanSpace ℝ (Fin d) → ℝ) y = 1 := fun y ↦ by
    simp [k₀]
  have hG_entry : mlsGramMatrix d 0 w X x k₀ k₀ = ∑ x_i ∈ X, w x x_i := by
    rw [mlsGramMatrix_apply]
    refine Finset.sum_congr rfl fun x_i _ ↦ ?_
    rw [hk₀_eval, mul_one, mul_one]
  have hinv_entry : (mlsGramMatrix d 0 w X x)⁻¹ k₀ k₀ = (∑ x_i ∈ X, w x x_i)⁻¹ := by
    have hmul : (mlsGramMatrix d 0 w X x * (mlsGramMatrix d 0 w X x)⁻¹) k₀ k₀ = 1 := by
      have hdet : (mlsGramMatrix d 0 w X x).det = ∑ x_i ∈ X, w x x_i := by
        rw [Matrix.det_apply]
        have hsub : Subsingleton (MvPolynomial.PrincipalLattice d 0) :=
          ⟨fun a b ↦ (hk₀_uniq a).trans (hk₀_uniq b).symm⟩
        rw [Fintype.sum_eq_single (1 : Equiv.Perm (MvPolynomial.PrincipalLattice d 0))
          (fun σ hσ ↦ False.elim (hσ (Subsingleton.elim _ _)))]
        simp [Fintype.prod_eq_single k₀ (fun k hk ↦ False.elim (hk (hk₀_uniq k))), k₀]
      have hdet_unit : IsUnit (mlsGramMatrix d 0 w X x).det := by
        rw [hdet]
        exact IsUnit.mk0 _ hsum_pos.ne'
      rw [Matrix.mul_nonsing_inv (mlsGramMatrix d 0 w X x) hdet_unit, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Fintype.sum_eq_single k₀
      (fun k hk ↦ False.elim (hk (hk₀_uniq k))), hG_entry] at hmul
    exact ((mul_eq_one_iff_inv_eq₀ hsum_pos.ne').mp hmul).symm
  rw [mlsBasis_def, Fintype.sum_eq_single k₀ (fun k hk ↦ False.elim (hk (hk₀_uniq k))),
    mlsLagrangeCoeffs_def, Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single k₀ (fun k hk ↦ False.elim (hk (hk₀_uniq k))),
    hinv_entry, hk₀_eval, hk₀_eval, mul_one, mul_one, div_eq_mul_inv]

/-- Shepard formula for the $m = 0$ MLS approximant:
$z_{f,X}(x) = \sum_{x_j \in X} f(x_j) \frac{w(x, x_j)}{\sum_{x_i \in X} w(x, x_i)}$. -/
theorem mlsApproximant_zero_eq_shepard {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hw : ∀ x_i ∈ X, 0 < w x x_i) :
    mlsApproximant d 0 w f X x =
      ∑ x_j ∈ X, f x_j * (w x x_j / ∑ x_i ∈ X, w x x_i) := by
  rw [mlsApproximant_def, quasiInterpolant_def]
  exact Finset.sum_congr rfl fun x_j _ ↦ by rw [mlsBasis_zero_eq_shepard hX hw x_j]

end Papers.arxiv_2411_14933
