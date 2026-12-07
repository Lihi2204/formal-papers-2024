module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. O. Heymans, N. F. Svaiter, B. F.
   Svaiter, A. M. S. Macêdo, "Bounds in partition functions of the continuous random field Ising
   model", arXiv:2408.14184 (v1), https://arxiv.org/abs/2408.14184v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14184.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Partition Function Bounds for the Continuous Random Field Ising Model

Formalization of Section 5 ("Interacting theory" and "Bounds in partition functions") of
G. O. Heymans, N. F. Svaiter, B. F. Svaiter, and A. M. S. Macêdo, *"Bounds in partition
functions of the continuous random field Ising model"* (`arXiv:2408.14184v1`).

## Main declarations

- `norm_l2_le_norm_l1`, `norm_l1_le_sqrt_mul_norm_l2`,
  `sq_norm_l2_div_sqrt_le_sq_norm_l4`, `sq_norm_l4_le_sq_norm_l2`,
  `pow_four_norm_l2_div_le_sum_pow_four`, `sum_pow_four_le_pow_four_norm_l2`:
  finite-dimensional $\ell^1$, $\ell^2$, and $\ell^4$ norm comparisons on $\mathbb{R}^k$.
- `sum_sq_orthogonal_invariant`, `norm_l2_orthogonal_invariant`,
  `continuumCubicAnisotropicAction_bounds`: orthogonal invariance of the Euclidean $\ell^2$
  norm and two-sided comparison between the cubic anisotropic interaction $S_{\mathrm{CA}}^{(k)}$
  and the $\mathcal{O}(k)$-symmetric quartic interaction $S_{\mathcal{O}(k)}$.
- `continuumEffectiveAction_bounds`, `latticeEffectiveAction_bounds`,
  `continuumBoundAction_diagonalize`, `latticeBoundAction_diagonalize`,
  `continuumDiagonalizedBoundAction_z2_orthogonal_symm`,
  `latticeDiagonalizedBoundAction_z2_orthogonal_symm`: upper and lower bounding actions
  $S_{\mathrm{L}}^{(k)} \le S_{\mathrm{eff}}^{(k)} \le S_{\mathrm{U}}^{(k)}$, their orthogonal
  diagonalization, and their $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ invariance.
- `integrable_exp_neg_latticeUpperAction`, `integrable_exp_neg_latticeLowerAction`,
  `integrable_exp_neg_latticeEffectiveAction`, `latticeLowerPartition_pos`,
  `latticeUpperPartition_pos`, `latticeLowerPartition_le_effective`,
  `effective_le_latticeUpperPartition`: Lebesgue integrability and positivity of the lattice
  Boltzmann weights for positive semidefinite kinetic kernels and the partition function sandwich
  $Z_{\mathrm{L}}^{(k)} \le \mathbb{E}[Z^k] \le Z_{\mathrm{U}}^{(k)}$.

## Source correspondence

- `main.tex` (`arXiv:2408.14184v1`): Eqs. (19)–(32) (`main.tex:445–544`).
-/

namespace Papers.arxiv_2408_14184

open MeasureTheory Real Set
open scoped InnerProductSpace Matrix

public section

/-! ### Finite-Dimensional $\ell^1$, $\ell^2$, and $\ell^4$ Norm Inequalities -/

/-- The $\ell^2$ norm on $\mathbb{R}^k$ is bounded above by the $\ell^1$ norm:
$\|a\|_2 \le \|a\|_1$. -/
theorem norm_l2_le_norm_l1 {k : ℕ} (a : Fin k → ℝ) :
    Real.sqrt (∑ i : Fin k, a i ^ 2) ≤ ∑ i : Fin k, |a i| := by
  refine Real.sqrt_le_left (Finset.sum_nonneg fun i _ ↦ abs_nonneg (a i)) |>.mpr ?_
  calc ∑ i : Fin k, a i ^ 2
      = ∑ i : Fin k, |a i| ^ 2 := by simp [sq_abs]
    _ ≤ (∑ i : Fin k, |a i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (a i)

/-- The $\ell^1$ norm on $\mathbb{R}^k$ is bounded above by $\sqrt{k}\,\|a\|_2$
via the Cauchy–Schwarz inequality. -/
theorem norm_l1_le_sqrt_mul_norm_l2 {k : ℕ} (a : Fin k → ℝ) :
    ∑ i : Fin k, |a i| ≤ Real.sqrt k * Real.sqrt (∑ i : Fin k, a i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun i ↦ |a i|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  have hsq_sum : 0 ≤ ∑ i : Fin k, a i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
  have h_rhs :
      (Real.sqrt k * Real.sqrt (∑ i : Fin k, a i ^ 2)) ^ 2 =
        (∑ i : Fin k, a i ^ 2) * (k : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt hsq_sum, mul_comm]
  have h_nonneg : 0 ≤ Real.sqrt k * Real.sqrt (∑ i : Fin k, a i ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Lower comparison between squared $\ell^2$ and $\ell^4$ norms on $\mathbb{R}^k$ for $k \ge 1$:
$\|v\|_2^2 / \sqrt{k} \le \|v\|_4^2$. -/
theorem sq_norm_l2_div_sqrt_le_sq_norm_l4 {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ) :
    (∑ i : Fin k, v i ^ 2) / Real.sqrt k ≤ Real.sqrt (∑ i : Fin k, v i ^ 4) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  rw [div_le_iff₀ hsqrt_pos]
  have h := norm_l1_le_sqrt_mul_norm_l2 (fun i : Fin k ↦ v i ^ 2)
  have h1 : ∀ i : Fin k, |v i ^ 2| = v i ^ 2 := fun i ↦ abs_of_nonneg (sq_nonneg (v i))
  have h2 : ∀ i : Fin k, (v i ^ 2) ^ 2 = v i ^ 4 := fun i ↦ by ring
  simp only [h1, h2] at h
  linarith

/-- Upper comparison between squared $\ell^4$ and $\ell^2$ norms on $\mathbb{R}^k$:
$\|v\|_4^2 \le \|v\|_2^2$. -/
theorem sq_norm_l4_le_sq_norm_l2 {k : ℕ} (v : Fin k → ℝ) :
    Real.sqrt (∑ i : Fin k, v i ^ 4) ≤ ∑ i : Fin k, v i ^ 2 := by
  have h := norm_l2_le_norm_l1 (fun i : Fin k ↦ v i ^ 2)
  have h1 : ∀ i : Fin k, |v i ^ 2| = v i ^ 2 := fun i ↦ abs_of_nonneg (sq_nonneg (v i))
  have h2 : ∀ i : Fin k, (v i ^ 2) ^ 2 = v i ^ 4 := fun i ↦ by ring
  simpa only [h1, h2] using h

/-- Lower fourth-power comparison on $\mathbb{R}^k$ for $k \ge 1$:
$\|v\|_2^4 / k \le \|v\|_4^4$. -/
theorem pow_four_norm_l2_div_le_sum_pow_four {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ) :
    (∑ i : Fin k, v i ^ 2) ^ 2 / (k : ℝ) ≤ ∑ i : Fin k, v i ^ 4 := by
  have h := sq_norm_l2_div_sqrt_le_sq_norm_l4 hk v
  have h_lhs_nn : 0 ≤ (∑ i : Fin k, v i ^ 2) / Real.sqrt k :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)) (Real.sqrt_nonneg _)
  have hsq : ((∑ i : Fin k, v i ^ 2) / Real.sqrt k) ^ 2 ≤
      (Real.sqrt (∑ i : Fin k, v i ^ 4)) ^ 2 := by
    nlinarith
  have h4_nn : 0 ≤ ∑ i : Fin k, v i ^ 4 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt h4_nn] at hsq
  exact hsq

/-- Upper fourth-power comparison on $\mathbb{R}^k$: $\|v\|_4^4 \le \|v\|_2^4$. -/
theorem sum_pow_four_le_pow_four_norm_l2 {k : ℕ} (v : Fin k → ℝ) :
    ∑ i : Fin k, v i ^ 4 ≤ (∑ i : Fin k, v i ^ 2) ^ 2 := by
  have h := sq_norm_l4_le_sq_norm_l2 v
  have h4_nn : 0 ≤ ∑ i : Fin k, v i ^ 4 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hsq : (Real.sqrt (∑ i : Fin k, v i ^ 4)) ^ 2 ≤ (∑ i : Fin k, v i ^ 2) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (∑ i : Fin k, v i ^ 4)]
  rwa [Real.sq_sqrt h4_nn] at hsq

/-! ### Orthogonal Invariance of $\ell^2$ Norm & Cubic Anisotropic Interaction Bounds -/

private lemma orthogonal_col_inner {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) (j j' : Fin k) :
    ∑ i : Fin k, O i j * O i j' = if j = j' then 1 else 0 := by
  have hmul : star O * O = 1 := Matrix.mem_unitaryGroup_iff'.mp hO
  have hentry := congrFun (congrFun hmul j) j'
  simpa [Matrix.mul_apply, Matrix.one_apply] using hentry

/-- Orthogonal invariance of the squared $\ell^2$ norm on $\mathbb{R}^k$:
$\sum_i (\sum_j O_{ij} v_j)^2 = \sum_i v_i^2$ for $O \in \mathcal{O}(k)$. -/
theorem sum_sq_orthogonal_invariant {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) (v : Fin k → ℝ) :
    ∑ i : Fin k, (∑ j : Fin k, O i j * v j) ^ 2 = ∑ i : Fin k, v i ^ 2 := by
  calc ∑ i : Fin k, (∑ j : Fin k, O i j * v j) ^ 2
      = ∑ i : Fin k, ∑ j : Fin k, ∑ j' : Fin k,
          (O i j * O i j') * (v j * v j') := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ ↦ by ring
    _ = ∑ j : Fin k, ∑ j' : Fin k,
          (∑ i : Fin k, O i j * O i j') * (v j * v j') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ j : Fin k, ∑ j' : Fin k,
          (if j = j' then (1 : ℝ) else 0) * (v j * v j') := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [orthogonal_col_inner hO j j']
    _ = ∑ j : Fin k, v j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [sq]

/-- Orthogonal invariance of the Euclidean norm on `EuclideanSpace ℝ (Fin k)`:
$\|O v\|_2 = \|v\|_2$ for $O \in \mathcal{O}(k)$. -/
theorem norm_l2_orthogonal_invariant {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) (v : Fin k → ℝ) :
    ‖Matrix.toEuclideanLin O (WithLp.toLp 2 v)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  exact sum_sq_orthogonal_invariant hO v

/-- Two-sided comparison between the cubic anisotropic interaction $S_{\mathrm{CA}}^{(k)}$
and the $\mathcal{O}(k)$-symmetric quartic interaction $S_{\mathcal{O}(k)}$ on $\mathbb{R}^d$:
$\frac{1}{k} S_{\mathcal{O}(k)}(\Phi) \le S_{\mathrm{CA}}^{(k)}(\Phi) \le
S_{\mathcal{O}(k)}(\Phi)$. -/
theorem continuumCubicAnisotropicAction_bounds (d : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {lam₀ : ℝ} (hlam : 0 ≤ lam₀)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (h4 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin k, φ i x ^ 4))
    (h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (∑ i : Fin k, φ i x ^ 2) ^ 2)) :
    (1 / (k : ℝ)) * continuumSymmetricQuarticAction d k lam₀ φ ≤
        continuumCubicAnisotropicAction d k lam₀ φ ∧
      continuumCubicAnisotropicAction d k lam₀ φ ≤
        continuumSymmetricQuarticAction d k lam₀ φ := by
  rw [continuumCubicAnisotropicAction_apply, continuumSymmetricQuarticAction_apply]
  have hc : 0 ≤ lam₀ / 24 := by positivity
  constructor
  · have h_int_le :
        (∫ x : EuclideanSpace ℝ (Fin d), (∑ i : Fin k, φ i x ^ 2) ^ 2 / (k : ℝ)) ≤
          ∫ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin k, φ i x ^ 4 :=
      MeasureTheory.integral_mono (h2.div_const (k : ℝ)) h4 fun x ↦
        pow_four_norm_l2_div_le_sum_pow_four hk (fun i ↦ φ i x)
    rw [MeasureTheory.integral_div] at h_int_le
    calc (1 / (k : ℝ)) * ((lam₀ / 24) *
            ∫ x : EuclideanSpace ℝ (Fin d), (∑ i : Fin k, φ i x ^ 2) ^ 2)
        = (lam₀ / 24) *
            ((∫ x : EuclideanSpace ℝ (Fin d), (∑ i : Fin k, φ i x ^ 2) ^ 2) / (k : ℝ)) := by
          ring
      _ ≤ (lam₀ / 24) * ∫ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin k, φ i x ^ 4 :=
          mul_le_mul_of_nonneg_left h_int_le hc
  · have h_int_le :
        (∫ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin k, φ i x ^ 4) ≤
          ∫ x : EuclideanSpace ℝ (Fin d), (∑ i : Fin k, φ i x ^ 2) ^ 2 :=
      MeasureTheory.integral_mono h4 h2 fun x ↦
        sum_pow_four_le_pow_four_norm_l2 (fun i ↦ φ i x)
    exact mul_le_mul_of_nonneg_left h_int_le hc

/-! ### Action Sandwich Inequalities & $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ Symmetry -/

/-- Sandwich inequality for the continuum $k$-field effective action on $\mathbb{R}^d$:
$S_{\mathrm{L}}^{(k)}(\Phi, j) \le S_{\mathrm{eff}}^{(k)}(\Phi, j) \le
S_{\mathrm{U}}^{(k)}(\Phi, j)$. -/
theorem continuumEffectiveAction_bounds (d : ℕ) {k : ℕ} (hk : 1 ≤ k) (m₀ : ℝ)
    {lam₀ : ℝ} (hlam : 0 ≤ lam₀) (σ : ℝ)
    (φ j : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (hL : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin k, (1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) -
        (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x +
        ((lam₀ / k) / 24) * (∑ i : Fin k, φ i x ^ 2) ^ 2 -
        ∑ i : Fin k, φ i x * j i x))
    (hEff : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin k, ((1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) +
          (lam₀ / 24) * φ i x ^ 4) -
        (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x -
        ∑ i : Fin k, φ i x * j i x))
    (hU : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin k, (1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) -
        (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x +
        (lam₀ / 24) * (∑ i : Fin k, φ i x ^ 2) ^ 2 -
        ∑ i : Fin k, φ i x * j i x)) :
    continuumLowerAction d k m₀ lam₀ σ φ j ≤ continuumEffectiveAction d k m₀ lam₀ σ φ j ∧
      continuumEffectiveAction d k m₀ lam₀ σ φ j ≤ continuumUpperAction d k m₀ lam₀ σ φ j := by
  simp_rw [continuumLowerAction_apply, continuumUpperAction_apply, continuumEffectiveAction_apply]
  have hc : 0 ≤ lam₀ / 24 := by positivity
  constructor
  · refine MeasureTheory.integral_mono hL hEff fun x ↦ ?_
    have hq := pow_four_norm_l2_div_le_sum_pow_four hk (fun i ↦ φ i x)
    have hq' : ((lam₀ / k) / 24) * (∑ i : Fin k, φ i x ^ 2) ^ 2 ≤
        (lam₀ / 24) * ∑ i : Fin k, φ i x ^ 4 := by
      calc ((lam₀ / k) / 24) * (∑ i : Fin k, φ i x ^ 2) ^ 2
          = (lam₀ / 24) * ((∑ i : Fin k, φ i x ^ 2) ^ 2 / (k : ℝ)) := by ring
        _ ≤ (lam₀ / 24) * ∑ i : Fin k, φ i x ^ 4 := mul_le_mul_of_nonneg_left hq hc
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · refine MeasureTheory.integral_mono hEff hU fun x ↦ ?_
    have hq := sum_pow_four_le_pow_four_norm_l2 (fun i ↦ φ i x)
    have hq' : (lam₀ / 24) * ∑ i : Fin k, φ i x ^ 4 ≤
        (lam₀ / 24) * (∑ i : Fin k, φ i x ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hq hc
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith

/-- Sandwich inequality for the lattice-regularized $k$-field effective action:
$S_{\mathrm{L},\Lambda}^{(k)}(\Phi, j) \le S_{\mathrm{eff},\Lambda}^{(k)}(\Phi, j) \le
S_{\mathrm{U},\Lambda}^{(k)}(\Phi, j)$. -/
theorem latticeEffectiveAction_bounds {Λ : Type*} [Fintype Λ] {k : ℕ} (hk : 1 ≤ k)
    (K : Matrix Λ Λ ℝ) {lam₀ : ℝ} (hlam : 0 ≤ lam₀) (σ : ℝ)
    (Φ : Fin k → Λ → ℝ) (j : Λ → ℝ) :
    latticeLowerAction k K lam₀ σ Φ j ≤ latticeEffectiveAction k K lam₀ σ Φ j ∧
      latticeEffectiveAction k K lam₀ σ Φ j ≤ latticeUpperAction k K lam₀ σ Φ j := by
  simp only [latticeLowerAction_apply, latticeUpperAction_apply, latticeEffectiveAction_apply,
    latticePureAction_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc : 0 ≤ lam₀ / 24 := by positivity
  have hswap : ∑ i : Fin k, ∑ x : Λ, Φ i x ^ 4 = ∑ x : Λ, ∑ i : Fin k, Φ i x ^ 4 :=
    Finset.sum_comm
  rw [hswap]
  constructor
  · have hq : ((lam₀ / k) / 24) * ∑ x : Λ, (∑ i : Fin k, Φ i x ^ 2) ^ 2 ≤
        (lam₀ / 24) * ∑ x : Λ, ∑ i : Fin k, Φ i x ^ 4 := by
      calc ((lam₀ / k) / 24) * ∑ x : Λ, (∑ i : Fin k, Φ i x ^ 2) ^ 2
          = (lam₀ / 24) * ∑ x : Λ, (∑ i : Fin k, Φ i x ^ 2) ^ 2 / (k : ℝ) := by
            rw [← Finset.sum_div]
            ring
        _ ≤ (lam₀ / 24) * ∑ x : Λ, ∑ i : Fin k, Φ i x ^ 4 := by
            refine mul_le_mul_of_nonneg_left ?_ hc
            exact Finset.sum_le_sum fun x _ ↦
              pow_four_norm_l2_div_le_sum_pow_four hk (fun i ↦ Φ i x)
    linarith
  · have hq : (lam₀ / 24) * ∑ x : Λ, ∑ i : Fin k, Φ i x ^ 4 ≤
        (lam₀ / 24) * ∑ x : Λ, (∑ i : Fin k, Φ i x ^ 2) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hc
      exact Finset.sum_le_sum fun x _ ↦
        sum_pow_four_le_pow_four_norm_l2 (fun i ↦ Φ i x)
    linarith

private lemma orthogonal_col_sum_eq_ite {k : ℕ} (hk : 1 ≤ k) {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hcol0 : ∀ i : Fin k, O i ⟨0, hk⟩ = 1 / Real.sqrt k) (a : Fin k) :
    ∑ i : Fin k, O i a = if (⟨0, hk⟩ : Fin k) = a then Real.sqrt k else 0 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hsqrt_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have h1 : ∀ i : Fin k, O i a = Real.sqrt k * (O i ⟨0, hk⟩ * O i a) := by
    intro i
    rw [hcol0 i]
    field_simp
  calc ∑ i : Fin k, O i a
      = ∑ i : Fin k, Real.sqrt k * (O i ⟨0, hk⟩ * O i a) := Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = Real.sqrt k * ∑ i : Fin k, O i ⟨0, hk⟩ * O i a := by rw [← Finset.mul_sum]
    _ = Real.sqrt k * (if (⟨0, hk⟩ : Fin k) = a then 1 else 0) := by
        rw [orthogonal_col_inner hO ⟨0, hk⟩ a]
    _ = if (⟨0, hk⟩ : Fin k) = a then Real.sqrt k else 0 := by split_ifs <;> ring

private lemma sum_fin_split_zero {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ) :
    ∑ a : Fin k, f a = f ⟨0, hk⟩ + ∑ a : Fin (k - 1), f ⟨a.val + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  rfl

private lemma laplacian_linear_comb {d k : ℕ} (c : Fin k → ℝ)
    (ψ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ∀ a : Fin k, ContDiff ℝ 2 (ψ a)) (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (fun y ↦ ∑ a : Fin k, c a * ψ a y) x =
      ∑ a : Fin k, c a * Laplacian.laplacian (ψ a) x := by
  have hfn : (fun y ↦ ∑ a : Fin k, c a * ψ a y) = ∑ a : Fin k, c a • ψ a := by
    ext y
    simp [smul_eq_mul]
  rw [hfn]
  have h_aux : ∀ (s : Finset (Fin k)),
      Laplacian.laplacian (∑ a ∈ s, c a • ψ a) x =
        ∑ a ∈ s, c a * Laplacian.laplacian (ψ a) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0
      rw [InnerProductSpace.laplacian_const]
      rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hcd1 : ContDiffAt ℝ 2 (c a • ψ a) x :=
        ((hψ a).contDiffAt).const_smul (c a)
      have hcd2 : ContDiffAt ℝ 2 (∑ b ∈ s, c b • ψ b) x := by
        have hcd_eq : (∑ b ∈ s, c b • ψ b) = fun y ↦ ∑ b ∈ s, (c b • ψ b) y := by
          ext y
          simp
        have hcd_all : ContDiff ℝ 2 (∑ b ∈ s, c b • ψ b) := by
          rw [hcd_eq]
          exact ContDiff.sum fun b _ ↦ (hψ b).const_smul (c b)
        exact hcd_all.contDiffAt
      rw [ContDiffAt.laplacian_add hcd1 hcd2,
        InnerProductSpace.laplacian_smul _ (hψ a).contDiffAt, smul_eq_mul, ih]
  exact h_aux Finset.univ

/-- Diagonalization of the source-free continuum upper and lower bounding actions under an
orthogonal transformation $O \in \mathcal{O}(k)$ whose first column is the uniform unit vector
$O_{i0} = 1/\sqrt{k}$. -/
theorem continuumBoundAction_diagonalize (d : ℕ) {k : ℕ} (hk : 1 ≤ k) (m₀ lam₀ σ : ℝ)
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hcol0 : ∀ i : Fin k, O i ⟨0, hk⟩ = 1 / Real.sqrt k)
    (Φ ψ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ∀ a : Fin k, ContDiff ℝ 2 (ψ a))
    (hΦ : ∀ i x, Φ i x = ∑ a : Fin k, O i a * ψ a x) :
    continuumUpperAction d k m₀ lam₀ σ Φ 0 =
        continuumDiagonalizedBoundAction d k m₀ lam₀ σ
          (ψ ⟨0, hk⟩) (fun a ↦ ψ ⟨a.val + 1, by omega⟩) ∧
      continuumLowerAction d k m₀ lam₀ σ Φ 0 =
        continuumDiagonalizedBoundAction d k m₀ (lam₀ / k) σ
          (ψ ⟨0, hk⟩) (fun a ↦ ψ ⟨a.val + 1, by omega⟩) := by
  have h_upper : ∀ (lamSharp : ℝ),
      continuumUpperAction d k m₀ lamSharp σ Φ 0 =
        continuumDiagonalizedBoundAction d k m₀ lamSharp σ
          (ψ ⟨0, hk⟩) (fun a ↦ ψ ⟨a.val + 1, by omega⟩) := by
    intro lamSharp
    rw [continuumUpperAction_apply, continuumDiagonalizedBoundAction_apply]
    congr 1
    ext x
    have hΦi : ∀ i : Fin k, Φ i = fun y ↦ ∑ a : Fin k, O i a * ψ a y := fun i ↦ funext (hΦ i)
    have hkin :
        (∑ i : Fin k, (1 / 2 : ℝ) * Φ i x * (-Laplacian.laplacian (Φ i) x + m₀ ^ 2 * Φ i x)) =
          (1 / 2 : ℝ) * ψ ⟨0, hk⟩ x *
            (-Laplacian.laplacian (ψ ⟨0, hk⟩) x + m₀ ^ 2 * ψ ⟨0, hk⟩ x) +
          ∑ a : Fin (k - 1),
            (1 / 2 : ℝ) * ψ ⟨a.val + 1, by omega⟩ x *
              (-Laplacian.laplacian (ψ ⟨a.val + 1, by omega⟩) x +
                m₀ ^ 2 * ψ ⟨a.val + 1, by omega⟩ x) := by
      have hterm : ∀ i : Fin k,
          (1 / 2 : ℝ) * Φ i x * (-Laplacian.laplacian (Φ i) x + m₀ ^ 2 * Φ i x) =
            ∑ a : Fin k, ∑ b : Fin k, (O i a * O i b) *
              ((1 / 2 : ℝ) * ψ a x * (-Laplacian.laplacian (ψ b) x + m₀ ^ 2 * ψ b x)) := by
        intro i
        rw [hΦi i, laplacian_linear_comb (fun a ↦ O i a) ψ hψ x]
        calc (1 / 2 : ℝ) * (∑ a : Fin k, O i a * ψ a x) *
              (-(∑ b : Fin k, O i b * Laplacian.laplacian (ψ b) x) +
                m₀ ^ 2 * ∑ b : Fin k, O i b * ψ b x)
            = ∑ a : Fin k, ((1 / 2 : ℝ) * (O i a * ψ a x)) *
                (-(∑ b : Fin k, O i b * Laplacian.laplacian (ψ b) x) +
                  m₀ ^ 2 * ∑ b : Fin k, O i b * ψ b x) := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ a : Fin k, ∑ b : Fin k, (O i a * O i b) *
                ((1 / 2 : ℝ) * ψ a x * (-Laplacian.laplacian (ψ b) x + m₀ ^ 2 * ψ b x)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hlin :
                  -(∑ b : Fin k, O i b * Laplacian.laplacian (ψ b) x) +
                      m₀ ^ 2 * ∑ b : Fin k, O i b * ψ b x =
                    ∑ b : Fin k,
                      O i b * (-Laplacian.laplacian (ψ b) x + m₀ ^ 2 * ψ b x) := by
                simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun b _ ↦ by ring
              rw [hlin, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ by ring
      calc ∑ i : Fin k, (1 / 2 : ℝ) * Φ i x * (-Laplacian.laplacian (Φ i) x + m₀ ^ 2 * Φ i x)
          = ∑ i : Fin k, ∑ a : Fin k, ∑ b : Fin k, (O i a * O i b) *
              ((1 / 2 : ℝ) * ψ a x * (-Laplacian.laplacian (ψ b) x + m₀ ^ 2 * ψ b x)) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = ∑ a : Fin k, ∑ i : Fin k, ∑ b : Fin k, (O i a * O i b) *
              ((1 / 2 : ℝ) * ψ a x * (-Laplacian.laplacian (ψ b) x + m₀ ^ 2 * ψ b x)) :=
            Finset.sum_comm
        _ = ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin k, (O i a * O i b) *
              ((1 / 2 : ℝ) * ψ a x * (-Laplacian.laplacian (ψ b) x + m₀ ^ 2 * ψ b x)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : Fin k, ∑ b : Fin k, (∑ i : Fin k, O i a * O i b) *
              ((1 / 2 : ℝ) * ψ a x * (-Laplacian.laplacian (ψ b) x + m₀ ^ 2 * ψ b x)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              (Finset.sum_mul _ _ _).symm
        _ = ∑ a : Fin k,
              (1 / 2 : ℝ) * ψ a x * (-Laplacian.laplacian (ψ a) x + m₀ ^ 2 * ψ a x) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [orthogonal_col_inner hO]
        _ = _ := sum_fin_split_zero hk _
    have hsumΦ : ∑ i : Fin k, Φ i x = Real.sqrt k * ψ ⟨0, hk⟩ x := by
      calc ∑ i : Fin k, Φ i x
          = ∑ i : Fin k, ∑ a : Fin k, O i a * ψ a x :=
            Finset.sum_congr rfl fun i _ ↦ hΦ i x
        _ = ∑ a : Fin k, (∑ i : Fin k, O i a) * ψ a x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ∑ a : Fin k, (if (⟨0, hk⟩ : Fin k) = a then Real.sqrt k else 0) * ψ a x := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [orthogonal_col_sum_eq_ite hk hO hcol0 a]
        _ = Real.sqrt k * ψ ⟨0, hk⟩ x := by simp
    have hdis :
        (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, Φ i x * Φ i' x =
          ((k : ℝ) * σ ^ 2 / 2) * ψ ⟨0, hk⟩ x ^ 2 := by
      have hprod : ∑ i : Fin k, ∑ i' : Fin k, Φ i x * Φ i' x = (∑ i : Fin k, Φ i x) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hprod, hsumΦ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      ring
    have hquart :
        ∑ i : Fin k, Φ i x ^ 2 =
          ψ ⟨0, hk⟩ x ^ 2 + ∑ a : Fin (k - 1), ψ ⟨a.val + 1, by omega⟩ x ^ 2 := by
      calc ∑ i : Fin k, Φ i x ^ 2
          = ∑ i : Fin k, (∑ a : Fin k, O i a * ψ a x) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hΦ i x]
        _ = ∑ a : Fin k, ψ a x ^ 2 := sum_sq_orthogonal_invariant hO (fun a ↦ ψ a x)
        _ = _ := sum_fin_split_zero hk (fun a ↦ ψ a x ^ 2)
    have hsrc : ∑ i : Fin k, Φ i x * (0 : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) i x = 0 := by
      simp
    rw [hkin, hdis, hquart, hsrc]
    ring
  exact ⟨h_upper lam₀, by rw [continuumLowerAction_apply]; exact h_upper (lam₀ / k)⟩

/-- Diagonalization of the source-free lattice upper and lower bounding actions under an
orthogonal transformation $O \in \mathcal{O}(k)$ whose first column is the uniform unit vector
$O_{i0} = 1/\sqrt{k}$. -/
theorem latticeBoundAction_diagonalize {Λ : Type*} [Fintype Λ] {k : ℕ} (hk : 1 ≤ k)
    (K : Matrix Λ Λ ℝ) (lam₀ σ : ℝ)
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hcol0 : ∀ i : Fin k, O i ⟨0, hk⟩ = 1 / Real.sqrt k)
    (Φ ψ : Fin k → Λ → ℝ)
    (hΦ : ∀ i x, Φ i x = ∑ a : Fin k, O i a * ψ a x) :
    latticeUpperAction k K lam₀ σ Φ 0 =
        latticeDiagonalizedBoundAction k K lam₀ σ
          (ψ ⟨0, hk⟩) (fun a ↦ ψ ⟨a.val + 1, by omega⟩) ∧
      latticeLowerAction k K lam₀ σ Φ 0 =
        latticeDiagonalizedBoundAction k K (lam₀ / k) σ
          (ψ ⟨0, hk⟩) (fun a ↦ ψ ⟨a.val + 1, by omega⟩) := by
  have h_upper : ∀ (lamSharp : ℝ),
      latticeUpperAction k K lamSharp σ Φ 0 =
        latticeDiagonalizedBoundAction k K lamSharp σ
          (ψ ⟨0, hk⟩) (fun a ↦ ψ ⟨a.val + 1, by omega⟩) := by
    intro lamSharp
    rw [latticeUpperAction_apply, latticeDiagonalizedBoundAction_apply]
    have hkin :
        (1 / 2 : ℝ) * ∑ i : Fin k, ∑ x : Λ, ∑ y : Λ, Φ i x * K x y * Φ i y =
          (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, ψ ⟨0, hk⟩ x * K x y * ψ ⟨0, hk⟩ y +
          (1 / 2 : ℝ) * ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ,
            ψ ⟨a.val + 1, by omega⟩ x * K x y * ψ ⟨a.val + 1, by omega⟩ y := by
      have hinner : ∀ x y : Λ,
          ∑ i : Fin k, Φ i x * K x y * Φ i y =
            ∑ a : Fin k, ψ a x * K x y * ψ a y := by
        intro x y
        calc ∑ i : Fin k, Φ i x * K x y * Φ i y
            = ∑ i : Fin k, ∑ a : Fin k, ∑ b : Fin k,
                (O i a * O i b) * (ψ a x * K x y * ψ b y) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hΦ i x, hΦ i y, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ by ring
          _ = ∑ a : Fin k, ∑ i : Fin k, ∑ b : Fin k,
                (O i a * O i b) * (ψ a x * K x y * ψ b y) :=
              Finset.sum_comm
          _ = ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin k,
                (O i a * O i b) * (ψ a x * K x y * ψ b y) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ a : Fin k, ∑ b : Fin k,
                (∑ i : Fin k, O i a * O i b) * (ψ a x * K x y * ψ b y) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                (Finset.sum_mul _ _ _).symm
          _ = ∑ a : Fin k, ψ a x * K x y * ψ a y := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp [orthogonal_col_inner hO]
      have hswap1 :
          ∑ i : Fin k, ∑ x : Λ, ∑ y : Λ, Φ i x * K x y * Φ i y =
            ∑ x : Λ, ∑ y : Λ, ∑ i : Fin k, Φ i x * K x y * Φ i y := by
        calc ∑ i : Fin k, ∑ x : Λ, ∑ y : Λ, Φ i x * K x y * Φ i y
            = ∑ x : Λ, ∑ i : Fin k, ∑ y : Λ, Φ i x * K x y * Φ i y := Finset.sum_comm
          _ = ∑ x : Λ, ∑ y : Λ, ∑ i : Fin k, Φ i x * K x y * Φ i y :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hswap2 :
          ∑ x : Λ, ∑ y : Λ, ∑ a : Fin k, ψ a x * K x y * ψ a y =
            ∑ a : Fin k, ∑ x : Λ, ∑ y : Λ, ψ a x * K x y * ψ a y := by
        calc ∑ x : Λ, ∑ y : Λ, ∑ a : Fin k, ψ a x * K x y * ψ a y
            = ∑ x : Λ, ∑ a : Fin k, ∑ y : Λ, ψ a x * K x y * ψ a y :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ a : Fin k, ∑ x : Λ, ∑ y : Λ, ψ a x * K x y * ψ a y := Finset.sum_comm
      rw [hswap1]
      simp_rw [hinner]
      rw [hswap2, sum_fin_split_zero hk, mul_add]
    have hdis :
        (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 =
          ((k : ℝ) * σ ^ 2 / 2) * ∑ x : Λ, ψ ⟨0, hk⟩ x ^ 2 := by
      have hpt : ∀ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 = (k : ℝ) * ψ ⟨0, hk⟩ x ^ 2 := by
        intro x
        have hsumΦ : ∑ i : Fin k, Φ i x = Real.sqrt k * ψ ⟨0, hk⟩ x := by
          calc ∑ i : Fin k, Φ i x
              = ∑ i : Fin k, ∑ a : Fin k, O i a * ψ a x :=
                Finset.sum_congr rfl fun i _ ↦ hΦ i x
            _ = ∑ a : Fin k, (∑ i : Fin k, O i a) * ψ a x := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.sum_mul]
            _ = Real.sqrt k * ψ ⟨0, hk⟩ x := by
                simp [orthogonal_col_sum_eq_ite hk hO hcol0]
        rw [hsumΦ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      simp_rw [hpt, ← Finset.mul_sum]
      ring
    have hquart :
        ∑ x : Λ, (∑ i : Fin k, Φ i x ^ 2) ^ 2 =
          ∑ x : Λ, (ψ ⟨0, hk⟩ x ^ 2 + ∑ a : Fin (k - 1), ψ ⟨a.val + 1, by omega⟩ x ^ 2) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      calc ∑ i : Fin k, Φ i x ^ 2
          = ∑ i : Fin k, (∑ a : Fin k, O i a * ψ a x) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hΦ i x]
        _ = ∑ a : Fin k, ψ a x ^ 2 := sum_sq_orthogonal_invariant hO (fun a ↦ ψ a x)
        _ = _ := sum_fin_split_zero hk (fun a ↦ ψ a x ^ 2)
    have hsrc : ∑ i : Fin k, ∑ x : Λ, Φ i x * (0 : Λ → ℝ) x = 0 := by simp
    rw [hkin, hdis, hquart, hsrc]
    ring
  exact ⟨h_upper lam₀, by rw [latticeLowerAction_apply]; exact h_upper (lam₀ / k)⟩

/-- $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ symmetry of the continuum diagonalized bounding action
$S_{\#}^{(k)}(\phi, \phi_a)$ under $(\phi, \phi_a) \mapsto
(\varepsilon \phi, \sum_b R_{ab}\phi_b)$ for $\varepsilon \in \{-1, 1\}$ and
$R \in \mathcal{O}(k-1)$. -/
theorem continuumDiagonalizedBoundAction_z2_orthogonal_symm (d k : ℕ) (m₀ lamSharp σ : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕPerp : Fin (k - 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hϕ : ContDiff ℝ 2 ϕ)
    (hϕPerp : ∀ a : Fin (k - 1), ContDiff ℝ 2 (ϕPerp a))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {R : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin (k - 1)) ℝ) :
    continuumDiagonalizedBoundAction d k m₀ lamSharp σ
        (fun x ↦ ε * ϕ x) (fun a x ↦ ∑ b : Fin (k - 1), R a b * ϕPerp b x) =
      continuumDiagonalizedBoundAction d k m₀ lamSharp σ ϕ ϕPerp := by
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [continuumDiagonalizedBoundAction_apply, continuumDiagonalizedBoundAction_apply]
  congr 1
  ext x
  have hlap1 : Laplacian.laplacian (fun y ↦ ε * ϕ y) x = ε * Laplacian.laplacian ϕ x := by
    change Laplacian.laplacian (ε • ϕ) x = ε * Laplacian.laplacian ϕ x
    rw [InnerProductSpace.laplacian_smul ε hϕ.contDiffAt, smul_eq_mul]
  have hterm1 :
      (1 / 2 : ℝ) * (ε * ϕ x) *
          (-Laplacian.laplacian (fun y ↦ ε * ϕ y) x + (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * (ε * ϕ x)) =
        (1 / 2 : ℝ) * ϕ x * (-Laplacian.laplacian ϕ x + (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * ϕ x) := by
    rw [hlap1]
    calc (1 / 2 : ℝ) * (ε * ϕ x) *
            (-(ε * Laplacian.laplacian ϕ x) + (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * (ε * ϕ x))
        = ε ^ 2 * ((1 / 2 : ℝ) * ϕ x *
            (-Laplacian.laplacian ϕ x + (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * ϕ x)) := by ring
      _ = (1 / 2 : ℝ) * ϕ x * (-Laplacian.laplacian ϕ x + (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * ϕ x) := by
          rw [hε_sq, one_mul]
  have hterm2 :
      ∑ a : Fin (k - 1), (1 / 2 : ℝ) * (∑ b : Fin (k - 1), R a b * ϕPerp b x) *
          (-Laplacian.laplacian (fun y ↦ ∑ b : Fin (k - 1), R a b * ϕPerp b y) x +
            m₀ ^ 2 * (∑ b : Fin (k - 1), R a b * ϕPerp b x)) =
        ∑ a : Fin (k - 1), (1 / 2 : ℝ) * ϕPerp a x *
          (-Laplacian.laplacian (ϕPerp a) x + m₀ ^ 2 * ϕPerp a x) := by
    have h_expand : ∀ a : Fin (k - 1),
        (1 / 2 : ℝ) * (∑ b : Fin (k - 1), R a b * ϕPerp b x) *
            (-Laplacian.laplacian (fun y ↦ ∑ b : Fin (k - 1), R a b * ϕPerp b y) x +
              m₀ ^ 2 * (∑ b : Fin (k - 1), R a b * ϕPerp b x)) =
          ∑ b : Fin (k - 1), ∑ b' : Fin (k - 1), (R a b * R a b') *
            ((1 / 2 : ℝ) * ϕPerp b x *
              (-Laplacian.laplacian (ϕPerp b') x + m₀ ^ 2 * ϕPerp b' x)) := by
      intro a
      rw [laplacian_linear_comb (fun b ↦ R a b) ϕPerp hϕPerp x]
      calc (1 / 2 : ℝ) * (∑ b : Fin (k - 1), R a b * ϕPerp b x) *
            (-(∑ b' : Fin (k - 1), R a b' * Laplacian.laplacian (ϕPerp b') x) +
              m₀ ^ 2 * ∑ b' : Fin (k - 1), R a b' * ϕPerp b' x)
          = ∑ b : Fin (k - 1), ((1 / 2 : ℝ) * (R a b * ϕPerp b x)) *
              (-(∑ b' : Fin (k - 1), R a b' * Laplacian.laplacian (ϕPerp b') x) +
                m₀ ^ 2 * ∑ b' : Fin (k - 1), R a b' * ϕPerp b' x) := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ b : Fin (k - 1), ∑ b' : Fin (k - 1), (R a b * R a b') *
              ((1 / 2 : ℝ) * ϕPerp b x *
                (-Laplacian.laplacian (ϕPerp b') x + m₀ ^ 2 * ϕPerp b' x)) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hlin :
                -(∑ b' : Fin (k - 1), R a b' * Laplacian.laplacian (ϕPerp b') x) +
                    m₀ ^ 2 * ∑ b' : Fin (k - 1), R a b' * ϕPerp b' x =
                  ∑ b' : Fin (k - 1),
                    R a b' * (-Laplacian.laplacian (ϕPerp b') x + m₀ ^ 2 * ϕPerp b' x) := by
              simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b' _ ↦ by ring
            rw [hlin, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b' _ ↦ by ring
    calc ∑ a : Fin (k - 1), (1 / 2 : ℝ) * (∑ b : Fin (k - 1), R a b * ϕPerp b x) *
            (-Laplacian.laplacian (fun y ↦ ∑ b : Fin (k - 1), R a b * ϕPerp b y) x +
              m₀ ^ 2 * (∑ b : Fin (k - 1), R a b * ϕPerp b x))
        = ∑ a : Fin (k - 1), ∑ b : Fin (k - 1), ∑ b' : Fin (k - 1), (R a b * R a b') *
            ((1 / 2 : ℝ) * ϕPerp b x *
              (-Laplacian.laplacian (ϕPerp b') x + m₀ ^ 2 * ϕPerp b' x)) :=
          Finset.sum_congr rfl fun a _ ↦ h_expand a
      _ = ∑ b : Fin (k - 1), ∑ a : Fin (k - 1), ∑ b' : Fin (k - 1), (R a b * R a b') *
            ((1 / 2 : ℝ) * ϕPerp b x *
              (-Laplacian.laplacian (ϕPerp b') x + m₀ ^ 2 * ϕPerp b' x)) :=
          Finset.sum_comm
      _ = ∑ b : Fin (k - 1), ∑ b' : Fin (k - 1), ∑ a : Fin (k - 1), (R a b * R a b') *
            ((1 / 2 : ℝ) * ϕPerp b x *
              (-Laplacian.laplacian (ϕPerp b') x + m₀ ^ 2 * ϕPerp b' x)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b : Fin (k - 1), ∑ b' : Fin (k - 1),
            (∑ a : Fin (k - 1), R a b * R a b') *
            ((1 / 2 : ℝ) * ϕPerp b x *
              (-Laplacian.laplacian (ϕPerp b') x + m₀ ^ 2 * ϕPerp b' x)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            (Finset.sum_mul _ _ _).symm
      _ = ∑ b : Fin (k - 1), (1 / 2 : ℝ) * ϕPerp b x *
            (-Laplacian.laplacian (ϕPerp b) x + m₀ ^ 2 * ϕPerp b x) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [orthogonal_col_inner hR]
  have hterm3 :
      (ε * ϕ x) ^ 2 + ∑ a : Fin (k - 1), (∑ b : Fin (k - 1), R a b * ϕPerp b x) ^ 2 =
        ϕ x ^ 2 + ∑ a : Fin (k - 1), ϕPerp a x ^ 2 := by
    rw [mul_pow, hε_sq, one_mul, sum_sq_orthogonal_invariant hR (fun b ↦ ϕPerp b x)]
  rw [hterm1, hterm2, hterm3]

/-- $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ symmetry of the lattice diagonalized bounding action
$S_{\#,\Lambda}^{(k)}(\phi, \phi_a)$ under $(\phi, \phi_a) \mapsto
(\varepsilon \phi, \sum_b R_{ab}\phi_b)$ for $\varepsilon \in \{-1, 1\}$ and
$R \in \mathcal{O}(k-1)$. -/
theorem latticeDiagonalizedBoundAction_z2_orthogonal_symm {Λ : Type*} [Fintype Λ]
    (k : ℕ) (K : Matrix Λ Λ ℝ) (lamSharp σ : ℝ)
    (ϕ : Λ → ℝ) (ϕPerp : Fin (k - 1) → Λ → ℝ)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {R : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin (k - 1)) ℝ) :
    latticeDiagonalizedBoundAction k K lamSharp σ
        (fun x ↦ ε * ϕ x) (fun a x ↦ ∑ b : Fin (k - 1), R a b * ϕPerp b x) =
      latticeDiagonalizedBoundAction k K lamSharp σ ϕ ϕPerp := by
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [latticeDiagonalizedBoundAction_apply, latticeDiagonalizedBoundAction_apply]
  have h1 :
      (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, (ε * ϕ x) * K x y * (ε * ϕ y) =
        (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, ϕ x * K x y * ϕ y := by
    have hpt : ∀ x y : Λ, (ε * ϕ x) * K x y * (ε * ϕ y) = ϕ x * K x y * ϕ y := by
      intro x y
      calc (ε * ϕ x) * K x y * (ε * ϕ y)
          = ε ^ 2 * (ϕ x * K x y * ϕ y) := by ring
        _ = ϕ x * K x y * ϕ y := by rw [hε_sq, one_mul]
    simp_rw [hpt]
  have h2 :
      ((k : ℝ) * σ ^ 2 / 2) * ∑ x : Λ, (ε * ϕ x) ^ 2 =
        ((k : ℝ) * σ ^ 2 / 2) * ∑ x : Λ, ϕ x ^ 2 := by
    have hpt : ∀ x : Λ, (ε * ϕ x) ^ 2 = ϕ x ^ 2 := fun x ↦ by rw [mul_pow, hε_sq, one_mul]
    simp_rw [hpt]
  have h3 :
      (1 / 2 : ℝ) * ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ,
          (∑ b : Fin (k - 1), R a b * ϕPerp b x) * K x y *
            (∑ b' : Fin (k - 1), R a b' * ϕPerp b' y) =
        (1 / 2 : ℝ) * ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ,
          ϕPerp a x * K x y * ϕPerp a y := by
    congr 1
    have hinner : ∀ x y : Λ,
        ∑ a : Fin (k - 1),
            (∑ b : Fin (k - 1), R a b * ϕPerp b x) * K x y *
              (∑ b' : Fin (k - 1), R a b' * ϕPerp b' y) =
          ∑ a : Fin (k - 1), ϕPerp a x * K x y * ϕPerp a y := by
      intro x y
      calc ∑ a : Fin (k - 1),
              (∑ b : Fin (k - 1), R a b * ϕPerp b x) * K x y *
                (∑ b' : Fin (k - 1), R a b' * ϕPerp b' y)
          = ∑ a : Fin (k - 1), ∑ b : Fin (k - 1), ∑ b' : Fin (k - 1),
              (R a b * R a b') * (ϕPerp b x * K x y * ϕPerp b' y) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b' _ ↦ by ring
        _ = ∑ b : Fin (k - 1), ∑ a : Fin (k - 1), ∑ b' : Fin (k - 1),
              (R a b * R a b') * (ϕPerp b x * K x y * ϕPerp b' y) :=
            Finset.sum_comm
        _ = ∑ b : Fin (k - 1), ∑ b' : Fin (k - 1), ∑ a : Fin (k - 1),
              (R a b * R a b') * (ϕPerp b x * K x y * ϕPerp b' y) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b : Fin (k - 1), ∑ b' : Fin (k - 1),
              (∑ a : Fin (k - 1), R a b * R a b') * (ϕPerp b x * K x y * ϕPerp b' y) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              (Finset.sum_mul _ _ _).symm
        _ = ∑ b : Fin (k - 1), ϕPerp b x * K x y * ϕPerp b y := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp [orthogonal_col_inner hR]
    have hswap1 :
        ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ,
            (∑ b : Fin (k - 1), R a b * ϕPerp b x) * K x y *
              (∑ b' : Fin (k - 1), R a b' * ϕPerp b' y) =
          ∑ x : Λ, ∑ y : Λ, ∑ a : Fin (k - 1),
            (∑ b : Fin (k - 1), R a b * ϕPerp b x) * K x y *
              (∑ b' : Fin (k - 1), R a b' * ϕPerp b' y) := by
      calc ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ,
              (∑ b : Fin (k - 1), R a b * ϕPerp b x) * K x y *
                (∑ b' : Fin (k - 1), R a b' * ϕPerp b' y)
          = ∑ x : Λ, ∑ a : Fin (k - 1), ∑ y : Λ,
              (∑ b : Fin (k - 1), R a b * ϕPerp b x) * K x y *
                (∑ b' : Fin (k - 1), R a b' * ϕPerp b' y) := Finset.sum_comm
        _ = ∑ x : Λ, ∑ y : Λ, ∑ a : Fin (k - 1),
              (∑ b : Fin (k - 1), R a b * ϕPerp b x) * K x y *
                (∑ b' : Fin (k - 1), R a b' * ϕPerp b' y) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hswap2 :
        ∑ x : Λ, ∑ y : Λ, ∑ a : Fin (k - 1), ϕPerp a x * K x y * ϕPerp a y =
          ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ, ϕPerp a x * K x y * ϕPerp a y := by
      calc ∑ x : Λ, ∑ y : Λ, ∑ a : Fin (k - 1), ϕPerp a x * K x y * ϕPerp a y
          = ∑ x : Λ, ∑ a : Fin (k - 1), ∑ y : Λ, ϕPerp a x * K x y * ϕPerp a y :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ, ϕPerp a x * K x y * ϕPerp a y := Finset.sum_comm
    rw [hswap1]
    simp_rw [hinner]
    exact hswap2
  have h4 :
      (lamSharp / 24) * ∑ x : Λ,
          ((ε * ϕ x) ^ 2 + ∑ a : Fin (k - 1), (∑ b : Fin (k - 1), R a b * ϕPerp b x) ^ 2) ^ 2 =
        (lamSharp / 24) * ∑ x : Λ,
          (ϕ x ^ 2 + ∑ a : Fin (k - 1), ϕPerp a x ^ 2) ^ 2 := by
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [mul_pow, hε_sq, one_mul, sum_sq_orthogonal_invariant hR (fun b ↦ ϕPerp b x)]
  rw [h1, h2, h3, h4]

/-! ### Effective-Action Partition Function Sandwich Theorem -/

private lemma posSemidef_quadForm_nonneg {Λ : Type*} [Fintype Λ]
    {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef) (φ : Λ → ℝ) :
    0 ≤ ∑ x : Λ, ∑ y : Λ, φ x * K x y * φ y := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK).2 φ
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h

private lemma quartic_lower_bound {c : ℝ} (hc : 0 < c) (B t : ℝ) :
    (c / 2) * t ^ 2 - (c / 2 + B ^ 2 / (2 * c)) ≤ c * t ^ 4 - B * t ^ 2 := by
  have h1 : 0 ≤ (c / 2) * (t ^ 2 - B / c) ^ 2 := by positivity
  have h2 : 0 ≤ (c / 2) * (t ^ 2 - 1 / 2) ^ 2 := by positivity
  have hc_ne : c ≠ 0 := hc.ne'
  have hid :
      c * t ^ 4 - B * t ^ 2 - ((c / 2) * t ^ 2 - (c / 2 + B ^ 2 / (2 * c))) =
        (c / 2) * (t ^ 2 - B / c) ^ 2 + (c / 2) * (t ^ 2 - 1 / 2) ^ 2 + (3 / 8) * c := by
    field_simp
    ring
  linarith

private lemma latticeUpperAction_lower_bound {Λ : Type*} [Fintype Λ]
    (k : ℕ) {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) (Φ : Fin k → Λ → ℝ) :
    let c := lam₀ / 24
    let B := (k : ℝ) * σ ^ 2 / 2 + 1 / 2
    let C := c / 2 + B ^ 2 / (2 * c)
    ∑ i : Fin k, ∑ x : Λ, ((c / 2) * Φ i x ^ 2 - (C + (1 / 2 : ℝ) * j x ^ 2)) ≤
      latticeUpperAction k K lam₀ σ Φ j := by
  intro c B C
  rw [latticeUpperAction_apply]
  have hc : 0 < c := by dsimp [c]; positivity
  have hkin : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin k, ∑ x : Λ, ∑ y : Λ, Φ i x * K x y * Φ i y := by
    refine mul_nonneg (by norm_num) ?_
    exact Finset.sum_nonneg fun i _ ↦ posSemidef_quadForm_nonneg hK (Φ i)
  have hdis :
      (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 ≤
        ((k : ℝ) * σ ^ 2 / 2) * ∑ i : Fin k, ∑ x : Λ, Φ i x ^ 2 := by
    have hcs : ∀ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, Φ i x ^ 2 := by
      intro x
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
        (fun i ↦ Φ i x) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      linarith
    calc (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2
        ≤ (σ ^ 2 / 2) * ∑ x : Λ, (k : ℝ) * ∑ i : Fin k, Φ i x ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hcs x) (by positivity)
      _ = ((k : ℝ) * σ ^ 2 / 2) * ∑ i : Fin k, ∑ x : Λ, Φ i x ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          ring
  have hquart :
      c * ∑ i : Fin k, ∑ x : Λ, Φ i x ^ 4 ≤
        (lam₀ / 24) * ∑ x : Λ, (∑ i : Fin k, Φ i x ^ 2) ^ 2 := by
    dsimp [c]
    rw [Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    exact Finset.sum_le_sum fun x _ ↦ sum_pow_four_le_pow_four_norm_l2 (fun i ↦ Φ i x)
  have hsrc :
      ∑ i : Fin k, ∑ x : Λ, Φ i x * j x ≤
        ∑ i : Fin k, ∑ x : Λ, ((1 / 2 : ℝ) * Φ i x ^ 2 + (1 / 2 : ℝ) * j x ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
    nlinarith [sq_nonneg (Φ i x - j x)]
  have h1d :
      ∑ i : Fin k, ∑ x : Λ, ((c / 2) * Φ i x ^ 2 - (C + (1 / 2 : ℝ) * j x ^ 2)) ≤
        c * ∑ i : Fin k, ∑ x : Λ, Φ i x ^ 4 -
          ((k : ℝ) * σ ^ 2 / 2) * ∑ i : Fin k, ∑ x : Λ, Φ i x ^ 2 -
          ∑ i : Fin k, ∑ x : Λ, ((1 / 2 : ℝ) * Φ i x ^ 2 + (1 / 2 : ℝ) * j x ^ 2) := by
    have hsplit :
        c * ∑ i : Fin k, ∑ x : Λ, Φ i x ^ 4 -
            ((k : ℝ) * σ ^ 2 / 2) * ∑ i : Fin k, ∑ x : Λ, Φ i x ^ 2 -
            ∑ i : Fin k, ∑ x : Λ, ((1 / 2 : ℝ) * Φ i x ^ 2 + (1 / 2 : ℝ) * j x ^ 2) =
          ∑ i : Fin k, ∑ x : Λ,
            ((c * Φ i x ^ 4 - B * Φ i x ^ 2) - (1 / 2 : ℝ) * j x ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, B]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
    have hq := quartic_lower_bound hc B (Φ i x)
    dsimp [C]
    linarith
  linarith

/-- Lebesgue integrability of $\exp(-S_{\mathrm{U},\Lambda}^{(k)}(\Phi, j))$ on
$\mathbb{R}^{k \times \Lambda}$ for a positive semidefinite kinetic matrix $K$ and
$\lambda_0 > 0$. -/
theorem integrable_exp_neg_latticeUpperAction {Λ : Type*} [Fintype Λ]
    (k : ℕ) {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) :
    Integrable (fun Φ : Fin k → Λ → ℝ ↦ Real.exp (-latticeUpperAction k K lam₀ σ Φ j)) := by
  set c : ℝ := lam₀ / 24
  set B : ℝ := (k : ℝ) * σ ^ 2 / 2 + 1 / 2
  set C : ℝ := c / 2 + B ^ 2 / (2 * c)
  have hc : 0 < c := by dsimp [c]; positivity
  let factor : Λ → ℝ → ℝ := fun x t ↦
    Real.exp (C + (1 / 2 : ℝ) * j x ^ 2) * Real.exp (-(c / 2) * t ^ 2)
  have hfactor_int : ∀ x : Λ, Integrable (factor x) := by
    intro x
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)).const_mul _
  have hrow_int : Integrable (fun φ : Λ → ℝ ↦ ∏ x : Λ, factor x (φ x)) :=
    MeasureTheory.Integrable.fintype_prod hfactor_int
  have hprod_int : Integrable (fun Φ : Fin k → Λ → ℝ ↦ ∏ i : Fin k, ∏ x : Λ, factor x (Φ i x)) :=
    MeasureTheory.Integrable.fintype_prod (fun _ : Fin k ↦ hrow_int)
  have hcont : Continuous (fun Φ : Fin k → Λ → ℝ ↦
      Real.exp (-latticeUpperAction k K lam₀ σ Φ j)) := by
    refine Real.continuous_exp.comp (Continuous.neg ?_)
    simp only [latticeUpperAction_apply]
    continuity
  refine hprod_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun Φ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hlow := latticeUpperAction_lower_bound k hK hlam σ j Φ
  have hprod_eq :
      (∏ i : Fin k, ∏ x : Λ, factor x (Φ i x)) =
        Real.exp
          (-(∑ i : Fin k, ∑ x : Λ, ((c / 2) * Φ i x ^ 2 - (C + (1 / 2 : ℝ) * j x ^ 2)))) := by
    have h1 : ∀ i : Fin k, (∏ x : Λ, factor x (Φ i x)) =
        Real.exp (∑ x : Λ, ((C + (1 / 2 : ℝ) * j x ^ 2) - (c / 2) * Φ i x ^ 2)) := by
      intro i
      have hfactor_eq : ∀ x : Λ, factor x (Φ i x) =
          Real.exp ((C + (1 / 2 : ℝ) * j x ^ 2) - (c / 2) * Φ i x ^ 2) := by
        intro x
        dsimp [factor]
        rw [← Real.exp_add]
        ring_nf
      simp_rw [hfactor_eq]
      rw [← Real.exp_sum]
    simp_rw [h1]
    rw [← Real.exp_sum]
    congr 1
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hprod_eq]
  exact Real.exp_le_exp.mpr (neg_le_neg hlow)

/-- Lebesgue integrability of $\exp(-S_{\mathrm{L},\Lambda}^{(k)}(\Phi, j))$ on
$\mathbb{R}^{k \times \Lambda}$ for $k \ge 1$, a positive semidefinite kinetic matrix $K$,
and $\lambda_0 > 0$. -/
theorem integrable_exp_neg_latticeLowerAction {Λ : Type*} [Fintype Λ]
    {k : ℕ} (hk : 1 ≤ k) {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) :
    Integrable (fun Φ : Fin k → Λ → ℝ ↦ Real.exp (-latticeLowerAction k K lam₀ σ Φ j)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have h_eq : (fun Φ : Fin k → Λ → ℝ ↦ Real.exp (-latticeLowerAction k K lam₀ σ Φ j)) =
      fun Φ : Fin k → Λ → ℝ ↦ Real.exp (-latticeUpperAction k K (lam₀ / k) σ Φ j) := by
    ext Φ
    rw [latticeLowerAction_apply]
  rw [h_eq]
  exact integrable_exp_neg_latticeUpperAction k hK (div_pos hlam hk_pos) σ j

/-- Lebesgue integrability of the $k$-field effective Boltzmann weight
$\exp(-S_{\mathrm{eff},\Lambda}^{(k)}(\Phi, j))$ on $\mathbb{R}^{k \times \Lambda}$ for
$k \ge 1$, a positive semidefinite kinetic matrix $K$, and $\lambda_0 > 0$. -/
private theorem integrable_exp_neg_latticeEffectiveAction {Λ : Type*} [Fintype Λ]
    {k : ℕ} (hk : 1 ≤ k) {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) :
    Integrable (fun Φ : Fin k → Λ → ℝ ↦ Real.exp (-latticeEffectiveAction k K lam₀ σ Φ j)) := by
  have hL_int := integrable_exp_neg_latticeLowerAction hk hK hlam σ j
  have hcont : Continuous (fun Φ : Fin k → Λ → ℝ ↦
      Real.exp (-latticeEffectiveAction k K lam₀ σ Φ j)) := by
    refine Real.continuous_exp.comp (Continuous.neg ?_)
    simp only [latticeEffectiveAction_apply, latticePureAction_apply]
    continuity
  refine hL_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun Φ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hbd := (latticeEffectiveAction_bounds hk K hlam.le σ Φ j).1
  exact Real.exp_le_exp.mpr (neg_le_neg hbd)

/-- Strict positivity $Z_{\mathrm{L},\Lambda}^{(k)}(j) > 0$ of the lattice lower bounding
partition function for $K \succeq 0$ and $\lambda_0 > 0$. -/
theorem latticeLowerPartition_pos {Λ : Type*} [Fintype Λ]
    (k : ℕ) {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) :
    0 < latticeLowerPartition k K lam₀ σ j := by
  rw [latticeLowerPartition_apply]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    (Real.continuous_exp.comp (Continuous.neg ?_))
    (integrable_exp_neg_latticeUpperAction k hK hlam σ j)
    (fun _ ↦ Real.exp_nonneg _) (Real.exp_pos _).ne'
  simp only [latticeUpperAction_apply]
  continuity

/-- Strict positivity $Z_{\mathrm{U},\Lambda}^{(k)}(j) > 0$ of the lattice upper bounding
partition function for $k \ge 1$, $K \succeq 0$, and $\lambda_0 > 0$. -/
theorem latticeUpperPartition_pos {Λ : Type*} [Fintype Λ]
    {k : ℕ} (hk : 1 ≤ k) {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) :
    0 < latticeUpperPartition k K lam₀ σ j := by
  rw [latticeUpperPartition_apply]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    (Real.continuous_exp.comp (Continuous.neg ?_))
    (integrable_exp_neg_latticeLowerAction hk hK hlam σ j)
    (fun _ ↦ Real.exp_nonneg _) (Real.exp_pos _).ne'
  simp only [latticeLowerAction_apply, latticeUpperAction_apply]
  continuity

/-- Lower partition function bound $Z_{\mathrm{L}}^{(k)} \le \mathbb{E}[Z^k]$:
$\int \exp(-S_{\mathrm{U},\Lambda}^{(k)}(\Phi, j))\,d\Phi \le
\int \exp(-S_{\mathrm{eff},\Lambda}^{(k)}(\Phi, j))\,d\Phi$. -/
theorem latticeLowerPartition_le_effective {Λ : Type*} [Fintype Λ]
    {k : ℕ} (hk : 1 ≤ k) {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) :
    latticeLowerPartition k K lam₀ σ j ≤
      ∫ Φ : Fin k → Λ → ℝ, Real.exp (-latticeEffectiveAction k K lam₀ σ Φ j) := by
  rw [latticeLowerPartition_apply]
  refine MeasureTheory.integral_mono
    (integrable_exp_neg_latticeUpperAction k hK hlam σ j)
    (integrable_exp_neg_latticeEffectiveAction hk hK hlam σ j) fun Φ ↦ ?_
  have hbd := (latticeEffectiveAction_bounds hk K hlam.le σ Φ j).2
  exact Real.exp_le_exp.mpr (neg_le_neg hbd)

/-- Upper partition function bound $\mathbb{E}[Z^k] \le Z_{\mathrm{U}}^{(k)}$:
$\int \exp(-S_{\mathrm{eff},\Lambda}^{(k)}(\Phi, j))\,d\Phi \le
\int \exp(-S_{\mathrm{L},\Lambda}^{(k)}(\Phi, j))\,d\Phi$. -/
theorem effective_le_latticeUpperPartition {Λ : Type*} [Fintype Λ]
    {k : ℕ} (hk : 1 ≤ k) {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) :
    (∫ Φ : Fin k → Λ → ℝ, Real.exp (-latticeEffectiveAction k K lam₀ σ Φ j)) ≤
      latticeUpperPartition k K lam₀ σ j := by
  rw [latticeUpperPartition_apply]
  refine MeasureTheory.integral_mono
    (integrable_exp_neg_latticeEffectiveAction hk hK hlam σ j)
    (integrable_exp_neg_latticeLowerAction hk hK hlam σ j) fun Φ ↦ ?_
  have hbd := (latticeEffectiveAction_bounds hk K hlam.le σ Φ j).1
  exact Real.exp_le_exp.mpr (neg_le_neg hbd)

end

end Papers.arxiv_2408_14184
