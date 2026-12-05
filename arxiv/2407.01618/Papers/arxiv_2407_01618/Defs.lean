module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siu A. Chin, "Simple proof that there is no
   sign problem in Path Integral Monte Carlo simulations of fermions in one dimension",
   arXiv:2407.01618 (v1), https://arxiv.org/abs/2407.01618. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-!
# Core Definitions for Fermion Path Integral Monte Carlo Propagators

This module defines the anti-symmetric free-fermion short-time propagator, the primitive
second-order interacting short-time propagator, the closed-end $k$-bead loop integrands in $d$
dimensions and in one dimension, the Vandermonde displacement product, and single-permutation
sampling weights, together with their evaluation lemmas, potential-independence of signs, and
particle-exchange antisymmetry.

## Main declarations

* `Papers.arxiv_2407_01618.freePropagator`: Anti-symmetric $N$-fermion free propagator
  $G_0(\mathbf{x}', \mathbf{x}; \epsilon)$ in $d$ spatial dimensions.
* `Papers.arxiv_2407_01618.primitivePropagator`: Primitive second-order interacting propagator
  $G_1^{\mathrm{prim}}(V, \mathbf{x}', \mathbf{x}; \epsilon)$.
* `Papers.arxiv_2407_01618.freeLoopIntegrand`,
  `Papers.arxiv_2407_01618.primitiveLoopIntegrand`: Closed-end $k$-bead loop integrands in $d$
  dimensions.
* `Papers.arxiv_2407_01618.freePropagator1D`, `Papers.arxiv_2407_01618.primitivePropagator1D`,
  `Papers.arxiv_2407_01618.freeLoopIntegrand1D`,
  `Papers.arxiv_2407_01618.primitiveLoopIntegrand1D`: One-dimensional counterparts on
  `Fin N → ℝ`.
* `Papers.arxiv_2407_01618.vandermondeProd`: Ordered pairwise displacement product
  $\prod_{i < j} (x_j - x_i)$.
* `Papers.arxiv_2407_01618.permSampleWeight1D`, `Papers.arxiv_2407_01618.permLoopWeight1D`:
  Single-permutation path-integral sampling weights in one dimension.

## Source correspondence

* `main.tex` (`arXiv:2407.01618v1`), Section 2 (`\la{fpimc}`),
  Eqs. `(\ref{mb})`, `(\ref{pap})`, `(\ref{free})`, lines 155–202.
* `main.tex` (`arXiv:2407.01618v1`), Section 6 (`\la{nfer}`),
  Eq. `(\ref{vand})`, lines 491–500.
* `main.tex` (`arXiv:2407.01618v1`), Section 7 (`\la{con}`),
  Eq. `(7.1)`, lines 530–539.
-/

public section

namespace Papers.arxiv_2407_01618

/-! ### Helper Lemmas for `Real.sign` -/

/-- Multiplicativity of `Real.sign`. -/
theorem real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
      ring
    · simp
    · rw [Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
      ring
  · simp
  · rw [Real.sign_of_pos ha]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
      ring
    · simp
    · rw [Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]
      ring

/-- `Real.sign` commutes with finite products. -/
theorem real_sign_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.sign (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, real_sign_mul, ih]

/-- The sign of a square is always non-negative. -/
theorem real_sign_sq_nonneg (a : ℝ) : 0 ≤ Real.sign (a ^ 2) := by
  rw [sq, real_sign_mul]
  exact mul_self_nonneg (Real.sign a)

/-- A real number with sign `1` is strictly positive. -/
theorem pos_of_real_sign_eq_one {a : ℝ} (h : Real.sign a = 1) : 0 < a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha] at h
    norm_num at h
  · simp at h
  · exact ha

/-- A real number with non-negative sign is non-negative. -/
theorem nonneg_of_real_sign_nonneg {a : ℝ} (h : 0 ≤ Real.sign a) : 0 ≤ a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha] at h
    linarith
  · exact le_rfl
  · exact ha.le

/-! ### $d$-Dimensional Fermion Propagators and Closed-Loop Integrands -/

/-- The anti-symmetric $N$-fermion free propagator $G_0(\mathbf{x}', \mathbf{x}; \epsilon)$ in $d$
spatial dimensions at imaginary time step $\epsilon > 0$. -/
noncomputable def freePropagator {N d : ℕ} (x' x : Fin N → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) : ℝ :=
  ((N.factorial : ℝ)⁻¹) *
    (Matrix.of fun i j : Fin N ↦
      ((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹ *
        Real.exp (-‖x' i - x j‖ ^ 2 / (2 * ε))).det

/-- Evaluation lemma for `freePropagator`. -/
theorem freePropagator_def {N d : ℕ} (x' x : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    freePropagator x' x ε =
      ((N.factorial : ℝ)⁻¹) *
        (Matrix.of fun i j : Fin N ↦
          ((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹ *
            Real.exp (-‖x' i - x j‖ ^ 2 / (2 * ε))).det := by
  unfold freePropagator
  rfl

/-- Factoring the normalization prefactor out of the determinant in `freePropagator`. -/
theorem freePropagator_eq_prefactor_mul_det {N d : ℕ}
    (x' x : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    freePropagator x' x ε =
      ((N.factorial : ℝ)⁻¹ * (((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹) ^ N) *
        (Matrix.of fun i j : Fin N ↦ Real.exp (-‖x' i - x j‖ ^ 2 / (2 * ε))).det := by
  rw [freePropagator_def]
  have hmat :
      (Matrix.of fun i j : Fin N ↦
        ((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹ *
          Real.exp (-‖x' i - x j‖ ^ 2 / (2 * ε))) =
      (((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹) •
        (Matrix.of fun i j : Fin N ↦ Real.exp (-‖x' i - x j‖ ^ 2 / (2 * ε))) := by
    ext i j
    simp
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  ring

/-- The primitive second-order short-time propagator
$G_1^{\mathrm{prim}}(V, \mathbf{x}', \mathbf{x}; \epsilon)$ for potential energy $V$. -/
noncomputable def primitivePropagator {N d : ℕ}
    (V : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x' x : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  Real.exp (-(ε / 2) * V x') * freePropagator x' x ε * Real.exp (-(ε / 2) * V x)

/-- Evaluation lemma for `primitivePropagator`. -/
theorem primitivePropagator_def {N d : ℕ}
    (V : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x' x : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    primitivePropagator V x' x ε =
      Real.exp (-(ε / 2) * V x') * freePropagator x' x ε * Real.exp (-(ε / 2) * V x) := by
  unfold primitivePropagator
  rfl

/-- The closed-end $k$-bead free-fermion loop integrand
$\prod_{m=0}^{k-1} G_0(\mathbf{x}_m, \mathbf{x}_{m+1}; \epsilon)$ with
$\mathbf{x}_k = \mathbf{x}_0$. -/
noncomputable def freeLoopIntegrand {N d k : ℕ} [NeZero k]
    (γ : Fin k → Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  ∏ m : Fin k, freePropagator (γ m) (γ (m + 1)) ε

/-- Evaluation lemma for `freeLoopIntegrand`. -/
theorem freeLoopIntegrand_def {N d k : ℕ} [NeZero k]
    (γ : Fin k → Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    freeLoopIntegrand γ ε = ∏ m : Fin k, freePropagator (γ m) (γ (m + 1)) ε := by
  unfold freeLoopIntegrand
  rfl

/-- The closed-end $k$-bead primitive interacting loop integrand
$\prod_{m=0}^{k-1} G_1^{\mathrm{prim}}(V, \mathbf{x}_m, \mathbf{x}_{m+1}; \epsilon)$. -/
noncomputable def primitiveLoopIntegrand {N d k : ℕ} [NeZero k]
    (V : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (γ : Fin k → Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  ∏ m : Fin k, primitivePropagator V (γ m) (γ (m + 1)) ε

/-- Evaluation lemma for `primitiveLoopIntegrand`. -/
theorem primitiveLoopIntegrand_def {N d k : ℕ} [NeZero k]
    (V : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (γ : Fin k → Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    primitiveLoopIntegrand V γ ε = ∏ m : Fin k, primitivePropagator V (γ m) (γ (m + 1)) ε := by
  unfold primitiveLoopIntegrand
  rfl

/-- The interacting potential does not alter the sign of the single-step primitive propagator. -/
theorem sign_primitivePropagator {N d : ℕ}
    (V : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x' x : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Real.sign (primitivePropagator V x' x ε) = Real.sign (freePropagator x' x ε) := by
  rw [primitivePropagator_def, real_sign_mul, real_sign_mul,
    Real.sign_of_pos (Real.exp_pos _), Real.sign_of_pos (Real.exp_pos _), one_mul, mul_one]

/-- Along any closed $k$-bead path, the primitive interacting loop integrand equals the positive
total Boltzmann factor times the free loop integrand. -/
theorem primitiveLoopIntegrand_eq_exp_mul_freeLoopIntegrand {N d k : ℕ} [NeZero k]
    (V : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (γ : Fin k → Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    primitiveLoopIntegrand V γ ε =
      (∏ m : Fin k, Real.exp (-ε * V (γ m))) * freeLoopIntegrand γ ε := by
  simp only [primitiveLoopIntegrand_def, primitivePropagator_def, freeLoopIntegrand_def,
    Finset.prod_mul_distrib]
  have hshift :
      (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ (m + 1)))) =
        ∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m)) := by
    refine Fintype.prod_bijective (fun m : Fin k ↦ m + 1) (Equiv.addRight (1 : Fin k)).bijective
      _ _ fun _ ↦ rfl
  rw [hshift]
  have hcomb :
      (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m))) *
          (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m))) =
        ∏ m : Fin k, Real.exp (-ε * V (γ m)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m))) *
        (∏ m : Fin k, freePropagator (γ m) (γ (m + 1)) ε) *
        (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m)))
      = ((∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m))) *
          (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m)))) *
          (∏ m : Fin k, freePropagator (γ m) (γ (m + 1)) ε) := by ring
    _ = (∏ m : Fin k, Real.exp (-ε * V (γ m))) *
          (∏ m : Fin k, freePropagator (γ m) (γ (m + 1)) ε) := by rw [hcomb]

/-- In any dimension, the interacting potential has no effect on the sign of the closed-loop
integrand. -/
theorem sign_primitiveLoopIntegrand {N d k : ℕ} [NeZero k]
    (V : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (γ : Fin k → Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Real.sign (primitiveLoopIntegrand V γ ε) = Real.sign (freeLoopIntegrand γ ε) := by
  rw [primitiveLoopIntegrand_eq_exp_mul_freeLoopIntegrand, real_sign_mul]
  have hpos : 0 < ∏ m : Fin k, Real.exp (-ε * V (γ m)) :=
    Finset.prod_pos fun m _ ↦ Real.exp_pos _
  rw [Real.sign_of_pos hpos, one_mul]

/-- Exchanging two fermions $i \ne j$ in $\mathbf{x}'$ negates
$G_0(\mathbf{x}', \mathbf{x}; \epsilon)$. -/
theorem freePropagator_swap_left {N d : ℕ} (x' x : Fin N → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) {i j : Fin N} (hij : i ≠ j) :
    freePropagator (x' ∘ Equiv.swap i j) x ε = -freePropagator x' x ε := by
  simp only [freePropagator_def]
  have hsub :
      (Matrix.of fun a b : Fin N ↦
        ((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹ *
          Real.exp (-‖(x' ∘ Equiv.swap i j) a - x b‖ ^ 2 / (2 * ε))) =
      (Matrix.of fun a b : Fin N ↦
        ((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹ *
          Real.exp (-‖x' a - x b‖ ^ 2 / (2 * ε))).submatrix (Equiv.swap i j) id := by
    ext a b
    simp
  rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hij]
  norm_num

/-- Exchanging two fermions $i \ne j$ in $\mathbf{x}$ negates
$G_0(\mathbf{x}', \mathbf{x}; \epsilon)$. -/
theorem freePropagator_swap_right {N d : ℕ} (x' x : Fin N → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) {i j : Fin N} (hij : i ≠ j) :
    freePropagator x' (x ∘ Equiv.swap i j) ε = -freePropagator x' x ε := by
  simp only [freePropagator_def]
  have hsub :
      (Matrix.of fun a b : Fin N ↦
        ((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹ *
          Real.exp (-‖x' a - (x ∘ Equiv.swap i j) b‖ ^ 2 / (2 * ε))) =
      (Matrix.of fun a b : Fin N ↦
        ((2 * Real.pi * ε) ^ ((d : ℝ) / 2))⁻¹ *
          Real.exp (-‖x' a - x b‖ ^ 2 / (2 * ε))).submatrix id (Equiv.swap i j) := by
    ext a b
    simp
  rw [hsub, Matrix.det_permute', Equiv.Perm.sign_swap hij]
  norm_num

/-! ### One-Dimensional Fermion Propagators and Closed-Loop Integrands -/

/-- The one-dimensional anti-symmetric $N$-fermion free propagator
$G_0^{(1)}(x', x; \epsilon)$ on scalar particle coordinates
$x', x : \mathrm{Fin}\ N \to \mathbb{R}$. -/
noncomputable def freePropagator1D {N : ℕ} (x' x : Fin N → ℝ) (ε : ℝ) : ℝ :=
  ((N.factorial : ℝ)⁻¹) *
    (Matrix.of fun i j : Fin N ↦
      (Real.sqrt (2 * Real.pi * ε))⁻¹ *
        Real.exp (-(x' i - x j) ^ 2 / (2 * ε))).det

/-- Evaluation lemma for `freePropagator1D`. -/
theorem freePropagator1D_def {N : ℕ} (x' x : Fin N → ℝ) (ε : ℝ) :
    freePropagator1D x' x ε =
      ((N.factorial : ℝ)⁻¹) *
        (Matrix.of fun i j : Fin N ↦
          (Real.sqrt (2 * Real.pi * ε))⁻¹ *
            Real.exp (-(x' i - x j) ^ 2 / (2 * ε))).det := by
  unfold freePropagator1D
  rfl

/-- Factoring the normalization prefactor out of the determinant in `freePropagator1D`. -/
theorem freePropagator1D_eq_prefactor_mul_det {N : ℕ} (x' x : Fin N → ℝ) (ε : ℝ) :
    freePropagator1D x' x ε =
      ((N.factorial : ℝ)⁻¹ * ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ N) *
        (Matrix.of fun i j : Fin N ↦ Real.exp (-(x' i - x j) ^ 2 / (2 * ε))).det := by
  rw [freePropagator1D_def]
  have hmat :
      (Matrix.of fun i j : Fin N ↦
        (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(x' i - x j) ^ 2 / (2 * ε))) =
      ((Real.sqrt (2 * Real.pi * ε))⁻¹) •
        (Matrix.of fun i j : Fin N ↦ Real.exp (-(x' i - x j) ^ 2 / (2 * ε))) := by
    ext i j
    simp
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  ring

/-- The one-dimensional primitive second-order short-time propagator. -/
noncomputable def primitivePropagator1D {N : ℕ} (V : (Fin N → ℝ) → ℝ)
    (x' x : Fin N → ℝ) (ε : ℝ) : ℝ :=
  Real.exp (-(ε / 2) * V x') * freePropagator1D x' x ε * Real.exp (-(ε / 2) * V x)

/-- Evaluation lemma for `primitivePropagator1D`. -/
theorem primitivePropagator1D_def {N : ℕ} (V : (Fin N → ℝ) → ℝ)
    (x' x : Fin N → ℝ) (ε : ℝ) :
    primitivePropagator1D V x' x ε =
      Real.exp (-(ε / 2) * V x') * freePropagator1D x' x ε * Real.exp (-(ε / 2) * V x) := by
  unfold primitivePropagator1D
  rfl

/-- The one-dimensional closed-end $k$-bead free-fermion loop integrand. -/
noncomputable def freeLoopIntegrand1D {N k : ℕ} [NeZero k]
    (γ : Fin k → Fin N → ℝ) (ε : ℝ) : ℝ :=
  ∏ m : Fin k, freePropagator1D (γ m) (γ (m + 1)) ε

/-- Evaluation lemma for `freeLoopIntegrand1D`. -/
theorem freeLoopIntegrand1D_def {N k : ℕ} [NeZero k]
    (γ : Fin k → Fin N → ℝ) (ε : ℝ) :
    freeLoopIntegrand1D γ ε = ∏ m : Fin k, freePropagator1D (γ m) (γ (m + 1)) ε := by
  unfold freeLoopIntegrand1D
  rfl

/-- The one-dimensional closed-end $k$-bead primitive interacting loop integrand. -/
noncomputable def primitiveLoopIntegrand1D {N k : ℕ} [NeZero k]
    (V : (Fin N → ℝ) → ℝ) (γ : Fin k → Fin N → ℝ) (ε : ℝ) : ℝ :=
  ∏ m : Fin k, primitivePropagator1D V (γ m) (γ (m + 1)) ε

/-- Evaluation lemma for `primitiveLoopIntegrand1D`. -/
theorem primitiveLoopIntegrand1D_def {N k : ℕ} [NeZero k]
    (V : (Fin N → ℝ) → ℝ) (γ : Fin k → Fin N → ℝ) (ε : ℝ) :
    primitiveLoopIntegrand1D V γ ε = ∏ m : Fin k, primitivePropagator1D V (γ m) (γ (m + 1)) ε := by
  unfold primitiveLoopIntegrand1D
  rfl

/-- Potential-independence of the single-step primitive propagator sign in one dimension. -/
theorem sign_primitivePropagator1D {N : ℕ} (V : (Fin N → ℝ) → ℝ)
    (x' x : Fin N → ℝ) (ε : ℝ) :
    Real.sign (primitivePropagator1D V x' x ε) = Real.sign (freePropagator1D x' x ε) := by
  rw [primitivePropagator1D_def, real_sign_mul, real_sign_mul,
    Real.sign_of_pos (Real.exp_pos _), Real.sign_of_pos (Real.exp_pos _), one_mul, mul_one]

/-- Along any closed one-dimensional $k$-bead path, the primitive interacting loop integrand equals
the positive Boltzmann weight times the free loop integrand. -/
theorem primitiveLoopIntegrand1D_eq_exp_mul_freeLoopIntegrand1D {N k : ℕ} [NeZero k]
    (V : (Fin N → ℝ) → ℝ) (γ : Fin k → Fin N → ℝ) (ε : ℝ) :
    primitiveLoopIntegrand1D V γ ε =
      (∏ m : Fin k, Real.exp (-ε * V (γ m))) * freeLoopIntegrand1D γ ε := by
  simp only [primitiveLoopIntegrand1D_def, primitivePropagator1D_def, freeLoopIntegrand1D_def,
    Finset.prod_mul_distrib]
  have hshift :
      (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ (m + 1)))) =
        ∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m)) := by
    refine Fintype.prod_bijective (fun m : Fin k ↦ m + 1) (Equiv.addRight (1 : Fin k)).bijective
      _ _ fun _ ↦ rfl
  rw [hshift]
  have hcomb :
      (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m))) *
          (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m))) =
        ∏ m : Fin k, Real.exp (-ε * V (γ m)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m))) *
        (∏ m : Fin k, freePropagator1D (γ m) (γ (m + 1)) ε) *
        (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m)))
      = ((∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m))) *
          (∏ m : Fin k, Real.exp (-(ε / 2) * V (γ m)))) *
          (∏ m : Fin k, freePropagator1D (γ m) (γ (m + 1)) ε) := by ring
    _ = (∏ m : Fin k, Real.exp (-ε * V (γ m))) *
          (∏ m : Fin k, freePropagator1D (γ m) (γ (m + 1)) ε) := by rw [hcomb]

/-- In one dimension, the interacting potential has no effect on the sign of the closed-loop
integrand. -/
theorem sign_primitiveLoopIntegrand1D {N k : ℕ} [NeZero k]
    (V : (Fin N → ℝ) → ℝ) (γ : Fin k → Fin N → ℝ) (ε : ℝ) :
    Real.sign (primitiveLoopIntegrand1D V γ ε) = Real.sign (freeLoopIntegrand1D γ ε) := by
  rw [primitiveLoopIntegrand1D_eq_exp_mul_freeLoopIntegrand1D, real_sign_mul]
  have hpos : 0 < ∏ m : Fin k, Real.exp (-ε * V (γ m)) :=
    Finset.prod_pos fun m _ ↦ Real.exp_pos _
  rw [Real.sign_of_pos hpos, one_mul]

/-- Consistency between `freePropagator` for `d = 1` on `EuclideanSpace ℝ (Fin 1)` and
`freePropagator1D` on `ℝ`. -/
theorem freePropagator_finOne_eq_freePropagator1D {N : ℕ}
    (x' x : Fin N → EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    freePropagator x' x ε = freePropagator1D (fun i ↦ x' i 0) (fun i ↦ x i 0) ε := by
  simp only [freePropagator_def, freePropagator1D_def]
  congr 2
  ext i j
  simp only [Matrix.of_apply]
  have hsqrt : (2 * Real.pi * ε) ^ ((1 : ℕ) / 2 : ℝ) = Real.sqrt (2 * Real.pi * ε) := by
    norm_num [Real.sqrt_eq_rpow]
  have hnorm : ‖x' i - x j‖ ^ 2 = (x' i 0 - x j 0) ^ 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sq_sqrt (sq_nonneg _)]
  rw [hsqrt, hnorm]

/-- Consistency between `freeLoopIntegrand` for `d = 1` and `freeLoopIntegrand1D`. -/
theorem freeLoopIntegrand_finOne_eq {N k : ℕ} [NeZero k]
    (γ : Fin k → Fin N → EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    freeLoopIntegrand γ ε = freeLoopIntegrand1D (fun m i ↦ γ m i 0) ε := by
  simp only [freeLoopIntegrand_def, freeLoopIntegrand1D_def]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  exact freePropagator_finOne_eq_freePropagator1D (γ m) (γ (m + 1)) ε

/-- Exchanging two fermions $i \ne j$ in $x'$ negates $G_0^{(1)}(x', x; \epsilon)$. -/
theorem freePropagator1D_swap_left {N : ℕ} (x' x : Fin N → ℝ) (ε : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    freePropagator1D (x' ∘ Equiv.swap i j) x ε = -freePropagator1D x' x ε := by
  simp only [freePropagator1D_def]
  have hsub :
      (Matrix.of fun a b : Fin N ↦
        (Real.sqrt (2 * Real.pi * ε))⁻¹ *
          Real.exp (-((x' ∘ Equiv.swap i j) a - x b) ^ 2 / (2 * ε))) =
      (Matrix.of fun a b : Fin N ↦
        (Real.sqrt (2 * Real.pi * ε))⁻¹ *
          Real.exp (-(x' a - x b) ^ 2 / (2 * ε))).submatrix (Equiv.swap i j) id := by
    ext a b
    simp
  rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hij]
  norm_num

/-- Exchanging two fermions $i \ne j$ in $x$ negates $G_0^{(1)}(x', x; \epsilon)$. -/
theorem freePropagator1D_swap_right {N : ℕ} (x' x : Fin N → ℝ) (ε : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    freePropagator1D x' (x ∘ Equiv.swap i j) ε = -freePropagator1D x' x ε := by
  simp only [freePropagator1D_def]
  have hsub :
      (Matrix.of fun a b : Fin N ↦
        (Real.sqrt (2 * Real.pi * ε))⁻¹ *
          Real.exp (-(x' a - (x ∘ Equiv.swap i j) b) ^ 2 / (2 * ε))) =
      (Matrix.of fun a b : Fin N ↦
        (Real.sqrt (2 * Real.pi * ε))⁻¹ *
          Real.exp (-(x' a - x b) ^ 2 / (2 * ε))).submatrix id (Equiv.swap i j) := by
    ext a b
    simp
  rw [hsub, Matrix.det_permute', Equiv.Perm.sign_swap hij]
  norm_num

/-! ### Vandermonde Displacement Product and Permutation Sampling Weights -/

/-- The ordered pairwise displacement product $\prod_{i < j} (x_j - x_i)$. -/
def vandermondeProd {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) : R :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)

/-- Evaluation lemma for `vandermondeProd`. -/
theorem vandermondeProd_def {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    vandermondeProd x = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  unfold vandermondeProd
  rfl

/-- Connection between `Matrix.vandermonde` and `vandermondeProd`. -/
theorem det_vandermonde_eq_vandermondeProd {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    (Matrix.vandermonde x).det = vandermondeProd x :=
  Matrix.det_vandermonde x

/-- Permuting coordinates by $\sigma \in \mathrm{Perm}(\mathrm{Fin}\ N)$ multiplies
`vandermondeProd` by $\mathrm{sgn}(\sigma)$. -/
theorem vandermondeProd_comp_perm {R : Type*} [CommRing R] {N : ℕ}
    (x : Fin N → R) (σ : Equiv.Perm (Fin N)) :
    vandermondeProd (x ∘ σ) = (Equiv.Perm.sign σ : R) * vandermondeProd x := by
  rw [← det_vandermonde_eq_vandermondeProd, ← det_vandermonde_eq_vandermondeProd]
  have hsub : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde]
  rw [hsub, Matrix.det_permute]

/-- Exchanging two coordinates $i \ne j$ negates `vandermondeProd`. -/
theorem vandermondeProd_swap {R : Type*} [CommRing R] {N : ℕ}
    (x : Fin N → R) {i j : Fin N} (hij : i ≠ j) :
    vandermondeProd (x ∘ Equiv.swap i j) = -vandermondeProd x := by
  rw [vandermondeProd_comp_perm, Equiv.Perm.sign_swap hij]
  simp

/-- For strictly increasing coordinates $x_0 < x_1 < \dots < x_{N-1}$, `vandermondeProd x > 0`. -/
theorem vandermondeProd_pos_of_strictMono {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {N : ℕ} {x : Fin N → R} (hx : StrictMono x) :
    0 < vandermondeProd x := by
  rw [vandermondeProd_def]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  exact sub_pos.mpr (hx hj)

/-- Single-permutation sampling weight for one imaginary-time step in one dimension. -/
noncomputable def permSampleWeight1D {N : ℕ} (P : Equiv.Perm (Fin N))
    (x' x : Fin N → ℝ) (ε : ℝ) : ℝ :=
  ((Equiv.Perm.sign P : ℤ) : ℝ) *
    ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ N *
    Real.exp (-∑ i : Fin N, (x' i - x (P i)) ^ 2 / (2 * ε))

/-- Evaluation lemma for `permSampleWeight1D`. -/
theorem permSampleWeight1D_def {N : ℕ} (P : Equiv.Perm (Fin N))
    (x' x : Fin N → ℝ) (ε : ℝ) :
    permSampleWeight1D P x' x ε =
      ((Equiv.Perm.sign P : ℤ) : ℝ) *
        ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ N *
        Real.exp (-∑ i : Fin N, (x' i - x (P i)) ^ 2 / (2 * ε)) := by
  unfold permSampleWeight1D
  rfl

/-- Closed-end $k$-bead weight obtained by sampling a permutation $P_m$ at each step $m$. -/
noncomputable def permLoopWeight1D {N k : ℕ} [NeZero k]
    (P : Fin k → Equiv.Perm (Fin N)) (γ : Fin k → Fin N → ℝ) (ε : ℝ) : ℝ :=
  ∏ m : Fin k, permSampleWeight1D (P m) (γ m) (γ (m + 1)) ε

/-- Evaluation lemma for `permLoopWeight1D`. -/
theorem permLoopWeight1D_def {N k : ℕ} [NeZero k]
    (P : Fin k → Equiv.Perm (Fin N)) (γ : Fin k → Fin N → ℝ) (ε : ℝ) :
    permLoopWeight1D P γ ε = ∏ m : Fin k, permSampleWeight1D (P m) (γ m) (γ (m + 1)) ε := by
  unfold permLoopWeight1D
  rfl

end Papers.arxiv_2407_01618
