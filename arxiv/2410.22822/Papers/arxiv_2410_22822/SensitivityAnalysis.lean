module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangting Yu, Shiwei Lan, Kookjin Lee, Alex
   Mahalov, "The Reconstruction of the Space-Dependent Thermal Conductivity from Sparse
   Temperature Measurements", arXiv:2410.22822, https://arxiv.org/abs/2410.22822. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2410_22822.SemiDiscrete1D

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Spectral Sensitivity Analysis, Sharp Threshold Repair, and Large-Time Asymptotics

This module formalizes the one-dimensional modal sensitivity analysis from Section 2.3 of Yu,
Lan, Lee, and Mahalov (`arXiv:2410.22822v1`), together with the sharp threshold repair and a
concrete counterexample to the unamended threshold formula:

* **Rescaled Stiffness Matrix & Spectral Expansion**: `rescaledStiffness1D`
  ($B(a) = \Delta x^2 A(a)$), symmetry (`rescaledStiffness1D_isHermitian`), non-positivity and
  spectral gap (`rescaledStiffness1D_eigenvalues_nonpos`,
  `rescaledStiffness1D_strictly_neg_eigenvalues`), and the modal spectral expansion of extracted
  Duhamel solutions under a spatially constant source (`extract1D_duhamelSolver1D_spectral`).
* **Modal Sensitivity & Envelope Monotonicity**: `modalSensitivity` and `sensitivityEnvelope`,
  their exact derivatives (`hasDerivAt_modalSensitivity`, `hasDerivAt_sensitivityEnvelope`),
  strict decay on $(\Delta x^2 / (-\lambda), \infty)$ (`sensitivityEnvelope_strictAntiOn`), and
  strict growth on $[0, \Delta x^2 / (-\lambda))$ (`sensitivityEnvelope_strictMonoOn`).
* **Sharp Sensitivity Theorem & Counterexample**: `sensitivity_decay_sharp` (and
  `sensitivity_decay_weak`) under the sharp threshold $t_m > \Delta x^2 / (-\lambda_k)$ and
  non-vanishing modal projection, and `sensitivity_sqrt_threshold_counterexample` on a $3$-point
  grid refuting the unamended $\Delta x^2 / \sqrt{-\lambda_k}$ threshold.
* **Large-Time Equilibrium Convergence**: `large_time_equilibrium_tendsto` showing exponential
  convergence of extracted temperatures to the spatial average plus integrated forcing as
  $t \to \infty$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22822

open scoped Matrix

/-! ### Rescaled Stiffness Matrix and Spectral Expansion -/

/-- The grid-step-rescaled 1D periodic stiffness matrix $B(a) = \Delta x^2 A(a)$, whose
eigenvalues $\lambda_1 \le \cdots \le \lambda_{J-1} < \lambda_J = 0$ are independent of the
mesh scaling factor $\Delta x^{-2}$. -/
def rescaledStiffness1D {J : ℕ} [NeZero J] (a : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  (gridStep J) ^ 2 • stiffnessMatrix1D a

/-- Unapplied definitional equation for `rescaledStiffness1D`. -/
theorem rescaledStiffness1D_def {J : ℕ} [NeZero J] (a : Fin J → ℝ) :
    rescaledStiffness1D a = (gridStep J) ^ 2 • stiffnessMatrix1D a := by rfl

/-- Entrywise evaluation of `rescaledStiffness1D`. -/
@[simp]
theorem rescaledStiffness1D_apply {J : ℕ} [NeZero J] (a : Fin J → ℝ) (i j : Fin J) :
    rescaledStiffness1D a i j =
      (if j = i + 1 then a i else 0) + (if j = i - 1 then a (i - 1) else 0) -
        (if j = i then a i + a (i - 1) else 0) := by
  simp only [rescaledStiffness1D_def, Matrix.smul_apply, smul_eq_mul, stiffnessMatrix1D_apply]
  have hdx : (gridStep J) ^ 2 ≠ 0 := pow_ne_zero 2 gridStep_ne_zero
  rw [← mul_assoc, mul_one_div_cancel hdx, one_mul]

/-- Factorization $A(a) = \Delta x^{-2} B(a)$ recovering `stiffnessMatrix1D` from
`rescaledStiffness1D`. -/
theorem stiffnessMatrix1D_eq_inv_dx_sq_smul {J : ℕ} [NeZero J] (a : Fin J → ℝ) :
    stiffnessMatrix1D a = (1 / (gridStep J) ^ 2) • rescaledStiffness1D a := by
  rw [rescaledStiffness1D_def, smul_smul]
  have hdx : (gridStep J) ^ 2 ≠ 0 := pow_ne_zero 2 gridStep_ne_zero
  rw [one_div_mul_cancel hdx, one_smul]

/-- Symmetry (Hermitian property over $\mathbb{R}$) of the rescaled stiffness matrix $B(a)$. -/
theorem rescaledStiffness1D_isHermitian {J : ℕ} [NeZero J] (a : Fin J → ℝ) :
    (rescaledStiffness1D a).IsHermitian := by
  ext i j
  simp only [rescaledStiffness1D_def, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul, star_trivial]
  congr 1
  simpa [Matrix.conjTranspose_apply] using
    congr_fun (congr_fun (stiffnessMatrix1D_isHermitian a).eq i) j

/-- Every row of $B(a)$ sums to zero: $B(a)\mathbf{1}_J = 0$. -/
theorem rescaledStiffness1D_mulVec_ones {J : ℕ} [NeZero J] (a : Fin J → ℝ) :
    (rescaledStiffness1D a).mulVec (fun _ ↦ 1) = 0 := by
  rw [rescaledStiffness1D_def, Matrix.smul_mulVec, stiffnessMatrix1D_mulVec_ones, smul_zero]

/-- For strictly positive conductivity $a_i > 0$, the kernel of $B(a)$ consists precisely of the
spatially constant grid vectors. -/
theorem rescaledStiffness1D_ker_eq_const {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) (v : Fin J → ℝ) :
    (rescaledStiffness1D a).mulVec v = 0 ↔ ∀ i j, v i = v j := by
  rw [rescaledStiffness1D_def, Matrix.smul_mulVec]
  have hdx : (gridStep J) ^ 2 ≠ 0 := pow_ne_zero 2 gridStep_ne_zero
  rw [smul_eq_zero, or_iff_right hdx]
  exact stiffnessMatrix1D_ker_eq_const ha v

/-- For strictly positive conductivity $a_i > 0$, every Hermitian eigenvalue of $B(a)$ satisfies
$\lambda_k \le 0$. -/
theorem rescaledStiffness1D_eigenvalues_nonpos {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) (k : Fin J) :
    (rescaledStiffness1D_isHermitian a).eigenvalues k ≤ 0 := by
  let hB := rescaledStiffness1D_isHermitian a
  let v : Fin J → ℝ := hB.eigenvectorBasis k
  have hv : (rescaledStiffness1D a).mulVec v = (hB.eigenvalues k) • v :=
    hB.mulVec_eigenvectorBasis k
  have hnorm : dotProduct v v = 1 := by
    have h1 : inner ℝ (hB.eigenvectorBasis k) (hB.eigenvectorBasis k) = 1 := by
      rw [real_inner_self_eq_norm_sq, hB.eigenvectorBasis.orthonormal.1 k, one_pow]
    rw [PiLp.inner_apply] at h1
    dsimp [v]
    simpa [dotProduct, sq] using h1
  have hdot : dotProduct v ((stiffnessMatrix1D a).mulVec v) =
      (1 / (gridStep J) ^ 2) * hB.eigenvalues k := by
    rw [stiffnessMatrix1D_eq_inv_dx_sq_smul a, Matrix.smul_mulVec, hv, smul_smul,
      dotProduct_smul, smul_eq_mul, hnorm, mul_one]
  rw [stiffnessMatrix1D_dotProduct_mulVec] at hdot
  have hnonneg :
      0 ≤ (1 / (gridStep J) ^ 2) * ∑ i : Fin J, a i * (v (i + 1) - v i) ^ 2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (ha i).le (sq_nonneg _)
  have hinv : 0 < 1 / (gridStep J) ^ 2 :=
    one_div_pos.mpr (sq_pos_of_pos gridStep_pos)
  nlinarith

/-- Helper: any two eigenvectors of $B(a)$ with eigenvalue $0$ have identical indices when
$a > 0$. -/
private theorem rescaledStiffness1D_zero_eigenvector_unique {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) {k₁ k₂ : Fin J}
    (hk₁ : (rescaledStiffness1D_isHermitian a).eigenvalues k₁ = 0)
    (hk₂ : (rescaledStiffness1D_isHermitian a).eigenvalues k₂ = 0) :
    k₁ = k₂ := by
  by_contra hne
  let hB := rescaledStiffness1D_isHermitian a
  have hker₁ : (rescaledStiffness1D a).mulVec (hB.eigenvectorBasis k₁) = 0 := by
    rw [hB.mulVec_eigenvectorBasis k₁, hk₁, zero_smul]
  have hker₂ : (rescaledStiffness1D a).mulVec (hB.eigenvectorBasis k₂) = 0 := by
    rw [hB.mulVec_eigenvectorBasis k₂, hk₂, zero_smul]
  have hconst₁ := (rescaledStiffness1D_ker_eq_const ha _).mp hker₁
  have hconst₂ := (rescaledStiffness1D_ker_eq_const ha _).mp hker₂
  set c₁ : ℝ := hB.eigenvectorBasis k₁ 0
  set c₂ : ℝ := hB.eigenvectorBasis k₂ 0
  have horth : inner ℝ (hB.eigenvectorBasis k₁) (hB.eigenvectorBasis k₂) = 0 :=
    hB.eigenvectorBasis.orthonormal.2 hne
  have hnorm₁ : ‖hB.eigenvectorBasis k₁‖ = 1 := hB.eigenvectorBasis.orthonormal.1 k₁
  have hnorm₂ : ‖hB.eigenvectorBasis k₂‖ = 1 := hB.eigenvectorBasis.orthonormal.1 k₂
  have hc₁ : c₁ ≠ 0 := by
    intro hc
    have hzero : hB.eigenvectorBasis k₁ = 0 := by
      ext i
      rw [hconst₁ i 0]
      exact hc
    rw [hzero, norm_zero] at hnorm₁
    exact zero_ne_one hnorm₁
  have hc₂ : c₂ ≠ 0 := by
    intro hc
    have hzero : hB.eigenvectorBasis k₂ = 0 := by
      ext i
      rw [hconst₂ i 0]
      exact hc
    rw [hzero, norm_zero] at hnorm₂
    exact zero_ne_one hnorm₂
  have hinner :
      inner ℝ (hB.eigenvectorBasis k₁) (hB.eigenvectorBasis k₂) = (J : ℝ) * (c₁ * c₂) := by
    rw [PiLp.inner_apply]
    simp_rw [hconst₁ _ 0, hconst₂ _ 0]
    simp [c₁, c₂, mul_comm]
  rw [hinner] at horth
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  exact mul_ne_zero hJ (mul_ne_zero hc₁ hc₂) horth

/-- Zero is an eigenvalue of $B(a)$ corresponding to the constant eigenvector $\mathbf{1}_J$. -/
theorem rescaledStiffness1D_zero_eigenvalue {J : ℕ} [NeZero J] (a : Fin J → ℝ) :
    ∃ k : Fin J, (rescaledStiffness1D_isHermitian a).eigenvalues k = 0 := by
  by_contra hno
  push Not at hno
  let hB := rescaledStiffness1D_isHermitian a
  let ones : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (fun _ : Fin J ↦ (1 : ℝ))
  have hmul : (rescaledStiffness1D a).mulVec (ones : Fin J → ℝ) = 0 :=
    rescaledStiffness1D_mulVec_ones a
  have hcoeff : ∀ k : Fin J, inner ℝ (hB.eigenvectorBasis k) ones = 0 := by
    intro k
    have hsym :
        inner ℝ (hB.eigenvectorBasis k) (WithLp.toLp 2 ((rescaledStiffness1D a).mulVec ones)) =
          (hB.eigenvalues k) * inner ℝ (hB.eigenvectorBasis k) ones := by
      have h1 :
          inner ℝ (WithLp.toLp 2 ((rescaledStiffness1D a).mulVec (hB.eigenvectorBasis k))) ones =
            inner ℝ (hB.eigenvectorBasis k)
              (WithLp.toLp 2 ((rescaledStiffness1D a).mulVec ones)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hEntry : rescaledStiffness1D a j i = rescaledStiffness1D a i j := by
          simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB.eq i) j
        rw [hEntry]
        ring
      rw [← h1]
      have hvec :
          WithLp.toLp 2 ((rescaledStiffness1D a).mulVec (hB.eigenvectorBasis k)) =
            (hB.eigenvalues k) • hB.eigenvectorBasis k := by
        ext i
        exact congr_fun (hB.mulVec_eigenvectorBasis k) i
      rw [hvec, inner_smul_left, conj_trivial]
    rw [hmul] at hsym
    have hzero : (0 : ℝ) = (hB.eigenvalues k) * inner ℝ (hB.eigenvectorBasis k) ones := by
      simpa using hsym
    exact (mul_eq_zero.mp hzero.symm).resolve_left (hno k)
  have hnorm_zero : ‖ones‖ ^ 2 = 0 := by
    rw [← hB.eigenvectorBasis.sum_sq_inner_right ones]
    simp [hcoeff]
  have hones_zero : ones = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)
  have h10 : (1 : ℝ) = 0 := congr_fun (congr_arg WithLp.ofLp hones_zero) 0
  exact one_ne_zero h10

/-- Multiplicity $1$ of the zero eigenvalue of $B(a)$ when $a_i > 0$. -/
theorem rescaledStiffness1D_card_zero_eigenvalue {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) :
    Fintype.card {k : Fin J // (rescaledStiffness1D_isHermitian a).eigenvalues k = 0} = 1 := by
  obtain ⟨k₀, hk₀⟩ := rescaledStiffness1D_zero_eigenvalue a
  refine Fintype.card_eq_one_iff.mpr ⟨⟨k₀, hk₀⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  exact Subtype.ext (rescaledStiffness1D_zero_eigenvector_unique ha hk hk₀)

/-- Spectral gap of $B(a)$: when $a_i > 0$, exactly $J - 1$ eigenvalues are strictly negative
($\lambda_1 \le \cdots \le \lambda_{J-1} < \lambda_J = 0$). -/
theorem rescaledStiffness1D_strictly_neg_eigenvalues {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) :
    Fintype.card {k : Fin J // (rescaledStiffness1D_isHermitian a).eigenvalues k < 0} = J - 1 := by
  let hB := rescaledStiffness1D_isHermitian a
  have hcompl :
      Fintype.card {k : Fin J // ¬ hB.eigenvalues k < 0} =
        Fintype.card (Fin J) - Fintype.card {k : Fin J // hB.eigenvalues k < 0} :=
    Fintype.card_subtype_compl (fun k : Fin J ↦ hB.eigenvalues k < 0)
  have hle : Fintype.card {k : Fin J // hB.eigenvalues k < 0} ≤ Fintype.card (Fin J) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have heq_sub :
      Fintype.card {k : Fin J // ¬ hB.eigenvalues k < 0} =
        Fintype.card {k : Fin J // hB.eigenvalues k = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun k ↦ ?_)
    constructor
    · intro hnot
      exact le_antisymm (rescaledStiffness1D_eigenvalues_nonpos ha k) (not_lt.mp hnot)
    · intro heq
      rw [heq]
      exact lt_irrefl 0
  rw [heq_sub, rescaledStiffness1D_card_zero_eigenvalue ha, Fintype.card_fin] at hcompl
  rw [Fintype.card_fin] at hle
  omega

/-- Helper: modal spectral expansion of `(NormedSpace.exp (s • B)).mulVec u₀` for any real
Hermitian matrix $B$. -/
private theorem isHermitian_exp_smul_mulVec_apply {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : B.IsHermitian) (s : ℝ) (u₀ : Fin J → ℝ) (j : Fin J) :
    ((NormedSpace.exp (s • B)).mulVec u₀) j =
      ∑ k : Fin J,
        Real.exp (s * hB.eigenvalues k) *
          (hB.eigenvectorBasis k j * ∑ i : Fin J, hB.eigenvectorBasis k i * u₀ i) := by
  let U : (Matrix (Fin J) (Fin J) ℝ)ˣ := Unitary.toUnits hB.eigenvectorUnitary
  have hU_coe : (U : Matrix (Fin J) (Fin J) ℝ) = hB.eigenvectorUnitary := rfl
  have hUinv_coe :
      (↑(U⁻¹) : Matrix (Fin J) (Fin J) ℝ) =
        star (hB.eigenvectorUnitary : Matrix (Fin J) (Fin J) ℝ) :=
    rfl
  have hspec : B = (U : Matrix (Fin J) (Fin J) ℝ) *
      Matrix.diagonal hB.eigenvalues * (↑(U⁻¹) : Matrix (Fin J) (Fin J) ℝ) := by
    rw [hU_coe, hUinv_coe]
    simpa [Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hdiag_smul :
      s • Matrix.diagonal hB.eigenvalues = Matrix.diagonal (fun k ↦ s * hB.eigenvalues k) := by
    ext a b
    simp [Matrix.diagonal_apply]
  have hsmul : s • B = (U : Matrix (Fin J) (Fin J) ℝ) *
      Matrix.diagonal (fun k ↦ s * hB.eigenvalues k) * (↑(U⁻¹) : Matrix (Fin J) (Fin J) ℝ) := by
    rw [congrArg (s • ·) hspec, ← smul_mul_assoc, ← smul_mul_assoc, smul_mul_assoc,
      ← mul_smul_comm, hdiag_smul]
  have hexp : NormedSpace.exp (s • B) = (U : Matrix (Fin J) (Fin J) ℝ) *
      Matrix.diagonal (fun k ↦ Real.exp (s * hB.eigenvalues k)) *
        (↑(U⁻¹) : Matrix (Fin J) (Fin J) ℝ) := by
    rw [hsmul, Matrix.exp_units_conj U (Matrix.diagonal (fun k ↦ s * hB.eigenvalues k)),
      Matrix.exp_diagonal]
    congr 3
    ext k
    simp only [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [hexp]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply]
  have hU : ∀ a b : Fin J, (U : Matrix (Fin J) (Fin J) ℝ) a b = hB.eigenvectorBasis b a :=
    fun a b ↦ hB.eigenvectorUnitary_apply a b
  have hUinv :
      ∀ a b : Fin J, (↑(U⁻¹) : Matrix (Fin J) (Fin J) ℝ) a b = hB.eigenvectorBasis a b := by
    intro a b
    rw [hUinv_coe]
    simp [Matrix.star_apply]
  simp_rw [hU, hUinv]
  have hdiag : ∀ i : Fin J,
      (∑ x : Fin J,
        (∑ k : Fin J, hB.eigenvectorBasis k j *
          if k = x then Real.exp (s * hB.eigenvalues k) else 0) *
        hB.eigenvectorBasis x i) * u₀ i =
      ∑ k : Fin J,
        Real.exp (s * hB.eigenvalues k) *
          (hB.eigenvectorBasis k j * (hB.eigenvectorBasis k i * u₀ i)) := by
    intro i
    have hinner :
        (∑ x : Fin J,
          (∑ k : Fin J, hB.eigenvectorBasis k j *
            if k = x then Real.exp (s * hB.eigenvalues k) else 0) *
          hB.eigenvectorBasis x i) =
        ∑ k : Fin J, hB.eigenvectorBasis k j *
          Real.exp (s * hB.eigenvalues k) * hB.eigenvectorBasis k i := by
      simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hinner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hdiag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- Spectral expansion of the extracted 1D Duhamel solution under a spatially constant heat
source $f(t, x) = \varphi(t)$:
$$\mathtt{Extract}_{s}(\mathbf{u}(t; a)) =
\sum_{k=1}^{J} \exp\!\left(\frac{t}{\Delta x^2}\lambda_k\right) v_k(j_s) (v_k^\top \mathbf{u}_0)
+ \int_0^t \varphi(\tau)\,d\tau.$$
-/
theorem extract1D_duhamelSolver1D_spectral {J : ℕ} [NeZero J] (a u₀ : Fin J → ℝ)
    (φ : ℝ → ℝ) (pos t : ℝ) :
    let hB := rescaledStiffness1D_isHermitian a
    extract1D J pos (duhamelSolver1D a u₀ (fun τ _ ↦ φ τ) t) =
      (∑ k : Fin J,
        Real.exp ((t / (gridStep J) ^ 2) * hB.eigenvalues k) *
          (hB.eigenvectorBasis k (nearestGridIndex1D J pos) *
            ∑ i : Fin J, hB.eigenvectorBasis k i * u₀ i)) +
      ∫ τ in (0 : ℝ)..t, φ τ := by
  intro hB
  rw [duhamelSolver1D_const_source a u₀ φ t, extract1D_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_one]
  congr 1
  have hsmul : t • stiffnessMatrix1D a = (t / (gridStep J) ^ 2) • rescaledStiffness1D a := by
    rw [stiffnessMatrix1D_eq_inv_dx_sq_smul a, smul_smul, mul_one_div]
  rw [hsmul]
  exact isHermitian_exp_smul_mulVec_apply hB (t / (gridStep J) ^ 2) u₀ (nearestGridIndex1D J pos)

/-! ### Modal Sensitivity and Envelope Monotonicity -/

/-- Modal eigenvalue sensitivity $\frac{\partial}{\partial \lambda_k}
\bigl[\exp((t / \Delta x^2)\lambda_k) c_k\bigr] =
\frac{t}{\Delta x^2} \exp\!\left(\frac{t}{\Delta x^2}\lambda_k\right) c_k$. -/
def modalSensitivity (dx lam coeff t : ℝ) : ℝ :=
  (t / dx ^ 2) * Real.exp ((t / dx ^ 2) * lam) * coeff

/-- Unapplied definitional equation for `modalSensitivity`. -/
theorem modalSensitivity_def (dx lam coeff t : ℝ) :
    modalSensitivity dx lam coeff t = (t / dx ^ 2) * Real.exp ((t / dx ^ 2) * lam) * coeff := by
  rfl

/-- Pointwise evaluation of `modalSensitivity`. -/
@[simp]
theorem modalSensitivity_apply (dx lam coeff t : ℝ) :
    modalSensitivity dx lam coeff t = (t / dx ^ 2) * Real.exp ((t / dx ^ 2) * lam) * coeff := by
  rfl

/-- Derivative of a single modal contribution $\lambda \mapsto \exp((t / \Delta x^2)\lambda)\,c$
with respect to the rescaled eigenvalue $\lambda$. -/
theorem hasDerivAt_modalSensitivity (dx lam coeff t : ℝ) :
    HasDerivAt (fun lam ↦ Real.exp ((t / dx ^ 2) * lam) * coeff)
      (modalSensitivity dx lam coeff t) lam := by
  have hlin : HasDerivAt (fun l : ℝ ↦ (t / dx ^ 2) * l) (t / dx ^ 2) lam := by
    simpa using (hasDerivAt_id lam).const_mul (t / dx ^ 2)
  have hexp : HasDerivAt (fun l : ℝ ↦ Real.exp ((t / dx ^ 2) * l))
      (Real.exp ((t / dx ^ 2) * lam) * (t / dx ^ 2)) lam :=
    (Real.hasDerivAt_exp ((t / dx ^ 2) * lam)).comp lam hlin
  convert hexp.mul_const coeff using 1
  rw [modalSensitivity_apply]
  ring

/-- Time-dependent sensitivity envelope $E_{\Delta x, \lambda}(t) =
\frac{t}{\Delta x^2} \exp\!\left(\frac{t}{\Delta x^2}\lambda\right)$. -/
def sensitivityEnvelope (dx lam t : ℝ) : ℝ :=
  (t / dx ^ 2) * Real.exp ((t / dx ^ 2) * lam)

/-- Unapplied definitional equation for `sensitivityEnvelope`. -/
theorem sensitivityEnvelope_def (dx lam t : ℝ) :
    sensitivityEnvelope dx lam t = (t / dx ^ 2) * Real.exp ((t / dx ^ 2) * lam) := by rfl

/-- Pointwise evaluation of `sensitivityEnvelope`. -/
@[simp]
theorem sensitivityEnvelope_apply (dx lam t : ℝ) :
    sensitivityEnvelope dx lam t = (t / dx ^ 2) * Real.exp ((t / dx ^ 2) * lam) := by rfl

/-- Factorization `modalSensitivity dx lam coeff t = sensitivityEnvelope dx lam t * coeff`. -/
theorem modalSensitivity_eq_envelope_mul (dx lam coeff t : ℝ) :
    modalSensitivity dx lam coeff t = sensitivityEnvelope dx lam t * coeff := by
  rfl

/-- Exact time derivative of `sensitivityEnvelope`:
$$\frac{\mathrm{d}}{\mathrm{d}t}\left[\frac{t}{\Delta x^2}
\exp\!\left(\frac{t}{\Delta x^2}\lambda\right)\right] =
\frac{1}{\Delta x^2}\left(1 + \lambda\frac{t}{\Delta x^2}\right)
\exp\!\left(\frac{t}{\Delta x^2}\lambda\right).$$
-/
theorem hasDerivAt_sensitivityEnvelope (dx lam t : ℝ) :
    HasDerivAt (sensitivityEnvelope dx lam)
      ((1 / dx ^ 2) * (1 + lam * (t / dx ^ 2)) * Real.exp ((t / dx ^ 2) * lam)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / dx ^ 2) (1 / dx ^ 2) t :=
    (hasDerivAt_id t).div_const (dx ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s / dx ^ 2) * lam) ((1 / dx ^ 2) * lam) t :=
    h1.mul_const lam
  have h3 := (Real.hasDerivAt_exp ((t / dx ^ 2) * lam)).comp t h2
  exact (h1.mul h3).congr_deriv (by dsimp; ring)

/-- Strict decay of `sensitivityEnvelope` for $t > \Delta x^2 / (-\lambda)$ when $\Delta x > 0$
and $\lambda < 0$. -/
theorem sensitivityEnvelope_strictAntiOn {dx lam t_m t_n : ℝ}
    (hdx : 0 < dx) (hlam : lam < 0) (htm : dx ^ 2 / (-lam) < t_m) (htmn : t_m < t_n) :
    sensitivityEnvelope dx lam t_n < sensitivityEnvelope dx lam t_m := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (sensitivityEnvelope dx lam)
    (fun s ↦ (1 / dx ^ 2) * (1 + lam * (s / dx ^ 2)) * Real.exp ((s / dx ^ 2) * lam))
    htmn (fun s _ ↦ (hasDerivAt_sensitivityEnvelope dx lam s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_sensitivityEnvelope dx lam s)
  have hneg_lam : 0 < -lam := neg_pos.mpr hlam
  have hdx2 : 0 < dx ^ 2 := sq_pos_of_pos hdx
  have hc_gt : dx ^ 2 / (-lam) < c := lt_trans htm hc.1
  have h1 : dx ^ 2 < (-lam) * c := by
    have := (div_lt_iff₀ hneg_lam).mp hc_gt
    linarith
  have h2 : 1 < (-lam) * (c / dx ^ 2) := by
    rw [← mul_div_assoc, one_lt_div hdx2]
    exact h1
  have hfac : 1 + lam * (c / dx ^ 2) < 0 := by linarith
  have hderiv_neg :
      (1 / dx ^ 2) * (1 + lam * (c / dx ^ 2)) * Real.exp ((c / dx ^ 2) * lam) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hfac) (Real.exp_pos _)
  rw [hslope] at hderiv_neg
  have hdiff : 0 < t_n - t_m := sub_pos.mpr htmn
  have hnum : sensitivityEnvelope dx lam t_n - sensitivityEnvelope dx lam t_m < 0 :=
    (div_neg_iff.mp hderiv_neg).resolve_left (fun h ↦ by linarith) |>.1
  linarith

/-- Strict growth of `sensitivityEnvelope` on $(-\infty, \Delta x^2 / (-\lambda))$ when
$\Delta x > 0$ and $\lambda < 0$. -/
theorem sensitivityEnvelope_strictMonoOn {dx lam t_m t_n : ℝ}
    (hdx : 0 < dx) (hlam : lam < 0) (htmn : t_m < t_n)
    (htn : t_n < dx ^ 2 / (-lam)) :
    sensitivityEnvelope dx lam t_m < sensitivityEnvelope dx lam t_n := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (sensitivityEnvelope dx lam)
    (fun s ↦ (1 / dx ^ 2) * (1 + lam * (s / dx ^ 2)) * Real.exp ((s / dx ^ 2) * lam))
    htmn (fun s _ ↦ (hasDerivAt_sensitivityEnvelope dx lam s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_sensitivityEnvelope dx lam s)
  have hneg_lam : 0 < -lam := neg_pos.mpr hlam
  have hdx2 : 0 < dx ^ 2 := sq_pos_of_pos hdx
  have hc_lt : c < dx ^ 2 / (-lam) := lt_trans hc.2 htn
  have h1 : (-lam) * c < dx ^ 2 := by
    have := (lt_div_iff₀ hneg_lam).mp hc_lt
    linarith
  have h2 : (-lam) * (c / dx ^ 2) < 1 := by
    rw [← mul_div_assoc, div_lt_one hdx2]
    exact h1
  have hfac : 0 < 1 + lam * (c / dx ^ 2) := by linarith
  have hderiv_pos :
      0 < (1 / dx ^ 2) * (1 + lam * (c / dx ^ 2)) * Real.exp ((c / dx ^ 2) * lam) :=
    mul_pos (mul_pos (by positivity) hfac) (Real.exp_pos _)
  rw [hslope] at hderiv_pos
  have hdiff : 0 < t_n - t_m := sub_pos.mpr htmn
  have hnum : 0 < sensitivityEnvelope dx lam t_n - sensitivityEnvelope dx lam t_m :=
    (div_pos_iff.mp hderiv_pos).resolve_right (fun h ↦ by linarith) |>.1
  linarith

/-! ### Sharp Repaired Sensitivity Theorem and Counterexample -/

/-- Weak modal sensitivity decay under the sharp threshold $t_m > \Delta x^2 / (-\lambda_k)$ for
repeated measurements at the same sensor location $s(t_m) = s(t_n)$. -/
theorem sensitivity_decay_weak {J : ℕ} [NeZero J] {dx lam_k t_m t_n : ℝ}
    (hdx : 0 < dx) (hlam : lam_k < 0) {s : ℝ → ℝ} (hs : s t_m = s t_n)
    (htm : dx ^ 2 / (-lam_k) < t_m) (htmn : t_m < t_n)
    (v_k u₀ : Fin J → ℝ) :
    |modalSensitivity dx lam_k
      (v_k (nearestGridIndex1D J (s t_n)) * ∑ i : Fin J, v_k i * u₀ i) t_n| ≤
    |modalSensitivity dx lam_k
      (v_k (nearestGridIndex1D J (s t_m)) * ∑ i : Fin J, v_k i * u₀ i) t_m| := by
  have hneg_lam : 0 < -lam_k := neg_pos.mpr hlam
  have hthresh_pos : 0 < dx ^ 2 / (-lam_k) := div_pos (sq_pos_of_pos hdx) hneg_lam
  have htm_pos : 0 < t_m := lt_trans hthresh_pos htm
  have htn_pos : 0 < t_n := lt_trans htm_pos htmn
  have henv_m : 0 ≤ sensitivityEnvelope dx lam_k t_m :=
    mul_nonneg (div_nonneg htm_pos.le (sq_nonneg dx)) (Real.exp_nonneg _)
  have henv_n : 0 ≤ sensitivityEnvelope dx lam_k t_n :=
    mul_nonneg (div_nonneg htn_pos.le (sq_nonneg dx)) (Real.exp_nonneg _)
  have hanti := sensitivityEnvelope_strictAntiOn hdx hlam htm htmn
  rw [hs, modalSensitivity_eq_envelope_mul, modalSensitivity_eq_envelope_mul,
    abs_mul, abs_of_nonneg henv_n]
  conv_rhs => rw [abs_mul, abs_of_nonneg henv_m]
  exact mul_le_mul_of_nonneg_right hanti.le (abs_nonneg _)

/-- Sharp repaired modal sensitivity theorem: when $t_n > t_m > \Delta x^2 / (-\lambda_k)$,
$s(t_m) = s(t_n)$, and the modal projection $v_k(j_m)(v_k^\top \mathbf{u}_0) \ne 0$, the later
measurement is strictly less sensitive to perturbations in $\lambda_k$ than the earlier one. -/
theorem sensitivity_decay_sharp {J : ℕ} [NeZero J] {dx lam_k t_m t_n : ℝ}
    (hdx : 0 < dx) (hlam : lam_k < 0) {s : ℝ → ℝ} (hs : s t_m = s t_n)
    (htm : dx ^ 2 / (-lam_k) < t_m) (htmn : t_m < t_n)
    {v_k u₀ : Fin J → ℝ}
    (hcoeff : v_k (nearestGridIndex1D J (s t_m)) * ∑ i : Fin J, v_k i * u₀ i ≠ 0) :
    |modalSensitivity dx lam_k
      (v_k (nearestGridIndex1D J (s t_n)) * ∑ i : Fin J, v_k i * u₀ i) t_n| <
    |modalSensitivity dx lam_k
      (v_k (nearestGridIndex1D J (s t_m)) * ∑ i : Fin J, v_k i * u₀ i) t_m| := by
  have hneg_lam : 0 < -lam_k := neg_pos.mpr hlam
  have hthresh_pos : 0 < dx ^ 2 / (-lam_k) := div_pos (sq_pos_of_pos hdx) hneg_lam
  have htm_pos : 0 < t_m := lt_trans hthresh_pos htm
  have htn_pos : 0 < t_n := lt_trans htm_pos htmn
  have henv_m : 0 ≤ sensitivityEnvelope dx lam_k t_m :=
    mul_nonneg (div_nonneg htm_pos.le (sq_nonneg dx)) (Real.exp_nonneg _)
  have henv_n : 0 ≤ sensitivityEnvelope dx lam_k t_n :=
    mul_nonneg (div_nonneg htn_pos.le (sq_nonneg dx)) (Real.exp_nonneg _)
  have hanti := sensitivityEnvelope_strictAntiOn hdx hlam htm htmn
  rw [hs] at hcoeff ⊢
  rw [modalSensitivity_eq_envelope_mul, modalSensitivity_eq_envelope_mul,
    abs_mul, abs_of_nonneg henv_n]
  conv_rhs => rw [abs_mul, abs_of_nonneg henv_m]
  exact mul_lt_mul_of_pos_right hanti (abs_pos.mpr hcoeff)

/-- Explicit counterexample on a $3$-point periodic grid ($J = 3$, uniform conductivity
$a \equiv 1 / 100$, eigenvalue $\lambda = -3 / 100$, eigenvector $\mathbf{u}_0 = (1, -1, 0)^\top$,
stationary sensor $s(t) \equiv 0$, and times $t_m = 1$, $t_n = 2$) showing that the unamended
threshold $t_m > \Delta x^2 / \sqrt{-\lambda}$ fails: sensitivity strictly *increases* from
$t_m = 1$ to $t_n = 2$. -/
theorem sensitivity_sqrt_threshold_counterexample :
    let a : Fin 3 → ℝ := fun _ ↦ 1 / 100
    let lam : ℝ := -3 / 100
    let u₀ : Fin 3 → ℝ := ![1, -1, 0]
    let s : ℝ → ℝ := fun _ ↦ 0
    let t_m : ℝ := 1
    let t_n : ℝ := 2
    let coeff : ℝ := u₀ (nearestGridIndex1D 3 (s t_m)) * dotProduct u₀ u₀
    (rescaledStiffness1D a).mulVec u₀ = lam • u₀ ∧
      lam < 0 ∧
      gridStep 3 ^ 2 / Real.sqrt (-lam) < t_m ∧
      t_m < t_n ∧
      s t_m = s t_n ∧
      coeff ≠ 0 ∧
      |modalSensitivity (gridStep 3) lam coeff t_m| <
        |modalSensitivity (gridStep 3) lam coeff t_n| := by
  dsimp only
  have heig : (rescaledStiffness1D (fun _ : Fin 3 ↦ (1 : ℝ) / 100)).mulVec (![1, -1, 0]) =
      ((-3 : ℝ) / 100) • (![1, -1, 0]) := by
    have heq2 : (-1 : Fin 3) = 2 := by decide
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rescaledStiffness1D_apply, heq2] <;>
      norm_num
  have hdx : gridStep 3 = 1 / 3 := by
    rw [gridStep_def]
    norm_num
  have hsqrt : (gridStep 3) ^ 2 / Real.sqrt (-(-3 / 100)) < 1 := by
    rw [hdx]
    have hpos : 0 < Real.sqrt (3 / 100) := Real.sqrt_pos.mpr (by norm_num)
    have hneg : -(-3 / 100 : ℝ) = 3 / 100 := by norm_num
    rw [hneg, div_lt_one hpos]
    have hsq : ((1 / 3 : ℝ) ^ 2) ^ 2 < 3 / 100 := by norm_num
    have hlt := Real.sqrt_lt_sqrt (by positivity) hsq
    simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 3) ^ 2)] using hlt
  have hidx : nearestGridIndex1D 3 0 = 0 := by
    have hmin := nearestGridIndex1D_min 3 0 0
    have hzero : circleDist (gridPoint1D 3 0) 0 = 0 := by
      simp [gridPoint1D_def]
    rw [hzero] at hmin
    have heq0 : circleDist (gridPoint1D 3 (nearestGridIndex1D 3 0)) 0 = 0 :=
      le_antisymm hmin (circleDist_nonneg _ _)
    rcases hidx_eq : nearestGridIndex1D 3 0 with ⟨k, hk⟩
    rw [hidx_eq] at heq0
    interval_cases k
    · rfl
    · exfalso
      have h1 : circleDist (gridPoint1D 3 (⟨1, hk⟩ : Fin 3)) 0 = 1 / 3 := by
        rw [gridPoint1D_def, circleDist_def]
        norm_num [Int.fract_eq_self.mpr]
      rw [h1] at heq0
      norm_num at heq0
    · exfalso
      have h2 : circleDist (gridPoint1D 3 (⟨2, hk⟩ : Fin 3)) 0 = 1 / 3 := by
        rw [gridPoint1D_def, circleDist_def]
        norm_num [Int.fract_eq_self.mpr]
      rw [h2] at heq0
      norm_num at heq0
  have hcoeff : (![1, -1, 0] : Fin 3 → ℝ) (nearestGridIndex1D 3 0) *
      dotProduct (![1, -1, 0] : Fin 3 → ℝ) (![1, -1, 0] : Fin 3 → ℝ) = 2 := by
    rw [hidx]
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  have hsens :
      |modalSensitivity (gridStep 3) (-3 / 100)
        ((![1, -1, 0] : Fin 3 → ℝ) (nearestGridIndex1D 3 0) *
          dotProduct (![1, -1, 0] : Fin 3 → ℝ) (![1, -1, 0] : Fin 3 → ℝ)) 1| <
      |modalSensitivity (gridStep 3) (-3 / 100)
        ((![1, -1, 0] : Fin 3 → ℝ) (nearestGridIndex1D 3 0) *
          dotProduct (![1, -1, 0] : Fin 3 → ℝ) (![1, -1, 0] : Fin 3 → ℝ)) 2| := by
    rw [hcoeff, hdx, modalSensitivity_apply, modalSensitivity_apply]
    have hm_pos :
        0 < (1 / ((1 / 3 : ℝ) ^ 2)) * Real.exp ((1 / ((1 / 3 : ℝ) ^ 2)) * (-3 / 100)) * 2 := by
      positivity
    have hn_pos :
        0 < (2 / ((1 / 3 : ℝ) ^ 2)) * Real.exp ((2 / ((1 / 3 : ℝ) ^ 2)) * (-3 / 100)) * 2 := by
      positivity
    rw [abs_of_pos hm_pos, abs_of_pos hn_pos]
    have hrew1 : (1 / ((1 / 3 : ℝ) ^ 2)) * Real.exp ((1 / ((1 / 3 : ℝ) ^ 2)) * (-3 / 100)) * 2 =
        18 * Real.exp (-(27 / 100)) := by
      norm_num
      ring
    have hrew2 : (2 / ((1 / 3 : ℝ) ^ 2)) * Real.exp ((2 / ((1 / 3 : ℝ) ^ 2)) * (-3 / 100)) * 2 =
        36 * Real.exp (-(54 / 100)) := by
      norm_num
      ring
    rw [hrew1, hrew2]
    have hexp_bound : Real.exp (27 / 100) < 2 := by
      have h1 : -(27 / 100 : ℝ) + 1 ≤ Real.exp (-(27 / 100)) :=
        Real.add_one_le_exp (-(27 / 100))
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (27 / 100) := Real.exp_pos _
      have hmul : (73 / 100 : ℝ) * Real.exp (27 / 100) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1 hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at this
        linarith
      linarith
    have hfactor : Real.exp (-(27 / 100)) = Real.exp (27 / 100) * Real.exp (-(54 / 100)) := by
      rw [← Real.exp_add]
      norm_num
    rw [hfactor]
    have he54 : 0 < Real.exp (-(54 / 100)) := Real.exp_pos _
    nlinarith
  refine ⟨heig, by norm_num, hsqrt, by norm_num, rfl, ?_, hsens⟩
  rw [hcoeff]
  norm_num

/-! ### Large-Time Equilibrium Asymptotics -/

/-- Large-time equilibrium convergence: when $a_i > 0$ and $f(t, x) = \varphi(t)$ is spatially
constant, the extracted temperature approaches the spatial average of $\mathbf{u}_0$ plus the
accumulated external heat source as $t \to \infty$. -/
theorem large_time_equilibrium_tendsto {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) (u₀ : Fin J → ℝ) (φ : ℝ → ℝ) (pos : ℝ) :
    Filter.Tendsto
      (fun t ↦ extract1D J pos (duhamelSolver1D a u₀ (fun τ _ ↦ φ τ) t) -
        ((1 / (J : ℝ)) * ∑ i : Fin J, u₀ i + ∫ τ in (0 : ℝ)..t, φ τ))
      Filter.atTop (nhds 0) := by
  let hB := rescaledStiffness1D_isHermitian a
  obtain ⟨k₀, hk₀⟩ := rescaledStiffness1D_zero_eigenvalue a
  have hk₀_unique : ∀ k : Fin J, hB.eigenvalues k = 0 → k = k₀ := fun k hk ↦
    rescaledStiffness1D_zero_eigenvector_unique ha hk hk₀
  have hker₀ : (rescaledStiffness1D a).mulVec (hB.eigenvectorBasis k₀) = 0 := by
    rw [hB.mulVec_eigenvectorBasis k₀, hk₀, zero_smul]
  have hconst₀ := (rescaledStiffness1D_ker_eq_const ha _).mp hker₀
  set c : ℝ := hB.eigenvectorBasis k₀ 0
  have hc_sq : c ^ 2 = 1 / (J : ℝ) := by
    have hnorm : ‖hB.eigenvectorBasis k₀‖ ^ 2 = 1 := by
      rw [hB.eigenvectorBasis.orthonormal.1 k₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simp_rw [Real.norm_eq_abs, sq_abs, hconst₀ _ 0] at hnorm
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnorm
    have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
    exact eq_one_div_of_mul_eq_one_right (by linarith)
  have hk₀_term : ∀ t : ℝ,
      Real.exp ((t / (gridStep J) ^ 2) * hB.eigenvalues k₀) *
        (hB.eigenvectorBasis k₀ (nearestGridIndex1D J pos) *
          ∑ i : Fin J, hB.eigenvectorBasis k₀ i * u₀ i) =
      (1 / (J : ℝ)) * ∑ i : Fin J, u₀ i := by
    intro t
    rw [hk₀, mul_zero, Real.exp_zero, one_mul, hconst₀ (nearestGridIndex1D J pos) 0]
    simp_rw [hconst₀ _ 0]
    rw [← Finset.mul_sum]
    calc c * (c * ∑ i : Fin J, u₀ i) = c ^ 2 * ∑ i : Fin J, u₀ i := by ring
      _ = (1 / (J : ℝ)) * ∑ i : Fin J, u₀ i := by rw [hc_sq]
  have hrewrite :
      (fun t : ℝ ↦ extract1D J pos (duhamelSolver1D a u₀ (fun τ _ ↦ φ τ) t) -
        ((1 / (J : ℝ)) * ∑ i : Fin J, u₀ i + ∫ τ in (0 : ℝ)..t, φ τ)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.univ.erase k₀,
        Real.exp ((t / (gridStep J) ^ 2) * hB.eigenvalues k) *
          (hB.eigenvectorBasis k (nearestGridIndex1D J pos) *
            ∑ i : Fin J, hB.eigenvectorBasis k i * u₀ i) := by
    ext t
    rw [extract1D_duhamelSolver1D_spectral a u₀ φ pos t]
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hk₀_term t]
    ring
  rw [hrewrite]
  have hterm : ∀ k ∈ Finset.univ.erase k₀,
      Filter.Tendsto
        (fun t : ℝ ↦
          Real.exp ((t / (gridStep J) ^ 2) * hB.eigenvalues k) *
            (hB.eigenvectorBasis k (nearestGridIndex1D J pos) *
              ∑ i : Fin J, hB.eigenvectorBasis k i * u₀ i))
        Filter.atTop (nhds 0) := by
    intro k hk
    have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    have hle : hB.eigenvalues k ≤ 0 := rescaledStiffness1D_eigenvalues_nonpos ha k
    have hlt : hB.eigenvalues k < 0 :=
      lt_of_le_of_ne hle (fun heq ↦ hne (hk₀_unique k heq))
    have hdx2 : 0 < (gridStep J) ^ 2 := sq_pos_of_pos gridStep_pos
    have hatbot : Filter.Tendsto (fun t : ℝ ↦ (t / (gridStep J) ^ 2) * hB.eigenvalues k)
        Filter.atTop Filter.atBot := by
      have hdiv : Filter.Tendsto (fun t : ℝ ↦ t / (gridStep J) ^ 2) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const hdx2 Filter.tendsto_id
      exact Filter.Tendsto.atTop_mul_const_of_neg hlt hdiv
    have hexp0 : Filter.Tendsto
        (fun t : ℝ ↦ Real.exp ((t / (gridStep J) ^ 2) * hB.eigenvalues k))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hatbot
    simpa using hexp0.mul_const
      (hB.eigenvectorBasis k (nearestGridIndex1D J pos) *
        ∑ i : Fin J, hB.eigenvectorBasis k i * u₀ i)
  have hsum : ∀ s : Finset (Fin J),
      (∀ k ∈ s,
        Filter.Tendsto
          (fun t : ℝ ↦
            Real.exp ((t / (gridStep J) ^ 2) * hB.eigenvalues k) *
              (hB.eigenvectorBasis k (nearestGridIndex1D J pos) *
                ∑ i : Fin J, hB.eigenvectorBasis k i * u₀ i))
          Filter.atTop (nhds 0)) →
      Filter.Tendsto
        (fun t : ℝ ↦ ∑ k ∈ s,
          Real.exp ((t / (gridStep J) ^ 2) * hB.eigenvalues k) *
            (hB.eigenvectorBasis k (nearestGridIndex1D J pos) *
              ∑ i : Fin J, hB.eigenvectorBasis k i * u₀ i))
        Filter.atTop (nhds 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert k s hks ih =>
      intro hs
      simp_rw [Finset.sum_insert hks]
      have h1 := hs k (Finset.mem_insert_self k s)
      have h2 := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      simpa using h1.add h2
  exact hsum (Finset.univ.erase k₀) hterm

end Papers.arxiv_2410_22822
