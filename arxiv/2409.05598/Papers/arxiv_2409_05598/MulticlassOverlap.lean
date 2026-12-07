module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Obuchi, Toshiyuki Tanaka, "When
   resampling/reweighting improves feature learning in imbalanced classification?: A toy-model
   study", arXiv:2409.05598 (v2), https://arxiv.org/abs/2409.05598v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MeasurableEigenframe
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2409_05598.Defs
public import Papers.arxiv_2409_05598.MulticlassModel

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Spectral Characterization and Multiclass Overlap Convergence for `arxiv-2409.05598`

Formalization of the remaining derivations in Section 3.6 (`lines 1129–1187`):
- Spectral characterization of spherical minimizers of `H(w) = -w^T A w` as eigenvectors
  associated with the largest eigenvalue of `A` (`line 1151`), together with the measurable
  `canonicalMulticlassEstimator`.
- Idealized rank-1 covariance matrix `(τ / N) w_0 w_0^T`, Cauchy–Schwarz overlap bound,
  and Eq. (47) Frobenius-error stability bound for `1 - m^2`.
- End-to-end stochastic convergence `E[‖A_M(ξ) - ((τ_M/N) w_0 w_0^T + σ^2 I_N)‖_F^2] → 0`,
  `E[m^2] → 1`, and convergence in probability `P[ε ≤ 1 - m^2] → 0` for `K`-valued labels as
  `∑ μ, s_μ^2 → 0` (`lines 1136, 1181, 1185–1187`).

## Source correspondence
- `paper_ver1_submitarXiv_finalver_20250423.tex`: Section 3.6, lines 1129–1187, Eqs. (39)–(47).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_05598

/-! ### Section 1: Idealized rank-1 signal matrix -/

/-- Idealized rank-1 covariance matrix `(τ / N) w_0 w_0^T` from Eq. (42). -/
noncomputable def idealizedMulticlassMatrix (N : ℕ) (w₀ : EuclideanSpace ℝ (Fin N))
    (τ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (τ / N) • Matrix.of fun i j ↦ w₀ i * w₀ j

lemma idealizedMulticlassMatrix_def (N : ℕ) (w₀ : EuclideanSpace ℝ (Fin N)) (τ : ℝ) :
    idealizedMulticlassMatrix N w₀ τ = (τ / N) • Matrix.of fun i j ↦ w₀ i * w₀ j := by rfl

@[simp] lemma idealizedMulticlassMatrix_apply (N : ℕ) (w₀ : EuclideanSpace ℝ (Fin N))
    (τ : ℝ) (i j : Fin N) :
    idealizedMulticlassMatrix N w₀ τ i j = (τ / N) * (w₀ i * w₀ j) := by rfl

/-- The idealized rank-1 signal matrix `(τ / N) w_0 w_0^T` is symmetric. -/
theorem isSymm_idealizedMulticlassMatrix (N : ℕ) (w₀ : EuclideanSpace ℝ (Fin N)) (τ : ℝ) :
    (idealizedMulticlassMatrix N w₀ τ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, idealizedMulticlassMatrix_apply]
  ring

/-! ### Section 2: Largest-eigenvalue characterization and measurable estimator (line 1151) -/

private lemma dotProduct_self_eq_norm_sq {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) :
    w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma inner_toEuclideanLin_eq_dotProduct {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct_comm]

private lemma quadForm_eq_sum_eig_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (w : EuclideanSpace ℝ (Fin N)) :
    w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) =
      ∑ j : Fin N, Matrix.measurableEigenvalues A j *
        ⟪Matrix.measurableEigenvector A j, w⟫_ℝ ^ 2 := by
  let e := Matrix.measurableEigenvector A
  let lam := Matrix.measurableEigenvalues A
  have hw_exp : ∑ j : Fin N, ⟪e j, w⟫_ℝ • e j = w :=
    Matrix.sum_inner_smul_measurableEigenvector hA w
  have hAw : Matrix.toEuclideanLin A w = ∑ j : Fin N, (⟪e j, w⟫_ℝ * lam j) • e j := by
    conv_lhs => rw [← hw_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Matrix.toEuclideanLin_measurableEigenvector hA j, smul_smul]
  rw [← inner_toEuclideanLin_eq_dotProduct, hAw, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, real_inner_comm w (e j)]
  ring

/-- Rayleigh upper bound on quadratic forms of symmetric/Hermitian matrices via the largest
eigenvalue (`Matrix.measurableEigenvalues A ⟨0, hN⟩`). -/
theorem topEigenvalue_max_quadForm {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (w : EuclideanSpace ℝ (Fin N)) :
    w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) ≤ Matrix.measurableEigenvalues A ⟨0, hN⟩ * ‖w‖ ^ 2 := by
  let e := Matrix.measurableEigenvector A
  let lam := Matrix.measurableEigenvalues A
  rw [quadForm_eq_sum_eig_sq hA w]
  have hle : ∑ j : Fin N, lam j * ⟪e j, w⟫_ℝ ^ 2 ≤ ∑ j : Fin N, lam ⟨0, hN⟩ * ⟪e j, w⟫_ℝ ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (Matrix.measurableEigenvalues_antitone A (Fin.mk_le_mk.mpr (Nat.zero_le j))) (sq_nonneg _)
  have hsq : ∑ j : Fin N, ⟪e j, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
    simpa [real_inner_comm] using Matrix.sum_inner_measurableEigenvector_sq hA w
  rw [← Finset.mul_sum, hsq] at hle
  exact hle

/-- Equality holds in `topEigenvalue_max_quadForm` if and only if `w` is an eigenvector for the
largest eigenvalue `Matrix.measurableEigenvalues A ⟨0, hN⟩`. -/
theorem quadForm_eq_topEigenvalue_iff_eigenvector {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (w : EuclideanSpace ℝ (Fin N)) :
    w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = Matrix.measurableEigenvalues A ⟨0, hN⟩ * ‖w‖ ^ 2 ↔
      A *ᵥ w.ofLp = Matrix.measurableEigenvalues A ⟨0, hN⟩ • w.ofLp := by
  let e := Matrix.measurableEigenvector A
  let lam := Matrix.measurableEigenvalues A
  constructor
  · intro heq
    have hsq : ∑ j : Fin N, ⟪e j, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
      simpa [real_inner_comm] using Matrix.sum_inner_measurableEigenvector_sq hA w
    have hsum0 : ∑ j : Fin N, (lam ⟨0, hN⟩ - lam j) * ⟪e j, w⟫_ℝ ^ 2 = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq]
      rw [← quadForm_eq_sum_eig_sq hA w, heq, sub_self]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        (lam ⟨0, hN⟩ - lam j) * ⟪e j, w⟫_ℝ ^ 2 = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr ?_)
        (sq_nonneg (⟪e j, w⟫_ℝ))).mp hsum0
      exact Matrix.measurableEigenvalues_antitone A (Fin.mk_le_mk.mpr (Nat.zero_le j))
    have hlameq (j : Fin N) : ⟪e j, w⟫_ℝ * lam j = ⟪e j, w⟫_ℝ * lam ⟨0, hN⟩ := by
      rcases mul_eq_zero.mp (hterm j (Finset.mem_univ j)) with hdiff | hcsq
      · rw [sub_eq_zero.mp hdiff]
      · rw [sq_eq_zero_iff.mp hcsq, zero_mul, zero_mul]
    have hw_exp : ∑ j : Fin N, ⟪e j, w⟫_ℝ • e j = w :=
      Matrix.sum_inner_smul_measurableEigenvector hA w
    have hlin : Matrix.toEuclideanLin A w = lam ⟨0, hN⟩ • w := by
      calc Matrix.toEuclideanLin A w
          = Matrix.toEuclideanLin A (∑ j : Fin N, ⟪e j, w⟫_ℝ • e j) := by rw [hw_exp]
        _ = ∑ j : Fin N, (⟪e j, w⟫_ℝ * lam j) • e j := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, Matrix.toEuclideanLin_measurableEigenvector hA j, smul_smul]
        _ = ∑ j : Fin N, (⟪e j, w⟫_ℝ * lam ⟨0, hN⟩) • e j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hlameq j]
        _ = lam ⟨0, hN⟩ • ∑ j : Fin N, ⟪e j, w⟫_ℝ • e j := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_smul, mul_comm]
        _ = lam ⟨0, hN⟩ • w := by rw [hw_exp]
    have hof := congrArg WithLp.ofLp hlin
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hof
  · intro heig
    rw [heig, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq]

/-- Existence of a sphere-normalized (`‖w‖^2 = N`) eigenvector achieving the largest eigenvalue
`Matrix.measurableEigenvalues A ⟨0, hN⟩`. -/
theorem exists_topEigenvector_on_sphere {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    ∃ w : EuclideanSpace ℝ (Fin N), ‖w‖ ^ 2 = (N : ℝ) ∧
      A *ᵥ w.ofLp = Matrix.measurableEigenvalues A ⟨0, hN⟩ • w.ofLp ∧
      w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = (N : ℝ) * Matrix.measurableEigenvalues A ⟨0, hN⟩ := by
  let u₀ := Matrix.measurableEigenvector A ⟨0, hN⟩
  refine ⟨Real.sqrt N • u₀, ?_, ?_, ?_⟩
  · have hu₀ : ‖u₀‖ = 1 := (Matrix.orthonormal_measurableEigenvector hA).1 ⟨0, hN⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu₀, mul_one,
      Real.sq_sqrt (Nat.cast_nonneg N)]
  · change A *ᵥ (Real.sqrt N • u₀.ofLp) =
      Matrix.measurableEigenvalues A ⟨0, hN⟩ • (Real.sqrt N • u₀.ofLp)
    rw [Matrix.mulVec_smul, Matrix.mulVec_measurableEigenvector hA ⟨0, hN⟩, smul_comm]
  · have hq := (quadForm_eq_topEigenvalue_iff_eigenvector hN hA (Real.sqrt N • u₀)).mpr (by
      change A *ᵥ (Real.sqrt N • u₀.ofLp) =
        Matrix.measurableEigenvalues A ⟨0, hN⟩ • (Real.sqrt N • u₀.ofLp)
      rw [Matrix.mulVec_smul, Matrix.mulVec_measurableEigenvector hA ⟨0, hN⟩, smul_comm])
    have hu₀ : ‖u₀‖ = 1 := (Matrix.orthonormal_measurableEigenvector hA).1 ⟨0, hN⟩
    have hn : ‖Real.sqrt N • u₀‖ ^ 2 = (N : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu₀, mul_one,
        Real.sq_sqrt (Nat.cast_nonneg N)]
    rw [hq, hn, mul_comm]

/-- A sphere-normalized vector minimizes `-w^T A w` iff it is a leading eigenvector of `A`. -/
theorem sphereMin_negQuadForm_iff_topEigenvector {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {w : EuclideanSpace ℝ (Fin N)} (hw : ‖w‖ ^ 2 = (N : ℝ)) :
    (∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ ^ 2 = (N : ℝ) →
        -(w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) ≤ -(u.ofLp ⬝ᵥ (A *ᵥ u.ofLp))) ↔
      A *ᵥ w.ofLp = Matrix.measurableEigenvalues A ⟨0, hN⟩ • w.ofLp := by
  let lam₀ := Matrix.measurableEigenvalues A ⟨0, hN⟩
  constructor
  · intro hmin
    rcases exists_topEigenvector_on_sphere hN hA with ⟨wstar, hwstar, _, hqstar⟩
    have hle_max : w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) ≤ lam₀ * ‖w‖ ^ 2 :=
      topEigenvalue_max_quadForm hN hA w
    have hge_max : lam₀ * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) := by
      have h := hmin wstar hwstar
      rw [hqstar] at h
      rw [hw]
      linarith
    exact (quadForm_eq_topEigenvalue_iff_eigenvector hN hA w).mp (le_antisymm hle_max hge_max)
  · intro heig u hu
    have hqw : w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = lam₀ * (N : ℝ) := by
      rw [(quadForm_eq_topEigenvalue_iff_eigenvector hN hA w).mpr heig, hw]
    have hqu : u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) ≤ lam₀ * (N : ℝ) := by
      simpa [hu] using topEigenvalue_max_quadForm hN hA u
    linarith

/-- Line 1151 characterization: a sphere-normalized vector `w` minimizes the multiclass variance
loss `H(w) = -w^T A w` iff `w` is an eigenvector of `A` with eigenvalue
`Matrix.measurableEigenvalues A ⟨0, hN⟩`. -/
theorem sphericalMin_multiclassLoss_iff_topEigenvector {N M : ℕ} (hN : 0 < N)
    (s : Fin M → ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    {w : EuclideanSpace ℝ (Fin N)} (hw : ‖w‖ ^ 2 = (N : ℝ)) :
    (∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ ^ 2 = (N : ℝ) →
        multiclassLoss s x w ≤ multiclassLoss s x u) ↔
      weightedSampleCovMatrix s x *ᵥ w.ofLp =
        Matrix.measurableEigenvalues (weightedSampleCovMatrix s x) ⟨0, hN⟩ • w.ofLp := by
  simp_rw [multiclassLoss_eq_neg_quadForm]
  exact sphereMin_negQuadForm_iff_topEigenvector hN
    (WeightedCovariance.isHermitian_weightedCovariance s x) hw

/-- Basis-free version of the line 1151 characterization: `w` (`‖w‖^2 = N`) minimizes
`multiclassLoss s x` on the sphere iff `w` is an eigenvector of `A` whose eigenvalue `μ` dominates
all eigenvalues of nonzero eigenvectors of `A`. -/
theorem sphericalMin_multiclassLoss_iff_exists_max_eig {N M : ℕ} (hN : 0 < N)
    (s : Fin M → ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    {w : EuclideanSpace ℝ (Fin N)} (hw : ‖w‖ ^ 2 = (N : ℝ)) :
    (∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ ^ 2 = (N : ℝ) →
        multiclassLoss s x w ≤ multiclassLoss s x u) ↔
      ∃ μ : ℝ, weightedSampleCovMatrix s x *ᵥ w.ofLp = μ • w.ofLp ∧
        ∀ (ν : ℝ) (v : EuclideanSpace ℝ (Fin N)),
          v ≠ 0 → weightedSampleCovMatrix s x *ᵥ v.ofLp = ν • v.ofLp → ν ≤ μ := by
  set A := weightedSampleCovMatrix s x
  have hA : A.IsHermitian := WeightedCovariance.isHermitian_weightedCovariance s x
  set lam₀ := Matrix.measurableEigenvalues A ⟨0, hN⟩
  rw [sphericalMin_multiclassLoss_iff_topEigenvector hN s x hw]
  constructor
  · intro heig
    refine ⟨lam₀, heig, fun ν v hv hveig ↦ ?_⟩
    have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hq_upper := topEigenvalue_max_quadForm hN hA v
    have hq_eq : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = ν * ‖v‖ ^ 2 := by
      rw [hveig, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq v]
    rw [hq_eq] at hq_upper
    exact le_of_mul_le_mul_right hq_upper hnorm_pos
  · rintro ⟨μ, hweig, hmax⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hμ_le : μ ≤ lam₀ := by
      have hq_upper := topEigenvalue_max_quadForm hN hA w
      rw [hweig, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq w] at hq_upper
      exact le_of_mul_le_mul_right hq_upper (by linarith)
    have he₀ : Matrix.measurableEigenvector A ⟨0, hN⟩ ≠ 0 := by
      intro h0
      have hn : ‖Matrix.measurableEigenvector A ⟨0, hN⟩‖ = 1 :=
        (Matrix.orthonormal_measurableEigenvector hA).1 ⟨0, hN⟩
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hlam_le : lam₀ ≤ μ :=
      hmax lam₀ (Matrix.measurableEigenvector A ⟨0, hN⟩) he₀
        (Matrix.mulVec_measurableEigenvector hA ⟨0, hN⟩)
    rw [le_antisymm hμ_le hlam_le] at hweig
    exact hweig

/-- Canonical measurable spherical minimizer of `multiclassLoss s x`: `√N` times the top
measurable eigenvector of `weightedSampleCovMatrix s x` from `MeasurableEigenframe`. -/
noncomputable def canonicalMulticlassEstimator {N M : ℕ} (hN : 0 < N) (s : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Real.sqrt N • Matrix.measurableEigenvector (weightedSampleCovMatrix s x) ⟨0, hN⟩

lemma canonicalMulticlassEstimator_def {N M : ℕ} (hN : 0 < N) (s : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    canonicalMulticlassEstimator hN s x =
      Real.sqrt N • Matrix.measurableEigenvector (weightedSampleCovMatrix s x) ⟨0, hN⟩ := by
  rfl

/-- Sphere normalization `‖w_hat‖^2 = N` for `canonicalMulticlassEstimator`. -/
theorem norm_sq_canonicalMulticlassEstimator {N M : ℕ} (hN : 0 < N) (s : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    ‖canonicalMulticlassEstimator hN s x‖ ^ 2 = (N : ℝ) := by
  rw [canonicalMulticlassEstimator_def]
  have hn : ‖Matrix.measurableEigenvector (weightedSampleCovMatrix s x) ⟨0, hN⟩‖ = 1 :=
    (Matrix.orthonormal_measurableEigenvector
      (WeightedCovariance.isHermitian_weightedCovariance s x)).1 ⟨0, hN⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hn, mul_one,
    Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Optimality of `canonicalMulticlassEstimator`: it achieves the global minimum of
`multiclassLoss s x` over the sphere `{w : ‖w‖^2 = N}`. -/
theorem canonicalMulticlassEstimator_minimizes {N M : ℕ} (hN : 0 < N) (s : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N))
    (hu : ‖u‖ ^ 2 = (N : ℝ)) :
    multiclassLoss s x (canonicalMulticlassEstimator hN s x) ≤ multiclassLoss s x u := by
  refine (sphericalMin_multiclassLoss_iff_topEigenvector hN s x
    (norm_sq_canonicalMulticlassEstimator hN s x)).mpr ?_ u hu
  change weightedSampleCovMatrix s x *ᵥ
      (Real.sqrt N • (Matrix.measurableEigenvector (weightedSampleCovMatrix s x) ⟨0, hN⟩).ofLp) =
    Matrix.measurableEigenvalues (weightedSampleCovMatrix s x) ⟨0, hN⟩ •
      (Real.sqrt N • (Matrix.measurableEigenvector (weightedSampleCovMatrix s x) ⟨0, hN⟩).ofLp)
  rw [Matrix.mulVec_smul, Matrix.mulVec_measurableEigenvector
    (WeightedCovariance.isHermitian_weightedCovariance s x) ⟨0, hN⟩, smul_comm]

/-- Measurability of `canonicalMulticlassEstimator` as a function of the sample array `x`. -/
theorem measurable_canonicalMulticlassEstimator {N M : ℕ} (hN : 0 < N) (s : Fin M → ℝ) :
    Measurable (canonicalMulticlassEstimator hN s :
      (Fin M → EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N)) := by
  have hcov : Measurable (weightedSampleCovMatrix s :
      (Fin M → EuclideanSpace ℝ (Fin N)) → Matrix (Fin N) (Fin N) ℝ) := by
    rw [Matrix.measurable_iff]
    intro i j
    have hentry : (fun x : Fin M → EuclideanSpace ℝ (Fin N) ↦
        weightedSampleCovMatrix s x i j) =
        fun x ↦ ∑ μ : Fin M, s μ * ((x μ i - ∑ ν : Fin M, s ν * x ν i) *
          (x μ j - ∑ ν : Fin M, s ν * x ν j)) := by
      ext x
      simp only [weightedSampleCovMatrix_apply, weightedMean_def, smul_eq_mul]
    rw [hentry]
    exact (by fun_prop : Continuous fun x : Fin M → EuclideanSpace ℝ (Fin N) ↦
      ∑ μ : Fin M, s μ * ((x μ i - ∑ ν : Fin M, s ν * x ν i) *
        (x μ j - ∑ ν : Fin M, s ν * x ν j))).measurable
  exact (Matrix.measurable_measurableEigenvector ⟨0, hN⟩ |>.comp hcov).const_smul (Real.sqrt N)

/-! ### Section 3: Eq. (47) quadratic form, overlap stability, and Frobenius bounds -/

/-- Exact quadratic form of the idealized rank-1 matrix `(τ / N) w_0 w_0^T`:
`w^T M_0 w = τ N m^2` where `m = featureOverlap w w_0`. -/
theorem idealizedMulticlassMatrix_quadForm {N : ℕ} (hN : 0 < N)
    (w₀ w : EuclideanSpace ℝ (Fin N)) (τ : ℝ) :
    w.ofLp ⬝ᵥ (idealizedMulticlassMatrix N w₀ τ *ᵥ w.ofLp) =
      τ * (N : ℝ) * featureOverlap w w₀ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdot : w.ofLp ⬝ᵥ (idealizedMulticlassMatrix N w₀ τ *ᵥ w.ofLp) =
      (τ / N) * ⟪w, w₀⟫_ℝ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, idealizedMulticlassMatrix_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    calc ∑ i : Fin N, w i * ∑ j : Fin N, (τ / N * (w₀ i * w₀ j)) * w j
        = ∑ i : Fin N, ∑ j : Fin N, (τ / N) * ((w₀ i * w i) * (w₀ j * w j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = τ / N * (∑ x : Fin N, w₀ x * w x) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
  rw [hdot, featureOverlap_def]
  field_simp [hN0]

/-- `w_0` is an eigenvector of `(τ / N) w_0 w_0^T` with eigenvalue `τ` when `‖w_0‖^2 = N`. -/
theorem idealizedMulticlassMatrix_mulVec_true {N : ℕ} (hN : 0 < N)
    {w₀ : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ)) (τ : ℝ) :
    idealizedMulticlassMatrix N w₀ τ *ᵥ w₀.ofLp = τ • w₀.ofLp := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hnorm : ∑ j : Fin N, w₀ j * w₀ j = (N : ℝ) := by
    simpa only [← sq, EuclideanSpace.real_norm_sq_eq] using hw₀
  ext i
  simp only [Matrix.mulVec, dotProduct, idealizedMulticlassMatrix_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ j : Fin N, τ / N * (w₀ i * w₀ j) * w₀ j
      = (τ / N * w₀ i) * ∑ j : Fin N, w₀ j * w₀ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (τ / N * w₀ i) * N := by rw [hnorm]
    _ = τ * w₀ i := by field_simp [hN0]

/-- Cauchy–Schwarz bound `m^2 ≤ 1` for vectors normalized by `‖w‖^2 = ‖w_0‖^2 = N > 0`. -/
theorem featureOverlap_sq_le_one {N : ℕ} (hN : 0 < N) {w w₀ : EuclideanSpace ℝ (Fin N)}
    (hw : ‖w‖ ^ 2 = (N : ℝ)) (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ)) :
    featureOverlap w w₀ ^ 2 ≤ 1 := by
  have hcs : |⟪w, w₀⟫_ℝ| ≤ ‖w‖ * ‖w₀‖ := abs_real_inner_le_norm w w₀
  have hsq : ⟪w, w₀⟫_ℝ ^ 2 ≤ (N : ℝ) ^ 2 := by
    calc ⟪w, w₀⟫_ℝ ^ 2 = |⟪w, w₀⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖w‖ * ‖w₀‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖w‖ ^ 2 * ‖w₀‖ ^ 2 := by ring
      _ = (N : ℝ) ^ 2 := by rw [hw, hw₀]; ring
  rw [featureOverlap_def, div_pow, div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr hN))]
  exact hsq

/-- Equality characterization `(featureOverlap w w_0)^2 = 1 ↔ w = ±w_0` on `{‖w‖^2 = N}`. -/
theorem featureOverlap_sq_eq_one_iff {N : ℕ} (hN : 0 < N) {w w₀ : EuclideanSpace ℝ (Fin N)}
    (hw : ‖w‖ ^ 2 = (N : ℝ)) (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ)) :
    featureOverlap w w₀ ^ 2 = 1 ↔ w = w₀ ∨ w = -w₀ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hprod : ‖w - w₀‖ ^ 2 * ‖w + w₀‖ ^ 2 = 4 * ((N : ℝ) ^ 2 - ⟪w, w₀⟫_ℝ ^ 2) := by
    rw [norm_sub_sq_real, norm_add_sq_real, hw, hw₀]
    ring
  rw [featureOverlap_def, div_pow, div_eq_one_iff_eq (sq_pos_of_pos hNpos).ne', ← sub_eq_zero,
    show ⟪w, w₀⟫_ℝ ^ 2 - (N : ℝ) ^ 2 = 0 ↔ 4 * ((N : ℝ) ^ 2 - ⟪w, w₀⟫_ℝ ^ 2) = 0 from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ← hprod, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero,
    sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Characterization of exact maximizers of `w^T ((τ / N) w_0 w_0^T) w` on `{‖w‖^2 = N}`:
for `τ > 0`, `w^T M_0 w ≤ τ N`, with equality iff `m^2 = 1` (equivalently `w = ±w_0`). -/
theorem idealizedMulticlassMatrix_maximizers {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    {w₀ w : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ)) (hw : ‖w‖ ^ 2 = (N : ℝ)) :
    w.ofLp ⬝ᵥ (idealizedMulticlassMatrix N w₀ τ *ᵥ w.ofLp) ≤ τ * (N : ℝ) ∧
      (w.ofLp ⬝ᵥ (idealizedMulticlassMatrix N w₀ τ *ᵥ w.ofLp) = τ * (N : ℝ) ↔
        featureOverlap w w₀ ^ 2 = 1) ∧
      (w.ofLp ⬝ᵥ (idealizedMulticlassMatrix N w₀ τ *ᵥ w.ofLp) = τ * (N : ℝ) ↔
        w = w₀ ∨ w = -w₀) := by
  have hτN : 0 < τ * (N : ℝ) := mul_pos hτ (Nat.cast_pos.mpr hN)
  rw [idealizedMulticlassMatrix_quadForm hN w₀ w τ]
  refine ⟨?_, ?_, ?_⟩
  · simpa [mul_one] using mul_le_mul_of_nonneg_left (featureOverlap_sq_le_one hN hw hw₀) hτN.le
  · constructor
    · intro heq; exact mul_left_cancel₀ hτN.ne' (by simpa [mul_one] using heq)
    · intro hm; rw [hm, mul_one]
  · rw [← featureOverlap_sq_eq_one_iff hN hw hw₀]
    constructor
    · intro heq; exact mul_left_cancel₀ hτN.ne' (by simpa [mul_one] using heq)
    · intro hm; rw [hm, mul_one]

/-- Cauchy–Schwarz Frobenius upper bound on matrix quadratic forms:
`|w^T B w| ≤ √(∑ i j, B_{ij}^2) * ‖w‖^2`. -/
theorem quadForm_frobenius_error_le {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    |w.ofLp ⬝ᵥ (B *ᵥ w.ofLp)| ≤
      Real.sqrt (∑ i : Fin N, ∑ j : Fin N, B i j ^ 2) * ‖w‖ ^ 2 := by
  have hnorm : ∑ i : Fin N, w i ^ 2 = ‖w‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq w).symm
  have hcs1 : (w.ofLp ⬝ᵥ (B *ᵥ w.ofLp)) ^ 2 ≤
      (∑ i : Fin N, w i ^ 2) * ∑ i : Fin N, (B *ᵥ w.ofLp) i ^ 2 := by
    simpa only [dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w.ofLp (B *ᵥ w.ofLp)
  have hcs2 (i : Fin N) : (B *ᵥ w.ofLp) i ^ 2 ≤
      (∑ j : Fin N, B i j ^ 2) * ∑ j : Fin N, w j ^ 2 := by
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) w.ofLp
  have hsum2 : ∑ i : Fin N, (B *ᵥ w.ofLp) i ^ 2 ≤
      (∑ i : Fin N, ∑ j : Fin N, B i j ^ 2) * ‖w‖ ^ 2 := by
    rw [Finset.sum_mul, ← hnorm]
    exact Finset.sum_le_sum fun i _ ↦ hcs2 i
  have hF0 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, B i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqF : Real.sqrt (∑ i : Fin N, ∑ j : Fin N, B i j ^ 2) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, B i j ^ 2 := Real.sq_sqrt hF0
  have hsq : (w.ofLp ⬝ᵥ (B *ᵥ w.ofLp)) ^ 2 ≤
      (Real.sqrt (∑ i : Fin N, ∑ j : Fin N, B i j ^ 2) * ‖w‖ ^ 2) ^ 2 := by
    rw [mul_pow, hsqF]
    calc (w.ofLp ⬝ᵥ (B *ᵥ w.ofLp)) ^ 2
        ≤ ‖w‖ ^ 2 * ∑ i : Fin N, (B *ᵥ w.ofLp) i ^ 2 := by rwa [hnorm] at hcs1
      _ ≤ ‖w‖ ^ 2 * ((∑ i : Fin N, ∑ j : Fin N, B i j ^ 2) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
      _ = (∑ i : Fin N, ∑ j : Fin N, B i j ^ 2) * (‖w‖ ^ 2) ^ 2 := by ring
  exact le_of_sq_le_sq (by simpa [sq_abs] using hsq) (by positivity)

/-- Deterministic Eq. (47) overlap stability bound: if `w` (`‖w‖^2 = N`) achieves at least the
quadratic form of `w_0` under `A`, then
`1 - m^2 ≤ 2 √(∑ i j, (A_{ij} - (M_0 + c I)_{ij})^2) / τ` where `M_0 = (τ / N) w_0 w_0^T`. -/
theorem overlap_stability_of_matrix_close {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    {w₀ w : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ)) (hw : ‖w‖ ^ 2 = (N : ℝ))
    (A : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (hbest : w₀.ofLp ⬝ᵥ (A *ᵥ w₀.ofLp) ≤ w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) :
    1 - featureOverlap w w₀ ^ 2 ≤
      2 * Real.sqrt (∑ i : Fin N, ∑ j : Fin N,
        (A i j - (idealizedMulticlassMatrix N w₀ τ +
          c • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) ^ 2) / τ := by
  let M₀ := idealizedMulticlassMatrix N w₀ τ + c • (1 : Matrix (Fin N) (Fin N) ℝ)
  let E := A - M₀
  let δ := Real.sqrt (∑ i : Fin N, ∑ j : Fin N, E i j ^ 2)
  have hdiag (u : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ ^ 2 = (N : ℝ)) :
      u.ofLp ⬝ᵥ ((c • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ u.ofLp) = c * (N : ℝ) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_self_eq_norm_sq u, hu]
  have hM₀ (u : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ ^ 2 = (N : ℝ)) :
      u.ofLp ⬝ᵥ (M₀ *ᵥ u.ofLp) = τ * (N : ℝ) * featureOverlap u w₀ ^ 2 + c * (N : ℝ) := by
    simp only [M₀, Matrix.add_mulVec, dotProduct_add]
    rw [idealizedMulticlassMatrix_quadForm hN w₀ u τ, hdiag u hu]
  have hm₀ : featureOverlap w₀ w₀ ^ 2 = 1 := by
    rw [featureOverlap_def, real_inner_self_eq_norm_sq, hw₀, div_self (Nat.cast_ne_zero.mpr hN.ne'),
      one_pow]
  have hsplit (u : EuclideanSpace ℝ (Fin N)) :
      u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (M₀ *ᵥ u.ofLp) + u.ofLp ⬝ᵥ (E *ᵥ u.ofLp) := by
    have hA : A = M₀ + E := by simp [E]
    conv_lhs => rw [hA, Matrix.add_mulVec, dotProduct_add]
  have hEw : |w.ofLp ⬝ᵥ (E *ᵥ w.ofLp)| ≤ δ * (N : ℝ) := by
    simpa [hw] using quadForm_frobenius_error_le E w
  have hEw₀ : |w₀.ofLp ⬝ᵥ (E *ᵥ w₀.ofLp)| ≤ δ * (N : ℝ) := by
    simpa [hw₀] using quadForm_frobenius_error_le E w₀
  have hlow := neg_le_of_abs_le hEw₀
  have hhigh := le_of_abs_le hEw
  have hdiff_le : τ * (N : ℝ) * (1 - featureOverlap w w₀ ^ 2) ≤ 2 * δ * (N : ℝ) := by
    have h1 := hM₀ w hw
    have h2 := hM₀ w₀ hw₀
    rw [hm₀, mul_one] at h2
    linarith [hsplit w, hsplit w₀]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [le_div_iff₀ hτ]
  have hmul : (1 - featureOverlap w w₀ ^ 2) * τ * (N : ℝ) ≤ (2 * δ) * (N : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hmul hNpos

/-- Deterministic Eq. (47) overlap stability specialized to the multiclass covariance decomposition
`A = (τ/N) w_0 w_0^T + \hat{Σ} + R`: any normalized `w` achieving at most the loss of `w_0`
satisfies `1 - m^2 ≤ 2 ‖(\hat{Σ} - σ^2 I_N) + R‖_F / τ`. -/
theorem overlap_stability_weightedSampleCovMatrix {N M : ℕ} (hN : 0 < N)
    {s : Fin M → ℝ} (hs : ∑ μ : Fin M, s μ = 1) (σ : ℝ)
    {w₀ w : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ)) (hw : ‖w‖ ^ 2 = (N : ℝ))
    (t : Fin M → ℝ) (hτ : 0 < weightedLabelVar s t)
    (ξ : Fin M → EuclideanSpace ℝ (Fin N))
    (hmin : multiclassLoss s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) w ≤
      multiclassLoss s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) w₀) :
    1 - featureOverlap w w₀ ^ 2 ≤
      2 * Real.sqrt (∑ i : Fin N, ∑ j : Fin N,
        ((weightedNoiseCovMatrix s ξ - σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j +
          weightedCrossCovMatrix N s w₀ t ξ i j) ^ 2) / weightedLabelVar s t := by
  let x : Fin M → EuclideanSpace ℝ (Fin N) := fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)
  have hbest : w₀.ofLp ⬝ᵥ (weightedSampleCovMatrix s x *ᵥ w₀.ofLp) ≤
      w.ofLp ⬝ᵥ (weightedSampleCovMatrix s x *ᵥ w.ofLp) := by
    have hm := hmin
    simp_rw [multiclassLoss_eq_neg_quadForm] at hm
    linarith
  have hstab := overlap_stability_of_matrix_close hN hτ hw₀ hw
    (weightedSampleCovMatrix s x) (σ ^ 2) hbest
  have hdecomp := weightedSampleCovMatrix_decomp hs w₀ t ξ
  refine hstab.trans_eq ?_
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : weightedSampleCovMatrix s x i j -
      (idealizedMulticlassMatrix N w₀ (weightedLabelVar s t) +
        σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j =
      (weightedNoiseCovMatrix s ξ - σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j +
        weightedCrossCovMatrix N s w₀ t ξ i j := by
    have he := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) hdecomp
    simp only [Matrix.add_apply, Matrix.sub_apply] at he ⊢
    change weightedSampleCovMatrix s x i j =
      idealizedMulticlassMatrix N w₀ (weightedLabelVar s t) i j +
        weightedNoiseCovMatrix s ξ i j + weightedCrossCovMatrix N s w₀ t ξ i j at he
    linarith
  rw [hij]

/-- Deterministic sequence consequence: if the Frobenius error around
`idealizedMulticlassMatrix N w_0 τ + c_M • I_N` vanishes as `M → ∞`, then `m_M^2 → 1`. -/
theorem tendsto_overlap_sq_of_frob_tendsto_zero {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    {w₀ : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (hw : ∀ M, ‖w M‖ ^ 2 = (N : ℝ))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (c : ℕ → ℝ)
    (hbest : ∀ M, w₀.ofLp ⬝ᵥ (A M *ᵥ w₀.ofLp) ≤ (w M).ofLp ⬝ᵥ (A M *ᵥ (w M).ofLp))
    (hfrob : Tendsto (fun M ↦ ∑ i : Fin N, ∑ j : Fin N,
        (A M i j - (idealizedMulticlassMatrix N w₀ τ +
          c M • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun M ↦ featureOverlap (w M) w₀ ^ 2) atTop (𝓝 1) := by
  have hzero : Tendsto (fun M ↦ 1 - featureOverlap (w M) w₀ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((hfrob.sqrt).const_mul 2).div_const τ)
      (Filter.Eventually.of_forall fun M ↦
        sub_nonneg.mpr (featureOverlap_sq_le_one hN (hw M) hw₀))
      (Filter.Eventually.of_forall fun M ↦
        overlap_stability_of_matrix_close hN hτ hw₀ (hw M) (A M) (c M) (hbest M))
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

/-! ### Section 4: End-to-end stochastic convergence (`E[m^2] → 1`, convergence in probability) -/

private lemma tendsto_finsetSum_zero {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons a s _ ih =>
    simpa [Finset.sum_cons] using
      (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Integrability of the squared Frobenius discrepancy
`‖A(ξ) - ((τ/N) w_0 w_0^T + σ^2 I_N)‖_F^2` under `ξ_μ ~ N(0, σ^2 I_N)`. -/
lemma integrable_frobSq_weightedSampleCovMatrix_sub {N M : ℕ} {s : Fin M → ℝ}
    (hs : ∑ μ : Fin M, s μ = 1) (σ : ℝ) (w₀ : EuclideanSpace ℝ (Fin N)) (t : Fin M → ℝ) :
    Integrable (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
        ∑ i : Fin N, ∑ j : Fin N,
          (weightedSampleCovMatrix s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) i j -
            (idealizedMulticlassMatrix N w₀ (weightedLabelVar s t) +
              σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) ^ 2)
      (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) := by
  have hsub (ξ : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
      weightedSampleCovMatrix s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) i j -
        (idealizedMulticlassMatrix N w₀ (weightedLabelVar s t) +
          σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j =
        (weightedNoiseCovMatrix s ξ i j - if i = j then σ ^ 2 else 0) +
          weightedCrossCovMatrix N s w₀ t ξ i j := by
    have he := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j)
      (weightedSampleCovMatrix_decomp hs w₀ t ξ)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      mul_ite, mul_one, mul_zero] at he ⊢
    change weightedSampleCovMatrix s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) i j =
      idealizedMulticlassMatrix N w₀ (weightedLabelVar s t) i j +
        weightedNoiseCovMatrix s ξ i j + weightedCrossCovMatrix N s w₀ t ξ i j at he
    linarith
  simp_rw [hsub]
  refine MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hcont : Continuous (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
      ((weightedNoiseCovMatrix s ξ i j - if i = j then σ ^ 2 else 0) +
        weightedCrossCovMatrix N s w₀ t ξ i j) ^ 2) := by
    simp only [weightedNoiseCovMatrix_apply, weightedCrossCovMatrix_apply, weightedMean_def,
      smul_eq_mul]
    fun_prop
  refine Integrable.mono'
    (((integrable_sq_weightedNoiseCovMatrix_sub s σ i j).add
      (integrable_sq_weightedCrossCovMatrix s w₀ t σ i j)).const_mul 2)
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ((weightedNoiseCovMatrix s ξ i j - if i = j then σ ^ 2 else 0) +
      weightedCrossCovMatrix N s w₀ t ξ i j) ^ 2 ≤
    2 * ((weightedNoiseCovMatrix s ξ i j - if i = j then σ ^ 2 else 0) ^ 2 +
      weightedCrossCovMatrix N s w₀ t ξ i j ^ 2)
  nlinarith [sq_nonneg ((weightedNoiseCovMatrix s ξ i j - if i = j then σ ^ 2 else 0) -
    weightedCrossCovMatrix N s w₀ t ξ i j)]

/-- Expected squared Frobenius deviation
`E[‖A_M(ξ) - ((τ_M/N) w_0 w_0^T + σ^2 I_N)‖_F^2] → 0` when `0 < N`, `0 ≤ s_μ`, `∑ s_μ = 1`,
`|t_μ| ≤ B`, and `∑ s_μ^2 → 0` (`lines 1136, 1181, 1185–1187`). -/
theorem tendsto_frobenius_mse_weightedSampleCovMatrix {N : ℕ} (hN : 0 < N) (σ B : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) (s t : (M : ℕ) → Fin M → ℝ)
    (hnonneg : ∀ M, 1 ≤ M → ∀ μ : Fin M, 0 ≤ s M μ)
    (hsum : ∀ M, 1 ≤ M → ∑ μ : Fin M, s M μ = 1)
    (ht : ∀ M, 1 ≤ M → ∀ μ : Fin M, |t M μ| ≤ B)
    (htend : Tendsto (fun M ↦ ∑ μ : Fin M, s M μ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun M ↦ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
        ∑ i : Fin N, ∑ j : Fin N,
          (weightedSampleCovMatrix (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) i j -
            (idealizedMulticlassMatrix N w₀ (weightedLabelVar (s M) (t M)) +
              σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) ^ 2
          ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
      atTop (𝓝 0) := by
  let g (M : ℕ) (i j : Fin N) (ξ : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
    2 * ((weightedNoiseCovMatrix (s M) ξ i j - if i = j then σ ^ 2 else 0) ^ 2 +
      weightedCrossCovMatrix N (s M) w₀ (t M) ξ i j ^ 2)
  have hint_g (M : ℕ) (i j : Fin N) : Integrable (g M i j)
      (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) :=
    ((integrable_sq_weightedNoiseCovMatrix_sub (s M) σ i j).add
      (integrable_sq_weightedCrossCovMatrix (s M) w₀ (t M) σ i j)).const_mul 2
  have hg_tend (i j : Fin N) : Tendsto (fun M ↦ ∫ ξ, g M i j ξ
      ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M ↦ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
        (weightedNoiseCovMatrix (s M) ξ i j - if i = j then σ ^ 2 else 0) ^ 2
          ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ)) atTop (𝓝 0) := by
      by_cases hij : i = j
      · subst hij
        simpa only [ite_true] using
          tendsto_mse_diag_weightedNoiseCovMatrix_of_sum_sq_tendsto_zero N σ i s hnonneg hsum htend
      · simpa only [hij, ite_false, sub_zero] using
          tendsto_mse_offDiag_weightedNoiseCovMatrix_of_sum_sq_tendsto_zero N σ hij s
            (fun M μ ↦ by
              by_cases hM : 1 ≤ M
              · exact hnonneg M hM μ
              · have hM0 : M = 0 := by omega
                subst hM0
                exact Fin.elim0 μ)
            htend
    have h2 := tendsto_mse_weightedCrossCovMatrix_of_sum_sq_tendsto_zero hN σ B w₀ i j s t
      hnonneg hsum ht htend
    have hadd : ∀ M, (∫ ξ, g M i j ξ ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ)) =
        2 * ((∫ ξ, (weightedNoiseCovMatrix (s M) ξ i j - if i = j then σ ^ 2 else 0) ^ 2
          ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ)) +
          ∫ ξ, weightedCrossCovMatrix N (s M) w₀ (t M) ξ i j ^ 2
            ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ)) := by
      intro M
      dsimp only [g]
      rw [integral_const_mul, integral_add (integrable_sq_weightedNoiseCovMatrix_sub (s M) σ i j)
        (integrable_sq_weightedCrossCovMatrix (s M) w₀ (t M) σ i j)]
    simp_rw [hadd]
    simpa using (h1.add h2).const_mul 2
  have hsum_g : Tendsto (fun M ↦ ∑ i : Fin N, ∑ j : Fin N, ∫ ξ, g M i j ξ
      ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ)) atTop (𝓝 0) :=
    tendsto_finsetSum_zero Finset.univ fun i _ ↦
      tendsto_finsetSum_zero Finset.univ fun j _ ↦ hg_tend i j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_g
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_g M _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_g M i j]
  refine integral_mono
    (integrable_frobSq_weightedSampleCovMatrix_sub (hsum M hM) σ w₀ (t M))
    (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_g M i j)
    fun ξ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have he := congrArg (fun M₀ : Matrix (Fin N) (Fin N) ℝ ↦ M₀ i j)
    (weightedSampleCovMatrix_decomp (hsum M hM) w₀ (t M) ξ)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero] at he ⊢
  change weightedSampleCovMatrix (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) i j =
    idealizedMulticlassMatrix N w₀ (weightedLabelVar (s M) (t M)) i j +
      weightedNoiseCovMatrix (s M) ξ i j + weightedCrossCovMatrix N (s M) w₀ (t M) ξ i j at he
  dsimp only [g]
  have hdiff : weightedSampleCovMatrix (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) i j -
      (idealizedMulticlassMatrix N w₀ (weightedLabelVar (s M) (t M)) i j +
        if i = j then σ ^ 2 else 0) =
      (weightedNoiseCovMatrix (s M) ξ i j - if i = j then σ ^ 2 else 0) +
        weightedCrossCovMatrix N (s M) w₀ (t M) ξ i j := by linarith
  rw [hdiff]
  nlinarith [sq_nonneg ((weightedNoiseCovMatrix (s M) ξ i j - if i = j then σ ^ 2 else 0) -
    weightedCrossCovMatrix N (s M) w₀ (t M) ξ i j)]

private lemma overlap_sq_integrable_and_bound {N M : ℕ} (hN : 0 < N)
    {s : Fin M → ℝ} (hs : ∑ μ : Fin M, s μ = 1) (σ : ℝ)
    {w₀ : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ))
    (t : Fin M → ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ weightedLabelVar s t)
    (w_hat : (Fin M → EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N))
    (hmeas : AEStronglyMeasurable w_hat (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
    (hnorm : ∀ ξ, ‖w_hat ξ‖ ^ 2 = (N : ℝ))
    (hmin : ∀ ξ, multiclassLoss s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) (w_hat ξ) ≤
      multiclassLoss s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) w₀) :
    let P := Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ
    Integrable (fun ξ ↦ 1 - featureOverlap (w_hat ξ) w₀ ^ 2) P ∧
      ∀ {δ : ℝ}, 0 < δ → ∫ ξ, (1 - featureOverlap (w_hat ξ) w₀ ^ 2) ∂P ≤
        2 * δ / τ₀ + (2 / (τ₀ * δ)) * ∫ ξ, ∑ i : Fin N, ∑ j : Fin N,
          (weightedSampleCovMatrix s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) i j -
            (idealizedMulticlassMatrix N w₀ (weightedLabelVar s t) +
              σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) ^ 2 ∂P := by
  intro P
  have : IsProbabilityMeasure P := inferInstance
  have hmeas_err : AEStronglyMeasurable
      (fun ξ ↦ 1 - featureOverlap (w_hat ξ) w₀ ^ 2) P := by
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin N) ↦
        1 - featureOverlap w w₀ ^ 2) := by
      simp only [featureOverlap_def]
      exact continuous_const.sub (((continuous_id.inner continuous_const).div_const _).pow 2)
    exact hcont.comp_aestronglyMeasurable hmeas
  have hbound : ∀ ξ, 0 ≤ 1 - featureOverlap (w_hat ξ) w₀ ^ 2 ∧
      1 - featureOverlap (w_hat ξ) w₀ ^ 2 ≤ 1 := fun ξ ↦
    ⟨sub_nonneg.mpr (featureOverlap_sq_le_one hN (hnorm ξ) hw₀),
      sub_le_self 1 (sq_nonneg _)⟩
  have hint : Integrable (fun ξ ↦ 1 - featureOverlap (w_hat ξ) w₀ ^ 2) P :=
    Integrable.of_bound hmeas_err 1 (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (hbound ξ).1]
      exact (hbound ξ).2)
  refine ⟨hint, fun {δ} hδ ↦ ?_⟩
  have hτ_pos : 0 < weightedLabelVar s t := lt_of_lt_of_le hτ₀ hτ
  let F (ξ : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
    ∑ i : Fin N, ∑ j : Fin N,
      (weightedSampleCovMatrix s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) i j -
        (idealizedMulticlassMatrix N w₀ (weightedLabelVar s t) +
          σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) ^ 2
  have hpt : ∀ ξ, 1 - featureOverlap (w_hat ξ) w₀ ^ 2 ≤
      2 * δ / τ₀ + (2 / (τ₀ * δ)) * F ξ := by
    intro ξ
    have hbest : w₀.ofLp ⬝ᵥ (weightedSampleCovMatrix s
          (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) *ᵥ w₀.ofLp) ≤
        (w_hat ξ).ofLp ⬝ᵥ (weightedSampleCovMatrix s
          (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) *ᵥ (w_hat ξ).ofLp) := by
      have hm := hmin ξ
      simp_rw [multiclassLoss_eq_neg_quadForm] at hm
      linarith
    have hstab := overlap_stability_of_matrix_close hN hτ_pos hw₀ (hnorm ξ)
      (weightedSampleCovMatrix s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ))) (σ ^ 2) hbest
    have hF0 : 0 ≤ F ξ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsqrt_le : Real.sqrt (F ξ) ≤ δ + F ξ / δ := by
      rcases le_total (Real.sqrt (F ξ)) δ with hle | hlt
      · exact hle.trans (le_add_of_nonneg_right (div_nonneg hF0 hδ.le))
      · have hF_ge : δ * Real.sqrt (F ξ) ≤ F ξ := by
          calc δ * Real.sqrt (F ξ)
              ≤ Real.sqrt (F ξ) * Real.sqrt (F ξ) :=
                mul_le_mul_of_nonneg_right hlt (Real.sqrt_nonneg _)
            _ = F ξ := Real.mul_self_sqrt hF0
        exact ((le_div_iff₀' hδ).mpr hF_ge).trans (le_add_of_nonneg_left hδ.le)
    have hdiv_tau : 2 * Real.sqrt (F ξ) / weightedLabelVar s t ≤ 2 * (δ + F ξ / δ) / τ₀ := by
      calc 2 * Real.sqrt (F ξ) / weightedLabelVar s t
          ≤ 2 * Real.sqrt (F ξ) / τ₀ :=
            div_le_div_of_nonneg_left (by positivity) hτ₀ hτ
        _ ≤ 2 * (δ + F ξ / δ) / τ₀ := by gcongr
    have halg : 2 * (δ + F ξ / δ) / τ₀ = 2 * δ / τ₀ + (2 / (τ₀ * δ)) * F ξ := by
      field_simp [hτ₀.ne', hδ.ne']
    exact (hstab.trans hdiv_tau).trans_eq halg
  have hint_F : Integrable F P :=
    integrable_frobSq_weightedSampleCovMatrix_sub hs σ w₀ t
  have hint_rhs : Integrable (fun ξ ↦ 2 * δ / τ₀ + (2 / (τ₀ * δ)) * F ξ) P :=
    (integrable_const _).add (hint_F.const_mul _)
  calc ∫ ξ, (1 - featureOverlap (w_hat ξ) w₀ ^ 2) ∂P
      ≤ ∫ ξ, (2 * δ / τ₀ + (2 / (τ₀ * δ)) * F ξ) ∂P :=
        integral_mono hint hint_rhs hpt
    _ = 2 * δ / τ₀ + (2 / (τ₀ * δ)) * ∫ ξ, F ξ ∂P := by
        rw [integral_add (integrable_const _) (hint_F.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]

private lemma tendsto_expected_overlap_err_zero {N : ℕ} (hN : 0 < N) (σ B τ₀ : ℝ)
    (hτ₀ : 0 < τ₀) {w₀ : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ))
    (s t : (M : ℕ) → Fin M → ℝ) (M₀ : ℕ)
    (hnonneg : ∀ M, 1 ≤ M → ∀ μ : Fin M, 0 ≤ s M μ)
    (hsum : ∀ M, 1 ≤ M → ∑ μ : Fin M, s M μ = 1)
    (ht : ∀ M, 1 ≤ M → ∀ μ : Fin M, |t M μ| ≤ B)
    (hτ : ∀ M, M₀ ≤ M → τ₀ ≤ weightedLabelVar (s M) (t M))
    (htend : Tendsto (fun M ↦ ∑ μ : Fin M, s M μ ^ 2) atTop (𝓝 0))
    (w_hat : (M : ℕ) → (Fin M → EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N))
    (hmeas : ∀ M, M₀ ≤ M →
      AEStronglyMeasurable (w_hat M) (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
    (hnorm : ∀ M, M₀ ≤ M → ∀ ξ, ‖w_hat M ξ‖ ^ 2 = (N : ℝ))
    (hmin : ∀ M, M₀ ≤ M → ∀ ξ,
      multiclassLoss (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) (w_hat M ξ) ≤
        multiclassLoss (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) w₀) :
    Tendsto (fun M ↦ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
        (1 - featureOverlap (w_hat M ξ) w₀ ^ 2)
          ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := τ₀ * ε / 4
  have hδ : 0 < δ := by positivity
  have hδ_term : 2 * δ / τ₀ = ε / 2 := by
    dsimp only [δ]
    field_simp [hτ₀.ne']
    ring
  have hfrob := tendsto_frobenius_mse_weightedSampleCovMatrix hN σ B w₀ s t
    hnonneg hsum ht htend
  rw [Metric.tendsto_atTop] at hfrob
  let C : ℝ := 2 / (τ₀ * δ)
  have hC : 0 < C := by positivity
  rcases hfrob ((ε / 2) / C) (div_pos (half_pos hε) hC) with ⟨M₁, hM₁⟩
  refine ⟨max (max 1 M₀) M₁, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 M₀) (le_trans (le_max_left _ _) hM)
  have hMM₀ : M₀ ≤ M := le_trans (le_max_right 1 M₀) (le_trans (le_max_left _ _) hM)
  have hMM₁ : M₁ ≤ M := le_trans (le_max_right _ _) hM
  have hF_nonneg : 0 ≤ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
      ∑ i : Fin N, ∑ j : Fin N,
        (weightedSampleCovMatrix (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) i j -
          (idealizedMulticlassMatrix N w₀ (weightedLabelVar (s M) (t M)) +
            σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) ^ 2
        ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF_lt := hM₁ M hMM₁
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hF_nonneg] at hF_lt
  have hspec := (overlap_sq_integrable_and_bound hN (hsum M hM1) σ hw₀ (t M) hτ₀ (hτ M hMM₀)
    (w_hat M) (hmeas M hMM₀) (hnorm M hMM₀) (hmin M hMM₀)).2 hδ
  have herr_nonneg : 0 ≤ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
      (1 - featureOverlap (w_hat M ξ) w₀ ^ 2)
        ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) :=
    integral_nonneg fun ξ ↦ sub_nonneg.mpr (featureOverlap_sq_le_one hN (hnorm M hMM₀ ξ) hw₀)
  have hCF : C * ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
      ∑ i : Fin N, ∑ j : Fin N,
        (weightedSampleCovMatrix (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) i j -
          (idealizedMulticlassMatrix N w₀ (weightedLabelVar (s M) (t M)) +
            σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) ^ 2
        ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) < ε / 2 := by
    calc C * _ < C * ((ε / 2) / C) := mul_lt_mul_of_pos_left hF_lt hC
      _ = ε / 2 := mul_div_cancel₀ _ hC.ne'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nonneg]
  change _ < ε
  dsimp only [C] at hCF
  linarith

/-- End-to-end `L¹` convergence `E[m^2] → 1`: for any sequence of measurable sphere-normalized
estimators achieving at most the empirical variance loss of `w_0`, `E[m^2] → 1` whenever
`0 ≤ s_μ`, `∑ s_μ = 1`, `|t_μ| ≤ B`, `0 < τ₀ ≤ τ_M`, and `∑ s_μ^2 → 0`
(Section 3.6, lines 1136, 1181, 1185–1187). -/
theorem tendsto_expected_featureOverlap_sq_weightedSampleCovMatrix {N : ℕ} (hN : 0 < N)
    (σ B τ₀ : ℝ) (hτ₀ : 0 < τ₀) {w₀ : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ))
    (s t : (M : ℕ) → Fin M → ℝ) (M₀ : ℕ)
    (hnonneg : ∀ M, 1 ≤ M → ∀ μ : Fin M, 0 ≤ s M μ)
    (hsum : ∀ M, 1 ≤ M → ∑ μ : Fin M, s M μ = 1)
    (ht : ∀ M, 1 ≤ M → ∀ μ : Fin M, |t M μ| ≤ B)
    (hτ : ∀ M, M₀ ≤ M → τ₀ ≤ weightedLabelVar (s M) (t M))
    (htend : Tendsto (fun M ↦ ∑ μ : Fin M, s M μ ^ 2) atTop (𝓝 0))
    (w_hat : (M : ℕ) → (Fin M → EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N))
    (hmeas : ∀ M, M₀ ≤ M →
      AEStronglyMeasurable (w_hat M) (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
    (hnorm : ∀ M, M₀ ≤ M → ∀ ξ, ‖w_hat M ξ‖ ^ 2 = (N : ℝ))
    (hmin : ∀ M, M₀ ≤ M → ∀ ξ,
      multiclassLoss (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) (w_hat M ξ) ≤
        multiclassLoss (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) w₀) :
    Tendsto (fun M ↦ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
        featureOverlap (w_hat M ξ) w₀ ^ 2
          ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
      atTop (𝓝 1) := by
  have herr := tendsto_expected_overlap_err_zero hN σ B τ₀ hτ₀ hw₀ s t M₀
    hnonneg hsum ht hτ htend w_hat hmeas hnorm hmin
  have hsub : Tendsto (fun M ↦ 1 - ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
      (1 - featureOverlap (w_hat M ξ) w₀ ^ 2)
        ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub herr
  refine hsub.congr' ((eventually_ge_atTop (max 1 M₀)).mono fun M hM ↦ ?_)
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 M₀) hM
  have hMM₀ : M₀ ≤ M := le_trans (le_max_right 1 M₀) hM
  let P := Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ
  have : IsProbabilityMeasure P := inferInstance
  have hint_err : Integrable (fun ξ ↦ 1 - featureOverlap (w_hat M ξ) w₀ ^ 2) P :=
    (overlap_sq_integrable_and_bound hN (hsum M hM1) σ hw₀ (t M) hτ₀ (hτ M hMM₀)
      (w_hat M) (hmeas M hMM₀) (hnorm M hMM₀) (hmin M hMM₀)).1
  have hint_m : Integrable (fun ξ ↦ featureOverlap (w_hat M ξ) w₀ ^ 2) P :=
    ((integrable_const (1 : ℝ)).sub hint_err).congr (Filter.Eventually.of_forall fun ξ ↦
      show (1 : ℝ) - (1 - featureOverlap (w_hat M ξ) w₀ ^ 2) = featureOverlap (w_hat M ξ) w₀ ^ 2
        by ring)
  rw [integral_sub (integrable_const (1 : ℝ)) hint_m, integral_const, probReal_univ, one_smul]
  ring

/-- Convergence in probability `P[ε ≤ 1 - m^2] → 0` under the hypotheses of
`tendsto_expected_featureOverlap_sq_weightedSampleCovMatrix`. -/
theorem tendsto_prob_featureOverlap_sq_weightedSampleCovMatrix {N : ℕ} (hN : 0 < N)
    (σ B τ₀ : ℝ) (hτ₀ : 0 < τ₀) {w₀ : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ))
    (s t : (M : ℕ) → Fin M → ℝ) (M₀ : ℕ)
    (hnonneg : ∀ M, 1 ≤ M → ∀ μ : Fin M, 0 ≤ s M μ)
    (hsum : ∀ M, 1 ≤ M → ∑ μ : Fin M, s M μ = 1)
    (ht : ∀ M, 1 ≤ M → ∀ μ : Fin M, |t M μ| ≤ B)
    (hτ : ∀ M, M₀ ≤ M → τ₀ ≤ weightedLabelVar (s M) (t M))
    (htend : Tendsto (fun M ↦ ∑ μ : Fin M, s M μ ^ 2) atTop (𝓝 0))
    (w_hat : (M : ℕ) → (Fin M → EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N))
    (hmeas : ∀ M, M₀ ≤ M →
      AEStronglyMeasurable (w_hat M) (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
    (hnorm : ∀ M, M₀ ≤ M → ∀ ξ, ‖w_hat M ξ‖ ^ 2 = (N : ℝ))
    (hmin : ∀ M, M₀ ≤ M → ∀ ξ,
      multiclassLoss (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) (w_hat M ξ) ≤
        multiclassLoss (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) w₀)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M ↦ (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ).real
        {ξ | ε ≤ 1 - featureOverlap (w_hat M ξ) w₀ ^ 2})
      atTop (𝓝 0) := by
  have herr := tendsto_expected_overlap_err_zero hN σ B τ₀ hτ₀ hw₀ s t M₀
    hnonneg hsum ht hτ htend w_hat hmeas hnorm hmin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using herr.div_const ε)
    (Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg)
    ((eventually_ge_atTop (max 1 M₀)).mono fun M hM ↦ ?_)
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 M₀) hM
  have hMM₀ : M₀ ≤ M := le_trans (le_max_right 1 M₀) hM
  let P := Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ
  have hint_err : Integrable (fun ξ ↦ 1 - featureOverlap (w_hat M ξ) w₀ ^ 2) P :=
    (overlap_sq_integrable_and_bound hN (hsum M hM1) σ hw₀ (t M) hτ₀ (hτ M hMM₀)
      (w_hat M) (hmeas M hMM₀) (hnorm M hMM₀) (hmin M hMM₀)).1
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun ξ ↦
      sub_nonneg.mpr (featureOverlap_sq_le_one hN (hnorm M hMM₀ ξ) hw₀))
    hint_err ε
  exact (le_div_iff₀' hε).mpr hmarkov

/-- End-to-end Section 3.6 theorem for `K`-valued labels (`t_μ ∈ range vals`, line 1136) and the
canonical leading-eigenvector estimator `canonicalMulticlassEstimator` (`line 1151`): when
`0 ≤ s_μ`, `∑ s_μ = 1`, `0 < τ₀ ≤ τ_M`, and `∑ s_μ^2 → 0`, both `E[m^2] → 1` and
`P[ε ≤ 1 - m^2] → 0`. -/
theorem tendsto_expected_canonicalMulticlassEstimator_overlap_sq_of_finite_labels
    {N K : ℕ} (hN : 0 < N) (vals : Fin K → ℝ) (σ τ₀ : ℝ) (hτ₀ : 0 < τ₀)
    {w₀ : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = (N : ℝ))
    (s t : (M : ℕ) → Fin M → ℝ) (M₀ : ℕ)
    (hnonneg : ∀ M, 1 ≤ M → ∀ μ : Fin M, 0 ≤ s M μ)
    (hsum : ∀ M, 1 ≤ M → ∑ μ : Fin M, s M μ = 1)
    (ht_vals : ∀ M, 1 ≤ M → ∀ μ : Fin M, t M μ ∈ Set.range vals)
    (hτ : ∀ M, M₀ ≤ M → τ₀ ≤ weightedLabelVar (s M) (t M))
    (htend : Tendsto (fun M ↦ ∑ μ : Fin M, s M μ ^ 2) atTop (𝓝 0)) :
    let w_hat (M : ℕ) (ξ : Fin M → EuclideanSpace ℝ (Fin N)) :=
      canonicalMulticlassEstimator hN (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ))
    Tendsto (fun M ↦ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
        featureOverlap (w_hat M ξ) w₀ ^ 2
          ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
      atTop (𝓝 1) ∧
      ∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun M ↦ (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ).real
            {ξ | ε ≤ 1 - featureOverlap (w_hat M ξ) w₀ ^ 2})
          atTop (𝓝 0) := by
  intro w_hat
  let B : ℝ := ∑ k : Fin K, |vals k|
  have htB : ∀ M, 1 ≤ M → ∀ μ : Fin M, |t M μ| ≤ B := by
    intro M hM μ
    rcases ht_vals M hM μ with ⟨k, hk⟩
    rw [← hk]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (vals j)) (Finset.mem_univ k)
  have hmeas : ∀ M, M₀ ≤ M → AEStronglyMeasurable (w_hat M)
      (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) := by
    intro M _
    have hcont_x : Continuous (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
        fun μ : Fin M ↦ multiclassSample w₀ (t M μ) (ξ μ)) := by
      rw [continuous_pi_iff]
      intro μ
      simp only [multiclassSample_def]
      fun_prop
    exact ((measurable_canonicalMulticlassEstimator hN (s M)).comp
      hcont_x.measurable).aestronglyMeasurable
  have hnorm : ∀ M, M₀ ≤ M → ∀ ξ, ‖w_hat M ξ‖ ^ 2 = (N : ℝ) := fun M _ ξ ↦
    norm_sq_canonicalMulticlassEstimator hN (s M) _
  have hmin : ∀ M, M₀ ≤ M → ∀ ξ,
      multiclassLoss (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) (w_hat M ξ) ≤
        multiclassLoss (s M) (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ)) w₀ := fun M _ ξ ↦
    canonicalMulticlassEstimator_minimizes hN (s M) _ w₀ hw₀
  exact ⟨tendsto_expected_featureOverlap_sq_weightedSampleCovMatrix hN σ B τ₀ hτ₀ hw₀
      s t M₀ hnonneg hsum htB hτ htend w_hat hmeas hnorm hmin,
    fun hε ↦ tendsto_prob_featureOverlap_sq_weightedSampleCovMatrix hN σ B τ₀ hτ₀ hw₀
      s t M₀ hnonneg hsum htB hτ htend w_hat hmeas hnorm hmin hε⟩

private lemma sum_alt_sign (M : ℕ) :
    (∑ μ : Fin M, (if (μ : ℕ) % 2 = 0 then (1 : ℝ) else -1)) =
      if M % 2 = 0 then 0 else 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one M with h | h
    · have h1 : (M + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : (M + 1) % 2 = 0 := by omega
      simp [h, h0]

/-- Non-vacuity witness for
`tendsto_expected_canonicalMulticlassEstimator_overlap_sq_of_finite_labels` in dimension `N = 2`
(`K = 2`, `vals = ![1, -1]`, uniform weights `s M μ = 1 / M`, and alternating binary labels
`t M μ ∈ {1, -1}`), where orthogonal noise directions exist and `m^2` varies in `[0, 1]`. -/
theorem multiclass_overlap_convergence_witness :
    let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.sqrt 2)
    let s : (M : ℕ) → Fin M → ℝ := fun M _ ↦ (M : ℝ)⁻¹
    let t : (M : ℕ) → Fin M → ℝ := fun _ μ ↦ if (μ : ℕ) % 2 = 0 then 1 else -1
    let w_hat (M : ℕ) (ξ : Fin M → EuclideanSpace ℝ (Fin 2)) :=
      canonicalMulticlassEstimator (by norm_num : 0 < 2) (s M)
        (fun μ ↦ multiclassSample w₀ (t M μ) (ξ μ))
    ‖w₀‖ ^ 2 = (2 : ℝ) ∧
      Tendsto (fun M ↦ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin 2),
          featureOverlap (w_hat M ξ) w₀ ^ 2
            ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure 2 1))
        atTop (𝓝 1) ∧
      ∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun M ↦ (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure 2 1).real
            {ξ | ε ≤ 1 - featureOverlap (w_hat M ξ) w₀ ^ 2})
          atTop (𝓝 0) := by
  intro w₀ s t w_hat
  let vals : Fin 2 → ℝ := ![1, -1]
  have hw₀ : ‖w₀‖ ^ 2 = (2 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [w₀, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hnonneg : ∀ M, 1 ≤ M → ∀ μ : Fin M, 0 ≤ s M μ := fun M _ _ ↦ by positivity
  have hsum : ∀ M, 1 ≤ M → ∑ μ : Fin M, s M μ = 1 := by
    intro M hM
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [s, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hMne]
  have ht_vals : ∀ M, 1 ≤ M → ∀ μ : Fin M, t M μ ∈ Set.range vals := by
    intro M _ μ
    dsimp only [t]
    split_ifs
    · exact ⟨0, by simp [vals]⟩
    · exact ⟨1, by simp [vals]⟩
  have hτ : ∀ M, 2 ≤ M → (3 / 4 : ℝ) ≤ weightedLabelVar (s M) (t M) := by
    intro M hM
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have ht2 : weightedMean (s M) (fun μ ↦ t M μ ^ 2) = 1 := by
      have hsq : ∀ μ : Fin M, t M μ ^ 2 = 1 := fun μ ↦ by dsimp only [t]; split_ifs <;> norm_num
      simp only [weightedMean_def, smul_eq_mul, hsq, mul_one]
      exact hsum M (by omega)
    have hmean_abs : |weightedMean (s M) (t M)| ≤ (2 : ℝ)⁻¹ := by
      have hmean_eq : weightedMean (s M) (t M) =
          (M : ℝ)⁻¹ * (if M % 2 = 0 then 0 else 1) := by
        simp only [weightedMean_def, smul_eq_mul, s, ← Finset.mul_sum]
        rw [sum_alt_sign M]
      rw [hmean_eq, abs_mul, abs_of_nonneg (by positivity)]
      have hite : |(if M % 2 = 0 then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
      have hinv : (M : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hM2
      calc (M : ℝ)⁻¹ * |if M % 2 = 0 then (0 : ℝ) else 1|
          ≤ (M : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hite (by positivity)
        _ ≤ (2 : ℝ)⁻¹ := by simpa using hinv
    have hmean_sq : weightedMean (s M) (t M) ^ 2 ≤ 1 / 4 := by
      calc weightedMean (s M) (t M) ^ 2
          = |weightedMean (s M) (t M)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmean_abs 2
        _ = 1 / 4 := by norm_num
    rw [weightedLabelVar_def, ht2]
    linarith
  have htend : Tendsto (fun M ↦ ∑ μ : Fin M, s M μ ^ 2) atTop (𝓝 0) := by
    have hbase : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine hbase.congr' ((eventually_ge_atTop 1).mono fun M hM ↦ ?_)
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hMne]
  have hmain := tendsto_expected_canonicalMulticlassEstimator_overlap_sq_of_finite_labels
    (by norm_num : 0 < 2) vals 1 (3 / 4) (by norm_num)
    (hw₀.trans (by norm_num : (2 : ℝ) = ((2 : ℕ) : ℝ))) s t 2 hnonneg hsum ht_vals hτ htend
  exact ⟨hw₀, hmain⟩

end Papers.arxiv_2409_05598

