module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, "One-to-one
   correspondences between discrete multivariate stationary, self-similar and stationary
   increment fields", arXiv:2401.09909 (v1), https://arxiv.org/abs/2401.09909v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Notation, Spectral Bounds, and Discrete Lamperti Correspondence

This module formalizes the foundational notation, spectral matrix-exponential decay bounds,
finite-dimensional distribution equality, strict stationarity, $\Theta$-self-similarity, and
the multivariate discrete Lamperti bijection for discrete $n$-variate random fields indexed
by $\mathbb{Z}^N$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_09909.IsPosDefTuple`, `Papers.arxiv_2401_09909.IsCommPosDefTuple`:
  tuples of symmetric positive-definite matrices $(S_+^n)^N$ and pairwise-commuting tuples
  $(S_+^n)^N_c$.
* `Papers.arxiv_2401_09909.intTupleMatrixOp`, `Papers.arxiv_2401_09909.matrixTupleVecOp`:
  the bivariate operators $t \ast \Theta = \sum_j t_j \Theta_j$ and
  $\Theta \star X = \sum_j \Theta_j X_j$, together with scalar ($n = 1$) inner-product reductions.
* `Papers.arxiv_2401_09909.tupleMinEigenvalue`,
  `Papers.arxiv_2401_09909.norm_exp_neg_smul_le`,
  `Papers.arxiv_2401_09909.norm_exp_neg_sum_smul_le`,
  `Papers.arxiv_2401_09909.norm_exp_neg_nat_intTupleMatrixOp_le`,
  `Papers.arxiv_2401_09909.tendsto_exp_zsmul_atBot_zero`:
  Euclidean $l^2$ operator-norm spectral decay bounds for matrix exponentials.
* `Papers.arxiv_2401_09909.EqFiniteDimDist`, `Papers.arxiv_2401_09909.IsStationaryField`,
  `Papers.arxiv_2401_09909.IsThetaSelfSimilar`,
  `Papers.arxiv_2401_09909.IsContMultiSelfSimilar`:
  equality of finite-dimensional distributions, strict stationarity, discrete
  $\Theta$-self-similarity, and continuous-parameter multi-operator self-similarity.
* `Papers.arxiv_2401_09909.lamperti`, `Papers.arxiv_2401_09909.lampertiInv`,
  `Papers.arxiv_2401_09909.lamperti_bijection`, `Papers.arxiv_2401_09909.lampertiEquiv`:
  the generalized Lamperti transformation $\mathcal{L}_\Theta$ and its inverse
  $\mathcal{L}_\Theta^{-1}$, giving a bijection between stationary fields and
  $\Theta$-self-similar fields.

## Source correspondence

* Subsection 2.1 (`\label{sec:notation}`, lines 113–138): `IsPosDefTuple`, `IsCommPosDefTuple`,
  `intTupleMatrixOp`, `matrixTupleVecOp`, `intTupleMatrixOp_fin_one`, `matrixTupleVecOp_fin_one`.
  Note: line 131 writes $\star : (S^n)^N \times (\mathbb{R}^n)^N \to \mathbb{R}^N$ with a
  capitalization typo in the codomain superscript while defining $\sum_{j=1}^N \Theta_j X_j \in
  \mathbb{R}^n$; `matrixTupleVecOp` uses the genuine target `EuclideanSpace ℝ (Fin n)`.
* Subsection 2.2 (`\label{sec:results}`, lines 139–213): `IsStationaryField`,
  `IsThetaSelfSimilar`, Equation `\label{continuoustime}`
  (`IsContMultiSelfSimilar`, `expClockField`), `lamperti`, `lampertiInv`, and Theorem
  `\label{theorem:lamperti}` (`lamperti_bijection`, `lampertiEquiv`, proof in lines 481–487).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2401_09909

/-! ### Positive-definite matrix tuples and bivariate operators -/

/-- A tuple $\Theta = (\Theta_1, \dots, \Theta_N)$ of real $n \times n$ matrices belongs to
$(S_+^n)^N$ if each $\Theta_j$ is symmetric positive-definite. -/
def IsPosDefTuple {N n : ℕ} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j, (Θ j).PosDef

theorem isPosDefTuple_def {N n : ℕ} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    IsPosDefTuple Θ = ∀ j, (Θ j).PosDef := by rfl

@[simp, grind =]
theorem isPosDefTuple_iff {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} :
    IsPosDefTuple Θ ↔ ∀ j, (Θ j).PosDef := Iff.rfl

theorem IsPosDefTuple.posDef {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsPosDefTuple Θ) (j : Fin N) : (Θ j).PosDef := hΘ j

theorem IsPosDefTuple.posSemidef {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsPosDefTuple Θ) (j : Fin N) : (Θ j).PosSemidef := (hΘ j).posSemidef

theorem IsPosDefTuple.isHermitian {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsPosDefTuple Θ) (j : Fin N) : (Θ j).IsHermitian := (hΘ j).isHermitian

theorem IsPosDefTuple.isSymm {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsPosDefTuple Θ) (j : Fin N) : (Θ j).IsSymm :=
  isHermitian_iff_isSymm.mp (hΘ j).isHermitian

theorem IsPosDefTuple.smul {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsPosDefTuple Θ) {c : ℝ} (hc : 0 < c) : IsPosDefTuple (fun j ↦ c • Θ j) :=
  fun j ↦ (hΘ j).smul hc

theorem isPosDefTuple_diagonal {N n : ℕ} {d : Fin N → Fin n → ℝ}
    (hd : ∀ j k, 0 < d j k) : IsPosDefTuple (fun j ↦ diagonal (d j)) :=
  fun j ↦ PosDef.diagonal (hd j)

/-- A tuple $\Theta = (\Theta_1, \dots, \Theta_N)$ belongs to $(S_+^n)^N_c$ if each $\Theta_j$ is
symmetric positive-definite and the matrices commute pairwise under matrix multiplication. -/
def IsCommPosDefTuple {N n : ℕ} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPosDefTuple Θ ∧ Pairwise fun j k ↦ Commute (Θ j) (Θ k)

theorem isCommPosDefTuple_def {N n : ℕ} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    IsCommPosDefTuple Θ = (IsPosDefTuple Θ ∧ Pairwise fun j k ↦ Commute (Θ j) (Θ k)) := by rfl

@[simp, grind =]
theorem isCommPosDefTuple_iff {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} :
    IsCommPosDefTuple Θ ↔ IsPosDefTuple Θ ∧ Pairwise fun j k ↦ Commute (Θ j) (Θ k) := Iff.rfl

theorem IsCommPosDefTuple.isPosDefTuple {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) : IsPosDefTuple Θ := hΘ.1

theorem IsCommPosDefTuple.commute {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) (j k : Fin N) : Commute (Θ j) (Θ k) := by
  obtain rfl | hjk := eq_or_ne j k
  · exact Commute.refl _
  · exact hΘ.2 hjk

theorem IsCommPosDefTuple.smul {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) {c : ℝ} (hc : 0 < c) : IsCommPosDefTuple (fun j ↦ c • Θ j) :=
  ⟨hΘ.1.smul hc, fun _ _ hjk ↦ (hΘ.2 hjk).smul_left c |>.smul_right c⟩

theorem isCommPosDefTuple_diagonal {N n : ℕ} {d : Fin N → Fin n → ℝ}
    (hd : ∀ j k, 0 < d j k) : IsCommPosDefTuple (fun j ↦ diagonal (d j)) := by
  refine ⟨isPosDefTuple_diagonal hd, fun j k _ ↦ ?_⟩
  change Commute (diagonal (d j)) (diagonal (d k))
  rw [commute_iff_eq, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _

/-- The integer-tuple matrix linear combination $t \ast \Theta = \sum_{j=1}^N t_j \Theta_j$. -/
def intTupleMatrixOp {N n : ℕ} (t : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin N, t j • Θ j

theorem intTupleMatrixOp_def {N n : ℕ} (t : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    intTupleMatrixOp t Θ = ∑ j : Fin N, t j • Θ j := by rfl

theorem intTupleMatrixOp_eq_sum_real_smul {N n : ℕ} (t : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    intTupleMatrixOp t Θ = ∑ j : Fin N, (t j : ℝ) • Θ j := by
  rw [intTupleMatrixOp]
  exact Finset.sum_congr rfl fun j _ ↦ (Int.cast_smul_eq_zsmul ℝ (t j) (Θ j)).symm

@[simp]
theorem intTupleMatrixOp_zero_left {N n : ℕ} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    intTupleMatrixOp 0 Θ = 0 := by simp [intTupleMatrixOp]

@[simp]
theorem intTupleMatrixOp_zero_right {N n : ℕ} (t : Fin N → ℤ) :
    intTupleMatrixOp t (0 : Fin N → Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [intTupleMatrixOp]

@[simp]
theorem intTupleMatrixOp_add_left {N n : ℕ} (t s : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    intTupleMatrixOp (t + s) Θ = intTupleMatrixOp t Θ + intTupleMatrixOp s Θ := by
  simp [intTupleMatrixOp, add_smul, Finset.sum_add_distrib]

@[simp]
theorem intTupleMatrixOp_neg_left {N n : ℕ} (t : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    intTupleMatrixOp (-t) Θ = -intTupleMatrixOp t Θ := by
  simp [intTupleMatrixOp, neg_smul, Finset.sum_neg_distrib]

@[simp]
theorem intTupleMatrixOp_sub_left {N n : ℕ} (t s : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    intTupleMatrixOp (t - s) Θ = intTupleMatrixOp t Θ - intTupleMatrixOp s Θ := by
  simp [sub_eq_add_neg]

@[simp]
theorem intTupleMatrixOp_smul_right {N n : ℕ} (t : Fin N → ℤ) (c : ℝ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    intTupleMatrixOp t (fun j ↦ c • Θ j) = c • intTupleMatrixOp t Θ := by
  rw [intTupleMatrixOp_eq_sum_real_smul, intTupleMatrixOp_eq_sum_real_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, smul_smul, mul_comm]

@[simp]
theorem intTupleMatrixOp_single {N n : ℕ} [DecidableEq (Fin N)] (j : Fin N) (m : ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    intTupleMatrixOp (Pi.single j m) Θ = m • Θ j := by
  rw [intTupleMatrixOp, Fintype.sum_eq_single j]
  · simp
  · intro k hkj; simp [Pi.single_eq_of_ne hkj]

theorem intTupleMatrixOp_isSymm {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : ∀ j, (Θ j).IsSymm) (t : Fin N → ℤ) : (intTupleMatrixOp t Θ).IsSymm := by
  rw [IsSymm, intTupleMatrixOp_eq_sum_real_smul, transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [(hΘ j).eq]

theorem intTupleMatrixOp_isHermitian {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : ∀ j, (Θ j).IsHermitian) (t : Fin N → ℤ) : (intTupleMatrixOp t Θ).IsHermitian :=
  isHermitian_iff_isSymm.mpr <|
    intTupleMatrixOp_isSymm (fun j ↦ isHermitian_iff_isSymm.mp (hΘ j)) t

theorem IsPosDefTuple.isHermitian_intTupleMatrixOp {N n : ℕ}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ) (t : Fin N → ℤ) :
    (intTupleMatrixOp t Θ).IsHermitian :=
  intTupleMatrixOp_isHermitian hΘ.isHermitian t

theorem IsPosDefTuple.isSymm_intTupleMatrixOp {N n : ℕ}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ) (t : Fin N → ℤ) :
    (intTupleMatrixOp t Θ).IsSymm :=
  intTupleMatrixOp_isSymm hΘ.isSymm t

theorem IsCommPosDefTuple.commute_sum_smul {N n : ℕ}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ) (c d : Fin N → ℝ) :
    Commute (∑ j : Fin N, c j • Θ j) (∑ k : Fin N, d k • Θ k) :=
  Commute.sum_left _ _ _ fun j _ ↦
    Commute.sum_right _ _ _ fun k _ ↦ (hΘ.commute j k).smul_left (c j) |>.smul_right (d k)

theorem IsCommPosDefTuple.commute_intTupleMatrixOp {N n : ℕ}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ) (t s : Fin N → ℤ) :
    Commute (intTupleMatrixOp t Θ) (intTupleMatrixOp s Θ) := by
  rw [intTupleMatrixOp_eq_sum_real_smul, intTupleMatrixOp_eq_sum_real_smul]
  exact hΘ.commute_sum_smul _ _

@[simp]
theorem exp_neg_mul_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
  rw [← exp_add_of_commute (-M) M (Commute.refl M).neg_left, neg_add_cancel, NormedSpace.exp_zero]

@[simp]
theorem exp_mul_exp_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
  rw [← exp_add_of_commute M (-M) (Commute.refl M).neg_right, add_neg_cancel, NormedSpace.exp_zero]

theorem exp_neg_intTupleMatrixOp_mul_exp {N n : ℕ} (t : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (-intTupleMatrixOp t Θ) * NormedSpace.exp (intTupleMatrixOp t Θ) = 1 :=
  exp_neg_mul_exp _

theorem exp_intTupleMatrixOp_mul_exp_neg {N n : ℕ} (t : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (intTupleMatrixOp t Θ) * NormedSpace.exp (-intTupleMatrixOp t Θ) = 1 :=
  exp_mul_exp_neg _

@[simp]
theorem toEuclideanLin_exp_neg_apply_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (NormedSpace.exp (-M)).toEuclideanLin ((NormedSpace.exp M).toEuclideanLin x) = x := by
  rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, exp_neg_mul_exp, toLpLin_one,
    LinearMap.id_apply]

@[simp]
theorem toEuclideanLin_exp_apply_exp_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (NormedSpace.exp M).toEuclideanLin ((NormedSpace.exp (-M)).toEuclideanLin x) = x := by
  rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, exp_mul_exp_neg, toLpLin_one,
    LinearMap.id_apply]

theorem IsCommPosDefTuple.exp_intTupleMatrixOp_add {N n : ℕ}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ) (t s : Fin N → ℤ) :
    NormedSpace.exp (intTupleMatrixOp (t + s) Θ) =
      NormedSpace.exp (intTupleMatrixOp s Θ) * NormedSpace.exp (intTupleMatrixOp t Θ) := by
  rw [add_comm t s, intTupleMatrixOp_add_left]
  exact exp_add_of_commute _ _ (hΘ.commute_intTupleMatrixOp s t)

theorem IsCommPosDefTuple.exp_neg_intTupleMatrixOp_add {N n : ℕ}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ) (t s : Fin N → ℤ) :
    NormedSpace.exp (-intTupleMatrixOp (t + s) Θ) =
      NormedSpace.exp (-intTupleMatrixOp t Θ) * NormedSpace.exp (-intTupleMatrixOp s Θ) := by
  rw [intTupleMatrixOp_add_left, neg_add]
  exact exp_add_of_commute _ _ ((hΘ.commute_intTupleMatrixOp t s).neg_left.neg_right)

theorem exp_intTupleMatrixOp_diagonal {N n : ℕ} (s : Fin N → ℤ) (d : Fin N → Fin n → ℝ) :
    NormedSpace.exp (intTupleMatrixOp s (fun j ↦ diagonal (d j))) =
      diagonal (fun k ↦ Real.exp (∑ j : Fin N, (s j : ℝ) * d j k)) := by
  have hdiag : intTupleMatrixOp s (fun j ↦ diagonal (d j)) =
      diagonal (fun k ↦ ∑ j : Fin N, (s j : ℝ) * d j k) := by
    ext i k
    rw [intTupleMatrixOp_eq_sum_real_smul, Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [diagonal_apply_ne _ hik]
  rw [hdiag, exp_diagonal]
  congr 1; ext k
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]

/-- The matrix-tuple vector action $\Theta \star X = \sum_{j=1}^m \Theta_j X_j$ in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matrixTupleVecOp {m n : ℕ} (Θ : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, (Θ j).toEuclideanLin (X j)

theorem matrixTupleVecOp_def {m n : ℕ} (Θ : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    matrixTupleVecOp Θ X = ∑ j : Fin m, (Θ j).toEuclideanLin (X j) := by rfl

@[simp]
theorem matrixTupleVecOp_zero_left {m n : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    matrixTupleVecOp 0 X = 0 := by simp [matrixTupleVecOp]

@[simp]
theorem matrixTupleVecOp_zero_right {m n : ℕ} (Θ : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    matrixTupleVecOp Θ 0 = 0 := by simp [matrixTupleVecOp]

@[simp]
theorem matrixTupleVecOp_add_left {m n : ℕ} (Θ₁ Θ₂ : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    matrixTupleVecOp (Θ₁ + Θ₂) X = matrixTupleVecOp Θ₁ X + matrixTupleVecOp Θ₂ X := by
  simp [matrixTupleVecOp, Finset.sum_add_distrib]

@[simp]
theorem matrixTupleVecOp_add_right {m n : ℕ} (Θ : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (X₁ X₂ : Fin m → EuclideanSpace ℝ (Fin n)) :
    matrixTupleVecOp Θ (X₁ + X₂) = matrixTupleVecOp Θ X₁ + matrixTupleVecOp Θ X₂ := by
  simp [matrixTupleVecOp, Finset.sum_add_distrib]

@[simp]
theorem matrixTupleVecOp_neg_right {m n : ℕ} (Θ : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    matrixTupleVecOp Θ (-X) = -matrixTupleVecOp Θ X := by
  simp [matrixTupleVecOp, Finset.sum_neg_distrib]

@[simp]
theorem matrixTupleVecOp_sub_right {m n : ℕ} (Θ : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (X₁ X₂ : Fin m → EuclideanSpace ℝ (Fin n)) :
    matrixTupleVecOp Θ (X₁ - X₂) = matrixTupleVecOp Θ X₁ - matrixTupleVecOp Θ X₂ := by
  simp [sub_eq_add_neg]

@[simp]
theorem matrixTupleVecOp_smul_right {m n : ℕ} (Θ : Fin m → Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    matrixTupleVecOp Θ (c • X) = c • matrixTupleVecOp Θ X := by
  simp [matrixTupleVecOp, Finset.smul_sum]

/-- When $n = 1$, $t \ast \Theta$ reduces to the Euclidean inner product $\langle t, \Theta \rangle$
of scalar $N$-vectors. -/
theorem intTupleMatrixOp_fin_one {N : ℕ} (t : Fin N → ℤ)
    (Θ : Fin N → Matrix (Fin 1) (Fin 1) ℝ) :
    intTupleMatrixOp t Θ 0 0 =
      ⟪WithLp.toLp 2 (fun j : Fin N ↦ (t j : ℝ)),
        WithLp.toLp 2 (fun j : Fin N ↦ Θ j 0 0)⟫_ℝ := by
  rw [intTupleMatrixOp_eq_sum_real_smul, Matrix.sum_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- When $n = 1$, $\Theta \star X$ reduces to the Euclidean inner product
$\langle \Theta, X \rangle$ of scalar $m$-vectors. -/
theorem matrixTupleVecOp_fin_one {m : ℕ} (Θ : Fin m → Matrix (Fin 1) (Fin 1) ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 1)) :
    matrixTupleVecOp Θ X 0 =
      ⟪WithLp.toLp 2 (fun j : Fin m ↦ Θ j 0 0),
        WithLp.toLp 2 (fun j : Fin m ↦ X j 0)⟫_ℝ := by
  rw [matrixTupleVecOp, PiLp.inner_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, toLpLin_apply, mulVec, dotProduct,
    Fintype.sum_unique]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-! ### Euclidean operator-norm spectral decay bounds for matrix exponentials -/

/-- Strictly positive uniform lower bound on all eigenvalues of a tuple $\Theta \in (S_+^n)^N$
(conventionally equal to $1$ in the degenerate case $N = 0$ or $n = 0$). -/
noncomputable def tupleMinEigenvalue {N n : ℕ}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ) : ℝ :=
  if h : 0 < N ∧ 0 < n then
    let _ : Nonempty (Fin N × Fin n) := ⟨⟨⟨0, h.1⟩, ⟨0, h.2⟩⟩⟩
    Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin n ↦
      (hΘ.posDef p.1).isHermitian.eigenvalues p.2
  else 1

theorem tupleMinEigenvalue_def {N n : ℕ}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ) :
    tupleMinEigenvalue hΘ =
      if h : 0 < N ∧ 0 < n then
        let _ : Nonempty (Fin N × Fin n) := ⟨⟨⟨0, h.1⟩, ⟨0, h.2⟩⟩⟩
        Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin n ↦
          (hΘ.posDef p.1).isHermitian.eigenvalues p.2
      else 1 := by rfl

theorem tupleMinEigenvalue_pos {N n : ℕ}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ) :
    0 < tupleMinEigenvalue hΘ := by
  rw [tupleMinEigenvalue_def]
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro p _
    exact (hΘ.posDef p.1).eigenvalues_pos p.2
  · exact zero_lt_one

theorem tupleMinEigenvalue_le_eigenvalue {N n : ℕ}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ) (j : Fin N) (k : Fin n) :
    tupleMinEigenvalue hΘ ≤ (hΘ.posDef j).isHermitian.eigenvalues k := by
  have h : 0 < N ∧ 0 < n := ⟨j.pos, k.pos⟩
  rw [tupleMinEigenvalue_def]
  split_ifs
  exact Finset.inf'_le (fun p : Fin N × Fin n ↦ (hΘ.posDef p.1).isHermitian.eigenvalues p.2)
    (Finset.mem_univ (j, k))

private theorem rayleigh_ge_of_eigenvalues_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {μ : ℝ} (hμ : ∀ i : Fin n, μ ≤ hA.eigenvalues i) (v : Fin n → ℝ) :
    μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  let U := hA.eigenvectorUnitary
  let w : Fin n → ℝ := (star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v
  have hstar_mulVec (y : Fin n → ℝ) :
      v ⬝ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) = w ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose]; rfl
  have hnorm_eq : v ⬝ᵥ v = w ⬝ᵥ w := by
    have hUU : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_mul_star_self U
    calc v ⬝ᵥ v
      _ = v ⬝ᵥ (((U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) := by
          rw [hUU, one_mulVec]
      _ = v ⬝ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) := by rw [mulVec_mulVec]
      _ = w ⬝ᵥ w := hstar_mulVec w
  have hquad_eq : v ⬝ᵥ (A *ᵥ v) = w ⬝ᵥ (diagonal hA.eigenvalues *ᵥ w) := by
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    calc v ⬝ᵥ (A *ᵥ v)
      _ = v ⬝ᵥ (((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hA.eigenvalues *
          star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) := by
          conv_lhs => rw [hspec]
          simp [U]
      _ = v ⬝ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((diagonal hA.eigenvalues *
          star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v)) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec]
      _ = w ⬝ᵥ ((diagonal hA.eigenvalues * star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) :=
          hstar_mulVec _
      _ = w ⬝ᵥ (diagonal hA.eigenvalues *ᵥ w) := by rw [← mulVec_mulVec]
  rw [hnorm_eq, hquad_eq, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mulVec_diagonal]
  calc μ * (w i * w i)
    _ ≤ hA.eigenvalues i * (w i * w i) := mul_le_mul_of_nonneg_right (hμ i) (mul_self_nonneg _)
    _ = w i * (hA.eigenvalues i * w i) := by ring

private theorem norm_exp_neg_le_of_eigenvalues_ge {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) {μ : ℝ} (hμ : ∀ k : Fin n, μ ≤ hS.eigenvalues k) :
    ‖NormedSpace.exp (-S)‖ ≤ Real.exp (-μ) := by
  let U := hS.eigenvectorUnitary
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := Unitary.toUnits U
  have hnegS : -S =
      (u : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun k ↦ -hS.eigenvalues k) *
        (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
    have hspec := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change -S = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun k ↦ -hS.eigenvalues k) *
      star (U : Matrix (Fin n) (Fin n) ℝ)
    conv_lhs => rw [hspec]
    change -((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hS.eigenvalues *
      star (U : Matrix (Fin n) (Fin n) ℝ)) = _
    have hdiag : diagonal (fun k ↦ -hS.eigenvalues k) = -diagonal hS.eigenvalues := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij]
    rw [hdiag, Matrix.mul_neg, Matrix.neg_mul]
  rw [hnegS, exp_units_conj u, exp_diagonal]
  change ‖(U : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (NormedSpace.exp fun k ↦ -hS.eigenvalues k) *
      star (U : Matrix (Fin n) (Fin n) ℝ)‖ ≤ Real.exp (-μ)
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg (-μ))).mpr fun k ↦ ?_
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (neg_le_neg (hμ k))

/-- Euclidean $l^2$ operator-norm bound for $\exp(-\sum_l c_l \Theta_l)$ with nonnegative
weights $c_l \ge 0$, retaining the full weight sum $\sum_l c_l$. -/
theorem norm_exp_neg_sum_smul_le_sum {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsPosDefTuple Θ) {c : Fin N → ℝ} (hc : ∀ l, 0 ≤ c l) :
    ‖NormedSpace.exp (-∑ l : Fin N, c l • Θ l)‖ ≤
      Real.exp (-((∑ l : Fin N, c l) * tupleMinEigenvalue hΘ)) := by
  have hS : (∑ l : Fin N, c l • Θ l).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [(hΘ.isSymm l).eq]
  refine norm_exp_neg_le_of_eigenvalues_ge hS fun k ↦ ?_
  let u := hS.eigenvectorBasis k
  let v : Fin n → ℝ := u.ofLp
  have hv_unit : v ⬝ᵥ v = 1 := by
    have horth : ‖u‖ = 1 := hS.eigenvectorBasis.orthonormal.1 k
    have hinner : ⟪u, u⟫_ℝ = v ⬝ᵥ v := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v, sq]
    rw [← hinner, real_inner_self_eq_norm_sq, horth, one_pow]
  have heig : hS.eigenvalues k = ∑ l : Fin N, c l * (v ⬝ᵥ (Θ l *ᵥ v)) := by
    have h := hS.eigenvalues_eq k
    simpa [v, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul] using h
  rw [heig, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hray : tupleMinEigenvalue hΘ ≤ v ⬝ᵥ (Θ l *ᵥ v) := by
    have hr := rayleigh_ge_of_eigenvalues_ge (hΘ.posDef l).isHermitian
      (tupleMinEigenvalue_le_eigenvalue hΘ l) v
    simpa [hv_unit] using hr
  exact mul_le_mul_of_nonneg_left hray (hc l)

/-- Single-factor Euclidean $l^2$ operator-norm exponential decay: for $\Theta \in (S_+^n)^N$
and $c \ge 0$, $\|\exp(-c \Theta_j)\| \le \exp(-c \lambda_{\min})$. -/
theorem norm_exp_neg_smul_le {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsPosDefTuple Θ) (j : Fin N) {c : ℝ} (hc : 0 ≤ c) :
    ‖NormedSpace.exp (-(c • Θ j))‖ ≤ Real.exp (-(c * tupleMinEigenvalue hΘ)) := by
  classical
  let w : Fin N → ℝ := Pi.single j c
  have hw_nonneg : ∀ l, 0 ≤ w l := fun l ↦ by
    by_cases hlj : l = j
    · subst hlj; simpa [w] using hc
    · simp [w, Pi.single_eq_of_ne hlj]
  have hw_sum : (∑ l : Fin N, w l • Θ l) = c • Θ j := by
    rw [Fintype.sum_eq_single j]
    · simp [w]
    · intro l hlj; simp [w, Pi.single_eq_of_ne hlj]
  have hw_real_sum : (∑ l : Fin N, w l) = c := by
    rw [Fintype.sum_eq_single j]
    · simp [w]
    · intro l hlj; simp [w, Pi.single_eq_of_ne hlj]
  simpa [hw_sum, hw_real_sum] using norm_exp_neg_sum_smul_le_sum hΘ hw_nonneg

/-- Courant–Fischer spectral decay bound for nonnegative combinations of positive-definite
matrices: for $\Theta \in (S_+^n)^N$, $c_l \ge 0$, and any coordinate $l_0$,
$\|\exp(-\sum_l c_l \Theta_l)\| \le \exp(-c_{l_0} \lambda_{\min})$. -/
theorem norm_exp_neg_sum_smul_le {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsPosDefTuple Θ) {c : Fin N → ℝ} (hc : ∀ l, 0 ≤ c l) (l₀ : Fin N) :
    ‖NormedSpace.exp (-∑ l : Fin N, c l • Θ l)‖ ≤
      Real.exp (-(c l₀ * tupleMinEigenvalue hΘ)) := by
  refine (norm_exp_neg_sum_smul_le_sum hΘ hc).trans ?_
  exact Real.exp_le_exp.mpr <| neg_le_neg <|
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ ↦ hc l) (Finset.mem_univ l₀))
      (tupleMinEigenvalue_pos hΘ).le

/-- Exponential norm decay for shifted integer combinations $(t - m) \ast \Theta$ when
$\Theta \in (S_+^n)^N_c$ and $m \in \mathbb{N}^N$. -/
theorem norm_exp_neg_nat_intTupleMatrixOp_le {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) (t : Fin N → ℤ) (m : Fin N → ℕ) :
    ‖NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)‖ ≤
      ‖NormedSpace.exp (intTupleMatrixOp t Θ)‖ *
        Real.exp (-(tupleMinEigenvalue hΘ.isPosDefTuple * ∑ l : Fin N, (m l : ℝ))) := by
  have hsub : intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ =
      intTupleMatrixOp t Θ + (-∑ l : Fin N, (m l : ℝ) • Θ l) := by
    rw [intTupleMatrixOp_sub_left, sub_eq_add_neg,
      intTupleMatrixOp_eq_sum_real_smul (fun l ↦ (m l : ℤ)) Θ]
    simp
  have hcomm : Commute (intTupleMatrixOp t Θ) (-∑ l : Fin N, (m l : ℝ) • Θ l) := by
    rw [intTupleMatrixOp_eq_sum_real_smul]
    exact (hΘ.commute_sum_smul _ _).neg_right
  rw [hsub, exp_add_of_commute _ _ hcomm]
  refine (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [mul_comm (tupleMinEigenvalue hΘ.isPosDefTuple)]
  exact norm_exp_neg_sum_smul_le_sum hΘ.isPosDefTuple fun l ↦ Nat.cast_nonneg (m l)

/-- Exponential norm decay for $\exp(j \ast \Theta)$ whenever $j \le t$ coordinatewise and
$\Theta \in (S_+^n)^N_c$. -/
theorem norm_exp_intTupleMatrixOp_le_of_le {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) {j t : Fin N → ℤ} (hjt : j ≤ t) :
    ‖NormedSpace.exp (intTupleMatrixOp j Θ)‖ ≤
      ‖NormedSpace.exp (intTupleMatrixOp t Θ)‖ *
        Real.exp (-(tupleMinEigenvalue hΘ.isPosDefTuple *
          ∑ l : Fin N, ((t l : ℝ) - (j l : ℝ)))) := by
  let m : Fin N → ℕ := fun l ↦ (t l - j l).toNat
  have hmj : (t - fun l ↦ (m l : ℤ)) = j := by
    ext l
    have hnonneg : 0 ≤ t l - j l := sub_nonneg.mpr (hjt l)
    change t l - ((t l - j l).toNat : ℤ) = j l
    rw [Int.toNat_of_nonneg hnonneg]
    omega
  have hmsum : (∑ l : Fin N, (m l : ℝ)) = ∑ l : Fin N, ((t l : ℝ) - (j l : ℝ)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hnonneg : 0 ≤ t l - j l := sub_nonneg.mpr (hjt l)
    have hcast : ((m l : ℤ) : ℝ) = (t l : ℝ) - (j l : ℝ) := by
      rw [Int.toNat_of_nonneg hnonneg, Int.cast_sub]
    exact_mod_cast hcast
  simpa [hmj, hmsum] using norm_exp_neg_nat_intTupleMatrixOp_le hΘ t m

/-- For $\Theta \in (S_+^n)^N$, the matrix exponential $e^{m \Theta_j}$ converges to $0$ as
$m \to -\infty$ in $\mathbb{Z}$. -/
theorem tendsto_exp_zsmul_atBot_zero {N n : ℕ} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsPosDefTuple Θ) (j : Fin N) :
    Tendsto (fun m : ℤ ↦ NormedSpace.exp (m • Θ j)) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_int : Tendsto ((↑) : ℤ → ℝ) atBot atBot :=
    (tendsto_intCast_atBot_iff (R := ℝ)).mpr tendsto_id
  have h_upper : Tendsto (fun m : ℤ ↦ Real.exp ((m : ℝ) * tupleMinEigenvalue hΘ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| Tendsto.atBot_mul_const (tupleMinEigenvalue_pos hΘ) h_int
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_le_atBot (0 : ℤ)] with m hm
  have hc : 0 ≤ -(m : ℝ) := neg_nonneg.mpr (Int.cast_nonpos.mpr hm)
  have hsmul : m • Θ j = -((-(m : ℝ)) • Θ j) := by
    rw [neg_smul, neg_neg, Int.cast_smul_eq_zsmul]
  rw [hsmul]
  simpa using norm_exp_neg_smul_le hΘ j hc

/-! ### Finite-dimensional distributions, stationarity, self-similarity, and Lamperti -/

/-- Two processes or fields $X$ and $Y$ indexed by $T$ have equal finite-dimensional
distributions ($X \overset{\mathrm{law}}{=} Y$) if all finite joint marginals are identically
distributed. -/
def EqFiniteDimDist {T Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] (X : T → Ω → E) (Y : T → Ω' → E)
    (P : Measure Ω := by volume_tac) (Q : Measure Ω' := by volume_tac) : Prop :=
  ∀ (k : ℕ) (t : Fin k → T),
    IdentDistrib (fun ω (i : Fin k) ↦ X (t i) ω) (fun ω' (i : Fin k) ↦ Y (t i) ω') P Q

theorem eqFiniteDimDist_def {T Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] (X : T → Ω → E) (Y : T → Ω' → E) (P : Measure Ω) (Q : Measure Ω') :
    EqFiniteDimDist X Y P Q =
      ∀ (k : ℕ) (t : Fin k → T),
        IdentDistrib (fun ω (i : Fin k) ↦ X (t i) ω)
          (fun ω' (i : Fin k) ↦ Y (t i) ω') P Q := by rfl

@[simp, grind =]
theorem eqFiniteDimDist_iff {T Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] {X : T → Ω → E} {Y : T → Ω' → E} {P : Measure Ω} {Q : Measure Ω'} :
    EqFiniteDimDist X Y P Q ↔
      ∀ (k : ℕ) (t : Fin k → T),
        IdentDistrib (fun ω (i : Fin k) ↦ X (t i) ω)
          (fun ω' (i : Fin k) ↦ Y (t i) ω') P Q := Iff.rfl

protected theorem EqFiniteDimDist.refl {T Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : T → Ω → E} {P : Measure Ω} (hX : ∀ t, AEMeasurable (X t) P) :
    EqFiniteDimDist X X P P :=
  fun _ t ↦ IdentDistrib.refl (.of_eval fun i ↦ hX (t i))

protected theorem EqFiniteDimDist.symm {T Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {X : T → Ω → E} {Y : T → Ω' → E}
    {P : Measure Ω} {Q : Measure Ω'} (h : EqFiniteDimDist X Y P Q) :
    EqFiniteDimDist Y X Q P :=
  fun k t ↦ (h k t).symm

protected theorem EqFiniteDimDist.trans {T Ω₁ Ω₂ Ω₃ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [MeasurableSpace E]
    {X : T → Ω₁ → E} {Y : T → Ω₂ → E} {Z : T → Ω₃ → E}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P₃ : Measure Ω₃}
    (hXY : EqFiniteDimDist X Y P₁ P₂) (hYZ : EqFiniteDimDist Y Z P₂ P₃) :
    EqFiniteDimDist X Z P₁ P₃ :=
  fun k t ↦ (hXY k t).trans (hYZ k t)

theorem EqFiniteDimDist.identDistrib_eval {T Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {X : T → Ω → E} {Y : T → Ω' → E}
    {P : Measure Ω} {Q : Measure Ω'} (h : EqFiniteDimDist X Y P Q) (t : T) :
    IdentDistrib (X t) (Y t) P Q :=
  (h 1 fun _ ↦ t).comp (measurable_pi_apply 0)

theorem EqFiniteDimDist.aemeasurable_fst {T Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {X : T → Ω → E} {Y : T → Ω' → E}
    {P : Measure Ω} {Q : Measure Ω'} (h : EqFiniteDimDist X Y P Q) (t : T) :
    AEMeasurable (X t) P :=
  (h.identDistrib_eval t).aemeasurable_fst

theorem EqFiniteDimDist.aemeasurable_snd {T Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {X : T → Ω → E} {Y : T → Ω' → E}
    {P : Measure Ω} {Q : Measure Ω'} (h : EqFiniteDimDist X Y P Q) (t : T) :
    AEMeasurable (Y t) Q :=
  (h.identDistrib_eval t).aemeasurable_snd

theorem EqFiniteDimDist.congr {T Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {X X' : T → Ω → E} {Y Y' : T → Ω' → E}
    {P : Measure Ω} {Q : Measure Ω'}
    (hX : ∀ t, X t =ᵐ[P] X' t) (hY : ∀ t, Y t =ᵐ[Q] Y' t)
    (h : EqFiniteDimDist X Y P Q) : EqFiniteDimDist X' Y' P Q := by
  intro k t
  have hX_pi : (fun ω (i : Fin k) ↦ X (t i) ω) =ᵐ[P] (fun ω (i : Fin k) ↦ X' (t i) ω) := by
    filter_upwards [ae_all_iff.mpr fun i : Fin k ↦ hX (t i)] with ω hω
    exact funext hω
  have hY_pi : (fun ω' (i : Fin k) ↦ Y (t i) ω') =ᵐ[Q] (fun ω' (i : Fin k) ↦ Y' (t i) ω') := by
    filter_upwards [ae_all_iff.mpr fun i : Fin k ↦ hY (t i)] with ω' hω'
    exact funext hω'
  exact (IdentDistrib.of_ae_eq (h k t).aemeasurable_fst hX_pi).symm.trans
    ((h k t).trans (IdentDistrib.of_ae_eq (h k t).aemeasurable_snd hY_pi))

/-- Finite-stencil measurable functoriality of `EqFiniteDimDist`: any deterministic family of
measurable operations depending on finitely many index evaluations preserves equality of
finite-dimensional distributions. -/
theorem EqFiniteDimDist.comp_stencil {T T' Ω Ω' E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace F]
    {X : T → Ω → E} {Y : T → Ω' → E} {P : Measure Ω} {Q : Measure Ω'}
    (h : EqFiniteDimDist X Y P Q)
    (S : T' → Type*) [∀ u, Finite (S u)]
    (g : ∀ u : T', S u → T)
    (φ : ∀ u : T', (S u → E) → F) (hφ : ∀ u, Measurable (φ u)) :
    EqFiniteDimDist (fun u ω ↦ φ u (fun s ↦ X (g u s) ω))
      (fun u ω' ↦ φ u (fun s ↦ Y (g u s) ω')) P Q := by
  classical
  intro k u
  let _ : ∀ u, Fintype (S u) := fun u ↦ Fintype.ofFinite (S u)
  let e : Fin (Fintype.card (Σ i : Fin k, S (u i))) ≃ (Σ i : Fin k, S (u i)) :=
    (Fintype.equivFin (Σ i : Fin k, S (u i))).symm
  let m := Fintype.card (Σ i : Fin k, S (u i))
  let t' : Fin m → T := fun r ↦ g (u (e r).1) (e r).2
  let Ψ : (Fin m → E) → (Fin k → F) := fun z i ↦ φ (u i) (fun s ↦ z (e.symm ⟨i, s⟩))
  have hΨ : Measurable Ψ :=
    .of_eval fun i ↦ (hφ (u i)).comp (.of_eval fun s ↦ measurable_pi_apply (e.symm ⟨i, s⟩))
  have h_comp := (h m t').comp hΨ
  have h_lhs : (Ψ ∘ fun ω (r : Fin m) ↦ X (t' r) ω) =
      fun ω (i : Fin k) ↦ φ (u i) (fun s ↦ X (g (u i) s) ω) := by
    funext ω i
    change φ (u i) (fun s ↦ X (t' (e.symm ⟨i, s⟩)) ω) = φ (u i) (fun s ↦ X (g (u i) s) ω)
    congr 1; funext s
    have he := e.apply_symm_apply ⟨i, s⟩
    change X (g (u (e (e.symm ⟨i, s⟩)).1) (e (e.symm ⟨i, s⟩)).2) ω = X (g (u i) s) ω
    rw [he]
  have h_rhs : (Ψ ∘ fun ω' (r : Fin m) ↦ Y (t' r) ω') =
      fun ω' (i : Fin k) ↦ φ (u i) (fun s ↦ Y (g (u i) s) ω') := by
    funext ω' i
    change φ (u i) (fun s ↦ Y (t' (e.symm ⟨i, s⟩)) ω') = φ (u i) (fun s ↦ Y (g (u i) s) ω')
    congr 1; funext s
    have he := e.apply_symm_apply ⟨i, s⟩
    change Y (g (u (e (e.symm ⟨i, s⟩)).1) (e (e.symm ⟨i, s⟩)).2) ω' = Y (g (u i) s) ω'
    rw [he]
  rwa [h_lhs, h_rhs] at h_comp

theorem EqFiniteDimDist.comp_pointwise {T Ω Ω' E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace F]
    {X : T → Ω → E} {Y : T → Ω' → E} {P : Measure Ω} {Q : Measure Ω'}
    (h : EqFiniteDimDist X Y P Q) (ψ : T → E → F) (hψ : ∀ t, Measurable (ψ t)) :
    EqFiniteDimDist (fun t ω ↦ ψ t (X t ω)) (fun t ω' ↦ ψ t (Y t ω')) P Q :=
  h.comp_stencil (fun _ ↦ Unit) (fun t _ ↦ t) (fun t z ↦ ψ t (z ()))
    fun t ↦ (hψ t).comp (measurable_pi_apply ())

theorem EqFiniteDimDist.comp_index {T T' Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E]
    {X : T → Ω → E} {Y : T → Ω' → E} {P : Measure Ω} {Q : Measure Ω'}
    (h : EqFiniteDimDist X Y P Q) (f : T' → T) :
    EqFiniteDimDist (fun u ω ↦ X (f u) ω) (fun u ω' ↦ Y (f u) ω') P Q :=
  h.comp_stencil (fun _ ↦ Unit) (fun u _ ↦ f u) (fun _ z ↦ z ())
    fun _ ↦ measurable_pi_apply ()

/-- Strict stationarity of a discrete $n$-variate field $X = (X_t)_{t \in \mathbb{Z}^N}$:
$(X_{t+s})_{t \in \mathbb{Z}^N} \overset{\mathrm{law}}{=} (X_t)_{t \in \mathbb{Z}^N}$ for every
shift $s \in \mathbb{Z}^N$. -/
def IsStationaryField {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (P : Measure Ω := by volume_tac) : Prop :=
  ∀ s : Fin N → ℤ, EqFiniteDimDist (fun t ω ↦ X (t + s) ω) X P P

theorem isStationaryField_def {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω) :
    IsStationaryField X P =
      ∀ s : Fin N → ℤ, EqFiniteDimDist (fun t ω ↦ X (t + s) ω) X P P := by rfl

@[simp, grind =]
theorem isStationaryField_iff {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} :
    IsStationaryField X P ↔
      ∀ s : Fin N → ℤ, EqFiniteDimDist (fun t ω ↦ X (t + s) ω) X P P := Iff.rfl

theorem IsStationaryField.aemeasurable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hX : IsStationaryField X P) (t : Fin N → ℤ) : AEMeasurable (X t) P :=
  (hX 0).aemeasurable_snd t

theorem IsStationaryField.aestronglyMeasurable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hX : IsStationaryField X P) (t : Fin N → ℤ) : AEStronglyMeasurable (X t) P :=
  (hX.aemeasurable t).aestronglyMeasurable

theorem IsStationaryField.identDistrib_add {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hX : IsStationaryField X P) (t s : Fin N → ℤ) :
    IdentDistrib (X (t + s)) (X t) P P :=
  (hX s).identDistrib_eval t

theorem IsStationaryField.identDistrib_eval {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hX : IsStationaryField X P) (t s : Fin N → ℤ) :
    IdentDistrib (X t) (X s) P P := by
  simpa [add_sub_cancel] using hX.identDistrib_add s (t - s)

theorem IsStationaryField.congr {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X X' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (h : ∀ t, X t =ᵐ[P] X' t) (hX : IsStationaryField X P) : IsStationaryField X' P :=
  fun s ↦ (hX s).congr (fun t ↦ h (t + s)) h

/-- Discrete $\Theta$-self-similarity of an $n$-variate field $Y = (Y_{e^t})_{t \in \mathbb{Z}^N}$:
$(Y_{e^{t+s}})_{t \in \mathbb{Z}^N} \overset{\mathrm{law}}{=}
(e^{s \ast \Theta} Y_{e^t})_{t \in \mathbb{Z}^N}$ for every $s \in \mathbb{Z}^N$. -/
def IsThetaSelfSimilar {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (P : Measure Ω := by volume_tac) : Prop :=
  ∀ s : Fin N → ℤ, EqFiniteDimDist (fun t ω ↦ Y (t + s) ω)
    (fun t ω ↦ (NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin (Y t ω)) P P

theorem isThetaSelfSimilar_def {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω) :
    IsThetaSelfSimilar Θ Y P =
      ∀ s : Fin N → ℤ, EqFiniteDimDist (fun t ω ↦ Y (t + s) ω)
        (fun t ω ↦ (NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin (Y t ω)) P P := by rfl

@[simp, grind =]
theorem isThetaSelfSimilar_iff {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} :
    IsThetaSelfSimilar Θ Y P ↔
      ∀ s : Fin N → ℤ, EqFiniteDimDist (fun t ω ↦ Y (t + s) ω)
        (fun t ω ↦ (NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin (Y t ω)) P P := Iff.rfl

theorem IsThetaSelfSimilar.aemeasurable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hY : IsThetaSelfSimilar Θ Y P) (t : Fin N → ℤ) : AEMeasurable (Y t) P := by
  simpa using (hY 0).aemeasurable_fst t

theorem IsThetaSelfSimilar.aestronglyMeasurable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hY : IsThetaSelfSimilar Θ Y P) (t : Fin N → ℤ) : AEStronglyMeasurable (Y t) P :=
  (hY.aemeasurable t).aestronglyMeasurable

theorem IsThetaSelfSimilar.identDistrib_add {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hY : IsThetaSelfSimilar Θ Y P) (t s : Fin N → ℤ) :
    IdentDistrib (Y (t + s))
      (fun ω ↦ (NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin (Y t ω)) P P :=
  (hY s).identDistrib_eval t

theorem IsThetaSelfSimilar.congr {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y Y' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (h : ∀ t, Y t =ᵐ[P] Y' t) (hY : IsThetaSelfSimilar Θ Y P) :
    IsThetaSelfSimilar Θ Y' P := by
  intro s
  refine (hY s).congr (fun t ↦ h (t + s)) fun t ↦ ?_
  filter_upwards [h t] with ω hω
  rw [hω]

/-- Single-coordinate scaling law of a $\Theta$-self-similar field along coordinate $j$ by
$m \in \mathbb{Z}$. -/
theorem IsThetaSelfSimilar.single_coord {N n : ℕ} [DecidableEq (Fin N)]
    {Ω : Type*} [MeasurableSpace Ω] {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hY : IsThetaSelfSimilar Θ Y P) (j : Fin N) (m : ℤ) :
    EqFiniteDimDist (fun t ω ↦ Y (Function.update t j (t j + m)) ω)
      (fun t ω ↦ (NormedSpace.exp (m • Θ j)).toEuclideanLin (Y t ω)) P P := by
  have hupd (t : Fin N → ℤ) : Function.update t j (t j + m) = t + Pi.single j m := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]
  simpa [hupd, intTupleMatrixOp_single] using hY (Pi.single j m)

/-- Matrix power $a^M = \exp((\ln a) M)$ for positive real scaling parameters $a > 0$. -/
noncomputable def matrixPosPow {n : ℕ} (a : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (Real.log a • M)

theorem matrixPosPow_def {n : ℕ} (a : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixPosPow a M = NormedSpace.exp (Real.log a • M) := by rfl

@[simp]
theorem matrixPosPow_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixPosPow 1 M = 1 := by simp [matrixPosPow]

@[simp]
theorem matrixPosPow_exp {n : ℕ} (x : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixPosPow (Real.exp x) M = NormedSpace.exp (x • M) := by simp [matrixPosPow]

/-- Continuous-parameter multi-operator self-similarity on $(0, \infty)^N$:
$(Y_{a_1 r_1, \dots, a_N r_N})_{r \in (0, \infty)^N} \overset{\mathrm{law}}{=}
a_1^{\Theta_1} \cdots a_N^{\Theta_N} (Y_r)_{r \in (0, \infty)^N}$ for all $a \in (0, \infty)^N$. -/
def IsContMultiSelfSimilar {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y_cont : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (P : Measure Ω := by volume_tac) : Prop :=
  ∀ a : {x : Fin N → ℝ // ∀ j, 0 < x j},
    EqFiniteDimDist
      (fun (r : {x : Fin N → ℝ // ∀ j, 0 < x j}) ω ↦ Y_cont (fun j ↦ a.1 j * r.1 j) ω)
      (fun (r : {x : Fin N → ℝ // ∀ j, 0 < x j}) ω ↦
        (((List.finRange N).map fun j ↦
          matrixPosPow (a.1 j) (Θ j)).prod).toEuclideanLin (Y_cont r.1 ω)) P P

theorem isContMultiSelfSimilar_def {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y_cont : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω) :
    IsContMultiSelfSimilar Θ Y_cont P =
      ∀ a : {x : Fin N → ℝ // ∀ j, 0 < x j},
        EqFiniteDimDist
          (fun (r : {x : Fin N → ℝ // ∀ j, 0 < x j}) ω ↦ Y_cont (fun j ↦ a.1 j * r.1 j) ω)
          (fun (r : {x : Fin N → ℝ // ∀ j, 0 < x j}) ω ↦
            (((List.finRange N).map fun j ↦
              matrixPosPow (a.1 j) (Θ j)).prod).toEuclideanLin (Y_cont r.1 ω)) P P := by rfl

@[simp, grind =]
theorem isContMultiSelfSimilar_iff {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y_cont : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} :
    IsContMultiSelfSimilar Θ Y_cont P ↔
      ∀ a : {x : Fin N → ℝ // ∀ j, 0 < x j},
        EqFiniteDimDist
          (fun (r : {x : Fin N → ℝ // ∀ j, 0 < x j}) ω ↦ Y_cont (fun j ↦ a.1 j * r.1 j) ω)
          (fun (r : {x : Fin N → ℝ // ∀ j, 0 < x j}) ω ↦
            (((List.finRange N).map fun j ↦
              matrixPosPow (a.1 j) (Θ j)).prod).toEuclideanLin (Y_cont r.1 ω)) P P := Iff.rfl

/-- Exponential-clock sampling $(Y_{e^{t_1}, \dots, e^{t_N}})_{t \in \mathbb{Z}^N}$ of a
continuous-parameter field $(Y_r)_{r \in \mathbb{R}^N}$. -/
noncomputable def expClockField {N n : ℕ} {Ω : Type*}
    (Y_cont : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  Y_cont (fun j ↦ Real.exp (t j)) ω

theorem expClockField_def {N n : ℕ} {Ω : Type*}
    (Y_cont : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    expClockField Y_cont t ω = Y_cont (fun j ↦ Real.exp (t j)) ω := by rfl

@[simp]
theorem expClockField_apply {N n : ℕ} {Ω : Type*}
    (Y_cont : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    expClockField Y_cont t ω = Y_cont (fun j ↦ Real.exp (t j)) ω := by rfl

private theorem list_prod_exp_of_commute {N n : ℕ} (f : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ j k : Fin N, Commute (f j) (f k)) (l : List (Fin N)) :
    (l.map fun j ↦ NormedSpace.exp (f j)).prod =
      NormedSpace.exp ((l.map f).sum) := by
  induction l with
  | nil => simp [NormedSpace.exp_zero]
  | cons j tl ih =>
    have hc : Commute (f j) (tl.map f).sum := by
      clear ih
      induction tl with
      | nil => simp
      | cons k tl' ih' =>
        rw [List.map_cons, List.sum_cons]
        exact (hcomm j k).add_right ih'
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, ih]
    exact (exp_add_of_commute _ _ hc).symm

/-- Sampling a continuous-parameter multi-operator self-similar field along exponential clocks
$r_j = e^{t_j}$ produces a discrete $\Theta$-self-similar field when $\Theta \in (S_+^n)^N_c$. -/
theorem IsContMultiSelfSimilar.isThetaSelfSimilar_expClockField {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y_cont : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hΘ : IsCommPosDefTuple Θ) (hY : IsContMultiSelfSimilar Θ Y_cont P) :
    IsThetaSelfSimilar Θ (expClockField Y_cont) P := by
  intro s
  let a : {x : Fin N → ℝ // ∀ j, 0 < x j} :=
    ⟨fun j ↦ Real.exp (s j), fun j ↦ Real.exp_pos _⟩
  let f : (Fin N → ℤ) → {x : Fin N → ℝ // ∀ j, 0 < x j} :=
    fun t ↦ ⟨fun j ↦ Real.exp (t j), fun j ↦ Real.exp_pos _⟩
  have hpull := (hY a).comp_index f
  have hprod : ((List.finRange N).map fun j ↦ matrixPosPow (a.1 j) (Θ j)).prod =
      NormedSpace.exp (intTupleMatrixOp s Θ) := by
    have hl := list_prod_exp_of_commute (fun j ↦ (s j : ℝ) • Θ j)
      (fun j k ↦ (hΘ.commute j k).smul_left _ |>.smul_right _) (List.finRange N)
    simp only [a, matrixPosPow_exp]
    rw [hl, intTupleMatrixOp_eq_sum_real_smul, Fin.sum_univ_def]
  have hlhs : (fun (t : Fin N → ℤ) ω ↦ Y_cont (fun j ↦ a.1 j * (f t).1 j) ω) =
      fun t ω ↦ expClockField Y_cont (t + s) ω := by
    funext t ω
    have harg : (fun j : Fin N ↦ a.1 j * (f t).1 j) = fun j ↦ Real.exp ((t + s) j) := by
      funext j
      simp only [a, f, Pi.add_apply, Int.cast_add, Real.exp_add, mul_comm]
    rw [harg, expClockField_apply]
  simpa [hlhs, hprod, f, expClockField_apply] using hpull

/-- Diagonal specialization of continuous multi-operator scaling: when
$\Theta_j = \mathrm{diag}(d_j)$ and $a_j > 0$, the product $a_1^{\Theta_1} \cdots a_N^{\Theta_N}$
is $\mathrm{diag}(\prod_{j=1}^N a_j^{d_{j,k}})$. -/
theorem list_prod_matrixPosPow_diagonal {N n : ℕ} {a : Fin N → ℝ} (ha : ∀ j, 0 < a j)
    (d : Fin N → Fin n → ℝ) :
    ((List.finRange N).map fun j ↦ matrixPosPow (a j) (diagonal (d j))).prod =
      diagonal (fun k ↦ ∏ j : Fin N, (a j) ^ (d j k)) := by
  have hl := list_prod_exp_of_commute (fun j ↦ Real.log (a j) • diagonal (d j))
    (fun j k ↦ by
      rw [commute_iff_eq]
      ext i l
      by_cases hil : i = l
      · subst hil; simp [mul_comm, mul_left_comm, mul_assoc]
      · simp [diagonal_apply_ne _ hil])
    (List.finRange N)
  simp only [matrixPosPow_def]
  rw [hl, ← Fin.sum_univ_def]
  have hsum_diag : (∑ j : Fin N, Real.log (a j) • diagonal (d j)) =
      diagonal (fun k ↦ ∑ j : Fin N, Real.log (a j) * d j k) := by
    ext i k
    rw [Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [diagonal_apply_ne _ hik]
  rw [hsum_diag, exp_diagonal]
  congr 1; ext k
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_def_of_pos (ha j) (d j k)).symm

/-- The generalized Lamperti transformation
$(\mathcal{L}_\Theta X)_{e^t} = e^{t \ast \Theta} X_t$. -/
noncomputable def lamperti {N n : ℕ} {Ω : Type*} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (NormedSpace.exp (intTupleMatrixOp t Θ)).toEuclideanLin (X t ω)

/-- The inverse generalized Lamperti transformation
$(\mathcal{L}_\Theta^{-1} Y)_t = e^{-t \ast \Theta} Y_{e^t}$. -/
noncomputable def lampertiInv {N n : ℕ} {Ω : Type*} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin (Y t ω)

theorem lamperti_def {N n : ℕ} {Ω : Type*} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    lamperti Θ X t ω = (NormedSpace.exp (intTupleMatrixOp t Θ)).toEuclideanLin (X t ω) := by rfl

theorem lampertiInv_def {N n : ℕ} {Ω : Type*} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    lampertiInv Θ Y t ω =
      (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin (Y t ω) := by rfl

@[simp]
theorem lamperti_apply {N n : ℕ} {Ω : Type*} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    lamperti Θ X t ω = (NormedSpace.exp (intTupleMatrixOp t Θ)).toEuclideanLin (X t ω) := by rfl

@[simp]
theorem lampertiInv_apply {N n : ℕ} {Ω : Type*} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    lampertiInv Θ Y t ω =
      (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin (Y t ω) := by rfl

@[simp]
theorem lampertiInv_lamperti {N n : ℕ} {Ω : Type*} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    lampertiInv Θ (lamperti Θ X) = X := by
  ext t ω; simp

@[simp]
theorem lamperti_lampertiInv {N n : ℕ} {Ω : Type*} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    lamperti Θ (lampertiInv Θ Y) = Y := by
  ext t ω; simp

theorem AEMeasurable.lamperti {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {t : Fin N → ℤ}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (hX : AEMeasurable (X t) P) :
    AEMeasurable (Papers.arxiv_2401_09909.lamperti Θ X t) P :=
  (toEuclideanCLM (𝕜 := ℝ)
    (NormedSpace.exp (intTupleMatrixOp t Θ))).continuous.measurable.comp_aemeasurable hX

theorem AEMeasurable.lampertiInv {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {t : Fin N → ℤ}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (hY : AEMeasurable (Y t) P) :
    AEMeasurable (Papers.arxiv_2401_09909.lampertiInv Θ Y t) P :=
  (toEuclideanCLM (𝕜 := ℝ)
    (NormedSpace.exp (-intTupleMatrixOp t Θ))).continuous.measurable.comp_aemeasurable hY

theorem EqFiniteDimDist.lamperti {N n : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    {X' : (Fin N → ℤ) → Ω' → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} {Q : Measure Ω'}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (h : EqFiniteDimDist X X' P Q) :
    EqFiniteDimDist (Papers.arxiv_2401_09909.lamperti Θ X)
      (Papers.arxiv_2401_09909.lamperti Θ X') P Q :=
  h.comp_pointwise
    (fun t ↦ ⇑(toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (intTupleMatrixOp t Θ))))
    fun t ↦ (toEuclideanCLM (𝕜 := ℝ)
      (NormedSpace.exp (intTupleMatrixOp t Θ))).continuous.measurable

theorem EqFiniteDimDist.lampertiInv {N n : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    {Y' : (Fin N → ℤ) → Ω' → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} {Q : Measure Ω'}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (h : EqFiniteDimDist Y Y' P Q) :
    EqFiniteDimDist (Papers.arxiv_2401_09909.lampertiInv Θ Y)
      (Papers.arxiv_2401_09909.lampertiInv Θ Y') P Q :=
  h.comp_pointwise
    (fun t ↦ ⇑(toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (-intTupleMatrixOp t Θ))))
    fun t ↦ (toEuclideanCLM (𝕜 := ℝ)
      (NormedSpace.exp (-intTupleMatrixOp t Θ))).continuous.measurable

/-- If $\Theta \in (S_+^n)^N_c$ and $X$ is strictly stationary, then $\mathcal{L}_\Theta X$ is
$\Theta$-self-similar. -/
theorem IsStationaryField.lamperti {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hΘ : IsCommPosDefTuple Θ) (hX : IsStationaryField X P) :
    IsThetaSelfSimilar Θ (Papers.arxiv_2401_09909.lamperti Θ X) P := by
  intro s
  have hcomp := (hX s).comp_pointwise
    (fun t ↦ ⇑(toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (intTupleMatrixOp (t + s) Θ))))
    fun t ↦ (toEuclideanCLM (𝕜 := ℝ)
      (NormedSpace.exp (intTupleMatrixOp (t + s) Θ))).continuous.measurable
  have hlhs : (fun (t : Fin N → ℤ) ω ↦
      (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (intTupleMatrixOp (t + s) Θ))) (X (t + s) ω)) =
      fun t ω ↦ Papers.arxiv_2401_09909.lamperti Θ X (t + s) ω := by
    funext t ω; simp
  have hrhs : (fun (t : Fin N → ℤ) ω ↦
      (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (intTupleMatrixOp (t + s) Θ))) (X t ω)) =
      fun t ω ↦ (NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin
        (Papers.arxiv_2401_09909.lamperti Θ X t ω) := by
    funext t ω
    rw [toEuclideanCLM_apply, hΘ.exp_intTupleMatrixOp_add t s]
    simp [toEuclideanLin, toLpLin_mul_same]
  rwa [hlhs, hrhs] at hcomp

/-- If $\Theta \in (S_+^n)^N_c$ and $Y$ is $\Theta$-self-similar, then
$\mathcal{L}_\Theta^{-1} Y$ is strictly stationary. -/
theorem IsThetaSelfSimilar.lampertiInv {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hΘ : IsCommPosDefTuple Θ) (hY : IsThetaSelfSimilar Θ Y P) :
    IsStationaryField (Papers.arxiv_2401_09909.lampertiInv Θ Y) P := by
  intro s
  have hcomp := (hY s).comp_pointwise
    (fun t ↦ ⇑(toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (-intTupleMatrixOp (t + s) Θ))))
    fun t ↦ (toEuclideanCLM (𝕜 := ℝ)
      (NormedSpace.exp (-intTupleMatrixOp (t + s) Θ))).continuous.measurable
  have hlhs : (fun (t : Fin N → ℤ) ω ↦
      (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (-intTupleMatrixOp (t + s) Θ))) (Y (t + s) ω)) =
      fun t ω ↦ Papers.arxiv_2401_09909.lampertiInv Θ Y (t + s) ω := by
    funext t ω; simp
  have hrhs : (fun (t : Fin N → ℤ) ω ↦
      (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (-intTupleMatrixOp (t + s) Θ)))
        ((NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin (Y t ω))) =
      Papers.arxiv_2401_09909.lampertiInv Θ Y := by
    funext t ω
    rw [toEuclideanCLM_apply, hΘ.exp_neg_intTupleMatrixOp_add t s, toEuclideanLin,
      ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc,
      exp_neg_intTupleMatrixOp_mul_exp, Matrix.mul_one, lampertiInv_apply]
  rwa [hlhs, hrhs] at hcomp

/-- Bijective Lamperti correspondence between strictly stationary fields and $\Theta$-self-similar
fields for $\Theta \in (S_+^n)^N_c$. -/
theorem lamperti_bijection {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    (P : Measure Ω := by volume_tac) :
    (∀ X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsStationaryField X P → IsThetaSelfSimilar Θ (lamperti Θ X) P) ∧
    (∀ Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsThetaSelfSimilar Θ Y P → IsStationaryField (lampertiInv Θ Y) P) ∧
    (∀ X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsStationaryField X P → lampertiInv Θ (lamperti Θ X) = X) ∧
    (∀ Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsThetaSelfSimilar Θ Y P → lamperti Θ (lampertiInv Θ Y) = Y) :=
  ⟨fun _ hX ↦ hX.lamperti hΘ, fun _ hY ↦ hY.lampertiInv hΘ,
   fun X _ ↦ lampertiInv_lamperti Θ X, fun Y _ ↦ lamperti_lampertiInv Θ Y⟩

/-- Bundled equivalence `lampertiEquiv` between strictly stationary fields and
$\Theta$-self-similar fields for $\Theta \in (S_+^n)^N_c$. -/
noncomputable def lampertiEquiv {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    (P : Measure Ω := by volume_tac) :
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n) // IsStationaryField X P} ≃
      {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n) // IsThetaSelfSimilar Θ Y P} where
  toFun X := ⟨lamperti Θ X.1, X.2.lamperti hΘ⟩
  invFun Y := ⟨lampertiInv Θ Y.1, Y.2.lampertiInv hΘ⟩
  left_inv X := Subtype.ext (lampertiInv_lamperti Θ X.1)
  right_inv Y := Subtype.ext (lamperti_lampertiInv Θ Y.1)

@[simp]
theorem lampertiEquiv_apply {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ) (P : Measure Ω)
    (X : {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n) // IsStationaryField X P}) :
    (lampertiEquiv hΘ P X).1 = lamperti Θ X.1 := by rfl

@[simp]
theorem lampertiEquiv_symm_apply {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ) (P : Measure Ω)
    (Y : {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n) // IsThetaSelfSimilar Θ Y P}) :
    ((lampertiEquiv hΘ P).symm Y).1 = lampertiInv Θ Y.1 := by rfl

end Papers.arxiv_2401_09909
