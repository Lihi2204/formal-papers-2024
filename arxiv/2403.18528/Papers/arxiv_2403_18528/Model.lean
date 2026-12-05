module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Cui, Jianjun Gao, Lingjie Kong,
   "Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative
   Noise", arXiv:2403.18528, https://arxiv.org/abs/2403.18528. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.Probability.Filtering.KalmanRecursion
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Limited Attention Multiplicative-Noise LQ Problem Setup and Kalman Operators

Model parameters, stage quadratic forms, attention budget simplex, Kalman signal/filtering
operators, continuity of posterior covariances (including the zero-attention boundary), and the
univariate entropy-reduction and posterior-variance identities from Section 2 of Cui, Gao, and
Kong (`arXiv:2403.18528`).

## Main declarations

- `Papers.arxiv_2403_18528.stageCostMatrix`, `Papers.arxiv_2403_18528.AttentionLQProblem`:
  stage cost block matrix $\bm{B}_t$ and the full finite-horizon factor-driven LQ problem with
  limited attention allocation.
- `Papers.arxiv_2403_18528.attentionSimplex`, `Papers.arxiv_2403_18528.unitAttentionSimplex`:
  attention budget simplex $\{\bm{\lambda} \ge 0 : \bm{\lambda}^\top \mathbf{1} \le \Lambda\}$ and
  its compactness and scaling properties.
- `Papers.arxiv_2403_18528.signalObsMat`, `Papers.arxiv_2403_18528.signalBaseCov`,
  `Papers.arxiv_2403_18528.signalNoiseCov`, `Papers.arxiv_2403_18528.postFactorCov`,
  `Papers.arxiv_2403_18528.postReturnCov`, `Papers.arxiv_2403_18528.postFactorMean`,
  `Papers.arxiv_2403_18528.postReturnMean`: normalized and standard-form Kalman filtering updates
  agreeing identically with the raw-signal $\bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t)$ update on
  $\bm{\lambda}_t > 0$ and extending continuously to $\lambda_{j,t} = 0$.
- `Papers.arxiv_2403_18528.scalar_posterior_var_eq_mul_exp_neg`,
  `Papers.arxiv_2403_18528.diffEntropy_factor_sub_post`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.diffEntropy_factor_coord_sub_post`: univariate
  posterior variance $\sigma_{\eta_j}^2 e^{-\lambda_{j,t}\theta_j}$ and differential entropy
  reduction $H(f_{j,t+1}) - H(f_{j,t+1} \mid s_{j,t+}(\lambda_{j,t})) =
  \frac{1}{2}\lambda_{j,t}\theta_j$.

## Source correspondence

- Section 2 (`MMV_learning_one_column.tex`, lines 66–117), problems $(P_C)$ and $(P_{AC})$ and
  attention simplex: `stageCostMatrix`, `AttentionLQProblem`, `attentionSimplex`,
  `unitAttentionSimplex`.
- Section 2, Footnote 1 (lines 95–99): `scalar_posterior_var_eq_mul_exp_neg`,
  `diffEntropy_factor_sub_post`, `AttentionLQProblem.diffEntropy_factor_coord_sub_post`.
- Section 2, prior and Kalman-filtered posterior moments (lines 131–150): `priorFactorMean`,
  `priorReturnMean`, `priorReturnCov`, `postFactorMean`, `postFactorCov`, `postReturnMean`,
  `postReturnCov`, `postFactorCov_eq_paper`, `postFactorMean_eq_paper`,
  `postReturnCov_eq_paper`, `postReturnMean_eq_paper`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder

namespace Papers.arxiv_2403_18528

section StageCostAndProblem

/-- Block quadratic stage cost matrix
$\bm{B}_t = \begin{pmatrix} \bm{A}_t & \bm{p}_t \\ \bm{p}_t^\top & q_t \end{pmatrix}$
on `Fin n ⊕ Unit`. -/
def stageCostMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (q : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (Matrix.of fun i _ ↦ p i) (Matrix.of fun _ j ↦ p j)
    (Matrix.of fun _ _ ↦ q)

/-- Definitional unfolding of `stageCostMatrix`. -/
lemma stageCostMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (q : ℝ) :
    stageCostMatrix A p q =
      Matrix.fromBlocks A (Matrix.of fun i _ ↦ p i) (Matrix.of fun _ j ↦ p j)
        (Matrix.of fun _ _ ↦ q) :=
  rfl

/-- Evaluation of the quadratic form induced by `stageCostMatrix A p q`. -/
theorem dotProduct_stageCostMatrix_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (q : ℝ) (u : Fin n → ℝ) (x : ℝ) :
    Sum.elim u (fun _ ↦ x) ⬝ᵥ (stageCostMatrix A p q *ᵥ Sum.elim u (fun _ ↦ x)) =
      u ⬝ᵥ (A *ᵥ u) + 2 * (u ⬝ᵥ p) * x + q * x ^ 2 := by
  simp only [stageCostMatrix_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  have hcross1 : ∑ i : Fin n, u i * (∑ j : Fin n, A i j * u j + p i * x) =
      (∑ i : Fin n, u i * ∑ j : Fin n, A i j * u j) + (∑ i : Fin n, u i * p i) * x := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    congr 1
    rw [Finset.sum_mul]
  have hcross2 : x * (∑ j : Fin n, p j * u j + q * x) =
      (∑ i : Fin n, u i * p i) * x + q * x ^ 2 := by
    have hpu : ∑ j : Fin n, p j * u j = ∑ i : Fin n, u i * p i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hpu]; ring
  rw [hcross1, hcross2]; ring

/-- Symmetry of `A` from `stageCostMatrix A p q` being positive semidefinite. -/
lemma isSymm_left_of_posSemidef_stageCostMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → ℝ} {q : ℝ} (hB : (stageCostMatrix A p q).PosSemidef) : A.IsSymm := by
  have hsub : (stageCostMatrix A p q).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
  rw [← hsub]
  exact (hB.submatrix Sum.inl).isHermitian.isSymm

/-- Positive semidefiniteness of `A` from `stageCostMatrix A p q` being positive semidefinite. -/
lemma posSemidef_left_of_posSemidef_stageCostMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → ℝ} {q : ℝ} (hB : (stageCostMatrix A p q).PosSemidef) : A.PosSemidef := by
  have hsub : (stageCostMatrix A p q).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
  rw [← hsub]
  exact hB.submatrix Sum.inl

/-- Nonnegativity of `q` from `stageCostMatrix A p q` being positive semidefinite. -/
lemma nonneg_right_of_posSemidef_stageCostMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → ℝ} {q : ℝ} (hB : (stageCostMatrix A p q).PosSemidef) : 0 ≤ q := by
  have hq : (stageCostMatrix A p q).submatrix (Sum.inr : Unit → Fin n ⊕ Unit) Sum.inr =
      Matrix.of fun _ _ ↦ q := by ext i j; rfl
  have hpsd := hB.submatrix (Sum.inr : Unit → Fin n ⊕ Unit)
  rw [hq] at hpsd
  have hdot := hpsd.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec] using hdot

/-- Complete specification of the finite-horizon stochastic LQ control problem with multiplicative
factor-driven noise and limited attention allocation $(P_{AC})$. -/
structure AttentionLQProblem (n k T : ℕ) where
  /-- Risk-free / state growth scalars $a_{t+1} > 0$ indexed by `t : Fin T`. -/
  a : Fin T → ℝ
  /-- Control quadratic cost matrices $\bm{A}_t$ indexed by `t : Fin T`. -/
  A : Fin T → Matrix (Fin n) (Fin n) ℝ
  /-- Cross state-control cost vectors $\bm{p}_t$ indexed by `t : Fin T`. -/
  p : Fin T → Fin n → ℝ
  /-- State quadratic cost weights $q_t \ge 0$ indexed by `t : Fin T`. -/
  q : Fin T → ℝ
  /-- Terminal state quadratic cost weight $q_T > 0$. -/
  qT : ℝ
  /-- Return intercept vector $\bm{c} \in \mathbb{R}^n$. -/
  c : Fin n → ℝ
  /-- Factor loading matrix $\bm{D} \in \mathbb{R}^{n \times k}$. -/
  D : Matrix (Fin n) (Fin k) ℝ
  /-- Factor mean-reversion matrix $\bm{\Phi} \in \mathbb{R}^{k \times k}$. -/
  phi : Matrix (Fin k) (Fin k) ℝ
  /-- Idiosyncratic return noise covariance $\bm{\Sigma}_{\bm{\epsilon}}$. -/
  sigmaEps : Matrix (Fin n) (Fin n) ℝ
  /-- Factor innovation covariance $\bm{\Sigma}_{\bm{\eta}}$. -/
  sigmaEta : Matrix (Fin k) (Fin k) ℝ
  /-- Factor attention-processing efficiency parameters $\theta_j > 0$. -/
  theta : Fin k → ℝ
  /-- Initial state $x_0 \in \mathbb{R}$. -/
  x0 : ℝ
  /-- Initial attention capacity $\Lambda_0 \ge 0$. -/
  lambda0 : ℝ
  /-- Initial factor realization $\bm{f}_0 \in \mathbb{R}^k$. -/
  f0 : Fin k → ℝ
  /-- Positivity $a_{t+1} > 0$. -/
  a_pos : ∀ t, 0 < a t
  /-- Joint positive semidefiniteness of $\bm{B}_t$. -/
  B_posSemidef : ∀ t, (stageCostMatrix (A t) (p t) (q t)).PosSemidef
  /-- Strict positivity of terminal cost weight $q_T > 0$. -/
  qT_pos : 0 < qT
  /-- Positive semidefiniteness of $\bm{\Sigma}_{\bm{\epsilon}}$. -/
  sigmaEps_posSemidef : sigmaEps.PosSemidef
  /-- Positive semidefiniteness of $\bm{\Sigma}_{\bm{\eta}}$. -/
  sigmaEta_posSemidef : sigmaEta.PosSemidef
  /-- Strict positivity of diagonal factor innovation variances $\sigma_{\eta_j}^2 > 0$. -/
  sigmaEta_diag_pos : ∀ j, 0 < sigmaEta j j
  /-- Strict positivity of attention efficiency parameters $\theta_j > 0$. -/
  theta_pos : ∀ j, 0 < theta j
  /-- Nonnegativity of initial attention resource $\Lambda_0 \ge 0$. -/
  lambda0_nonneg : 0 ≤ lambda0

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Positive semidefiniteness of $\bm{A}_t$ implied by $\bm{B}_t \succeq 0$. -/
lemma A_posSemidef (t : Fin T) : (P.A t).PosSemidef :=
  posSemidef_left_of_posSemidef_stageCostMatrix (P.B_posSemidef t)

/-- Symmetry of $\bm{A}_t$ implied by $\bm{B}_t \succeq 0$. -/
lemma A_isSymm (t : Fin T) : (P.A t).IsSymm :=
  isSymm_left_of_posSemidef_stageCostMatrix (P.B_posSemidef t)

/-- Nonnegativity of $q_t$ implied by $\bm{B}_t \succeq 0$. -/
lemma q_nonneg (t : Fin T) : 0 ≤ P.q t :=
  nonneg_right_of_posSemidef_stageCostMatrix (P.B_posSemidef t)

/-- Stage cost value $\begin{pmatrix} \bm{u} & x \end{pmatrix} \bm{B}_t
\begin{pmatrix} \bm{u} \\ x \end{pmatrix}$. -/
def stageCost (t : Fin T) (u : Fin n → ℝ) (x : ℝ) : ℝ :=
  u ⬝ᵥ (P.A t *ᵥ u) + 2 * (u ⬝ᵥ P.p t) * x + P.q t * x ^ 2

/-- Definitional unfolding of `stageCost`. -/
lemma stageCost_def (t : Fin T) (u : Fin n → ℝ) (x : ℝ) :
    P.stageCost t u x = u ⬝ᵥ (P.A t *ᵥ u) + 2 * (u ⬝ᵥ P.p t) * x + P.q t * x ^ 2 :=
  rfl

/-- Equivalence between `stageCost` and the block quadratic form `stageCostMatrix`. -/
lemma stageCost_eq_dotProduct (t : Fin T) (u : Fin n → ℝ) (x : ℝ) :
    P.stageCost t u x =
      Sum.elim u (fun _ ↦ x) ⬝ᵥ
        (stageCostMatrix (P.A t) (P.p t) (P.q t) *ᵥ Sum.elim u (fun _ ↦ x)) :=
  (dotProduct_stageCostMatrix_mulVec (P.A t) (P.p t) (P.q t) u x).symm

/-- Nonnegativity of `stageCost` from $\bm{B}_t \succeq 0$. -/
lemma stageCost_nonneg (t : Fin T) (u : Fin n → ℝ) (x : ℝ) : 0 ≤ P.stageCost t u x := by
  rw [P.stageCost_eq_dotProduct]
  simpa only [star_trivial] using
    (P.B_posSemidef t).dotProduct_mulVec_nonneg (Sum.elim u (fun _ ↦ x))

end AttentionLQProblem

end StageCostAndProblem

section AttentionSimplex

/-- The feasible attention-allocation simplex
$\{\bm{\lambda} \in \mathbb{R}_+^k : \sum_{j=1}^k \lambda_j \le \Lambda\}$. -/
def attentionSimplex (k : ℕ) (Λ : ℝ) : Set (Fin k → ℝ) :=
  {lam | (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j) ≤ Λ}

/-- The unit attention-allocation simplex $\{\tilde{\bm{\lambda}} \in \mathbb{R}_+^k :
\sum_{j=1}^k \tilde{\lambda}_j \le 1\}$. -/
def unitAttentionSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  attentionSimplex k 1

/-- Definitional characterization of `attentionSimplex`. -/
@[simp, grind =]
lemma mem_attentionSimplex_iff {k : ℕ} {Λ : ℝ} {lam : Fin k → ℝ} :
    lam ∈ attentionSimplex k Λ ↔ (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j) ≤ Λ :=
  Iff.rfl

/-- Definitional characterization of `unitAttentionSimplex`. -/
@[simp, grind =]
lemma mem_unitAttentionSimplex_iff {k : ℕ} {lam : Fin k → ℝ} :
    lam ∈ unitAttentionSimplex k ↔ (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j) ≤ 1 :=
  Iff.rfl

/-- Zero attention allocation lies in `attentionSimplex k Λ` whenever `0 ≤ Λ`. -/
lemma zero_mem_attentionSimplex {k : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (0 : Fin k → ℝ) ∈ attentionSimplex k Λ :=
  ⟨fun _ ↦ le_rfl, by simpa using hΛ⟩

/-- Nonemptiness of `attentionSimplex k Λ` for `0 ≤ Λ`. -/
lemma nonempty_attentionSimplex {k : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (attentionSimplex k Λ).Nonempty :=
  ⟨0, zero_mem_attentionSimplex hΛ⟩

/-- Nonemptiness of `unitAttentionSimplex k`. -/
lemma nonempty_unitAttentionSimplex (k : ℕ) : (unitAttentionSimplex k).Nonempty :=
  nonempty_attentionSimplex zero_le_one

/-- Each coordinate of an element of `attentionSimplex k Λ` lies in `[0, Λ]`. -/
lemma mem_Icc_of_mem_attentionSimplex {k : ℕ} {Λ : ℝ} {lam : Fin k → ℝ}
    (hlam : lam ∈ attentionSimplex k Λ) (j : Fin k) : lam j ∈ Set.Icc 0 Λ :=
  ⟨hlam.1 j, le_trans (Finset.single_le_sum (fun i _ ↦ hlam.1 i) (Finset.mem_univ j)) hlam.2⟩

/-- Closedness of `attentionSimplex k Λ`. -/
lemma isClosed_attentionSimplex (k : ℕ) (Λ : ℝ) : IsClosed (attentionSimplex k Λ) := by
  have h1 : IsClosed {lam : Fin k → ℝ | ∀ j, 0 ≤ lam j} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
  have h2 : IsClosed {lam : Fin k → ℝ | (∑ j, lam j) ≤ Λ} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

/-- Compactness of `attentionSimplex k Λ`. -/
lemma isCompact_attentionSimplex (k : ℕ) (Λ : ℝ) : IsCompact (attentionSimplex k Λ) := by
  by_cases hΛ : 0 ≤ Λ
  · refine (isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc (a := 0) (b := Λ)).of_isClosed_subset
      (isClosed_attentionSimplex k Λ) fun lam hlam j _ ↦ mem_Icc_of_mem_attentionSimplex hlam j
  · have hempty : attentionSimplex k Λ = ∅ := by
      ext lam; simp only [mem_attentionSimplex_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hpos hsum
      exact hΛ (le_trans (Finset.sum_nonneg fun j _ ↦ hpos j) hsum)
    rw [hempty]; exact isCompact_empty

/-- Compactness of `unitAttentionSimplex k`. -/
lemma isCompact_unitAttentionSimplex (k : ℕ) : IsCompact (unitAttentionSimplex k) :=
  isCompact_attentionSimplex k 1

/-- Image of `unitAttentionSimplex k` under scalar multiplication by `Λ ≥ 0` equals
`attentionSimplex k Λ`. -/
theorem smul_image_unitAttentionSimplex {k : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (fun mu : Fin k → ℝ ↦ Λ • mu) '' unitAttentionSimplex k = attentionSimplex k Λ := by
  ext lam
  simp only [Set.mem_image, mem_unitAttentionSimplex_iff, mem_attentionSimplex_iff]
  constructor
  · rintro ⟨mu, ⟨hmu0, hmu1⟩, rfl⟩
    refine ⟨fun j ↦ mul_nonneg hΛ (hmu0 j), ?_⟩
    calc ∑ j, Λ * mu j = Λ * ∑ j, mu j := (Finset.mul_sum _ _ _).symm
      _ ≤ Λ * 1 := mul_le_mul_of_nonneg_left hmu1 hΛ
      _ = Λ := mul_one Λ
  · rintro ⟨hlam0, hlamΛ⟩
    rcases hΛ.eq_or_lt with rfl | hΛpos
    · refine ⟨0, ⟨fun _ ↦ le_rfl, by simp⟩, funext fun j ↦ ?_⟩
      have hj := mem_Icc_of_mem_attentionSimplex ⟨hlam0, hlamΛ⟩ j
      simp [le_antisymm hj.2 hj.1]
    · refine ⟨Λ⁻¹ • lam, ⟨fun j ↦ mul_nonneg (inv_pos.mpr hΛpos).le (hlam0 j), ?_⟩, ?_⟩
      · calc ∑ j, Λ⁻¹ * lam j = Λ⁻¹ * ∑ j, lam j := (Finset.mul_sum _ _ _).symm
          _ ≤ Λ⁻¹ * Λ := mul_le_mul_of_nonneg_left hlamΛ (inv_pos.mpr hΛpos).le
          _ = 1 := inv_mul_cancel₀ hΛpos.ne'
      · ext j; simp [mul_inv_cancel_left₀ hΛpos.ne']

end AttentionSimplex

section KalmanFilteringOperators

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Normalized signal observation matrix
$\bm{H}(\bm{\lambda}) = \mathrm{diag}(\sqrt{e^{\lambda_j \theta_j} - 1})$, continuous for all
$\bm{\lambda} \ge 0$ and agreeing with the noisy signal $\bm{s}_{t+} = \bm{f}_{t+} + \bm{v}_{t+}$
on $\bm{\lambda} > 0$ via $\tilde{\bm{s}}_{t+} = \bm{H}(\bm{\lambda})\bm{s}_{t+}$. -/
noncomputable def signalObsMat (θ lam : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun j ↦ Real.sqrt (Real.exp (lam j * θ j) - 1)

/-- Definitional unfolding of `signalObsMat`. -/
lemma signalObsMat_def (θ lam : Fin k → ℝ) :
    signalObsMat θ lam = Matrix.diagonal fun j ↦ Real.sqrt (Real.exp (lam j * θ j) - 1) :=
  rfl

/-- Symmetry of `signalObsMat θ lam`. -/
lemma transpose_signalObsMat (θ lam : Fin k → ℝ) :
    (signalObsMat θ lam)ᵀ = signalObsMat θ lam := by
  simp [signalObsMat_def]

/-- Continuity of `lam ↦ signalObsMat θ lam`. -/
lemma continuous_signalObsMat (θ : Fin k → ℝ) :
    Continuous (fun lam : Fin k → ℝ ↦ signalObsMat θ lam) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [signalObsMat_def, Matrix.diagonal_apply_eq]
    exact Real.continuous_sqrt.comp ((Real.continuous_exp.comp
      ((continuous_apply i).mul continuous_const)).sub continuous_const)
  · simp [signalObsMat_def, hij, continuous_const]

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Base diagonal noise covariance $\bm{R} = \mathrm{diag}(\sigma_{\eta_1}^2, \dots,
\sigma_{\eta_k}^2) \succ 0$ for the normalized signal $\tilde{\bm{s}}_{t+} =
\bm{H}(\bm{\lambda})\bm{f}_{t+1} + \tilde{\bm{v}}_{t+1}$. -/
def signalBaseCov : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun j ↦ P.sigmaEta j j

/-- Definitional unfolding of `signalBaseCov`. -/
lemma signalBaseCov_def : P.signalBaseCov = Matrix.diagonal fun j ↦ P.sigmaEta j j :=
  rfl

/-- Positive definiteness of `signalBaseCov P`. -/
lemma posDef_signalBaseCov : P.signalBaseCov.PosDef :=
  Matrix.PosDef.diagonal P.sigmaEta_diag_pos

/-- Paper signal noise covariance
$\bm{\Sigma}_{\bm{v}}(\bm{\lambda}) =
\mathrm{diag}(\sigma_{\eta_j}^2 / (e^{\lambda_j \theta_j} - 1))$. -/
noncomputable def signalNoiseCov (lam : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun j ↦ P.sigmaEta j j / (Real.exp (lam j * P.theta j) - 1)

/-- Definitional unfolding of `signalNoiseCov`. -/
lemma signalNoiseCov_def (lam : Fin k → ℝ) :
    P.signalNoiseCov lam =
      Matrix.diagonal fun j ↦ P.sigmaEta j j / (Real.exp (lam j * P.theta j) - 1) :=
  rfl

/-- Positive definiteness of `signalNoiseCov P lam` when every coordinate $\lambda_j > 0$. -/
lemma posDef_signalNoiseCov {lam : Fin k → ℝ} (hpos : ∀ j, 0 < lam j) :
    (P.signalNoiseCov lam).PosDef := by
  refine Matrix.PosDef.diagonal fun j ↦ div_pos (P.sigmaEta_diag_pos j) ?_
  have hlt : 0 < lam j * P.theta j := mul_pos (hpos j) (P.theta_pos j)
  linarith [Real.one_lt_exp_iff.mpr hlt]

/-- Prior mean of $\bm{f}_{t+1}$ given $\mathcal{F}_t$: $\bm{\mu}_{\bm{f},t} =
(\bm{I} - \bm{\Phi}) \bm{f}_t$. -/
def priorFactorMean (f : Fin k → ℝ) : Fin k → ℝ :=
  (1 - P.phi) *ᵥ f

/-- Definitional unfolding of `priorFactorMean`. -/
lemma priorFactorMean_def (f : Fin k → ℝ) :
    P.priorFactorMean f = (1 - P.phi) *ᵥ f :=
  rfl

/-- Prior mean of $\bm{b}_{t+1}$ given $\mathcal{F}_t$:
$\bm{\mu}_{\bm{b},t} = \bm{c} + \bm{D} (\bm{I} - \bm{\Phi}) \bm{f}_t$. -/
def priorReturnMean (f : Fin k → ℝ) : Fin n → ℝ :=
  P.c + P.D *ᵥ P.priorFactorMean f

/-- Definitional unfolding of `priorReturnMean`. -/
lemma priorReturnMean_def (f : Fin k → ℝ) :
    P.priorReturnMean f = P.c + P.D *ᵥ P.priorFactorMean f :=
  rfl

/-- Prior covariance of $\bm{b}_{t+1}$ given $\mathcal{F}_t$:
$\bm{\Sigma}_{\bm{b},t} = \bm{D} \bm{\Sigma}_{\bm{\eta}} \bm{D}^\top +
\bm{\Sigma}_{\bm{\epsilon}}$. -/
def priorReturnCov : Matrix (Fin n) (Fin n) ℝ :=
  P.D * P.sigmaEta * P.Dᵀ + P.sigmaEps

/-- Definitional unfolding of `priorReturnCov`. -/
lemma priorReturnCov_def :
    P.priorReturnCov = P.D * P.sigmaEta * P.Dᵀ + P.sigmaEps :=
  rfl

/-- Posterior factor covariance $\bm{\Sigma}_{\bm{f},t+}(\bm{\lambda}_t)$ via
`ProbabilityTheory.kalmanMeasUpdateCov`. -/
noncomputable def postFactorCov (lam : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  kalmanMeasUpdateCov (signalObsMat P.theta lam) P.signalBaseCov P.sigmaEta

/-- Definitional unfolding of `postFactorCov`. -/
lemma postFactorCov_def (lam : Fin k → ℝ) :
    P.postFactorCov lam =
      kalmanMeasUpdateCov (signalObsMat P.theta lam) P.signalBaseCov P.sigmaEta :=
  rfl

/-- Posterior return covariance
$\bm{\Sigma}_{\bm{b},t+}(\bm{\lambda}_t) =
\bm{D} \bm{\Sigma}_{\bm{f},t+}(\bm{\lambda}_t) \bm{D}^\top + \bm{\Sigma}_{\bm{\epsilon}}$. -/
noncomputable def postReturnCov (lam : Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P.D * P.postFactorCov lam * P.Dᵀ + P.sigmaEps

/-- Definitional unfolding of `postReturnCov`. -/
lemma postReturnCov_def (lam : Fin k → ℝ) :
    P.postReturnCov lam = P.D * P.postFactorCov lam * P.Dᵀ + P.sigmaEps :=
  rfl

/-- Normalized Kalman filter gain $\bm{K}(\bm{\lambda}_t)$ for the factor update. -/
noncomputable def signalGain (lam : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  kalmanFilterGain (signalObsMat P.theta lam) P.signalBaseCov P.sigmaEta

/-- Definitional unfolding of `signalGain`. -/
lemma signalGain_def (lam : Fin k → ℝ) :
    P.signalGain lam = kalmanFilterGain (signalObsMat P.theta lam) P.signalBaseCov P.sigmaEta :=
  rfl

/-- Innovation covariance $\bm{H}(\bm{\lambda}_t)\bm{\Sigma}_{\bm{\eta}}\bm{H}(\bm{\lambda}_t)^\top
+ \bm{R}$ of the normalized signal $\tilde{\bm{s}}_{t+}(\bm{\lambda}_t)$. -/
noncomputable def signalInnovCov (lam : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  kalmanInnovCov (signalObsMat P.theta lam) P.signalBaseCov P.sigmaEta

/-- Definitional unfolding of `signalInnovCov`. -/
lemma signalInnovCov_def (lam : Fin k → ℝ) :
    P.signalInnovCov lam = kalmanInnovCov (signalObsMat P.theta lam) P.signalBaseCov P.sigmaEta :=
  rfl

/-- Covariance of the posterior mean update $\bm{K}(\bm{\lambda}_t)(\tilde{\bm{s}}_{t+} -
\bm{H}(\bm{\lambda}_t)\bm{\mu}_{\bm{f},t})$, equal to $\bm{\Sigma}_{\bm{\eta}} -
\bm{\Sigma}_{\bm{f},t+}(\bm{\lambda}_t)$. -/
noncomputable def postMeanUpdateCov (lam : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  P.signalGain lam * P.signalInnovCov lam * (P.signalGain lam)ᵀ

/-- Definitional unfolding of `postMeanUpdateCov`. -/
lemma postMeanUpdateCov_def (lam : Fin k → ℝ) :
    P.postMeanUpdateCov lam = P.signalGain lam * P.signalInnovCov lam * (P.signalGain lam)ᵀ :=
  rfl

/-- Posterior factor mean $\bm{\mu}_{\bm{f},t+}(\bm{\lambda}_t)$ given $\bm{f}_t$ and the
normalized signal $\tilde{\bm{s}}_{t+}$. -/
noncomputable def postFactorMean (f sNorm lam : Fin k → ℝ) : Fin k → ℝ :=
  P.priorFactorMean f +
    P.signalGain lam *ᵥ (sNorm - signalObsMat P.theta lam *ᵥ P.priorFactorMean f)

/-- Definitional unfolding of `postFactorMean`. -/
lemma postFactorMean_def (f sNorm lam : Fin k → ℝ) :
    P.postFactorMean f sNorm lam =
      P.priorFactorMean f +
        P.signalGain lam *ᵥ (sNorm - signalObsMat P.theta lam *ᵥ P.priorFactorMean f) :=
  rfl

/-- Posterior return mean $\bm{\mu}_{\bm{b},t+}(\bm{\lambda}_t) =
\bm{c} + \bm{D} \bm{\mu}_{\bm{f},t+}(\bm{\lambda}_t)$. -/
noncomputable def postReturnMean (f sNorm lam : Fin k → ℝ) : Fin n → ℝ :=
  P.c + P.D *ᵥ P.postFactorMean f sNorm lam

/-- Definitional unfolding of `postReturnMean`. -/
lemma postReturnMean_def (f sNorm lam : Fin k → ℝ) :
    P.postReturnMean f sNorm lam = P.c + P.D *ᵥ P.postFactorMean f sNorm lam :=
  rfl

/-- Positive semidefiniteness of `postFactorCov P lam` for every $\bm{\lambda}$. -/
theorem posSemidef_postFactorCov (lam : Fin k → ℝ) : (P.postFactorCov lam).PosSemidef :=
  posSemidef_kalmanMeasUpdateCov (signalObsMat P.theta lam) P.sigmaEta_posSemidef
    P.posDef_signalBaseCov

/-- Positive semidefiniteness of `postReturnCov P lam` for every $\bm{\lambda}$. -/
theorem posSemidef_postReturnCov (lam : Fin k → ℝ) : (P.postReturnCov lam).PosSemidef := by
  rw [postReturnCov]
  exact ((P.posSemidef_postFactorCov lam).mul_mul_conjTranspose_same P.D).add P.sigmaEps_posSemidef

/-- Positive definiteness of `signalInnovCov P lam` for every $\bm{\lambda}$. -/
theorem posDef_signalInnovCov (lam : Fin k → ℝ) : (P.signalInnovCov lam).PosDef :=
  posDef_kalmanInnovCov (signalObsMat P.theta lam) P.sigmaEta_posSemidef P.posDef_signalBaseCov

/-- Exact identity $\bm{K}(\bm{\lambda}) \bm{R}_e(\bm{\lambda}) \bm{K}(\bm{\lambda})^\top =
\bm{\Sigma}_{\bm{\eta}} - \bm{\Sigma}_{\bm{f},t+}(\bm{\lambda})$. -/
theorem postMeanUpdateCov_eq_sub (lam : Fin k → ℝ) :
    P.postMeanUpdateCov lam = P.sigmaEta - P.postFactorCov lam := by
  rw [postMeanUpdateCov, postFactorCov, kalmanMeasUpdateCov_eq_sub_quad (signalObsMat P.theta lam)
    P.sigmaEta_posSemidef P.posDef_signalBaseCov, signalGain, signalInnovCov]
  abel

/-- Positive semidefiniteness of `postMeanUpdateCov P lam`. -/
theorem posSemidef_postMeanUpdateCov (lam : Fin k → ℝ) : (P.postMeanUpdateCov lam).PosSemidef := by
  rw [postMeanUpdateCov]
  exact (P.posDef_signalInnovCov lam).posSemidef.mul_mul_conjTranspose_same (P.signalGain lam)

/-- At zero attention $\bm{\lambda} = 0$, the posterior factor covariance equals
$\bm{\Sigma}_{\bm{\eta}}$. -/
@[simp]
lemma postFactorCov_zero : P.postFactorCov 0 = P.sigmaEta := by
  have hH : signalObsMat P.theta 0 = 0 := by
    ext i j; by_cases hij : i = j <;> simp [signalObsMat_def, hij]
  simp [postFactorCov, kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def, hH]

/-- At zero attention $\bm{\lambda} = 0$, the posterior return covariance equals the prior return
covariance $\bm{D}\bm{\Sigma}_{\bm{\eta}}\bm{D}^\top + \bm{\Sigma}_{\bm{\epsilon}}$. -/
@[simp]
lemma postReturnCov_zero : P.postReturnCov 0 = P.priorReturnCov := by
  simp [postReturnCov, priorReturnCov]

/-- Exact equivalence between the normalized Kalman gain product and the raw-signal covariance
inverse when $\lambda_j > 0$ for all $j$:
$\bm{K}(\bm{\lambda})\bm{H}(\bm{\lambda}) =
\bm{\Sigma}_{\bm{\eta}}(\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}))^{-1}$. -/
theorem signalGain_mul_signalObsMat_eq {lam : Fin k → ℝ} (hpos : ∀ j, 0 < lam j) :
    P.signalGain lam * signalObsMat P.theta lam =
      P.sigmaEta * (P.sigmaEta + P.signalNoiseCov lam)⁻¹ := by
  set H := signalObsMat P.theta lam
  have hh_pos : ∀ j, 0 < Real.sqrt (Real.exp (lam j * P.theta j) - 1) := fun j ↦
    Real.sqrt_pos.mpr (by linarith [Real.one_lt_exp_iff.mpr (mul_pos (hpos j) (P.theta_pos j))])
  have hH_pd : H.PosDef := Matrix.PosDef.diagonal hh_pos
  have hH_unit : IsUnit H := hH_pd.isUnit
  have hH_det : IsUnit H.det := (H.isUnit_iff_isUnit_det.mp hH_unit)
  have hH_symm : Hᵀ = H := transpose_signalObsMat P.theta lam
  have hHRH : H * P.signalNoiseCov lam * H = P.signalBaseCov := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hsq : Real.sqrt (Real.exp (lam i * P.theta i) - 1) *
          Real.sqrt (Real.exp (lam i * P.theta i) - 1) = Real.exp (lam i * P.theta i) - 1 :=
        Real.mul_self_sqrt <| by
          linarith [Real.one_lt_exp_iff.mpr (mul_pos (hpos i) (P.theta_pos i))]
      have hne : Real.exp (lam i * P.theta i) - 1 ≠ 0 := by
        linarith [Real.one_lt_exp_iff.mpr (mul_pos (hpos i) (P.theta_pos i))]
      simp only [H, signalObsMat_def, signalNoiseCov, signalBaseCov, Matrix.mul_diagonal,
        Matrix.diagonal_apply_eq]
      calc Real.sqrt (Real.exp (lam i * P.theta i) - 1) *
            (P.sigmaEta i i / (Real.exp (lam i * P.theta i) - 1)) *
            Real.sqrt (Real.exp (lam i * P.theta i) - 1)
          = P.sigmaEta i i * ((Real.sqrt (Real.exp (lam i * P.theta i) - 1) *
              Real.sqrt (Real.exp (lam i * P.theta i) - 1)) /
              (Real.exp (lam i * P.theta i) - 1)) := by ring
        _ = P.sigmaEta i i := by rw [hsq, div_self hne, mul_one]
    · simp [H, signalObsMat_def, signalNoiseCov, signalBaseCov, hij]
  have hFactor : H * P.sigmaEta * Hᵀ + P.signalBaseCov =
      H * (P.sigmaEta + P.signalNoiseCov lam) * H := by
    rw [hH_symm, ← hHRH, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hInv : (H * P.sigmaEta * Hᵀ + P.signalBaseCov)⁻¹ =
      H⁻¹ * (P.sigmaEta + P.signalNoiseCov lam)⁻¹ * H⁻¹ := by
    rw [hFactor, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [signalGain, kalmanFilterGain_def]
  change P.sigmaEta * Hᵀ * (H * P.sigmaEta * Hᵀ + P.signalBaseCov)⁻¹ * H =
    P.sigmaEta * (P.sigmaEta + P.signalNoiseCov lam)⁻¹
  rw [hInv, hH_symm]
  calc P.sigmaEta * H * (H⁻¹ * (P.sigmaEta + P.signalNoiseCov lam)⁻¹ * H⁻¹) * H
      = P.sigmaEta * (H * H⁻¹) * (P.sigmaEta + P.signalNoiseCov lam)⁻¹ * (H⁻¹ * H) := by
        simp only [Matrix.mul_assoc]
    _ = P.sigmaEta * (P.sigmaEta + P.signalNoiseCov lam)⁻¹ := by
        rw [Matrix.mul_nonsing_inv H hH_det, Matrix.nonsing_inv_mul H hH_det, Matrix.mul_one,
          Matrix.mul_one]

/-- Exact equivalence of `postFactorCov P lam` with the raw-signal Kalman covariance formula when
$\lambda_j > 0$ for all $j$. -/
theorem postFactorCov_eq_paper {lam : Fin k → ℝ} (hpos : ∀ j, 0 < lam j) :
    P.postFactorCov lam =
      P.sigmaEta - P.sigmaEta * (P.sigmaEta + P.signalNoiseCov lam)⁻¹ * P.sigmaEta := by
  rw [postFactorCov, kalmanMeasUpdateCov_eq_sub, ← signalGain,
    P.signalGain_mul_signalObsMat_eq hpos]

/-- Exact equivalence of `postFactorMean P f (H *ᵥ s) lam` with the raw-signal Kalman mean formula
when $\lambda_j > 0$ for all $j$. -/
theorem postFactorMean_eq_paper (f s : Fin k → ℝ) {lam : Fin k → ℝ} (hpos : ∀ j, 0 < lam j) :
    P.postFactorMean f (signalObsMat P.theta lam *ᵥ s) lam =
      (1 - P.phi) *ᵥ f +
        (P.sigmaEta * (P.sigmaEta + P.signalNoiseCov lam)⁻¹) *ᵥ (s - (1 - P.phi) *ᵥ f) := by
  rw [postFactorMean, priorFactorMean, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    P.signalGain_mul_signalObsMat_eq hpos]

/-- Exact equivalence of `postReturnCov P lam` with the raw-signal posterior return covariance
formula when $\lambda_j > 0$ for all $j$. -/
theorem postReturnCov_eq_paper {lam : Fin k → ℝ} (hpos : ∀ j, 0 < lam j) :
    P.postReturnCov lam =
      P.D * (P.sigmaEta - P.sigmaEta * (P.sigmaEta + P.signalNoiseCov lam)⁻¹ * P.sigmaEta) *
        P.Dᵀ + P.sigmaEps := by
  rw [postReturnCov_def, P.postFactorCov_eq_paper hpos]

/-- Exact equivalence of `postReturnMean P f (H *ᵥ s) lam` with the raw-signal posterior return
mean formula when $\lambda_j > 0$ for all $j$. -/
theorem postReturnMean_eq_paper (f s : Fin k → ℝ) {lam : Fin k → ℝ} (hpos : ∀ j, 0 < lam j) :
    P.postReturnMean f (signalObsMat P.theta lam *ᵥ s) lam =
      P.c + P.D *ᵥ ((1 - P.phi) *ᵥ f) +
        (P.D * P.sigmaEta * (P.sigmaEta + P.signalNoiseCov lam)⁻¹) *ᵥ
          (s - (1 - P.phi) *ᵥ f) := by
  rw [postReturnMean_def, P.postFactorMean_eq_paper f s hpos, Matrix.mulVec_add, ← add_assoc]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Continuity of `lam ↦ signalInnovCov P lam`. -/
lemma continuous_signalInnovCov : Continuous (fun lam ↦ P.signalInnovCov lam) := by
  simp_rw [signalInnovCov_def, kalmanInnovCov_def]
  have hH := continuous_signalObsMat P.theta
  exact ((hH.mul continuous_const).mul hH.matrix_transpose).add continuous_const

/-- Continuity of `(M : Matrix m m ℝ) ↦ M⁻¹` on invertible matrices. -/
private lemma continuousAt_matrix_inv {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : ContinuousAt (fun A : Matrix m m ℝ ↦ A⁻¹) M := by
  have hdet : M.det ≠ 0 := (M.isUnit_iff_isUnit_det.mp hM).ne_zero
  have hformula : (fun A : Matrix m m ℝ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j; simp [Matrix.inv_def]
  rw [hformula]
  exact ((continuous_id.matrix_det.continuousAt.inv₀ hdet).smul
    continuous_id.matrix_adjugate.continuousAt)

/-- Continuity of `lam ↦ (P.signalInnovCov lam)⁻¹`. -/
lemma continuous_signalInnovCov_inv : Continuous (fun lam ↦ (P.signalInnovCov lam)⁻¹) :=
  continuous_iff_continuousAt.mpr fun lam ↦
    (continuousAt_matrix_inv (P.posDef_signalInnovCov lam).isUnit).comp
      P.continuous_signalInnovCov.continuousAt

/-- Continuity of `lam ↦ P.signalGain lam`. -/
lemma continuous_signalGain : Continuous (fun lam ↦ P.signalGain lam) := by
  simp_rw [signalGain_def, kalmanFilterGain_eq_mul_inv_kalmanInnovCov, ← signalInnovCov_def]
  exact (continuous_const.mul (continuous_signalObsMat P.theta).matrix_transpose).mul
    P.continuous_signalInnovCov_inv

/-- Continuity of `lam ↦ P.postFactorCov lam`. -/
lemma continuous_postFactorCov : Continuous (fun lam ↦ P.postFactorCov lam) := by
  have heq : (fun lam ↦ P.postFactorCov lam) =
      fun lam ↦ (1 - P.signalGain lam * signalObsMat P.theta lam) * P.sigmaEta := by
    ext lam i j; simp [postFactorCov_def, kalmanMeasUpdateCov_apply, signalGain_def]
  rw [heq]
  exact (continuous_const.sub (P.continuous_signalGain.mul (continuous_signalObsMat P.theta))).mul
    continuous_const

/-- Continuity of `lam ↦ P.postReturnCov lam`. -/
lemma continuous_postReturnCov : Continuous (fun lam ↦ P.postReturnCov lam) := by
  unfold postReturnCov
  exact ((continuous_const.matrix_mul P.continuous_postFactorCov).matrix_mul continuous_const).add
    continuous_const

open scoped Matrix.Norms.L2Operator in
private lemma continuousOn_matrix_cfc_sqrt (m : ℕ) :
    ContinuousOn (CFC.sqrt : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) {S | 0 ≤ S} := by
  let := Matrix.l2OpNormedAlgebraReal (n := Fin m) (𝕜 := ℝ)
  exact CFC.continuousOn_sqrt

/-- Continuity of `lam ↦ CFC.sqrt (P.postFactorCov lam)`. -/
lemma continuous_sqrt_postFactorCov :
    Continuous (fun lam ↦ CFC.sqrt (P.postFactorCov lam)) :=
  (continuousOn_matrix_cfc_sqrt k).comp_continuous P.continuous_postFactorCov fun lam ↦
    (P.posSemidef_postFactorCov lam).nonneg

/-- Continuity of `lam ↦ CFC.sqrt (P.postMeanUpdateCov lam)`. -/
lemma continuous_sqrt_postMeanUpdateCov :
    Continuous (fun lam ↦ CFC.sqrt (P.postMeanUpdateCov lam)) := by
  have hcont : Continuous (fun lam ↦ P.postMeanUpdateCov lam) := by
    rw [show (fun lam ↦ P.postMeanUpdateCov lam) = fun lam ↦ P.sigmaEta - P.postFactorCov lam from
      funext P.postMeanUpdateCov_eq_sub]
    exact continuous_const.sub P.continuous_postFactorCov
  exact (continuousOn_matrix_cfc_sqrt k).comp_continuous hcont fun lam ↦
    (P.posSemidef_postMeanUpdateCov lam).nonneg

/-- Continuity of `lam ↦ CFC.sqrt (P.signalInnovCov lam)`. -/
lemma continuous_sqrt_signalInnovCov :
    Continuous (fun lam ↦ CFC.sqrt (P.signalInnovCov lam)) :=
  (continuousOn_matrix_cfc_sqrt k).comp_continuous P.continuous_signalInnovCov fun lam ↦
    (P.posDef_signalInnovCov lam).posSemidef.nonneg

end AttentionLQProblem

end KalmanFilteringOperators

section FootnoteOneEntropy

open InformationTheory

/-- Univariate Gaussian posterior variance identity: combining prior variance $\sigma^2 > 0$ with
an independent additive signal of noise variance $\sigma^2 / (e^{\lambda\theta} - 1)$
($\lambda\theta > 0$) yields posterior variance $\sigma^2 e^{-\lambda\theta}$. -/
theorem scalar_posterior_var_eq_mul_exp_neg {σ2 lam θ : ℝ} (hσ : 0 < σ2) (hlamθ : 0 < lam * θ) :
    σ2 - σ2 ^ 2 / (σ2 + σ2 / (Real.exp (lam * θ) - 1)) = σ2 * Real.exp (-(lam * θ)) := by
  have hden1 : Real.exp (lam * θ) - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hlamθ]
  have hsum : σ2 + σ2 / (Real.exp (lam * θ) - 1) =
      σ2 * Real.exp (lam * θ) / (Real.exp (lam * θ) - 1) := by
    field_simp [hden1]; ring
  rw [hsum, Real.exp_neg]
  field_simp [hσ.ne', hden1, (Real.exp_pos (lam * θ)).ne']
  ring

/-- Univariate Gaussian differential entropy reduction: for scalar factor
$f \sim \mathcal{N}(\mu, \sigma^2)$ and conditional posterior
$f \mid s \sim \mathcal{N}(\mu_{\mathrm{post}}(s), \sigma^2 e^{-\lambda\theta})$,
$H(f) - H(f \mid s) = \frac{1}{2}\lambda\theta$. -/
theorem diffEntropy_factor_sub_post {μ μPost σ2 lam θ : ℝ} (hσ : 0 < σ2) :
    diffEntropy (gaussianReal μ σ2.toNNReal) -
        diffEntropy (gaussianReal μPost (σ2 * Real.exp (-(lam * θ))).toNNReal) =
      ((2⁻¹ * (lam * θ) : ℝ) : EReal) := by
  have hpost_pos : 0 < σ2 * Real.exp (-(lam * θ)) := mul_pos hσ (Real.exp_pos _)
  have h1 := diffEntropy_gaussianReal μ (Real.toNNReal_pos.mpr hσ).ne'
  have h2 := diffEntropy_gaussianReal μPost (Real.toNNReal_pos.mpr hpost_pos).ne'
  rw [h1, h2, Real.coe_toNNReal _ hσ.le, Real.coe_toNNReal _ hpost_pos.le, ← EReal.coe_sub]
  congr 1
  have hmul : 2 * Real.pi * Real.exp 1 * (σ2 * Real.exp (-(lam * θ))) =
      (2 * Real.pi * Real.exp 1 * σ2) * Real.exp (-(lam * θ)) := by ring
  rw [hmul, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Coordinatewise Gaussian differential entropy reduction on `P : AttentionLQProblem n k T`:
for factor coordinate `j` with prior variance $\sigma_{\eta_j}^2 = \bm{\Sigma}_{\bm{\eta},jj}$ and
signal noise variance $\sigma_{v_j}^2(\lambda_j) = \bm{\Sigma}_{\bm{v}}(\bm{\lambda})_{jj}$ at
$\lambda_j > 0$, the scalar Kalman posterior variance equals
$\sigma_{\eta_j}^2 e^{-\lambda_j \theta_j}$ and the differential entropy reduction is
$\frac{1}{2}\lambda_j\theta_j$. -/
theorem AttentionLQProblem.diffEntropy_factor_coord_sub_post {n k T : ℕ}
    (P : AttentionLQProblem n k T) (j : Fin k) {lam : Fin k → ℝ} (hlam : 0 < lam j)
    (μ μPost : ℝ) :
    let σ2 := P.sigmaEta j j
    let σPost2 := σ2 - σ2 ^ 2 / (σ2 + P.signalNoiseCov lam j j)
    σPost2 = σ2 * Real.exp (-(lam j * P.theta j)) ∧
      diffEntropy (gaussianReal μ σ2.toNNReal) -
          diffEntropy (gaussianReal μPost σPost2.toNNReal) =
        ((2⁻¹ * (lam j * P.theta j) : ℝ) : EReal) := by
  intro σ2 σPost2
  have hσ : 0 < σ2 := P.sigmaEta_diag_pos j
  have hlt : 0 < lam j * P.theta j := mul_pos hlam (P.theta_pos j)
  have hvar : σPost2 = σ2 * Real.exp (-(lam j * P.theta j)) := by
    dsimp only [σPost2, σ2]
    rw [P.signalNoiseCov_def, Matrix.diagonal_apply_eq]
    exact scalar_posterior_var_eq_mul_exp_neg hσ hlt
  refine ⟨hvar, ?_⟩
  rw [hvar]
  exact diffEntropy_factor_sub_post hσ

end FootnoteOneEntropy

end Papers.arxiv_2403_18528
