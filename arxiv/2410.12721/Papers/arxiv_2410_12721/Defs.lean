module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deven Mithal, Lorenzo Orecchia, "Geometry
   and Duality of Alternating Markov Chains", arXiv:2410.12721,
   https://arxiv.org/abs/2410.12721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Alternating Markov Chains, Edwards-Sokal Coupling, and Burn-In Time

This module formalizes Section 1 and Section 1.1 of Deven Mithal and Lorenzo Orecchia,
*Geometry and Duality of Alternating Markov Chains* (`arXiv:2410.12721`):

* Joint probability distributions on a finite product space $\mathcal{X} \times \mathcal{Y}$,
  their marginals $\pi_{\mathcal{X}}, \pi_{\mathcal{Y}}$, their support $\mathrm{supp}(\pi)$,
  and the coordinate resampling half-step operators.
* Alternating Markov chains (`AlternatingMarkovChain`), the primal chain on $\mathcal{X}$ and
  dual chain on $\mathcal{Y}$, and the half-step evolution $(\pi_t)_{t \ge 0}$ (both under the
  Section 1.2 / Section 2.4 parity convention `piSeq` and the introductory display parity
  convention `piSeqIntro`).
* **Definition 1.1 (`def-general-edwards-sokal`)**: Existence and uniqueness of the generalized
  Edwards-Sokal measure $\pi_{\mathrm{ES}}$, full support of $(\pi_{\mathrm{ES}})_{\mathcal{X}}$,
  stationarity, and reversibility of the primal chain.
* **Definition 1.2 (`paper.tex:207-209`)**: Support $\mathcal{T} = \mathrm{supp}(\pi_{\mathrm{ES}})
  \subseteq \mathcal{X} \times \mathcal{Y}$.
* **Definition 1.3 (`def-burnin`)** and **Lemma 1.4 (`lem-finite-burn-in`)**: Finiteness of the
  burn-in time $t_0$ and equality $\mathrm{supp}(\pi_t) = \mathcal{T}$ for all $t \ge t_0$ and
  all initial distributions $\pi_0$, together with the 3-half-step bound when the primal chain
  has strictly positive transition probabilities.
-/

public section

namespace Papers.arxiv_2410_12721

open Matrix ProbabilityTheory Finset

variable {X Y : Type*}

/-! ### Marginals, Support, and Coordinate Resampling on $\mathcal{X} \times \mathcal{Y}$ -/

/-- The $\mathcal{X}$-marginal $\pi_{\mathcal{X}}(x) = \sum_{y \in \mathcal{Y}} \pi(x, y)$ of a
function on $\mathcal{X} \times \mathcal{Y}$ (`paper.tex:165, 277`). -/
def marginalX [Fintype Y] (π : X × Y → ℝ) (x : X) : ℝ :=
  ∑ y : Y, π (x, y)

lemma marginalX_def [Fintype Y] (π : X × Y → ℝ) :
    marginalX π = fun x ↦ ∑ y : Y, π (x, y) := by rfl

@[simp]
lemma marginalX_apply [Fintype Y] (π : X × Y → ℝ) (x : X) :
    marginalX π x = ∑ y : Y, π (x, y) := by rfl

/-- The $\mathcal{Y}$-marginal $\pi_{\mathcal{Y}}(y) = \sum_{x \in \mathcal{X}} \pi(x, y)$ of a
function on $\mathcal{X} \times \mathcal{Y}$ (`paper.tex:165, 277`). -/
def marginalY [Fintype X] (π : X × Y → ℝ) (y : Y) : ℝ :=
  ∑ x : X, π (x, y)

lemma marginalY_def [Fintype X] (π : X × Y → ℝ) :
    marginalY π = fun y ↦ ∑ x : X, π (x, y) := by rfl

@[simp]
lemma marginalY_apply [Fintype X] (π : X × Y → ℝ) (y : Y) :
    marginalY π y = ∑ x : X, π (x, y) := by rfl

lemma sum_marginalX [Fintype X] [Fintype Y] (π : X × Y → ℝ) :
    ∑ x : X, marginalX π x = ∑ p : X × Y, π p := by
  simp only [marginalX_apply, ← Fintype.sum_prod_type]

lemma sum_marginalY [Fintype X] [Fintype Y] (π : X × Y → ℝ) :
    ∑ y : Y, marginalY π y = ∑ p : X × Y, π p := by
  simp only [marginalY_apply, ← Fintype.sum_prod_type_right]

lemma isProbDist_marginalX [Fintype X] [Fintype Y] {π : X × Y → ℝ} (hπ : IsProbDist π) :
    IsProbDist (marginalX π) := by
  rw [isProbDist_iff] at hπ ⊢
  refine ⟨fun x ↦ sum_nonneg fun y _ ↦ hπ.1 (x, y), ?_⟩
  rw [sum_marginalX, hπ.2]

lemma isProbDist_marginalY [Fintype X] [Fintype Y] {π : X × Y → ℝ} (hπ : IsProbDist π) :
    IsProbDist (marginalY π) := by
  rw [isProbDist_iff] at hπ ⊢
  refine ⟨fun y ↦ sum_nonneg fun x _ ↦ hπ.1 (x, y), ?_⟩
  rw [sum_marginalY, hπ.2]

/-- The support $\mathrm{supp}(\pi) = \{(x, y) \mid \pi(x, y) > 0\}$ of a nonnegative distribution
$\pi$ (`paper.tex:208, 214`). -/
def suppDist {Ω : Type*} (π : Ω → ℝ) : Set Ω :=
  {ω : Ω | 0 < π ω}

lemma suppDist_def {Ω : Type*} (π : Ω → ℝ) :
    suppDist π = {ω : Ω | 0 < π ω} := by rfl

@[simp]
lemma mem_suppDist_iff {Ω : Type*} (π : Ω → ℝ) (ω : Ω) :
    ω ∈ suppDist π ↔ 0 < π ω := by rfl

/-- Half-step resampling of the $\mathcal{Y}$-coordinate given the $\mathcal{X}$-coordinate:
$(x, y) \mapsto P[y|x] \cdot \pi_{\mathcal{X}}(x)$ (`paper.tex:149, 160, 478`). -/
def resampleYGivenX [Fintype Y] (P_yx : Matrix X Y ℝ) (π : X × Y → ℝ) (p : X × Y) : ℝ :=
  P_yx p.1 p.2 * marginalX π p.1

lemma resampleYGivenX_def [Fintype Y] (P_yx : Matrix X Y ℝ) (π : X × Y → ℝ) :
    resampleYGivenX P_yx π = fun p ↦ P_yx p.1 p.2 * marginalX π p.1 := by rfl

@[simp]
lemma resampleYGivenX_apply [Fintype Y] (P_yx : Matrix X Y ℝ) (π : X × Y → ℝ) (p : X × Y) :
    resampleYGivenX P_yx π p = P_yx p.1 p.2 * marginalX π p.1 := by rfl

/-- Half-step resampling of the $\mathcal{X}$-coordinate given the $\mathcal{Y}$-coordinate:
$(x, y) \mapsto P[x|y] \cdot \pi_{\mathcal{Y}}(y)$ (`paper.tex:148, 163`). -/
def resampleXGivenY [Fintype X] (P_xy : Matrix Y X ℝ) (π : X × Y → ℝ) (p : X × Y) : ℝ :=
  P_xy p.2 p.1 * marginalY π p.2

lemma resampleXGivenY_def [Fintype X] (P_xy : Matrix Y X ℝ) (π : X × Y → ℝ) :
    resampleXGivenY P_xy π = fun p ↦ P_xy p.2 p.1 * marginalY π p.2 := by rfl

@[simp]
lemma resampleXGivenY_apply [Fintype X] (P_xy : Matrix Y X ℝ) (π : X × Y → ℝ) (p : X × Y) :
    resampleXGivenY P_xy π p = P_xy p.2 p.1 * marginalY π p.2 := by rfl

lemma marginalX_resampleYGivenX [Fintype Y] {P_yx : Matrix X Y ℝ} (hP : IsStochasticMatrix P_yx)
    (π : X × Y → ℝ) :
    marginalX (resampleYGivenX P_yx π) = marginalX π := by
  ext x
  simp only [marginalX_apply, resampleYGivenX_apply, ← sum_mul, hP.row_sum x, one_mul]

lemma marginalY_resampleXGivenY [Fintype X] {P_xy : Matrix Y X ℝ} (hP : IsStochasticMatrix P_xy)
    (π : X × Y → ℝ) :
    marginalY (resampleXGivenY P_xy π) = marginalY π := by
  ext y
  simp only [marginalY_apply, resampleXGivenY_apply, ← sum_mul, hP.row_sum y, one_mul]

lemma marginalY_resampleYGivenX [Fintype X] [Fintype Y]
    (P_yx : Matrix X Y ℝ) (π : X × Y → ℝ) :
    marginalY (resampleYGivenX P_yx π) = marginalX π ᵥ* P_yx := by
  ext y
  simp only [marginalY_apply, resampleYGivenX_apply, vecMul, dotProduct, mul_comm]

lemma marginalX_resampleXGivenY [Fintype X] [Fintype Y]
    (P_xy : Matrix Y X ℝ) (π : X × Y → ℝ) :
    marginalX (resampleXGivenY P_xy π) = marginalY π ᵥ* P_xy := by
  ext x
  simp only [marginalX_apply, resampleXGivenY_apply, vecMul, dotProduct, mul_comm]

lemma isProbDist_resampleYGivenX [Fintype X] [Fintype Y]
    {P_yx : Matrix X Y ℝ} (hP : IsStochasticMatrix P_yx) {π : X × Y → ℝ} (hπ : IsProbDist π) :
    IsProbDist (resampleYGivenX P_yx π) := by
  have hμ := isProbDist_marginalX hπ
  rw [isProbDist_iff]
  refine ⟨fun p ↦ mul_nonneg (hP.nonneg p.1 p.2) (hμ.nonneg p.1), ?_⟩
  rw [← sum_marginalX, marginalX_resampleYGivenX hP, hμ.sum_eq_one]

lemma isProbDist_resampleXGivenY [Fintype X] [Fintype Y]
    {P_xy : Matrix Y X ℝ} (hP : IsStochasticMatrix P_xy) {π : X × Y → ℝ} (hπ : IsProbDist π) :
    IsProbDist (resampleXGivenY P_xy π) := by
  have hν := isProbDist_marginalY hπ
  rw [isProbDist_iff]
  refine ⟨fun p ↦ mul_nonneg (hP.nonneg p.2 p.1) (hν.nonneg p.2), ?_⟩
  rw [← sum_marginalY, marginalY_resampleXGivenY hP, hν.sum_eq_one]

/-- A probability distribution $\pi$ on $\mathcal{X} \times \mathcal{Y}$ satisfies the
compatibility disintegrations (Equations (1.1)–(1.2), `eq-disint-generic-x` and
`eq-disint-generic-y`, `paper.tex:159-164`) with respect to conditional kernels $P[y|x]$ and
$P[x|y]$. -/
def IsCompatibleCoupling [Fintype X] [Fintype Y]
    (P_yx : Matrix X Y ℝ) (P_xy : Matrix Y X ℝ) (π : X × Y → ℝ) : Prop :=
  IsProbDist π ∧
    (∀ x y, π (x, y) = P_yx x y * marginalX π x) ∧
    (∀ x y, π (x, y) = P_xy y x * marginalY π y)

lemma isCompatibleCoupling_iff [Fintype X] [Fintype Y]
    (P_yx : Matrix X Y ℝ) (P_xy : Matrix Y X ℝ) (π : X × Y → ℝ) :
    IsCompatibleCoupling P_yx P_xy π ↔
      IsProbDist π ∧ resampleYGivenX P_yx π = π ∧ resampleXGivenY P_xy π = π := by
  constructor
  · rintro ⟨hπ, h1, h2⟩
    refine ⟨hπ, ?_, ?_⟩
    · ext ⟨x, y⟩; exact (h1 x y).symm
    · ext ⟨x, y⟩; exact (h2 x y).symm
  · rintro ⟨hπ, h1, h2⟩
    refine ⟨hπ, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · exact (congr_fun h1 (x, y)).symm
    · exact (congr_fun h2 (x, y)).symm

/-! ### Alternating Markov Chains and Generalised Edwards-Sokal Coupling -/

/-- An alternating Markov chain over a finite product space $\mathcal{X} \times \mathcal{Y}$
(`paper.tex:145-171`), consisting of conditional distributions $P[y|x]$ (`P_yx`) and $P[x|y]$
(`P_xy`) such that:
1. Both conditional kernels are row-stochastic matrices.
2. The two-step primal chain $M_{\mathcal{X}} = P_{y|x} P_{x|y}$ on $\mathcal{X}$ is irreducible
   and aperiodic.
3. The conditional kernels are compatible in the sense of Equations (1.1)–(1.2)
   (`eq-disint-generic-x` and `eq-disint-generic-y`), and the $\mathcal{Y}$-marginal of the
   compatible coupling has full support over $\mathcal{Y}$ (`paper.tex:171`). -/
structure AlternatingMarkovChain (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] where
  /-- Conditional distribution $P[y|x]$ of $y \in \mathcal{Y}$ given $x \in \mathcal{X}$. -/
  P_yx : Matrix X Y ℝ
  /-- Conditional distribution $P[x|y]$ of $x \in \mathcal{X}$ given $y \in \mathcal{Y}$. -/
  P_xy : Matrix Y X ℝ
  /-- $P[y|x]$ is a stochastic transition matrix from $\mathcal{X}$ to $\mathcal{Y}$. -/
  hP_yx : IsStochasticMatrix P_yx
  /-- $P[x|y]$ is a stochastic transition matrix from $\mathcal{Y}$ to $\mathcal{X}$. -/
  hP_xy : IsStochasticMatrix P_xy
  /-- The primal Markov chain $P_{y|x} P_{x|y}$ on $\mathcal{X}$ is irreducible. -/
  hIrreducible : (P_yx * P_xy).IsIrreducible
  /-- The primal Markov chain $P_{y|x} P_{x|y}$ on $\mathcal{X}$ is aperiodic. -/
  hAperiodic : (P_yx * P_xy).IsAperiodic
  /-- Existence of a compatible joint probability distribution satisfying Equations (1.1)–(1.2). -/
  hCompatible : ∃ π : X × Y → ℝ, IsCompatibleCoupling P_yx P_xy π
  /-- By pruning $\mathcal{Y}$ as needed, the $\mathcal{Y}$-marginal of any compatible coupling
  has full support over $\mathcal{Y}$ (`paper.tex:171`). -/
  hFullSupportY : ∀ π : X × Y → ℝ, IsCompatibleCoupling P_yx P_xy π →
    ∀ y : Y, 0 < marginalY π y

namespace AlternatingMarkovChain

variable [Fintype X] [DecidableEq X] [Fintype Y] (M : AlternatingMarkovChain X Y)

/-- Transition matrix $M_{\mathcal{X}} = P_{y|x} P_{x|y}$ of the primal Markov chain on
$\mathcal{X}$ (`paper.tex:154`). -/
def primalMatrix : Matrix X X ℝ :=
  M.P_yx * M.P_xy

lemma primalMatrix_def : M.primalMatrix = M.P_yx * M.P_xy := by rfl

@[simp]
lemma primalMatrix_apply (x x' : X) :
    M.primalMatrix x x' = ∑ y : Y, M.P_yx x y * M.P_xy y x' := by rfl

/-- Transition matrix $M_{\mathcal{Y}} = P_{x|y} P_{y|x}$ of the dual Markov chain on
$\mathcal{Y}$ (`paper.tex:154`). -/
def dualMatrix : Matrix Y Y ℝ :=
  M.P_xy * M.P_yx

lemma dualMatrix_def : M.dualMatrix = M.P_xy * M.P_yx := by rfl

@[simp]
lemma dualMatrix_apply (y y' : Y) :
    M.dualMatrix y y' = ∑ x : X, M.P_xy y x * M.P_yx x y' := by rfl

lemma isStochasticMatrix_primalMatrix : IsStochasticMatrix M.primalMatrix :=
  M.hP_yx.mul M.hP_xy

lemma isStochasticMatrix_dualMatrix : IsStochasticMatrix M.dualMatrix :=
  M.hP_xy.mul M.hP_yx

/-- For any compatible coupling $\pi$, its $\mathcal{X}$-marginal is a stationary distribution of
the primal chain (`paper.tex:165`). -/
theorem isStationaryMeasure_marginalX_of_isCompatibleCoupling {π : X × Y → ℝ}
    (hπ : IsCompatibleCoupling M.P_yx M.P_xy π) :
    IsStationaryMeasure M.primalMatrix (marginalX π) := by
  rw [isCompatibleCoupling_iff] at hπ
  rw [isStationaryMeasure_iff, primalMatrix_def, ← vecMul_vecMul,
    ← marginalY_resampleYGivenX, hπ.2.1, ← marginalX_resampleXGivenY, hπ.2.2]

/-- For any compatible coupling $\pi$, its $\mathcal{Y}$-marginal is a stationary distribution of
the dual chain (`paper.tex:165`). -/
theorem isStationaryMeasure_marginalY_of_isCompatibleCoupling {π : X × Y → ℝ}
    (hπ : IsCompatibleCoupling M.P_yx M.P_xy π) :
    IsStationaryMeasure M.dualMatrix (marginalY π) := by
  rw [isCompatibleCoupling_iff] at hπ
  rw [isStationaryMeasure_iff, dualMatrix_def, ← vecMul_vecMul,
    ← marginalX_resampleXGivenY, hπ.2.2, ← marginalY_resampleYGivenX, hπ.2.1]

/-- Any stationary probability distribution of the irreducible primal chain has full support on
$\mathcal{X}$ (`paper.tex:171`). -/
theorem marginalX_pos_of_isStationaryMeasure {μ : X → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_stat : IsStationaryMeasure M.primalMatrix μ) (x : X) :
    0 < μ x := by
  have hT : M.primalMatrixᵀ.IsIrreducible := M.hIrreducible.transpose
  have hmul : M.primalMatrixᵀ *ᵥ μ = (1 : ℝ) • μ := by
    rw [one_smul, ← vecMul_transpose, transpose_transpose]
    exact (isStationaryMeasure_iff M.primalMatrix μ).mp hμ_stat
  have hne : μ ≠ 0 := by
    intro h0
    exact not_isProbDist_zero (h0 ▸ hμ_prob)
  exact hT.pos_of_mulVec_eq_smul hμ_prob.nonneg hne hmul x

/-- Stationarity under the irreducible primal chain uniquely determines a probability distribution
on $\mathcal{X}$. -/
theorem eq_of_isStationaryMeasure_primalMatrix {μ₁ μ₂ : X → ℝ}
    (hμ₁_prob : IsProbDist μ₁) (hμ₁_stat : IsStationaryMeasure M.primalMatrix μ₁)
    (hμ₂_prob : IsProbDist μ₂) (hμ₂_stat : IsStationaryMeasure M.primalMatrix μ₂) :
    μ₁ = μ₂ := by
  have hT : M.primalMatrixᵀ.IsIrreducible := M.hIrreducible.transpose
  have hmul₁ : M.primalMatrixᵀ *ᵥ μ₁ = (1 : ℝ) • μ₁ := by
    rw [one_smul, ← vecMul_transpose, transpose_transpose]
    exact (isStationaryMeasure_iff M.primalMatrix μ₁).mp hμ₁_stat
  have hmul₂ : M.primalMatrixᵀ *ᵥ μ₂ = (1 : ℝ) • μ₂ := by
    rw [one_smul, ← vecMul_transpose, transpose_transpose]
    exact (isStationaryMeasure_iff M.primalMatrix μ₂).mp hμ₂_stat
  have hpos₁ : ∀ x, 0 < μ₁ x := M.marginalX_pos_of_isStationaryMeasure hμ₁_prob hμ₁_stat
  have hne₂ : μ₂ ≠ 0 := fun h0 ↦ not_isProbDist_zero (h0 ▸ hμ₂_prob)
  obtain ⟨c, -, hc⟩ :=
    hT.exists_pos_eq_smul_of_mulVec_eq_smul hpos₁ hmul₁ hμ₂_prob.nonneg hne₂ hmul₂
  have hc1 : c = 1 := by
    have hsum : ∑ x : X, μ₂ x = ∑ x : X, (c • μ₁) x := by rw [hc]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hμ₁_prob.sum_eq_one,
      hμ₂_prob.sum_eq_one, mul_one] at hsum
    exact hsum.symm
  rw [hc, hc1, one_smul]

/-- There exists a unique probability distribution $\pi_{\mathrm{ES}}$ on
$\mathcal{X} \times \mathcal{Y}$ satisfying both compatibility disintegrations. -/
theorem existsUnique_isCompatibleCoupling :
    ∃! π : X × Y → ℝ, IsCompatibleCoupling M.P_yx M.P_xy π := by
  obtain ⟨π, hπ⟩ := M.hCompatible
  refine ⟨π, hπ, fun π' hπ' ↦ ?_⟩
  have hμ_eq : marginalX π' = marginalX π :=
    M.eq_of_isStationaryMeasure_primalMatrix
      (isProbDist_marginalX hπ'.1) (M.isStationaryMeasure_marginalX_of_isCompatibleCoupling hπ')
      (isProbDist_marginalX hπ.1) (M.isStationaryMeasure_marginalX_of_isCompatibleCoupling hπ)
  ext ⟨x, y⟩
  rw [hπ'.2.1 x y, hμ_eq, ← hπ.2.1 x y]

/-- The generalized Edwards-Sokal (ES) probability distribution $\pi_{\mathrm{ES}}$ on
$\mathcal{X} \times \mathcal{Y}$. -/
noncomputable def piES : X × Y → ℝ :=
  Classical.choose M.existsUnique_isCompatibleCoupling

/-- The $\mathcal{X}$-marginal $\mu_{\mathrm{ES}} = (\pi_{\mathrm{ES}})_{\mathcal{X}}$ of the
generalized Edwards-Sokal measure. -/
noncomputable def muES : X → ℝ :=
  marginalX M.piES

lemma muES_def : M.muES = marginalX M.piES := by rfl

@[simp]
lemma muES_apply (x : X) : M.muES x = marginalX M.piES x := by rfl

/-- The $\mathcal{Y}$-marginal $\nu_{\mathrm{ES}} = (\pi_{\mathrm{ES}})_{\mathcal{Y}}$ of the
generalized Edwards-Sokal measure (`paper.tex:277`). -/
noncomputable def nuES : Y → ℝ :=
  marginalY M.piES

lemma nuES_def : M.nuES = marginalY M.piES := by rfl

@[simp]
lemma nuES_apply (y : Y) : M.nuES y = marginalY M.piES y := by rfl

theorem isCompatibleCoupling_piES : IsCompatibleCoupling M.P_yx M.P_xy M.piES :=
  (Classical.choose_spec M.existsUnique_isCompatibleCoupling).1

theorem eq_piES_of_isCompatibleCoupling {π : X × Y → ℝ}
    (hπ : IsCompatibleCoupling M.P_yx M.P_xy π) :
    π = M.piES :=
  (Classical.choose_spec M.existsUnique_isCompatibleCoupling).2 π hπ

theorem isProbDist_piES : IsProbDist M.piES :=
  M.isCompatibleCoupling_piES.1

theorem isProbDist_muES : IsProbDist M.muES :=
  isProbDist_marginalX M.isProbDist_piES

theorem isProbDist_nuES : IsProbDist M.nuES :=
  isProbDist_marginalY M.isProbDist_piES

theorem piES_eq_P_yx_mul_muES (x : X) (y : Y) :
    M.piES (x, y) = M.P_yx x y * M.muES x :=
  M.isCompatibleCoupling_piES.2.1 x y

theorem piES_eq_P_xy_mul_nuES (x : X) (y : Y) :
    M.piES (x, y) = M.P_xy y x * M.nuES y :=
  M.isCompatibleCoupling_piES.2.2 x y

@[simp]
theorem resampleYGivenX_piES : resampleYGivenX M.P_yx M.piES = M.piES :=
  ((isCompatibleCoupling_iff M.P_yx M.P_xy M.piES).mp M.isCompatibleCoupling_piES).2.1

@[simp]
theorem resampleXGivenY_piES : resampleXGivenY M.P_xy M.piES = M.piES :=
  ((isCompatibleCoupling_iff M.P_yx M.P_xy M.piES).mp M.isCompatibleCoupling_piES).2.2

theorem isStationaryMeasure_muES : IsStationaryMeasure M.primalMatrix M.muES :=
  M.isStationaryMeasure_marginalX_of_isCompatibleCoupling M.isCompatibleCoupling_piES

theorem isStationaryMeasure_nuES : IsStationaryMeasure M.dualMatrix M.nuES :=
  M.isStationaryMeasure_marginalY_of_isCompatibleCoupling M.isCompatibleCoupling_piES

/-- As noted in `paper.tex:171`, $(\pi_{\mathrm{ES}})_{\mathcal{X}}$ has full support over
$\mathcal{X}$ by ergodicity of the primal chain. -/
theorem muES_pos (x : X) : 0 < M.muES x :=
  M.marginalX_pos_of_isStationaryMeasure M.isProbDist_muES M.isStationaryMeasure_muES x

/-- As noted in `paper.tex:171`, $(\pi_{\mathrm{ES}})_{\mathcal{Y}}$ has full support over
$\mathcal{Y}$. -/
theorem nuES_pos (y : Y) : 0 < M.nuES y :=
  M.hFullSupportY M.piES M.isCompatibleCoupling_piES y

/-- As noted in `paper.tex:177`, the primal Markov chain is reversible with respect to its
stationary distribution $\mu_{\mathrm{ES}}$. -/
theorem isReversibleMeasure_primalMatrix_muES :
    IsReversibleMeasure M.primalMatrix M.muES := by
  rw [isReversibleMeasure_iff]
  intro x x'
  simp only [primalMatrix_apply, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  have h1 : M.muES x * M.P_yx x y = M.nuES y * M.P_xy y x := by
    rw [mul_comm (M.muES x), ← M.piES_eq_P_yx_mul_muES, M.piES_eq_P_xy_mul_nuES, mul_comm]
  have h2 : M.muES x' * M.P_yx x' y = M.nuES y * M.P_xy y x' := by
    rw [mul_comm (M.muES x'), ← M.piES_eq_P_yx_mul_muES, M.piES_eq_P_xy_mul_nuES, mul_comm]
  calc
    M.muES x * (M.P_yx x y * M.P_xy y x')
      = (M.muES x * M.P_yx x y) * M.P_xy y x' := by ring
    _ = (M.nuES y * M.P_xy y x) * M.P_xy y x' := by rw [h1]
    _ = (M.nuES y * M.P_xy y x') * M.P_xy y x := by ring
    _ = (M.muES x' * M.P_yx x' y) * M.P_xy y x := by rw [h2]
    _ = M.muES x' * (M.P_yx x' y * M.P_xy y x) := by ring

/-! ### Support $\mathcal{T} = \mathrm{supp}(\pi_{\mathrm{ES}})$ (Definition 1.2) -/

/-- The support $\mathcal{T} = \mathrm{supp}(\pi_{\mathrm{ES}}) \subseteq
\mathcal{X} \times \mathcal{Y}$ of the generalized Edwards-Sokal measure. -/
noncomputable def supportT : Set (X × Y) :=
  suppDist M.piES

lemma supportT_def : M.supportT = suppDist M.piES := by rfl

@[simp]
lemma mem_supportT_iff (p : X × Y) : p ∈ M.supportT ↔ 0 < M.piES p := by rfl

noncomputable instance instDecidablePredMemSupportT : DecidablePred (· ∈ M.supportT) :=
  Classical.decPred _

/-- The finite subtype $\mathcal{T}$ of support elements of $\pi_{\mathrm{ES}}$. -/
abbrev SupportType : Type _ := ↥M.supportT

noncomputable instance instFintypeSupportType : Fintype M.SupportType :=
  Subtype.fintype (· ∈ M.supportT)

noncomputable instance instDecidableEqSupportType : DecidableEq M.SupportType :=
  Classical.decEq _

instance instNonemptySupportType : Nonempty M.SupportType := by
  obtain ⟨p, hp⟩ := M.isProbDist_piES.exists_pos
  exact ⟨⟨p, hp⟩⟩

theorem mem_supportT_iff_P_yx_pos (x : X) (y : Y) :
    (x, y) ∈ M.supportT ↔ 0 < M.P_yx x y := by
  rw [mem_supportT_iff, M.piES_eq_P_yx_mul_muES]
  exact mul_pos_iff_of_pos_right (M.muES_pos x)

theorem mem_supportT_iff_P_xy_pos (x : X) (y : Y) :
    (x, y) ∈ M.supportT ↔ 0 < M.P_xy y x := by
  rw [mem_supportT_iff, M.piES_eq_P_xy_mul_nuES]
  exact mul_pos_iff_of_pos_right (M.nuES_pos y)

theorem P_yx_eq_zero_of_not_mem_supportT {x : X} {y : Y} (h : (x, y) ∉ M.supportT) :
    M.P_yx x y = 0 := by
  rw [mem_supportT_iff_P_yx_pos] at h
  exact le_antisymm (not_lt.mp h) (M.hP_yx.nonneg x y)

theorem P_xy_eq_zero_of_not_mem_supportT {x : X} {y : Y} (h : (x, y) ∉ M.supportT) :
    M.P_xy y x = 0 := by
  rw [mem_supportT_iff_P_xy_pos] at h
  exact le_antisymm (not_lt.mp h) (M.hP_xy.nonneg y x)

/-! ### Half-Step Evolution of the Product Markov Chain -/

/-- Half-step evolution $(\pi_t)_{t \ge 0}$ of the product Markov chain in the alternating
projection parity convention, where even $t$ resamples $y$ given $x$ (projecting onto $S_1$)
and odd $t$ resamples $x$ given $y$ (projecting onto $S_2$). -/
def piSeq (π₀ : X × Y → ℝ) : ℕ → (X × Y → ℝ)
  | 0 => π₀
  | t + 1 =>
      if t % 2 = 0 then
        resampleYGivenX M.P_yx (piSeq π₀ t)
      else
        resampleXGivenY M.P_xy (piSeq π₀ t)

@[simp]
lemma piSeq_zero (π₀ : X × Y → ℝ) : M.piSeq π₀ 0 = π₀ := by rfl

lemma piSeq_succ_of_even (π₀ : X × Y → ℝ) {t : ℕ} (ht : Even t) :
    M.piSeq π₀ (t + 1) = resampleYGivenX M.P_yx (M.piSeq π₀ t) := by
  simp only [piSeq, Nat.even_iff.mp ht, ↓reduceIte]

lemma piSeq_succ_of_odd (π₀ : X × Y → ℝ) {t : ℕ} (ht : Odd t) :
    M.piSeq π₀ (t + 1) = resampleXGivenY M.P_xy (M.piSeq π₀ t) := by
  have hmod : t % 2 ≠ 0 := by
    rw [Nat.odd_iff.mp ht]
    decide
  simp only [piSeq, hmod, ↓reduceIte]

/-- Half-step evolution $(\pi_t^{\mathrm{intro}})_{t \ge 0}$ following the introductory display
(`paper.tex:147-150`), where even $t$ resamples $x$ given $y$ and odd $t$ resamples $y$ given $x$.
-/
def piSeqIntro (π₀ : X × Y → ℝ) : ℕ → (X × Y → ℝ)
  | 0 => π₀
  | t + 1 =>
      if t % 2 = 0 then
        resampleXGivenY M.P_xy (piSeqIntro π₀ t)
      else
        resampleYGivenX M.P_yx (piSeqIntro π₀ t)

@[simp]
lemma piSeqIntro_zero (π₀ : X × Y → ℝ) : M.piSeqIntro π₀ 0 = π₀ := by rfl

lemma piSeqIntro_succ_of_even (π₀ : X × Y → ℝ) {t : ℕ} (ht : Even t) :
    M.piSeqIntro π₀ (t + 1) = resampleXGivenY M.P_xy (M.piSeqIntro π₀ t) := by
  simp only [piSeqIntro, Nat.even_iff.mp ht, ↓reduceIte]

lemma piSeqIntro_succ_of_odd (π₀ : X × Y → ℝ) {t : ℕ} (ht : Odd t) :
    M.piSeqIntro π₀ (t + 1) = resampleYGivenX M.P_yx (M.piSeqIntro π₀ t) := by
  have hmod : t % 2 ≠ 0 := by
    rw [Nat.odd_iff.mp ht]
    decide
  simp only [piSeqIntro, hmod, ↓reduceIte]

/-- Primal marginal sequence $\mu_k := (\pi_k)_{\mathcal{X}}$ (`def-marginals`, `paper.tex:277`). -/
def muSeq (π₀ : X × Y → ℝ) (k : ℕ) : X → ℝ :=
  marginalX (M.piSeq π₀ k)

lemma muSeq_def (π₀ : X × Y → ℝ) (k : ℕ) :
    M.muSeq π₀ k = marginalX (M.piSeq π₀ k) := by rfl

@[simp]
lemma muSeq_apply (π₀ : X × Y → ℝ) (k : ℕ) (x : X) :
    M.muSeq π₀ k x = marginalX (M.piSeq π₀ k) x := by rfl

/-- Dual marginal sequence $\nu_k := (\pi_k)_{\mathcal{Y}}$ (`def-marginals`, `paper.tex:277`). -/
def nuSeq (π₀ : X × Y → ℝ) (k : ℕ) : Y → ℝ :=
  marginalY (M.piSeq π₀ k)

lemma nuSeq_def (π₀ : X × Y → ℝ) (k : ℕ) :
    M.nuSeq π₀ k = marginalY (M.piSeq π₀ k) := by rfl

@[simp]
lemma nuSeq_apply (π₀ : X × Y → ℝ) (k : ℕ) (y : Y) :
    M.nuSeq π₀ k y = marginalY (M.piSeq π₀ k) y := by rfl

theorem isProbDist_piSeq {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀) (t : ℕ) :
    IsProbDist (M.piSeq π₀ t) := by
  induction t with
  | zero => exact hπ₀
  | succ t ih =>
    simp only [piSeq]
    split_ifs
    · exact isProbDist_resampleYGivenX M.hP_yx ih
    · exact isProbDist_resampleXGivenY M.hP_xy ih

theorem isProbDist_piSeqIntro {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀) (t : ℕ) :
    IsProbDist (M.piSeqIntro π₀ t) := by
  induction t with
  | zero => exact hπ₀
  | succ t ih =>
    simp only [piSeqIntro]
    split_ifs
    · exact isProbDist_resampleXGivenY M.hP_xy ih
    · exact isProbDist_resampleYGivenX M.hP_yx ih

theorem isProbDist_muSeq {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀) (t : ℕ) :
    IsProbDist (M.muSeq π₀ t) :=
  isProbDist_marginalX (M.isProbDist_piSeq hπ₀ t)

theorem isProbDist_nuSeq {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀) (t : ℕ) :
    IsProbDist (M.nuSeq π₀ t) :=
  isProbDist_marginalY (M.isProbDist_piSeq hπ₀ t)

@[simp]
theorem piSeq_piES (t : ℕ) : M.piSeq M.piES t = M.piES := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [piSeq, ih]
    split_ifs
    · exact M.resampleYGivenX_piES
    · exact M.resampleXGivenY_piES

theorem muSeq_succ_of_even (π₀ : X × Y → ℝ) {t : ℕ} (ht : Even t) :
    M.muSeq π₀ (t + 1) = M.muSeq π₀ t := by
  rw [muSeq_def, M.piSeq_succ_of_even π₀ ht, marginalX_resampleYGivenX M.hP_yx, ← muSeq_def]

theorem nuSeq_succ_of_odd (π₀ : X × Y → ℝ) {t : ℕ} (ht : Odd t) :
    M.nuSeq π₀ (t + 1) = M.nuSeq π₀ t := by
  rw [nuSeq_def, M.piSeq_succ_of_odd π₀ ht, marginalY_resampleXGivenY M.hP_xy, ← nuSeq_def]

theorem nuSeq_succ_of_even (π₀ : X × Y → ℝ) {t : ℕ} (ht : Even t) :
    M.nuSeq π₀ (t + 1) = M.muSeq π₀ t ᵥ* M.P_yx := by
  rw [nuSeq_def, M.piSeq_succ_of_even π₀ ht, marginalY_resampleYGivenX, ← muSeq_def]

theorem muSeq_succ_of_odd (π₀ : X × Y → ℝ) {t : ℕ} (ht : Odd t) :
    M.muSeq π₀ (t + 1) = M.nuSeq π₀ t ᵥ* M.P_xy := by
  rw [muSeq_def, M.piSeq_succ_of_odd π₀ ht, marginalX_resampleXGivenY, ← nuSeq_def]

theorem muSeq_add_two_of_even (π₀ : X × Y → ℝ) {t : ℕ} (ht : Even t) :
    M.muSeq π₀ (t + 2) = M.muSeq π₀ t ᵥ* M.primalMatrix := by
  have ht1 : Odd (t + 1) := ht.add_one
  rw [show t + 2 = (t + 1) + 1 from rfl, M.muSeq_succ_of_odd π₀ ht1,
    M.nuSeq_succ_of_even π₀ ht, vecMul_vecMul, primalMatrix_def]

theorem muSeq_two_mul (π₀ : X × Y → ℝ) (k : ℕ) :
    M.muSeq π₀ (2 * k) = M.muSeq π₀ 0 ᵥ* (M.primalMatrix ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hev : Even (2 * k) := even_two_mul k
    rw [Nat.mul_succ, M.muSeq_add_two_of_even π₀ hev, ih, pow_succ, ← vecMul_vecMul]

/-! ### Burn-In Time (Definition 1.3 and Lemma 1.4) -/

theorem suppDist_resampleYGivenX_eq_supportT_of_marginalX_pos {π : X × Y → ℝ}
    (hpos : ∀ x : X, 0 < marginalX π x) :
    suppDist (resampleYGivenX M.P_yx π) = M.supportT := by
  ext ⟨x, y⟩
  rw [mem_suppDist_iff, resampleYGivenX_apply, M.mem_supportT_iff_P_yx_pos]
  exact mul_pos_iff_of_pos_right (hpos x)

theorem suppDist_resampleXGivenY_eq_supportT_of_marginalY_pos {π : X × Y → ℝ}
    (hpos : ∀ y : Y, 0 < marginalY π y) :
    suppDist (resampleXGivenY M.P_xy π) = M.supportT := by
  ext ⟨x, y⟩
  rw [mem_suppDist_iff, resampleXGivenY_apply, M.mem_supportT_iff_P_xy_pos]
  exact mul_pos_iff_of_pos_right (hpos y)

theorem marginalY_pos_of_suppDist_eq_supportT {π : X × Y → ℝ}
    (hnonneg : ∀ p, 0 ≤ π p) (hsupp : suppDist π = M.supportT) (y : Y) :
    0 < marginalY π y := by
  have hnu : 0 < M.nuES y := M.nuES_pos y
  rw [nuES_apply, marginalY_apply] at hnu
  have hex : ∃ x : X, 0 < M.piES (x, y) := by
    by_contra! hle
    exact (sum_nonpos fun x _ ↦ hle x).not_gt hnu
  obtain ⟨x, hx⟩ := hex
  have hmem : (x, y) ∈ suppDist π := by
    rw [hsupp]
    exact hx
  exact sum_pos' (fun x' _ ↦ hnonneg (x', y)) ⟨x, mem_univ x, hmem⟩

theorem marginalX_pos_of_suppDist_eq_supportT {π : X × Y → ℝ}
    (hnonneg : ∀ p, 0 ≤ π p) (hsupp : suppDist π = M.supportT) (x : X) :
    0 < marginalX π x := by
  have hmu : 0 < M.muES x := M.muES_pos x
  rw [muES_apply, marginalX_apply] at hmu
  have hex : ∃ y : Y, 0 < M.piES (x, y) := by
    by_contra! hle
    exact (sum_nonpos fun y _ ↦ hle y).not_gt hmu
  obtain ⟨y, hy⟩ := hex
  have hmem : (x, y) ∈ suppDist π := by
    rw [hsupp]
    exact hy
  exact sum_pos' (fun y' _ ↦ hnonneg (x, y')) ⟨y, mem_univ y, hmem⟩

/-- Once $\mathrm{supp}(\pi_t) = \mathcal{T}$ at some half-step $t$, both marginals of $\pi_t$ have
full support, so $\mathrm{supp}(\pi_{t+1}) = \mathcal{T}$ as well. -/
theorem suppDist_piSeq_succ_eq_supportT {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀) {t : ℕ}
    (ht : suppDist (M.piSeq π₀ t) = M.supportT) :
    suppDist (M.piSeq π₀ (t + 1)) = M.supportT := by
  have hprob := M.isProbDist_piSeq hπ₀ t
  simp only [piSeq]
  split_ifs
  · exact M.suppDist_resampleYGivenX_eq_supportT_of_marginalX_pos
      (M.marginalX_pos_of_suppDist_eq_supportT hprob.nonneg ht)
  · exact M.suppDist_resampleXGivenY_eq_supportT_of_marginalY_pos
      (M.marginalY_pos_of_suppDist_eq_supportT hprob.nonneg ht)

/-- Persistence of full support on $\mathcal{T}$ across all future half-steps $t \ge s$. -/
theorem suppDist_piSeq_eq_supportT_of_le {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀) {s t : ℕ}
    (hs : suppDist (M.piSeq π₀ s) = M.supportT) (hst : s ≤ t) :
    suppDist (M.piSeq π₀ t) = M.supportT := by
  induction hst with
  | refl => exact hs
  | step _ ih => exact M.suppDist_piSeq_succ_eq_supportT hπ₀ ih

/-- By irreducibility and aperiodicity of the primal chain on the finite state space $\mathcal{X}$,
there is a uniform step threshold $K$ beyond which all entries of $M_{\mathcal{X}}^k$ are strictly
positive. -/
theorem exists_forall_le_primalMatrix_pow_pos :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ x x' : X, 0 < (M.primalMatrix ^ k) x x' := by
  have hnonneg : ∀ x x', 0 ≤ M.primalMatrix x x' := M.isStochasticMatrix_primalMatrix.nonneg
  have hirr : ∀ p : X × X, ∃ m : ℕ, 1 ≤ m ∧ 0 < (M.primalMatrix ^ m) p.1 p.2 := fun p ↦ by
    have hacc := M.hIrreducible.hasAccess p.1 p.2
    exact (Matrix.hasAccess_def M.primalMatrix p.1 p.2).mp hacc
  choose m hm1 hm_pos using hirr
  have haper : ∀ x' : X, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (M.primalMatrix ^ k) x' x' :=
    (Matrix.isAperiodic_iff M.primalMatrix).mp M.hAperiodic
  choose N hN using haper
  refine ⟨univ.sup (fun p : X × X ↦ m p + N p.2), fun k hk x x' ↦ ?_⟩
  have hle : m (x, x') + N x' ≤ k :=
    le_trans (le_sup (f := fun p : X × X ↦ m p + N p.2) (mem_univ (x, x'))) hk
  have hsplit : k = m (x, x') + (k - m (x, x')) := (Nat.add_sub_of_le (by omega)).symm
  rw [hsplit]
  exact Matrix.pow_apply_add_pos_of_pos hnonneg (hm_pos (x, x'))
    (hN x' (k - m (x, x')) (by omega))

/-- A half-step index $t$ is a valid burn-in threshold if $\mathrm{supp}(\pi_t) = \mathcal{T}$ for
every choice of initial probability distribution $\pi_0$. -/
def IsBurnInTime (t : ℕ) : Prop :=
  ∀ π₀ : X × Y → ℝ, IsProbDist π₀ → suppDist (M.piSeq π₀ t) = M.supportT

lemma isBurnInTime_def (t : ℕ) :
    M.IsBurnInTime t ↔
      ∀ π₀ : X × Y → ℝ, IsProbDist π₀ → suppDist (M.piSeq π₀ t) = M.supportT := by rfl

theorem isBurnInTime_of_le {s t : ℕ} (hs : M.IsBurnInTime s) (hst : s ≤ t) :
    M.IsBurnInTime t :=
  fun π₀ hπ₀ ↦ M.suppDist_piSeq_eq_supportT_of_le hπ₀ (hs π₀ hπ₀) hst

/-- There exists a finite half-step threshold $t$ at which $\mathrm{supp}(\pi_t) = \mathcal{T}$
for all initial probability distributions $\pi_0$. -/
theorem exists_isBurnInTime : ∃ t : ℕ, M.IsBurnInTime t := by
  obtain ⟨K, hK⟩ := M.exists_forall_le_primalMatrix_pow_pos
  refine ⟨2 * K + 1, fun π₀ hπ₀ ↦ ?_⟩
  have hmu_pos : ∀ x' : X, 0 < M.muSeq π₀ (2 * K) x' := by
    intro x'
    rw [M.muSeq_two_mul π₀ K]
    have hμ₀ := isProbDist_marginalX hπ₀
    obtain ⟨x₀, hx₀⟩ := hμ₀.exists_pos
    simp only [vecMul, dotProduct]
    refine sum_pos' (fun x _ ↦ mul_nonneg (hμ₀.nonneg x) ?_)
      ⟨x₀, mem_univ x₀, mul_pos hx₀ (hK K le_rfl x₀ x')⟩
    exact (M.isStochasticMatrix_primalMatrix.pow K).nonneg x x'
  rw [M.piSeq_succ_of_even π₀ (even_two_mul K)]
  exact M.suppDist_resampleYGivenX_eq_supportT_of_marginalX_pos hmu_pos

/-- The burn-in time $t_0$ of the product chain is the first half-step at which
$\mathrm{supp}(\pi_{t_0}) = \mathcal{T}$ for all choices of initial distribution $\pi_0$. -/
noncomputable def burnInTime : ℕ :=
  @Nat.find _ (Classical.decPred _) M.exists_isBurnInTime

theorem isBurnInTime_burnInTime : M.IsBurnInTime M.burnInTime :=
  @Nat.find_spec _ (Classical.decPred _) M.exists_isBurnInTime

theorem burnInTime_le {t : ℕ} (ht : M.IsBurnInTime t) : M.burnInTime ≤ t :=
  @Nat.find_le _ _ (Classical.decPred _) M.exists_isBurnInTime ht

/-- The burn-in time $t_0$ is finite, and for all $t \ge t_0$ and all initial probability
distributions $\pi_0$, $\mathrm{supp}(\pi_t) = \mathcal{T}$. -/
theorem suppDist_piSeq_eq_supportT_of_burnInTime_le {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) :
    suppDist (M.piSeq π₀ t) = M.supportT :=
  M.isBurnInTime_of_le M.isBurnInTime_burnInTime ht π₀ hπ₀

theorem piSeq_pos_of_mem_supportT {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) {p : X × Y} (hp : p ∈ M.supportT) :
    0 < M.piSeq π₀ t p := by
  rw [← M.suppDist_piSeq_eq_supportT_of_burnInTime_le hπ₀ ht] at hp
  exact hp

theorem piSeq_eq_zero_of_not_mem_supportT {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) {p : X × Y} (hp : p ∉ M.supportT) :
    M.piSeq π₀ t p = 0 := by
  rw [← M.suppDist_piSeq_eq_supportT_of_burnInTime_le hπ₀ ht, mem_suppDist_iff, not_lt] at hp
  exact le_antisymm hp ((M.isProbDist_piSeq hπ₀ t).nonneg p)

theorem muSeq_pos_of_burnInTime_le {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (x : X) :
    0 < M.muSeq π₀ t x :=
  M.marginalX_pos_of_suppDist_eq_supportT (M.isProbDist_piSeq hπ₀ t).nonneg
    (M.suppDist_piSeq_eq_supportT_of_burnInTime_le hπ₀ ht) x

theorem nuSeq_pos_of_burnInTime_le {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (y : Y) :
    0 < M.nuSeq π₀ t y :=
  M.marginalY_pos_of_suppDist_eq_supportT (M.isProbDist_piSeq hπ₀ t).nonneg
    (M.suppDist_piSeq_eq_supportT_of_burnInTime_le hπ₀ ht) y

/-- When the primal Markov chain has strictly positive transition probabilities among all pairs of
states, the burn-in time is at most $3$ half-steps. -/
theorem burnInTime_le_three_of_primalMatrix_pos
    (hpos : ∀ x x' : X, 0 < M.primalMatrix x x') :
    M.burnInTime ≤ 3 := by
  refine M.burnInTime_le fun π₀ hπ₀ ↦ ?_
  have hmu₂ : ∀ x' : X, 0 < M.muSeq π₀ 2 x' := by
    intro x'
    have hstep := M.muSeq_two_mul π₀ 1
    simp only [Nat.mul_one] at hstep
    rw [hstep, pow_one]
    have hμ₀ := isProbDist_marginalX hπ₀
    obtain ⟨x₀, hx₀⟩ := hμ₀.exists_pos
    simp only [vecMul, dotProduct, muSeq_def, piSeq_zero]
    exact sum_pos'
      (fun x _ ↦ mul_nonneg (hμ₀.nonneg x) (M.isStochasticMatrix_primalMatrix.nonneg x x'))
      ⟨x₀, mem_univ x₀, mul_pos hx₀ (hpos x₀ x')⟩
  have hsupp₃ : suppDist (M.piSeq π₀ 3) = M.supportT := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, M.piSeq_succ_of_even π₀ ⟨1, rfl⟩]
    exact M.suppDist_resampleYGivenX_eq_supportT_of_marginalX_pos hmu₂
  exact hsupp₃

end AlternatingMarkovChain

end Papers.arxiv_2410_12721
