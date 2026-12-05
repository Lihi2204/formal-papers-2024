module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alix Jeannerot, Malcolm Egan, and Jean-Marie Gorce, "Exploiting Device Heterogeneity in Grant-Free
Random Access: A Data-Driven Approach", arXiv:2407.18806 (v1), https://arxiv.org/abs/2407.18806v1
(IEEE Transactions on Vehicular Technology, 2024, DOI: 10.1109/TVT.2024.3396825). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2407_18806/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Monoid
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

/-!
# System Model, Allocation Simplex, and Expected Throughput

This file formalizes Section II and Section III.A of Alix Jeannerot, Malcolm Egan, and
Jean-Marie Gorce, *"Exploiting Device Heterogeneity in Grant-Free Random Access: A Data-Driven
Approach"* (`arXiv:2407.18806v1`).

We model a grant-free random access network with $N$ devices sharing frames of $K$ orthogonal
time-frequency resources under the collision channel without multi-packet reception (MPR):

* **Activity profiles and distributions**: Binary activity vectors
  `ActivityProfile N := Fin N → Bool` with real indicator `activityIndicator`, general joint
  distributions via `ProbabilityTheory.IsProbDist`, and independent heterogeneous Bernoulli product
  distributions `bernoulliJointDist p` and leave-one-out distributions `bernoulliOtherDist p n`
  built on `ProbabilityTheory.prodTypeDist` and `ProbabilityTheory.otherTypeDist`.
* **Control-channel signal model**: Complex matrix input-output relation
  $\mathbf{Y}^t = \mathbf{S}\mathbf{H}^t + \mathbf{W}^t$ (`controlChannelOutput`,
  `effectiveChannelMatrix`) corresponding to `\eqref{eq:input_output}`.
* **Allocation matrix carrier and feasible simplex $\mathcal{H}$**: Euclidean space carrier
  `AllocMatrix N K := EuclideanSpace ℝ (Fin N × Fin K)`, feasible row-simplex product set
  `allocSimplex N K`, uniform ALOHA allocation `uniformAlloc N K`, and proofs of convexity,
  closedness, boundedness, compactness, and nonemptiness for $K > 0$.
* **Instantaneous and expected throughput**: Per-device throughput `deviceThroughput`
  (`\eqref{eq:T_i}`), total instantaneous throughput `instThroughput`, expected throughput
  `expectedThroughputDist` and `expectedThroughput` (`\eqref{eq:opt_prob}`), exact multilinear
  closed-form formula `closedFormThroughput` (`expectedThroughput_eq_closedFormThroughput`),
  normalized throughput `normalizedThroughput`, nonnegativity/upper bounds, and existence of
  optimal allocation matrices in $\mathcal{H}$.

## Main declarations

* `Papers.arxiv_2407_18806.ActivityProfile`: Binary activity profile `Fin N → Bool`.
* `Papers.arxiv_2407_18806.activityIndicator`: Real indicator $X_i \in \{0, 1\}$.
* `Papers.arxiv_2407_18806.bernoulliJointDist`: Independent Bernoulli joint PMF on $\{0, 1\}^N$.
* `Papers.arxiv_2407_18806.effectiveChannelMatrix`: Effective channel matrix $\mathbf{H}^t$
  with rows gated by device activity.
* `Papers.arxiv_2407_18806.controlChannelOutput`: Control-channel received signal
  $\mathbf{Y}^t = \mathbf{S}\mathbf{H}^t + \mathbf{W}^t$.
* `Papers.arxiv_2407_18806.AllocMatrix`: Allocation matrix space
  `EuclideanSpace ℝ (Fin N × Fin K)`.
* `Papers.arxiv_2407_18806.allocSimplex`: Feasible constraint set $\mathcal{H}$ of row-stochastic
  allocation matrices.
* `Papers.arxiv_2407_18806.uniformAlloc`: Uniform slotted ALOHA allocation $A_{i,k} = 1/K$.
* `Papers.arxiv_2407_18806.deviceThroughput`: Instantaneous per-device throughput
  $T_i(\mathbf{A}; \mathbf{X})$.
* `Papers.arxiv_2407_18806.instThroughput`: Total instantaneous throughput
  $T^{\mathbf{X}}(\mathbf{A})$.
* `Papers.arxiv_2407_18806.expectedThroughputDist`: Expected throughput $T(\mathbf{A}; P)$ under a
  general activity distribution $P$.
* `Papers.arxiv_2407_18806.expectedThroughput`: Expected throughput $T(\mathbf{A}; \mathbf{p})$
  under independent Bernoulli activity.
* `Papers.arxiv_2407_18806.closedFormThroughput`: Multilinear closed-form expression for
  $T(\mathbf{A}; \mathbf{p})$.
* `Papers.arxiv_2407_18806.expectedThroughput_eq_closedFormThroughput`: Equality between the
  expectation over $\{0, 1\}^N$ and the multilinear closed form.
* `Papers.arxiv_2407_18806.exists_maximizer_expectedThroughputDist`: Existence of an optimal
  allocation matrix solving `\eqref{eq:opt_prob}`.

## Source correspondence

* Section II.B.1, Eq. `\eqref{eq:input_output}` (Eq. (2)):
  `Papers.arxiv_2407_18806.effectiveChannelMatrix`,
  `Papers.arxiv_2407_18806.controlChannelOutput`
* Section III.A, Eq. `\eqref{eq:T_i}` (Eq. (3)): `Papers.arxiv_2407_18806.deviceThroughput`,
  `Papers.arxiv_2407_18806.deviceThroughput_eq_pow_form`,
  `Papers.arxiv_2407_18806.bernoulliJointDist`,
  `Papers.arxiv_2407_18806.closedFormThroughput`,
  `Papers.arxiv_2407_18806.expectedThroughput_eq_closedFormThroughput`
* Section III.B, Eq. `\eqref{eq:opt_prob}` (Eq. (7)):
  `Papers.arxiv_2407_18806.expectedThroughputDist`,
  `Papers.arxiv_2407_18806.allocSimplex`,
  `Papers.arxiv_2407_18806.exists_maximizer_expectedThroughputDist`,
  `Papers.arxiv_2407_18806.exists_maximizer_expectedThroughput`

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2407_18806

/-! ### Device activity profiles and probability distributions -/

/-- Binary activity profile $\mathbf{X} \in \{0, 1\}^N$ of $N$ devices in a frame, where `true`
denotes an active device ($X_i = 1$) and `false` denotes an inactive device ($X_i = 0$). -/
abbrev ActivityProfile (N : ℕ) : Type := Fin N → Bool

/-- Real activity indicator $X_i \in \{0, 1\}$ associated with a Boolean activity profile. -/
def activityIndicator {N : ℕ} (X : ActivityProfile N) (i : Fin N) : ℝ :=
  if X i then 1 else 0

@[simp]
lemma activityIndicator_true {N : ℕ} {X : ActivityProfile N} {i : Fin N} (h : X i = true) :
    activityIndicator X i = 1 := by
  simp [activityIndicator, h]

@[simp]
lemma activityIndicator_false {N : ℕ} {X : ActivityProfile N} {i : Fin N} (h : X i = false) :
    activityIndicator X i = 0 := by
  simp [activityIndicator, h]

lemma activityIndicator_nonneg {N : ℕ} (X : ActivityProfile N) (i : Fin N) :
    0 ≤ activityIndicator X i := by
  unfold activityIndicator
  split_ifs <;> norm_num

lemma activityIndicator_le_one {N : ℕ} (X : ActivityProfile N) (i : Fin N) :
    activityIndicator X i ≤ 1 := by
  unfold activityIndicator
  split_ifs <;> norm_num

lemma activityIndicator_extendProfile_true {N : ℕ} (i : Fin N)
    (x : {j : Fin N // j ≠ i} → Bool) :
    activityIndicator (ProbabilityTheory.extendProfile i true x) i = 1 := by
  simp [activityIndicator]

lemma activityIndicator_extendProfile_false {N : ℕ} (i : Fin N)
    (x : {j : Fin N // j ≠ i} → Bool) :
    activityIndicator (ProbabilityTheory.extendProfile i false x) i = 0 := by
  simp [activityIndicator]

/-- Validity predicate for a vector of device activation probabilities $\mathbf{p} \in [0, 1]^N$. -/
def IsValidActivityProb {N : ℕ} (p : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, p i ∈ Set.Icc (0 : ℝ) 1

/-- Single-device Bernoulli probability mass function on `Bool` with parameter $p \in \mathbb{R}$,
assigning probability $p$ to `true` ($X_i = 1$) and $1 - p$ to `false` ($X_i = 0$). -/
def bernoulliMarginal (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

@[simp]
lemma bernoulliMarginal_true (p : ℝ) : bernoulliMarginal p true = p := rfl

@[simp]
lemma bernoulliMarginal_false (p : ℝ) : bernoulliMarginal p false = 1 - p := rfl

lemma isProbDist_bernoulliMarginal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsProbDist (bernoulliMarginal p) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun b ↦ ?_, ?_⟩
  · cases b <;> simp [bernoulliMarginal] <;> linarith
  · rw [Fintype.sum_bool]
    simp [bernoulliMarginal]

/-- Independent Bernoulli product probability mass function on $\{0, 1\}^N$ with activation
probability vector $\mathbf{p} \in [0, 1]^N$:
$$P(\mathbf{X} = \mathbf{x}) = \prod_{i=1}^N p_i^{x_i} (1 - p_i)^{1 - x_i}.$$ -/
def bernoulliJointDist {N : ℕ} (p : Fin N → ℝ) : ActivityProfile N → ℝ :=
  ProbabilityTheory.prodTypeDist (Θ := fun _ ↦ Bool) (fun i ↦ bernoulliMarginal (p i))

/-- Leave-one-out product probability mass function for the remaining $N - 1$ devices
$\mathbf{X}_{-n}$ under independent Bernoulli activity with parameter vector $\mathbf{p}$. -/
def bernoulliOtherDist {N : ℕ} (p : Fin N → ℝ) (n : Fin N) :
    ({j : Fin N // j ≠ n} → Bool) → ℝ :=
  ProbabilityTheory.otherTypeDist (Θ := fun _ ↦ Bool) (fun i ↦ bernoulliMarginal (p i)) n

@[simp]
lemma bernoulliJointDist_apply {N : ℕ} (p : Fin N → ℝ) (X : ActivityProfile N) :
    bernoulliJointDist p X = ∏ i : Fin N, (if X i then p i else 1 - p i) :=
  rfl

lemma bernoulliJointDist_eq_mul_otherDist {N : ℕ} (p : Fin N → ℝ) (n : Fin N)
    (X : ActivityProfile N) :
    bernoulliJointDist p X =
      (if X n then p n else 1 - p n) *
        bernoulliOtherDist p n (ProbabilityTheory.restrictOther n X) :=
  ProbabilityTheory.prodTypeDist_eq_mul_otherTypeDist
    (Θ := fun _ ↦ Bool) (fun i ↦ bernoulliMarginal (p i)) n X

/-- For $\mathbf{p} \in [0, 1]^N$, `bernoulliJointDist p` is a valid probability mass function on
$\{0, 1\}^N$. -/
theorem isProbDist_bernoulliJointDist {N : ℕ} {p : Fin N → ℝ} (hp : IsValidActivityProb p) :
    ProbabilityTheory.IsProbDist (bernoulliJointDist p) :=
  ProbabilityTheory.isProbDist_prodTypeDist (fun i ↦
    isProbDist_bernoulliMarginal (hp i).1 (hp i).2)

/-- For $\mathbf{p} \in [0, 1]^N$, the leave-one-out distribution `bernoulliOtherDist p n` is a
valid probability mass function on $\{0, 1\}^{N-1}$. -/
theorem isProbDist_bernoulliOtherDist {N : ℕ} {p : Fin N → ℝ} (hp : IsValidActivityProb p)
    (n : Fin N) :
    ProbabilityTheory.IsProbDist (bernoulliOtherDist p n) :=
  ProbabilityTheory.isProbDist_otherTypeDist (fun i ↦
    isProbDist_bernoulliMarginal (hp i).1 (hp i).2) n

lemma bernoulliJointDist_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : IsValidActivityProb p)
    (X : ActivityProfile N) :
    0 ≤ bernoulliJointDist p X :=
  (isProbDist_bernoulliJointDist hp).1 X

/-! ### Control-channel signal model (Section II.B.1, Eq. (2)) -/

/-- Effective control-channel fading matrix $\mathbf{H}^t \in \mathbb{C}^{N \times R}$ in frame $t$,
where row $i$ equals the physical channel vector $\mathbf{G}_i^t \in \mathbb{C}^R$ when device $i$
is active ($X_i^t = 1$) and $0$ when device $i$ is inactive ($X_i^t = 0$). -/
def effectiveChannelMatrix {N R : ℕ} (X : ActivityProfile N)
    (G : Matrix (Fin N) (Fin R) ℂ) : Matrix (Fin N) (Fin R) ℂ :=
  Matrix.of fun i r ↦ (if X i then (1 : ℂ) else 0) * G i r

@[simp]
lemma effectiveChannelMatrix_apply {N R : ℕ} (X : ActivityProfile N)
    (G : Matrix (Fin N) (Fin R) ℂ) (i : Fin N) (r : Fin R) :
    effectiveChannelMatrix X G i r = (if X i then (1 : ℂ) else 0) * G i r :=
  rfl

/-- An inactive device ($X_i = 0$) produces an identically zero row in the effective channel matrix
$\mathbf{H}^t$. -/
lemma effectiveChannelMatrix_row_eq_zero_of_false {N R : ℕ} {X : ActivityProfile N}
    (G : Matrix (Fin N) (Fin R) ℂ) {i : Fin N} (hi : X i = false) (r : Fin R) :
    effectiveChannelMatrix X G i r = 0 := by
  simp [effectiveChannelMatrix, hi]

/-- Control-channel input-output relation $\mathbf{Y}^t = \mathbf{S}\mathbf{H}^t + \mathbf{W}^t$
(`\eqref{eq:input_output}`), where $\mathbf{S} \in \mathbb{C}^{T_{\mathrm{pilot}} \times N}$ is the
pilot signature matrix, $\mathbf{H}^t \in \mathbb{C}^{N \times R}$ is the effective channel matrix
at multi-antenna base station with $R$ antennas, and
$\mathbf{W}^t \in \mathbb{C}^{T_{\mathrm{pilot}} \times R}$ is additive noise. -/
def controlChannelOutput {T_pilot N R : ℕ}
    (S : Matrix (Fin T_pilot) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin R) ℂ)
    (W : Matrix (Fin T_pilot) (Fin R) ℂ) : Matrix (Fin T_pilot) (Fin R) ℂ :=
  S * H + W

/-- Expansion of the received control-channel signal `\eqref{eq:input_output}` as a sum over active
devices' pilot sequences plus noise. -/
theorem controlChannelOutput_effectiveChannelMatrix_apply {T_pilot N R : ℕ}
    (S : Matrix (Fin T_pilot) (Fin N) ℂ)
    (X : ActivityProfile N)
    (G : Matrix (Fin N) (Fin R) ℂ)
    (W : Matrix (Fin T_pilot) (Fin R) ℂ)
    (t : Fin T_pilot) (r : Fin R) :
    controlChannelOutput S (effectiveChannelMatrix X G) W t r =
      (∑ i : Fin N, if X i then S t i * G i r else 0) + W t r := by
  simp only [controlChannelOutput, Matrix.add_apply, Matrix.mul_apply,
    effectiveChannelMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-! ### Resource allocation matrix space and feasible simplex $\mathcal{H}$ -/

/-- Space of $N \times K$ resource allocation matrices $\mathbf{A} \in \mathbb{R}^{N \times K}$
equipped with the standard Frobenius (Euclidean $L^2$) inner product and norm. -/
abbrev AllocMatrix (N K : ℕ) : Type := EuclideanSpace ℝ (Fin N × Fin K)

/-- Feasible allocation set $\mathcal{H} \subset \mathbb{R}^{N \times K}$ (`\eqref{eq:opt_prob}`):
each row $\mathbf{A}_i$ lies in the probability simplex over the $K$ orthogonal resources,
$0 \le A_{i,k} \le 1$ and $\sum_{k=1}^K A_{i,k} = 1$. -/
def allocSimplex (N K : ℕ) : Set (AllocMatrix N K) :=
  {A | (∀ i k, 0 ≤ A (i, k)) ∧ (∀ i k, A (i, k) ≤ 1) ∧ ∀ i, ∑ k : Fin K, A (i, k) = 1}

lemma mem_allocSimplex_iff {N K : ℕ} {A : AllocMatrix N K} :
    A ∈ allocSimplex N K ↔
      (∀ i k, 0 ≤ A (i, k)) ∧ ∀ i, ∑ k : Fin K, A (i, k) = 1 := by
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨h1, fun i k ↦ ?_, h3⟩
    have hle : A (i, k) ≤ ∑ k' : Fin K, A (i, k') :=
      Finset.single_le_sum (fun k' _ ↦ h1 i k') (Finset.mem_univ k)
    linarith [h3 i]

lemma entry_nonneg_of_mem_allocSimplex {N K : ℕ} {A : AllocMatrix N K}
    (hA : A ∈ allocSimplex N K) (i : Fin N) (k : Fin K) :
    0 ≤ A (i, k) :=
  hA.1 i k

lemma entry_le_one_of_mem_allocSimplex {N K : ℕ} {A : AllocMatrix N K}
    (hA : A ∈ allocSimplex N K) (i : Fin N) (k : Fin K) :
    A (i, k) ≤ 1 :=
  hA.2.1 i k

lemma sum_row_eq_one_of_mem_allocSimplex {N K : ℕ} {A : AllocMatrix N K}
    (hA : A ∈ allocSimplex N K) (i : Fin N) :
    ∑ k : Fin K, A (i, k) = 1 :=
  hA.2.2 i

/-- The feasible allocation set $\mathcal{H}$ is convex. -/
theorem convex_allocSimplex (N K : ℕ) : Convex ℝ (allocSimplex N K) := by
  intro A hA B hB a b ha hb hab
  rw [mem_allocSimplex_iff] at hA hB ⊢
  constructor
  · intro i k
    change 0 ≤ a * A (i, k) + b * B (i, k)
    exact add_nonneg (mul_nonneg ha (hA.1 i k)) (mul_nonneg hb (hB.1 i k))
  · intro i
    have hsum : (∑ k : Fin K, (a • A + b • B) (i, k)) =
        a * (∑ k : Fin K, A (i, k)) + b * (∑ k : Fin K, B (i, k)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum, hA.2 i, hB.2 i]
    linarith

/-- The feasible allocation set $\mathcal{H}$ is closed in `AllocMatrix N K`. -/
theorem isClosed_allocSimplex (N K : ℕ) : IsClosed (allocSimplex N K) := by
  have h_eq : allocSimplex N K =
      (⋂ (i : Fin N) (k : Fin K), {A : AllocMatrix N K | 0 ≤ A (i, k)}) ∩
      (⋂ (i : Fin N) (k : Fin K), {A : AllocMatrix N K | A (i, k) ≤ 1}) ∩
      (⋂ (i : Fin N), {A : AllocMatrix N K | ∑ k : Fin K, A (i, k) = 1}) := by
    ext A
    simp [allocSimplex, and_assoc]
  rw [h_eq]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun k ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ (i, k))
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun k ↦
      isClosed_le (PiLp.continuous_apply 2 _ (i, k)) continuous_const
  · exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const

/-- The feasible allocation set $\mathcal{H}$ is bounded in `AllocMatrix N K`. -/
theorem isBounded_allocSimplex (N K : ℕ) : Bornology.IsBounded (allocSimplex N K) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : AllocMatrix N K)]
  refine ⟨Real.sqrt (Fintype.card (Fin N × Fin K)), fun A hA ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ p : Fin N × Fin K, ‖A p‖ ^ 2 ≤ ∑ _p : Fin N × Fin K, (1 : ℝ) := by
      refine Finset.sum_le_sum fun ⟨i, k⟩ _ ↦ ?_
      have h0 : 0 ≤ A (i, k) := hA.1 i k
      have h1 : A (i, k) ≤ 1 := hA.2.1 i k
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    _ = Fintype.card (Fin N × Fin K) := by simp

/-- The feasible allocation set $\mathcal{H}$ is compact in `AllocMatrix N K`. -/
theorem isCompact_allocSimplex (N K : ℕ) : IsCompact (allocSimplex N K) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_allocSimplex N K) (isBounded_allocSimplex N K)

/-- Uniform frame slotted ALOHA resource allocation matrix $A_{i,k} = 1/K$ for all devices $i$ and
resources $k$ (Section V.A). -/
noncomputable def uniformAlloc (N K : ℕ) : AllocMatrix N K :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ) / (K : ℝ)

@[simp]
lemma uniformAlloc_apply (N K : ℕ) (i : Fin N) (k : Fin K) :
    uniformAlloc N K (i, k) = (1 : ℝ) / (K : ℝ) :=
  rfl

/-- For $K > 0$, the uniform frame slotted ALOHA allocation lies in $\mathcal{H}$. -/
theorem uniformAlloc_mem_allocSimplex {N K : ℕ} (hK : 0 < K) :
    uniformAlloc N K ∈ allocSimplex N K := by
  rw [mem_allocSimplex_iff]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  constructor
  · intro i k
    simp only [uniformAlloc_apply]
    positivity
  · intro i
    simp [uniformAlloc_apply, hK_pos.ne']

/-- For $K > 0$, the feasible allocation set $\mathcal{H}$ is nonempty. -/
theorem allocSimplex_nonempty {N K : ℕ} (hK : 0 < K) :
    (allocSimplex N K).Nonempty :=
  ⟨uniformAlloc N K, uniformAlloc_mem_allocSimplex hK⟩

/-! ### Instantaneous and expected throughput (Section II & III.A) -/

/-- Probability that no active device $j \ne i$ selects resource $k$ under allocation matrix
$\mathbf{A}$ and activity profile $\mathbf{X}$:
$$\prod_{j \ne i} (1 - X_j A_{j,k}) = \prod_{j \ne i} (1 - A_{j,k})^{X_j}.$$ -/
def otherNoSelectProb {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (i : Fin N) (k : Fin K) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, if X j then 1 - A (j, k) else 1

lemma otherNoSelectProb_eq_prod_sub_mul {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (i : Fin N) (k : Fin K) :
    otherNoSelectProb A X i k =
      ∏ j ∈ Finset.univ.erase i, (1 - activityIndicator X j * A (j, k)) := by
  unfold otherNoSelectProb activityIndicator
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

lemma otherNoSelectProb_eq_prod_pow {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (i : Fin N) (k : Fin K) :
    otherNoSelectProb A X i k =
      ∏ j ∈ Finset.univ.erase i, (1 - A (j, k)) ^ (if X j then (1 : ℕ) else 0) := by
  unfold otherNoSelectProb
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

lemma otherNoSelectProb_nonneg {N K : ℕ} {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K)
    (X : ActivityProfile N) (i : Fin N) (k : Fin K) :
    0 ≤ otherNoSelectProb A X i k := by
  unfold otherNoSelectProb
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs
  · linarith [hA.2.1 j k]
  · norm_num

lemma otherNoSelectProb_le_one {N K : ℕ} {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K)
    (X : ActivityProfile N) (i : Fin N) (k : Fin K) :
    otherNoSelectProb A X i k ≤ 1 := by
  unfold otherNoSelectProb
  calc
    (∏ j ∈ Finset.univ.erase i, if X j then 1 - A (j, k) else 1)
      ≤ ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
        gcongr with j _
        · intro j _
          split_ifs
          · linarith [hA.2.1 j k]
          · norm_num
        · split_ifs
          · linarith [hA.1 j k]
          · norm_num
    _ = 1 := Finset.prod_const_one

/-- Conditional expected throughput $T_i(\mathbf{A}; \mathbf{X})$ of device $i$ given activity
profile $\mathbf{X}$ (`\eqref{eq:T_i}`):
$$T_i(\mathbf{A}; \mathbf{X}) = X_i \sum_{k=1}^K A_{i,k} \prod_{j \ne i} (1 - A_{j,k})^{X_j}.$$ -/
def deviceThroughput {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N) (i : Fin N) : ℝ :=
  activityIndicator X i * ∑ k : Fin K, A (i, k) * otherNoSelectProb A X i k

/-- Equivalence of `deviceThroughput` with the exponentiated product formula `\eqref{eq:T_i}`. -/
theorem deviceThroughput_eq_pow_form {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (i : Fin N) :
    deviceThroughput A X i =
      activityIndicator X i *
        ∑ k : Fin K, A (i, k) *
          ∏ j ∈ Finset.univ.erase i, (1 - A (j, k)) ^ (if X j then (1 : ℕ) else 0) := by
  simp only [deviceThroughput, otherNoSelectProb_eq_prod_pow]

lemma deviceThroughput_nonneg {N K : ℕ} {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K)
    (X : ActivityProfile N) (i : Fin N) :
    0 ≤ deviceThroughput A X i := by
  refine mul_nonneg (activityIndicator_nonneg X i) ?_
  refine Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hA.1 i k) (otherNoSelectProb_nonneg hA X i k)

lemma deviceThroughput_le_one {N K : ℕ} {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K)
    (X : ActivityProfile N) (i : Fin N) :
    deviceThroughput A X i ≤ 1 := by
  have hsum : ∑ k : Fin K, A (i, k) * otherNoSelectProb A X i k ≤ 1 := by
    calc
      ∑ k : Fin K, A (i, k) * otherNoSelectProb A X i k
        ≤ ∑ k : Fin K, A (i, k) * 1 := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (otherNoSelectProb_le_one hA X i k) (hA.1 i k)
      _ = 1 := by simp [hA.2.2 i]
  have hnonneg : 0 ≤ ∑ k : Fin K, A (i, k) * otherNoSelectProb A X i k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.1 i k) (otherNoSelectProb_nonneg hA X i k)
  calc
    deviceThroughput A X i
      ≤ 1 * ∑ k : Fin K, A (i, k) * otherNoSelectProb A X i k :=
        mul_le_mul_of_nonneg_right (activityIndicator_le_one X i) hnonneg
    _ ≤ 1 := by linarith

/-- Total conditional throughput
$T^{\mathbf{X}}(\mathbf{A}) = \sum_{i=1}^N T_i(\mathbf{A}; \mathbf{X})$ across all $N$ devices
given activity profile $\mathbf{X}$. -/
def instThroughput {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N) : ℝ :=
  ∑ i : Fin N, deviceThroughput A X i

lemma instThroughput_nonneg {N K : ℕ} {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K)
    (X : ActivityProfile N) :
    0 ≤ instThroughput A X :=
  Finset.sum_nonneg fun i _ ↦ deviceThroughput_nonneg hA X i

lemma instThroughput_le_card {N K : ℕ} {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K)
    (X : ActivityProfile N) :
    instThroughput A X ≤ N := by
  calc
    instThroughput A X ≤ ∑ _i : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ deviceThroughput_le_one hA X i
    _ = N := by simp

/-- Expected network throughput
$T(\mathbf{A}; P) = \mathbb{E}_{\mathbf{X} \sim P}[T^{\mathbf{X}}(\mathbf{A})]$ under a general
joint activity distribution $P$ on $\{0, 1\}^N$ (`\eqref{eq:opt_prob}`). -/
def expectedThroughputDist {N K : ℕ} (P : ActivityProfile N → ℝ) (A : AllocMatrix N K) : ℝ :=
  ∑ X : ActivityProfile N, P X * instThroughput A X

/-- Expected network throughput $T(\mathbf{A}; \mathbf{p})$ under independent Bernoulli device
activity with parameter vector $\mathbf{p} \in [0, 1]^N$. -/
def expectedThroughput {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) : ℝ :=
  expectedThroughputDist (bernoulliJointDist p) A

/-- Closed-form multilinear expression for the expected network throughput under independent
Bernoulli device activity $\mathbf{X} \sim \mathrm{Bernoulli}(\mathbf{p})$:
$$T(\mathbf{A}; \mathbf{p}) =
  \sum_{i=1}^N p_i \sum_{k=1}^K A_{i,k} \prod_{j \ne i} (1 - p_j A_{j,k}).$$ -/
def closedFormThroughput {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) : ℝ :=
  ∑ i : Fin N, p i * ∑ k : Fin K, A (i, k) * ∏ j ∈ Finset.univ.erase i, (1 - p j * A (j, k))

/-- Normalized expected throughput
$T^N(\mathbf{A}; \mathbf{p}) = T(\mathbf{A}; \mathbf{p}) / \sum_{i=1}^N p_i$ relative to the
expected number of active devices per frame (Section IV.A & V.A). -/
noncomputable def normalizedThroughput {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) : ℝ :=
  expectedThroughput p A / ∑ i : Fin N, p i

/-- Helper factor for `sum_bernoulliOtherDist_otherNoSelectProb`. -/
private def bernoulliSlotFactor {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K)
    (i : Fin N) (k : Fin K) (j : {j : Fin N // j ≠ i}) (c : Bool) : ℝ :=
  bernoulliMarginal (p j.1) c * (if c then 1 - A (j.1, k) else 1)

/-- Helper lemma: expectation of $\prod_{j \ne i} (1 - X_j A_{j,k})$ over the leave-one-out
independent Bernoulli distribution equals $\prod_{j \ne i} (1 - p_j A_{j,k})$. -/
lemma sum_bernoulliOtherDist_otherNoSelectProb {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K)
    (i : Fin N) (k : Fin K) (b : Bool) :
    (∑ x : {j : Fin N // j ≠ i} → Bool,
        bernoulliOtherDist p i x *
          otherNoSelectProb A (ProbabilityTheory.extendProfile i b x) i k) =
      ∏ j ∈ Finset.univ.erase i, (1 - p j * A (j, k)) := by
  have h_term : ∀ x : {j : Fin N // j ≠ i} → Bool,
      bernoulliOtherDist p i x *
        otherNoSelectProb A (ProbabilityTheory.extendProfile i b x) i k =
      ∏ j : {j : Fin N // j ≠ i}, bernoulliSlotFactor p A i k j (x j) := by
    intro x
    unfold bernoulliOtherDist otherNoSelectProb bernoulliSlotFactor
    rw [ProbabilityTheory.otherTypeDist_apply]
    rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ProbabilityTheory.extendProfile_ne j.2]
  simp_rw [h_term]
  rw [← Fintype.prod_sum]
  have h_factor : ∀ j : {j : Fin N // j ≠ i},
      (∑ c : Bool, bernoulliSlotFactor p A i k j c) = 1 - p j.1 * A (j.1, k) := by
    intro j
    unfold bernoulliSlotFactor
    rw [Fintype.sum_bool]
    simp only [bernoulliMarginal_true, bernoulliMarginal_false, ↓reduceIte,
      Bool.false_eq_true, mul_one]
    ring
  simp_rw [h_factor]
  symm
  exact Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)
    (fun j ↦ 1 - p j * A (j, k))

/-- Under independent Bernoulli device activity $\mathbf{X} \sim \mathrm{Bernoulli}(\mathbf{p})$,
the expected throughput $T(\mathbf{A}; \mathbf{p}) = \mathbb{E}[T^{\mathbf{X}}(\mathbf{A})]$
equals the multilinear closed form
$\sum_{i=1}^N p_i \sum_{k=1}^K A_{i,k} \prod_{j \ne i} (1 - p_j A_{j,k})$. -/
theorem expectedThroughput_eq_closedFormThroughput {N K : ℕ} (p : Fin N → ℝ)
    (A : AllocMatrix N K) :
    expectedThroughput p A = closedFormThroughput p A := by
  unfold expectedThroughput expectedThroughputDist instThroughput closedFormThroughput
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := fun _ ↦ Bool) i]
  rw [Fintype.sum_bool]
  have h_false : (∑ x : {j : Fin N // j ≠ i} → Bool,
      bernoulliJointDist p (ProbabilityTheory.extendProfile i false x) *
        deviceThroughput A (ProbabilityTheory.extendProfile i false x) i) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [deviceThroughput, activityIndicator]
  rw [h_false, add_zero]
  have h_true : ∀ x : {j : Fin N // j ≠ i} → Bool,
      bernoulliJointDist p (ProbabilityTheory.extendProfile i true x) *
        deviceThroughput A (ProbabilityTheory.extendProfile i true x) i =
      p i * ∑ k : Fin K, A (i, k) *
        (bernoulliOtherDist p i x *
          otherNoSelectProb A (ProbabilityTheory.extendProfile i true x) i k) := by
    intro x
    rw [bernoulliJointDist_eq_mul_otherDist p i (ProbabilityTheory.extendProfile i true x)]
    simp only [ProbabilityTheory.extendProfile_self, ↓reduceIte,
      ProbabilityTheory.restrictOther_extendProfile, deviceThroughput, activityIndicator, one_mul]
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [h_true, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, sum_bernoulliOtherDist_otherNoSelectProb]

lemma expectedThroughputDist_nonneg {N K : ℕ} {P : ActivityProfile N → ℝ}
    (hP : ProbabilityTheory.IsProbDist P) {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K) :
    0 ≤ expectedThroughputDist P A :=
  Finset.sum_nonneg fun X _ ↦ mul_nonneg (hP.1 X) (instThroughput_nonneg hA X)

lemma expectedThroughputDist_le_card {N K : ℕ} {P : ActivityProfile N → ℝ}
    (hP : ProbabilityTheory.IsProbDist P) {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K) :
    expectedThroughputDist P A ≤ N := by
  calc
    expectedThroughputDist P A ≤ ∑ X : ActivityProfile N, P X * (N : ℝ) := by
      refine Finset.sum_le_sum fun X _ ↦
        mul_le_mul_of_nonneg_left (instThroughput_le_card hA X) (hP.1 X)
    _ = (∑ X : ActivityProfile N, P X) * N := by rw [← Finset.sum_mul]
    _ = N := by rw [hP.2, one_mul]

/-! ### Continuity and existence of optimal allocation matrices (`\eqref{eq:opt_prob}`) -/

/-- Continuity of `otherNoSelectProb · X i k` as a polynomial function of the allocation matrix. -/
theorem continuous_otherNoSelectProb {N K : ℕ} (X : ActivityProfile N) (i : Fin N) (k : Fin K) :
    Continuous (fun A : AllocMatrix N K ↦ otherNoSelectProb A X i k) := by
  simp_rw [otherNoSelectProb_eq_prod_sub_mul]
  fun_prop

/-- Continuity of per-device instantaneous throughput $T_i(\cdot; \mathbf{X})$. -/
theorem continuous_deviceThroughput {N K : ℕ} (X : ActivityProfile N) (i : Fin N) :
    Continuous (fun A : AllocMatrix N K ↦ deviceThroughput A X i) := by
  unfold deviceThroughput
  have h := fun k : Fin K ↦ continuous_otherNoSelectProb (K := K) X i k
  fun_prop

/-- Continuity of total instantaneous throughput $T^{\mathbf{X}}(\cdot)$. -/
theorem continuous_instThroughput {N K : ℕ} (X : ActivityProfile N) :
    Continuous (fun A : AllocMatrix N K ↦ instThroughput A X) := by
  unfold instThroughput
  have h := fun i : Fin N ↦ continuous_deviceThroughput (K := K) X i
  fun_prop

/-- Continuity of expected throughput $T(\cdot; P)$ under any joint distribution $P$. -/
theorem continuous_expectedThroughputDist {N K : ℕ} (P : ActivityProfile N → ℝ) :
    Continuous (fun A : AllocMatrix N K ↦ expectedThroughputDist P A) := by
  unfold expectedThroughputDist
  have h := fun X : ActivityProfile N ↦ continuous_instThroughput (K := K) X
  fun_prop

/-- Continuity of expected throughput $T(\cdot; \mathbf{p})$ under independent Bernoulli
activity. -/
theorem continuous_expectedThroughput {N K : ℕ} (p : Fin N → ℝ) :
    Continuous (fun A : AllocMatrix N K ↦ expectedThroughput p A) :=
  continuous_expectedThroughputDist (bernoulliJointDist p)

/-- Existence of an optimal allocation matrix $\mathbf{A}^* \in \mathcal{H}$ maximizing the
expected throughput $T(\mathbf{A}; P)$ over $\mathcal{H}$ for $K > 0$ (`\eqref{eq:opt_prob}`). -/
theorem exists_maximizer_expectedThroughputDist {N K : ℕ} (hK : 0 < K)
    (P : ActivityProfile N → ℝ) :
    ∃ A_star ∈ allocSimplex N K,
      ∀ A ∈ allocSimplex N K,
        expectedThroughputDist P A ≤ expectedThroughputDist P A_star :=
  (isCompact_allocSimplex N K).exists_isMaxOn (allocSimplex_nonempty hK)
    (continuous_expectedThroughputDist P).continuousOn

/-- Existence of an optimal allocation matrix $\mathbf{A}^* \in \mathcal{H}$ maximizing the
expected throughput $T(\mathbf{A}; \mathbf{p})$ under independent Bernoulli activity for $K > 0$
(`\eqref{eq:opt_prob}`). -/
theorem exists_maximizer_expectedThroughput {N K : ℕ} (hK : 0 < K) (p : Fin N → ℝ) :
    ∃ A_star ∈ allocSimplex N K,
      ∀ A ∈ allocSimplex N K,
        expectedThroughput p A ≤ expectedThroughput p A_star :=
  exists_maximizer_expectedThroughputDist hK (bernoulliJointDist p)

end Papers.arxiv_2407_18806
