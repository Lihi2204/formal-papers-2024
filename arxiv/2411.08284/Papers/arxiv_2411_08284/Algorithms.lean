module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan
   Zhou, Zheng-Hai Huang, "Dynamic thresholding algorithm with memory for linear inverse
   problems", arXiv:2411.08284, https://arxiv.org/abs/2411.08284, DOI:
   https://doi.org/10.1088/1361-6420/ad9d73. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08284.Basic
public import Papers.arxiv_2411_08284.SelectionRatio
public import Papers.arxiv_2411_08284.RateFunctions

/-!
# PGROTP and DTAM Algorithms, Dynamic Index Selection, and Selection-Ratio Bounds

Formalization of Partial Gradient Relaxed Optimal $k$-Thresholding Pursuit (PGROTP, Algorithm 1),
the Dynamic Thresholding Algorithm with Memory (DTAM, Algorithm 2), candidate support cardinality
bounds (Remark 2.7), the dynamic index-selection norm inequality for centered generalized means
(Lemma 3.1), and norm-equivalence selection-ratio bounds (Remark 3.10) from Zhong-Feng Sun,
Yun-Bin Zhao, Jin-Chuan Zhou, and Zheng-Hai Huang, *Dynamic Thresholding Algorithm with Memory for
Linear Inverse Problems* (`arXiv:2411.08284`).

## Main declarations

* **PGROTP (Algorithm 1)**: `pgrotpSimplex`, `isCompact_pgrotpSimplex`,
  `nonempty_pgrotpSimplex`, `IsPGROTPWeightMinimizer`, `exists_isPGROTPWeightMinimizer`,
  `lsNegGrad`, `IsPGROTPStep`, `exists_pgrotpStep`, `IsPGROTPSeq`, `pgrotpIter`,
  `pgrotpIter_zero`, `isPGROTPSeq_pgrotpIter`.
* **DTAM (Algorithm 2)**: `dtamSearchDir`, `dtamRatioSubvec`,
  `norm_subvec_topMagIndices_restrict_of_le`, `norm_subvec_topMagIndices_restrict`,
  `dtamRatioSubvec_mem_unitCube`, `norm_dtamRatioSubvec`, `norm_dtamRatioSubvec_self`,
  `dtamDynamicIndex`, `dtamDynamicIndex_spec`, `dtamSubspaceSimplex`,
  `isCompact_dtamSubspaceSimplex`, `nonempty_dtamSubspaceSimplex`, `IsDTAMWeightMinimizer`,
  `exists_isDTAMWeightMinimizer`, `dtamCandidateSupport`, `IsDTAMStep`, `IsDTAMSeq`,
  `dtamIter`, `dtamIter_zero`, `isDTAMSeq_dtamIter`.
* **Dimension and selection-ratio bounds (Remark 2.7, Lemma 3.1, Remark 3.10)**:
  `card_dtamCandidateSupport_le`, `dtam_selection_norm_ge`, `SatisfiesSelectionRatioBound`,
  `satisfiesSelectionRatioBound_centeredGenMean`, `satisfiesSelectionRatioBound_of_norm_equiv`,
  `satisfiesSelectionRatioBound_norm`.

## Source correspondence

Anchored to `SZZH_IOP_2024aXr.tex`:
* Algorithm 1: `pgrotpSimplex`, `IsPGROTPWeightMinimizer`,
  `lsNegGrad`, `IsPGROTPStep`, `IsPGROTPSeq`, `pgrotpIter`.
* Algorithm 2: `dtamSearchDir`, `dtamRatioSubvec`,
  `dtamDynamicIndex`, `dtamSubspaceSimplex`, `IsDTAMWeightMinimizer`, `dtamCandidateSupport`,
  `IsDTAMStep`, `IsDTAMSeq`, `dtamIter`.
* Remark 2.7: `card_dtamCandidateSupport_le`.
* Lemma 3.1: `dtam_selection_norm_ge`.
* Remark 3.10: `SatisfiesSelectionRatioBound`,
  `satisfiesSelectionRatioBound_centeredGenMean`, `satisfiesSelectionRatioBound_of_norm_equiv`,
  `satisfiesSelectionRatioBound_norm`.

## Formalization notes

* Lemma 3.1 (Eq. (3.2)) claims $g(\gamma) < 1$ unconditionally;
  `dtam_selection_norm_ge` holds with the sharp bound $g(\gamma) \le 1$ from
  `SelectionRatio.lean` (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_08284

open _root_.Papers.arxiv_2411_08284.EuclideanSpace
open _root_.Papers.arxiv_2411_08284.Matrix
open _root_.Papers.arxiv_2411_08284.Convex
open _root_.Papers.arxiv_2411_08284.Optimization

/-! ### 1. PGROTP Algorithm (Algorithm 1) -/

section PGROTP

private lemma continuous_sum_finset {n : ℕ} (S : Finset (Fin n)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ S, w i) := by
  classical
  refine Finset.induction_on S (by simpa using continuous_const) fun a s ha ih ↦ ?_
  simp only [Finset.sum_insert ha]
  exact (PiLp.continuous_apply 2 _ a).add ih

/-- The capped probability simplex $\{w \in \mathbb{R}^n : \sum_{i=1}^n w_i = k,\;
0 \le w_i \le 1\}$ used in the weight-relaxation subproblem of PGROTP. -/
def pgrotpSimplex (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | (∑ i : Fin n, w i = (k : ℝ)) ∧ ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1}

/-- Explicit set formula for `pgrotpSimplex`. -/
theorem pgrotpSimplex_def (n k : ℕ) :
    pgrotpSimplex n k = {w | (∑ i : Fin n, w i = (k : ℝ)) ∧ ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1} := by
  simp [pgrotpSimplex]

@[simp, grind =]
theorem mem_pgrotpSimplex_iff {n k : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ pgrotpSimplex n k ↔ (∑ i : Fin n, w i = (k : ℝ)) ∧ ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1 := by
  simp [pgrotpSimplex]

/-- Compactness of `pgrotpSimplex n k` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_pgrotpSimplex (n k : ℕ) : IsCompact (pgrotpSimplex n k) := by
  have heq : pgrotpSimplex n k = unitCube n ∩ {w | ∑ i : Fin n, w i = (k : ℝ)} := by
    ext w
    simp only [mem_pgrotpSimplex_iff, Set.mem_inter_iff, mem_unitCube_iff, Set.mem_Icc,
      Set.mem_ofPred_eq, and_comm]
  rw [heq]
  have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, w i = (k : ℝ)} :=
    isClosed_singleton.preimage (continuous_sum_finset Finset.univ)
  exact (isCompact_unitCube n).inter_right hclosed

/-- Every indicator vector `indVec Ω` of a $k$-element subset $\Omega \subseteq \{0, \dots, n - 1\}$
belongs to `pgrotpSimplex n k`. -/
theorem indVec_mem_pgrotpSimplex {n k : ℕ} {Ω : Finset (Fin n)} (hΩ : Ω.card = k) :
    indVec Ω ∈ pgrotpSimplex n k :=
  ⟨by rw [sum_indVec, hΩ], indVec_apply_bounds Ω⟩

/-- Nonemptiness of `pgrotpSimplex n k` whenever $k \le n$. -/
theorem nonempty_pgrotpSimplex {n k : ℕ} (hk : k ≤ n) : (pgrotpSimplex n k).Nonempty := by
  rcases Finset.exists_subset_card_eq (by simpa using hk : k ≤ (Finset.univ : Finset (Fin n)).card)
    with ⟨Ω, _, hΩ⟩
  exact ⟨indVec Ω, indVec_mem_pgrotpSimplex hΩ⟩

/-- Optimality predicate for the PGROTP weight subproblem
$w \in \arg\min_{w' \in \mathrm{pgrotpSimplex}(n, k)} \|y - A(u \circ w')\|_2^2$. -/
def IsPGROTPWeightMinimizer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  w ∈ pgrotpSimplex n k ∧ ∀ w' ∈ pgrotpSimplex n k,
    ‖y - A.toEuclideanLin (hadamard u w)‖ ^ 2 ≤ ‖y - A.toEuclideanLin (hadamard u w')‖ ^ 2

/-- Explicit formula for `IsPGROTPWeightMinimizer`. -/
theorem isPGROTPWeightMinimizer_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (w : EuclideanSpace ℝ (Fin n)) :
    IsPGROTPWeightMinimizer A y u k w =
      (w ∈ pgrotpSimplex n k ∧ ∀ w' ∈ pgrotpSimplex n k,
        ‖y - A.toEuclideanLin (hadamard u w)‖ ^ 2 ≤
          ‖y - A.toEuclideanLin (hadamard u w')‖ ^ 2) := by
  simp [IsPGROTPWeightMinimizer]

@[simp, grind =]
theorem isPGROTPWeightMinimizer_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    {w : EuclideanSpace ℝ (Fin n)} :
    IsPGROTPWeightMinimizer A y u k w ↔
      w ∈ pgrotpSimplex n k ∧ ∀ w' ∈ pgrotpSimplex n k,
        ‖y - A.toEuclideanLin (hadamard u w)‖ ^ 2 ≤
          ‖y - A.toEuclideanLin (hadamard u w')‖ ^ 2 := by
  simp [IsPGROTPWeightMinimizer]

private lemma continuous_hadamard_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ hadamard u w) := by
  have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦ hadamard u w) =
      fun w ↦ WithLp.toLp 2 fun i ↦ u i * w i := by
    ext w i; simp
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i))

private lemma continuous_lsWeightedObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖y - A.toEuclideanLin (hadamard u w)‖ ^ 2) :=
  ((continuous_const.sub ((LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).comp
    (continuous_hadamard_right u))).norm).pow 2

/-- Existence of a minimizer for the PGROTP weight subproblem whenever $k \le n$. -/
theorem exists_isPGROTPWeightMinimizer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k ≤ n) :
    ∃ w : EuclideanSpace ℝ (Fin n), IsPGROTPWeightMinimizer A y u k w := by
  rcases (isCompact_pgrotpSimplex n k).exists_isMinOn (nonempty_pgrotpSimplex hk)
    (continuous_lsWeightedObj A y u).continuousOn with ⟨w, hw_mem, hw_min⟩
  exact ⟨w, hw_mem, fun w' hw' ↦ hw_min hw'⟩

/-- Negative gradient $A^\top (y - A x)$ of the least-squares objective
$\frac{1}{2}\|y - A x\|_2^2$. -/
noncomputable def lsNegGrad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  A.transpose.toEuclideanLin (y - A.toEuclideanLin x)

/-- Explicit formula for `lsNegGrad`. -/
theorem lsNegGrad_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    lsNegGrad A y x = A.transpose.toEuclideanLin (y - A.toEuclideanLin x) := by
  simp [lsNegGrad]

/-- Normal-equation identity `(lsNegGrad A y uStar)_Ω = 0` for any support-constrained
least-squares minimizer `uStar` on `Ω`. -/
theorem restrict_lsNegGrad_eq_zero_of_isSupportLSMinimizer {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)} {Ω : Finset (Fin n)}
    {uStar : EuclideanSpace ℝ (Fin n)} (hu : IsSupportLSMinimizer A y Ω uStar) :
    restrict Ω (lsNegGrad A y uStar) = 0 :=
  hu.restrict_transpose_residual_eq_zero

/-- Single-step transition predicate for PGROTP (Algorithm 1): given $x^p$, form
$u^p = x^p + \mathcal{H}_{\bar{q}}(A^\top (y - A x^p))$, solve the weight relaxation
for $w^p$, and set $x^{p+1}$ as a least-squares minimizer supported on
$\mathcal{L}_k(u^p \circ w^p)$. -/
def IsPGROTPStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (qbar k : ℕ) (xCurr xNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ w : EuclideanSpace ℝ (Fin n),
    let u := xCurr + hardThresholdVec qbar (lsNegGrad A y xCurr)
    IsPGROTPWeightMinimizer A y u k w ∧
      IsSupportLSMinimizer A y (topMagIndices k (hadamard u w)) xNext

/-- Explicit formula for `IsPGROTPStep`. -/
theorem isPGROTPStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (qbar k : ℕ) (xCurr xNext : EuclideanSpace ℝ (Fin n)) :
    IsPGROTPStep A y qbar k xCurr xNext =
      (∃ w : EuclideanSpace ℝ (Fin n),
        let u := xCurr + hardThresholdVec qbar (lsNegGrad A y xCurr)
        IsPGROTPWeightMinimizer A y u k w ∧
          IsSupportLSMinimizer A y (topMagIndices k (hadamard u w)) xNext) := by
  simp [IsPGROTPStep]

@[simp, grind =]
theorem isPGROTPStep_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {qbar k : ℕ} {xCurr xNext : EuclideanSpace ℝ (Fin n)} :
    IsPGROTPStep A y qbar k xCurr xNext ↔
      ∃ w : EuclideanSpace ℝ (Fin n),
        let u := xCurr + hardThresholdVec qbar (lsNegGrad A y xCurr)
        IsPGROTPWeightMinimizer A y u k w ∧
          IsSupportLSMinimizer A y (topMagIndices k (hadamard u w)) xNext := by
  simp [IsPGROTPStep]

/-- Any next iterate produced by a PGROTP step has support cardinality at most $k$. -/
theorem IsPGROTPStep.card_support_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {qbar k : ℕ} {xCurr xNext : EuclideanSpace ℝ (Fin n)}
    (hstep : IsPGROTPStep A y qbar k xCurr xNext) : (support xNext).card ≤ k := by
  rcases hstep with ⟨w, _, hls⟩
  rw [isSupportLSMinimizer_iff] at hls
  exact (Finset.card_le_card hls.1).trans (card_topMagIndices_le k _)

/-- Unconditional existence of a valid next iterate for PGROTP when $k \le n$. -/
theorem exists_pgrotpStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (qbar : ℕ) {k : ℕ} (hk : k ≤ n)
    (xCurr : EuclideanSpace ℝ (Fin n)) :
    ∃ xNext : EuclideanSpace ℝ (Fin n), IsPGROTPStep A y qbar k xCurr xNext := by
  let u := xCurr + hardThresholdVec qbar (lsNegGrad A y xCurr)
  rcases exists_isPGROTPWeightMinimizer A y u hk with ⟨w, hw⟩
  rcases exists_isSupportLSMinimizer A y (topMagIndices k (hadamard u w)) with ⟨xNext, hxNext⟩
  exact ⟨xNext, w, hw, hxNext⟩

/-- Predicate asserting that `xSeq` is a valid PGROTP iterate sequence. -/
def IsPGROTPSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (qbar k : ℕ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ p : ℕ, IsPGROTPStep A y qbar k (xSeq p) (xSeq (p + 1))

/-- Explicit formula for `IsPGROTPSeq`. -/
theorem isPGROTPSeq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (qbar k : ℕ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsPGROTPSeq A y qbar k xSeq =
      (∀ p : ℕ, IsPGROTPStep A y qbar k (xSeq p) (xSeq (p + 1))) := by
  simp [IsPGROTPSeq]

@[simp, grind =]
theorem isPGROTPSeq_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {qbar k : ℕ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsPGROTPSeq A y qbar k xSeq ↔ ∀ p : ℕ, IsPGROTPStep A y qbar k (xSeq p) (xSeq (p + 1)) := by
  simp [IsPGROTPSeq]

/-- Canonical PGROTP iterate trajectory initialized at $x^0$ (defaulting to $0$ if $k > n$). -/
noncomputable def pgrotpIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (qbar k : ℕ) (x0 : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x0
  | p + 1 =>
    if hk : k ≤ n then
      (exists_pgrotpStep A y qbar hk (pgrotpIter A y qbar k x0 p)).choose
    else 0

@[simp, grind =]
theorem pgrotpIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (qbar k : ℕ) (x0 : EuclideanSpace ℝ (Fin n)) :
    pgrotpIter A y qbar k x0 0 = x0 := by
  simp [pgrotpIter]

/-- When $k \le n$, `pgrotpIter A y qbar k x0` is a valid PGROTP iterate sequence. -/
theorem isPGROTPSeq_pgrotpIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (qbar : ℕ) {k : ℕ} (hk : k ≤ n)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    IsPGROTPSeq A y qbar k (pgrotpIter A y qbar k x0) := fun p ↦ by
  simp only [pgrotpIter, hk, ↓reduceDIte]
  exact (exists_pgrotpStep A y qbar hk (pgrotpIter A y qbar k x0 p)).choose_spec

end PGROTP

/-! ### 2. DTAM Algorithm (Algorithm 2) -/

section DTAM

/-- Memory-based search direction $r^p = \sum_{j=0}^p \beta^{p - j} A^\top (y - A x^j)$ in
Step S1 of DTAM. -/
noncomputable def dtamSearchDir {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ j ∈ Finset.range (p + 1), β ^ (p - j) • lsNegGrad A y (xSeq j)

/-- Explicit formula for `dtamSearchDir`. -/
theorem dtamSearchDir_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    dtamSearchDir A y β xSeq p =
      ∑ j ∈ Finset.range (p + 1), β ^ (p - j) • lsNegGrad A y (xSeq j) := by
  simp [dtamSearchDir]

@[simp, grind =]
theorem dtamSearchDir_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    dtamSearchDir A y β xSeq 0 = lsNegGrad A y (xSeq 0) := by
  simp [dtamSearchDir]

/-- Recursive relation $r^{p+1} = \hat{r}^{p+1} + \beta r^p$ for the DTAM search direction. -/
theorem dtamSearchDir_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    dtamSearchDir A y β xSeq (p + 1) =
      lsNegGrad A y (xSeq (p + 1)) + β • dtamSearchDir A y β xSeq p := by
  rw [dtamSearchDir_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, add_comm,
    dtamSearchDir_def, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ', mul_smul]

/-- Normalized $k$-dimensional magnitude ratio subvector
$|r_{(i, k)}| / \|r_{(k, k)}\|_2 \in [0, 1]^k$ used in the DTAM dynamic index selection rule. -/
noncomputable def dtamRatioSubvec {n : ℕ} (k : ℕ) (r : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    EuclideanSpace ℝ (Fin k) :=
  let Ωi := topMagIndices i r
  let Ωk := topMagIndices k r
  let rik := subvec k Ωk (restrict Ωi r)
  let rkk := subvec k Ωk (restrict Ωk r)
  ‖rkk‖⁻¹ • absVec rik

/-- Explicit formula for `dtamRatioSubvec`. -/
theorem dtamRatioSubvec_def {n : ℕ} (k : ℕ) (r : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    dtamRatioSubvec k r i =
      ‖subvec k (topMagIndices k r) (restrict (topMagIndices k r) r)‖⁻¹ •
        absVec (subvec k (topMagIndices k r) (restrict (topMagIndices i r) r)) := by
  simp [dtamRatioSubvec]

/-- When $i \le k \le n$, the $k$-subvector of $r_{\Omega_i}$ supported on $\Omega_k$ has the same
Euclidean norm as $r_{\Omega_i}$. -/
theorem norm_subvec_topMagIndices_restrict_of_le {n k i : ℕ} (hi : i ≤ k) (hk : k ≤ n)
    (r : EuclideanSpace ℝ (Fin n)) :
    ‖subvec k (topMagIndices k r) (restrict (topMagIndices i r) r)‖ =
      ‖restrict (topMagIndices i r) r‖ := by
  rw [norm_subvec_of_card_eq (card_topMagIndices_eq_of_le hk r), restrict_restrict,
    Finset.inter_eq_right.mpr (topMagIndices_mono hi r)]

/-- When $k \le n$, the $k$-subvector $r_{(k, k)}$ has the same Euclidean norm as
$r_{\Omega_k}$. -/
theorem norm_subvec_topMagIndices_restrict {n k : ℕ} (hk : k ≤ n)
    (r : EuclideanSpace ℝ (Fin n)) :
    ‖subvec k (topMagIndices k r) (restrict (topMagIndices k r) r)‖ =
      ‖restrict (topMagIndices k r) r‖ :=
  norm_subvec_topMagIndices_restrict_of_le le_rfl hk r

/-- Whenever $i \le k \le n$, `dtamRatioSubvec k r i` lies in the closed unit hypercube
$[0, 1]^k$. -/
theorem dtamRatioSubvec_mem_unitCube {n k i : ℕ} (hi : i ≤ k) (hk : k ≤ n)
    (r : EuclideanSpace ℝ (Fin n)) :
    dtamRatioSubvec k r i ∈ unitCube k := by
  rw [mem_unitCube_iff]
  intro t
  let rik := subvec k (topMagIndices k r) (restrict (topMagIndices i r) r)
  let rkk := subvec k (topMagIndices k r) (restrict (topMagIndices k r) r)
  have hval : dtamRatioSubvec k r i t = ‖rkk‖⁻¹ * |rik t| := by
    simp [dtamRatioSubvec, rik, rkk]
  rw [Set.mem_Icc, hval]
  refine ⟨mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (abs_nonneg _), ?_⟩
  by_cases hrkk : ‖rkk‖ = 0
  · simp [hrkk]
  · have hpos : 0 < ‖rkk‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hrkk)
    have hcoord : |rik t| ≤ ‖rik‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le rik t
    have hnorm_le : ‖rik‖ ≤ ‖rkk‖ := by
      dsimp only [rik, rkk]
      rw [norm_subvec_topMagIndices_restrict_of_le hi hk r,
        norm_subvec_topMagIndices_restrict hk r]
      exact norm_restrict_mono (topMagIndices_mono hi r) r
    calc ‖rkk‖⁻¹ * |rik t| ≤ ‖rkk‖⁻¹ * ‖rkk‖ :=
          mul_le_mul_of_nonneg_left (hcoord.trans hnorm_le) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hrkk

/-- Norm identity $\|r_{(i, k)}\|_2 / \|r_{(k, k)}\|_2 = \|r_{\Omega_i}\|_2 / \|r_{\Omega_k}\|_2$
for `dtamRatioSubvec k r i` when $i \le k \le n$. -/
theorem norm_dtamRatioSubvec {n k i : ℕ} (hi : i ≤ k) (hk : k ≤ n)
    (r : EuclideanSpace ℝ (Fin n)) :
    ‖dtamRatioSubvec k r i‖ =
      ‖restrict (topMagIndices i r) r‖ / ‖restrict (topMagIndices k r) r‖ := by
  rw [dtamRatioSubvec_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, norm_absVec,
    norm_subvec_topMagIndices_restrict_of_le hi hk r,
    norm_subvec_topMagIndices_restrict hk r, div_eq_inv_mul]

/-- When $k \le n$ and $r_{\Omega_k} \ne 0$, `dtamRatioSubvec k r k` is a unit vector in
$\mathbb{R}^k$. -/
theorem norm_dtamRatioSubvec_self {n k : ℕ} (hk : k ≤ n) {r : EuclideanSpace ℝ (Fin n)}
    (hr : restrict (topMagIndices k r) r ≠ 0) :
    ‖dtamRatioSubvec k r k‖ = 1 := by
  rw [norm_dtamRatioSubvec le_rfl hk r]
  exact div_self (norm_ne_zero_iff.mpr hr)

/-- Dynamic index selection rule of DTAM:
$q = \min \{ i \in \{1, \dots, k\} : f(|r_{(i, k)}| / \|r_{(k, k)}\|_2) \ge
\gamma f(|r_{(k, k)}| / \|r_{(k, k)}\|_2) \}$. -/
noncomputable def dtamDynamicIndex {n k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (γ : ℝ) (r : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical
  let S := (Finset.Icc 1 k).filter fun i ↦
    γ * f (dtamRatioSubvec k r k) ≤ f (dtamRatioSubvec k r i)
  exact if hS : S.Nonempty then S.min' hS else k

/-- Explicit formula for `dtamDynamicIndex`. -/
theorem dtamDynamicIndex_def {n k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (γ : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    dtamDynamicIndex f γ r = by
      classical
      let S := (Finset.Icc 1 k).filter fun i ↦
        γ * f (dtamRatioSubvec k r k) ≤ f (dtamRatioSubvec k r i)
      exact if hS : S.Nonempty then S.min' hS else k := by
  simp [dtamDynamicIndex]

/-- The dynamically selected index `dtamDynamicIndex f γ r` never exceeds $k$. -/
theorem dtamDynamicIndex_le {n k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (γ : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    dtamDynamicIndex f γ r ≤ k := by
  classical
  dsimp only [dtamDynamicIndex]
  split_ifs with hS
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1).2
  · exact le_rfl

/-- Whenever $1 \le k$, $\gamma \le 1$, and $0 \le f(|r_{(k, k)}| / \|r_{(k, k)}\|_2)$, the index
$k$ satisfies the selection condition and hence $1 \le q \le k$ and
$\gamma f(|r_{(k, k)}| / \|r_{(k, k)}\|_2) \le f(|r_{(q, k)}| / \|r_{(k, k)}\|_2)$. -/
theorem dtamDynamicIndex_spec {n k : ℕ} (hk : 1 ≤ k) (f : EuclideanSpace ℝ (Fin k) → ℝ)
    {γ : ℝ} (hγ : γ ≤ 1) {r : EuclideanSpace ℝ (Fin n)}
    (hf : 0 ≤ f (dtamRatioSubvec k r k)) :
    1 ≤ dtamDynamicIndex f γ r ∧ dtamDynamicIndex f γ r ≤ k ∧
      γ * f (dtamRatioSubvec k r k) ≤ f (dtamRatioSubvec k r (dtamDynamicIndex f γ r)) := by
  classical
  let S := (Finset.Icc 1 k).filter fun i ↦
    γ * f (dtamRatioSubvec k r k) ≤ f (dtamRatioSubvec k r i)
  have hkS : k ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, mul_le_of_le_one_left hf hγ⟩
  have hS : S.Nonempty := ⟨k, hkS⟩
  have hdef : dtamDynamicIndex f γ r = S.min' hS := by
    simp [dtamDynamicIndex, S, hS]
  rw [hdef]
  have hmin := Finset.mem_filter.mp (Finset.min'_mem S hS)
  exact ⟨(Finset.mem_Icc.mp hmin.1).1, (Finset.mem_Icc.mp hmin.1).2, hmin.2⟩

/-- Lower bound $1 \le \mathrm{dtamDynamicIndex}(f, \gamma, r)$ when $1 \le k$, $\gamma \le 1$,
and $0 \le f(|r_{(k, k)}| / \|r_{(k, k)}\|_2)$. -/
theorem one_le_dtamDynamicIndex {n k : ℕ} (hk : 1 ≤ k) (f : EuclideanSpace ℝ (Fin k) → ℝ)
    {γ : ℝ} (hγ : γ ≤ 1) {r : EuclideanSpace ℝ (Fin n)}
    (hf : 0 ≤ f (dtamRatioSubvec k r k)) :
    1 ≤ dtamDynamicIndex f γ r :=
  (dtamDynamicIndex_spec hk f hγ hf).1

/-- Subspace-restricted capped probability simplex
$\{w \in \mathbb{R}^n : w_j = 0 \text{ for } j \notin V,\; \sum_{i \in V} w_i = k,\;
0 \le w \le \mathbf{e}\}$ used in Step S2 of DTAM when $|V| > k$. -/
def dtamSubspaceSimplex {n : ℕ} (V : Finset (Fin n)) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w | (∀ j ∉ V, w j = 0) ∧ (∑ i ∈ V, w i = (k : ℝ)) ∧ ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1}

/-- Explicit set formula for `dtamSubspaceSimplex`. -/
theorem dtamSubspaceSimplex_def {n : ℕ} (V : Finset (Fin n)) (k : ℕ) :
    dtamSubspaceSimplex V k =
      {w | (∀ j ∉ V, w j = 0) ∧ (∑ i ∈ V, w i = (k : ℝ)) ∧
        ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1} := by
  simp [dtamSubspaceSimplex]

@[simp, grind =]
theorem mem_dtamSubspaceSimplex_iff {n : ℕ} {V : Finset (Fin n)} {k : ℕ}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ dtamSubspaceSimplex V k ↔
      (∀ j ∉ V, w j = 0) ∧ (∑ i ∈ V, w i = (k : ℝ)) ∧ ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1 := by
  simp [dtamSubspaceSimplex]

/-- Compactness of `dtamSubspaceSimplex V k` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_dtamSubspaceSimplex {n : ℕ} (V : Finset (Fin n)) (k : ℕ) :
    IsCompact (dtamSubspaceSimplex V k) := by
  have heq : dtamSubspaceSimplex V k =
      (unitCube n ∩ {w | ∀ j ∉ V, w j = 0}) ∩ {w | ∑ i ∈ V, w i = (k : ℝ)} := by
    ext w
    simp only [mem_dtamSubspaceSimplex_iff, Set.mem_inter_iff, mem_unitCube_iff, Set.mem_Icc,
      Set.mem_ofPred_eq]
    tauto
  rw [heq]
  have hclosed1 : IsClosed {w : EuclideanSpace ℝ (Fin n) | ∀ j ∉ V, w j = 0} := by
    rw [show {w : EuclideanSpace ℝ (Fin n) | ∀ j ∉ V, w j = 0} =
        ⋂ j : Fin n, ⋂ (_ : j ∉ V), (fun w : EuclideanSpace ℝ (Fin n) ↦ w j) ⁻¹' {0} by
      ext w; simp]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (PiLp.continuous_apply 2 _ j)
  have hclosed2 : IsClosed {w : EuclideanSpace ℝ (Fin n) | ∑ i ∈ V, w i = (k : ℝ)} :=
    isClosed_singleton.preimage (continuous_sum_finset V)
  exact ((isCompact_unitCube n).inter_right hclosed1).inter_right hclosed2

/-- Every indicator vector `indVec Ω` of a $k$-element subset $\Omega \subseteq V$ belongs to
`dtamSubspaceSimplex V k`. -/
theorem indVec_mem_dtamSubspaceSimplex {n k : ℕ} {V Ω : Finset (Fin n)}
    (hΩV : Ω ⊆ V) (hΩ : Ω.card = k) :
    indVec Ω ∈ dtamSubspaceSimplex V k := by
  refine ⟨fun j hj ↦ by simp [show j ∉ Ω from fun h ↦ hj (hΩV h)], ?_, indVec_apply_bounds Ω⟩
  simp only [indVec_apply, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hΩV, Finset.sum_const,
    nsmul_eq_mul, mul_one, hΩ]

/-- Nonemptiness of `dtamSubspaceSimplex V k` whenever $k \le |V|$. -/
theorem nonempty_dtamSubspaceSimplex {n k : ℕ} {V : Finset (Fin n)} (hk : k ≤ V.card) :
    (dtamSubspaceSimplex V k).Nonempty := by
  rcases Finset.exists_subset_card_eq hk with ⟨Ω, hΩV, hΩ⟩
  exact ⟨indVec Ω, indVec_mem_dtamSubspaceSimplex hΩV hΩ⟩

/-- Optimality predicate for the subspace-restricted DTAM weight subproblem on $V$. -/
def IsDTAMWeightMinimizer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) (V : Finset (Fin n))
    (k : ℕ) (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  w ∈ dtamSubspaceSimplex V k ∧ ∀ w' ∈ dtamSubspaceSimplex V k,
    ‖y - A.toEuclideanLin (hadamard u w)‖ ^ 2 ≤ ‖y - A.toEuclideanLin (hadamard u w')‖ ^ 2

/-- Explicit formula for `IsDTAMWeightMinimizer`. -/
theorem isDTAMWeightMinimizer_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) (V : Finset (Fin n))
    (k : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    IsDTAMWeightMinimizer A y u V k w =
      (w ∈ dtamSubspaceSimplex V k ∧ ∀ w' ∈ dtamSubspaceSimplex V k,
        ‖y - A.toEuclideanLin (hadamard u w)‖ ^ 2 ≤
          ‖y - A.toEuclideanLin (hadamard u w')‖ ^ 2) := by
  simp [IsDTAMWeightMinimizer]

@[simp, grind =]
theorem isDTAMWeightMinimizer_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin n)} {V : Finset (Fin n)}
    {k : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    IsDTAMWeightMinimizer A y u V k w ↔
      w ∈ dtamSubspaceSimplex V k ∧ ∀ w' ∈ dtamSubspaceSimplex V k,
        ‖y - A.toEuclideanLin (hadamard u w)‖ ^ 2 ≤
          ‖y - A.toEuclideanLin (hadamard u w')‖ ^ 2 := by
  simp [IsDTAMWeightMinimizer]

/-- Existence of a minimizer for the subspace-restricted DTAM weight subproblem whenever
$k \le |V|$. -/
theorem exists_isDTAMWeightMinimizer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) {V : Finset (Fin n)}
    {k : ℕ} (hk : k ≤ V.card) :
    ∃ w : EuclideanSpace ℝ (Fin n), IsDTAMWeightMinimizer A y u V k w := by
  rcases (isCompact_dtamSubspaceSimplex V k).exists_isMinOn (nonempty_dtamSubspaceSimplex hk)
    (continuous_lsWeightedObj A y u).continuousOn with ⟨w, hw_mem, hw_min⟩
  exact ⟨w, hw_mem, fun w' hw' ↦ hw_min hw'⟩

/-- Candidate support $V^p = \mathrm{supp}(x^p) \cup \mathcal{L}_q(r^p)$ in Step S2 of DTAM. -/
noncomputable def dtamCandidateSupport {n : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ : ℝ) (xCurr r : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n) :=
  support xCurr ∪ topMagIndices (dtamDynamicIndex f γ r) r

/-- Explicit formula for `dtamCandidateSupport`. -/
theorem dtamCandidateSupport_def {n : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ : ℝ) (xCurr r : EuclideanSpace ℝ (Fin n)) :
    dtamCandidateSupport k f γ xCurr r =
      support xCurr ∪ topMagIndices (dtamDynamicIndex f γ r) r := by
  simp [dtamCandidateSupport]

/-- Single-step transition predicate for DTAM (Algorithm 2): compute search direction $r^p$,
dynamic index $q$, proxy $u^p = x^p + r^p_{\Omega_q}$, and candidate support
$V^p = \mathrm{supp}(x^p) \cup \Omega_q$; take $S^{p+1} = V^p$ if $|V^p| \le k$ or
$S^{p+1} = \mathcal{L}_k(u^p \circ w^p)$ if $|V^p| > k$, and update $x^{p+1}$ by least-squares
projection onto $S^{p+1}$. -/
def IsDTAMStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ β : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (p : ℕ) : Prop :=
  let r := dtamSearchDir A y β xSeq p
  let q := dtamDynamicIndex f γ r
  let u := xSeq p + restrict (topMagIndices q r) r
  let V := support (xSeq p) ∪ topMagIndices q r
  (V.card ≤ k ∧ IsSupportLSMinimizer A y V (xSeq (p + 1))) ∨
    (k < V.card ∧ ∃ w : EuclideanSpace ℝ (Fin n),
      IsDTAMWeightMinimizer A y u V k w ∧
        IsSupportLSMinimizer A y (topMagIndices k (hadamard u w)) (xSeq (p + 1)))

/-- Explicit formula for `IsDTAMStep`. -/
theorem isDTAMStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ β : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    IsDTAMStep A y k f γ β xSeq p =
      (let r := dtamSearchDir A y β xSeq p
       let q := dtamDynamicIndex f γ r
       let u := xSeq p + restrict (topMagIndices q r) r
       let V := support (xSeq p) ∪ topMagIndices q r
       (V.card ≤ k ∧ IsSupportLSMinimizer A y V (xSeq (p + 1))) ∨
         (k < V.card ∧ ∃ w : EuclideanSpace ℝ (Fin n),
           IsDTAMWeightMinimizer A y u V k w ∧
             IsSupportLSMinimizer A y (topMagIndices k (hadamard u w)) (xSeq (p + 1)))) := by
  simp [IsDTAMStep]

@[simp, grind =]
theorem isDTAMStep_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {p : ℕ} :
    IsDTAMStep A y k f γ β xSeq p ↔
      let r := dtamSearchDir A y β xSeq p
      let q := dtamDynamicIndex f γ r
      let u := xSeq p + restrict (topMagIndices q r) r
      let V := support (xSeq p) ∪ topMagIndices q r
      (V.card ≤ k ∧ IsSupportLSMinimizer A y V (xSeq (p + 1))) ∨
        (k < V.card ∧ ∃ w : EuclideanSpace ℝ (Fin n),
          IsDTAMWeightMinimizer A y u V k w ∧
            IsSupportLSMinimizer A y (topMagIndices k (hadamard u w)) (xSeq (p + 1))) := by
  simp [IsDTAMStep]

/-- Any next iterate produced by a DTAM step has support cardinality at most $k$. -/
theorem IsDTAMStep.card_support_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {p : ℕ}
    (hstep : IsDTAMStep A y k f γ β xSeq p) :
    (support (xSeq (p + 1))).card ≤ k := by
  rcases hstep with ⟨hV, hls⟩ | ⟨_, w, _, hls⟩
  · rw [isSupportLSMinimizer_iff] at hls
    exact (Finset.card_le_card hls.1).trans hV
  · rw [isSupportLSMinimizer_iff] at hls
    exact (Finset.card_le_card hls.1).trans (card_topMagIndices_le k _)

/-- Predicate asserting that `xSeq` is a valid DTAM iterate sequence starting at $x^0 = 0$. -/
def IsDTAMSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ β : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  xSeq 0 = 0 ∧ ∀ p : ℕ, IsDTAMStep A y k f γ β xSeq p

/-- Explicit formula for `IsDTAMSeq`. -/
theorem isDTAMSeq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ β : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsDTAMSeq A y k f γ β xSeq =
      (xSeq 0 = 0 ∧ ∀ p : ℕ, IsDTAMStep A y k f γ β xSeq p) := by
  simp [IsDTAMSeq]

@[simp, grind =]
theorem isDTAMSeq_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsDTAMSeq A y k f γ β xSeq ↔ xSeq 0 = 0 ∧ ∀ p : ℕ, IsDTAMStep A y k f γ β xSeq p := by
  simp [IsDTAMSeq]

/-- Every iterate $x^p$ of a DTAM sequence is $k$-sparse ($|\mathrm{supp}(x^p)| \le k$). -/
theorem IsDTAMSeq.card_support_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq) (p : ℕ) :
    (support (xSeq p)).card ≤ k := by
  cases p with
  | zero => simp [hseq.1]
  | succ p => exact (hseq.2 p).card_support_le

private noncomputable def dtamSearchDirPrefix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β : ℝ) (p : ℕ)
    (prev : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin (p + 1), β ^ (p - j.1) • lsNegGrad A y (prev j)

private lemma exists_dtamNextPrefix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ β : ℝ)
    (p : ℕ) (prev : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    ∃ xNext : EuclideanSpace ℝ (Fin n),
      let r := dtamSearchDirPrefix A y β p prev
      let q := dtamDynamicIndex f γ r
      let xCurr := prev ⟨p, Nat.lt_succ_self p⟩
      let u := xCurr + restrict (topMagIndices q r) r
      let V := support xCurr ∪ topMagIndices q r
      (V.card ≤ k ∧ IsSupportLSMinimizer A y V xNext) ∨
        (k < V.card ∧ ∃ w : EuclideanSpace ℝ (Fin n),
          IsDTAMWeightMinimizer A y u V k w ∧
            IsSupportLSMinimizer A y (topMagIndices k (hadamard u w)) xNext) := by
  let r := dtamSearchDirPrefix A y β p prev
  let q := dtamDynamicIndex f γ r
  let xCurr := prev ⟨p, Nat.lt_succ_self p⟩
  let u := xCurr + restrict (topMagIndices q r) r
  let V := support xCurr ∪ topMagIndices q r
  by_cases hV : V.card ≤ k
  · rcases exists_isSupportLSMinimizer A y V with ⟨xNext, hls⟩
    exact ⟨xNext, Or.inl ⟨hV, hls⟩⟩
  · have hkV : k < V.card := Nat.lt_of_not_le hV
    rcases exists_isDTAMWeightMinimizer A y u hkV.le with ⟨w, hw⟩
    rcases exists_isSupportLSMinimizer A y (topMagIndices k (hadamard u w)) with ⟨xNext, hls⟩
    exact ⟨xNext, Or.inr ⟨hkV, w, hw, hls⟩⟩

private noncomputable def dtamNextPrefix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ β : ℝ)
    (p : ℕ) (prev : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (exists_dtamNextPrefix A y k f γ β p prev).choose

/-- Canonical DTAM iterate trajectory initialized at $x^0 = 0$. -/
noncomputable def dtamIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (γ β : ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | p + 1 => dtamNextPrefix A y k f γ β p fun j : Fin (p + 1) ↦ dtamIter A y k f γ β j.1

@[simp, grind =]
theorem dtamIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ β : ℝ) :
    dtamIter A y k f γ β 0 = 0 := by
  simp [dtamIter]

/-- The canonical trajectory `dtamIter A y k f γ β` is a valid DTAM iterate sequence. -/
theorem isDTAMSeq_dtamIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ β : ℝ) :
    IsDTAMSeq A y k f γ β (dtamIter A y k f γ β) := by
  refine ⟨dtamIter_zero A y k f γ β, fun p ↦ ?_⟩
  let prev : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := fun j ↦ dtamIter A y k f γ β j.1
  have hr_eq : dtamSearchDirPrefix A y β p prev =
      dtamSearchDir A y β (dtamIter A y k f γ β) p := by
    dsimp only [dtamSearchDirPrefix, dtamSearchDir, prev]
    exact Fin.sum_univ_eq_sum_range
      (fun j ↦ β ^ (p - j) • lsNegGrad A y (dtamIter A y k f γ β j)) (p + 1)
  have hspec := (exists_dtamNextPrefix A y k f γ β p prev).choose_spec
  have hstep_eq : dtamIter A y k f γ β (p + 1) =
      (exists_dtamNextPrefix A y k f γ β p prev).choose := by
    rw [dtamIter.eq_2]; rfl
  rw [isDTAMStep_iff, hstep_eq, ← hr_eq]
  exact hspec

end DTAM

/-! ### 3. Subproblem Dimension Bound, Lemma 3.1, and Norm Equivalence (Remarks 2.7 & 3.10) -/

section SelectionRatioBounds

/-- Remark 2.7: if $|\mathrm{supp}(x)| \le k$, then the candidate support
$V = \mathrm{supp}(x) \cup \Omega_q$ has cardinality at most $2k$. -/
theorem card_dtamCandidateSupport_le {n k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ : ℝ)
    {x r : EuclideanSpace ℝ (Fin n)} (hx : (support x).card ≤ k) :
    (dtamCandidateSupport k f γ x r).card ≤ 2 * k := by
  rw [dtamCandidateSupport_def]
  calc (support x ∪ topMagIndices (dtamDynamicIndex f γ r) r).card
      ≤ (support x).card + (topMagIndices (dtamDynamicIndex f γ r) r).card :=
        Finset.card_union_le _ _
    _ ≤ k + dtamDynamicIndex f γ r :=
        Nat.add_le_add hx (card_topMagIndices_le _ r)
    _ ≤ k + k := Nat.add_le_add_left (dtamDynamicIndex_le f γ r) k
    _ = 2 * k := (Nat.two_mul k).symm

/-- Lemma 3.1: for any centered generalized mean
$f(z) = \Gamma_\theta(z) - \Gamma_\theta(0)$ satisfying Lemma 2.5, $1 \le k \le n$, and
$\gamma \in (0, 1]$, the dynamic index $q$ guarantees
$\|r_{\Omega_q}\|_2 \ge g(\gamma) \|r_{\Omega_k}\|_2$. -/
theorem dtam_selection_norm_ge {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {Λ : Set ℝ}
    (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ)
    {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ)
    (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ}
    (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ)
    (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ)
    (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i))
    (hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧
      (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧
      (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t) ^ 2))
    (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (r : EuclideanSpace ℝ (Fin n)) :
    dtamSelectionRatio (centeredGenMean Λ θ Ψ φ) γ * ‖restrict (topMagIndices k r) r‖ ≤
      ‖restrict (topMagIndices (dtamDynamicIndex (centeredGenMean Λ θ Ψ φ) γ r) r) r‖ := by
  let f := centeredGenMean Λ θ Ψ φ
  let q := dtamDynamicIndex f γ r
  by_cases hrk : restrict (topMagIndices k r) r = 0
  · simp [hrk]
  · have hv_cube : dtamRatioSubvec k r k ∈ unitCube k :=
      dtamRatioSubvec_mem_unitCube le_rfl hkn r
    have hfv_nn : 0 ≤ f (dtamRatioSubvec k r k) := by
      have hc_pos := minCoordDerivZero_pos hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff
        hΨ_conv hφ_mono hφ_diff hφ_conv hrange
      have hsum_nn : 0 ≤ ∑ i : Fin k, dtamRatioSubvec k r k i :=
        Finset.sum_nonneg fun i _ ↦ ((mem_unitCube_iff.mp hv_cube) i).1
      exact (mul_nonneg hc_pos.le hsum_nn).trans
        (minCoordDerivZero_mul_sum_le_centeredGenMean hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono
          hΨ_diff hΨ_conv hφ_mono hφ_diff hφ_conv hτ hrange
          (unitCube_subset_boxDomain hΛ_Icc hv_cube)
          fun i ↦ ((mem_unitCube_iff.mp hv_cube) i).1)
    rcases dtamDynamicIndex_spec hk f hγ1 hfv_nn with ⟨_, hq_le, hq_ge⟩
    have hw_cube : dtamRatioSubvec k r q ∈ unitCube k :=
      dtamRatioSubvec_mem_unitCube hq_le hkn r
    have hv_norm : ‖dtamRatioSubvec k r k‖ = 1 := norm_dtamRatioSubvec_self hkn hrk
    have hratio_le : dtamSelectionRatio f γ ≤ ‖dtamRatioSubvec k r q‖ :=
      dtamSelectionRatio_le_norm_of_ge hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv
        hφ_mono hφ_diff hφ_conv hτ hrange hw_cube hv_cube hv_norm hγ0 hq_ge
    have hrk_ne : ‖restrict (topMagIndices k r) r‖ ≠ 0 := norm_ne_zero_iff.mpr hrk
    calc dtamSelectionRatio f γ * ‖restrict (topMagIndices k r) r‖
        ≤ ‖dtamRatioSubvec k r q‖ * ‖restrict (topMagIndices k r) r‖ :=
          mul_le_mul_of_nonneg_right hratio_le (norm_nonneg _)
      _ = (‖restrict (topMagIndices q r) r‖ / ‖restrict (topMagIndices k r) r‖) *
            ‖restrict (topMagIndices k r) r‖ := by
          rw [norm_dtamRatioSubvec hq_le hkn r]
      _ = ‖restrict (topMagIndices q r) r‖ := div_mul_cancel₀ _ hrk_ne

/-- Abstract selection-ratio bound property for a dynamic index rule $(f, \gamma)$ with ratio
constant $g$: $\|r_{\Omega_q}\|_2 \ge g \|r_{\Omega_k}\|_2$ for every $r \in \mathbb{R}^n$. -/
def SatisfiesSelectionRatioBound {n k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (γ g : ℝ) : Prop :=
  ∀ r : EuclideanSpace ℝ (Fin n),
    g * ‖restrict (topMagIndices k r) r‖ ≤
      ‖restrict (topMagIndices (dtamDynamicIndex f γ r) r) r‖

/-- Explicit formula for `SatisfiesSelectionRatioBound`. -/
theorem satisfiesSelectionRatioBound_def {n k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (γ g : ℝ) :
    SatisfiesSelectionRatioBound (n := n) f γ g =
      (∀ r : EuclideanSpace ℝ (Fin n),
        g * ‖restrict (topMagIndices k r) r‖ ≤
          ‖restrict (topMagIndices (dtamDynamicIndex f γ r) r) r‖) := by
  simp [SatisfiesSelectionRatioBound]

@[simp, grind =]
theorem satisfiesSelectionRatioBound_iff {n k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ}
    {γ g : ℝ} :
    SatisfiesSelectionRatioBound (n := n) f γ g ↔
      ∀ r : EuclideanSpace ℝ (Fin n),
        g * ‖restrict (topMagIndices k r) r‖ ≤
          ‖restrict (topMagIndices (dtamDynamicIndex f γ r) r) r‖ := by
  simp [SatisfiesSelectionRatioBound]

/-- Any centered generalized mean satisfying Lemma 2.5 satisfies `SatisfiesSelectionRatioBound`
with constant `dtamSelectionRatio (centeredGenMean Λ θ Ψ φ) γ` (Lemma 3.1). -/
theorem satisfiesSelectionRatioBound_centeredGenMean {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ)
    {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ)
    (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ}
    (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ)
    (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ)
    (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i))
    (hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧
      (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧
      (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t) ^ 2))
    (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    SatisfiesSelectionRatioBound (n := n) (centeredGenMean Λ θ Ψ φ) γ
      (dtamSelectionRatio (centeredGenMean Λ θ Ψ φ) γ) :=
  dtam_selection_norm_ge hk hkn hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv hφ_mono
    hφ_diff hφ_conv hτ hrange hγ0 hγ1

/-- Remark 3.10: any selection function $f$ equivalent to the Euclidean norm
on $[0, 1]^k$ in the sense $c_1 \|z\|_2 \le f(z) \le c_2 \|z\|_2$ ($0 \le c_1$, $0 < c_2$)
satisfies `SatisfiesSelectionRatioBound` with ratio $g(\gamma) = \gamma \frac{c_1}{c_2}$. -/
theorem satisfiesSelectionRatioBound_of_norm_equiv {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hlower : ∀ z ∈ unitCube k, c₁ * ‖z‖ ≤ f z)
    (hupper : ∀ z ∈ unitCube k, f z ≤ c₂ * ‖z‖)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    SatisfiesSelectionRatioBound (n := n) f γ (γ * (c₁ / c₂)) := by
  intro r
  let q := dtamDynamicIndex f γ r
  by_cases hrk : restrict (topMagIndices k r) r = 0
  · simp [hrk]
  · have hv_cube : dtamRatioSubvec k r k ∈ unitCube k :=
      dtamRatioSubvec_mem_unitCube le_rfl hkn r
    have hfv_nn : 0 ≤ f (dtamRatioSubvec k r k) :=
      (mul_nonneg hc₁ (norm_nonneg _)).trans (hlower _ hv_cube)
    rcases dtamDynamicIndex_spec hk f hγ1 hfv_nn with ⟨_, hq_le, hq_ge⟩
    have hw_cube : dtamRatioSubvec k r q ∈ unitCube k :=
      dtamRatioSubvec_mem_unitCube hq_le hkn r
    have hv_norm : ‖dtamRatioSubvec k r k‖ = 1 := norm_dtamRatioSubvec_self hkn hrk
    have hchain : γ * c₁ ≤ c₂ * ‖dtamRatioSubvec k r q‖ := by
      have h1 : γ * (c₁ * ‖dtamRatioSubvec k r k‖) ≤ γ * f (dtamRatioSubvec k r k) :=
        mul_le_mul_of_nonneg_left (hlower _ hv_cube) hγ0
      rw [hv_norm, mul_one] at h1
      exact h1.trans (hq_ge.trans (hupper _ hw_cube))
    have hratio_le : γ * (c₁ / c₂) ≤ ‖dtamRatioSubvec k r q‖ := by
      rw [show γ * (c₁ / c₂) = (γ * c₁) / c₂ by ring]
      exact (div_le_iff₀ hc₂).mpr (by linarith)
    have hrk_ne : ‖restrict (topMagIndices k r) r‖ ≠ 0 := norm_ne_zero_iff.mpr hrk
    calc γ * (c₁ / c₂) * ‖restrict (topMagIndices k r) r‖
        ≤ ‖dtamRatioSubvec k r q‖ * ‖restrict (topMagIndices k r) r‖ :=
          mul_le_mul_of_nonneg_right hratio_le (norm_nonneg _)
      _ = (‖restrict (topMagIndices q r) r‖ / ‖restrict (topMagIndices k r) r‖) *
            ‖restrict (topMagIndices k r) r‖ := by
          rw [norm_dtamRatioSubvec hq_le hkn r]
      _ = ‖restrict (topMagIndices q r) r‖ := div_mul_cancel₀ _ hrk_ne

/-- Remark 3.10: when $f(z) = \|z\|_2$ is the Euclidean norm, the dynamic
index rule satisfies `SatisfiesSelectionRatioBound` with exact ratio $g(\gamma) = \gamma$. -/
theorem satisfiesSelectionRatioBound_norm {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    SatisfiesSelectionRatioBound (n := n) (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖) γ γ := by
  simpa using satisfiesSelectionRatioBound_of_norm_equiv hk hkn zero_le_one zero_lt_one
    (fun z _ ↦ by simp) (fun z _ ↦ by simp) hγ0 hγ1

end SelectionRatioBounds

end Papers.arxiv_2411_08284
