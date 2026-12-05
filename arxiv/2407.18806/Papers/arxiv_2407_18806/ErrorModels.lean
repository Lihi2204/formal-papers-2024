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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2407_18806.Model

/-!
# Non-Convexity of Throughput, Greedy Heuristic, Multi-Start Selection, and Error Models

This file formalizes the non-convexity and non-binary optimal allocation results of Section III.B
together with the baseline allocation schemes and user-detection error models of Section V of
Alix Jeannerot, Malcolm Egan, and Jean-Marie Gorce, *"Exploiting Device Heterogeneity in
Grant-Free Random Access: A Data-Driven Approach"* (`arXiv:2407.18806v1`).

Specifically, we formalize:

* **Throughput upper bounds (`Section III.A–B`)**: Proof that expected throughput
  $T(\mathbf{A}; \mathbf{p})$ is bounded above by the expected number of active devices
  $\sum_{i=1}^N p_i$ (`expectedThroughput_le_sum_prob`), so the normalized throughput satisfies
  $T^N(\mathbf{A}; \mathbf{p}) \le 1$ (`normalizedThroughput_le_one`).
* **Binary allocations and Algorithm 5 greedy allocation $\mathbf{A}_h$**:
  The binary allocation predicate `IsBinaryAlloc`, the literal Algorithm 5 matrix
  `greedyAllocLiteral` (with proof `not_mem_allocSimplex_greedyAllocLiteral` that the literal
  1-indexed loop bounds leave the last device row identically zero; see
  `README.md#formalization-notes`), the repaired
  greedy slot assignment `greedySlotIndex`, and the repaired greedy allocation matrix `greedyAlloc`,
  which assigns the $K - 1$ highest-index devices to dedicated orthogonal slots and the remaining
  $N - K + 1$ devices to a shared slot, together with proofs of simplex feasibility, binarity, and
  zero contention in dedicated slots.
* **Multi-start best-of-$M$ candidate selection (`Section V.A`)**: Downlink selection
  `bestCandidateAlloc` choosing the highest-throughput allocation matrix among a finite family of
  candidate optimized matrices in $\mathcal{H}$.
* **Symmetric bit-flipping detection errors (`Section V.B`, Eq. (18))**: Proposal activation
  probability vector $\hat{p}_i = p_i + p_{\mathrm{flip}} - 2 p_{\mathrm{flip}} p_i$
  (`symmetricErrorProb`), convex-combination identity, preservation of `IsValidActivityProb`, and
  strict positivity of the resulting independent Bernoulli joint distribution for
  $p_{\mathrm{flip}} \in (0, 1)$.
* **Asymmetric miss-detection errors (`Section V.C`, Eq. (19))**: Proposal activation probability
  vector $\hat{p}_i = (1 - p_{\mathrm{miss}}) p_i$ (`asymmetricErrorProb`), preservation of
  `IsValidActivityProb`, support preservation for importance weighting when $p_{\mathrm{miss}} < 1$,
  and strict positivity of the joint distribution when $p_i \in (0, 1)$.
* **Non-convexity and non-binary optimal allocations (`Section III.B`)**: Proofs that the expected
  throughput objective $T(\mathbf{A}; \mathbf{p})$ is neither convex nor concave on $\mathcal{H}$
  even for $N = K = 2$ with $p_i = 1/3 < 1/2$ (`not_convexOn_expectedThroughput`,
  `not_concaveOn_expectedThroughput`), and that optimal solutions $\mathbf{A}^* \in \mathcal{H}$
  admit strictly non-binary maximizers when $p_i < 1/2$
  (`exists_nonBinary_maximizer_expectedThroughput`,
  `exists_nonBinary_maximizer_expectedThroughputDist`).

## Main declarations

* `Papers.arxiv_2407_18806.expectedThroughput_le_sum_prob`: Upper bound
  $T(\mathbf{A}; \mathbf{p}) \le \sum_{i=1}^N p_i$ on $\mathcal{H}$.
* `Papers.arxiv_2407_18806.normalizedThroughput_le_one`: Upper bound
  $T^N(\mathbf{A}; \mathbf{p}) \le 1$ on $\mathcal{H}$ when $\sum_{i=1}^N p_i > 0$.
* `Papers.arxiv_2407_18806.IsBinaryAlloc`: Binary $\{0, 1\}$-valued allocation matrix predicate.
* `Papers.arxiv_2407_18806.greedyAllocLiteral`,
  `Papers.arxiv_2407_18806.not_mem_allocSimplex_greedyAllocLiteral`: Literal Algorithm 5 matrix
  and counterexample proving $\mathbf{A}_h^{\mathrm{lit}} \notin \mathcal{H}$ for $N, K \ge 1$.
* `Papers.arxiv_2407_18806.greedySlotIndex`: Repaired slot index assigned to device $i$ by
  Algorithm 5.
* `Papers.arxiv_2407_18806.greedyAlloc`: Repaired Algorithm 5 greedy allocation matrix
  $\mathbf{A}_h$.
* `Papers.arxiv_2407_18806.greedyAlloc_mem_allocSimplex`: Feasibility
  $\mathbf{A}_h \in \mathcal{H}$.
* `Papers.arxiv_2407_18806.otherNoSelectProb_greedyAlloc_dedicated`: Zero contention in dedicated
  slots of $\mathbf{A}_h$.
* `Papers.arxiv_2407_18806.bestCandidateIndex`, `Papers.arxiv_2407_18806.bestCandidateAlloc`:
  Multi-start best-of-$M$ candidate selection maximizing expected throughput.
* `Papers.arxiv_2407_18806.symmetricErrorProb`: Symmetric bit-flipping detection error model
  Eq. (18).
* `Papers.arxiv_2407_18806.bernoulliJointDist_symmetricErrorProb_pos`: Strict positivity of the
  proposal joint PMF under symmetric errors with $p_{\mathrm{flip}} \in (0, 1)$.
* `Papers.arxiv_2407_18806.asymmetricErrorProb`: Asymmetric miss-detection error model Eq. (19).
* `Papers.arxiv_2407_18806.bernoulliJointDist_asymmetricErrorProb_ne_zero_of_ne_zero`: Support
  preservation of the proposal joint PMF under asymmetric miss-detection errors.
* `Papers.arxiv_2407_18806.not_convexOn_expectedThroughput`,
  `Papers.arxiv_2407_18806.not_concaveOn_expectedThroughput`: Non-convexity and non-concavity of
  $T(\mathbf{A}; \mathbf{p})$ on $\mathcal{H}$.
* `Papers.arxiv_2407_18806.exists_nonBinary_maximizer_expectedThroughput`,
  `Papers.arxiv_2407_18806.exists_nonBinary_maximizer_expectedThroughputDist`: Existence of a
  strictly non-binary global maximizer $\mathbf{A}^* \in \mathcal{H}$ with $0 < p_i < 1/2$ on
  non-degenerate networks.

## Source correspondence

* Section III.A–B: `Papers.arxiv_2407_18806.expectedThroughput_le_sum_prob`,
  `Papers.arxiv_2407_18806.normalizedThroughput_le_one`
* Section III.B, lines 244–245: `Papers.arxiv_2407_18806.IsBinaryAlloc`,
  `Papers.arxiv_2407_18806.not_isBinaryAlloc_uniformAlloc`,
  `Papers.arxiv_2407_18806.not_convexOn_expectedThroughput`,
  `Papers.arxiv_2407_18806.not_concaveOn_expectedThroughput`,
  `Papers.arxiv_2407_18806.exists_nonBinary_maximizer_expectedThroughput`,
  `Papers.arxiv_2407_18806.exists_nonBinary_maximizer_expectedThroughputDist`
* Section V.A, Algorithm 5, lines 425–439:
  `Papers.arxiv_2407_18806.greedyAllocLiteral`,
  `Papers.arxiv_2407_18806.not_mem_allocSimplex_greedyAllocLiteral`,
  `Papers.arxiv_2407_18806.greedySlotIndex`, `Papers.arxiv_2407_18806.greedyAlloc`,
  `Papers.arxiv_2407_18806.greedyAlloc_mem_allocSimplex`,
  `Papers.arxiv_2407_18806.isBinaryAlloc_greedyAlloc`,
  `Papers.arxiv_2407_18806.greedyAlloc_shared_slot`,
  `Papers.arxiv_2407_18806.greedyAlloc_dedicated_slot_eq_one`,
  `Papers.arxiv_2407_18806.greedyAlloc_dedicated_slot_eq_zero_of_ne`,
  `Papers.arxiv_2407_18806.otherNoSelectProb_greedyAlloc_dedicated`
* Section V.A, line 445: `Papers.arxiv_2407_18806.bestCandidateIndex`,
  `Papers.arxiv_2407_18806.bestCandidateAlloc`,
  `Papers.arxiv_2407_18806.bestCandidateAlloc_mem_allocSimplex`,
  `Papers.arxiv_2407_18806.le_expectedThroughputDist_bestCandidateAlloc`
* Section V.B, Eq. (18), line 455:
  `Papers.arxiv_2407_18806.symmetricErrorProb`,
  `Papers.arxiv_2407_18806.symmetricErrorProb_eq_convex_comb`,
  `Papers.arxiv_2407_18806.isValidActivityProb_symmetricErrorProb`,
  `Papers.arxiv_2407_18806.symmetricErrorProb_mem_Ioo_of_pos`,
  `Papers.arxiv_2407_18806.bernoulliJointDist_symmetricErrorProb_pos`
* Section V.C, Eq. (19), line 481:
  `Papers.arxiv_2407_18806.asymmetricErrorProb`,
  `Papers.arxiv_2407_18806.isValidActivityProb_asymmetricErrorProb`,
  `Papers.arxiv_2407_18806.asymmetricErrorProb_mem_Ioo`,
  `Papers.arxiv_2407_18806.bernoulliJointDist_asymmetricErrorProb_ne_zero_of_ne_zero`,
  `Papers.arxiv_2407_18806.bernoulliJointDist_asymmetricErrorProb_pos`

## Formalization Notes

* Algorithm 5 (`tvt.tex:433–438`, `arXiv:2407.18806v1`): the literal 1-indexed loops
  `for i = 1..N-K: A_{i,1} = 1` and `for k = 2..K: A_{N-k+1,k} = 1` only assign rows $1, \dots,
  N - 1$, leaving the most active device row $N$ identically zero (`greedyAllocLiteral`,
  `not_mem_allocSimplex_greedyAllocLiteral`). Shifting the loops to `i = 1..N-K+1` and
  `A_{N-k+2,k} = 1` (`greedyAlloc`) repairs feasibility (`greedyAlloc_mem_allocSimplex`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2407_18806

/-! ### Expected and normalized throughput upper bounds -/

/-- For any valid activity probability vector $\mathbf{p} \in [0, 1]^N$ and feasible allocation
matrix $\mathbf{A} \in \mathcal{H}$, each contention factor $\prod_{j \ne i} (1 - p_j A_{j,k})$
 lies in $[0, 1]$. -/
lemma prod_one_sub_mul_le_one {N K : ℕ} {p : Fin N → ℝ} (hp : IsValidActivityProb p)
    {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K) (i : Fin N) (k : Fin K) :
    (∏ j ∈ Finset.univ.erase i, (1 - p j * A (j, k))) ≤ 1 := by
  calc
    (∏ j ∈ Finset.univ.erase i, (1 - p j * A (j, k)))
      ≤ ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
        gcongr with j _
        · intro j _
          have hp1 : p j ≤ 1 := (hp j).2
          have hA1 : A (j, k) ≤ 1 := entry_le_one_of_mem_allocSimplex hA j k
          have hA0 : 0 ≤ A (j, k) := entry_nonneg_of_mem_allocSimplex hA j k
          nlinarith
        · have hp0 : 0 ≤ p j := (hp j).1
          have hA0 : 0 ≤ A (j, k) := entry_nonneg_of_mem_allocSimplex hA j k
          nlinarith
    _ = 1 := Finset.prod_const_one

/-- The expected network throughput $T(\mathbf{A}; \mathbf{p})$ over $\mathbf{A} \in \mathcal{H}$ is
bounded above by the expected number of active devices $\sum_{i=1}^N p_i$. -/
theorem expectedThroughput_le_sum_prob {N K : ℕ} {p : Fin N → ℝ} (hp : IsValidActivityProb p)
    {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K) :
    expectedThroughput p A ≤ ∑ i : Fin N, p i := by
  rw [expectedThroughput_eq_closedFormThroughput]
  change (∑ i : Fin N, p i * ∑ k : Fin K, A (i, k) *
      ∏ j ∈ Finset.univ.erase i, (1 - p j * A (j, k))) ≤ ∑ i : Fin N, p i
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (∑ k : Fin K, A (i, k) *
      ∏ j ∈ Finset.univ.erase i, (1 - p j * A (j, k))) ≤ 1 := by
    calc
      (∑ k : Fin K, A (i, k) * ∏ j ∈ Finset.univ.erase i, (1 - p j * A (j, k)))
        ≤ ∑ k : Fin K, A (i, k) * 1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (prod_one_sub_mul_le_one hp hA i k)
            (entry_nonneg_of_mem_allocSimplex hA i k)
      _ = 1 := by simp [sum_row_eq_one_of_mem_allocSimplex hA i]
  have hpi : 0 ≤ p i := (hp i).1
  nlinarith

/-- For any $\mathbf{p} \in [0, 1]^N$ with $\sum_{i=1}^N p_i > 0$ and $\mathbf{A} \in \mathcal{H}$,
the normalized throughput $T^N(\mathbf{A}; \mathbf{p}) = T(\mathbf{A}; \mathbf{p}) /
\sum_{i=1}^N p_i$ is at most $1$. -/
theorem normalizedThroughput_le_one {N K : ℕ} {p : Fin N → ℝ} (hp : IsValidActivityProb p)
    (hpos : 0 < ∑ i : Fin N, p i) {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K) :
    normalizedThroughput p A ≤ 1 := by
  change expectedThroughput p A / (∑ i : Fin N, p i) ≤ 1
  rw [div_le_iff₀ hpos, one_mul]
  exact expectedThroughput_le_sum_prob hp hA

/-! ### Binary allocations and Algorithm 5 Greedy Allocation Matrix $\mathbf{A}_h$ -/

/-- An allocation matrix $\mathbf{A} \in \mathbb{R}^{N \times K}$ is binary if every entry
$A_{i,k}$ belongs to $\{0, 1\}$ (Section III.B). -/
def IsBinaryAlloc {N K : ℕ} (A : AllocMatrix N K) : Prop :=
  ∀ i : Fin N, ∀ k : Fin K, A (i, k) = 0 ∨ A (i, k) = 1

/-- For $N \ge 1$ and $K \ge 2$, the uniform frame slotted ALOHA allocation matrix
$A_{i,k} = 1/K$ is strictly non-binary. -/
theorem not_isBinaryAlloc_uniformAlloc {N K : ℕ} (hN : 0 < N) (hK : 2 ≤ K) :
    ¬ IsBinaryAlloc (uniformAlloc N K) := by
  intro hbin
  have h0 : (0 : ℝ) < (K : ℝ) := by
    have : 0 < K := by omega
    exact Nat.cast_pos.mpr this
  have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  rcases hbin ⟨0, hN⟩ ⟨0, by omega⟩ with h | h <;>
    simp only [uniformAlloc_apply] at h
  · have : (1 : ℝ) = 0 := (div_eq_zero_iff.mp h).resolve_right h0.ne'
    norm_num at this
  · have : (1 : ℝ) = (K : ℝ) := (div_eq_one_iff_eq h0.ne').mp h
    linarith

/-- Literal transcription of Algorithm 5 (`\label{alg:greedy}`, `tvt.tex:433–438`,
`arXiv:2407.18806v1`): in 1-indexed notation, the first loop sets $A_{i,1} = 1$ for
$1 \le i \le N - K$ (`i.1 < N - K` and `k.1 = 0`), and the second loop sets $A_{N - k + 1, k} = 1$
for $2 \le k \le K$ (`1 ≤ k.1` and `i.1 + 1 = N - k.1`, i.e., `i.1 + k.1 + 1 = N`). As proved in
`not_mem_allocSimplex_greedyAllocLiteral`, these literal bounds leave the last device row
($i = N - 1$) identically zero; see `README.md#formalization-notes`. -/
noncomputable def greedyAllocLiteral (N K : ℕ) : AllocMatrix N K :=
  WithLp.toLp 2 fun p : Fin N × Fin K ↦
    if (p.2.1 = 0 ∧ p.1.1 < N - K) ∨ (1 ≤ p.2.1 ∧ p.1.1 + p.2.1 + 1 = N) then (1 : ℝ) else 0

@[simp]
lemma greedyAllocLiteral_apply (N K : ℕ) (i : Fin N) (k : Fin K) :
    greedyAllocLiteral N K (i, k) =
      if (k.1 = 0 ∧ i.1 < N - K) ∨ (1 ≤ k.1 ∧ i.1 + k.1 + 1 = N) then (1 : ℝ) else 0 :=
  rfl

/-- Every entry in the last device row ($i = N - 1$, 1-indexed row $N$) of `greedyAllocLiteral N K`
is identically zero. -/
theorem greedyAllocLiteral_lastRow_eq_zero {N K : ℕ} (hN : 0 < N) (k : Fin K) :
    greedyAllocLiteral N K (⟨N - 1, by omega⟩, k) = 0 := by
  rw [greedyAllocLiteral_apply]
  have hk : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
  have hcond : ¬ ((k.1 = 0 ∧ N - 1 < N - K) ∨ (1 ≤ k.1 ∧ (N - 1) + k.1 + 1 = N)) := by
    omega
  simp [hcond]

/-- **Case-1 Source Erratum Counterexample for Algorithm 5** (`tvt.tex:433–438`,
`arXiv:2407.18806v1`): for every $N \ge 1$ and $K \in \mathbb{N}$ (in particular every
$N \ge K \ge 1$), the literal Algorithm 5 matrix `greedyAllocLiteral N K` leaves row $N - 1$
(1-indexed row $N$, the most active device) identically zero, so its row sum is $0 \ne 1$ and
hence `greedyAllocLiteral N K ∉ allocSimplex N K`. -/
theorem not_mem_allocSimplex_greedyAllocLiteral {N K : ℕ} (hN : 0 < N) :
    greedyAllocLiteral N K ∉ allocSimplex N K := by
  intro hmem
  have hrow := sum_row_eq_one_of_mem_allocSimplex hmem ⟨N - 1, by omega⟩
  simp [greedyAllocLiteral_lastRow_eq_zero hN] at hrow

/-- Repaired slot index in $\{0, \dots, K - 1\}$ assigned to device $i \in \{0, \dots, N - 1\}$ by
the greedy heuristic (Algorithm 5): devices with $i \le N - K$ (1-indexed
$1 \le i \le N - K + 1$) share slot $0$, while each higher-index device $i > N - K$ receives its
own dedicated slot $N - i \in \{1, \dots, K - 1\}$. -/
def greedySlotIndex (N K : ℕ) (i : Fin N) : ℕ :=
  if i.1 ≤ N - K then 0 else N - i.1

/-- For $K > 0$, the greedy slot index of every device $i \in \{0, \dots, N - 1\}$ is strictly less
than $K$. -/
lemma greedySlotIndex_lt {N K : ℕ} (hK : 0 < K) (i : Fin N) :
    greedySlotIndex N K i < K := by
  unfold greedySlotIndex
  split_ifs with h
  · exact hK
  · omega

/-- Greedy allocation matrix $\mathbf{A}_h \in \mathbb{R}^{N \times K}$ constructed by Algorithm 5
(`\label{alg:greedy}`, Section V.A): assuming devices are ordered by non-decreasing activity
probability, the $K - 1$ most active devices $i \in \{N - K + 1, \dots, N - 1\}$ are each allocated
a dedicated slot $k = N - i$, while the remaining $N - K + 1$ devices $i \in \{0, \dots, N - K\}$
share slot $0$. -/
noncomputable def greedyAlloc {N K : ℕ} (hK : 0 < K) : AllocMatrix N K :=
  WithLp.toLp 2 fun p : Fin N × Fin K ↦
    if p.2 = ⟨greedySlotIndex N K p.1, greedySlotIndex_lt hK p.1⟩ then (1 : ℝ) else 0

@[simp]
lemma greedyAlloc_apply {N K : ℕ} (hK : 0 < K) (i : Fin N) (k : Fin K) :
    greedyAlloc hK (i, k) = if k.1 = greedySlotIndex N K i then (1 : ℝ) else 0 := by
  change (if k = ⟨greedySlotIndex N K i, greedySlotIndex_lt hK i⟩ then (1 : ℝ) else 0) = _
  simp [Fin.ext_iff]

/-- The greedy allocation matrix $\mathbf{A}_h$ is a binary allocation matrix. -/
theorem isBinaryAlloc_greedyAlloc {N K : ℕ} (hK : 0 < K) :
    IsBinaryAlloc (greedyAlloc (N := N) hK) := by
  intro i k
  rw [greedyAlloc_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- For $K > 0$, the Algorithm 5 greedy allocation matrix $\mathbf{A}_h$ belongs to the feasible
allocation simplex $\mathcal{H}$. -/
theorem greedyAlloc_mem_allocSimplex {N K : ℕ} (hK : 0 < K) :
    greedyAlloc hK ∈ allocSimplex N K := by
  rw [mem_allocSimplex_iff]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [greedyAlloc_apply]
    split_ifs <;> norm_num
  · change (∑ k : Fin K,
        if k = ⟨greedySlotIndex N K i, greedySlotIndex_lt hK i⟩ then (1 : ℝ) else 0) = 1
    simp

/-- First loop of Algorithm 5: every device $i$ with $i \le N - K$ is
assigned to the shared slot $0$ with probability $1$. -/
theorem greedyAlloc_shared_slot {N K : ℕ} (hK : 0 < K) {i : Fin N} (hi : i.1 ≤ N - K) :
    greedyAlloc hK (i, ⟨0, hK⟩) = 1 := by
  rw [greedyAlloc_apply]
  simp [greedySlotIndex, hi]

/-- Second loop of Algorithm 5: for $K \le N$ and any dedicated slot
$k \in \{1, \dots, K - 1\}$, device $i = N - k$ is assigned to slot $k$ with probability $1$. -/
theorem greedyAlloc_dedicated_slot_eq_one {N K : ℕ} (hK : 0 < K) (hKN : K ≤ N)
    {k : Fin K} (hk : 0 < k.1) :
    greedyAlloc hK ((⟨N - k.1, by omega⟩ : Fin N), k) = 1 := by
  rw [greedyAlloc_apply]
  have hnot : ¬ (N - k.1 ≤ N - K) := by omega
  have hslot : greedySlotIndex N K ⟨N - k.1, by omega⟩ = k.1 := by
    unfold greedySlotIndex
    simp only [hnot, ↓reduceIte]
    omega
  simp [hslot]

/-- In any dedicated slot $k \in \{1, \dots, K - 1\}$ with $K \le N$, no device $j \ne N - k$
places positive probability mass on slot $k$. -/
theorem greedyAlloc_dedicated_slot_eq_zero_of_ne {N K : ℕ} (hK : 0 < K) (hKN : K ≤ N)
    {k : Fin K} (hk : 0 < k.1) {j : Fin N} (hj : j ≠ (⟨N - k.1, by omega⟩ : Fin N)) :
    greedyAlloc hK (j, k) = 0 := by
  rw [greedyAlloc_apply]
  have hj_val : j.1 ≠ N - k.1 := fun hval ↦ hj (Fin.ext hval)
  have hne : k.1 ≠ greedySlotIndex N K j := by
    unfold greedySlotIndex
    split_ifs <;> omega
  simp [hne]

/-- Consequently, under the greedy allocation $\mathbf{A}_h$, each high-activity device
$i = N - k$ in a dedicated slot $k \in \{1, \dots, K - 1\}$ experiences zero contention
(`otherNoSelectProb = 1`) for every activity profile $\mathbf{X} \in \{0, 1\}^N$. -/
theorem otherNoSelectProb_greedyAlloc_dedicated {N K : ℕ} (hK : 0 < K) (hKN : K ≤ N)
    (X : ActivityProfile N) {k : Fin K} (hk : 0 < k.1) :
    otherNoSelectProb (greedyAlloc hK) X (⟨N - k.1, by omega⟩ : Fin N) k = 1 := by
  rw [otherNoSelectProb_eq_prod_sub_mul]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hj_ne : j ≠ (⟨N - k.1, by omega⟩ : Fin N) := (Finset.mem_erase.mp hj).1
  rw [greedyAlloc_dedicated_slot_eq_zero_of_ne hK hKN hk hj_ne, mul_zero, sub_zero]

/-! ### Multi-start best-of-$M$ candidate selection (Section V.A) -/

/-- Index $m^* \in \{0, \dots, M\}$ maximizing the expected throughput $T(\mathbf{A}^{(m)}; P)$
across a non-empty finite collection of $M + 1$ candidate allocation matrices (Section V.A, where
$M + 1 = 12$ random initializations are optimized in parallel and the AP selects the best matrix
for downlink transmission). -/
noncomputable def bestCandidateIndex {N K M : ℕ} (P : ActivityProfile N → ℝ)
    (A_cand : Fin (M + 1) → AllocMatrix N K) : Fin (M + 1) :=
  (Finset.univ.exists_max_image (fun m : Fin (M + 1) ↦ expectedThroughputDist P (A_cand m))
    Finset.univ_nonempty).choose

/-- Best candidate allocation matrix $\mathbf{A}^{(m^*)}$ selected among $M + 1$ candidate
allocation matrices by maximizing expected throughput $T(\cdot; P)$ (Section V.A). -/
noncomputable def bestCandidateAlloc {N K M : ℕ} (P : ActivityProfile N → ℝ)
    (A_cand : Fin (M + 1) → AllocMatrix N K) : AllocMatrix N K :=
  A_cand (bestCandidateIndex P A_cand)

/-- If every candidate matrix $\mathbf{A}^{(m)}$ lies in the feasible simplex $\mathcal{H}$, then
the selected best candidate matrix `bestCandidateAlloc P A_cand` also lies in $\mathcal{H}$. -/
theorem bestCandidateAlloc_mem_allocSimplex {N K M : ℕ} (P : ActivityProfile N → ℝ)
    {A_cand : Fin (M + 1) → AllocMatrix N K} (hA : ∀ m, A_cand m ∈ allocSimplex N K) :
    bestCandidateAlloc P A_cand ∈ allocSimplex N K :=
  hA (bestCandidateIndex P A_cand)

/-- The selected candidate allocation matrix `bestCandidateAlloc P A_cand` achieves expected
throughput at least as large as every candidate $\mathbf{A}^{(m)}$ in the ensemble. -/
theorem le_expectedThroughputDist_bestCandidateAlloc {N K M : ℕ} (P : ActivityProfile N → ℝ)
    (A_cand : Fin (M + 1) → AllocMatrix N K) (m : Fin (M + 1)) :
    expectedThroughputDist P (A_cand m) ≤
      expectedThroughputDist P (bestCandidateAlloc P A_cand) := by
  unfold bestCandidateAlloc bestCandidateIndex
  exact (Finset.univ.exists_max_image
    (fun m : Fin (M + 1) ↦ expectedThroughputDist P (A_cand m))
    Finset.univ_nonempty).choose_spec.2 m (Finset.mem_univ m)

/-- Specializing `le_expectedThroughputDist_bestCandidateAlloc` to independent Bernoulli activity
with parameter vector $\mathbf{p}$: the selected matrix dominates every candidate in the multi-start
ensemble. -/
theorem le_expectedThroughput_bestCandidateAlloc {N K M : ℕ} (p : Fin N → ℝ)
    (A_cand : Fin (M + 1) → AllocMatrix N K) (m : Fin (M + 1)) :
    expectedThroughput p (A_cand m) ≤
      expectedThroughput p (bestCandidateAlloc (bernoulliJointDist p) A_cand) :=
  le_expectedThroughputDist_bestCandidateAlloc (bernoulliJointDist p) A_cand m

/-! ### Section V.B: Symmetric bit-flipping user detection error model (Eq. (18)) -/

/-- Detected activity probability vector $\hat{\mathbf{p}}$ under the symmetric bit-flipping error
model (Section V.B, Eq. (18)), where false-alarm and miss-detection probabilities are both equal to
$p_{\mathrm{flip}}$:
$$\hat{p}_i = p_i + p_{\mathrm{flip}} - 2 p_{\mathrm{flip}} p_i.$$ -/
def symmetricErrorProb {N : ℕ} (p : Fin N → ℝ) (p_flip : ℝ) (i : Fin N) : ℝ :=
  p i + p_flip - 2 * p_flip * p i

@[simp]
lemma symmetricErrorProb_apply {N : ℕ} (p : Fin N → ℝ) (p_flip : ℝ) (i : Fin N) :
    symmetricErrorProb p p_flip i = p i + p_flip - 2 * p_flip * p i :=
  rfl

/-- Law of total probability decomposition of the symmetric detection error model Eq. (18) as a
convex combination of the true activity probability $p_i$ (no flip, probability
$1 - p_{\mathrm{flip}}$) and the complementary probability $1 - p_i$ (bit flip, probability
$p_{\mathrm{flip}}$). -/
theorem symmetricErrorProb_eq_convex_comb {N : ℕ} (p : Fin N → ℝ) (p_flip : ℝ) (i : Fin N) :
    symmetricErrorProb p p_flip i = (1 - p_flip) * p i + p_flip * (1 - p i) := by
  unfold symmetricErrorProb
  ring

/-- When $p_{\mathrm{flip}} = 0$ (error-free detection), the symmetric error model reduces to the
true activity probability vector $\mathbf{p}$. -/
@[simp]
theorem symmetricErrorProb_zero {N : ℕ} (p : Fin N → ℝ) :
    symmetricErrorProb p 0 = p := by
  ext i
  simp [symmetricErrorProb]

/-- When $p_{\mathrm{flip}} = 1/2$ (completely uninformative bit-flipping channel), the detected
activity probability equals $1/2$ for every device regardless of $p_i$. -/
theorem symmetricErrorProb_half {N : ℕ} (p : Fin N → ℝ) (i : Fin N) :
    symmetricErrorProb p (1 / 2) i = 1 / 2 := by
  unfold symmetricErrorProb
  ring

/-- If $\mathbf{p} \in [0, 1]^N$ is a valid activity probability vector and
$p_{\mathrm{flip}} \in [0, 1]$ (in particular for $p_{\mathrm{flip}} \in [0, 1/2]$ as in
Section V.B), then $\hat{\mathbf{p}} = \mathrm{symmetricErrorProb}(\mathbf{p}, p_{\mathrm{flip}})$
is a valid activity probability vector in $[0, 1]^N$. -/
theorem isValidActivityProb_symmetricErrorProb {N : ℕ} {p : Fin N → ℝ}
    (hp : IsValidActivityProb p) {p_flip : ℝ} (hflip : p_flip ∈ Set.Icc (0 : ℝ) 1) :
    IsValidActivityProb (symmetricErrorProb p p_flip) := by
  intro i
  rw [Set.mem_Icc, symmetricErrorProb_eq_convex_comb]
  have hp0 : 0 ≤ p i := (hp i).1
  have hp1 : p i ≤ 1 := (hp i).2
  have hf0 : 0 ≤ p_flip := hflip.1
  have hf1 : p_flip ≤ 1 := hflip.2
  constructor <;> nlinarith

/-- For any $\mathbf{p} \in [0, 1]^N$ and $p_{\mathrm{flip}} \in (0, 1)$, every device's detected
activity probability $\hat{p}_i$ under the symmetric error model lies strictly in $(0, 1)$, even if
$p_i \in \{0, 1\}$. -/
theorem symmetricErrorProb_mem_Ioo_of_pos {N : ℕ} {p : Fin N → ℝ}
    (hp : IsValidActivityProb p) {p_flip : ℝ} (hflip0 : 0 < p_flip) (hflip1 : p_flip < 1)
    (i : Fin N) :
    0 < symmetricErrorProb p p_flip i ∧ symmetricErrorProb p p_flip i < 1 := by
  rw [symmetricErrorProb_eq_convex_comb]
  have hp0 : 0 ≤ p i := (hp i).1
  have hp1 : p i ≤ 1 := (hp i).2
  constructor
  · rcases le_total (p i) (1 / 2) with h | h <;> nlinarith
  · rcases le_total (p i) (1 / 2) with h | h <;> nlinarith

/-- Under the symmetric bit-flipping error model with $p_{\mathrm{flip}} \in (0, 1)$, the proposal
joint distribution `bernoulliJointDist (symmetricErrorProb p p_flip)` assigns strictly positive
probability to every activity profile $\mathbf{X} \in \{0, 1\}^N$, ensuring that the importance
weight $w(\mathbf{x})$ in `\eqref{eq:weight}` is finite on all of $\{0, 1\}^N$. -/
theorem bernoulliJointDist_symmetricErrorProb_pos {N : ℕ} {p : Fin N → ℝ}
    (hp : IsValidActivityProb p) {p_flip : ℝ} (hflip0 : 0 < p_flip) (hflip1 : p_flip < 1)
    (X : ActivityProfile N) :
    0 < bernoulliJointDist (symmetricErrorProb p p_flip) X := by
  rw [bernoulliJointDist_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  have ⟨h0, h1⟩ := symmetricErrorProb_mem_Ioo_of_pos hp hflip0 hflip1 i
  split_ifs <;> linarith

/-! ### Section V.C: Asymmetric miss-detection error model (Eq. (19)) -/

/-- Detected activity probability vector $\hat{\mathbf{p}}$ under the asymmetric error model with
zero false-alarm probability and miss-detection probability $p_{\mathrm{miss}}$
(Section V.C, Eq. (19)):
$$\hat{p}_i = (1 - p_{\mathrm{miss}}) p_i.$$ -/
def asymmetricErrorProb {N : ℕ} (p : Fin N → ℝ) (p_miss : ℝ) (i : Fin N) : ℝ :=
  (1 - p_miss) * p i

@[simp]
lemma asymmetricErrorProb_apply {N : ℕ} (p : Fin N → ℝ) (p_miss : ℝ) (i : Fin N) :
    asymmetricErrorProb p p_miss i = (1 - p_miss) * p i :=
  rfl

/-- When $p_{\mathrm{miss}} = 0$ (no miss-detections), the asymmetric error model reduces to the
true activity probability vector $\mathbf{p}$. -/
@[simp]
theorem asymmetricErrorProb_zero {N : ℕ} (p : Fin N → ℝ) :
    asymmetricErrorProb p 0 = p := by
  ext i
  simp [asymmetricErrorProb]

/-- Under asymmetric miss-detection errors with $p_{\mathrm{miss}} \ge 0$, the detected activity
probability $\hat{p}_i$ never exceeds the true activity probability $p_i$. -/
theorem asymmetricErrorProb_le {N : ℕ} {p : Fin N → ℝ} (hp : IsValidActivityProb p)
    {p_miss : ℝ} (hmiss0 : 0 ≤ p_miss) (i : Fin N) :
    asymmetricErrorProb p p_miss i ≤ p i := by
  unfold asymmetricErrorProb
  have hp0 : 0 ≤ p i := (hp i).1
  nlinarith

/-- If $\mathbf{p} \in [0, 1]^N$ is a valid activity probability vector and
$p_{\mathrm{miss}} \in [0, 1]$ (in particular for $p_{\mathrm{miss}} \in [0, 1/2]$ as in
Section V.C), then $\hat{\mathbf{p}} = \mathrm{asymmetricErrorProb}(\mathbf{p}, p_{\mathrm{miss}})$
is a valid activity probability vector in $[0, 1]^N$. -/
theorem isValidActivityProb_asymmetricErrorProb {N : ℕ} {p : Fin N → ℝ}
    (hp : IsValidActivityProb p) {p_miss : ℝ} (hmiss : p_miss ∈ Set.Icc (0 : ℝ) 1) :
    IsValidActivityProb (asymmetricErrorProb p p_miss) := by
  intro i
  rw [Set.mem_Icc]
  unfold asymmetricErrorProb
  have hp0 : 0 ≤ p i := (hp i).1
  have hp1 : p i ≤ 1 := (hp i).2
  have hm0 : 0 ≤ p_miss := hmiss.1
  have hm1 : p_miss ≤ 1 := hmiss.2
  constructor <;> nlinarith

/-- If $p_i \in (0, 1]$ for all $i$ and $p_{\mathrm{miss}} \in (0, 1)$, then every device's
detected activity probability $\hat{p}_i = (1 - p_{\mathrm{miss}}) p_i$ lies strictly in
$(0, 1)$. -/
theorem asymmetricErrorProb_mem_Ioo {N : ℕ} {p : Fin N → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) {p_miss : ℝ} (hmiss0 : 0 < p_miss) (hmiss1 : p_miss < 1)
    (i : Fin N) :
    0 < asymmetricErrorProb p p_miss i ∧ asymmetricErrorProb p p_miss i < 1 := by
  unfold asymmetricErrorProb
  have ⟨hp0, hp1⟩ := hp i
  constructor <;> nlinarith

/-- Under the asymmetric miss-detection model with $p_{\mathrm{miss}} \in [0, 1)$ and $p_i < 1$ for
all $i$, the proposal distribution `bernoulliJointDist (asymmetricErrorProb p p_miss)` is
non-vanishing on the entire support of the target distribution `bernoulliJointDist p`. -/
theorem bernoulliJointDist_asymmetricErrorProb_ne_zero_of_ne_zero {N : ℕ} {p : Fin N → ℝ}
    (hp : IsValidActivityProb p) (hp1 : ∀ i, p i < 1)
    {p_miss : ℝ} (hmiss0 : 0 ≤ p_miss) (hmiss1 : p_miss < 1)
    (X : ActivityProfile N) (hX : bernoulliJointDist p X ≠ 0) :
    bernoulliJointDist (asymmetricErrorProb p p_miss) X ≠ 0 := by
  rw [bernoulliJointDist_apply] at hX ⊢
  rw [Finset.prod_ne_zero_iff] at hX ⊢
  intro i hi
  have hXi := hX i hi
  unfold asymmetricErrorProb
  split_ifs with hcond
  · simp only [hcond, ↓reduceIte] at hXi
    have h1 : 1 - p_miss ≠ 0 := by linarith
    exact mul_ne_zero h1 hXi
  · have hp0 : 0 ≤ p i := (hp i).1
    have hlt : p i < 1 := hp1 i
    have : (1 - p_miss) * p i < 1 := by nlinarith
    linarith

/-- If $p_i \in (0, 1)$ for all $i$ and $p_{\mathrm{miss}} \in [0, 1)$, then the proposal joint
distribution `bernoulliJointDist (asymmetricErrorProb p p_miss)` is strictly positive on every
activity profile $\mathbf{X} \in \{0, 1\}^N$. -/
theorem bernoulliJointDist_asymmetricErrorProb_pos {N : ℕ} {p : Fin N → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i < 1) {p_miss : ℝ} (hmiss0 : 0 ≤ p_miss) (hmiss1 : p_miss < 1)
    (X : ActivityProfile N) :
    0 < bernoulliJointDist (asymmetricErrorProb p p_miss) X := by
  rw [bernoulliJointDist_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  unfold asymmetricErrorProb
  have ⟨hp0, hp1⟩ := hp i
  split_ifs
  · nlinarith
  · nlinarith

/-! ### Section III.B: Non-convexity and non-binary optimal allocations -/

/-- Auxiliary binary $2 \times 2$ allocation matrix assigning both devices to slot $0$. -/
noncomputable def sameSlotZeroAlloc2 : AllocMatrix 2 2 :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 0

@[simp]
lemma sameSlotZeroAlloc2_apply (i k : Fin 2) :
    sameSlotZeroAlloc2 (i, k) = if k = 0 then (1 : ℝ) else 0 :=
  rfl

/-- Auxiliary binary $2 \times 2$ allocation matrix assigning both devices to slot $1$. -/
noncomputable def sameSlotOneAlloc2 : AllocMatrix 2 2 :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.2 = 1 then (1 : ℝ) else 0

@[simp]
lemma sameSlotOneAlloc2_apply (i k : Fin 2) :
    sameSlotOneAlloc2 (i, k) = if k = 1 then (1 : ℝ) else 0 :=
  rfl

/-- Auxiliary binary $2 \times 2$ identity allocation matrix assigning device $i$ to slot $i$. -/
noncomputable def diagAlloc2 : AllocMatrix 2 2 :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0

@[simp]
lemma diagAlloc2_apply (i k : Fin 2) :
    diagAlloc2 (i, k) = if i = k then (1 : ℝ) else 0 :=
  rfl

/-- Auxiliary binary $2 \times 2$ anti-diagonal allocation matrix assigning device $i$ to slot
$1 - i$. -/
noncomputable def antiDiagAlloc2 : AllocMatrix 2 2 :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.1 ≠ p.2 then (1 : ℝ) else 0

@[simp]
lemma antiDiagAlloc2_apply (i k : Fin 2) :
    antiDiagAlloc2 (i, k) = if i ≠ k then (1 : ℝ) else 0 :=
  rfl

lemma sameSlotZeroAlloc2_mem_allocSimplex : sameSlotZeroAlloc2 ∈ allocSimplex 2 2 := by
  rw [mem_allocSimplex_iff]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [sameSlotZeroAlloc2_apply]
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_two, sameSlotZeroAlloc2_apply, sameSlotZeroAlloc2_apply]
    norm_num

lemma sameSlotOneAlloc2_mem_allocSimplex : sameSlotOneAlloc2 ∈ allocSimplex 2 2 := by
  rw [mem_allocSimplex_iff]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [sameSlotOneAlloc2_apply]
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_two, sameSlotOneAlloc2_apply, sameSlotOneAlloc2_apply]
    norm_num

lemma diagAlloc2_mem_allocSimplex : diagAlloc2 ∈ allocSimplex 2 2 := by
  rw [mem_allocSimplex_iff]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [diagAlloc2_apply]
    split_ifs <;> norm_num
  · fin_cases i <;>
    · rw [Fin.sum_univ_two, diagAlloc2_apply, diagAlloc2_apply]
      norm_num

lemma antiDiagAlloc2_mem_allocSimplex : antiDiagAlloc2 ∈ allocSimplex 2 2 := by
  rw [mem_allocSimplex_iff]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [antiDiagAlloc2_apply]
    split_ifs <;> norm_num
  · fin_cases i <;>
    · rw [Fin.sum_univ_two, antiDiagAlloc2_apply, antiDiagAlloc2_apply]
      norm_num

lemma midpoint_sameSlotAlloc2 :
    (1 / 2 : ℝ) • sameSlotZeroAlloc2 + (1 / 2 : ℝ) • sameSlotOneAlloc2 =
      uniformAlloc 2 2 := by
  ext ⟨i, k⟩
  fin_cases i <;> fin_cases k <;>
    simp [sameSlotZeroAlloc2_apply, sameSlotOneAlloc2_apply, uniformAlloc_apply]

lemma midpoint_diagAlloc2 :
    (1 / 2 : ℝ) • diagAlloc2 + (1 / 2 : ℝ) • antiDiagAlloc2 =
      uniformAlloc 2 2 := by
  ext ⟨i, k⟩
  fin_cases i <;> fin_cases k <;>
    simp [diagAlloc2_apply, antiDiagAlloc2_apply, uniformAlloc_apply]

/-- Explicit closed-form formula for the expected throughput of a $2$-device, $2$-slot network. -/
lemma expectedThroughput_two_two (p : Fin 2 → ℝ) (A : AllocMatrix 2 2) :
    expectedThroughput p A =
      p 0 * (A (0, 0) * (1 - p 1 * A (1, 0)) + A (0, 1) * (1 - p 1 * A (1, 1))) +
      p 1 * (A (1, 0) * (1 - p 0 * A (0, 0)) + A (1, 1) * (1 - p 0 * A (0, 1))) := by
  rw [expectedThroughput_eq_closedFormThroughput]
  change (∑ i : Fin 2, p i * ∑ k : Fin 2, A (i, k) *
      ∏ j ∈ Finset.univ.erase i, (1 - p j * A (j, k))) = _
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, herase0, herase1]
  simp

/-- The expected throughput objective $T(\mathbf{A}; \mathbf{p})$ is non-convex on the feasible
simplex $\mathcal{H}$ (`allocSimplex 2 2`), even for a homogeneous $2$-device, $2$-slot network
with activity probabilities $p_i = 1/3 < 1/2$ (Section III.B, line 244). -/
theorem not_convexOn_expectedThroughput :
    ∃ p : Fin 2 → ℝ, IsValidActivityProb p ∧ (∀ i, p i < 1 / 2) ∧
      ¬ ConvexOn ℝ (allocSimplex 2 2) (expectedThroughput p) := by
  refine ⟨fun _ ↦ 1 / 3, fun _ ↦ by constructor <;> norm_num, fun _ ↦ by norm_num, ?_⟩
  intro hconv
  have hle := hconv.2 sameSlotZeroAlloc2_mem_allocSimplex sameSlotOneAlloc2_mem_allocSimplex
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [midpoint_sameSlotAlloc2] at hle
  rw [expectedThroughput_two_two, expectedThroughput_two_two, expectedThroughput_two_two] at hle
  simp only [uniformAlloc_apply, sameSlotZeroAlloc2_apply, sameSlotOneAlloc2_apply,
    smul_eq_mul] at hle
  norm_num at hle

/-- The expected throughput maximization objective $T(\mathbf{A}; \mathbf{p})$ is also non-concave
on the feasible simplex $\mathcal{H}$ (`allocSimplex 2 2`) for $p_i = 1/3 < 1/2$, so maximizing
$T(\mathbf{A}; \mathbf{p})$ over $\mathcal{H}$ is a genuinely non-convex optimization problem with
multiple local maxima (Section III.B, line 244 & Section V.A, line 445). -/
theorem not_concaveOn_expectedThroughput :
    ∃ p : Fin 2 → ℝ, IsValidActivityProb p ∧ (∀ i, p i < 1 / 2) ∧
      ¬ ConcaveOn ℝ (allocSimplex 2 2) (expectedThroughput p) := by
  refine ⟨fun _ ↦ 1 / 3, fun _ ↦ by constructor <;> norm_num, fun _ ↦ by norm_num, ?_⟩
  intro hconc
  have hge := hconc.2 diagAlloc2_mem_allocSimplex antiDiagAlloc2_mem_allocSimplex
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [midpoint_diagAlloc2] at hge
  rw [expectedThroughput_two_two, expectedThroughput_two_two, expectedThroughput_two_two] at hge
  simp only [uniformAlloc_apply, diagAlloc2_apply, antiDiagAlloc2_apply,
    smul_eq_mul] at hge
  norm_num at hge

/-- Non-binary optimal allocation matrix for $N = 2$ devices and $K = 3$ slots: device $0$ uses
slot $0$ exclusively, while device $1$ randomizes uniformly $(1/2, 1/2)$ across slots $1$ and
$2$. -/
noncomputable def nonBinaryOptAlloc23 : AllocMatrix 2 3 :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 3 ↦
    if p.1 = 0 then
      if p.2 = 0 then (1 : ℝ) else 0
    else
      if p.2 = 0 then (0 : ℝ) else 1 / 2

@[simp]
lemma nonBinaryOptAlloc23_apply (i : Fin 2) (k : Fin 3) :
    nonBinaryOptAlloc23 (i, k) =
      if i = 0 then (if k = 0 then (1 : ℝ) else 0) else (if k = 0 then 0 else 1 / 2) :=
  rfl

lemma nonBinaryOptAlloc23_mem_allocSimplex : nonBinaryOptAlloc23 ∈ allocSimplex 2 3 := by
  rw [mem_allocSimplex_iff]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;>
    · rw [nonBinaryOptAlloc23_apply]
      norm_num
  · fin_cases i <;>
    · rw [Fin.sum_univ_three, nonBinaryOptAlloc23_apply, nonBinaryOptAlloc23_apply,
        nonBinaryOptAlloc23_apply]
      norm_num

lemma not_isBinaryAlloc_nonBinaryOptAlloc23 : ¬ IsBinaryAlloc nonBinaryOptAlloc23 := by
  intro hbin
  rcases hbin 1 1 with h | h <;>
  · rw [nonBinaryOptAlloc23_apply] at h
    norm_num at h

/-- Solutions $\mathbf{A}^*$ to the throughput maximization problem `\eqref{eq:opt_prob}` admit
strictly non-binary global maximizers when $p_i < 1/2$ for all $i = 1, \dots, N$
(Section III.B, line 244). -/
theorem exists_nonBinary_maximizer_expectedThroughput :
    ∃ p : Fin 2 → ℝ, IsValidActivityProb p ∧ (∀ i, 0 < p i ∧ p i < 1 / 2) ∧
      ∃ A_star ∈ allocSimplex 2 3, ¬ IsBinaryAlloc A_star ∧
        ∀ A ∈ allocSimplex 2 3,
          expectedThroughput p A ≤ expectedThroughput p A_star := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 3
  have hp : IsValidActivityProb p := fun _ ↦ by constructor <;> norm_num
  refine ⟨p, hp, fun _ ↦ by constructor <;> norm_num,
    nonBinaryOptAlloc23, nonBinaryOptAlloc23_mem_allocSimplex,
    not_isBinaryAlloc_nonBinaryOptAlloc23, fun A hA ↦ ?_⟩
  have hle : expectedThroughput p A ≤ ∑ i : Fin 2, p i :=
    expectedThroughput_le_sum_prob hp hA
  have hstar : expectedThroughput p nonBinaryOptAlloc23 = ∑ i : Fin 2, p i := by
    rw [expectedThroughput_eq_closedFormThroughput]
    change (∑ i : Fin 2, p i * ∑ k : Fin 3, nonBinaryOptAlloc23 (i, k) *
        ∏ j ∈ Finset.univ.erase i, (1 - p j * nonBinaryOptAlloc23 (j, k))) =
      ∑ i : Fin 2, p i
    have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three,
      herase0, herase1]
    simp only [Finset.prod_singleton, nonBinaryOptAlloc23_apply, p]
    norm_num
  linarith

/-- Non-binary optimal allocation matrix for $N = 3$ devices and $K = 2$ slots under uniform
activity probability $p_i = 1/3$: device $0$ uses slot $0$, device $1$ uses slot $1$, and device
$2$ randomizes uniformly $(1/2, 1/2)$ across both slots. -/
noncomputable def nonBinaryOptAlloc32 : AllocMatrix 3 2 :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 2 ↦
    if p.1 = 0 then (if p.2 = 0 then (1 : ℝ) else 0)
    else if p.1 = 1 then (if p.2 = 0 then (0 : ℝ) else 1)
    else 1 / 2

@[simp]
lemma nonBinaryOptAlloc32_apply (i : Fin 3) (k : Fin 2) :
    nonBinaryOptAlloc32 (i, k) =
      if i = 0 then (if k = 0 then (1 : ℝ) else 0)
      else if i = 1 then (if k = 0 then (0 : ℝ) else 1)
      else 1 / 2 :=
  rfl

lemma nonBinaryOptAlloc32_mem_allocSimplex : nonBinaryOptAlloc32 ∈ allocSimplex 3 2 := by
  rw [mem_allocSimplex_iff]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> simp [nonBinaryOptAlloc32_apply]
  · fin_cases i <;>
    · rw [Fin.sum_univ_two, nonBinaryOptAlloc32_apply, nonBinaryOptAlloc32_apply]
      norm_num

lemma not_isBinaryAlloc_nonBinaryOptAlloc32 : ¬ IsBinaryAlloc nonBinaryOptAlloc32 := by
  intro hbin
  rcases hbin 2 0 with h | h <;>
  · rw [nonBinaryOptAlloc32_apply] at h
    norm_num at h

private lemma expectedThroughput_three_two_third (A : AllocMatrix 3 2)
    (hA : A ∈ allocSimplex 3 2) :
    expectedThroughput (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) A =
      25 / 36 -
        ((2 * A (0, 0) - 1) * (2 * A (1, 0) - 1) +
         (2 * A (0, 0) - 1) * (2 * A (2, 0) - 1) +
         (2 * A (1, 0) - 1) * (2 * A (2, 0) - 1)) / 12 := by
  rw [expectedThroughput_eq_closedFormThroughput]
  change (∑ i : Fin 3, (1 / 3 : ℝ) * ∑ k : Fin 2, A (i, k) *
      ∏ j ∈ Finset.univ.erase i, (1 - (1 / 3 : ℝ) * A (j, k))) = _
  have he0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have he1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have he2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have hr0 : A (0, 0) + A (0, 1) = 1 := by
    simpa [Fin.sum_univ_two] using sum_row_eq_one_of_mem_allocSimplex hA 0
  have hr1 : A (1, 0) + A (1, 1) = 1 := by
    simpa [Fin.sum_univ_two] using sum_row_eq_one_of_mem_allocSimplex hA 1
  have hr2 : A (2, 0) + A (2, 1) = 1 := by
    simpa [Fin.sum_univ_two] using sum_row_eq_one_of_mem_allocSimplex hA 2
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, he0, he1, he2, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  have h10 : A (0, 1) = 1 - A (0, 0) := by linarith
  have h11 : A (1, 1) = 1 - A (1, 0) := by linarith
  have h12 : A (2, 1) = 1 - A (2, 0) := by linarith
  rw [h10, h11, h12]
  ring

/-- In the genuine contention regime ($N = 3 > K = 2$, $p_i = 1/3 \in (0, 1/2)$ for every device),
the strictly non-binary matrix `nonBinaryOptAlloc32` is a global maximizer of
`expectedThroughputDist P` over `allocSimplex 3 2` (attaining $T = 7/9$), and the objective is
strictly non-constant on $\mathcal{H}$ (taking value $4/9 < 7/9$ when all devices collide on slot
$0$). -/
theorem exists_nonBinary_maximizer_expectedThroughputDist :
    ∃ P : ActivityProfile 3 → ℝ, ProbabilityTheory.IsProbDist P ∧
      ∃ A_star ∈ allocSimplex 3 2, ¬ IsBinaryAlloc A_star ∧
        (∀ A ∈ allocSimplex 3 2,
          expectedThroughputDist P A ≤ expectedThroughputDist P A_star) ∧
        ∃ A_sub ∈ allocSimplex 3 2,
          expectedThroughputDist P A_sub < expectedThroughputDist P A_star := by
  let p : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hp : IsValidActivityProb p := fun _ ↦ by constructor <;> norm_num
  have hstar : expectedThroughput p nonBinaryOptAlloc32 = 7 / 9 := by
    rw [expectedThroughput_three_two_third nonBinaryOptAlloc32 nonBinaryOptAlloc32_mem_allocSimplex]
    simp [nonBinaryOptAlloc32_apply]
    norm_num
  let A_sub : AllocMatrix 3 2 :=
    WithLp.toLp 2 fun q : Fin 3 × Fin 2 ↦ if q.2 = 0 then (1 : ℝ) else 0
  have hA_sub_mem : A_sub ∈ allocSimplex 3 2 := by
    rw [mem_allocSimplex_iff]
    refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
    · fin_cases k <;> simp [A_sub]
    · rw [Fin.sum_univ_two]; simp [A_sub]
  have hsub : expectedThroughput p A_sub = 4 / 9 := by
    rw [expectedThroughput_three_two_third A_sub hA_sub_mem]
    simp [A_sub]
    norm_num
  refine ⟨bernoulliJointDist p, isProbDist_bernoulliJointDist hp,
    nonBinaryOptAlloc32, nonBinaryOptAlloc32_mem_allocSimplex,
    not_isBinaryAlloc_nonBinaryOptAlloc32, fun A hA ↦ ?_,
    A_sub, hA_sub_mem, by change expectedThroughput p A_sub < expectedThroughput p _; linarith⟩
  change expectedThroughput p A ≤ expectedThroughput p nonBinaryOptAlloc32
  rw [hstar, expectedThroughput_three_two_third A hA]
  set u0 : ℝ := 2 * A (0, 0) - 1
  set u1 : ℝ := 2 * A (1, 0) - 1
  set u2 : ℝ := 2 * A (2, 0) - 1
  have hu0_lo : 0 ≤ 1 + u0 := by linarith [entry_nonneg_of_mem_allocSimplex hA 0 0]
  have hu0_hi : 0 ≤ 1 - u0 := by linarith [entry_le_one_of_mem_allocSimplex hA 0 0]
  have hu1_lo : 0 ≤ 1 + u1 := by linarith [entry_nonneg_of_mem_allocSimplex hA 1 0]
  have hu1_hi : 0 ≤ 1 - u1 := by linarith [entry_le_one_of_mem_allocSimplex hA 1 0]
  have hu2_lo : 0 ≤ 1 + u2 := by linarith [entry_nonneg_of_mem_allocSimplex hA 2 0]
  have hu2_hi : 0 ≤ 1 - u2 := by linarith [entry_le_one_of_mem_allocSimplex hA 2 0]
  have hprod_pos : 0 ≤ (1 + u0) * (1 + u1) * (1 + u2) := by positivity
  have hprod_neg : 0 ≤ (1 - u0) * (1 - u1) * (1 - u2) := by positivity
  have hident : 2 * (1 + (u0 * u1 + u0 * u2 + u1 * u2)) =
      (1 + u0) * (1 + u1) * (1 + u2) + (1 - u0) * (1 - u1) * (1 - u2) := by ring
  linarith

end Papers.arxiv_2407_18806
