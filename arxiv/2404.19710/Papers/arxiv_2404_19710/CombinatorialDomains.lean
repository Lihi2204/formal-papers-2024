module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v3), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Papers.arxiv_2404_19710.RankDecomposition

/-!
# Combinatorial Perspective on Codeword Domains and Topology-Destroying Network Constructions

This module formalizes Section 3 of Beshkov and Einevoll (arXiv:2404.19710v3), covering the
combinatorial enumeration of binary codeword domains by codeword size, the asymptotic vanishing of
the uniform-draw fraction of topologically destructive codeword domains in wide networks, the rank
behavior of narrow versus wide single-layer ReLU networks, and the explicit weight-matrix
constructions of topology-destroying wide networks via non-positive weights, row-sign rank selection
matrices, multi-layer inhibition, and column-sign Dale's principle networks.

1. **Combinatorial enumeration of codeword domains**: exact counts of binary codewords
   $J \in \{0, 1\}^{n_K}$ of size $\|J\|_0 = k$, total count $\sum_{k=0}^{n_K} \binom{n_K}{k} =
   2^{n_K}$, partition into topologically destructive codewords ($\|J\|_0 < m$, count
   $\sum_{k=0}^{m-1} \binom{n_K}{k}$) and topologically preserving codewords ($\|J\|_0 \ge m$,
   count $\sum_{k=m}^{n_K} \binom{n_K}{k}$), maximization of $\binom{n_K}{k}$ at
   $k = \lfloor n_K / 2 \rfloor$ and $k = \lceil n_K / 2 \rceil$, and the limit
   $\lim_{n_K \to \infty} 2^{-n_K} \sum_{k=0}^{m-1} \binom{n_K}{k} = 0$.
2. **Narrow and wide single-layer networks**: the upper bound
   $\mathrm{rank}(\Phi^1(x)) \le \min\{m, n_1\}$, the guarantee that in the narrow regime
   $n_1 < m$ every point of $\mathcal{M}$ lies in a topologically destructive region of rank
   $< m$, and when $n_1 \le m$ ($m > 0$) the guaranteed existence of a nonempty open topologically
   destructive region in $\mathbb{R}^m$.
3. **Topology-destroying wide networks and Dale's principle**:
   - *Non-positive weights*: when $W_{i,j} \le 0$ and $b = 0$, every non-negative (and in
     particular every strictly positive) input $x \in (0, \infty)^m$ maps to $0$ with codeword
     size $0$ and local rank $0$.
   - *Rank selection matrix*: the diagonal involution $R(k, n)$ with $+1$ on the first $k$ diagonal
     entries and $-1$ on the remaining $n - k$ diagonal entries, satisfying $R(k, n)^2 = I_n$,
     $R(k, n)^{\mathsf{T}} = R(k, n)$, and $\mathrm{rank}(R(k, n)) = n$.
   - *Row-sign construction (modified Dale's principle)*: for $R(k, n_1) W$ with $W > 0$ (or
     $W < 0$) and $x \in (0, \infty)^m$, $x$ and $-x$ activate $k$ and $n_1 - k$ neurons
     respectively, bounding the minimum local rank over $\{x, -x\}$ by $\min\{k, n_1 - k, m\}$.
   - *Multi-layer inhibition collapse*: because any ReLU layer outputs into $[0, \infty)^{n_1}$,
     appending an inhibitory layer with $W_2 \le 0$ and $b_2 \le 0$ collapses the output and local
     rank to $0$ on all of $\mathbb{R}^m$.
   - *Column-sign construction (Dale's principle)*: for $W R(k, m)$ with $W > 0$ evaluated on
     strictly positive inputs $x \in (0, \infty)^m$, the purely excitatory case $k = m$ activates
     all $n_1$ neurons with local rank $\mathrm{rank}(W)$, the purely inhibitory case $k = 0$
     activates $0$ neurons with local rank $0$, and every balanced regime $0 < k < m$ admits both a
     strictly positive input activating all $n_1$ neurons (local rank $\mathrm{rank}(W)$) and a
     strictly positive input activating $0$ neurons (local rank $0$).

## Main declarations

* `Papers.arxiv_2404_19710.codewordEquivFinset`,
  `Papers.arxiv_2404_19710.card_codewords_of_size`: bijection between binary codewords and finite
  subsets of $\mathrm{Fin}\, n_K$, and the identity
  $|\{J \in \{0, 1\}^{n_K} \mid \|J\|_0 = k\}| = \binom{n_K}{k}$.
* `Papers.arxiv_2404_19710.destructiveCodewordCount`,
  `Papers.arxiv_2404_19710.preservingCodewordCount`,
  `Papers.arxiv_2404_19710.card_codewords_size_lt`,
  `Papers.arxiv_2404_19710.card_codewords_size_ge`,
  `Papers.arxiv_2404_19710.destructiveCodewordCount_add_preservingCodewordCount`: counts of
  destructive ($\|J\|_0 < m$) and preserving ($\|J\|_0 \ge m$) codewords and their sum $2^{n_K}$.
* `Papers.arxiv_2404_19710.choose_le_choose_half`,
  `Papers.arxiv_2404_19710.choose_le_choose_ceil_half`: maximization of $\binom{n_K}{k}$ at
  $\lfloor n_K / 2 \rfloor$ and $\lceil n_K / 2 \rceil$.
* `Papers.arxiv_2404_19710.destructiveCodewordProb`,
  `Papers.arxiv_2404_19710.tendsto_destructiveCodewordProb_zero`: uniform-draw probability of a
  destructive codeword size $< m$ and its convergence to $0$ as $n_K \to \infty$.
* `Papers.arxiv_2404_19710.ReluNetwork.localRank_ofLayer_le_min`,
  `Papers.arxiv_2404_19710.ReluNetwork.localRank_ofLayer_lt_of_lt`,
  `Papers.arxiv_2404_19710.ReluNetwork.biUnion_lowRankRegion_eq_of_narrow`,
  `Papers.arxiv_2404_19710.ReluNetwork.exists_nonempty_isOpen_localRank_ofLayer_lt_of_le`,
  `Papers.arxiv_2404_19710.ReluNetwork.exists_localRank_ofLayer_lt_of_le`: single-layer rank
  bounds, complete topological destruction for $n_1 < m$, and guaranteed existence of a nonempty
  open destructive region on $\mathbb{R}^m$ for $n_1 \le m$.
* `Papers.arxiv_2404_19710.rankSelectionDiag`, `Papers.arxiv_2404_19710.rankSelectionMatrix`,
  `Papers.arxiv_2404_19710.rank_rankSelectionMatrix`: the diagonal rank selection matrix
  $R(k, n)$ and its algebraic and rank properties.
* `Papers.arxiv_2404_19710.rowSelectedLayer`,
  `Papers.arxiv_2404_19710.codewordSize_rowSelectedLayer_pos`,
  `Papers.arxiv_2404_19710.codewordSize_rowSelectedLayer_neg`,
  `Papers.arxiv_2404_19710.min_localRank_rowSelectedLayer_le`: the row-sign construction
  $R(k, n_1) W$ and its minimum-rank bound $\min\{k, n_1 - k, m\}$.
* `Papers.arxiv_2404_19710.eval_snoc_eq_zero_and_localRank_eq_zero_of_nonpos_layer`: global rank
  collapse in deeper networks under an inhibitory subsequent layer.
* `Papers.arxiv_2404_19710.daleLayer`,
  `Papers.arxiv_2404_19710.localRank_daleLayer_full_excitatory`,
  `Papers.arxiv_2404_19710.localRank_daleLayer_full_inhibitory`,
  `Papers.arxiv_2404_19710.balanced_daleLayer_has_preserving_and_destructive_pos_inputs`: the
  column-sign Dale's principle construction $W R(k, m)$ across excitatory, inhibitory, and balanced
  regimes.

## Source correspondence

* Section 3 (lines 196–208): `card_codewords`, `sum_choose_eq_two_pow`, `codewordEquivFinset`,
  `card_codewords_of_size`, `destructiveCodewordCount`, `preservingCodewordCount`,
  `card_codewords_size_lt`, `card_codewords_size_ge`,
  `destructiveCodewordCount_add_preservingCodewordCount`, `choose_le_choose_half`,
  `choose_half_eq_choose_ceil_half`, `choose_le_choose_ceil_half`, `destructiveCodewordProb`,
  `tendsto_destructiveCodewordProb_zero`.
* Section 3.1, Figure 2A (lines 209–215): `ReluNetwork.localRank_ofLayer_le_min`,
  `ReluNetwork.localRank_ofLayer_lt_of_lt`, `ReluNetwork.biUnion_lowRankRegion_eq_of_narrow`,
  `ReluNetwork.exists_nonempty_isOpen_localRank_ofLayer_lt_of_le`,
  `ReluNetwork.exists_localRank_ofLayer_lt_of_le`.
* Section 3.2, Equation (10), Figure 2C–D (lines 253–274): `eval_eq_zero_of_nonpos_weight`,
  `localRank_eq_zero_of_nonpos_weight`, `rankSelectionDiag`, `rankSelectionMatrix`,
  `rankSelectionMatrix_mul_self`, `rank_rankSelectionMatrix`, `rowSelectedLayer`,
  `codewordSize_rowSelectedLayer_pos`, `codewordSize_rowSelectedLayer_neg`,
  `min_localRank_rowSelectedLayer_le`, `min_localRank_rowSelectedLayer_le_of_neg_weight`,
  `eval_snoc_eq_zero_and_localRank_eq_zero_of_nonpos_layer`, `daleLayer`,
  `localRank_daleLayer_full_excitatory`, `localRank_daleLayer_full_inhibitory`,
  `balanced_daleLayer_has_preserving_and_destructive_pos_inputs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19710

open Matrix BigOperators Filter Topology NeuralNetwork

/-! ### 1. Combinatorial Enumeration of Codeword Domains -/

/-- The total number of binary codewords in $\{0, 1\}^{n_K}$ is $2^{n_K}$. -/
theorem card_codewords (nK : ℕ) : Fintype.card (Fin nK → Bool) = 2 ^ nK := by
  simp

/-- The binomial sum identity $\sum_{k=0}^{n_K} \binom{n_K}{k} = 2^{n_K}$. -/
theorem sum_choose_eq_two_pow (nK : ℕ) :
    (∑ k ∈ Finset.range (nK + 1), nK.choose k) = 2 ^ nK :=
  Nat.sum_range_choose nK

/-- Equivalence between binary codewords $J : \mathrm{Fin}\, n_K \to \mathrm{Bool}$ and subsets
$S \subseteq \mathrm{Fin}\, n_K$ of active neuron indices. -/
def codewordEquivFinset (nK : ℕ) : (Fin nK → Bool) ≃ Finset (Fin nK) where
  toFun J := Finset.univ.filter fun i : Fin nK ↦ J i = true
  invFun S := fun i ↦ decide (i ∈ S)
  left_inv J := by ext i; simp
  right_inv S := by ext i; simp

theorem codewordEquivFinset_apply (nK : ℕ) (J : Fin nK → Bool) :
    codewordEquivFinset nK J = Finset.univ.filter (fun i : Fin nK ↦ J i = true) := by rfl

@[simp] theorem codewordEquivFinset_symm_apply (nK : ℕ) (S : Finset (Fin nK)) (i : Fin nK) :
    (codewordEquivFinset nK).symm S i = decide (i ∈ S) := by rfl

@[simp] theorem mem_codewordEquivFinset_iff {nK : ℕ} (J : Fin nK → Bool) (i : Fin nK) :
    i ∈ codewordEquivFinset nK J ↔ J i = true := by
  simp [codewordEquivFinset]

/-- Under `codewordEquivFinset`, the cardinality of the active-index set equals the codeword size
$\|J\|_0$. -/
@[simp] theorem card_codewordEquivFinset {nK : ℕ} (J : Fin nK → Bool) :
    (codewordEquivFinset nK J).card = codewordSize J := by
  rw [codewordEquivFinset_apply, codewordSize_def]

/-- The number of binary codewords $J \in \{0, 1\}^{n_K}$ of codeword size $\|J\|_0 = k$ is
$\binom{n_K}{k}$. -/
theorem card_codewords_of_size (nK k : ℕ) :
    (Finset.univ.filter (fun J : Fin nK → Bool ↦ codewordSize J = k)).card = nK.choose k := by
  have hmap :
      Finset.map (codewordEquivFinset nK).toEmbedding
        (Finset.univ.filter (fun J : Fin nK → Bool ↦ codewordSize J = k)) =
      Finset.powersetCard k (Finset.univ : Finset (Fin nK)) := by
    ext S
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨J, rfl, rfl⟩; exact card_codewordEquivFinset J
    · intro hcard
      refine ⟨(codewordEquivFinset nK).symm S, ?_, (codewordEquivFinset nK).apply_symm_apply S⟩
      rw [← card_codewordEquivFinset ((codewordEquivFinset nK).symm S),
        (codewordEquivFinset nK).apply_symm_apply, hcard]
  rw [← Finset.card_map (codewordEquivFinset nK).toEmbedding, hmap,
    Finset.card_powersetCard, Finset.card_fin]

/-- The number of topologically destructive binary codewords in $\{0, 1\}^{n_K}$ of size
$\|J\|_0 < m$, equal to $\sum_{k=0}^{m-1} \binom{n_K}{k}$. -/
def destructiveCodewordCount (nK m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, nK.choose k

theorem destructiveCodewordCount_def (nK m : ℕ) :
    destructiveCodewordCount nK m = ∑ k ∈ Finset.range m, nK.choose k := by rfl

@[simp] theorem destructiveCodewordCount_zero (nK : ℕ) :
    destructiveCodewordCount nK 0 = 0 := by
  simp [destructiveCodewordCount]

theorem destructiveCodewordCount_succ (nK m : ℕ) :
    destructiveCodewordCount nK (m + 1) = destructiveCodewordCount nK m + nK.choose m := by
  rw [destructiveCodewordCount_def, destructiveCodewordCount_def, Finset.sum_range_succ]

/-- The number of topologically preserving binary codewords in $\{0, 1\}^{n_K}$ of size
$\|J\|_0 \ge m$, equal to $\sum_{k=m}^{n_K} \binom{n_K}{k}$. -/
def preservingCodewordCount (nK m : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico m (nK + 1), nK.choose k

theorem preservingCodewordCount_def (nK m : ℕ) :
    preservingCodewordCount nK m = ∑ k ∈ Finset.Ico m (nK + 1), nK.choose k := by rfl

@[simp] theorem preservingCodewordCount_zero (nK : ℕ) :
    preservingCodewordCount nK 0 = 2 ^ nK := by
  simpa [preservingCodewordCount] using Nat.sum_range_choose nK

@[simp] theorem preservingCodewordCount_eq_zero_of_lt {nK m : ℕ} (h : nK < m) :
    preservingCodewordCount nK m = 0 := by
  rw [preservingCodewordCount_def, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

private theorem card_filter_add_card_filter_not {α : Type*}
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter] at hx₁ hx₂
    exact hx₂.2 hx₁.2

/-- The cardinality of the set of binary codewords $J \in \{0, 1\}^{n_K}$ with $\|J\|_0 < m$
equals `destructiveCodewordCount nK m`. -/
theorem card_codewords_size_lt (nK m : ℕ) :
    (Finset.univ.filter (fun J : Fin nK → Bool ↦ codewordSize J < m)).card =
      destructiveCodewordCount nK m := by
  have hbi :
      Finset.univ.filter (fun J : Fin nK → Bool ↦ codewordSize J < m) =
        (Finset.range m).biUnion
          (fun k ↦ Finset.univ.filter (fun J : Fin nK → Bool ↦ codewordSize J = k)) := by
    ext J
    simp
  rw [hbi, Finset.card_biUnion]
  · simp_rw [card_codewords_of_size, destructiveCodewordCount_def]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro J h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

/-- The cardinality of the set of binary codewords $J \in \{0, 1\}^{n_K}$ with $\|J\|_0 \ge m$
equals `preservingCodewordCount nK m`. -/
theorem card_codewords_size_ge (nK m : ℕ) :
    (Finset.univ.filter (fun J : Fin nK → Bool ↦ m ≤ codewordSize J)).card =
      preservingCodewordCount nK m := by
  have hbi :
      Finset.univ.filter (fun J : Fin nK → Bool ↦ m ≤ codewordSize J) =
        (Finset.Ico m (nK + 1)).biUnion
          (fun k ↦ Finset.univ.filter (fun J : Fin nK → Bool ↦ codewordSize J = k)) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · intro hm
      exact ⟨codewordSize J, ⟨hm, Nat.lt_succ_of_le (codewordSize_le J)⟩, rfl⟩
    · rintro ⟨k, ⟨hm, _⟩, rfl⟩
      exact hm
  rw [hbi, Finset.card_biUnion]
  · simp_rw [card_codewords_of_size, preservingCodewordCount_def]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro J h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

/-- The destructive ($\|J\|_0 < m$) and preserving ($\|J\|_0 \ge m$) codeword sets partition the
$2^{n_K}$ binary codewords. -/
theorem card_codewords_size_lt_add_card_codewords_size_ge (nK m : ℕ) :
    (Finset.univ.filter (fun J : Fin nK → Bool ↦ codewordSize J < m)).card +
      (Finset.univ.filter (fun J : Fin nK → Bool ↦ m ≤ codewordSize J)).card = 2 ^ nK := by
  have hnot :
      (Finset.univ.filter (fun J : Fin nK → Bool ↦ m ≤ codewordSize J)) =
        Finset.univ.filter (fun J : Fin nK → Bool ↦ ¬ codewordSize J < m) := by
    ext J; simp
  rw [hnot, card_filter_add_card_filter_not, Finset.card_univ, card_codewords]

/-- The destructive and preserving codeword counts sum to $2^{n_K}$. -/
theorem destructiveCodewordCount_add_preservingCodewordCount (nK m : ℕ) :
    destructiveCodewordCount nK m + preservingCodewordCount nK m = 2 ^ nK := by
  rw [← card_codewords_size_lt, ← card_codewords_size_ge,
    card_codewords_size_lt_add_card_codewords_size_ge]

/-- When $n_K < m$, all $2^{n_K}$ binary codewords have size $< m$. -/
theorem destructiveCodewordCount_eq_two_pow_of_lt {nK m : ℕ} (h : nK < m) :
    destructiveCodewordCount nK m = 2 ^ nK := by
  have hsum := destructiveCodewordCount_add_preservingCodewordCount nK m
  rw [preservingCodewordCount_eq_zero_of_lt h, add_zero] at hsum
  exact hsum

/-- For a fixed layer width $n_K$, the binomial coefficient $\binom{n_K}{k}$ is maximized at the
floor half-width $k = \lfloor n_K / 2 \rfloor$. -/
theorem choose_le_choose_half (nK k : ℕ) : nK.choose k ≤ nK.choose (nK / 2) :=
  Nat.choose_le_middle k nK

/-- Symmetry of the middle binomial coefficients at $\lfloor n_K / 2 \rfloor$ and
$\lceil n_K / 2 \rceil = (n_K + 1) / 2$. -/
theorem choose_half_eq_choose_ceil_half (nK : ℕ) :
    nK.choose (nK / 2) = nK.choose ((nK + 1) / 2) := by
  have hsub : nK - nK / 2 = (nK + 1) / 2 := by omega
  rw [← hsub, Nat.choose_symm (Nat.div_le_self nK 2)]

/-- For a fixed layer width $n_K$, the binomial coefficient $\binom{n_K}{k}$ is also maximized at
the ceiling half-width $k = \lceil n_K / 2 \rceil = (n_K + 1) / 2$. -/
theorem choose_le_choose_ceil_half (nK k : ℕ) : nK.choose k ≤ nK.choose ((nK + 1) / 2) := by
  rw [← choose_half_eq_choose_ceil_half]
  exact choose_le_choose_half nK k

/-- The uniform-draw fraction $2^{-n_K} \sum_{k=0}^{m-1} \binom{n_K}{k}$ of binary codewords in
$\{0, 1\}^{n_K}$ that have topologically destructive size $\|J\|_0 < m$. -/
noncomputable def destructiveCodewordProb (nK m : ℕ) : ℝ :=
  (destructiveCodewordCount nK m : ℝ) / (2 : ℝ) ^ nK

theorem destructiveCodewordProb_def (nK m : ℕ) :
    destructiveCodewordProb nK m = (destructiveCodewordCount nK m : ℝ) / (2 : ℝ) ^ nK := by rfl

@[simp] theorem destructiveCodewordProb_zero (nK : ℕ) :
    destructiveCodewordProb nK 0 = 0 := by
  simp [destructiveCodewordProb]

theorem destructiveCodewordProb_nonneg (nK m : ℕ) :
    0 ≤ destructiveCodewordProb nK m := by
  rw [destructiveCodewordProb_def]
  positivity

theorem destructiveCodewordProb_le_one (nK m : ℕ) :
    destructiveCodewordProb nK m ≤ 1 := by
  rw [destructiveCodewordProb_def, div_le_one (by positivity)]
  have hle : destructiveCodewordCount nK m ≤ 2 ^ nK := by
    rw [← destructiveCodewordCount_add_preservingCodewordCount nK m]
    exact Nat.le_add_right _ _
  exact_mod_cast hle

theorem destructiveCodewordProb_eq_one_of_lt (nK m : ℕ) (h : nK < m) :
    destructiveCodewordProb nK m = 1 := by
  rw [destructiveCodewordProb_def, destructiveCodewordCount_eq_two_pow_of_lt h,
    Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

private theorem nat_choose_le_pow : ∀ n k : ℕ, n.choose k ≤ n ^ k
  | 0, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
      rw [Nat.choose_succ_succ]
      have h₁ : n.choose k ≤ (n + 1) ^ k :=
        le_trans (nat_choose_le_pow n k) (Nat.pow_le_pow_left (Nat.le_succ n) k)
      have h₂ : n.choose (k + 1) ≤ (n + 1) ^ k * n := by
        calc n.choose (k + 1) ≤ n ^ (k + 1) := nat_choose_le_pow n (k + 1)
          _ = n ^ k * n := pow_succ n k
          _ ≤ (n + 1) ^ k * n :=
              Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) k)
      have h₃ : (n + 1) ^ k + (n + 1) ^ k * n = (n + 1) ^ (k + 1) := by
        rw [pow_succ, Nat.mul_add, Nat.mul_one, add_comm]
      exact (Nat.add_le_add h₁ h₂).trans_eq h₃

private theorem tendsto_choose_div_two_pow (k : ℕ) :
    Tendsto (fun nK : ℕ ↦ (nK.choose k : ℝ) / (2 : ℝ) ^ nK) atTop (nhds 0) := by
  refine squeeze_zero (fun nK ↦ by positivity) (fun nK ↦ ?_)
    (tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast nat_choose_le_pow nK k

/-- For any fixed input dimension $m$, the uniform-draw fraction of topologically destructive
codewords ($\|J\|_0 < m$) converges to $0$ as the layer width $n_K \to \infty$. -/
theorem tendsto_destructiveCodewordProb_zero (m : ℕ) :
    Tendsto (fun nK : ℕ ↦ destructiveCodewordProb nK m) atTop (nhds 0) := by
  induction m with
  | zero =>
      simp only [destructiveCodewordProb_zero]
      exact tendsto_const_nhds
  | succ m ih =>
      have hstep :
          (fun nK : ℕ ↦ destructiveCodewordProb nK (m + 1)) =
            fun nK : ℕ ↦ destructiveCodewordProb nK m + (nK.choose m : ℝ) / (2 : ℝ) ^ nK := by
        ext nK
        simp [destructiveCodewordProb_def, destructiveCodewordCount_succ, add_div]
      rw [hstep, ← add_zero (0 : ℝ)]
      exact ih.add (tendsto_choose_div_two_pow m)

/-! ### 2. Narrow and Wide Single-Layer Networks -/

namespace ReluNetwork

/-- For a single-layer ReLU network $\Phi^1 = T_1$, the local linear matrix at $x$ is
$Q_{J_1(x)} W_1$. -/
@[simp] theorem localMatrix_ofLayer {m n₁ : ℕ} (L : AffineLayer m n₁) (x : Fin m → ℝ) :
    (ofLayer L).localMatrix x =
      diagCodeword ((ofLayer L).layerCodeword x) * L.weight := by
  rw [ofLayer_def, localMatrix_snoc, localMatrix_nil, Matrix.mul_one]

/-- The local rank of a single-layer ReLU network $\Phi^1 : \mathbb{R}^m \to \mathbb{R}^{n_1}$ at
any point $x \in \mathbb{R}^m$ is bounded above by $\min\{m, n_1\}$. -/
theorem localRank_ofLayer_le_min {m n₁ : ℕ} (L : AffineLayer m n₁) (x : Fin m → ℝ) :
    (ofLayer L).localRank x ≤ min m n₁ :=
  le_min ((ofLayer L).localRank_le_inputDim x) ((ofLayer L).localRank_le_outputDim x)

/-- The local rank of a single-layer ReLU network $\Phi^1$ at $x$ is bounded above by the codeword
size $\|J_1(x)\|_0$. -/
theorem localRank_ofLayer_le_codewordSize {m n₁ : ℕ} (L : AffineLayer m n₁) (x : Fin m → ℝ) :
    (ofLayer L).localRank x ≤ codewordSize ((ofLayer L).layerCodeword x) := by
  rw [ofLayer_def]
  exact (nil m).localRank_snoc_le_codewordSize L x

/-- The local rank of a single-layer ReLU network $\Phi^1$ at $x$ is bounded above by the rank of
its weight matrix $W_1$. -/
theorem localRank_ofLayer_le_weight_rank {m n₁ : ℕ} (L : AffineLayer m n₁) (x : Fin m → ℝ) :
    (ofLayer L).localRank x ≤ L.weight.rank := by
  rw [localRank_def, localMatrix_ofLayer]
  exact Matrix.rank_mul_le_right _ _

/-- In a narrow single-layer network with $n_1 < m$, every input $x \in \mathbb{R}^m$ has local
rank strictly smaller than the input dimension $m$. -/
theorem localRank_ofLayer_lt_of_lt {m n₁ : ℕ} (L : AffineLayer m n₁) (h : n₁ < m)
    (x : Fin m → ℝ) : (ofLayer L).localRank x < m :=
  lt_of_le_of_lt ((ofLayer L).localRank_le_outputDim x) h

/-- In a narrow single-layer network with $n_1 < m$, the full-rank region $\Omega_m^1$ is empty. -/
theorem rankRegion_ofLayer_full_eq_empty_of_lt {m n₁ : ℕ} (L : AffineLayer m n₁)
    (M : Set (Fin m → ℝ)) (h : n₁ < m) :
    (ofLayer L).rankRegion M m = ∅ := by
  ext x
  simp only [mem_rankRegion_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hrank
  exact ne_of_lt (localRank_ofLayer_lt_of_lt L h x) hrank

/-- In a narrow single-layer network with $n_1 < m$, the union of the topologically destructive
low-rank regions $\bigcup_{n=0}^{m-1} \Omega_n^1$ covers the entire manifold $\mathcal{M}$. -/
theorem biUnion_lowRankRegion_eq_of_narrow {m n₁ : ℕ} (L : AffineLayer m n₁)
    (M : Set (Fin m → ℝ)) (h : n₁ < m) :
    (⋃ n ∈ Finset.range m, (ofLayer L).rankRegion M n) = M := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, mem_rankRegion_iff]
  exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx,
    fun hx ↦ ⟨(ofLayer L).localRank x, localRank_ofLayer_lt_of_lt L h x, hx, rfl⟩⟩

/-- When $n_1 \le m$ and $m > 0$, any single-layer ReLU network $\Phi^1 : \mathbb{R}^m \to
\mathbb{R}^{n_1}$ admits a nonempty open subset $U \subseteq \mathbb{R}^m$ contained in the
topologically destructive low-rank union $\bigcup_{n=0}^{m-1} \Omega_n^1$. -/
theorem exists_nonempty_isOpen_localRank_ofLayer_lt_of_le {m n₁ : ℕ} (L : AffineLayer m n₁)
    (hm : 0 < m) (hle : n₁ ≤ m) :
    ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U.Nonempty ∧
      U ⊆ ⋃ n ∈ Finset.range m, (ofLayer L).rankRegion Set.univ n := by
  by_cases hn₁ : n₁ = 0
  · refine ⟨Set.univ, isOpen_univ, Set.univ_nonempty, ?_⟩
    intro x _
    have hlt : (ofLayer L).localRank x < m := localRank_ofLayer_lt_of_lt L (by omega) x
    exact Set.mem_iUnion₂.mpr ⟨(ofLayer L).localRank x, Finset.mem_range.mpr hlt,
      (mem_rankRegion_iff _ _ _ _).mpr ⟨trivial, rfl⟩⟩
  · have hn₁_pos : 0 < n₁ := Nat.pos_of_ne_zero hn₁
    let i₀ : Fin n₁ := ⟨0, hn₁_pos⟩
    by_cases hrow : ∃ j : Fin m, L.weight i₀ j ≠ 0
    · rcases hrow with ⟨j₀, hj₀⟩
      refine ⟨{x : Fin m → ℝ | L.eval x i₀ < 0}, ?_, ?_, ?_⟩
      · exact isOpen_lt ((continuous_apply i₀).comp L.continuous_eval) continuous_const
      · let x₀ : Fin m → ℝ := Pi.single j₀ (-(L.bias i₀ + 1) / L.weight i₀ j₀)
        refine ⟨x₀, ?_⟩
        have hmulVec : L.weight.mulVec x₀ i₀ = -(L.bias i₀ + 1) := by
          rw [Matrix.mulVec, dotProduct]
          simp [x₀, Pi.single_apply, mul_div_cancel₀ _ hj₀]
        change L.eval x₀ i₀ < 0
        rw [AffineLayer.eval_apply, hmulVec]
        linarith
      · intro x hx
        have hxlt : L.eval x i₀ < 0 := hx
        have hbit : (ofLayer L).layerCodeword x i₀ = false := by
          rw [ofLayer_def, layerCodeword_snoc_eq_affineEval, eval_nil,
            activationCodeword_apply, activationBit_eq_false_iff]
          exact le_of_lt hxlt
        have hsub :
            Finset.univ.filter (fun i : Fin n₁ ↦ (ofLayer L).layerCodeword x i = true) ⊆
              Finset.univ.erase i₀ := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
          intro hieq
          subst hieq
          rw [hbit] at hi
          exact Bool.false_ne_true hi
        have hsize : codewordSize ((ofLayer L).layerCodeword x) ≤ n₁ - 1 := by
          rw [codewordSize_def]
          exact (Finset.card_le_card hsub).trans_eq
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin])
        have hlt : (ofLayer L).localRank x < m := by
          have h1 := localRank_ofLayer_le_codewordSize L x
          omega
        exact Set.mem_iUnion₂.mpr ⟨(ofLayer L).localRank x, Finset.mem_range.mpr hlt,
          (mem_rankRegion_iff _ _ _ _).mpr ⟨trivial, rfl⟩⟩
    · have hzero : ∀ j : Fin m, L.weight i₀ j = 0 := by
        intro j
        by_contra hj
        exact hrow ⟨j, hj⟩
      refine ⟨Set.univ, isOpen_univ, Set.univ_nonempty, ?_⟩
      let J : Fin n₁ → Bool := fun i ↦ decide (i ≠ i₀)
      have hmul : diagCodeword J * L.weight = L.weight := by
        ext i j
        rw [diagCodeword_def, Matrix.diagonal_mul]
        by_cases hi : i = i₀
        · subst hi; simp [J, hzero j]
        · simp [J, hi]
      have hsub :
          Finset.univ.filter (fun i : Fin n₁ ↦ J i = true) ⊆ Finset.univ.erase i₀ := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, decide_eq_true_eq] at hi
        exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hcard : codewordSize J ≤ n₁ - 1 := by
        rw [codewordSize_def]
        exact (Finset.card_le_card hsub).trans_eq
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin])
      have hrankW : L.weight.rank ≤ n₁ - 1 := by
        calc L.weight.rank
            = (diagCodeword J * L.weight).rank := by rw [hmul]
          _ ≤ (diagCodeword J).rank := Matrix.rank_mul_le_left _ _
          _ = codewordSize J := rank_diagCodeword J
          _ ≤ n₁ - 1 := hcard
      intro x _
      have hlt : (ofLayer L).localRank x < m := by
        have h1 := localRank_ofLayer_le_weight_rank L x
        omega
      exact Set.mem_iUnion₂.mpr ⟨(ofLayer L).localRank x, Finset.mem_range.mpr hlt,
        (mem_rankRegion_iff _ _ _ _).mpr ⟨trivial, rfl⟩⟩

/-- When $n_1 \le m$ and $m > 0$, any single-layer ReLU network $\Phi^1 : \mathbb{R}^m \to
\mathbb{R}^{n_1}$ has at least one input $x \in \mathbb{R}^m$ of local rank strictly smaller
than $m$. -/
theorem exists_localRank_ofLayer_lt_of_le {m n₁ : ℕ} (L : AffineLayer m n₁)
    (hm : 0 < m) (hle : n₁ ≤ m) :
    ∃ x : Fin m → ℝ, (ofLayer L).localRank x < m := by
  rcases exists_nonempty_isOpen_localRank_ofLayer_lt_of_le L hm hle with ⟨U, _, ⟨x, hxU⟩, hsub⟩
  rcases Set.mem_iUnion₂.mp (hsub hxU) with ⟨n, hn, hmem⟩
  rw [mem_rankRegion_iff] at hmem
  exact ⟨x, hmem.2 ▸ Finset.mem_range.mp hn⟩

end ReluNetwork

/-! ### 3. Topology-Destroying Wide Networks: Non-Positive Weights and Rank Selection Matrix -/

/-- Multiplying a matrix with non-positive entries by a non-negative vector produces a non-positive
vector. -/
theorem mulVec_nonpos_of_nonpos_of_nonneg {nIn nOut : ℕ} {W : Matrix (Fin nOut) (Fin nIn) ℝ}
    (hW : ∀ i j, W i j ≤ 0) {x : Fin nIn → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin nOut) :
    W.mulVec x i ≤ 0 := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hW i j) (hx j)

/-- A ReLU layer with non-positive weights $W_{i,j} \le 0$ and non-positive bias $b_i \le 0$ has
non-positive pre-activations on every non-negative input $x \in [0, \infty)^m$. -/
theorem preActivation_nonpos_of_nonpos_weight {m n₁ : ℕ} (L : AffineLayer m n₁)
    (hW : ∀ i j, L.weight i j ≤ 0) (hb : ∀ i, L.bias i ≤ 0)
    {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n₁) :
    L.eval x i ≤ 0 := by
  rw [AffineLayer.eval_apply]
  exact add_nonpos (mulVec_nonpos_of_nonpos_of_nonneg hW hx i) (hb i)

/-- A ReLU layer with non-positive weights $W_{i,j} \le 0$ and zero bias $b = 0$ evaluates to $0$ on
every non-negative input $x \in [0, \infty)^m$. -/
theorem eval_eq_zero_of_nonpos_weight {m n₁ : ℕ} (L : AffineLayer m n₁)
    (hW : ∀ i j, L.weight i j ≤ 0) (hb : L.bias = 0)
    {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) :
    reluLayerEval L x = 0 := by
  ext i
  rw [reluLayerEval_apply, Pi.zero_apply, relu_eq_zero_iff, ← AffineLayer.eval_apply]
  exact preActivation_nonpos_of_nonpos_weight L hW (fun i' ↦ by simp [hb]) hx i

/-- For a single-layer network with non-positive weights $W_{i,j} \le 0$ and zero bias $b = 0$,
every non-negative input $x \in [0, \infty)^m$ has the all-false activation codeword. -/
theorem layerCodeword_eq_false_of_nonpos_weight {m n₁ : ℕ} (L : AffineLayer m n₁)
    (hW : ∀ i j, L.weight i j ≤ 0) (hb : L.bias = 0)
    {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) :
    (ReluNetwork.ofLayer L).layerCodeword x = fun _ ↦ false := by
  ext i
  rw [ReluNetwork.layerCodeword_def, ReluNetwork.eval_ofLayer,
    eval_eq_zero_of_nonpos_weight L hW hb hx, activationCodeword_apply, Pi.zero_apply,
    activationBit_eq_false_iff]

/-- For a single-layer network with non-positive weights $W_{i,j} \le 0$ and zero bias $b = 0$,
every non-negative input $x \in [0, \infty)^m$ has codeword size $0$. -/
theorem codewordSize_eq_zero_of_nonpos_weight {m n₁ : ℕ} (L : AffineLayer m n₁)
    (hW : ∀ i j, L.weight i j ≤ 0) (hb : L.bias = 0)
    {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) :
    codewordSize ((ReluNetwork.ofLayer L).layerCodeword x) = 0 := by
  rw [layerCodeword_eq_false_of_nonpos_weight L hW hb hx, codewordSize_false]

/-- For a single-layer network with non-positive weights $W_{i,j} \le 0$ and zero bias $b = 0$,
every non-negative input $x \in [0, \infty)^m$ has local rank $0$. -/
theorem localRank_eq_zero_of_nonpos_weight {m n₁ : ℕ} (L : AffineLayer m n₁)
    (hW : ∀ i j, L.weight i j ≤ 0) (hb : L.bias = 0)
    {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) :
    (ReluNetwork.ofLayer L).localRank x = 0 := by
  have hle := ReluNetwork.localRank_ofLayer_le_codewordSize L x
  rw [codewordSize_eq_zero_of_nonpos_weight L hW hb hx] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- In a single-layer network with non-positive weights $W_{i,j} \le 0$ and zero bias $b = 0$, every
strictly positive input $x \in \mathcal{M} \cap (0, \infty)^m$ lies in the rank-$0$ region
$\Omega_0^1$. -/
theorem positiveOrthant_subset_rankRegion_zero_of_nonpos_weight {m n₁ : ℕ} (L : AffineLayer m n₁)
    (M : Set (Fin m → ℝ)) (hW : ∀ i j, L.weight i j ≤ 0) (hb : L.bias = 0) :
    {x ∈ M | ∀ j, 0 < x j} ⊆ (ReluNetwork.ofLayer L).rankRegion M 0 := by
  rintro x ⟨hxM, hxpos⟩
  exact (ReluNetwork.mem_rankRegion_iff _ _ _ _).mpr
    ⟨hxM, localRank_eq_zero_of_nonpos_weight L hW hb (fun j ↦ le_of_lt (hxpos j))⟩

/-- Diagonal entries of the rank selection matrix $R(k, n)$: $+1$ on the first $k$ indices
($i < k$) and $-1$ on the remaining indices ($i \ge k$). -/
def rankSelectionDiag (k n : ℕ) (i : Fin n) : ℝ :=
  if i.1 < k then 1 else -1

theorem rankSelectionDiag_def (k n : ℕ) (i : Fin n) :
    rankSelectionDiag k n i = if i.1 < k then 1 else -1 := by rfl

@[simp] theorem rankSelectionDiag_of_lt {k n : ℕ} {i : Fin n} (h : i.1 < k) :
    rankSelectionDiag k n i = 1 := by
  rw [rankSelectionDiag_def]; split_ifs; rfl

@[simp] theorem rankSelectionDiag_of_ge {k n : ℕ} {i : Fin n} (h : k ≤ i.1) :
    rankSelectionDiag k n i = -1 := by
  rw [rankSelectionDiag_def]; split_ifs with hlt
  · exact False.elim (not_lt_of_ge h hlt)
  · rfl

@[simp] theorem rankSelectionDiag_mul_self (k n : ℕ) (i : Fin n) :
    rankSelectionDiag k n i * rankSelectionDiag k n i = 1 := by
  rw [rankSelectionDiag_def]; split_ifs <;> ring

theorem rankSelectionDiag_zero (n : ℕ) (i : Fin n) :
    rankSelectionDiag 0 n i = -1 := by
  simp [rankSelectionDiag]

theorem rankSelectionDiag_self (n : ℕ) (i : Fin n) :
    rankSelectionDiag n n i = 1 :=
  rankSelectionDiag_of_lt i.2

/-- The $n \times n$ diagonal rank selection matrix $R(k, n)$ with $+1$ on the first $k$ diagonal
entries and $-1$ on the remaining diagonal entries. -/
def rankSelectionMatrix (k n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (rankSelectionDiag k n)

theorem rankSelectionMatrix_def (k n : ℕ) :
    rankSelectionMatrix k n = Matrix.diagonal (rankSelectionDiag k n) := by rfl

@[simp] theorem rankSelectionMatrix_apply_self (k n : ℕ) (i : Fin n) :
    rankSelectionMatrix k n i i = if i.1 < k then 1 else -1 := by
  rw [rankSelectionMatrix_def, Matrix.diagonal_apply_eq, rankSelectionDiag_def]

theorem rankSelectionMatrix_apply_ne (k n : ℕ) {i j : Fin n} (h : i ≠ j) :
    rankSelectionMatrix k n i j = 0 := by
  rw [rankSelectionMatrix_def, Matrix.diagonal_apply_ne _ h]

@[simp] theorem rankSelectionMatrix_transpose (k n : ℕ) :
    (rankSelectionMatrix k n)ᵀ = rankSelectionMatrix k n := by
  rw [rankSelectionMatrix_def, Matrix.diagonal_transpose]

/-- The rank selection matrix $R(k, n)$ is an involution: $R(k, n)^2 = I_n$. -/
@[simp] theorem rankSelectionMatrix_mul_self (k n : ℕ) :
    rankSelectionMatrix k n * rankSelectionMatrix k n = 1 := by
  rw [rankSelectionMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact rankSelectionDiag_mul_self k n i

@[simp] theorem rankSelectionMatrix_zero (n : ℕ) :
    rankSelectionMatrix 0 n = -1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [rankSelectionMatrix]
  · simp [rankSelectionMatrix_apply_ne 0 n h, Matrix.one_apply_ne h]

@[simp] theorem rankSelectionMatrix_self (n : ℕ) :
    rankSelectionMatrix n n = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [rankSelectionMatrix, i.2]
  · simp [rankSelectionMatrix_apply_ne n n h, Matrix.one_apply_ne h]

@[simp] theorem rankSelectionMatrix_mulVec (k n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (rankSelectionMatrix k n).mulVec v i = rankSelectionDiag k n i * v i := by
  rw [rankSelectionMatrix_def, Matrix.mulVec_diagonal]

/-- The rank selection matrix $R(k, n)$ has full rank $n$. -/
@[simp] theorem rank_rankSelectionMatrix (k n : ℕ) :
    (rankSelectionMatrix k n).rank = n := by
  apply le_antisymm (Matrix.rank_le_width _)
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).rank ≤ (rankSelectionMatrix k n).rank := by
    rw [← rankSelectionMatrix_mul_self k n]
    exact Matrix.rank_mul_le_left _ _
  simpa using h1

/-! ### 4. Row-Sign Construction (Modified Dale's Principle) and Minimum-Rank Bound -/

/-- The single-layer ReLU network with row-sign-selected weights $R(k, n_1) W$ and zero bias,
corresponding to a modified Dale's principle in which all incoming weights to a neuron share the
same sign. -/
def rowSelectedLayer {m n₁ : ℕ} (k : ℕ) (W : Matrix (Fin n₁) (Fin m) ℝ) : AffineLayer m n₁ where
  weight := rankSelectionMatrix k n₁ * W
  bias := 0

theorem rowSelectedLayer_def {m n₁ : ℕ} (k : ℕ) (W : Matrix (Fin n₁) (Fin m) ℝ) :
    rowSelectedLayer k W = ⟨rankSelectionMatrix k n₁ * W, 0⟩ := by rfl

@[simp] theorem rowSelectedLayer_weight {m n₁ : ℕ} (k : ℕ) (W : Matrix (Fin n₁) (Fin m) ℝ) :
    (rowSelectedLayer k W).weight = rankSelectionMatrix k n₁ * W := by rfl

@[simp] theorem rowSelectedLayer_bias {m n₁ : ℕ} (k : ℕ) (W : Matrix (Fin n₁) (Fin m) ℝ) :
    (rowSelectedLayer k W).bias = 0 := by rfl

/-- When $m > 0$, a matrix $W$ with strictly positive entries applied to a strictly positive input
$x \in (0, \infty)^m$ has strictly positive coordinates $(W x)_i > 0$. -/
theorem mulVec_pos_of_pos {m n₁ : ℕ} (hm : 0 < m) {W : Matrix (Fin n₁) (Fin m) ℝ}
    (hW : ∀ i j, 0 < W i j) {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) (i : Fin n₁) :
    0 < W.mulVec x i := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hW i j) (hx j)) Finset.univ_nonempty

/-- When $m > 0$, a matrix $W$ with strictly negative entries applied to a strictly positive input
$x \in (0, \infty)^m$ has strictly negative coordinates $(W x)_i < 0$. -/
theorem mulVec_neg_of_neg_of_pos {m n₁ : ℕ} (hm : 0 < m) {W : Matrix (Fin n₁) (Fin m) ℝ}
    (hW : ∀ i j, W i j < 0) {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) (i : Fin n₁) :
    W.mulVec x i < 0 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_neg (fun j _ ↦ mul_neg_of_neg_of_pos (hW i j) (hx j)) Finset.univ_nonempty

theorem preActivation_rowSelectedLayer {m n₁ : ℕ} (k : ℕ)
    (W : Matrix (Fin n₁) (Fin m) ℝ) (x : Fin m → ℝ) (i : Fin n₁) :
    (rowSelectedLayer k W).eval x i = rankSelectionDiag k n₁ i * W.mulVec x i := by
  rw [AffineLayer.eval_apply, rowSelectedLayer_weight, rowSelectedLayer_bias,
    Pi.zero_apply, add_zero, ← Matrix.mulVec_mulVec, rankSelectionMatrix_mulVec]

theorem preActivation_rowSelectedLayer_neg {m n₁ : ℕ} (k : ℕ)
    (W : Matrix (Fin n₁) (Fin m) ℝ) (x : Fin m → ℝ) (i : Fin n₁) :
    (rowSelectedLayer k W).eval (-x) i = -(rankSelectionDiag k n₁ i * W.mulVec x i) := by
  rw [preActivation_rowSelectedLayer, Matrix.mulVec_neg, Pi.neg_apply, mul_neg]

/-- The codeword selecting the first $k \le n_1$ neurons of $\mathrm{Fin}\, n_1$ has codeword size
$k$. -/
@[simp] theorem codewordSize_decide_lt {n₁ k : ℕ} (hk : k ≤ n₁) :
    codewordSize (fun i : Fin n₁ ↦ decide (i.1 < k)) = k := by
  rw [codewordSize_def]
  have hmap :
      Finset.map Fin.valEmbedding
        (Finset.univ.filter (fun i : Fin n₁ ↦ decide (i.1 < k) = true)) =
      Finset.range k := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_iff, Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hval⟩ ↦ hval ▸ hi, fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hk⟩, ha, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]

/-- The codeword selecting the last $n_1 - k$ neurons of $\mathrm{Fin}\, n_1$ ($i \ge k$) has
codeword size $n_1 - k$. -/
theorem codewordSize_decide_not_lt {n₁ k : ℕ} (hk : k ≤ n₁) :
    codewordSize (fun i : Fin n₁ ↦ decide (¬ i.1 < k)) = n₁ - k := by
  have hsum :
      codewordSize (fun i : Fin n₁ ↦ decide (i.1 < k)) +
        codewordSize (fun i : Fin n₁ ↦ decide (¬ i.1 < k)) = n₁ := by
    simp only [codewordSize_def, decide_eq_true_iff]
    rw [card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  rw [codewordSize_decide_lt hk] at hsum
  omega

/-- For strictly positive weights $W > 0$ and a strictly positive input $x \in (0, \infty)^m$, the
row-selected layer $R(k, n_1) W$ activates precisely the first $k$ neurons ($i < k$). -/
theorem layerCodeword_rowSelectedLayer_pos {m n₁ : ℕ} (hm : 0 < m) (k : ℕ)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    (ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword x =
      fun i : Fin n₁ ↦ decide (i.1 < k) := by
  ext i
  rw [ReluNetwork.ofLayer_def, ReluNetwork.layerCodeword_snoc_eq_affineEval,
    ReluNetwork.eval_nil, activationCodeword_apply, preActivation_rowSelectedLayer]
  have hpos : 0 < W.mulVec x i := mulVec_pos_of_pos hm hW hx i
  by_cases hi : i.1 < k
  · simp [hi, hpos]
  · have hge : k ≤ i.1 := le_of_not_gt hi
    rw [rankSelectionDiag_of_ge hge, neg_one_mul, decide_eq_false hi,
      activationBit_eq_false_iff]
    exact neg_nonpos.mpr (le_of_lt hpos)

/-- For strictly positive weights $W > 0$, a strictly positive input $x \in (0, \infty)^m$, and
$k \le n_1$, the row-selected layer $R(k, n_1) W$ has exactly $k$ active neurons at $x$. -/
theorem codewordSize_rowSelectedLayer_pos {m n₁ : ℕ} (hm : 0 < m) {k : ℕ} (hk : k ≤ n₁)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    codewordSize ((ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword x) = k := by
  rw [layerCodeword_rowSelectedLayer_pos hm k hW hx, codewordSize_decide_lt hk]

/-- For strictly positive weights $W > 0$ and a strictly positive input $x \in (0, \infty)^m$, the
sign-flipped input $-x \in (-\infty, 0)^m$ activates precisely the remaining $n_1 - k$ neurons
($i \ge k$). -/
theorem layerCodeword_rowSelectedLayer_neg {m n₁ : ℕ} (hm : 0 < m) (k : ℕ)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    (ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword (-x) =
      fun i : Fin n₁ ↦ decide (¬ i.1 < k) := by
  ext i
  rw [ReluNetwork.ofLayer_def, ReluNetwork.layerCodeword_snoc_eq_affineEval,
    ReluNetwork.eval_nil, activationCodeword_apply, preActivation_rowSelectedLayer_neg]
  have hpos : 0 < W.mulVec x i := mulVec_pos_of_pos hm hW hx i
  by_cases hi : i.1 < k
  · simp [hi, le_of_lt hpos]
  · have hge : k ≤ i.1 := le_of_not_gt hi
    rw [rankSelectionDiag_of_ge hge, neg_one_mul, neg_neg, decide_eq_true hi,
      activationBit_eq_true_iff]
    exact hpos

/-- For strictly positive weights $W > 0$, a strictly positive input $x \in (0, \infty)^m$, and
$k \le n_1$, the row-selected layer $R(k, n_1) W$ has exactly $n_1 - k$ active neurons at $-x$. -/
theorem codewordSize_rowSelectedLayer_neg {m n₁ : ℕ} (hm : 0 < m) {k : ℕ} (hk : k ≤ n₁)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    codewordSize ((ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword (-x)) = n₁ - k := by
  rw [layerCodeword_rowSelectedLayer_neg hm k hW hx, codewordSize_decide_not_lt hk]

/-- Upper bound $\mathrm{rank}(\Phi^1(x)) \le \min\{k, m\}$ at a strictly positive input $x$ for the
row-selected network $R(k, n_1) W$ with $W > 0$. -/
theorem localRank_rowSelectedLayer_pos_le {m n₁ : ℕ} (hm : 0 < m) {k : ℕ} (hk : k ≤ n₁)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    (ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank x ≤ min k m := by
  refine le_min ?_ ((ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank_le_inputDim x)
  calc (ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank x
      ≤ codewordSize ((ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword x) :=
        ReluNetwork.localRank_ofLayer_le_codewordSize _ x
    _ = k := codewordSize_rowSelectedLayer_pos hm hk hW hx

/-- Upper bound $\mathrm{rank}(\Phi^1(-x)) \le \min\{n_1 - k, m\}$ at the sign-flipped input $-x$
for the row-selected network $R(k, n_1) W$ with $W > 0$. -/
theorem localRank_rowSelectedLayer_neg_le {m n₁ : ℕ} (hm : 0 < m) {k : ℕ} (hk : k ≤ n₁)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    (ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank (-x) ≤ min (n₁ - k) m := by
  refine le_min ?_ ((ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank_le_inputDim (-x))
  calc (ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank (-x)
      ≤ codewordSize ((ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword (-x)) :=
        ReluNetwork.localRank_ofLayer_le_codewordSize _ (-x)
    _ = n₁ - k := codewordSize_rowSelectedLayer_neg hm hk hW hx

/-- For a row-selected network $R(k, n_1) W$ with strictly positive weights $W > 0$, the minimum
local rank across a strictly positive input $x \in (0, \infty)^m$ and its sign flip $-x$ is bounded
above by $\min\{k, n_1 - k, m\}$. -/
theorem min_localRank_rowSelectedLayer_le {m n₁ : ℕ} (hm : 0 < m) {k : ℕ} (hk : k ≤ n₁)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    min ((ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank x)
      ((ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank (-x)) ≤
      min k (min (n₁ - k) m) := by
  have h₁ := localRank_rowSelectedLayer_pos_le hm hk hW hx
  have h₂ := localRank_rowSelectedLayer_neg_le hm hk hW hx
  omega

/-- For strictly negative weights $W < 0$ and a strictly positive input $x \in (0, \infty)^m$, the
row-selected layer $R(k, n_1) W$ activates the last $n_1 - k$ neurons ($i \ge k$). -/
theorem layerCodeword_rowSelectedLayer_pos_of_neg_weight {m n₁ : ℕ} (hm : 0 < m) (k : ℕ)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, W i j < 0)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    (ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword x =
      fun i : Fin n₁ ↦ decide (¬ i.1 < k) := by
  ext i
  rw [ReluNetwork.ofLayer_def, ReluNetwork.layerCodeword_snoc_eq_affineEval,
    ReluNetwork.eval_nil, activationCodeword_apply, preActivation_rowSelectedLayer]
  have hneg : W.mulVec x i < 0 := mulVec_neg_of_neg_of_pos hm hW hx i
  by_cases hi : i.1 < k
  · simp [hi, le_of_lt hneg]
  · have hge : k ≤ i.1 := le_of_not_gt hi
    rw [rankSelectionDiag_of_ge hge, neg_one_mul, decide_eq_true hi,
      activationBit_eq_true_iff]
    exact neg_pos.mpr hneg

/-- For strictly negative weights $W < 0$, a strictly positive input $x \in (0, \infty)^m$, and
$k \le n_1$, the row-selected layer $R(k, n_1) W$ has $n_1 - k$ active neurons at $x$. -/
theorem codewordSize_rowSelectedLayer_pos_of_neg_weight {m n₁ : ℕ} (hm : 0 < m) {k : ℕ}
    (hk : k ≤ n₁) {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, W i j < 0)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    codewordSize ((ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword x) = n₁ - k := by
  rw [layerCodeword_rowSelectedLayer_pos_of_neg_weight hm k hW hx, codewordSize_decide_not_lt hk]

/-- For strictly negative weights $W < 0$ and a strictly positive input $x \in (0, \infty)^m$, the
sign-flipped input $-x$ activates the first $k$ neurons ($i < k$). -/
theorem layerCodeword_rowSelectedLayer_neg_of_neg_weight {m n₁ : ℕ} (hm : 0 < m) (k : ℕ)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, W i j < 0)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    (ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword (-x) =
      fun i : Fin n₁ ↦ decide (i.1 < k) := by
  ext i
  rw [ReluNetwork.ofLayer_def, ReluNetwork.layerCodeword_snoc_eq_affineEval,
    ReluNetwork.eval_nil, activationCodeword_apply, preActivation_rowSelectedLayer_neg]
  have hneg : W.mulVec x i < 0 := mulVec_neg_of_neg_of_pos hm hW hx i
  by_cases hi : i.1 < k
  · simp [hi, hneg]
  · have hge : k ≤ i.1 := le_of_not_gt hi
    rw [rankSelectionDiag_of_ge hge, neg_one_mul, neg_neg, decide_eq_false hi,
      activationBit_eq_false_iff]
    exact le_of_lt hneg

/-- For strictly negative weights $W < 0$, a strictly positive input $x \in (0, \infty)^m$, and
$k \le n_1$, the row-selected layer $R(k, n_1) W$ has $k$ active neurons at $-x$. -/
theorem codewordSize_rowSelectedLayer_neg_of_neg_weight {m n₁ : ℕ} (hm : 0 < m) {k : ℕ}
    (hk : k ≤ n₁) {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, W i j < 0)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    codewordSize ((ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword (-x)) = k := by
  rw [layerCodeword_rowSelectedLayer_neg_of_neg_weight hm k hW hx, codewordSize_decide_lt hk]

/-- For a row-selected network $R(k, n_1) W$ with strictly negative weights $W < 0$, the minimum
local rank across a strictly positive input $x \in (0, \infty)^m$ and its sign flip $-x$ is also
bounded above by $\min\{k, n_1 - k, m\}$. -/
theorem min_localRank_rowSelectedLayer_le_of_neg_weight {m n₁ : ℕ} (hm : 0 < m) {k : ℕ}
    (hk : k ≤ n₁) {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, W i j < 0)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    min ((ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank x)
      ((ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank (-x)) ≤
      min k (min (n₁ - k) m) := by
  have h₁ : (ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank x ≤ n₁ - k := by
    calc (ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank x
        ≤ codewordSize ((ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword x) :=
          ReluNetwork.localRank_ofLayer_le_codewordSize _ x
      _ = n₁ - k := codewordSize_rowSelectedLayer_pos_of_neg_weight hm hk hW hx
  have h₂ : (ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank (-x) ≤ k := by
    calc (ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank (-x)
        ≤ codewordSize ((ReluNetwork.ofLayer (rowSelectedLayer k W)).layerCodeword (-x)) :=
          ReluNetwork.localRank_ofLayer_le_codewordSize _ (-x)
      _ = k := codewordSize_rowSelectedLayer_neg_of_neg_weight hm hk hW hx
  have h₃ := (ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank_le_inputDim x
  have h₄ := (ReluNetwork.ofLayer (rowSelectedLayer k W)).localRank_le_inputDim (-x)
  omega

/-! ### 5. Multi-Layer Inhibition Rank Collapse -/

/-- Because any ReLU layer $L_1$ maps into the non-negative orthant $[0, \infty)^{n_1}$, appending a
subsequent inhibitory ReLU layer $L_2$ with non-positive weights $W_2 \le 0$ and non-positive bias
$b_2 \le 0$ collapses both the network evaluation and the local rank to $0$ at every point
$x \in \mathbb{R}^m$. -/
theorem eval_snoc_eq_zero_and_localRank_eq_zero_of_nonpos_layer {m nPrev n₁ n₂ : ℕ}
    (net : ReluNetwork m nPrev) (L₁ : AffineLayer nPrev n₁) (L₂ : AffineLayer n₁ n₂)
    (hW : ∀ i j, L₂.weight i j ≤ 0) (hb : ∀ i, L₂.bias i ≤ 0) (x : Fin m → ℝ) :
    ((net.snoc L₁).snoc L₂).eval x = 0 ∧ ((net.snoc L₁).snoc L₂).localRank x = 0 := by
  have hnonneg : ∀ j : Fin n₁, 0 ≤ (net.snoc L₁).eval x j := net.eval_nonneg_of_snoc L₁ x
  have hpre : ∀ i : Fin n₂, L₂.eval ((net.snoc L₁).eval x) i ≤ 0 :=
    preActivation_nonpos_of_nonpos_weight L₂ hW hb hnonneg
  have heval : ((net.snoc L₁).snoc L₂).eval x = 0 := by
    ext i
    rw [ReluNetwork.eval_snoc, reluLayerEval_apply, Pi.zero_apply, relu_eq_zero_iff,
      ← AffineLayer.eval_apply]
    exact hpre i
  have hcode : ((net.snoc L₁).snoc L₂).layerCodeword x = fun _ ↦ false := by
    ext i
    rw [ReluNetwork.layerCodeword_def, heval, activationCodeword_apply, Pi.zero_apply,
      activationBit_eq_false_iff]
  have hrank : ((net.snoc L₁).snoc L₂).localRank x = 0 := by
    have hle := (net.snoc L₁).localRank_snoc_le_codewordSize L₂ x
    rw [hcode, codewordSize_false] at hle
    exact Nat.eq_zero_of_le_zero hle
  exact ⟨heval, hrank⟩

/-- Under a subsequent inhibitory layer $L_2$ with $W_2 \le 0$ and $b_2 \le 0$, the rank-$0$ region
$\Omega_0^K$ of the multi-layer network covers the entire manifold $\mathcal{M}$. -/
theorem rankRegion_zero_snoc_eq_of_nonpos_layer {m nPrev n₁ n₂ : ℕ}
    (net : ReluNetwork m nPrev) (L₁ : AffineLayer nPrev n₁) (L₂ : AffineLayer n₁ n₂)
    (M : Set (Fin m → ℝ)) (hW : ∀ i j, L₂.weight i j ≤ 0) (hb : ∀ i, L₂.bias i ≤ 0) :
    ((net.snoc L₁).snoc L₂).rankRegion M 0 = M := by
  ext x
  simp only [ReluNetwork.mem_rankRegion_iff, and_iff_left_iff_imp]
  intro _
  exact (eval_snoc_eq_zero_and_localRank_eq_zero_of_nonpos_layer net L₁ L₂ hW hb x).2

/-! ### 6. Column-Sign Construction (Dale's Principle) Across Excitatory, Inhibitory, and Balanced
Regimes -/

/-- A single-layer ReLU network following Dale's principle, with column-sign-selected weight matrix
$W R(k, m)$ and zero bias: the first $k$ input columns are excitatory ($+1$) and the remaining
$m - k$ input columns are inhibitory ($-1$). -/
def daleLayer {m n₁ : ℕ} (k : ℕ) (W : Matrix (Fin n₁) (Fin m) ℝ) : AffineLayer m n₁ where
  weight := W * rankSelectionMatrix k m
  bias := 0

theorem daleLayer_def {m n₁ : ℕ} (k : ℕ) (W : Matrix (Fin n₁) (Fin m) ℝ) :
    daleLayer k W = ⟨W * rankSelectionMatrix k m, 0⟩ := by rfl

@[simp] theorem daleLayer_weight {m n₁ : ℕ} (k : ℕ) (W : Matrix (Fin n₁) (Fin m) ℝ) :
    (daleLayer k W).weight = W * rankSelectionMatrix k m := by rfl

@[simp] theorem daleLayer_bias {m n₁ : ℕ} (k : ℕ) (W : Matrix (Fin n₁) (Fin m) ℝ) :
    (daleLayer k W).bias = 0 := by rfl

/-- Right-multiplying $W$ by the invertible rank selection matrix $R(k, m)$ preserves the matrix
rank: $\mathrm{rank}(W R(k, m)) = \mathrm{rank}(W)$. -/
theorem rank_daleLayer_weight {m n₁ : ℕ} (k : ℕ) (W : Matrix (Fin n₁) (Fin m) ℝ) :
    (daleLayer k W).weight.rank = W.rank := by
  rw [daleLayer_weight]
  apply le_antisymm (Matrix.rank_mul_le_left W (rankSelectionMatrix k m))
  have h : (W * rankSelectionMatrix k m) * rankSelectionMatrix k m = W := by
    rw [Matrix.mul_assoc, rankSelectionMatrix_mul_self, Matrix.mul_one]
  simpa [h] using Matrix.rank_mul_le_left (W * rankSelectionMatrix k m) (rankSelectionMatrix k m)

@[simp] theorem diagCodeword_true (n : ℕ) :
    diagCodeword (fun _ : Fin n ↦ true) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; rw [diagCodeword_apply_self, codewordToReal_apply]; simp
  · simp [diagCodeword_apply_ne _ h, Matrix.one_apply_ne h]

/-- Whenever all $n_1$ neurons of `daleLayer k W` are active at an input $x$, the local rank at $x$
equals $\mathrm{rank}(W)$. -/
theorem localRank_daleLayer_eq_weight_rank_of_all_active {m n₁ : ℕ} (k : ℕ)
    (W : Matrix (Fin n₁) (Fin m) ℝ) {x : Fin m → ℝ}
    (hact : (ReluNetwork.ofLayer (daleLayer k W)).layerCodeword x = fun _ ↦ true) :
    (ReluNetwork.ofLayer (daleLayer k W)).localRank x = W.rank := by
  rw [ReluNetwork.localRank_def, ReluNetwork.localMatrix_ofLayer, hact, diagCodeword_true,
    Matrix.one_mul, rank_daleLayer_weight]

/-- In the purely excitatory regime ($k = m$) with $m > 0$ and strictly positive weights $W > 0$,
every strictly positive input $x \in (0, \infty)^m$ activates all $n_1$ neurons. -/
theorem layerCodeword_daleLayer_full_excitatory {m n₁ : ℕ} (hm : 0 < m)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    (ReluNetwork.ofLayer (daleLayer m W)).layerCodeword x = fun _ ↦ true := by
  ext i
  rw [ReluNetwork.ofLayer_def, ReluNetwork.layerCodeword_snoc_eq_affineEval,
    ReluNetwork.eval_nil, activationCodeword_apply, AffineLayer.eval_apply,
    daleLayer_weight, rankSelectionMatrix_self, Matrix.mul_one, daleLayer_bias, Pi.zero_apply,
    add_zero, activationBit_eq_true_iff]
  exact mulVec_pos_of_pos hm hW hx i

/-- In the purely excitatory regime ($k = m$) with $m > 0$ and strictly positive weights $W > 0$,
every strictly positive input $x \in (0, \infty)^m$ has codeword size $n_1$ and local rank
$\mathrm{rank}(W)$. -/
theorem localRank_daleLayer_full_excitatory {m n₁ : ℕ} (hm : 0 < m)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    codewordSize ((ReluNetwork.ofLayer (daleLayer m W)).layerCodeword x) = n₁ ∧
      (ReluNetwork.ofLayer (daleLayer m W)).localRank x = W.rank := by
  have hact := layerCodeword_daleLayer_full_excitatory hm hW hx
  exact ⟨by rw [hact, codewordSize_true],
    localRank_daleLayer_eq_weight_rank_of_all_active m W hact⟩

/-- In the purely inhibitory regime ($k = 0$) with strictly positive weights $W > 0$, every
strictly positive input $x \in (0, \infty)^m$ activates $0$ neurons and has local rank $0$. -/
theorem localRank_daleLayer_full_inhibitory {m n₁ : ℕ}
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    codewordSize ((ReluNetwork.ofLayer (daleLayer 0 W)).layerCodeword x) = 0 ∧
      (ReluNetwork.ofLayer (daleLayer 0 W)).localRank x = 0 := by
  have hW_nonpos : ∀ i j, (daleLayer 0 W).weight i j ≤ 0 := by
    intro i j
    rw [daleLayer_weight, rankSelectionMatrix_zero, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_apply]
    linarith [hW i j]
  have hx_nonneg : ∀ j, 0 ≤ x j := fun j ↦ le_of_lt (hx j)
  exact ⟨codewordSize_eq_zero_of_nonpos_weight (daleLayer 0 W) hW_nonpos
      (daleLayer_bias 0 W) hx_nonneg,
    localRank_eq_zero_of_nonpos_weight (daleLayer 0 W) hW_nonpos
      (daleLayer_bias 0 W) hx_nonneg⟩

/-- Two-level positive input vector used to probe the balanced Dale's principle layer
`daleLayer k W` by assigning value $a$ on excitatory coordinates ($j < k$) and value $b$ on
inhibitory coordinates ($j \ge k$). -/
def daleTestInput (k m : ℕ) (a b : ℝ) (j : Fin m) : ℝ :=
  if j.1 < k then a else b

theorem daleTestInput_pos {k m : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : Fin m) :
    0 < daleTestInput k m a b j := by
  rw [daleTestInput]; split_ifs <;> assumption

theorem preActivation_daleLayer_daleTestInput {m n₁ : ℕ} (k : ℕ)
    (W : Matrix (Fin n₁) (Fin m) ℝ) (a b : ℝ) (i : Fin n₁) :
    (daleLayer k W).eval (daleTestInput k m a b) i =
      a * (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), W i j) -
        b * (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < k), W i j) := by
  rw [AffineLayer.eval_apply, daleLayer_weight, daleLayer_bias, Pi.zero_apply, add_zero,
    ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  have hpoint :
      ∀ j : Fin m,
        W i j * (rankSelectionMatrix k m).mulVec (daleTestInput k m a b) j =
          (if j.1 < k then a * W i j else 0) + (if ¬ j.1 < k then -(b * W i j) else 0) := by
    intro j
    rw [rankSelectionMatrix_mulVec, rankSelectionDiag_def, daleTestInput]
    by_cases hj : j.1 < k <;> simp [hj] <;> ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sub_eq_add_neg]

/-- In any balanced regime $0 < k < m$ with strictly positive weights $W > 0$, there exists a
strictly positive input $x_{\mathrm{exc}} \in (0, \infty)^m$ at which all $n_1$ neurons of
`daleLayer k W` are active (`codewordSize = n₁`) and the local rank equals $\mathrm{rank}(W)$. -/
theorem exists_pos_input_daleLayer_all_active {m n₁ k : ℕ} (hk_pos : 0 < k) (hkm : k < m)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j) :
    ∃ x : Fin m → ℝ,
      (∀ j, 0 < x j) ∧
        (ReluNetwork.ofLayer (daleLayer k W)).layerCodeword x = (fun _ ↦ true) ∧
        codewordSize ((ReluNetwork.ofLayer (daleLayer k W)).layerCodeword x) = n₁ ∧
        (ReluNetwork.ofLayer (daleLayer k W)).localRank x = W.rank := by
  let j₀ : Fin m := ⟨0, lt_trans hk_pos hkm⟩
  let a : ℝ := 1 + ∑ i : Fin n₁, (∑ j : Fin m, W i j) / W i j₀
  have ha_pos : 0 < a := by
    refine add_pos_of_pos_of_nonneg one_pos ?_
    exact Finset.sum_nonneg fun i _ ↦
      div_nonneg (Finset.sum_nonneg fun j _ ↦ le_of_lt (hW i j)) (le_of_lt (hW i j₀))
  refine ⟨daleTestInput k m a 1, daleTestInput_pos ha_pos one_pos, ?_⟩
  have hact :
      (ReluNetwork.ofLayer (daleLayer k W)).layerCodeword (daleTestInput k m a 1) =
        fun _ ↦ true := by
    ext i
    rw [ReluNetwork.ofLayer_def, ReluNetwork.layerCodeword_snoc_eq_affineEval,
      ReluNetwork.eval_nil, activationCodeword_apply, activationBit_eq_true_iff,
      preActivation_daleLayer_daleTestInput, one_mul, sub_pos]
    have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k) := by
      simp [j₀, hk_pos]
    have hlt_lower :
        W i j₀ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), W i j :=
      Finset.single_le_sum (fun j _ ↦ le_of_lt (hW i j)) hj₀_mem
    have hge_upper :
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < k), W i j) ≤ ∑ j : Fin m, W i j :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ le_of_lt (hW i j)
    have hi_le :
        (∑ j : Fin m, W i j) / W i j₀ ≤ ∑ i' : Fin n₁, (∑ j : Fin m, W i' j) / W i' j₀ :=
      Finset.single_le_sum
        (fun i' _ ↦
          div_nonneg (Finset.sum_nonneg fun j _ ↦ le_of_lt (hW i' j)) (le_of_lt (hW i' j₀)))
        (Finset.mem_univ i)
    have ha_gt : (∑ j : Fin m, W i j) / W i j₀ < a := by
      dsimp [a]; linarith
    have hmul_gt : (∑ j : Fin m, W i j) < a * W i j₀ :=
      (div_lt_iff₀ (hW i j₀)).mp ha_gt
    have hmul_le :
        a * W i j₀ ≤ a * (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), W i j) :=
      mul_le_mul_of_nonneg_left hlt_lower (le_of_lt ha_pos)
    linarith
  exact ⟨hact, by rw [hact, codewordSize_true],
    localRank_daleLayer_eq_weight_rank_of_all_active k W hact⟩

/-- In any regime $k < m$ with strictly positive weights $W > 0$, there exists a strictly positive
input $x_{\mathrm{inh}} \in (0, \infty)^m$ at which no neurons of `daleLayer k W` are active
(`codewordSize = 0`) and the local rank is $0$. -/
theorem exists_pos_input_daleLayer_none_active {m n₁ k : ℕ} (hkm : k < m)
    {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j) :
    ∃ x : Fin m → ℝ,
      (∀ j, 0 < x j) ∧
        (ReluNetwork.ofLayer (daleLayer k W)).layerCodeword x = (fun _ ↦ false) ∧
        codewordSize ((ReluNetwork.ofLayer (daleLayer k W)).layerCodeword x) = 0 ∧
        (ReluNetwork.ofLayer (daleLayer k W)).localRank x = 0 := by
  let jₖ : Fin m := ⟨k, hkm⟩
  let b : ℝ := 1 + ∑ i : Fin n₁, (∑ j : Fin m, W i j) / W i jₖ
  have hb_pos : 0 < b := by
    refine add_pos_of_pos_of_nonneg one_pos ?_
    exact Finset.sum_nonneg fun i _ ↦
      div_nonneg (Finset.sum_nonneg fun j _ ↦ le_of_lt (hW i j)) (le_of_lt (hW i jₖ))
  refine ⟨daleTestInput k m 1 b, daleTestInput_pos one_pos hb_pos, ?_⟩
  have hact :
      (ReluNetwork.ofLayer (daleLayer k W)).layerCodeword (daleTestInput k m 1 b) =
        fun _ ↦ false := by
    ext i
    rw [ReluNetwork.ofLayer_def, ReluNetwork.layerCodeword_snoc_eq_affineEval,
      ReluNetwork.eval_nil, activationCodeword_apply, activationBit_eq_false_iff,
      preActivation_daleLayer_daleTestInput, one_mul, sub_nonpos]
    have hjₖ_mem : jₖ ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < k) := by
      simp [jₖ]
    have hge_lower :
        W i jₖ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < k), W i j :=
      Finset.single_le_sum (fun j _ ↦ le_of_lt (hW i j)) hjₖ_mem
    have hlt_upper :
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), W i j) ≤ ∑ j : Fin m, W i j :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ le_of_lt (hW i j)
    have hi_le :
        (∑ j : Fin m, W i j) / W i jₖ ≤ ∑ i' : Fin n₁, (∑ j : Fin m, W i' j) / W i' jₖ :=
      Finset.single_le_sum
        (fun i' _ ↦
          div_nonneg (Finset.sum_nonneg fun j _ ↦ le_of_lt (hW i' j)) (le_of_lt (hW i' jₖ)))
        (Finset.mem_univ i)
    have hb_gt : (∑ j : Fin m, W i j) / W i jₖ < b := by
      dsimp [b]; linarith
    have hmul_gt : (∑ j : Fin m, W i j) < b * W i jₖ :=
      (div_lt_iff₀ (hW i jₖ)).mp hb_gt
    have hmul_le :
        b * W i jₖ ≤ b * (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < k), W i j) :=
      mul_le_mul_of_nonneg_left hge_lower (le_of_lt hb_pos)
    linarith
  have hsize :
      codewordSize ((ReluNetwork.ofLayer (daleLayer k W)).layerCodeword (daleTestInput k m 1 b)) =
        0 := by
    rw [hact, codewordSize_false]
  have hrank :
      (ReluNetwork.ofLayer (daleLayer k W)).localRank (daleTestInput k m 1 b) = 0 := by
    have hle := ReluNetwork.localRank_ofLayer_le_codewordSize (daleLayer k W)
      (daleTestInput k m 1 b)
    rw [hsize] at hle
    exact Nat.eq_zero_of_le_zero hle
  exact ⟨hact, hsize, hrank⟩

/-- In the balanced Dale's principle regime ($0 < k < m$) with strictly positive weights $W > 0$,
the positive orthant $(0, \infty)^m$ contains both a fully active point $x_{\mathrm{exc}}$ of local
rank $\mathrm{rank}(W)$ and a completely inactive point $x_{\mathrm{inh}}$ of local rank $0$. -/
theorem balanced_daleLayer_has_preserving_and_destructive_pos_inputs {m n₁ k : ℕ}
    (hk_pos : 0 < k) (hkm : k < m) {W : Matrix (Fin n₁) (Fin m) ℝ} (hW : ∀ i j, 0 < W i j) :
    (∃ x_exc : Fin m → ℝ,
      (∀ j, 0 < x_exc j) ∧
        codewordSize ((ReluNetwork.ofLayer (daleLayer k W)).layerCodeword x_exc) = n₁ ∧
        (ReluNetwork.ofLayer (daleLayer k W)).localRank x_exc = W.rank) ∧
    (∃ x_inh : Fin m → ℝ,
      (∀ j, 0 < x_inh j) ∧
        codewordSize ((ReluNetwork.ofLayer (daleLayer k W)).layerCodeword x_inh) = 0 ∧
        (ReluNetwork.ofLayer (daleLayer k W)).localRank x_inh = 0) := by
  rcases exists_pos_input_daleLayer_all_active hk_pos hkm hW with
    ⟨x_exc, hx_exc, _, hsize_exc, hrank_exc⟩
  rcases exists_pos_input_daleLayer_none_active hkm hW with
    ⟨x_inh, hx_inh, _, hsize_inh, hrank_inh⟩
  exact ⟨⟨x_exc, hx_exc, hsize_exc, hrank_exc⟩, ⟨x_inh, hx_inh, hsize_inh, hrank_inh⟩⟩

end Papers.arxiv_2404_19710
