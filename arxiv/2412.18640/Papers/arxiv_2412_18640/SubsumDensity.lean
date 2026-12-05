module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "A remark on the number of
automorphisms of finite abelian groups", arXiv:2412.18640 (v1), https://arxiv.org/abs/2412.18640v1.
Original paper copyright (c) 2024 Marius Tărnăuceanu, licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.PSeries

/-!
# Density of Finite Subsequence Sums and Multiplicative Subproduct Closures

This module formalizes the real-analytic subsequence-sum density criterion and the multiplicative
subproduct closure identities used in Marius Tărnăuceanu, *A remark on the number of automorphisms
of finite abelian groups* (`arXiv:2412.18640v1`).

For a positive real sequence $(x_n)_{n \ge 1}$ satisfying $\lim_{n \to \infty} x_n = 0$ and
$\sum_{n = 1}^{\infty} x_n = \infty$, the set of all finite subsequence sums
$$\left\{ \sum_{i \in I} x_i \,\middle|\, I \subset \mathbb{N}^*,\; |I| < \infty \right\}$$
is dense in $[0, \infty)$ (equivalently, its closure in $\mathbb{R}$ equals $[0, \infty)$). Applying
the exponential map and inversion yields the multiplicative closure identities
$$\overline{\left\{ \prod_{i \in I} u_i \,\middle|\,
  I \subset \mathbb{N}^*,\; |I| < \infty \right\}} = [1, \infty), \qquad
  \overline{\left\{ \prod_{i \in I} u_i^{-1} \,\middle|\,
  I \subset \mathbb{N}^*,\; |I| < \infty \right\}} = [0, 1]$$
whenever $u_i > 1$ for all $i \ge 1$ and the logarithmic subsequence-sum set of
$(\ln u_i)_{i \ge 1}$ has closure $[0, \infty)$.

## Main declarations

* `Real.posSubsumSet`, `Real.subsumSet`: finite subsequence sum sets for $1$-indexed sequences
  $(x_n)_{n \ge 1}$ and $0$-indexed sequences $(x_n)_{n \ge 0}$, together with membership,
  nonnegativity, and index-shift lemmas (`Real.posSubsumSet_eq_subsumSet_shift`).
* `Real.exists_Ico_sum_mem_Ioo`, `Real.exists_finset_sum_mem_Ioo`: contiguous-tail-block
  approximation of any target $a \ge 0$ within $\varepsilon > 0$ by a nonempty finite subsum of a
  nonnegative null sequence with divergent series.
* `Real.closure_posSubsumSet_eq_Ici`, `Real.dense_posSubsumSet_Ici`,
  `Real.closure_posSubsumSet_eq_Ici_of_not_summable`,
  `Real.dense_posSubsumSet_Ici_of_not_summable`,
  `Real.closure_nonempty_posSubsumSet_eq_Ici`,
  `Real.closure_subsumSet_eq_Ici`, `Real.dense_subsumSet_Ici`: density in $[0, \infty)$ and
  topological closure $[0, \infty)$ of finite subsequence sum sets.
* `Real.closure_posSubprodSet_eq_Ici_one`, `Real.closure_posInvSubprodSet_eq_Icc`,
  `Real.closure_subprodSet_eq_Ici_one`, `Real.closure_invSubprodSet_eq_Icc`,
  `Real.closure_subprodSet_eq_Icc_of_posSubprod`: multiplicative finite-subproduct closure bridges
  on $[1, \infty)$ and $[0, 1]$.
* `Real.closure_posSubsumSet_harmonic`, `Real.dense_posSubsumSet_harmonic`,
  `Real.closure_posSubsumSet_one_third_pow_ne_Ici`,
  `Real.sharpness_closure_posSubsumSet_not_summable`,
  `Real.closure_posSubsumSet_const_one_ne_Ici`,
  `Real.sharpness_closure_posSubsumSet_tendsto_zero`: harmonic non-vacuity witness and sharpness
  counterexamples for both the series-divergence and null-limit hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2412.18640v1`):
  * Lemma 1.2 (Kakeya–Nitecki subsequence-sum density theorem): `Real.posSubsumSet`,
    `Real.closure_posSubsumSet_eq_Ici`, `Real.dense_posSubsumSet_Ici`,
    `Real.closure_nonempty_posSubsumSet_eq_Ici`.
  * Proof of Lemma 2.1 (exponential and reciprocal subproduct closure steps):
    `Real.closure_posSubprodSet_eq_Ici_one`, `Real.closure_posInvSubprodSet_eq_Icc`,
    `Real.closure_subprodSet_eq_Icc_of_posSubprod`.

-/

public section

namespace Papers.arxiv_2412_18640

namespace Real

/-! ### 1. Finite Subsequence Sum Sets -/

/-- The set of all finite subsequence sums $\sum_{i \in I} x_i$ over finite subsets
$I \subset \mathbb{N}^*$ ($1 \le i$ for all $i \in I$) of a real sequence $x : \mathbb{N} \to
\mathbb{R}$. -/
def posSubsumSet (x : ℕ → ℝ) : Set ℝ :=
  { s : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∑ i ∈ I, x i = s }

/-- Definitional unfolding of `Real.posSubsumSet`. -/
theorem posSubsumSet_def (x : ℕ → ℝ) :
    posSubsumSet x = { s : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∑ i ∈ I, x i = s } := by
  rfl

@[simp, grind =]
theorem mem_posSubsumSet_iff {x : ℕ → ℝ} {s : ℝ} :
    s ∈ posSubsumSet x ↔ ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∑ i ∈ I, x i = s :=
  Iff.rfl

/-- The set of all finite subsequence sums $\sum_{i \in I} x_i$ over arbitrary finite subsets
$I \subset \mathbb{N}$ of a $0$-indexed real sequence $x : \mathbb{N} \to \mathbb{R}$. -/
def subsumSet (x : ℕ → ℝ) : Set ℝ :=
  Set.range fun I : Finset ℕ ↦ ∑ i ∈ I, x i

/-- Definitional unfolding of `Real.subsumSet`. -/
theorem subsumSet_def (x : ℕ → ℝ) :
    subsumSet x = Set.range fun I : Finset ℕ ↦ ∑ i ∈ I, x i := by
  rfl

@[simp, grind =]
theorem mem_subsumSet_iff {x : ℕ → ℝ} {s : ℝ} :
    s ∈ subsumSet x ↔ ∃ I : Finset ℕ, ∑ i ∈ I, x i = s :=
  Set.mem_range

/-- Zero belongs to `Real.posSubsumSet x` via the empty index set. -/
theorem zero_mem_posSubsumSet (x : ℕ → ℝ) : (0 : ℝ) ∈ posSubsumSet x :=
  ⟨∅, by simp, Finset.sum_empty⟩

/-- Zero belongs to `Real.subsumSet x` via the empty index set. -/
theorem zero_mem_subsumSet (x : ℕ → ℝ) : (0 : ℝ) ∈ subsumSet x :=
  ⟨∅, Finset.sum_empty⟩

/-- Every finite sum over indices $i \ge 1$ belongs to `Real.posSubsumSet x`. -/
theorem sum_mem_posSubsumSet {x : ℕ → ℝ} {I : Finset ℕ} (hI : ∀ i ∈ I, 1 ≤ i) :
    ∑ i ∈ I, x i ∈ posSubsumSet x :=
  ⟨I, hI, rfl⟩

/-- Every finite sum over a `Finset ℕ` belongs to `Real.subsumSet x`. -/
theorem sum_mem_subsumSet (x : ℕ → ℝ) (I : Finset ℕ) :
    ∑ i ∈ I, x i ∈ subsumSet x :=
  ⟨I, rfl⟩

private lemma finset_image_sub_one_add_one {I : Finset ℕ} (hI : ∀ i ∈ I, 1 ≤ i) :
    (I.image (· - 1)).image (· + 1) = I := by
  ext i
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, ⟨k, hkI, rfl⟩, rfl⟩
    rwa [Nat.sub_add_cancel (hI k hkI)]
  · intro hi
    exact ⟨i - 1, ⟨i, hi, rfl⟩, Nat.sub_add_cancel (hI i hi)⟩

/-- Shifting indices by $1$ identifies `Real.posSubsumSet x` with
`Real.subsumSet (fun n ↦ x (n + 1))`. -/
theorem posSubsumSet_eq_subsumSet_shift (x : ℕ → ℝ) :
    posSubsumSet x = subsumSet (fun n ↦ x (n + 1)) := by
  ext s
  simp only [mem_posSubsumSet_iff, mem_subsumSet_iff]
  constructor
  · rintro ⟨I, hI, rfl⟩
    refine ⟨I.image (· - 1), ?_⟩
    have hinj : Set.InjOn (· + 1 : ℕ → ℕ) (I.image (· - 1) : Set ℕ) :=
      fun _ _ _ _ h ↦ Nat.succ.inj h
    rw [← Finset.sum_image hinj, finset_image_sub_one_add_one hI]
  · rintro ⟨J, rfl⟩
    refine ⟨J.image (· + 1), ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact Nat.le_add_left 1 j
    · exact Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h

/-- If $x_n \ge 0$ for all $n \ge 1$, then every $1$-indexed finite subsum is nonnegative. -/
theorem posSubsumSet_subset_Ici {x : ℕ → ℝ} (hx : ∀ n, 1 ≤ n → 0 ≤ x n) :
    posSubsumSet x ⊆ Set.Ici 0 := by
  rintro s ⟨I, hI, rfl⟩
  exact Finset.sum_nonneg fun i hi ↦ hx i (hI i hi)

/-- If $x_n \ge 0$ for all $n \in \mathbb{N}$, then every finite subsum is nonnegative. -/
theorem subsumSet_subset_Ici {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) :
    subsumSet x ⊆ Set.Ici 0 := by
  rintro s ⟨I, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ hx i

/-! ### 2. Contiguous-Tail-Block Approximation and Subsum Density -/

/-- **Contiguous-tail-block subsum approximation**: if $y : \mathbb{N} \to \mathbb{R}$ is
nonnegative, tends to $0$ at infinity, and is not summable, then for every $a \ge 0$, every
$\varepsilon > 0$, and every lower index cutoff $M \in \mathbb{N}$, there exist $M \le n < m$ such
that $\sum_{i = n}^{m - 1} y_i \in (a - \varepsilon, a + \varepsilon)$. -/
theorem exists_Ico_sum_mem_Ioo {y : ℕ → ℝ}
    (hy_nonneg : ∀ n, 0 ≤ y n)
    (hy_lim : Filter.Tendsto y Filter.atTop (nhds 0))
    (hy_div : ¬ Summable y)
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (M : ℕ) :
    ∃ n m : ℕ, M ≤ n ∧ n < m ∧ ∑ i ∈ Finset.Ico n m, y i ∈ Set.Ioo (a - ε) (a + ε) := by
  classical
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hy_lim ε hε
  let N := max M N₀
  have hN_small : ∀ n, N ≤ n → y n < ε := by
    intro n hn
    have hdist : dist (y n) 0 < ε := hN₀ n ((le_max_right M N₀).trans hn)
    rw [_root_.Real.dist_eq, sub_zero, abs_of_nonneg (hy_nonneg n)] at hdist
    exact hdist
  have hex : ∃ k : ℕ, a < ∑ i ∈ Finset.Ico N (N + k), y i := by
    by_contra! hle
    have hsum : Summable (fun j : ℕ ↦ y (j + N)) := by
      refine summable_of_sum_range_le (c := a) (fun j ↦ hy_nonneg (j + N)) fun k ↦ ?_
      have heq : (∑ j ∈ Finset.range k, y (j + N)) = ∑ i ∈ Finset.Ico N (N + k), y i := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
      rw [heq]
      exact hle k
    exact hy_div ((summable_nat_add_iff N).mp hsum)
  rcases eq_or_ne (Nat.find hex) 0 with hk0 | hk_ne
  · exfalso
    have hk_gt : a < ∑ i ∈ Finset.Ico N (N + Nat.find hex), y i := Nat.find_spec hex
    rw [hk0, add_zero, Finset.Ico_self, Finset.sum_empty] at hk_gt
    exact not_lt_of_ge ha hk_gt
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hm' : Nat.find hex = m + 1 := hm
    have hk_gt : a < ∑ i ∈ Finset.Ico N (N + (m + 1)), y i := hm' ▸ Nat.find_spec hex
    refine ⟨N, N + (m + 1), le_max_left M N₀, Nat.lt_add_of_pos_right (Nat.succ_pos m), ?_, ?_⟩
    · exact (sub_lt_self a hε).trans hk_gt
    · have hm_lt : m < Nat.find hex := hm' ▸ Nat.lt_succ_self m
      have hm_le : ∑ i ∈ Finset.Ico N (N + m), y i ≤ a :=
        not_lt.mp (Nat.find_min hex hm_lt)
      have htop : ∑ i ∈ Finset.Ico N (N + (m + 1)), y i =
          (∑ i ∈ Finset.Ico N (N + m), y i) + y (N + m) := by
        rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right N m)]
      rw [htop]
      exact add_lt_add_of_le_of_lt hm_le (hN_small (N + m) (Nat.le_add_right N m))

/-- For any nonnegative null sequence $y : \mathbb{N} \to \mathbb{R}$ with divergent series, every
$a \ge 0$ can be approximated within any $\varepsilon > 0$ by the sum over a nonempty finite index
set $I \subset \mathbb{N}$. -/
theorem exists_finset_sum_mem_Ioo {y : ℕ → ℝ}
    (hy_nonneg : ∀ n, 0 ≤ y n)
    (hy_lim : Filter.Tendsto y Filter.atTop (nhds 0))
    (hy_div : ¬ Summable y)
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ I : Finset ℕ, I.Nonempty ∧ ∑ i ∈ I, y i ∈ Set.Ioo (a - ε) (a + ε) := by
  obtain ⟨n, m, _, hnm, hmem⟩ := exists_Ico_sum_mem_Ioo hy_nonneg hy_lim hy_div ha hε 0
  exact ⟨Finset.Ico n m, Finset.nonempty_Ico.mpr hnm, hmem⟩

/-- If $x : \mathbb{N} \to \mathbb{R}$ is nonnegative, satisfies $\lim_{n \to \infty} x_n = 0$, and
is not summable, then the closure of `Real.subsumSet x` equals $[0, \infty)$. -/
theorem closure_subsumSet_eq_Ici {x : ℕ → ℝ}
    (hx_nonneg : ∀ n, 0 ≤ x n)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds 0))
    (hx_div : ¬ Summable x) :
    closure (subsumSet x) = Set.Ici 0 := by
  apply Set.Subset.antisymm
  · exact isClosed_Ici.closure_subset_iff.mpr (subsumSet_subset_Ici hx_nonneg)
  · intro a ha
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨I, _, hlo, hhi⟩ := exists_finset_sum_mem_Ioo hx_nonneg hx_lim hx_div ha hε
    refine ⟨∑ i ∈ I, x i, sum_mem_subsumSet x I, ?_⟩
    rw [_root_.Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- If $x : \mathbb{N} \to \mathbb{R}$ is nonnegative, satisfies $\lim_{n \to \infty} x_n = 0$, and
is not summable, then `Real.subsumSet x` is dense in the subspace $[0, \infty)$. -/
theorem dense_subsumSet_Ici {x : ℕ → ℝ}
    (hx_nonneg : ∀ n, 0 ≤ x n)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds 0))
    (hx_div : ¬ Summable x) :
    Dense ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' subsumSet x) := by
  rw [Subtype.dense_iff, Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right (subsumSet_subset_Ici hx_nonneg),
    closure_subsumSet_eq_Ici hx_nonneg hx_lim hx_div]

/-- For a sequence $(x_n)_{n \ge 1}$ of positive real numbers with $\lim_{n \to \infty} x_n = 0$ and
divergent series $\sum_{n = 1}^{\infty} x_n$, the topological closure of the set of all finite
subsequence sums `Real.posSubsumSet x` equals $[0, \infty)$. -/
theorem closure_posSubsumSet_eq_Ici {x : ℕ → ℝ}
    (hx_pos : ∀ n, 1 ≤ n → 0 < x n)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds 0))
    (hx_div : ¬ Summable (fun n : ℕ ↦ x (n + 1))) :
    closure (posSubsumSet x) = Set.Ici 0 := by
  rw [posSubsumSet_eq_subsumSet_shift]
  exact closure_subsumSet_eq_Ici
    (fun n ↦ (hx_pos (n + 1) (Nat.le_add_left 1 n)).le)
    (hx_lim.comp (Filter.tendsto_add_atTop_nat 1))
    hx_div

/-- For a sequence $(x_n)_{n \ge 1}$ of positive real numbers with $\lim_{n \to \infty} x_n = 0$ and
divergent series $\sum_{n = 1}^{\infty} x_n$, the set of all finite subsequence sums
`Real.posSubsumSet x` is dense in the subspace $[0, \infty)$. -/
theorem dense_posSubsumSet_Ici {x : ℕ → ℝ}
    (hx_pos : ∀ n, 1 ≤ n → 0 < x n)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds 0))
    (hx_div : ¬ Summable (fun n : ℕ ↦ x (n + 1))) :
    Dense ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' posSubsumSet x) := by
  rw [Subtype.dense_iff, Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right
      (posSubsumSet_subset_Ici fun n hn ↦ (hx_pos n hn).le),
    closure_posSubsumSet_eq_Ici hx_pos hx_lim hx_div]

/-- Variant of `Real.closure_posSubsumSet_eq_Ici` phrased using `¬ Summable x` on the unshifted
sequence. -/
theorem closure_posSubsumSet_eq_Ici_of_not_summable {x : ℕ → ℝ}
    (hx_pos : ∀ n, 1 ≤ n → 0 < x n)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds 0))
    (hx_div : ¬ Summable x) :
    closure (posSubsumSet x) = Set.Ici 0 :=
  closure_posSubsumSet_eq_Ici hx_pos hx_lim ((summable_nat_add_iff 1).not.mpr hx_div)

/-- Variant of `Real.dense_posSubsumSet_Ici` phrased using `¬ Summable x` on the unshifted
sequence. -/
theorem dense_posSubsumSet_Ici_of_not_summable {x : ℕ → ℝ}
    (hx_pos : ∀ n, 1 ≤ n → 0 < x n)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds 0))
    (hx_div : ¬ Summable x) :
    Dense ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' posSubsumSet x) :=
  dense_posSubsumSet_Ici hx_pos hx_lim ((summable_nat_add_iff 1).not.mpr hx_div)

/-- Under the hypotheses of `Real.closure_posSubsumSet_eq_Ici`, restricting to **nonempty** finite
index sets $I \subset \mathbb{N}^*$ still yields topological closure $[0, \infty)$. -/
theorem closure_nonempty_posSubsumSet_eq_Ici {x : ℕ → ℝ}
    (hx_pos : ∀ n, 1 ≤ n → 0 < x n)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds 0))
    (hx_div : ¬ Summable (fun n : ℕ ↦ x (n + 1))) :
    closure { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ i ∈ I, 1 ≤ i) ∧ ∑ i ∈ I, x i = s } =
      Set.Ici 0 := by
  apply Set.Subset.antisymm
  · refine isClosed_Ici.closure_subset_iff.mpr ?_
    rintro s ⟨I, _, hI, rfl⟩
    exact Finset.sum_nonneg fun i hi ↦ (hx_pos i (hI i hi)).le
  · intro a ha
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, m, _, hnm, hlo, hhi⟩ := exists_Ico_sum_mem_Ioo
      (fun k ↦ (hx_pos (k + 1) (Nat.le_add_left 1 k)).le)
      (hx_lim.comp (Filter.tendsto_add_atTop_nat 1))
      hx_div ha hε 0
    let I := (Finset.Ico n m).image (· + 1)
    have hI_ne : I.Nonempty := (Finset.nonempty_Ico.mpr hnm).image (· + 1)
    have hI_pos : ∀ i ∈ I, 1 ≤ i := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact Nat.le_add_left 1 j
    have hI_sum : ∑ i ∈ I, x i = ∑ j ∈ Finset.Ico n m, x (j + 1) :=
      Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h
    refine ⟨∑ i ∈ I, x i, ⟨I, hI_ne, hI_pos, rfl⟩, ?_⟩
    rw [hI_sum, _root_.Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-! ### 3. Multiplicative Subproduct Closure Bridges -/

/-- If $u_i > 1$ for all $i \ge 1$ and the $1$-indexed finite subsequence sums of $\ln u_i$ have
closure $[0, \infty)$, then the $1$-indexed finite subproducts $\prod_{i \in I} u_i$ have closure
$[1, \infty)$. -/
theorem closure_posSubprodSet_eq_Ici_one {u : ℕ → ℝ}
    (hu : ∀ i, 1 ≤ i → 1 < u i)
    (hcl : closure (posSubsumSet (fun i ↦ _root_.Real.log (u i))) = Set.Ici 0) :
    closure { p : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, u i = p } = Set.Ici 1 := by
  let S := posSubsumSet (fun i ↦ _root_.Real.log (u i))
  let P := { p : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, u i = p }
  have hP_eq : P = _root_.Real.exp '' S := by
    ext p
    simp only [P, S, Set.mem_ofPred_eq, Set.mem_image, mem_posSubsumSet_iff]
    constructor
    · rintro ⟨I, hI, rfl⟩
      refine ⟨∑ i ∈ I, _root_.Real.log (u i), ⟨I, hI, rfl⟩, ?_⟩
      rw [_root_.Real.exp_sum]
      exact Finset.prod_congr rfl fun i hi ↦
        _root_.Real.exp_log (zero_lt_one.trans (hu i (hI i hi)))
    · rintro ⟨s, ⟨I, hI, rfl⟩, rfl⟩
      refine ⟨I, hI, ?_⟩
      rw [_root_.Real.exp_sum]
      exact Finset.prod_congr rfl fun i hi ↦
        (_root_.Real.exp_log (zero_lt_one.trans (hu i (hI i hi)))).symm
  apply Set.Subset.antisymm
  · refine isClosed_Ici.closure_subset_iff.mpr ?_
    rintro p ⟨I, hI, rfl⟩
    exact Finset.one_le_prod₀ fun i hi ↦ (hu i (hI i hi)).le
  · intro y hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    have hlog_mem : _root_.Real.log y ∈ closure S := by
      rw [hcl]
      exact _root_.Real.log_nonneg hy
    have hexp_mem : _root_.Real.exp (_root_.Real.log y) ∈ closure (_root_.Real.exp '' S) :=
      image_closure_subset_closure_image _root_.Real.continuous_exp
        ⟨_root_.Real.log y, hlog_mem, rfl⟩
    rwa [_root_.Real.exp_log hy_pos, ← hP_eq] at hexp_mem

/-- If $u_i > 1$ for all $i \ge 1$ and the $1$-indexed finite subsequence sums of $\ln u_i$ have
closure $[0, \infty)$, then the $1$-indexed reciprocal subproducts $\prod_{i \in I} u_i^{-1}$ have
closure $[0, 1]$. -/
theorem closure_posInvSubprodSet_eq_Icc {u : ℕ → ℝ}
    (hu : ∀ i, 1 ≤ i → 1 < u i)
    (hcl : closure (posSubsumSet (fun i ↦ _root_.Real.log (u i))) = Set.Ici 0) :
    closure { p : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, (u i)⁻¹ = p } =
      Set.Icc 0 1 := by
  let P := { p : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, u i = p }
  let Q := { p : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, (u i)⁻¹ = p }
  have hP_cl : closure P = Set.Ici 1 := closure_posSubprodSet_eq_Ici_one hu hcl
  have hQ_eq : Q = Inv.inv '' P := by
    ext q
    simp only [Q, P, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact ⟨∏ i ∈ I, u i, ⟨I, hI, rfl⟩, (Finset.prod_inv_distrib u).symm⟩
    · rintro ⟨p, ⟨I, hI, rfl⟩, rfl⟩
      exact ⟨I, hI, Finset.prod_inv_distrib u⟩
  apply Set.Subset.antisymm
  · refine isClosed_Icc.closure_subset_iff.mpr ?_
    rintro q ⟨I, hI, rfl⟩
    have hp1 : 1 ≤ ∏ i ∈ I, u i := Finset.one_le_prod₀ fun i hi ↦ (hu i (hI i hi)).le
    rw [Finset.prod_inv_distrib]
    exact ⟨inv_nonneg.mpr (zero_le_one.trans hp1), inv_le_one_of_one_le₀ hp1⟩
  · have hIoc : Set.Ioc (0 : ℝ) 1 ⊆ closure Q := by
      rintro y ⟨hy_pos, hy_le⟩
      have hy_inv_ge : (1 : ℝ) ≤ y⁻¹ := one_le_inv₀ hy_pos |>.mpr hy_le
      have hy_inv_mem : y⁻¹ ∈ closure P := by
        rw [hP_cl]
        exact hy_inv_ge
      rw [mem_closure_iff_nhds]
      intro U hU
      have hcont : ContinuousAt (Inv.inv : ℝ → ℝ) y⁻¹ :=
        continuousAt_inv₀ (ne_of_gt (inv_pos.mpr hy_pos))
      have hpre : Inv.inv ⁻¹' U ∈ nhds y⁻¹ := by
        apply hcont.preimage_mem_nhds
        rwa [inv_inv]
      obtain ⟨p, hpU, hpP⟩ := mem_closure_iff_nhds.mp hy_inv_mem (Inv.inv ⁻¹' U) hpre
      refine ⟨p⁻¹, hpU, ?_⟩
      rw [hQ_eq]
      exact ⟨p, hpP, rfl⟩
    have hcl_Ioc : closure (Set.Ioc (0 : ℝ) 1) ⊆ closure Q :=
      closure_minimal hIoc isClosed_closure
    rwa [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)] at hcl_Ioc

private lemma setOf_posFinset_prod_shift (f : ℕ → ℝ) :
    { p : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, f i = p } =
      { p : ℝ | ∃ J : Finset ℕ, ∏ j ∈ J, f (j + 1) = p } := by
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨I, hI, rfl⟩
    refine ⟨I.image (· - 1), ?_⟩
    have hinj : Set.InjOn (· + 1 : ℕ → ℕ) (I.image (· - 1) : Set ℕ) :=
      fun _ _ _ _ h ↦ Nat.succ.inj h
    rw [← Finset.prod_image hinj, finset_image_sub_one_add_one hI]
  · rintro ⟨J, rfl⟩
    refine ⟨J.image (· + 1), ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact Nat.le_add_left 1 j
    · exact Finset.prod_image fun _ _ _ _ h ↦ Nat.succ.inj h

/-- $0$-indexed counterpart of `Real.closure_posSubprodSet_eq_Ici_one`: if $u_i > 1$ for all
$i \in \mathbb{N}$ and `closure (Real.subsumSet (fun i ↦ Real.log (u i))) = Set.Ici 0`, then the
finite subproducts $\prod_{i \in I} u_i$ over arbitrary $I : \mathrm{Finset}\;\mathbb{N}$ have
closure $[1, \infty)$. -/
theorem closure_subprodSet_eq_Ici_one {u : ℕ → ℝ}
    (hu : ∀ i, 1 < u i)
    (hcl : closure (subsumSet (fun i ↦ Real.log (u i))) = Set.Ici 0) :
    closure { p : ℝ | ∃ I : Finset ℕ, ∏ i ∈ I, u i = p } = Set.Ici 1 := by
  let u' : ℕ → ℝ := fun i ↦ u (i - 1)
  have hu' : ∀ i, 1 ≤ i → 1 < u' i := fun i _ ↦ hu (i - 1)
  have hcl' : closure (posSubsumSet (fun i ↦ Real.log (u' i))) = Set.Ici 0 := by
    rw [posSubsumSet_eq_subsumSet_shift]
    simpa [u'] using hcl
  have hset : { p : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, u' i = p } =
      { p : ℝ | ∃ I : Finset ℕ, ∏ i ∈ I, u i = p } := by
    simpa [u'] using setOf_posFinset_prod_shift u'
  rw [← hset]
  exact closure_posSubprodSet_eq_Ici_one hu' hcl'

/-- $0$-indexed counterpart of `Real.closure_posInvSubprodSet_eq_Icc`: if $u_i > 1$ for all
$i \in \mathbb{N}$ and `closure (Real.subsumSet (fun i ↦ Real.log (u i))) = Set.Ici 0`, then the
reciprocal subproducts $\prod_{i \in I} u_i^{-1}$ over arbitrary $I : \mathrm{Finset}\;\mathbb{N}$
have closure $[0, 1]$. -/
theorem closure_invSubprodSet_eq_Icc {u : ℕ → ℝ}
    (hu : ∀ i, 1 < u i)
    (hcl : closure (subsumSet (fun i ↦ Real.log (u i))) = Set.Ici 0) :
    closure { p : ℝ | ∃ I : Finset ℕ, ∏ i ∈ I, (u i)⁻¹ = p } = Set.Icc 0 1 := by
  let u' : ℕ → ℝ := fun i ↦ u (i - 1)
  have hu' : ∀ i, 1 ≤ i → 1 < u' i := fun i _ ↦ hu (i - 1)
  have hcl' : closure (posSubsumSet (fun i ↦ Real.log (u' i))) = Set.Ici 0 := by
    rw [posSubsumSet_eq_subsumSet_shift]
    simpa [u'] using hcl
  have hset : { p : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, (u' i)⁻¹ = p } =
      { p : ℝ | ∃ I : Finset ℕ, ∏ i ∈ I, (u i)⁻¹ = p } := by
    simpa [u'] using setOf_posFinset_prod_shift (fun i ↦ (u' i)⁻¹)
  rw [← hset]
  exact closure_posInvSubprodSet_eq_Icc hu' hcl'

/-- If $v_i \in [0, 1]$ for all $i \in \mathbb{N}$ and the $1$-indexed subproducts
$\prod_{i \in I} v_i$ ($I \subset \mathbb{N}^*$) already have closure $[0, 1]$, then the full
$\mathbb{N}$-indexed subproduct set $\left\{\prod_{i \in I} v_i \mid I \subset \mathbb{N},\;
|I| < \infty\right\}$ also has closure $[0, 1]$. -/
theorem closure_subprodSet_eq_Icc_of_posSubprod {v : ℕ → ℝ}
    (hv : ∀ i, v i ∈ Set.Icc 0 1)
    (hcl : closure { p : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, v i = p } =
      Set.Icc 0 1) :
    closure { p : ℝ | ∃ I : Finset ℕ, ∏ i ∈ I, v i = p } = Set.Icc 0 1 := by
  apply Set.Subset.antisymm
  · refine isClosed_Icc.closure_subset_iff.mpr ?_
    rintro p ⟨I, rfl⟩
    exact ⟨Finset.prod_nonneg fun i _ ↦ (hv i).1,
      Finset.prod_le_one₀ (fun i _ ↦ (hv i).1) (fun i _ ↦ (hv i).2)⟩
  · rw [← hcl]
    refine closure_mono ?_
    rintro p ⟨I, _, rfl⟩
    exact ⟨I, rfl⟩

/-! ### 4. Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- **Harmonic non-vacuity witness**: the harmonic sequence $x_n = 1 / n$ ($n \ge 1$) satisfies all
three hypotheses of `Real.closure_posSubsumSet_eq_Ici`, and its finite subsequence sums have closure
$[0, \infty)$. -/
theorem closure_posSubsumSet_harmonic :
    closure (posSubsumSet fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) = Set.Ici 0 := by
  refine closure_posSubsumSet_eq_Ici ?_ tendsto_one_div_atTop_nhds_zero_nat ?_
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    exact div_pos one_pos hn_pos
  · exact (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).not.mpr
      Real.not_summable_one_div_natCast

/-- The $1$-indexed finite subsequence sums of the harmonic sequence $x_n = 1 / n$ are dense in
$[0, \infty)$. -/
theorem dense_posSubsumSet_harmonic :
    Dense ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹'
      posSubsumSet fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
  refine dense_posSubsumSet_Ici ?_ tendsto_one_div_atTop_nhds_zero_nat ?_
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    exact div_pos one_pos hn_pos
  · exact (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).not.mpr
      Real.not_summable_one_div_natCast

private lemma sum_Ico_one_third_pow_le_half (M : ℕ) :
    ∑ i ∈ Finset.Ico 1 (M + 1), ((1 : ℝ) / 3) ^ i ≤ 1 / 2 := by
  have hformula : ∀ m : ℕ,
      ∑ i ∈ Finset.Ico 1 (m + 1), ((1 : ℝ) / 3) ^ i =
        (1 / 2 : ℝ) * (1 - ((1 : ℝ) / 3) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 k), ih, pow_succ]
      ring
  rw [hformula M]
  have hpow_nonneg : 0 ≤ ((1 : ℝ) / 3) ^ M := pow_nonneg (by norm_num) M
  linarith

/-- The geometric sequence $x_n = (1 / 3)^n$ has finite subsequence sums bounded above by $1 / 2$,
so the closure of `Real.posSubsumSet (fun n ↦ (1 / 3) ^ n)` is strictly smaller than $[0, \infty)$.
-/
theorem closure_posSubsumSet_one_third_pow_ne_Ici :
    closure (posSubsumSet fun n : ℕ ↦ ((1 : ℝ) / 3) ^ n) ≠ Set.Ici 0 := by
  have hsub : posSubsumSet (fun n : ℕ ↦ ((1 : ℝ) / 3) ^ n) ⊆ Set.Iic (1 / 2) := by
    rintro s ⟨I, hI, rfl⟩
    let M := I.sup id
    have hI_sub : I ⊆ Finset.Ico 1 (M + 1) := by
      intro i hi
      rw [Finset.mem_Ico]
      exact ⟨hI i hi, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    have hle : ∑ i ∈ I, ((1 : ℝ) / 3) ^ i ≤
        ∑ i ∈ Finset.Ico 1 (M + 1), ((1 : ℝ) / 3) ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun i _ _ ↦ pow_nonneg (by norm_num) i
    exact hle.trans (sum_Ico_one_third_pow_le_half M)
  have hcl_sub : closure (posSubsumSet fun n : ℕ ↦ ((1 : ℝ) / 3) ^ n) ⊆ Set.Iic (1 / 2) :=
    isClosed_Iic.closure_subset_iff.mpr hsub
  intro heq
  have hone : (1 : ℝ) ∈ Set.Iic (1 / 2 : ℝ) :=
    hcl_sub (heq ▸ (zero_le_one : (0 : ℝ) ≤ 1))
  norm_num [Set.mem_Iic] at hone

/-- **Sharpness of series divergence**: $x_n = (1 / 3)^n$ satisfies positivity ($x_n > 0$) and
$\lim_{n \to \infty} x_n = 0$, has summable tail $\sum_{n = 1}^{\infty} x_n < \infty$, and fails
`closure (Real.posSubsumSet x) = Set.Ici 0`. -/
theorem sharpness_closure_posSubsumSet_not_summable :
    (∀ n, 1 ≤ n → 0 < ((1 : ℝ) / 3) ^ n) ∧
    Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 3) ^ n) Filter.atTop (nhds 0) ∧
    Summable (fun n : ℕ ↦ ((1 : ℝ) / 3) ^ (n + 1)) ∧
    closure (posSubsumSet fun n : ℕ ↦ ((1 : ℝ) / 3) ^ n) ≠ Set.Ici 0 := by
  refine ⟨fun n _ ↦ pow_pos (by norm_num) n,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
    closure_posSubsumSet_one_third_pow_ne_Ici⟩

/-- Every finite subsequence sum of the constant sequence $x_n = 1$ is a natural number, so $1 / 2$
does not lie in the closure of `Real.posSubsumSet (fun _ ↦ 1)`. -/
theorem closure_posSubsumSet_const_one_ne_Ici :
    closure (posSubsumSet fun _ : ℕ ↦ (1 : ℝ)) ≠ Set.Ici 0 := by
  have hsub : posSubsumSet (fun _ : ℕ ↦ (1 : ℝ)) ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ := by
    rintro s ⟨I, _, rfl⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Set.mem_compl_iff, Set.mem_Ioo]
    rcases Nat.eq_zero_or_pos I.card with h0 | hpos
    · rw [h0, Nat.cast_zero]
      intro h
      exact lt_irrefl (0 : ℝ) h.1
    · intro h
      have h1 : (1 : ℝ) ≤ (I.card : ℝ) := Nat.one_le_cast.mpr hpos
      exact not_lt_of_ge h1 h.2
  have hcl_sub : closure (posSubsumSet fun _ : ℕ ↦ (1 : ℝ)) ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ :=
    isOpen_Ioo.isClosed_compl.closure_subset_iff.mpr hsub
  intro heq
  have hhalf_mem : (1 / 2 : ℝ) ∈ (Set.Ioo (0 : ℝ) 1)ᶜ := by
    apply hcl_sub
    rw [heq]
    norm_num
  norm_num [Set.mem_Ioo] at hhalf_mem

/-- **Sharpness of the null-limit hypothesis**: the constant sequence $x_n = 1$ satisfies
positivity ($x_n > 0$) and series divergence ($\neg\,\mathrm{Summable}\,(n \mapsto x_{n + 1})$),
yet fails `closure (Real.posSubsumSet x) = Set.Ici 0`. -/
theorem sharpness_closure_posSubsumSet_tendsto_zero :
    (∀ n, 1 ≤ n → 0 < (1 : ℝ)) ∧
    ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) ∧
    closure (posSubsumSet fun _ : ℕ ↦ (1 : ℝ)) ≠ Set.Ici 0 := by
  refine ⟨fun _ _ ↦ zero_lt_one, ?_, closure_posSubsumSet_const_one_ne_Ici⟩
  intro hsum
  have hzero : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have heq : (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp hzero
  exact one_ne_zero heq

end Real

end Papers.arxiv_2412_18640

end
