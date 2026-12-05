module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Solutions to a Romanoff type
   problem", arXiv:2403.12874, https://arxiv.org/abs/2403.12874, DOI:
   https://doi.org/10.4064/aa240319-3-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Romanoff-Type Problems and Counting Function Foundations

Foundational definitions and problem statements for Yuchen Ding, *Solutions to a Romanoff type
problem* (`arXiv:2403.12874`, `main.tex`).

This module sets up the counting function $\mathcal{A}(x) = |\mathcal{A} \cap [1, x]|$, the
$c$-condition $\mathcal{B}(cx) \gg \mathcal{B}(x)$ for subsets $\mathcal{B} \subseteq \mathbb{N}$,
the Romanoff sumset $\mathcal{S} = \{p + b : p \in \mathcal{P}, b \in \mathcal{B}\}$, positive
lower asymptotic density, and Problems 1 and 2 of Yang and Chen, together with structural API
lemmas and positive/negative intended-domain witnesses.

## Main declarations

* `Papers.arxiv_2403_12874.countingFn`, `Papers.arxiv_2403_12874.countingFn_def`,
  `Papers.arxiv_2403_12874.countingFn_eq_ncard`,
  `Papers.arxiv_2403_12874.countingFn_of_lt_one`,
  `Papers.arxiv_2403_12874.countingFn_mono`, `Papers.arxiv_2403_12874.countingFn_subset`,
  `Papers.arxiv_2403_12874.countingFn_le_floor`,
  `Papers.arxiv_2403_12874.countingFn_union_le`,
  `Papers.arxiv_2403_12874.countingFn_disjoint_union`,
  `Papers.arxiv_2403_12874.countingFn_even_four`: one-based interval counting function
  $\mathcal{A}(x) = |\mathcal{A} \cap [1, x]|$, structural properties, and benchmark evaluations.
* `Papers.arxiv_2403_12874.SatisfiesCCondition`,
  `Papers.arxiv_2403_12874.satisfiesCCondition_iff`,
  `Papers.arxiv_2403_12874.satisfiesCCondition_even`,
  `Papers.arxiv_2403_12874.sparseSpikeSet`,
  `Papers.arxiv_2403_12874.exists_not_satisfiesCCondition`: the $c$-condition with positive
  even-integer witness and unbounded sparse-spike counterexample.
* `Papers.arxiv_2403_12874.sumset`, `Papers.arxiv_2403_12874.mem_sumset_iff`,
  `Papers.arxiv_2403_12874.sumset_mono`, `Papers.arxiv_2403_12874.two_le_of_mem_sumset`,
  `Papers.arxiv_2403_12874.countingFn_sumset_eq_card`: the prime-plus-set sumset $\mathcal{S}$
  and its finite-cardinality counting formula.
* `Papers.arxiv_2403_12874.YangChenProblem1`,
  `Papers.arxiv_2403_12874.yangChenProblem1_iff`: Yang and Chen's Problem 1 on subsets
  satisfying the $c$-condition with $\mathcal{B}(x) \gg x^{\alpha}$ and
  $\mathcal{S}(x) \ll x / \log\log x$.
* `Papers.arxiv_2403_12874.hasPositiveLowerDensity`,
  `Papers.arxiv_2403_12874.hasPositiveLowerDensity_iff`,
  `Papers.arxiv_2403_12874.hasPositiveLowerDensity_even`,
  `Papers.arxiv_2403_12874.not_hasPositiveLowerDensity_empty`,
  `Papers.arxiv_2403_12874.YangChenProblem2`,
  `Papers.arxiv_2403_12874.yangChenProblem2_iff`: positive lower density and Yang and Chen's
  Problem 2 on sums of a prime and $k$ powers $2^{m_i^2}$.

## Source correspondence

`main.tex` (`arXiv:2403.12874`, Section 1):
* Counting function $\mathcal{A}(x) = |\mathcal{A} \cap [1, x]|$:
  `Papers.arxiv_2403_12874.countingFn`.
* $c$-condition $\mathcal{B}(cx) \gg \mathcal{B}(x)$ for some $0 < c < 1$:
  `Papers.arxiv_2403_12874.SatisfiesCCondition`.
* Sumset $\mathcal{S} = \{p + b : p \in \mathcal{P}, b \in \mathcal{B}\}$:
  `Papers.arxiv_2403_12874.sumset`, `Papers.arxiv_2403_12874.countingFn_sumset_eq_card`.
* `\label{p1}` (Problem 1): `Papers.arxiv_2403_12874.YangChenProblem1`.
* `\label{p2}` (Problem 2): `Papers.arxiv_2403_12874.hasPositiveLowerDensity`,
  `Papers.arxiv_2403_12874.YangChenProblem2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_12874

/-! ### Counting function -/

/-- The one-based interval counting function $\mathcal{A}(x) = |\mathcal{A} \cap [1, x]|$ for
$A \subseteq \mathbb{N}$ and $x \in \mathbb{R}$. For $x < 1$, $\lfloor x \rfloor_+ = 0$ and the
interval $[1, 0]$ is empty, so `countingFn A x = 0`. -/
noncomputable def countingFn (A : Set ℕ) (x : ℝ) : ℕ := by
  classical exact ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card

/-- Unfolding characterization of `countingFn` for any decidable membership predicate. -/
lemma countingFn_def (A : Set ℕ) [DecidablePred (· ∈ A)] (x : ℝ) :
    countingFn A x = ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card := by
  unfold countingFn
  congr!

/-- Set-cardinality characterization of `countingFn` without decidability assumptions. -/
lemma countingFn_eq_ncard (A : Set ℕ) (x : ℝ) :
    countingFn A x = (A ∩ Set.Icc 1 ⌊x⌋₊).ncard := by
  classical
  rw [countingFn_def, ← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Set.mem_Icc]
  tauto

/-- Membership in `Finset.Icc 1 ⌊x⌋₊` is equivalent to $1 \le n$ and $(n : \mathbb{R}) \le x$,
valid for all $x \in \mathbb{R}$ including $x < 0$. -/
lemma mem_Icc_one_floor_iff {n : ℕ} {x : ℝ} :
    n ∈ Finset.Icc 1 ⌊x⌋₊ ↔ 1 ≤ n ∧ (n : ℝ) ≤ x := by
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨hn1, hnx⟩
    refine ⟨hn1, ?_⟩
    have hx0 : 0 ≤ x := by
      by_contra hxlt
      rw [Nat.floor_of_nonpos (le_of_not_ge hxlt)] at hnx
      omega
    exact (Nat.le_floor_iff hx0).mp hnx
  · rintro ⟨hn1, hnx⟩
    have hx0 : 0 ≤ x := le_trans (by exact_mod_cast Nat.zero_le n) hnx
    exact ⟨hn1, (Nat.le_floor_iff hx0).mpr hnx⟩

/-- When $x < 1$, no positive integer lies in $[1, x]$, so `countingFn A x = 0`. -/
lemma countingFn_of_lt_one (A : Set ℕ) {x : ℝ} (hx : x < 1) : countingFn A x = 0 := by
  classical
  rw [countingFn_def, Nat.floor_eq_zero.mpr hx]
  simp

/-- At $x = 0$, the interval $[1, 0]$ is empty so `countingFn A 0 = 0`. -/
@[simp, grind =]
lemma countingFn_zero (A : Set ℕ) : countingFn A 0 = 0 :=
  countingFn_of_lt_one A zero_lt_one

/-- The empty set has counting function $0$ at every $x \in \mathbb{R}$. -/
@[simp, grind =]
lemma countingFn_empty (x : ℝ) : countingFn ∅ x = 0 := by
  classical
  simp [countingFn_def]

/-- The full set `Set.univ` has counting function `⌊x⌋₊` on $[1, x]$ for every
$x \in \mathbb{R}$. -/
@[simp, grind =]
lemma countingFn_univ (x : ℝ) : countingFn Set.univ x = ⌊x⌋₊ := by
  classical
  rw [countingFn_def]
  simp only [Set.mem_univ, Finset.filter_true, Nat.card_Icc]
  omega

/-- Monotonicity of `countingFn` in the upper endpoint $x \in \mathbb{R}$. -/
@[gcongr]
lemma countingFn_mono (A : Set ℕ) {x y : ℝ} (hxy : x ≤ y) :
    countingFn A x ≤ countingFn A y := by
  classical
  simp only [countingFn_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_mono hxy)⟩, hn.2⟩

/-- Monotonicity of `countingFn` under set inclusion $A \subseteq B$. -/
@[gcongr]
lemma countingFn_subset {A B : Set ℕ} (hAB : A ⊆ B) (x : ℝ) :
    countingFn A x ≤ countingFn B x := by
  classical
  simp only [countingFn_def]
  exact Finset.card_le_card fun n hn ↦ by
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hAB hn.2⟩

/-- The counting function never exceeds $\lfloor x \rfloor_+$. -/
lemma countingFn_le_floor (A : Set ℕ) (x : ℝ) : countingFn A x ≤ ⌊x⌋₊ :=
  (countingFn_subset (Set.subset_univ A) x).trans_eq (countingFn_univ x)

/-- Real-cast upper bound `(countingFn A x : ℝ) ≤ x` for all $x \ge 0$. -/
lemma countingFn_cast_le_of_nonneg (A : Set ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (countingFn A x : ℝ) ≤ x :=
  le_trans (Nat.cast_le.mpr (countingFn_le_floor A x)) (Nat.floor_le hx)

/-- Finite-union subadditivity of `countingFn`. -/
lemma countingFn_union_le (A B : Set ℕ) (x : ℝ) :
    countingFn (A ∪ B) x ≤ countingFn A x + countingFn B x := by
  classical
  simp only [countingFn_def]
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A ∪ B) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A) ∪ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ B) := by
    intro n hn
    simp only [Finset.mem_filter, Set.mem_union, Finset.mem_union] at hn ⊢
    tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Additivity of `countingFn` on disjoint subsets of $\mathbb{N}$. -/
lemma countingFn_disjoint_union {A B : Set ℕ} (hAB : Disjoint A B) (x : ℝ) :
    countingFn (A ∪ B) x = countingFn A x + countingFn B x := by
  classical
  simp only [countingFn_def]
  have heq : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A ∪ B) =
      (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A) ∪ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ B) := by
    ext n
    simp only [Finset.mem_filter, Set.mem_union, Finset.mem_union]
    tauto
  have hdisj : Disjoint ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A))
      ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ B)) := by
    rw [Finset.disjoint_left]
    intro n hnA hnB
    simp only [Finset.mem_filter] at hnA hnB
    exact Set.disjoint_left.mp hAB hnA.2 hnB.2
  rw [heq, Finset.card_union_of_disjoint hdisj]

/-- The singleton $\{0\}$ has counting function $0$ everywhere because counting starts at $1$. -/
lemma countingFn_singleton_zero (x : ℝ) : countingFn {0} x = 0 := by
  classical
  rw [countingFn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  rw [Finset.mem_Icc] at hn
  simp only [Set.mem_singleton_iff]
  omega

/-- Exact closed form for the counting function of the even natural numbers:
$\mathcal{E}(x) = \lfloor x \rfloor_+ / 2$. -/
lemma countingFn_even_eq (x : ℝ) : countingFn {n : ℕ | Even n} x = ⌊x⌋₊ / 2 := by
  classical
  rw [countingFn_def]
  have hcard : ∀ N : ℕ, ((Finset.Icc 1 N).filter (· ∈ {n : ℕ | Even n})).card = N / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hinsert : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc]
        omega
      rw [hinsert, Finset.filter_insert]
      by_cases hev : Even (N + 1)
      · have hmod : (N + 1) % 2 = 0 := Nat.even_iff.mp hev
        have hmem : N + 1 ∈ {n : ℕ | Even n} := hev
        have hnotf : N + 1 ∉ (Finset.Icc 1 N).filter (· ∈ {n : ℕ | Even n}) :=
          fun h ↦ hnot (Finset.mem_filter.mp h).1
        simp only [hmem, ↓reduceIte, Finset.card_insert_of_notMem hnotf, ih]
        omega
      · have hmod : (N + 1) % 2 ≠ 0 := fun h ↦ hev (Nat.even_iff.mpr h)
        have hmem : N + 1 ∉ {n : ℕ | Even n} := hev
        simp only [hmem, ↓reduceIte, ih]
        omega
  exact hcard ⌊x⌋₊

/-- Intended-domain witness: there are $2$ positive even integers in $[1, 4]$ (excluding $0$). -/
theorem countingFn_even_four : countingFn {n : ℕ | Even n} 4 = 2 := by
  rw [countingFn_even_eq]
  norm_num

/-- Boundary witness: `countingFn` vanishes at negative real cutoffs. -/
theorem countingFn_even_neg_three : countingFn {n : ℕ | Even n} (-3) = 0 :=
  countingFn_of_lt_one _ (by norm_num)

/-- Intended-domain witness: there are $3$ primes in $[1, 5]$, namely $2, 3, 5$. -/
theorem countingFn_prime_five : countingFn {p : ℕ | p.Prime} 5 = 3 := by
  classical
  rw [countingFn_def]
  have hf : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  rw [hf]
  decide

/-! ### The $c$-condition -/

/-- A subset $B \subseteq \mathbb{N}$ satisfies the $c$-condition if there exist constants
$0 < c < 1$ and $C > 0$ such that $C \cdot B(x) \le B(cx)$ for all sufficiently large
$x \in \mathbb{R}$. -/
def SatisfiesCCondition (B : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℝ in Filter.atTop, C * (countingFn B x : ℝ) ≤ (countingFn B (c * x) : ℝ)

/-- Unfolding characterization of `SatisfiesCCondition`. -/
@[simp, grind =]
lemma satisfiesCCondition_iff (B : Set ℕ) :
    SatisfiesCCondition B ↔
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ᶠ x : ℝ in Filter.atTop, C * (countingFn B x : ℝ) ≤ (countingFn B (c * x) : ℝ) :=
  Iff.rfl

/-- Intended-domain positive witness: the even natural numbers satisfy the $c$-condition
(with $c = 1/2$ and $C = 1/3$). -/
theorem satisfiesCCondition_even : SatisfiesCCondition {n : ℕ | Even n} := by
  refine ⟨1 / 2, by norm_num, by norm_num, 1 / 3, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨4, fun x hx ↦ ?_⟩
  rw [countingFn_even_eq, countingFn_even_eq]
  have h4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hhalf : ⌊x⌋₊ / 2 ≤ ⌊(1 / 2 : ℝ) * x⌋₊ := by
    refine Nat.le_floor ?_
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hdiv : ((⌊x⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / 2 := by
      have hnat : 2 * (⌊x⌋₊ / 2) ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ 2
      have hreal : (2 : ℝ) * ((⌊x⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  have hdiv4 : ⌊x⌋₊ / 4 ≤ ⌊(1 / 2 : ℝ) * x⌋₊ / 2 := by
    calc ⌊x⌋₊ / 4 = (⌊x⌋₊ / 2) / 2 := by omega
      _ ≤ ⌊(1 / 2 : ℝ) * x⌋₊ / 2 := Nat.div_le_div_right hhalf
  have hnat_ineq : ⌊x⌋₊ / 2 ≤ 3 * (⌊x⌋₊ / 4) := by omega
  have hreal_ineq : ((⌊x⌋₊ / 2 : ℕ) : ℝ) ≤ 3 * ((⌊x⌋₊ / 4 : ℕ) : ℝ) := by
    exact_mod_cast hnat_ineq
  have hcast4 : ((⌊x⌋₊ / 4 : ℕ) : ℝ) ≤ ((⌊(1 / 2 : ℝ) * x⌋₊ / 2 : ℕ) : ℝ) := by
    exact_mod_cast hdiv4
  linarith

/-- An infinite subset of $\mathbb{N}$ supported on widely separated spikes
$\bigcup_{k \ge 1} [2^{k^3}, 2^{k^3} + 2^{k^2})$, used to refute the $c$-condition. -/
def sparseSpikeSet : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ 2 ^ (k ^ 3) ≤ n ∧ n < 2 ^ (k ^ 3) + 2 ^ (k ^ 2)}

/-- Membership characterization for `sparseSpikeSet`. -/
lemma mem_sparseSpikeSet_iff {n : ℕ} :
    n ∈ sparseSpikeSet ↔
      ∃ k : ℕ, 1 ≤ k ∧ 2 ^ (k ^ 3) ≤ n ∧ n < 2 ^ (k ^ 3) + 2 ^ (k ^ 2) :=
  Iff.rfl

/-- `sparseSpikeSet` is infinite. -/
theorem sparseSpikeSet_infinite : sparseSpikeSet.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  refine ⟨2 ^ ((N + 1) ^ 3), ⟨N + 1, by omega, le_rfl, ?_⟩, ?_⟩
  · exact Nat.lt_add_of_pos_right (Nat.pow_pos two_pos)
  · have hpow : N + 1 ≤ (N + 1) ^ 3 :=
      Nat.le_self_pow (by omega) (N + 1)
    have hlt : N < N + 1 := Nat.lt_succ_self N
    exact lt_of_lt_of_le (lt_trans hlt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right two_pos hpow)

private lemma two_mul_sub_one_add_sub_one_sq {k : ℕ} (hk : 1 ≤ k) :
    (2 * k - 1) + (k - 1) ^ 2 = k ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  simp only [Nat.add_sub_cancel, h1]
  ring

/-- `sparseSpikeSet` fails the $c$-condition because for every $c \in (0, 1)$,
the ratio $B(c x_k) / B(x_k) \to 0$ along $x_k = 2^{k^3} + 2^{k^2}$. -/
theorem not_satisfiesCCondition_sparseSpikeSet : ¬ SatisfiesCCondition sparseSpikeSet := by
  classical
  rintro ⟨c, hc0, hc1, C, hC0, hev⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let k : ℕ := max 2 (Nat.ceil (max (c / (1 - c)) (max (1 / C) M)) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := by omega
  have hceil_lt : max (c / (1 - c)) (max (1 / C) M) < (k : ℝ) := by
    have hle : (Nat.ceil (max (c / (1 - c)) (max (1 / C) M)) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast le_max_right 2 _
    linarith [Nat.le_ceil (max (c / (1 - c)) (max (1 / C) M))]
  have hk_c : c / (1 - c) < (k : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hceil_lt
  have hk_C : 1 / C < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hceil_lt
  have hk_M : M < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hceil_lt
  let a : ℕ := 2 ^ (k ^ 3)
  let b : ℕ := 2 ^ (k ^ 2)
  let x : ℝ := ((a + b : ℕ) : ℝ)
  have hkx : (k : ℝ) ≤ x := by
    have hk_le_k3 : k ≤ k ^ 3 := Nat.le_self_pow (by omega) k
    have hk_le_a : k ≤ a :=
      le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right two_pos hk_le_k3)
    have hk_le_ab : k ≤ a + b := le_trans hk_le_a (Nat.le_add_right a b)
    dsimp only [x]
    exact_mod_cast hk_le_ab
  have hMx : M ≤ x := le_trans (le_of_lt hk_M) hkx
  have hmain := hM x hMx
  have hlower : b ≤ countingFn sparseSpikeSet x := by
    rw [countingFn_def]
    have hsub : Finset.Ico a (a + b) ⊆
        (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ sparseSpikeSet) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      have ha1 : 1 ≤ a := Nat.one_le_pow _ 2 two_pos
      have hx_floor : ⌊x⌋₊ = a + b := Nat.floor_natCast (a + b)
      exact ⟨⟨ha1.trans hn.1, hx_floor ▸ le_of_lt hn.2⟩, ⟨k, hk1, hn.1, hn.2⟩⟩
    simpa [Nat.card_Ico] using Finset.card_le_card hsub
  have hcx_lt_a : c * x < (a : ℝ) := by
    have hexp : k ^ 2 + k ≤ k ^ 3 := by nlinarith
    have hpow_le : b * 2 ^ k ≤ a := by
      calc b * 2 ^ k = 2 ^ (k ^ 2 + k) := by simp [b, pow_add]
        _ ≤ 2 ^ (k ^ 3) := Nat.pow_le_pow_right two_pos hexp
    have hbk_lt_a : b * k < a :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self
        (Nat.pow_pos two_pos)) hpow_le
    have hbk_lt_aR : (b : ℝ) * (k : ℝ) < (a : ℝ) := by exact_mod_cast hbk_lt_a
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have hck : c < (1 - c) * (k : ℝ) := (div_lt_iff₀' h1c).mp hk_c
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have hcb : c * (b : ℝ) < (1 - c) * ((b : ℝ) * (k : ℝ)) := by nlinarith
    have hca : c * (b : ℝ) < (1 - c) * (a : ℝ) :=
      lt_trans hcb (mul_lt_mul_of_pos_left hbk_lt_aR h1c)
    have hx_eq : x = (a : ℝ) + (b : ℝ) := by push_cast [x]; rfl
    rw [hx_eq]
    linarith
  have hfloor_cx : ⌊c * x⌋₊ < a := by
    have hcx_nonneg : 0 ≤ c * x := by positivity
    exact_mod_cast lt_of_le_of_lt (Nat.floor_le hcx_nonneg) hcx_lt_a
  have hupper_nat : k * countingFn sparseSpikeSet (c * x) ≤ b := by
    rw [countingFn_def]
    have hsub : (Finset.Icc 1 ⌊c * x⌋₊).filter (· ∈ sparseSpikeSet) ⊆
        (Finset.Ico 1 k).biUnion fun j ↦ Finset.Ico (2 ^ (j ^ 3)) (2 ^ (j ^ 3) + 2 ^ (j ^ 2)) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨j, hj1, hj_lo, hj_hi⟩
      have hpow_lt : 2 ^ (j ^ 3) < 2 ^ (k ^ 3) := lt_of_le_of_lt hj_lo (hn.1.2.trans_lt hfloor_cx)
      have hj3_lt : j ^ 3 < k ^ 3 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
      have hj_lt : j < k := by
        by_contra hge
        exact absurd hj3_lt (not_lt_of_ge (Nat.pow_le_pow_left (not_lt.mp hge) 3))
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj_lt⟩,
        Finset.mem_Ico.mpr ⟨hj_lo, hj_hi⟩⟩
    have hcard_sum : ((Finset.Icc 1 ⌊c * x⌋₊).filter (· ∈ sparseSpikeSet)).card ≤
        (k - 1) * 2 ^ ((k - 1) ^ 2) := by
      calc ((Finset.Icc 1 ⌊c * x⌋₊).filter (· ∈ sparseSpikeSet)).card
          ≤ ((Finset.Ico 1 k).biUnion
              fun j ↦ Finset.Ico (2 ^ (j ^ 3)) (2 ^ (j ^ 3) + 2 ^ (j ^ 2))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.Ico 1 k, (Finset.Ico (2 ^ (j ^ 3)) (2 ^ (j ^ 3) + 2 ^ (j ^ 2))).card :=
            Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.Ico 1 k, 2 ^ (j ^ 2) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Nat.card_Ico]
        _ ≤ ∑ _j ∈ Finset.Ico 1 k, 2 ^ ((k - 1) ^ 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjk : j ≤ k - 1 := by
              rw [Finset.mem_Ico] at hj
              omega
            exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left hjk 2)
        _ = (k - 1) * 2 ^ ((k - 1) ^ 2) := by
            simp [Nat.card_Ico]
    have hk_pow : k * (k - 1) ≤ 2 ^ (2 * k - 1) := by
      have h1 : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
      have h2 : k - 1 ≤ 2 ^ (k - 1) := le_of_lt Nat.lt_two_pow_self
      calc k * (k - 1) ≤ 2 ^ k * 2 ^ (k - 1) := Nat.mul_le_mul h1 h2
        _ = 2 ^ (k + (k - 1)) := (pow_add 2 k (k - 1)).symm
        _ = 2 ^ (2 * k - 1) := by congr 1; omega
    have hexp_eq : (2 * k - 1) + (k - 1) ^ 2 = k ^ 2 :=
      two_mul_sub_one_add_sub_one_sq hk1
    calc k * ((Finset.Icc 1 ⌊c * x⌋₊).filter (· ∈ sparseSpikeSet)).card
        ≤ k * ((k - 1) * 2 ^ ((k - 1) ^ 2)) := Nat.mul_le_mul_left k hcard_sum
      _ = (k * (k - 1)) * 2 ^ ((k - 1) ^ 2) := by ring
      _ ≤ 2 ^ (2 * k - 1) * 2 ^ ((k - 1) ^ 2) := Nat.mul_le_mul_right _ hk_pow
      _ = b := by
          rw [← pow_add, hexp_eq]
  have hupper_real :
      (k : ℝ) * (countingFn sparseSpikeSet (c * x) : ℝ) ≤ (countingFn sparseSpikeSet x : ℝ) := by
    have h1 : (k : ℝ) * (countingFn sparseSpikeSet (c * x) : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast hupper_nat
    have h2 : (b : ℝ) ≤ (countingFn sparseSpikeSet x : ℝ) := by
      exact_mod_cast hlower
    exact h1.trans h2
  have hCk_gt : 1 < C * (k : ℝ) := (div_lt_iff₀' hC0).mp hk_C
  have hcount_pos : (0 : ℝ) < (countingFn sparseSpikeSet x : ℝ) := by
    have hb1 : 1 ≤ b := Nat.one_le_pow _ 2 two_pos
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hb1.trans hlower)
  have hlt : (countingFn sparseSpikeSet x : ℝ) <
      (C * (k : ℝ)) * (countingFn sparseSpikeSet x : ℝ) :=
    lt_mul_of_one_lt_left hcount_pos hCk_gt
  have hle : (C * (k : ℝ)) * (countingFn sparseSpikeSet x : ℝ) ≤
      (countingFn sparseSpikeSet x : ℝ) := by
    calc (C * (k : ℝ)) * (countingFn sparseSpikeSet x : ℝ)
        = (k : ℝ) * (C * (countingFn sparseSpikeSet x : ℝ)) := by ring
      _ ≤ (k : ℝ) * (countingFn sparseSpikeSet (c * x) : ℝ) :=
          mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg k)
      _ ≤ (countingFn sparseSpikeSet x : ℝ) := hupper_real
  exact absurd (hlt.trans_le hle) (lt_irrefl _)

/-- Negative witness: there exists an infinite subset of $\mathbb{N}$ failing the $c$-condition. -/
theorem exists_not_satisfiesCCondition : ∃ B : Set ℕ, ¬ SatisfiesCCondition B :=
  ⟨sparseSpikeSet, not_satisfiesCCondition_sparseSpikeSet⟩

/-! ### Romanoff sumset -/

/-- The Romanoff sumset $\mathcal{S} = \{p + b : p \in \mathcal{P}, b \in \mathcal{B}\}$ associated
to a subset $B \subseteq \mathbb{N}$. -/
def sumset (B : Set ℕ) : Set ℕ :=
  {n : ℕ | ∃ p b : ℕ, p.Prime ∧ b ∈ B ∧ n = p + b}

/-- Membership characterization for `sumset`. -/
@[simp, grind =]
lemma mem_sumset_iff {B : Set ℕ} {n : ℕ} :
    n ∈ sumset B ↔ ∃ p b : ℕ, p.Prime ∧ b ∈ B ∧ n = p + b :=
  Iff.rfl

/-- The sumset of the empty set is empty. -/
@[simp, grind =]
lemma sumset_empty : sumset ∅ = ∅ := by
  ext n
  simp [mem_sumset_iff]

/-- Monotonicity of `sumset` under set inclusion $B_1 \subseteq B_2$. -/
@[gcongr]
lemma sumset_mono {B₁ B₂ : Set ℕ} (hB : B₁ ⊆ B₂) : sumset B₁ ⊆ sumset B₂ := by
  rintro n ⟨p, b, hp, hb, rfl⟩
  exact ⟨p, b, hp, hB hb, rfl⟩

/-- Every element of `sumset B` is at least $2$ (since every prime is at least $2$). -/
lemma two_le_of_mem_sumset {B : Set ℕ} {n : ℕ} (hn : n ∈ sumset B) : 2 ≤ n := by
  rcases hn with ⟨p, _, hp, _, rfl⟩
  exact le_trans hp.two_le (Nat.le_add_right p _)

/-- No natural number strictly less than $2$ lies in `sumset B`. -/
lemma not_mem_sumset_of_lt_two {B : Set ℕ} {n : ℕ} (hn : n < 2) : n ∉ sumset B :=
  fun h ↦ absurd (two_le_of_mem_sumset h) (not_le_of_gt hn)

/-- Finite-cardinality formula for the sumset counting function $\mathcal{S}(x)$ matching
$\#\{n \le x : n = p + b, p \in \mathcal{P}, b \in \mathcal{B}\}$. -/
lemma countingFn_sumset_eq_card (B : Set ℕ)
    [DecidablePred fun n ↦ ∃ p b : ℕ, p.Prime ∧ b ∈ B ∧ n = p + b] (x : ℝ) :
    countingFn (sumset B) x =
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ ∃ p b : ℕ, p.Prime ∧ b ∈ B ∧ n = p + b).card := by
  classical
  rw [countingFn_def]
  refine congrArg Finset.card (Finset.filter_congr fun n _ ↦ ?_)
  exact mem_sumset_iff

/-- Intended-domain witness: $5 = 3 + 2 \in \mathrm{sumset}(\{2\})$. -/
theorem five_mem_sumset_singleton_two : 5 ∈ sumset {2} :=
  ⟨3, 2, by norm_num, rfl, rfl⟩

/-- Intended-domain witness: the sumset of $\{0\}$ is the set of prime numbers. -/
theorem sumset_singleton_zero : sumset {0} = {p : ℕ | p.Prime} := by
  ext n
  simp [mem_sumset_iff]

/-! ### Yang–Chen Problems 1 and 2 -/

/-- **Problem 1 of Yang and Chen** (`\label{p1}` in `arXiv:2403.12874`): there exist $\alpha > 0$
and a subset $B \subseteq \mathbb{N}$ satisfying the $c$-condition such that
$\mathcal{B}(x) \gg x^{\alpha}$ and $\mathcal{S}(x) \ll x / \log\log x$. -/
def YangChenProblem1 : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∃ B : Set ℕ, SatisfiesCCondition B ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop, C * x ^ α ≤ (countingFn B x : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      (countingFn (sumset B) x : ℝ) ≤ C * (x / Real.log (Real.log x)))

/-- Unfolding characterization of `YangChenProblem1`. -/
@[simp, grind =]
lemma yangChenProblem1_iff :
    YangChenProblem1 ↔
      ∃ α : ℝ, 0 < α ∧ ∃ B : Set ℕ, SatisfiesCCondition B ∧
        (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop, C * x ^ α ≤ (countingFn B x : ℝ)) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
          (countingFn (sumset B) x : ℝ) ≤ C * (x / Real.log (Real.log x))) :=
  Iff.rfl

/-- A subset $A \subseteq \mathbb{N}$ has positive lower asymptotic density if there exists a
constant $c > 0$ such that $c x \le \mathcal{A}(x)$ for all sufficiently large
$x \in \mathbb{R}$. -/
def hasPositiveLowerDensity (A : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in Filter.atTop, c * x ≤ (countingFn A x : ℝ)

/-- Unfolding characterization of `hasPositiveLowerDensity`. -/
@[simp, grind =]
lemma hasPositiveLowerDensity_iff (A : Set ℕ) :
    hasPositiveLowerDensity A ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in Filter.atTop, c * x ≤ (countingFn A x : ℝ) :=
  Iff.rfl

/-- Monotonicity of `hasPositiveLowerDensity` under set inclusion $A \subseteq B$. -/
lemma hasPositiveLowerDensity_mono {A B : Set ℕ} (hAB : A ⊆ B)
    (hA : hasPositiveLowerDensity A) : hasPositiveLowerDensity B := by
  rcases hA with ⟨c, hc0, hev⟩
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hev] with x hx
  exact hx.trans (Nat.cast_le.mpr (countingFn_subset hAB x))

/-- Positive witness: the even natural numbers have positive lower asymptotic density. -/
theorem hasPositiveLowerDensity_even : hasPositiveLowerDensity {n : ℕ | Even n} := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨4, fun x hx ↦ ?_⟩
  rw [countingFn_even_eq]
  have h4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hnat : ⌊x⌋₊ + 1 ≤ 4 * (⌊x⌋₊ / 2) := by omega
  have hreal : (⌊x⌋₊ : ℝ) + 1 ≤ 4 * ((⌊x⌋₊ / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  linarith

/-- Negative witness: the empty set does not have positive lower asymptotic density. -/
theorem not_hasPositiveLowerDensity_empty : ¬ hasPositiveLowerDensity ∅ := by
  rintro ⟨c, hc0, hev⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  have hx := hM (max 1 M) (le_max_right 1 M)
  simp only [countingFn_empty, Nat.cast_zero] at hx
  have hpos : 0 < c * max 1 M := mul_pos hc0 (lt_of_lt_of_le zero_lt_one (le_max_left 1 M))
  exact absurd (lt_of_lt_of_le hpos hx) (lt_irrefl _)

/-- **Problem 2 of Yang and Chen** (`\label{p2}` in `arXiv:2403.12874`): there exists a positive
integer $k$ such that the set of integers representable as $p + \sum_{i=1}^{k} 2^{m_i^2}$ with
$p \in \mathcal{P}$ and $m_i \in \mathbb{N}$ has positive lower density. -/
def YangChenProblem2 : Prop :=
  ∃ k : ℕ, 0 < k ∧
    hasPositiveLowerDensity
      {n : ℕ | ∃ (p : ℕ) (m : Fin k → ℕ), p.Prime ∧ n = p + ∑ i : Fin k, 2 ^ (m i ^ 2)}

/-- Unfolding characterization of `YangChenProblem2`. -/
@[simp, grind =]
lemma yangChenProblem2_iff :
    YangChenProblem2 ↔
      ∃ k : ℕ, 0 < k ∧
        hasPositiveLowerDensity
          {n : ℕ | ∃ (p : ℕ) (m : Fin k → ℕ), p.Prime ∧ n = p + ∑ i : Fin k, 2 ^ (m i ^ 2)} :=
  Iff.rfl

end Papers.arxiv_2403_12874
