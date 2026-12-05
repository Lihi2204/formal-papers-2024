module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonardo N. Coregliano, Jarosław Swaczyna, and Agnieszka Widz, "How to Get the Random Graph with
Non-Uniform Probabilities?", arXiv:2405.16142, https://arxiv.org/abs/2405.16142, published in
The Electronic Journal of Combinatorics (2025), https://doi.org/10.37236/12960. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Analytical Preliminaries for Non-Uniform Random Graphs

This module proves the sequence-splitting, product-series divergence, and index-assignment
preliminaries used in the characterization of probability sequences that almost surely generate
the countable Rado graph, together with the standard `1 / log (n + 3)` example.

## Main declarations

- `ProbabilityTheory.not_summable_prod_mul_add_of_antitone`:
  if `a : ℕ → ℝ` is antitone and nonnegative with `∑ n, a n ^ k` divergent, then
  `∑ m, ∏ i < k, a (m * k + i)` also diverges.
- `ProbabilityTheory.exists_split_subseq_not_summable_pow`:
  any nonnegative sequence `a : ℕ → ℝ` whose `k`-th power series diverges for every `k : ℕ`
  partitions into strictly increasing subsequences `s i k` whose `k`-th power series diverge.
- `ProbabilityTheory.exists_equiv_antitone_of_tendsto_zero`:
  any strictly positive real sequence tending to `0` can be permuted into an antitone sequence.
- `ProbabilityTheory.RadoIndexSet`, `ProbabilityTheory.radoTerm`, and
  `ProbabilityTheory.exists_inj_radoIndexSet_not_summable`:
  construction of a coinfinite-range injection `f : RadoIndexSet → ℕ` such that the product series
  `∑ n, radoTerm p f k m n` diverges for all `k m : ℕ`.
- `ProbabilityTheory.tsum_ofReal_eq_top_of_not_summable`:
  bridge from divergence of a nonnegative real series to `∑' n, ENNReal.ofReal (u n) = ⊤`.
- `ProbabilityTheory.invLogShiftSeq` and its properties (`invLogShiftSeq_mem_Icc`,
  `tendsto_invLogShiftSeq_zero`, `not_summable_invLogShiftSeq_pow`,
  `not_summable_one_sub_invLogShiftSeq_pow`): the standard example `n ↦ 1 / Real.log (n + 3)`.

## Source correspondence

- `\label{LemMult}`: `ProbabilityTheory.not_summable_prod_mul_add_of_antitone`
- `\label{LemR}`: `ProbabilityTheory.exists_split_subseq_not_summable_pow`
- `\label{LemM}`: `ProbabilityTheory.RadoIndexSet`, `ProbabilityTheory.radoTerm`,
  `ProbabilityTheory.exists_inj_radoIndexSet_not_summable`
- Standard example `p_n = 1 / log(n + 3)`: `ProbabilityTheory.invLogShiftSeq` and
  `ProbabilityTheory.not_summable_invLogShiftSeq_pow` /
  `ProbabilityTheory.not_summable_one_sub_invLogShiftSeq_pow`

-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2405_16142

namespace ProbabilityTheory

/-! ### Non-summability of block products (`\label{LemMult}`) -/

/-- If `a : ℕ → ℝ` is antitone and nonnegative and `∑ n, (a n) ^ k` diverges, then the series of
consecutive `k`-fold products `∑ m, ∏ i ∈ Finset.range k, a (m * k + i)` also diverges. -/
theorem not_summable_prod_mul_add_of_antitone {a : ℕ → ℝ} {k : ℕ}
    (ha : Antitone a) (ha0 : ∀ n, 0 ≤ a n)
    (hsum : ¬ Summable (fun n ↦ (a n) ^ k)) :
    ¬ Summable (fun m ↦ ∏ i ∈ Finset.range k, a (m * k + i)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Finset.range_zero, Finset.prod_empty]
    intro h
    have h0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := h.tendsto_atTop_zero
    have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    norm_num at h1
  · have : NeZero k := ⟨hk0⟩
    intro hprod
    have hshift : Summable (fun m ↦ (a ((m + 1) * k)) ^ k) := by
      refine hprod.of_nonneg_of_le (fun m ↦ pow_nonneg (ha0 _) _) (fun m ↦ ?_)
      calc
        (a ((m + 1) * k)) ^ k
            = ∏ _i ∈ Finset.range k, a ((m + 1) * k) := by
              rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range k, a (m * k + i) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ ha0 _) fun i hi ↦ ?_
              have hik : i < k := Finset.mem_range.mp hi
              exact ha (by nlinarith)
    have hmul : Summable (fun m ↦ (a (m * k)) ^ k) :=
      (summable_nat_add_iff (f := fun m ↦ (a (m * k)) ^ k) 1).mp hshift
    have hprod_sum : Summable (fun p : ℕ × Fin k ↦ (a (p.1 * k)) ^ k) := by
      rw [summable_prod_of_nonneg (fun p ↦ pow_nonneg (ha0 _) _)]
      refine ⟨fun m ↦ (hasSum_fintype _).summable, ?_⟩
      simpa [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using hmul.mul_left (k : ℝ)
    have hb : Summable (fun n ↦ (a ((n / k) * k)) ^ k) := by
      have heq : (fun n ↦ (a ((n / k) * k)) ^ k) =
          (fun p : ℕ × Fin k ↦ (a (p.1 * k)) ^ k) ∘ (Nat.divModEquiv k) := by
        ext n
        simp [Nat.divModEquiv]
      rw [heq]
      exact (Nat.divModEquiv k).summable_iff.mpr hprod_sum
    refine hsum (hb.of_nonneg_of_le (fun n ↦ pow_nonneg (ha0 _) _) (fun n ↦ ?_))
    exact pow_le_pow_left₀ (ha0 _) (ha (Nat.div_mul_le_self n k)) k

/-! ### Splitting into infinitely many divergent subsequences (`\label{LemR}`) -/

private lemma exists_Ico_sum_ge_one {a : ℕ → ℝ} {k : ℕ} (ha0 : ∀ n, 0 ≤ a n)
    (hsum : ¬ Summable (fun n ↦ (a n) ^ k)) (M : ℕ) :
    ∃ N > M, (1 : ℝ) ≤ ∑ n ∈ Finset.Ico M N, (a n) ^ k := by
  have htail : ¬ Summable (fun j ↦ (a (j + M)) ^ k) := by
    intro h
    exact hsum ((summable_nat_add_iff (f := fun n ↦ (a n) ^ k) M).mp h)
  have htend : Tendsto (fun m ↦ ∑ j ∈ Finset.range m, (a (j + M)) ^ k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ pow_nonneg (ha0 _) _)).mp htail
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp htend 1).exists
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hm
    norm_num at hm
  · refine ⟨M + m, by omega, ?_⟩
    have hsum_eq : ∑ n ∈ Finset.Ico M (M + m), (a n) ^ k =
        ∑ j ∈ Finset.range m, (a (j + M)) ^ k := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    linarith

/-- Any nonnegative sequence `a : ℕ → ℝ` whose `k`-th power series diverges for every `k : ℕ`
can be partitioned into a double family of strictly increasing subsequences `s i k` whose `k`-th
power series all diverge. -/
theorem exists_split_subseq_not_summable_pow {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hsum : ∀ k : ℕ, ¬ Summable (fun n ↦ (a n) ^ k)) :
    ∃ s : ℕ → ℕ → ℕ → ℕ,
      Function.Bijective (fun p : ℕ × ℕ × ℕ ↦ s p.1 p.2.1 p.2.2) ∧
      (∀ i k, StrictMono (s i k)) ∧
      ∀ i k, ¬ Summable (fun l ↦ (a (s i k l)) ^ k) := by
  classical
  let e : ℕ → ℕ × ℕ := fun m ↦ Nat.unpair (Nat.unpair m).1
  let next : ℕ → ℕ → ℕ := fun m M ↦
    Classical.choose (exists_Ico_sum_ge_one ha0 (hsum (e m).2) M)
  have hnext : ∀ m M, next m M > M ∧
      (1 : ℝ) ≤ ∑ n ∈ Finset.Ico M (next m M), (a n) ^ (e m).2 :=
    fun m M ↦ Classical.choose_spec (exists_Ico_sum_ge_one ha0 (hsum (e m).2) M)
  let N : ℕ → ℕ := Nat.rec 0 (fun m cur ↦ next m cur)
  have hN0 : N 0 = 0 := rfl
  have hN_step : ∀ m, N m < N (m + 1) := fun m ↦ (hnext m (N m)).1
  have hN_sum : ∀ m, (1 : ℝ) ≤ ∑ n ∈ Finset.Ico (N m) (N (m + 1)), (a n) ^ (e m).2 :=
    fun m ↦ (hnext m (N m)).2
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ hN_step
  have hN_ge : ∀ m, m ≤ N m := hN_strict.id_le
  have hblock_exists : ∀ n, ∃ m, n ∈ Set.Ico (N m) (N (m + 1)) := by
    intro n
    have hex : ∃ m, n < N (m + 1) := ⟨n, lt_of_le_of_lt (hN_ge n) (hN_step n)⟩
    let m := Nat.find hex
    have hm_lt : n < N (m + 1) := Nat.find_spec hex
    have hm_le : N m ≤ n := by
      by_cases hm0 : m = 0
      · simp [hm0, hN0]
      · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hnot : ¬ (n < N (m' + 1)) :=
          Nat.find_min hex (show m' < m by rw [hm']; exact Nat.lt_succ_self m')
        rw [hm', Nat.succ_eq_add_one]
        omega
    exact ⟨m, hm_le, hm_lt⟩
  have hblock_unique : ∀ {n m₁ m₂},
      n ∈ Set.Ico (N m₁) (N (m₁ + 1)) → n ∈ Set.Ico (N m₂) (N (m₂ + 1)) → m₁ = m₂ := by
    intro n m₁ m₂ h₁ h₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : N (m₁ + 1) ≤ N m₂ := hN_strict.monotone (Nat.succ_le_of_lt hlt)
      have h1_lt : n < N (m₁ + 1) := h₁.2
      have h2_ge : N m₂ ≤ n := h₂.1
      omega
    · have hle : N (m₂ + 1) ≤ N m₁ := hN_strict.monotone (Nat.succ_le_of_lt hgt)
      have h2_lt : n < N (m₂ + 1) := h₂.2
      have h1_ge : N m₁ ≤ n := h₁.1
      omega
  let S : ℕ → ℕ → Set ℕ := fun i k ↦
    ⋃ m ∈ {m : ℕ | e m = (i, k)}, Set.Ico (N m) (N (m + 1))
  have hS_inf : ∀ i k, (S i k).Infinite := by
    intro i k
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    let m := Nat.pair (Nat.pair i k) (B + 1)
    have hem : e m = (i, k) := by
      simp [e, m, Nat.unpair_pair]
    have hmem : N m ∈ S i k :=
      Set.mem_biUnion hem ⟨le_rfl, hN_step m⟩
    have hNm_le : N m ≤ B := hB hmem
    have hB_lt : B + 1 ≤ m := Nat.right_le_pair _ _
    have hm_le : m ≤ N m := hN_ge m
    omega
  let s : ℕ → ℕ → ℕ → ℕ := fun i k ↦ Nat.nth (· ∈ S i k)
  have hs_strict : ∀ i k, StrictMono (s i k) := fun i k ↦ Nat.nth_strictMono (hS_inf i k)
  have hs_range : ∀ i k, Set.range (s i k) = S i k := fun i k ↦
    Nat.range_nth_of_infinite (hS_inf i k)
  refine ⟨s, ?_, hs_strict, ?_⟩
  · constructor
    · rintro ⟨i₁, k₁, l₁⟩ ⟨i₂, k₂, l₂⟩ heq
      have h1 : s i₁ k₁ l₁ ∈ S i₁ k₁ := Nat.nth_mem_of_infinite (hS_inf i₁ k₁) l₁
      have h2 : s i₂ k₂ l₂ ∈ S i₂ k₂ := Nat.nth_mem_of_infinite (hS_inf i₂ k₂) l₂
      change s i₁ k₁ l₁ = s i₂ k₂ l₂ at heq
      rw [heq] at h1
      rcases Set.mem_iUnion₂.mp h1 with ⟨m₁, hm₁, hn₁⟩
      rcases Set.mem_iUnion₂.mp h2 with ⟨m₂, hm₂, hn₂⟩
      have hm : m₁ = m₂ := hblock_unique hn₁ hn₂
      subst hm
      have hik : (i₁, k₁) = (i₂, k₂) := hm₁.symm.trans hm₂
      have hi : i₁ = i₂ := congrArg Prod.fst hik
      have hk : k₁ = k₂ := congrArg Prod.snd hik
      subst hi
      subst hk
      have hl : l₁ = l₂ := (hs_strict i₁ k₁).injective heq
      subst hl
      rfl
    · intro n
      obtain ⟨m, hmn⟩ := hblock_exists n
      have hnS : n ∈ S (e m).1 (e m).2 := Set.mem_biUnion rfl hmn
      rw [← hs_range] at hnS
      obtain ⟨l, hl⟩ := hnS
      exact ⟨((e m).1, (e m).2, l), hl⟩
  · intro i k hsum_s
    have hsum_bd : ∀ M : ℕ,
        (M : ℝ) ≤ ∑' l, (a (s i k l)) ^ k := by
      intro M
      let ms : Finset ℕ := (Finset.range M).image (fun j ↦ Nat.pair (Nat.pair i k) j)
      have hcard_ms : ms.card = M := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range M
        · intro j₁ j₂ h
          exact (Nat.pair_eq_pair.mp h).2
      let U : Finset ℕ := ms.biUnion (fun m ↦ Finset.Ico (N m) (N (m + 1)))
      have hdisj : (ms : Set ℕ).PairwiseDisjoint (fun m ↦ Finset.Ico (N m) (N (m + 1))) := by
        intro m₁ _ m₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro n hn₁ hn₂
        exact hne (hblock_unique (Finset.mem_Ico.mp hn₁) (Finset.mem_Ico.mp hn₂))
      have hU_sub : ∀ n ∈ U, n ∈ S i k := by
        intro n hn
        rcases Finset.mem_biUnion.mp hn with ⟨m, hm, hn_ico⟩
        rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
        exact Set.mem_biUnion (by simp [e, Nat.unpair_pair]) (Finset.mem_Ico.mp hn_ico)
      have hU_pre : ∀ n ∈ U, ∃ l, s i k l = n := by
        intro n hn
        have : n ∈ Set.range (s i k) := by rw [hs_range]; exact hU_sub n hn
        exact this
      let L : Finset ℕ := U.attach.image (fun x ↦ Classical.choose (hU_pre x.1 x.2))
      have hL_sum : ∑ n ∈ U, (a n) ^ k = ∑ l ∈ L, (a (s i k l)) ^ k := by
        symm
        refine Finset.sum_nbij (fun l ↦ s i k l) ?_ ?_ ?_ ?_
        · intro l hl
          rcases Finset.mem_image.mp hl with ⟨x, _, rfl⟩
          rw [Classical.choose_spec (hU_pre x.1 x.2)]
          exact x.2
        · intro l₁ _ l₂ _ h
          exact (hs_strict i k).injective h
        · intro n hn
          refine ⟨Classical.choose (hU_pre n hn), ?_, Classical.choose_spec (hU_pre n hn)⟩
          exact Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_attach _ _, rfl⟩
        · intro _ _
          rfl
      have hM_le : (M : ℝ) ≤ ∑ n ∈ U, (a n) ^ k := by
        rw [Finset.sum_biUnion hdisj]
        calc
          (M : ℝ) = ∑ _m ∈ ms, (1 : ℝ) := by rw [Finset.sum_const, hcard_ms, nsmul_eq_mul, mul_one]
          _ ≤ ∑ m ∈ ms, ∑ n ∈ Finset.Ico (N m) (N (m + 1)), (a n) ^ k := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
            simpa [e, Nat.unpair_pair] using hN_sum (Nat.pair (Nat.pair i k) j)
      exact hM_le.trans (hL_sum.le.trans (hsum_s.sum_le_tsum L (fun _ _ ↦ pow_nonneg (ha0 _) _)))
    obtain ⟨M, hM⟩ := exists_nat_gt (∑' l, (a (s i k l)) ^ k)
    linarith [hsum_bd M]

/-! ### Antitone rearrangement of positive sequences tending to zero -/

/-- Every strictly positive sequence `a : ℕ → ℝ` converging to `0` admits a permutation
`σ : ℕ ≃ ℕ` such that `a ∘ σ` is antitone. -/
theorem exists_equiv_antitone_of_tendsto_zero {a : ℕ → ℝ}
    (hpos : ∀ n, 0 < a n) (h0 : Tendsto a atTop (𝓝 0)) :
    ∃ σ : ℕ ≃ ℕ, Antitone (a ∘ σ) := by
  classical
  have hfin_ge : ∀ r : ℝ, 0 < r → {n : ℕ | r ≤ a n}.Finite := by
    intro r hr
    have hev : ∀ᶠ n in atTop, a n < r := h0.eventually (Iio_mem_nhds hr)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    by_contra hlt
    exact (not_le_of_gt (hN n (Nat.le_of_not_lt hlt))) hn
  have hex_max : ∀ s : Finset ℕ,
      ∃ n ∉ s, ∀ m ∉ s, a m ≤ a n := by
    intro s
    obtain ⟨n₀, hn₀⟩ := Infinite.exists_notMem_finset s
    let t : Set ℕ := {m : ℕ | m ∉ s ∧ a n₀ ≤ a m}
    have ht_fin : t.Finite := (hfin_ge (a n₀) (hpos n₀)).subset fun m hm ↦ hm.2
    have ht_ne : ht_fin.toFinset.Nonempty :=
      ⟨n₀, ht_fin.mem_toFinset.mpr ⟨hn₀, le_rfl⟩⟩
    obtain ⟨n, hn_mem, hn_max⟩ := ht_fin.toFinset.exists_max_image a ht_ne
    have hn_t : n ∉ s ∧ a n₀ ≤ a n := ht_fin.mem_toFinset.mp hn_mem
    refine ⟨n, hn_t.1, fun m hm ↦ ?_⟩
    by_cases hle : a n₀ ≤ a m
    · exact hn_max m (ht_fin.mem_toFinset.mpr ⟨hm, hle⟩)
    · exact (le_of_lt (lt_of_not_ge hle)).trans hn_t.2
  have hex_least_max : ∀ s : Finset ℕ,
      ∃ n, (n ∉ s ∧ ∀ m ∉ s, a m ≤ a n) ∧
        ∀ n', (n' ∉ s ∧ ∀ m ∉ s, a m ≤ a n') → n ≤ n' := by
    intro s
    let P : ℕ → Prop := fun n ↦ n ∉ s ∧ ∀ m ∉ s, a m ≤ a n
    have hex : ∃ n, P n := hex_max s
    exact ⟨Nat.find hex, Nat.find_spec hex, fun n' hn' ↦ Nat.find_min' hex hn'⟩
  let step : Finset ℕ → ℕ := fun s ↦ Classical.choose (hex_least_max s)
  have hstep_mem : ∀ s, step s ∉ s := fun s ↦ (Classical.choose_spec (hex_least_max s)).1.1
  have hstep_max : ∀ s m, m ∉ s → a m ≤ a (step s) :=
    fun s ↦ (Classical.choose_spec (hex_least_max s)).1.2
  have hstep_least : ∀ s n', (n' ∉ s ∧ ∀ m ∉ s, a m ≤ a n') → step s ≤ n' :=
    fun s ↦ (Classical.choose_spec (hex_least_max s)).2
  let recPair : ℕ → Finset ℕ × ℕ :=
    Nat.rec (∅, step ∅) (fun _ p ↦
      let s' := insert p.2 p.1
      (s', step s'))
  let S : ℕ → Finset ℕ := fun k ↦ (recPair k).1
  let f : ℕ → ℕ := fun k ↦ (recPair k).2
  have hS0 : S 0 = ∅ := rfl
  have hS_succ : ∀ k, S (k + 1) = insert (f k) (S k) := fun _ ↦ rfl
  have hf_eq : ∀ k, f k = step (S k) := by
    intro k
    cases k <;> rfl
  have hS_eq_image : ∀ k, S k = (Finset.range k).image f := by
    intro k
    induction k with
    | zero => simp [hS0]
    | succ k ih =>
      rw [hS_succ, ih, Finset.range_add_one, Finset.image_insert]
  have hf_notMem : ∀ k, f k ∉ S k := fun k ↦ by
    rw [hf_eq]
    exact hstep_mem (S k)
  have hf_max : ∀ k m, m ∉ S k → a m ≤ a (f k) := fun k m hm ↦ by
    rw [hf_eq]
    exact hstep_max (S k) m hm
  have hS_mono : Monotone S := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rw [hS_succ]
    exact Finset.subset_insert _ _
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi_mem : f i ∈ S j := by
        rw [hS_eq_image]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hlt, rfl⟩
      rw [hij] at hi_mem
      exact hf_notMem j hi_mem
    · have hj_mem : f j ∈ S i := by
        rw [hS_eq_image]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hgt, rfl⟩
      rw [← hij] at hj_mem
      exact hf_notMem i hj_mem
  have hf_anti : Antitone (a ∘ f) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    refine hf_max k (f (k + 1)) ?_
    intro hmem
    exact hf_notMem (k + 1) (hS_mono (Nat.le_succ k) hmem)
  have hf_surj : Function.Surjective f := by
    intro n
    by_contra hnot
    have hn_notS : ∀ k, n ∉ S k := by
      intro k hk
      rw [hS_eq_image] at hk
      rcases Finset.mem_image.mp hk with ⟨j, _, hj⟩
      exact hnot ⟨j, hj⟩
    have ha_ge : ∀ k, a n ≤ a (f k) := fun k ↦ hf_max k n (hn_notS k)
    have hrange_sub : Set.range f ⊆ {m : ℕ | a n ≤ a m} := by
      rintro _ ⟨k, rfl⟩
      exact ha_ge k
    have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
    exact hinf ((hfin_ge (a n) (hpos n)).subset hrange_sub)
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_anti⟩

/-! ### Index set and product-series lemma (`\label{LemM}`) -/

/-- The index set `𝔛 = {(k, m, n, i) ∈ ℕ⁴ | i < 2 * k}` for the auxiliary edge-probability
assignment. -/
def RadoIndexSet : Set (ℕ × ℕ × ℕ × ℕ) := {q | q.2.2.2 < 2 * q.1}

/-- Definitional unfolding of `RadoIndexSet`. -/
lemma radoIndexSet_def :
    RadoIndexSet = {q : ℕ × ℕ × ℕ × ℕ | q.2.2.2 < 2 * q.1} := rfl

@[simp, grind =]
lemma mem_radoIndexSet_iff (q : ℕ × ℕ × ℕ × ℕ) :
    q ∈ RadoIndexSet ↔ q.2.2.2 < 2 * q.1 := Iff.rfl

/-- The product
`∏ i : Fin k, p (f (k, m, n, i)) * ∏ i : Fin k, (1 - p (f (k, m, n, k + i)))`
giving the probability that the `n`-th candidate vertex is well-connected to the `m`-th pair of
size `k`. -/
def radoTerm (p : ℕ → ℝ) (f : RadoIndexSet → ℕ) (k m n : ℕ) : ℝ :=
  (∏ i : Fin k, p (f ⟨(k, m, n, i.1), by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩)) *
  (∏ i : Fin k, (1 - p (f ⟨(k, m, n, k + i.1), by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩)))

/-- Definitional unfolding of `radoTerm`. -/
lemma radoTerm_def (p : ℕ → ℝ) (f : RadoIndexSet → ℕ) (k m n : ℕ) :
    radoTerm p f k m n =
      (∏ i : Fin k, p (f ⟨(k, m, n, i.1), by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩)) *
      (∏ i : Fin k,
        (1 - p (f ⟨(k, m, n, k + i.1), by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩))) :=
  rfl

/-- Nonnegativity of `radoTerm p f k m n` when `p` takes values in `[0, 1]`. -/
lemma radoTerm_nonneg {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (f : RadoIndexSet → ℕ) (k m n : ℕ) :
    0 ≤ radoTerm p f k m n := by
  rw [radoTerm_def]
  refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (hp _).1) ?_
  exact Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (hp _).2

@[simp, grind =]
lemma radoTerm_zero (p : ℕ → ℝ) (f : RadoIndexSet → ℕ) (m n : ℕ) :
    radoTerm p f 0 m n = 1 := by
  simp only [radoTerm_def, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

private def encodeRadoIndex (q : RadoIndexSet) : ℕ :=
  Nat.pair (Nat.pair q.1.1 q.1.2.1) (Nat.pair q.1.2.2.1 q.1.2.2.2)

private lemma encodeRadoIndex_injective : Function.Injective encodeRadoIndex := by
  rintro ⟨⟨k₁, m₁, n₁, i₁⟩, h₁⟩ ⟨⟨k₂, m₂, n₂, i₂⟩, h₂⟩ h
  simp only [encodeRadoIndex, Nat.pair_eq_pair] at h
  rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  rfl

private lemma not_summable_of_eventually_ge_pos {u : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hev : ∀ᶠ n in atTop, c ≤ u n) : ¬ Summable u := by
  intro hsum
  have h0 : Tendsto u atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hlt : ∀ᶠ n in atTop, u n < c := h0.eventually (Iio_mem_nhds hc)
  obtain ⟨n, hge, hlt'⟩ := (hev.and hlt).exists
  linarith

private lemma exists_inj_radoIndexSet_of_pos_tendsto_zero {p : ℕ → ℝ}
    (hp_pos : ∀ n, 0 < p n)
    (hp_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k))
    (htend : Tendsto p atTop (𝓝 0)) :
    ∃ f : RadoIndexSet → ℕ, Function.Injective f ∧ (Set.range f)ᶜ.Infinite ∧
      ∀ k m : ℕ, ¬ Summable (fun n ↦ radoTerm p f k m n) := by
  classical
  obtain ⟨s, hs_bij, hs_strict, hs_sum⟩ :=
    exists_split_subseq_not_summable_pow (fun n ↦ (hp_pos n).le) hp_sum
  have hs_tend : ∀ i k, Tendsto (fun l ↦ p (s i k l)) atTop (𝓝 0) :=
    fun i k ↦ htend.comp (hs_strict i k).tendsto_atTop
  obtain ⟨σ, hσ_anti⟩ :
      ∃ σ : ℕ → ℕ → (ℕ ≃ ℕ), ∀ i k, Antitone (fun l ↦ p (s i k (σ i k l))) := by
    refine ⟨fun i k ↦ Classical.choose (exists_equiv_antitone_of_tendsto_zero
      (fun l ↦ hp_pos (s i k l)) (hs_tend i k)), ?_⟩
    exact fun i k ↦ Classical.choose_spec (exists_equiv_antitone_of_tendsto_zero
      (fun l ↦ hp_pos (s i k l)) (hs_tend i k))
  have hsmall_inf : {l : ℕ | p (s 0 1 l) < 1 / 2}.Infinite := by
    have hev : ∀ᶠ l in atTop, p (s 0 1 l) < 1 / 2 :=
      (hs_tend 0 1).eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨L, hL⟩ := eventually_atTop.mp hev
    exact (Set.Ici_infinite L).mono fun _ hl ↦ hL _ hl
  let eSmall : ℕ → ℕ := Nat.nth (· ∈ {l : ℕ | p (s 0 1 l) < 1 / 2})
  have heSmall_inj : Function.Injective eSmall := Nat.nth_injective hsmall_inf
  have heSmall_lt : ∀ r, p (s 0 1 (eSmall r)) < 1 / 2 :=
    fun r ↦ Nat.nth_mem_of_infinite hsmall_inf r
  let f : RadoIndexSet → ℕ := fun q ↦
    if q.1.2.2.2 < q.1.1 then
      s (q.1.2.1 + 1) q.1.1 (σ (q.1.2.1 + 1) q.1.1 (q.1.2.2.1 * q.1.1 + q.1.2.2.2))
    else
      s 0 1 (eSmall (encodeRadoIndex q))
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro ⟨⟨k₁, m₁, n₁, i₁⟩, h₁⟩ ⟨⟨k₂, m₂, n₂, i₂⟩, h₂⟩ hfeq
    by_cases hi₁ : i₁ < k₁ <;> by_cases hi₂ : i₂ < k₂
    · simp only [f, hi₁, hi₂, ↓reduceIte] at hfeq
      have h2 := hs_bij.injective (a₁ := (m₁ + 1, k₁, _)) (a₂ := (m₂ + 1, k₂, _)) hfeq
      simp only [Prod.mk.injEq] at h2
      rcases h2 with ⟨hm_eq, hk_eq, hl_eq⟩
      have hm : m₁ = m₂ := Nat.succ.inj hm_eq
      subst hm
      subst hk_eq
      have hidx : n₁ * k₁ + i₁ = n₂ * k₁ + i₂ := (σ (m₁ + 1) k₁).injective hl_eq
      have hni : n₁ = n₂ ∧ i₁ = i₂ := by
        rw [mul_comm n₁ k₁, mul_comm n₂ k₁] at hidx
        have hdiv := congrArg (· / k₁) hidx
        have hmod := congrArg (· % k₁) hidx
        have hkpos : 0 < k₁ := Nat.zero_lt_of_lt hi₁
        rw [Nat.mul_add_div hkpos, Nat.mul_add_div hkpos,
          Nat.div_eq_of_lt hi₁, Nat.div_eq_of_lt hi₂, add_zero, add_zero] at hdiv
        rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hmod
        exact ⟨hdiv, hmod⟩
      rcases hni with ⟨rfl, rfl⟩
      rfl
    · simp only [f, hi₁, hi₂, ↓reduceIte] at hfeq
      have h2 := hs_bij.injective (a₁ := (m₁ + 1, k₁, _)) (a₂ := (0, 1, _)) hfeq
      simp only [Prod.mk.injEq] at h2
      omega
    · simp only [f, hi₁, hi₂, ↓reduceIte] at hfeq
      have h2 := hs_bij.injective (a₁ := (0, 1, _)) (a₂ := (m₂ + 1, k₂, _)) hfeq
      simp only [Prod.mk.injEq] at h2
      omega
    · simp only [f, hi₁, hi₂, ↓reduceIte] at hfeq
      exact encodeRadoIndex_injective (heSmall_inj (by
        have h2 := hs_bij.injective (a₁ := (0, 1, _)) (a₂ := (0, 1, _)) hfeq
        simp only [Prod.mk.injEq] at h2
        exact h2.2.2))
  · have hdisj : Set.range (fun l ↦ s 0 0 l) ⊆ (Set.range f)ᶜ := by
      rintro _ ⟨l, rfl⟩ ⟨q, hq⟩
      by_cases hi : q.1.2.2.2 < q.1.1
      · simp only [f, hi, ↓reduceIte] at hq
        have h2 := hs_bij.injective (a₁ := (q.1.2.1 + 1, q.1.1, _)) (a₂ := (0, 0, l)) hq
        simp only [Prod.mk.injEq] at h2
        omega
      · simp only [f, hi, ↓reduceIte] at hq
        have h2 := hs_bij.injective (a₁ := (0, 1, _)) (a₂ := (0, 0, l)) hq
        simp only [Prod.mk.injEq] at h2
        omega
    exact (Set.infinite_range_of_injective (hs_strict 0 0).injective).mono hdisj
  · intro k m
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [radoTerm_zero]
      exact not_summable_of_eventually_ge_pos zero_lt_one (Eventually.of_forall fun _ ↦ le_rfl)
    · have hpow_not_sum : ¬ Summable (fun l ↦ (p (s (m + 1) k (σ (m + 1) k l))) ^ k) := by
        intro h
        exact hs_sum (m + 1) k ((σ (m + 1) k).summable_iff.mp h)
      have hprod_not_sum :
          ¬ Summable (fun n ↦ ∏ i ∈ Finset.range k,
            p (s (m + 1) k (σ (m + 1) k (n * k + i)))) :=
        not_summable_prod_mul_add_of_antitone (a := fun l ↦ p (s (m + 1) k (σ (m + 1) k l)))
          (k := k) (hσ_anti (m + 1) k) (fun l ↦ (hp_pos _).le) hpow_not_sum
      intro hsum_term
      refine hprod_not_sum ?_
      have hterm_ge : ∀ n,
          (1 / 2 : ℝ) ^ k *
            (∏ i ∈ Finset.range k, p (s (m + 1) k (σ (m + 1) k (n * k + i)))) ≤
          radoTerm p f k m n := by
        intro n
        rw [radoTerm_def, mul_comm]
        refine mul_le_mul ?_ ?_ (by positivity) (Finset.prod_nonneg fun _ _ ↦ (hp_pos _).le)
        · have h1 :
              ∏ i : Fin k, p (f ⟨(k, m, n, i.1),
                by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩) =
              ∏ i : Fin k, p (s (m + 1) k (σ (m + 1) k (n * k + i.1))) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [f, i.2]
          rw [h1, (Fin.prod_univ_eq_prod_range
            (fun i ↦ p (s (m + 1) k (σ (m + 1) k (n * k + i)))) k)]
        · calc
            (1 / 2 : ℝ) ^ k = ∏ _i : Fin k, (1 / 2 : ℝ) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ i : Fin k,
                (1 - p (f ⟨(k, m, n, k + i.1),
                  by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩)) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
              have hnotlt : ¬ (k + i.1 < k) := by omega
              simp only [f, hnotlt, ↓reduceIte]
              have hlt := heSmall_lt (encodeRadoIndex ⟨(k, m, n, k + i.1),
                by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩)
              linarith
      have hscaled : Summable (fun n ↦ (1 / 2 : ℝ) ^ k *
          ∏ i ∈ Finset.range k, p (s (m + 1) k (σ (m + 1) k (n * k + i)))) :=
        hsum_term.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity)
          (Finset.prod_nonneg fun _ _ ↦ (hp_pos _).le)) hterm_ge
      have hmul := hscaled.mul_left ((2 : ℝ) ^ k)
      refine hmul.congr fun n ↦ ?_
      simp

private lemma exists_inj_radoIndexSet_of_tendsto_zero {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hp_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k))
    (htend : Tendsto p atTop (𝓝 0)) :
    ∃ f : RadoIndexSet → ℕ, Function.Injective f ∧ (Set.range f)ᶜ.Infinite ∧
      ∀ k m : ℕ, ¬ Summable (fun n ↦ radoTerm p f k m n) := by
  classical
  have hpos_inf : {n : ℕ | 0 < p n}.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hsum1 : Summable (fun n ↦ (p n) ^ 1) := by
      refine summable_of_ne_finset_zero (s := hfin.toFinset) fun n hn ↦ ?_
      have hnp : ¬ (0 < p n) := by
        simpa using (mt hfin.mem_toFinset.mpr) hn
      have hp0 : p n = 0 := le_antisymm (le_of_not_gt hnp) (hp n).1
      simp [hp0]
    exact hp_sum 1 hsum1
  let ePos : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | 0 < p n})
  have hePos_inj : Function.Injective ePos := Nat.nth_injective hpos_inf
  have hePos_strict : StrictMono ePos := Nat.nth_strictMono hpos_inf
  have hePos_pos : ∀ n, 0 < p (ePos n) := fun n ↦ Nat.nth_mem_of_infinite hpos_inf n
  have hePos_range : Set.range ePos = {n : ℕ | 0 < p n} :=
    Nat.range_nth_of_infinite hpos_inf
  have hePos_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (p (ePos n)) ^ k) := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero] at hk
      exact not_summable_of_eventually_ge_pos zero_lt_one (Eventually.of_forall fun _ ↦ le_rfl) hk
    · refine hp_sum k ?_
      have hsupp : Function.support (fun n ↦ (p n) ^ k) ⊆ Set.range ePos := by
        intro n hn
        rw [hePos_range]
        change 0 < p n
        have hne : p n ≠ 0 := by
          intro h0
          exact hn (by simp [h0, zero_pow hk0])
        exact lt_of_le_of_ne (hp n).1 (Ne.symm hne)
      exact (Function.Injective.summable_iff hePos_inj fun n hn ↦ by
        by_contra hne
        exact hn (hsupp hne)).mp hk
  have hePos_tend : Tendsto (fun n ↦ p (ePos n)) atTop (𝓝 0) :=
    htend.comp hePos_strict.tendsto_atTop
  obtain ⟨g, hg_inj, hg_coinf, hg_div⟩ :=
    exists_inj_radoIndexSet_of_pos_tendsto_zero hePos_pos hePos_sum hePos_tend
  refine ⟨ePos ∘ g, hePos_inj.comp hg_inj, ?_, ?_⟩
  · have hsub : ePos '' (Set.range g)ᶜ ⊆ (Set.range (ePos ∘ g))ᶜ := by
      rintro _ ⟨r, hr, rfl⟩ ⟨q, hq⟩
      exact hr ⟨q, hePos_inj hq⟩
    exact (hg_coinf.image (hePos_inj.injOn)).mono hsub
  · intro k m
    simpa [radoTerm_def, Function.comp_apply] using hg_div k m

private def radoSwap (q : RadoIndexSet) : RadoIndexSet :=
  ⟨(q.1.1, q.1.2.1, q.1.2.2.1,
      if q.1.2.2.2 < q.1.1 then q.1.1 + q.1.2.2.2 else q.1.2.2.2 - q.1.1), by
    rw [mem_radoIndexSet_iff]
    have hq := q.2
    rw [mem_radoIndexSet_iff] at hq
    dsimp only
    split_ifs <;> omega⟩

private lemma radoSwap_involutive : Function.Involutive radoSwap := by
  rintro ⟨⟨k, m, n, i⟩, hi⟩
  rw [mem_radoIndexSet_iff] at hi
  dsimp only at hi
  apply Subtype.ext
  dsimp only [radoSwap]
  split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega

/-- If `p : ℕ → ℝ` takes values in `[0, 1]` and both `∑ n, (p n) ^ k` and `∑ n, (1 - p n) ^ k`
diverge for every `k : ℕ`, then there is an injection `f : RadoIndexSet → ℕ` with coinfinite
range such that `∑ n, radoTerm p f k m n` diverges for every `k m : ℕ`. -/
theorem exists_inj_radoIndexSet_not_summable {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hp_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k))
    (h1p_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (1 - p n) ^ k)) :
    ∃ f : RadoIndexSet → ℕ, Function.Injective f ∧ (Set.range f)ᶜ.Infinite ∧
      ∀ k m : ℕ, ¬ Summable (fun n ↦ radoTerm p f k m n) := by
  classical
  -- Case 1: there exists `ε > 0` such that `{n | ε ≤ p n ∧ p n ≤ 1 - ε}` is infinite.
  by_cases hcase1 : ∃ ε : ℝ, 0 < ε ∧ {n : ℕ | ε ≤ p n ∧ p n ≤ 1 - ε}.Infinite
  · rcases hcase1 with ⟨ε, hε, hM_inf⟩
    let eM : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | ε ≤ p n ∧ p n ≤ 1 - ε})
    have heM_inj : Function.Injective eM := Nat.nth_injective hM_inf
    have heM_mem : ∀ r, ε ≤ p (eM r) ∧ p (eM r) ≤ 1 - ε :=
      fun r ↦ Nat.nth_mem_of_infinite hM_inf r
    let f : RadoIndexSet → ℕ := fun q ↦ eM (2 * encodeRadoIndex q)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro q₁ q₂ h
      exact encodeRadoIndex_injective (by
        have h1 := heM_inj h
        omega)
    · have hdisj : Set.range (fun r ↦ eM (2 * r + 1)) ⊆ (Set.range f)ᶜ := by
        rintro _ ⟨r, rfl⟩ ⟨q, hq⟩
        have h1 := heM_inj hq
        omega
      refine (Set.infinite_range_of_injective ?_).mono hdisj
      intro r₁ r₂ h
      have h1 := heM_inj h
      omega
    · intro k m
      refine not_summable_of_eventually_ge_pos (pow_pos hε (2 * k))
        (Eventually.of_forall fun n ↦ ?_)
      rw [radoTerm_def]
      calc
        ε ^ (2 * k) = ε ^ k * ε ^ k := by rw [two_mul, pow_add]
        _ = (∏ _i : Fin k, ε) * (∏ _i : Fin k, ε) := by
            simp [Finset.prod_const]
        _ ≤ (∏ i : Fin k,
              p (f ⟨(k, m, n, i.1), by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩)) *
            (∏ i : Fin k,
              (1 - p (f ⟨(k, m, n, k + i.1),
                by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩))) := by
            refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ hε.le)
              (Finset.prod_nonneg fun _ _ ↦ (hp _).1)
            · exact Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun i _ ↦ (heM_mem _).1
            · refine Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun i _ ↦ ?_
              have := (heM_mem (2 * encodeRadoIndex ⟨(k, m, n, k + i.1),
                by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩)).2
              linarith
  · -- Now for every `ε > 0`, `M_ε = {n | ε ≤ p n ∧ p n ≤ 1 - ε}` is finite.
    have hM_fin : ∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ p n ∧ p n ≤ 1 - ε}.Finite := by
      intro ε hε
      by_contra hinf
      exact hcase1 ⟨ε, hε, hinf⟩
    -- Case 2: both `{n | p n ≤ 1 / 2}` and `{n | 1 / 2 < p n}` are infinite.
    by_cases hcase2 : {n : ℕ | p n ≤ 1 / 2}.Infinite ∧ {n : ℕ | 1 / 2 < p n}.Infinite
    · rcases hcase2 with ⟨hA_inf, hB_inf⟩
      let eA : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | p n ≤ 1 / 2})
      let eB : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | 1 / 2 < p n})
      have heA_inj : Function.Injective eA := Nat.nth_injective hA_inf
      have heB_inj : Function.Injective eB := Nat.nth_injective hB_inf
      have heA_mem : ∀ r, p (eA r) ≤ 1 / 2 := fun r ↦ Nat.nth_mem_of_infinite hA_inf r
      have heB_mem : ∀ r, 1 / 2 < p (eB r) := fun r ↦ Nat.nth_mem_of_infinite hB_inf r
      let f : RadoIndexSet → ℕ := fun q ↦
        if q.1.2.2.2 < q.1.1 then
          eB (2 * encodeRadoIndex q)
        else
          eA (2 * encodeRadoIndex q)
      refine ⟨f, ?_, ?_, ?_⟩
      · rintro ⟨⟨k₁, m₁, n₁, i₁⟩, h₁⟩ ⟨⟨k₂, m₂, n₂, i₂⟩, h₂⟩ hfeq
        by_cases hi₁ : i₁ < k₁ <;> by_cases hi₂ : i₂ < k₂
        · simp only [f, hi₁, hi₂, ↓reduceIte] at hfeq
          have h1 := heB_inj hfeq
          exact encodeRadoIndex_injective (by omega)
        · simp only [f, hi₁, hi₂, ↓reduceIte] at hfeq
          have hB := heB_mem (2 * encodeRadoIndex ⟨(k₁, m₁, n₁, i₁), h₁⟩)
          have hA := heA_mem (2 * encodeRadoIndex ⟨(k₂, m₂, n₂, i₂), h₂⟩)
          rw [hfeq] at hB
          linarith
        · simp only [f, hi₁, hi₂, ↓reduceIte] at hfeq
          have hA := heA_mem (2 * encodeRadoIndex ⟨(k₁, m₁, n₁, i₁), h₁⟩)
          have hB := heB_mem (2 * encodeRadoIndex ⟨(k₂, m₂, n₂, i₂), h₂⟩)
          rw [hfeq] at hA
          linarith
        · simp only [f, hi₁, hi₂, ↓reduceIte] at hfeq
          have h1 := heA_inj hfeq
          exact encodeRadoIndex_injective (by omega)
      · have hdisj : Set.range (fun r ↦ eA (2 * r + 1)) ⊆ (Set.range f)ᶜ := by
          rintro _ ⟨r, rfl⟩ ⟨q, hq⟩
          by_cases hi : q.1.2.2.2 < q.1.1
          · simp only [f, hi, ↓reduceIte] at hq
            have hB := heB_mem (2 * encodeRadoIndex q)
            have hA := heA_mem (2 * r + 1)
            rw [hq] at hB
            linarith
          · simp only [f, hi, ↓reduceIte] at hq
            have h1 := heA_inj hq
            omega
        refine (Set.infinite_range_of_injective ?_).mono hdisj
        intro r₁ r₂ h
        have h1 := heA_inj h
        omega
      · intro k m
        refine not_summable_of_eventually_ge_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (2 * k))
          (Eventually.of_forall fun n ↦ ?_)
        rw [radoTerm_def]
        calc
          (1 / 2 : ℝ) ^ (2 * k) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
            rw [two_mul, pow_add]
          _ = (∏ _i : Fin k, (1 / 2 : ℝ)) * (∏ _i : Fin k, (1 / 2 : ℝ)) := by
            simp [Finset.prod_const]
          _ ≤ (∏ i : Fin k,
                p (f ⟨(k, m, n, i.1), by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩)) *
              (∏ i : Fin k,
                (1 - p (f ⟨(k, m, n, k + i.1),
                  by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩))) := by
            refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ by norm_num)
              (Finset.prod_nonneg fun _ _ ↦ (hp _).1)
            · refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
              simp only [f, i.2, ↓reduceIte]
              exact (heB_mem _).le
            · refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
              have hnotlt : ¬ (k + i.1 < k) := by omega
              simp only [f, hnotlt, ↓reduceIte]
              have := heA_mem (2 * encodeRadoIndex ⟨(k, m, n, k + i.1),
                by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩)
              linarith
    · -- Case 3: either `{n | 1 / 2 < p n}` is finite (so `p → 0`)
      -- or `{n | p n ≤ 1 / 2}` is finite (so `1 - p → 0`).
      rw [not_and_or, Set.not_infinite, Set.not_infinite] at hcase2
      rcases hcase2 with hA_fin | hB_fin
      · -- `1 - p → 0`: apply the `p → 0` case to `q n = 1 - p n` and swap the two `Fin k` blocks.
        have h1p_mem : ∀ n, 1 - p n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
          ⟨sub_nonneg.mpr (hp n).2, by linarith [(hp n).1]⟩
        have h1p_tend : Tendsto (fun n ↦ 1 - p n) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          let δ : ℝ := min (ε / 2) (1 / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
          have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
          have hδ_lt_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
          have hbad_fin : ({n : ℕ | p n ≤ 1 / 2} ∪ {n : ℕ | δ ≤ p n ∧ p n ≤ 1 - δ}).Finite :=
            hA_fin.union (hM_fin δ hδ_pos)
          refine ⟨hbad_fin.toFinset.sup id + 1, fun n hn ↦ ?_⟩
          have hnot : n ∉ ({n : ℕ | p n ≤ 1 / 2} ∪ {n : ℕ | δ ≤ p n ∧ p n ≤ 1 - δ}) := by
            intro hmem
            have hle : n ≤ hbad_fin.toFinset.sup id :=
              Finset.le_sup (f := id) (hbad_fin.mem_toFinset.mpr hmem)
            omega
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_and_or] at hnot
          have hp_gt_half : 1 / 2 < p n := hnot.1
          have h1p_lt_δ : 1 - p n < δ := by
            rcases hnot.2 with h1 | h2
            · linarith
            · linarith
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (h1p_mem n).1]
          exact h1p_lt_δ.trans hδ_lt_eps
        obtain ⟨g, hg_inj, hg_coinf, hg_div⟩ :=
          exists_inj_radoIndexSet_of_tendsto_zero h1p_mem h1p_sum h1p_tend
        let f : RadoIndexSet → ℕ := g ∘ radoSwap
        refine ⟨f, hg_inj.comp radoSwap_involutive.injective, ?_, ?_⟩
        · have hrange : Set.range f = Set.range g := by
            ext x
            constructor
            · rintro ⟨q, rfl⟩; exact ⟨radoSwap q, rfl⟩
            · rintro ⟨q, rfl⟩; exact ⟨radoSwap q, by simp [f, radoSwap_involutive q]⟩
          rwa [hrange]
        · intro k m
          have hterm_eq : ∀ n, radoTerm p f k m n = radoTerm (fun r ↦ 1 - p r) g k m n := by
            intro n
            rw [radoTerm_def, radoTerm_def]
            rw [mul_comm (∏ i : Fin k, _)]
            congr 1
            · refine Finset.prod_congr rfl fun i _ ↦ ?_
              have harg : radoSwap ⟨(k, m, n, k + i.1),
                  by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩ =
                  ⟨(k, m, n, i.1), by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩ := by
                apply Subtype.ext
                dsimp only [radoSwap]
                have hnotlt : ¬ (k + i.1 < k) := by omega
                simp [hnotlt]
              simp [f, harg]
            · refine Finset.prod_congr rfl fun i _ ↦ ?_
              have harg : radoSwap ⟨(k, m, n, i.1),
                  by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩ =
                  ⟨(k, m, n, k + i.1), by rw [mem_radoIndexSet_iff]; dsimp only; omega⟩ := by
                apply Subtype.ext
                dsimp only [radoSwap]
                simp [i.2]
              simp [f, harg]
          simpa [hterm_eq] using hg_div k m
      · -- `p → 0`
        have hp_tend : Tendsto p atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          let δ : ℝ := min (ε / 2) (1 / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
          have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
          have hδ_lt_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
          have hbad_fin : ({n : ℕ | 1 / 2 < p n} ∪ {n : ℕ | δ ≤ p n ∧ p n ≤ 1 - δ}).Finite :=
            hB_fin.union (hM_fin δ hδ_pos)
          have hN_ex : ∃ N, ∀ n ≥ N, n ∉ ({n : ℕ | 1 / 2 < p n} ∪
              {n : ℕ | δ ≤ p n ∧ p n ≤ 1 - δ}) := by
            refine ⟨hbad_fin.toFinset.sup id + 1, fun n hn hmem ↦ ?_⟩
            have hle : n ≤ hbad_fin.toFinset.sup id :=
              Finset.le_sup (f := id) (hbad_fin.mem_toFinset.mpr hmem)
            omega
          obtain ⟨N, hN⟩ := hN_ex
          refine ⟨N, fun n hn ↦ ?_⟩
          have hnot := hN n hn
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_and_or,
            not_le] at hnot
          have hp_le_half : p n ≤ 1 / 2 := hnot.1
          have hp_lt_δ : p n < δ := by
            rcases hnot.2 with h1 | h2
            · exact h1
            · linarith
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp n).1]
          exact hp_lt_δ.trans hδ_lt_eps
        exact exists_inj_radoIndexSet_of_tendsto_zero hp hp_sum hp_tend

/-! ### `ENNReal` bridge for divergent nonnegative real series -/

/-- For a nonnegative real sequence `u : ℕ → ℝ`, non-summability implies that the extended
nonnegative real series `∑' n, ENNReal.ofReal (u n)` equals `⊤`. -/
theorem tsum_ofReal_eq_top_of_not_summable {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (hsum : ¬ Summable u) :
    (∑' n, ENNReal.ofReal (u n)) = ⊤ := by
  by_contra hne
  have hnn : Summable (fun n ↦ (u n).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hne
  have hreal : Summable u := by
    have heq : u = fun n ↦ ((u n).toNNReal : ℝ) := by
      ext n
      exact (Real.coe_toNNReal (u n) (hu n)).symm
    rw [heq]
    exact NNReal.summable_coe.mpr hnn
  exact hsum hreal

/-! ### Standard example `p_n = 1 / log (n + 3)` -/

/-- The standard example probability sequence `p_n = 1 / log (n + 3)` tending to `0` while all
power series `∑ n, p_n ^ k` and `∑ n, (1 - p_n) ^ k` diverge. -/
noncomputable def invLogShiftSeq (n : ℕ) : ℝ := 1 / Real.log ((n : ℝ) + 3)

/-- Definitional unfolding of `invLogShiftSeq`. -/
lemma invLogShiftSeq_def (n : ℕ) : invLogShiftSeq n = 1 / Real.log ((n : ℝ) + 3) := rfl

/-- For every `n : ℕ`, `1 / log (n + 3) ∈ [0, 1]`. -/
theorem invLogShiftSeq_mem_Icc (n : ℕ) : invLogShiftSeq n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [invLogShiftSeq_def]
  have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_ge_one : (1 : ℝ) ≤ Real.log ((n : ℝ) + 3) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans h3)
  have hlog_pos : 0 < Real.log ((n : ℝ) + 3) := lt_of_lt_of_le zero_lt_one hlog_ge_one
  exact ⟨div_nonneg zero_le_one hlog_pos.le, (div_le_one hlog_pos).mpr hlog_ge_one⟩

/-- The sequence `n ↦ 1 / log (n + 3)` converges to `0` as `n → ∞`. -/
theorem tendsto_invLogShiftSeq_zero : Tendsto invLogShiftSeq atTop (𝓝 0) := by
  have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp hadd
  have heq : invLogShiftSeq = fun n : ℕ ↦ (Real.log ((n : ℝ) + 3))⁻¹ := by
    ext n
    simp [invLogShiftSeq_def, one_div]
  rw [heq]
  exact hlog.inv_tendsto_atTop

/-- For every `k : ℕ`, the series `∑ n, (1 / log (n + 3)) ^ k` diverges. -/
theorem not_summable_invLogShiftSeq_pow (k : ℕ) :
    ¬ Summable (fun n ↦ (invLogShiftSeq n) ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero]
    exact not_summable_of_eventually_ge_pos zero_lt_one (Eventually.of_forall fun _ ↦ le_rfl)
  · intro hsum
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hinv_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := one_div_pos.mpr hk_pos
    have hle : ∀ n : ℕ,
        ((1 / (k : ℝ)) ^ k) * (1 / ((n : ℝ) + 3)) ≤ (invLogShiftSeq n) ^ k := by
      intro n
      have hx_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlog_pos : 0 < Real.log ((n : ℝ) + 3) := by
        have h1 : (1 : ℝ) < (n : ℝ) + 3 := by linarith
        exact Real.log_pos h1
      have hlog_bd : Real.log ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ ((1 : ℝ) / (k : ℝ)) * (k : ℝ) := by
        have h := Real.log_le_rpow_div hx_pos.le hinv_pos
        simpa [one_div, div_eq_mul_inv, mul_comm] using h
      have hpow_bd : (Real.log ((n : ℝ) + 3)) ^ k ≤ ((n : ℝ) + 3) * (k : ℝ) ^ k := by
        calc
          (Real.log ((n : ℝ) + 3)) ^ k
              ≤ (((n : ℝ) + 3) ^ ((1 : ℝ) / (k : ℝ)) * (k : ℝ)) ^ k :=
                pow_le_pow_left₀ hlog_pos.le hlog_bd k
          _ = (((n : ℝ) + 3) ^ ((1 : ℝ) / (k : ℝ))) ^ k * (k : ℝ) ^ k := mul_pow _ _ _
          _ = ((n : ℝ) + 3) ^ (((1 : ℝ) / (k : ℝ)) * (k : ℝ)) * (k : ℝ) ^ k := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
          _ = ((n : ℝ) + 3) * (k : ℝ) ^ k := by
                rw [one_div_mul_cancel hk_pos.ne', Real.rpow_one]
      rw [invLogShiftSeq_def, one_div_pow, one_div_pow, one_div_mul_one_div]
      rw [one_div_le_one_div (by positivity) (pow_pos hlog_pos k)]
      linarith
    have hshift : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) := by
      have h1 : Summable (fun n : ℕ ↦ ((1 / (k : ℝ)) ^ k) * (1 / ((n : ℝ) + 3))) :=
        hsum.of_nonneg_of_le (fun _ ↦ by positivity) hle
      have h2 := h1.mul_left ((k : ℝ) ^ k)
      refine h2.congr fun n ↦ ?_
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      simp [hk_ne]
    have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff 3]
      simpa [Nat.cast_add] using hshift
    exact Real.not_summable_one_div_natCast hharm

/-- For every `k : ℕ`, the series `∑ n, (1 - 1 / log (n + 3)) ^ k` diverges. -/
theorem not_summable_one_sub_invLogShiftSeq_pow (k : ℕ) :
    ¬ Summable (fun n ↦ (1 - invLogShiftSeq n) ^ k) := by
  have hev : ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ k ≤ (1 - invLogShiftSeq n) ^ k := by
    have hlt : ∀ᶠ n in atTop, invLogShiftSeq n < 1 / 2 :=
      tendsto_invLogShiftSeq_zero.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hlt] with n hn
    exact pow_le_pow_left₀ (by norm_num) (by linarith) k
  exact not_summable_of_eventually_ge_pos (pow_pos (by norm_num) k) hev

end ProbabilityTheory

end Papers.arxiv_2405_16142
