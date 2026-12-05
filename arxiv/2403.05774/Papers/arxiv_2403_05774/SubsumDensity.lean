module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "On CLT and non-CLT
   groups", arXiv:2403.05774, https://arxiv.org/abs/2403.05774, DOI:
   https://doi.org/10.1007/s10231-024-01450-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Subsum Density, Infinite Product Density, and Disjoint Prime Pairs

This module establishes the real-analysis density lemmas and arithmetic prime-pair construction
from Section 3 of Marius Tărnăuceanu, *On CLT and non-CLT groups* (`arXiv:2403.05774`), used to
prove density of CLT-degrees of finite groups in $[0, 1]$. All results in this module are proved
unconditionally under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2403_05774`:

* `closure_finset_sum_eq_Ici_of_tendsto_zero`: finite subsums of a positive divergent real
  sequence tending to $0$ are dense in $[0, \infty)$.
* `closure_finset_sum_ge_one_eq_Ici`: one-indexed variant of finite subsum density in $[0, \infty)$
  for sequences $(x_n)_{n \ge 1}$.
* `tendsto_three_mul_add_five_div`: convergence of $(3n + 5) / (3n + 6)$ to $1$ as $n \to \infty$.
* `closure_finset_prod_ge_one_eq_Icc`: density in $[0, 1]$ of finite products of
  $(3n + 5) / (3n + 6)$ indexed by finite subsets of $\{n \in \mathbb{N} \mid 1 \le n\}$.
* `closure_finset_prod_three_mul_add_five_div_eq_Icc`: density in $[0, 1]$ of all finite products
  of $(3n + 5) / (3n + 6)$ over finite subsets of $\mathbb{N}$.
* `exists_pairwise_disjoint_prime_pairs_dvd_succ`: existence of arbitrarily many pairwise disjoint
  prime pairs $(p_i, q_i)$ such that each $q_i$ is odd and $q_i \mid p_i + 1$.

## Source correspondence

* `main.tex` (`arXiv:2403.05774`, Section 3, lines 184--238; note
  `main.tex` has no `\label` anchors):
  * Lemma 3.1 (lines 184--187, density of finite subsums in $[0, \infty)$):
    `closure_finset_sum_eq_Ici_of_tendsto_zero`, `closure_finset_sum_ge_one_eq_Ici`.
  * Proof of Theorem 1.2, arithmetic setup via Dirichlet's theorem (lines 208--211, pairwise
    disjoint prime pairs with $q_i$ odd and $q_i \mid p_i + 1$):
    `exists_pairwise_disjoint_prime_pairs_dvd_succ`.
  * Proof of Theorem 1.2, analytic product-density step (lines 215--238, limit and density in
    $[0, 1]$ of finite products of $(3n + 5) / (3n + 6)$):
    `tendsto_three_mul_add_five_div`, `closure_finset_prod_ge_one_eq_Icc`,
    `closure_finset_prod_three_mul_add_five_div_eq_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05774

/-- Finite subsums of a positive divergent real sequence converging to `0` are dense in
`[0, ∞)`. -/
theorem closure_finset_sum_eq_Ici_of_tendsto_zero {x : ℕ → ℝ} (hx_pos : ∀ n, 0 < x n)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds 0)) (hx_div : ¬ Summable x) :
    closure {s : ℝ | ∃ I : Finset ℕ, s = ∑ n ∈ I, x n} = Set.Ici 0 := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Ici
    rintro s ⟨I, rfl⟩
    exact Finset.sum_nonneg fun n _ ↦ (hx_pos n).le
  · intro a ha
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hx_lim (Iio_mem_nhds hε))
    have hy_nonneg : ∀ k, 0 ≤ x (k + N₀) := fun k ↦ (hx_pos _).le
    have hy_div : ¬ Summable (fun k ↦ x (k + N₀)) :=
      mt (summable_nat_add_iff N₀).1 hx_div
    have hy_top : Filter.Tendsto (fun k ↦ ∑ i ∈ Finset.range k, x (i + N₀))
        Filter.atTop Filter.atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hy_nonneg).1 hy_div
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hy_top (Filter.Ici_mem_atTop a))
    have hK_ico : a ≤ ∑ n ∈ Finset.Ico N₀ (N₀ + K), x n := by
      have h := hK K le_rfl
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      simpa [Nat.add_comm] using h
    have hex : ∃ k, a ≤ ∑ n ∈ Finset.Ico N₀ (N₀ + k), x n := ⟨K, hK_ico⟩
    let k := Nat.find hex
    have hk_spec : a ≤ ∑ n ∈ Finset.Ico N₀ (N₀ + k), x n := Nat.find_spec hex
    refine ⟨∑ n ∈ Finset.Ico N₀ (N₀ + k), x n, ⟨Finset.Ico N₀ (N₀ + k), rfl⟩, ?_⟩
    have hk_lt : ∑ n ∈ Finset.Ico N₀ (N₀ + k), x n < a + ε := by
      rcases eq_or_ne k 0 with hk0 | hk0
      · simp only [hk0, add_zero, Finset.Ico_self, Finset.sum_empty]
        have ha0 : (0 : ℝ) ≤ a := ha
        linarith
      · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hm_lt : m < Nat.find hex :=
          (Nat.lt_succ_self m).trans_eq (show m.succ = k from hm_eq.symm)
        have hm : ∑ n ∈ Finset.Ico N₀ (N₀ + m), x n < a :=
          lt_of_not_ge (Nat.find_min hex hm_lt)
        have hNm : x (N₀ + m) < ε := hN₀ (N₀ + m) (Nat.le_add_right N₀ m)
        rw [hm_eq, Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right N₀ m)]
        linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- Finite subsums over indices `≥ 1` of a real sequence positive on `{n | 1 ≤ n}`, converging
to `0`, and having non-summable series are dense in `[0, ∞)`. -/
theorem closure_finset_sum_ge_one_eq_Ici {x : ℕ → ℝ} (hx_pos : ∀ n, 1 ≤ n → 0 < x n)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds 0)) (hx_div : ¬ Summable x) :
    closure {s : ℝ | ∃ I : Finset ℕ, (∀ n ∈ I, 1 ≤ n) ∧ s = ∑ n ∈ I, x n} = Set.Ici 0 := by
  have hy_pos : ∀ n, 0 < x (n + 1) := fun n ↦ hx_pos (n + 1) (Nat.le_add_left 1 n)
  have hy_lim : Filter.Tendsto (fun n ↦ x (n + 1)) Filter.atTop (nhds 0) :=
    hx_lim.comp (Filter.tendsto_add_atTop_nat 1)
  have hy_div : ¬ Summable (fun n ↦ x (n + 1)) := mt (summable_nat_add_iff 1).1 hx_div
  have h_eq : {s : ℝ | ∃ I : Finset ℕ, (∀ n ∈ I, 1 ≤ n) ∧ s = ∑ n ∈ I, x n} =
      {s : ℝ | ∃ J : Finset ℕ, s = ∑ n ∈ J, x (n + 1)} := by
    ext s
    constructor
    · rintro ⟨I, hI, rfl⟩
      refine ⟨I.image (· - 1), ?_⟩
      rw [Finset.sum_image]
      · exact (Finset.sum_congr rfl fun n hn ↦ by rw [Nat.sub_add_cancel (hI n hn)]).symm
      · intro a ha b hb hab
        dsimp only at hab
        have ha1 : 1 ≤ a := hI a ha
        have hb1 : 1 ≤ b := hI b hb
        omega
    · rintro ⟨J, rfl⟩
      refine ⟨J.image (· + 1), ?_, ?_⟩
      · intro n hn
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hn
        exact Nat.le_add_left 1 m
      · rw [Finset.sum_image]
        intro a _ b _ hab
        exact Nat.succ_injective hab
  rw [h_eq]
  exact closure_finset_sum_eq_Ici_of_tendsto_zero hy_pos hy_lim hy_div

/-- The sequence `((3 * n + 5 : ℕ) : ℝ) / ((3 * n + 6 : ℕ) : ℝ)` converges to `1` as
`n → ∞`. -/
theorem tendsto_three_mul_add_five_div :
    Filter.Tendsto (fun n : ℕ ↦ ((3 * n + 5 : ℕ) : ℝ) / ((3 * n + 6 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  have h_den : Filter.Tendsto (fun n : ℕ ↦ ((3 * n + 6 : ℕ) : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.cast_le.2 (by omega)) tendsto_natCast_atTop_atTop
  have h_inv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((3 * n + 6 : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
    h_den.inv_tendsto_atTop.congr fun n ↦ (one_div _).symm
  have h_sub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((3 * n + 6 : ℕ) : ℝ))
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h_inv
  rw [sub_zero] at h_sub
  refine h_sub.congr fun n ↦ ?_
  have hpos : (0 : ℝ) < ((3 * n + 6 : ℕ) : ℝ) := by positivity
  push_cast
  field_simp
  ring

private lemma not_summable_log_three_mul_add_six_div :
    ¬ Summable (fun n : ℕ ↦
      Real.log (((3 * n + 6 : ℕ) : ℝ) / ((3 * n + 5 : ℕ) : ℝ))) := by
  intro hsum
  have hle : ∀ n : ℕ, (1 / 9 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (((3 * n + 6 : ℕ) : ℝ) / ((3 * n + 5 : ℕ) : ℝ)) := by
    intro n
    have h5 : (0 : ℝ) < ((3 * n + 5 : ℕ) : ℝ) := by positivity
    have h6 : (0 : ℝ) < ((3 * n + 6 : ℕ) : ℝ) := by positivity
    have hpos : (0 : ℝ) < ((3 * n + 6 : ℕ) : ℝ) / ((3 * n + 5 : ℕ) : ℝ) := div_pos h6 h5
    have hlog := Real.one_sub_inv_le_log_of_pos hpos
    have h_eq : (1 : ℝ) - (((3 * n + 6 : ℕ) : ℝ) / ((3 * n + 5 : ℕ) : ℝ))⁻¹ =
        1 / ((3 * n + 6 : ℕ) : ℝ) := by
      rw [inv_div]
      field_simp
      push_cast
      ring
    have h_cmp : (1 / 9 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) ≤ 1 / ((3 * n + 6 : ℕ) : ℝ) := by
      have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h9 : ((3 * n + 6 : ℕ) : ℝ) ≤ 9 * ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 * n + 6 ≤ 9 * (n + 1))
      rw [one_div_mul_one_div, one_div_le_one_div (by positivity) h6]
      exact h9
    linarith
  have hsum_harm : Summable (fun n : ℕ ↦ (1 / 9 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hle hsum
  rw [summable_mul_left_iff (by norm_num)] at hsum_harm
  have hsum_nat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff 1).1 (by simpa [Nat.cast_add, Nat.cast_one] using hsum_harm)
  exact Real.not_summable_one_div_natCast hsum_nat

private lemma prod_three_mul_add_five_div_mem_Icc (I : Finset ℕ) :
    (∏ n ∈ I, (((3 * n + 5 : ℕ) : ℝ) / ((3 * n + 6 : ℕ) : ℝ))) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.prod_nonneg fun n _ ↦ by positivity, ?_⟩
  refine Finset.prod_le_one₀ (fun n _ ↦ by positivity) fun n _ ↦ ?_
  rw [div_le_one (by positivity)]
  exact_mod_cast (by omega : 3 * n + 5 ≤ 3 * n + 6)

/-- Finite products of `((3 * n + 5 : ℕ) : ℝ) / ((3 * n + 6 : ℕ) : ℝ)` indexed by finite sets of
indices `n ≥ 1` are dense in `[0, 1]`. -/
theorem closure_finset_prod_ge_one_eq_Icc :
    closure {r : ℝ | ∃ I : Finset ℕ, (∀ n ∈ I, 1 ≤ n) ∧
      r = ∏ n ∈ I, (((3 * n + 5 : ℕ) : ℝ) / ((3 * n + 6 : ℕ) : ℝ))} = Set.Icc 0 1 := by
  let x : ℕ → ℝ := fun n ↦ Real.log (((3 * n + 6 : ℕ) : ℝ) / ((3 * n + 5 : ℕ) : ℝ))
  have hx_pos : ∀ n, 1 ≤ n → 0 < x n := by
    intro n _
    apply Real.log_pos
    rw [one_lt_div (by positivity)]
    exact_mod_cast (by omega : 3 * n + 5 < 3 * n + 6)
  have hx_lim : Filter.Tendsto x Filter.atTop (nhds 0) := by
    have h_inv : Filter.Tendsto
        (fun n : ℕ ↦ ((3 * n + 6 : ℕ) : ℝ) / ((3 * n + 5 : ℕ) : ℝ))
        Filter.atTop (nhds 1) := by
      simpa only [inv_div, inv_one] using tendsto_three_mul_add_five_div.inv₀ one_ne_zero
    simpa only [x, Real.log_one] using h_inv.log one_ne_zero
  have hx_sum : closure {s : ℝ | ∃ I : Finset ℕ, (∀ n ∈ I, 1 ≤ n) ∧ s = ∑ n ∈ I, x n} =
      Set.Ici 0 :=
    closure_finset_sum_ge_one_eq_Ici hx_pos hx_lim not_summable_log_three_mul_add_six_div
  let P : Set ℝ := {r : ℝ | ∃ I : Finset ℕ, (∀ n ∈ I, 1 ≤ n) ∧
    r = ∏ n ∈ I, (((3 * n + 5 : ℕ) : ℝ) / ((3 * n + 6 : ℕ) : ℝ))}
  change closure P = Set.Icc 0 1
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc
    rintro r ⟨I, _, rfl⟩
    exact prod_three_mul_add_five_div_mem_Icc I
  · have hexp_eq : ∀ I : Finset ℕ, Real.exp (-(∑ n ∈ I, x n)) =
        ∏ n ∈ I, (((3 * n + 5 : ℕ) : ℝ) / ((3 * n + 6 : ℕ) : ℝ)) := by
      intro I
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hpos : (0 : ℝ) < ((3 * n + 6 : ℕ) : ℝ) / ((3 * n + 5 : ℕ) : ℝ) := by positivity
      rw [Real.exp_neg, Real.exp_log hpos, inv_div]
    have himg : (fun s : ℝ ↦ Real.exp (-s)) ''
        {s : ℝ | ∃ I : Finset ℕ, (∀ n ∈ I, 1 ≤ n) ∧ s = ∑ n ∈ I, x n} = P := by
      ext r
      constructor
      · rintro ⟨s, ⟨I, hI, rfl⟩, rfl⟩
        exact ⟨I, hI, hexp_eq I⟩
      · rintro ⟨I, hI, rfl⟩
        exact ⟨∑ n ∈ I, x n, ⟨I, hI, rfl⟩, hexp_eq I⟩
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s)) :=
      Real.continuous_exp.comp continuous_neg
    have hsub_ioc : Set.Ioc (0 : ℝ) 1 ⊆ closure P := by
      intro r hr
      have h_mem : r ∈ (fun s : ℝ ↦ Real.exp (-s)) '' Set.Ici 0 := by
        refine ⟨-Real.log r, ?_, ?_⟩
        · change 0 ≤ -Real.log r
          rw [neg_nonneg]
          exact Real.log_nonpos hr.1.le hr.2
        · dsimp only
          rw [neg_neg, Real.exp_log hr.1]
      rw [← hx_sum] at h_mem
      rw [← himg]
      exact image_closure_subset_closure_image hcont h_mem
    rw [← closure_Ioc (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact closure_minimal hsub_ioc isClosed_closure

/-- Finite products of `((3 * n + 5 : ℕ) : ℝ) / ((3 * n + 6 : ℕ) : ℝ)` over finite subsets of
`ℕ` are dense in `[0, 1]`. -/
theorem closure_finset_prod_three_mul_add_five_div_eq_Icc :
    closure {r : ℝ | ∃ I : Finset ℕ,
      r = ∏ n ∈ I, (((3 * n + 5 : ℕ) : ℝ) / ((3 * n + 6 : ℕ) : ℝ))} = Set.Icc 0 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc
    rintro r ⟨I, rfl⟩
    exact prod_three_mul_add_five_div_mem_Icc I
  · rw [← closure_finset_prod_ge_one_eq_Icc]
    refine closure_mono ?_
    rintro r ⟨I, _, hI⟩
    exact ⟨I, hI⟩

/-- For any `k : ℕ`, there exist `k` pairwise disjoint prime pairs `(p i, q i)` such that each
`q i` is odd and divides `p i + 1`. -/
theorem exists_pairwise_disjoint_prime_pairs_dvd_succ (k : ℕ) :
    ∃ p q : Fin k → ℕ,
      (∀ i, (p i).Prime ∧ (q i).Prime ∧ Odd (q i) ∧ q i ∣ p i + 1) ∧
      Pairwise fun i j ↦ Disjoint ({p i, q i} : Finset ℕ) {p j, q j} := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨p₀, q₀, h₀, hd₀⟩ := ih
    let S : Finset ℕ := Finset.univ.biUnion fun i : Fin k ↦ {p₀ i, q₀ i}
    let B : ℕ := max 2 (S.sup id) + 1
    obtain ⟨q_new, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes B
    have hq_gt_two : 2 < q_new := lt_of_lt_of_le (by omega) hq_ge
    have hq_odd : Odd q_new := hq_prime.odd_of_ne_two hq_gt_two.ne'
    have hq_not_mem : q_new ∉ S := by
      intro hmem
      have hle : q_new ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    have hq_coprime : (q_new - 1).Coprime q_new := by
      refine Nat.coprime_of_dvd' fun d _ hd1 hdq ↦ ?_
      have hsub : d ∣ q_new - (q_new - 1) := Nat.dvd_sub hdq hd1
      have heq : q_new - (q_new - 1) = 1 := by omega
      rwa [heq] at hsub
    let B' : ℕ := max q_new (S.sup id)
    obtain ⟨p_new, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq B' hq_prime.ne_zero hq_coprime
    have hp_not_mem : p_new ∉ S := by
      intro hmem
      have hle : p_new ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    have hmod1 : p_new + 1 ≡ q_new [MOD q_new] := by
      have h1 : p_new + 1 ≡ q_new - 1 + 1 [MOD q_new] := hp_mod.add_right 1
      have hsub : q_new - 1 + 1 = q_new := by omega
      rwa [hsub] at h1
    have hdvd : q_new ∣ p_new + 1 :=
      Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq, Nat.mod_self] using hmod1)
    refine ⟨Fin.snoc p₀ p_new, Fin.snoc q₀ q_new, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using ⟨hp_prime, hq_prime, hq_odd, hdvd⟩
      | cast j => simpa using h₀ j
    · intro i j hij
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j' =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [Finset.disjoint_left]
          intro x hx hx'
          have hxS : x ∈ S := Finset.mem_biUnion.2 ⟨j', Finset.mem_univ j', hx'⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> contradiction
      | cast i' =>
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [Finset.disjoint_right]
          intro x hx hx'
          have hxS : x ∈ S := Finset.mem_biUnion.2 ⟨i', Finset.mem_univ i', hx'⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> contradiction
        | cast j' =>
          simp only [Fin.snoc_castSucc]
          exact hd₀ fun h ↦ hij (congrArg Fin.castSucc h)

end Papers.arxiv_2403_05774

end
