module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, "Completely greedy coin
   sets", arXiv:2407.19137, https://arxiv.org/abs/2407.19137v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2407_19137.Defs

import Mathlib.Tactic

/-!
# Minimal Coin Purses and Greedy Coin Purse Bounds

This module formalizes Section 2 (minimal coin purses and optimality of the binary coin set) and
Section 3 Eq. (1) (counterexamples to the claimed optimal coin purse lower bound, the repaired
greedy coin purse formula, and the greedy cost upper bound) from Andrew J. Young,
*"Completely greedy coin sets"* (`arXiv:2407.19137`).

## Main declarations

* `Papers.arxiv_2407_19137.purseSums`: the finite set of nonempty subset sums of a list `ℓ`.
* `Papers.arxiv_2407_19137.IsCoinPurse`, `Papers.arxiv_2407_19137.optCoinPurseSize`,
  `Papers.arxiv_2407_19137.minCoinPurseSize`: coin purses for `1, …, N`, optimal coin purse
  size `f_N(C)`, and minimal coin purse size `f_N^*`.
* `Papers.arxiv_2407_19137.binaryCoinPurse`, `Papers.arxiv_2407_19137.prop_coin_purse`,
  `Papers.arxiv_2407_19137.prop_coin_purse_real`: proof that
  `f_N^* = ⌈log₂(N + 1)⌉ = Nat.clog 2 (N + 1)`, achieved by the binary coin purse
  `[1, 2, …, 2^(k - 1)]`, together with the `N = 99` example (`f_99^* = 7`).
* `Papers.arxiv_2407_19137.counterexample_eq_greedy_coin_purse_123`,
  `Papers.arxiv_2407_19137.counterexample_eq_greedy_coin_purse_125`,
  `Papers.arxiv_2407_19137.not_eq_greedy_coin_purse`: counterexamples demonstrating that the
  lower bound claimed in Section 3 Eq. (1) for `f_N(C)` fails even on finite completely greedy
  and completely unique coin sets.
* `Papers.arxiv_2407_19137.IsGreedyCoinPurse`,
  `Papers.arxiv_2407_19137.greedyCoinPurseSize`,
  `Papers.arxiv_2407_19137.greedyRep_apply_coin_le`,
  `Papers.arxiv_2407_19137.grdCost_le_sum_div`,
  `Papers.arxiv_2407_19137.greedyCoinPurseSize_eq_of_finite`: the repaired greedy coin purse
  formula and the unconditional greedy cost upper bound.

## Source correspondence

* Section 2: `purseSums`, `IsCoinPurse`, `optCoinPurseSize`, `minCoinPurseSize`,
  `clog_le_length_of_isCoinPurse`, `binaryCoinPurse`, `optCoinPurseSize_binary_prefix`,
  `prop_coin_purse`, `prop_coin_purse_real`, `minCoinPurseSize_99`, `isCoinPurse_binary_99`.
* Section 3: `counterexample_eq_greedy_coin_purse_123`,
  `counterexample_eq_greedy_coin_purse_125`, `not_eq_greedy_coin_purse`, `IsGreedyCoinPurse`,
  `greedyCoinPurseSize`, `greedyRep_apply_coin_le`, `grdCost_le_sum_div`,
  `greedyCoinPurseSize_eq_of_finite`.

## Formalization Notes

In Section 3 (`arXiv:2407.19137v1`), Eq. (1) states that for any finite coin set
`C = {c₁, …, cₙ}` and any `N ≥ cₙ`,
`f_N(C) ≥ ⌊N / cₙ⌋ + ∑_{k=1}^{n-1} ⌊(c_{k+1} - 1) / c_k⌋`.
This inequality does not hold in general, even when `C` is completely greedy and completely
unique:
1. For `C = {1, 2, 3}` and `N = 3`, the right-hand side equals `1 + 1 + 1 = 3`, whereas the
   purse `[1, 2]` represents all of `{1, 2, 3}`, giving `f_3(C) ≤ 2 < 3`.
2. For `C = {1, 2, 5}` (which is both completely greedy and completely unique) and `N = 5`,
   the right-hand side equals `1 + 1 + 2 = 4`, whereas `[1, 2, 2]` represents all of
   `{1, 2, 3, 4, 5}`, giving `f_5(C) ≤ 3 < 4`.

The intended lower bound (and exact equality) holds when `f_N(C)` is replaced by the minimum
size `greedyCoinPurseSize C N` of a *greedy coin purse*—a list `ℓ` containing at least
`greedyRep C m c` copies of every coin `c` for every `1 ≤ m ≤ N`. Moreover, the corresponding
upper bound on individual greedy representations (`greedyRep_apply_coin_le`) holds for every
coin set `C` without greediness assumptions, yielding the unconditional bound
`grd(N ; C) ≤ ⌊N / c_{n(N)}⌋ + ∑_{k=1}^{n(N)-1} ⌊(c_{k+1} - 1) / c_k⌋` for all `N ≥ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2407_19137

open Finset

/-! ### Nonempty subset sums of a coin list -/

/-- The finite set of nonempty subset sums of a list `ℓ` of coin denominations. -/
def purseSums (ℓ : List ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin ℓ.length)).powerset.erase ∅).image
    (fun S ↦ S.sum (fun i : Fin ℓ.length ↦ ℓ[i]))

/-- Definitional unfolding lemma for `purseSums`. -/
theorem purseSums_def (ℓ : List ℕ) :
    purseSums ℓ = ((Finset.univ : Finset (Fin ℓ.length)).powerset.erase ∅).image
      (fun S ↦ S.sum (fun i : Fin ℓ.length ↦ ℓ[i])) :=
  rfl

/-- Characterization of membership in `purseSums ℓ` via nonempty index subsets. -/
theorem mem_purseSums (ℓ : List ℕ) (m : ℕ) :
    m ∈ purseSums ℓ ↔
      ∃ S : Finset (Fin ℓ.length), S.Nonempty ∧ S.sum (fun i : Fin ℓ.length ↦ ℓ[i]) = m := by
  simp [purseSums_def, Finset.nonempty_iff_ne_empty]

/-- The empty list has no nonempty subset sums. -/
@[simp]
theorem purseSums_nil : purseSums [] = ∅ := by
  ext m
  rw [mem_purseSums]
  simp only [List.length_nil, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro S hS
  exact absurd (Finset.eq_empty_of_isEmpty S) hS.ne_empty

/-- A list of length `n` has at most `2 ^ n - 1` nonempty subset sums. -/
theorem purseSums_card_le (ℓ : List ℕ) : (purseSums ℓ).card ≤ 2 ^ ℓ.length - 1 := by
  rw [purseSums_def]
  calc
    (((Finset.univ : Finset (Fin ℓ.length)).powerset.erase ∅).image
        (fun S ↦ S.sum (fun i : Fin ℓ.length ↦ ℓ[i]))).card
      ≤ ((Finset.univ : Finset (Fin ℓ.length)).powerset.erase ∅).card :=
        Finset.card_image_le
    _ = (Finset.univ : Finset (Fin ℓ.length)).powerset.card - 1 :=
        Finset.card_erase_of_mem (Finset.empty_mem_powerset _)
    _ = 2 ^ ℓ.length - 1 := by
        rw [Finset.card_powerset, Finset.card_fin]

private theorem mem_purseSums_singleton (a : ℕ) : a ∈ purseSums [a] := by
  rw [mem_purseSums]
  exact ⟨{0}, Finset.singleton_nonempty 0, by simp⟩

private theorem mem_purseSums_append_left {ℓ₁ ℓ₂ : List ℕ} {m : ℕ}
    (hm : m ∈ purseSums ℓ₁) : m ∈ purseSums (ℓ₁ ++ ℓ₂) := by
  rw [mem_purseSums] at hm ⊢
  obtain ⟨S, hS, rfl⟩ := hm
  let f : Fin ℓ₁.length ↪ Fin (ℓ₁ ++ ℓ₂).length :=
    ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  refine ⟨S.map f, hS.map, ?_⟩
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact List.getElem_append_left i.isLt

private theorem mem_purseSums_append_right {ℓ₁ ℓ₂ : List ℕ} {m : ℕ}
    (hm : m ∈ purseSums ℓ₂) : m ∈ purseSums (ℓ₁ ++ ℓ₂) := by
  rw [mem_purseSums] at hm ⊢
  obtain ⟨S, hS, rfl⟩ := hm
  let g : Fin ℓ₂.length ↪ Fin (ℓ₁ ++ ℓ₂).length :=
    ⟨fun j ↦ ⟨ℓ₁.length + j.1, by simp⟩,
      fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩
  refine ⟨S.map g, hS.map, ?_⟩
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgj : (g j).1 = ℓ₁.length + j.1 := rfl
  change (ℓ₁ ++ ℓ₂)[(g j).1] = ℓ₂[j.1]
  rw [List.getElem_append_right (by rw [hgj]; exact Nat.le_add_right _ _)]
  simp [hgj]

private theorem add_mem_purseSums_append {ℓ₁ ℓ₂ : List ℕ} {m₁ m₂ : ℕ}
    (hm₁ : m₁ ∈ purseSums ℓ₁) (hm₂ : m₂ ∈ purseSums ℓ₂) :
    m₁ + m₂ ∈ purseSums (ℓ₁ ++ ℓ₂) := by
  rw [mem_purseSums] at hm₁ hm₂ ⊢
  obtain ⟨S₁, hS₁, rfl⟩ := hm₁
  obtain ⟨S₂, _, rfl⟩ := hm₂
  let f : Fin ℓ₁.length ↪ Fin (ℓ₁ ++ ℓ₂).length :=
    ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let g : Fin ℓ₂.length ↪ Fin (ℓ₁ ++ ℓ₂).length :=
    ⟨fun j ↦ ⟨ℓ₁.length + j.1, by simp⟩,
      fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩
  have hdisj : Disjoint (S₁.map f) (S₂.map g) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨j, _, hj⟩
    have hfi : (f i).1 = i.1 := rfl
    have hgj : (g j).1 = ℓ₁.length + j.1 := rfl
    have hij : (g j).1 = (f i).1 := congrArg Fin.val hj
    omega
  refine ⟨S₁.map f ∪ S₂.map g, hS₁.map.mono Finset.subset_union_left, ?_⟩
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact List.getElem_append_left i.isLt
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : (g j).1 = ℓ₁.length + j.1 := rfl
    change (ℓ₁ ++ ℓ₂)[(g j).1] = ℓ₂[j.1]
    rw [List.getElem_append_right (by rw [hgj]; exact Nat.le_add_right _ _)]
    simp [hgj]

/-! ### Optimal and minimal coin purses -/

/-- A list `ℓ` of denominations from `C` is a coin purse for `N` if every positive integer
`m ∈ {1, …, N}` occurs as a nonempty subset sum of `ℓ`. -/
def IsCoinPurse (C : Set ℕ) (N : ℕ) (ℓ : List ℕ) : Prop :=
  (∀ c ∈ ℓ, c ∈ C) ∧ ∀ m ∈ Finset.Icc 1 N, m ∈ purseSums ℓ

/-- Definitional unfolding lemma for `IsCoinPurse`. -/
theorem isCoinPurse_def (C : Set ℕ) (N : ℕ) (ℓ : List ℕ) :
    IsCoinPurse C N ℓ ↔ (∀ c ∈ ℓ, c ∈ C) ∧ ∀ m ∈ Finset.Icc 1 N, m ∈ purseSums ℓ :=
  Iff.rfl

/-- Characterization of `IsCoinPurse`. -/
@[simp, grind =]
theorem isCoinPurse_iff (C : Set ℕ) (N : ℕ) (ℓ : List ℕ) :
    IsCoinPurse C N ℓ ↔ (∀ c ∈ ℓ, c ∈ C) ∧ ∀ m ∈ Finset.Icc 1 N, m ∈ purseSums ℓ :=
  Iff.rfl

/-- A coin purse for `N` is also a coin purse for any `M ≤ N`. -/
theorem IsCoinPurse.mono_nat {C : Set ℕ} {M N : ℕ} {ℓ : List ℕ} (hMN : M ≤ N)
    (hℓ : IsCoinPurse C N ℓ) : IsCoinPurse C M ℓ :=
  ⟨hℓ.1, fun m hm ↦ hℓ.2 m (Finset.Icc_subset_Icc_right hMN hm)⟩

/-- A coin purse using denominations from `S` is also a coin purse using `C` when `S ⊆ C`. -/
theorem IsCoinPurse.mono_set {S C : Set ℕ} {N : ℕ} {ℓ : List ℕ} (hSC : S ⊆ C)
    (hℓ : IsCoinPurse S N ℓ) : IsCoinPurse C N ℓ :=
  ⟨fun c hc ↦ hSC (hℓ.1 c hc), hℓ.2⟩

/-- The size `f_N(C)` of an optimal coin purse for `C` covering transactions `1, …, N`. -/
noncomputable def optCoinPurseSize (C : Set ℕ) (N : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ ℓ, IsCoinPurse C N ℓ ∧ ℓ.length = n}

/-- Definitional unfolding lemma for `optCoinPurseSize`. -/
theorem optCoinPurseSize_def (C : Set ℕ) (N : ℕ) :
    optCoinPurseSize C N = sInf {n : ℕ | ∃ ℓ, IsCoinPurse C N ℓ ∧ ℓ.length = n} :=
  rfl

/-- The size `f_N^*` of a minimal coin purse minimized over all coin sets. -/
noncomputable def minCoinPurseSize (N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ C, IsCoinSet C ∧ optCoinPurseSize C N = m}

/-- Definitional unfolding lemma for `minCoinPurseSize`. -/
theorem minCoinPurseSize_def (N : ℕ) :
    minCoinPurseSize N = sInf {m : ℕ | ∃ C, IsCoinSet C ∧ optCoinPurseSize C N = m} :=
  rfl

/-- Every coin set admits a coin purse for `N` (namely `N` copies of `1`). -/
theorem exists_isCoinPurse {C : Set ℕ} (hC : IsCoinSet C) (N : ℕ) :
    ∃ ℓ, IsCoinPurse C N ℓ := by
  refine ⟨List.replicate N 1, ?_, ?_⟩
  · intro c hc
    rw [List.eq_of_mem_replicate hc]
    exact hC.one_mem
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rcases hm with ⟨hm1, hmN⟩
    rw [mem_purseSums]
    set S : Finset (Fin (List.replicate N 1).length) :=
      Finset.univ.filter (fun i ↦ i.1 < m)
    have hlen : 0 < (List.replicate N 1).length := by
      simp only [List.length_replicate]
      omega
    have hS_ne : S.Nonempty :=
      ⟨⟨0, hlen⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩⟩
    refine ⟨S, hS_ne, ?_⟩
    have hconst : ∀ i ∈ S, (List.replicate N 1)[i] = 1 :=
      fun i _ ↦ by simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
    have hbij : S = (Finset.range m).attach.map
        ⟨fun i ↦ ⟨i.1, by
            simp only [List.length_replicate]
            have := Finset.mem_range.mp i.2
            omega⟩,
          fun a b h ↦ Subtype.ext (Fin.ext_iff.mp h)⟩ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi
        exact ⟨i.1, hi, Fin.ext rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact hk
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Every coin set admits an optimal coin purse achieving `optCoinPurseSize C N`. -/
theorem exists_optCoinPurse {C : Set ℕ} (hC : IsCoinSet C) (N : ℕ) :
    ∃ ℓ, IsCoinPurse C N ℓ ∧ ℓ.length = optCoinPurseSize C N := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_isCoinPurse hC N
  exact Nat.sInf_mem (s := {n : ℕ | ∃ ℓ, IsCoinPurse C N ℓ ∧ ℓ.length = n})
    ⟨ℓ₀.length, ℓ₀, hℓ₀, rfl⟩

/-- Any coin purse for `(C, N)` has length at least `optCoinPurseSize C N`. -/
theorem optCoinPurseSize_le {C : Set ℕ} {N : ℕ} {ℓ : List ℕ} (hℓ : IsCoinPurse C N ℓ) :
    optCoinPurseSize C N ≤ ℓ.length :=
  Nat.sInf_le ⟨ℓ, hℓ, rfl⟩

/-- Lower bound criterion for `optCoinPurseSize C N`. -/
theorem le_optCoinPurseSize {C : Set ℕ} (hC : IsCoinSet C) {N m : ℕ}
    (hm : ∀ ℓ, IsCoinPurse C N ℓ → m ≤ ℓ.length) : m ≤ optCoinPurseSize C N := by
  obtain ⟨ℓ, hℓ, hlen⟩ := exists_optCoinPurse hC N
  exact hlen ▸ hm ℓ hℓ

/-- For any coin set `C`, `minCoinPurseSize N ≤ optCoinPurseSize C N`. -/
theorem minCoinPurseSize_le_optCoinPurseSize {C : Set ℕ} (hC : IsCoinSet C) (N : ℕ) :
    minCoinPurseSize N ≤ optCoinPurseSize C N :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- Lower bound criterion for `minCoinPurseSize N`. -/
theorem le_minCoinPurseSize {N m : ℕ}
    (hm : ∀ C, IsCoinSet C → m ≤ optCoinPurseSize C N) : m ≤ minCoinPurseSize N := by
  obtain ⟨C, hC, hopt⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ C, IsCoinSet C ∧ optCoinPurseSize C N = k})
    ⟨optCoinPurseSize ({1} : Set ℕ) N, {1}, isCoinSet_singleton_one, rfl⟩
  rw [minCoinPurseSize_def, ← hopt]
  exact hm C hC

/-! ### Minimal coin purse theorem and binary coin purse -/

/-- Any coin purse covering `1, …, N` has length at least `Nat.clog 2 (N + 1)`. -/
theorem clog_le_length_of_isCoinPurse {C : Set ℕ} {N : ℕ} {ℓ : List ℕ}
    (hℓ : IsCoinPurse C N ℓ) : Nat.clog 2 (N + 1) ≤ ℓ.length := by
  have hsub : Finset.Icc 1 N ⊆ purseSums ℓ := hℓ.2
  have hcard1 : N ≤ (purseSums ℓ).card := by
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have hcard2 : (purseSums ℓ).card ≤ 2 ^ ℓ.length - 1 := purseSums_card_le ℓ
  have hpow_pos : 1 ≤ 2 ^ ℓ.length := Nat.one_le_two_pow
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)

/-- The `k`-element binary coin purse `[1, 2, 4, …, 2^(k - 1)]`. -/
def binaryCoinPurse (k : ℕ) : List ℕ :=
  (List.range k).map (2 ^ ·)

/-- Definitional unfolding lemma for `binaryCoinPurse`. -/
theorem binaryCoinPurse_def (k : ℕ) :
    binaryCoinPurse k = (List.range k).map (2 ^ ·) :=
  rfl

/-- The binary coin purse of order `k` has length `k`. -/
@[simp]
theorem binaryCoinPurse_length (k : ℕ) : (binaryCoinPurse k).length = k := by
  simp [binaryCoinPurse]

/-- Every denomination in `binaryCoinPurse k` belongs to `prefixCoinSet binaryCoinSet k`. -/
theorem mem_binaryCoinPurse_mem_prefix {k c : ℕ} (hc : c ∈ binaryCoinPurse k) :
    c ∈ prefixCoinSet binaryCoinSet k := by
  rw [binaryCoinPurse_def, List.mem_map] at hc
  rcases hc with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  rw [mem_prefixCoinSet]
  refine ⟨(mem_binaryCoinSet).mpr ⟨i, rfl⟩, i + 1, by omega, by omega, ?_⟩
  rw [coin_binaryCoinSet (by omega), Nat.add_sub_cancel]

/-- The `k`-element binary coin purse represents all transactions `1, …, 2^k - 1` using
denominations from the `k`-element binary prefix `{1, 2, …, 2^(k - 1)}`. -/
theorem isCoinPurse_binaryCoinPurse (k : ℕ) :
    IsCoinPurse (prefixCoinSet binaryCoinSet k) (2 ^ k - 1) (binaryCoinPurse k) := by
  induction k with
  | zero =>
    refine ⟨fun c hc ↦ absurd hc (by simp [binaryCoinPurse]), fun m hm ↦ ?_⟩
    simp at hm
  | succ k ih =>
    refine ⟨fun c hc ↦ mem_binaryCoinPurse_mem_prefix hc, fun m hm ↦ ?_⟩
    rw [Finset.mem_Icc] at hm
    have hsplit : binaryCoinPurse (k + 1) = binaryCoinPurse k ++ [2 ^ k] := by
      simp [binaryCoinPurse_def, List.range_succ]
    rw [hsplit]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rcases lt_trichotomy m (2 ^ k) with hlt | rfl | hgt
    · exact mem_purseSums_append_left
        (ih.2 m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩))
    · exact mem_purseSums_append_right (mem_purseSums_singleton (2 ^ k))
    · set r := m - 2 ^ k
      have hr : r ∈ Finset.Icc 1 (2 ^ k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum : r + 2 ^ k ∈ purseSums (binaryCoinPurse k ++ [2 ^ k]) :=
        add_mem_purseSums_append (ih.2 r hr) (mem_purseSums_singleton (2 ^ k))
      have hmr : r + 2 ^ k = m := Nat.sub_add_cancel hgt.le
      rwa [hmr] at hsum

/-- The `Nat.clog 2 (N + 1)`-element prefix of the binary coin set has optimal coin purse size
`Nat.clog 2 (N + 1)` for transactions up to `N`. -/
theorem optCoinPurseSize_binary_prefix (N : ℕ) :
    optCoinPurseSize (prefixCoinSet binaryCoinSet (Nat.clog 2 (N + 1))) N =
      Nat.clog 2 (N + 1) := by
  set k := Nat.clog 2 (N + 1)
  rcases eq_or_ne N 0 with rfl | hN
  · have hk0 : k = 0 := by simp [k]
    rw [hk0]
    apply Nat.eq_zero_of_le_zero
    exact optCoinPurseSize_le (C := prefixCoinSet binaryCoinSet 0) (N := 0) (ℓ := [])
      ⟨fun c hc ↦ absurd hc (List.not_mem_nil), fun m hm ↦ by simp at hm⟩
  · have hk1 : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
    have hC : IsCoinSet (prefixCoinSet binaryCoinSet k) :=
      isCoinSet_prefixCoinSet isCoinSet_binaryCoinSet hk1
    apply Nat.le_antisymm
    · have hle : N ≤ 2 ^ k - 1 := by
        have hpow : N + 1 ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
        omega
      have hp : IsCoinPurse (prefixCoinSet binaryCoinSet k) N (binaryCoinPurse k) :=
        (isCoinPurse_binaryCoinPurse k).mono_nat hle
      simpa using optCoinPurseSize_le hp
    · exact le_optCoinPurseSize hC fun ℓ hℓ ↦ clog_le_length_of_isCoinPurse hℓ

/-- The minimal coin purse size for transactions `1, …, N` equals `Nat.clog 2 (N + 1)`. -/
theorem prop_coin_purse (N : ℕ) :
    minCoinPurseSize N = Nat.clog 2 (N + 1) := by
  set k := Nat.clog 2 (N + 1)
  apply Nat.le_antisymm
  · rcases eq_or_ne N 0 with rfl | hN
    · change minCoinPurseSize 0 ≤ 0
      refine le_trans (minCoinPurseSize_le_optCoinPurseSize isCoinSet_singleton_one 0) ?_
      exact optCoinPurseSize_le (C := ({1} : Set ℕ)) (N := 0) (ℓ := [])
        ⟨fun c hc ↦ absurd hc (List.not_mem_nil), fun m hm ↦ by simp at hm⟩
    · have hk1 : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
      have hC : IsCoinSet (prefixCoinSet binaryCoinSet k) :=
        isCoinSet_prefixCoinSet isCoinSet_binaryCoinSet hk1
      calc
        minCoinPurseSize N
          ≤ optCoinPurseSize (prefixCoinSet binaryCoinSet k) N :=
            minCoinPurseSize_le_optCoinPurseSize hC N
        _ = k := optCoinPurseSize_binary_prefix N
  · exact le_minCoinPurseSize fun C hC ↦
      le_optCoinPurseSize hC fun ℓ hℓ ↦ clog_le_length_of_isCoinPurse hℓ

private theorem nat_clog_two_eq_nat_ceil_log (N : ℕ) :
    Nat.clog 2 (N + 1) = ⌈Real.log (N + 1) / Real.log 2⌉₊ := by
  rw [Real.log_div_log]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · set k := Nat.clog 2 (N + 1)
    have hk1 : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h12 : (1 : ℝ) < 2 := by norm_num
    have hle_pow : N + 1 ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
    have hlt_pow : 2 ^ (k - 1) < N + 1 := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have hle_real : Real.logb 2 ((N : ℝ) + 1) ≤ (k : ℝ) := by
      rw [Real.logb_le_iff_le_rpow h12 hpos, Real.rpow_natCast]
      exact_mod_cast hle_pow
    have hlt_real : ((k - 1 : ℕ) : ℝ) < Real.logb 2 ((N : ℝ) + 1) := by
      rw [Real.lt_logb_iff_rpow_lt h12 hpos, Real.rpow_natCast]
      exact_mod_cast hlt_pow
    have hceil_le : ⌈Real.logb 2 ((N : ℝ) + 1)⌉₊ ≤ k := Nat.ceil_le.mpr hle_real
    have hlt_ceil : k - 1 < ⌈Real.logb 2 ((N : ℝ) + 1)⌉₊ := Nat.lt_ceil.mpr hlt_real
    omega

/-- Real-logarithm form of the minimal coin purse formula: `f_N^* = ⌈log₂(N + 1)⌉`. -/
theorem prop_coin_purse_real (N : ℕ) :
    (minCoinPurseSize N : ℝ) = ⌈Real.log (N + 1) / Real.log 2⌉₊ := by
  rw [prop_coin_purse, nat_clog_two_eq_nat_ceil_log]

/-- For `N = 99`, the minimal coin purse size is `7`. -/
theorem minCoinPurseSize_99 : minCoinPurseSize 99 = 7 := by
  rw [prop_coin_purse]
  decide

/-- The `7`-element binary coin purse `[1, 2, 4, 8, 16, 32, 64]` is a coin purse for `N = 99`
using `{1, 2, 4, 8, 16, 32, 64}`. -/
theorem isCoinPurse_binary_99 :
    IsCoinPurse (prefixCoinSet binaryCoinSet 7) 99 (binaryCoinPurse 7) :=
  (isCoinPurse_binaryCoinPurse 7).mono_nat (by decide)

/-! ### Counterexamples to the claimed optimal coin purse lower bound -/

private theorem isUnique_singleton_one : IsUnique ({1} : Set ℕ) := by
  rw [isUnique_iff]
  intro n _
  refine ⟨Finsupp.single 1 n, ⟨IsRep.single_one isCoinSet_singleton_one n, ?_⟩, ?_⟩
  · have hopt : optCost ({1} : Set ℕ) n = n := by
      apply Nat.le_antisymm (optCost_le_self isCoinSet_singleton_one n)
      refine le_optCost isCoinSet_singleton_one fun α hα ↦ ?_
      have hsupp : α.support ⊆ {1} := fun _ hx ↦ Finset.mem_singleton.mpr (hα.1 hx)
      have hsum := hα.2
      rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp),
        Finset.sum_singleton, mul_one] at hsum
      rw [repCost_def, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl),
        Finset.sum_singleton]
      omega
    rw [hopt, repCost_single]
  · rintro β ⟨hβ, _⟩
    have hsupp : β.support ⊆ {1} := fun _ hx ↦ Finset.mem_singleton.mpr (hβ.1 hx)
    have hsum := hβ.2
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp),
      Finset.sum_singleton, mul_one] at hsum
    ext x
    by_cases hx : x = 1
    · subst hx
      simp [hsum]
    · have hnot : x ∉ β.support := fun h ↦ hx (Finset.mem_singleton.mp (hsupp h))
      rw [Finsupp.notMem_support_iff.mp hnot]
      simp [hx]

private theorem isUnique_pair {a : ℕ} (ha : 0 < a) : IsUnique ({1, a} : Set ℕ) := by
  rcases eq_or_ne a 1 with rfl | ha1
  · simpa using isUnique_singleton_one
  · have ha2 : 2 ≤ a := by omega
    have hC := isCoinSet_pair ha
    rw [isUnique_iff]
    intro n _
    obtain ⟨q, r, hqr, hr_lt⟩ : ∃ q r, q * a + r = n ∧ r < a :=
      ⟨n / a, n % a, by rw [Nat.mul_comm]; exact Nat.div_add_mod n a, Nat.mod_lt n ha⟩
    let α₀ : ℕ →₀ ℕ := Finsupp.single a q + Finsupp.single 1 r
    have hα₀_rep : IsRep ({1, a} : Set ℕ) n α₀ := by
      have ha_mem : a ∈ ({1, a} : Set ℕ) := Set.mem_insert_of_mem 1 (Set.mem_singleton a)
      have h1 : IsRep ({1, a} : Set ℕ) (q * a) (Finsupp.single a q) := by
        refine ⟨fun x hx ↦ ?_, by simp⟩
        rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hx) with rfl
        exact ha_mem
      have h2 : IsRep ({1, a} : Set ℕ) r (Finsupp.single 1 r) := IsRep.single_one hC r
      simpa [α₀, hqr] using h1.add h2
    have hα₀_cost : repCost α₀ = q + r := by
      simp [α₀]
    have hlb : ∀ β, IsRep ({1, a} : Set ℕ) n β →
        q + r ≤ repCost β ∧ (repCost β = q + r → β = α₀) := by
      intro β hβ
      have hsupp : β.support ⊆ {1, a} := by
        intro x hx
        rcases hβ.1 hx with rfl | rfl <;> simp
      have hsum := hβ.2
      rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp),
        Finset.sum_pair (by omega), mul_one] at hsum
      have hcost : repCost β = β 1 + β a := by
        rw [repCost_def, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl),
          Finset.sum_pair (by omega)]
      have hqa : β a ≤ q := by
        by_contra hlt
        have hmul_le : (q + 1) * a ≤ β a * a := Nat.mul_le_mul_right a (by omega)
        nlinarith
      have hmul : (q - β a) * a = q * a - β a * a := Nat.sub_mul q (β a) a
      have hmul_le : β a * a ≤ q * a := Nat.mul_le_mul_right a hqa
      have hβ1 : β 1 = (q - β a) * a + r := by omega
      have h1_ge : q - β a ≤ (q - β a) * a := Nat.le_mul_of_pos_right _ ha
      refine ⟨by omega, fun heq ↦ ?_⟩
      have hmul2 : 2 * (q - β a) ≤ (q - β a) * a := by
        rw [mul_comm 2 (q - β a)]
        exact Nat.mul_le_mul_left (q - β a) ha2
      have hba : β a = q := by omega
      have hb1 : β 1 = r := by omega
      ext x
      by_cases hx1 : x = 1
      · subst hx1
        simp only [α₀, hb1, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      · by_cases hxa : x = a
        · subst hxa
          simp only [α₀, hba, Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega
        · have hnot : x ∉ β.support := fun h ↦ by
            rcases Finset.mem_insert.mp (hsupp h) with rfl | hmem
            · exact hx1 rfl
            · exact hxa (Finset.mem_singleton.mp hmem)
          rw [Finsupp.notMem_support_iff.mp hnot]
          simp only [α₀, Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega
    have hopt : optCost ({1, a} : Set ℕ) n = q + r := by
      apply Nat.le_antisymm
      · exact hα₀_cost ▸ optCost_le hα₀_rep
      · exact le_optCost hC fun β hβ ↦ (hlb β hβ).1
    refine ⟨α₀, ⟨hα₀_rep, hopt ▸ hα₀_cost⟩, fun β ⟨hβ_rep, hβ_cost⟩ ↦ ?_⟩
    exact (hlb β hβ_rep).2 (hopt ▸ hβ_cost)

private theorem isCoinSet_123 : IsCoinSet ({1, 2, 3} : Set ℕ) := by
  rw [isCoinSet_iff]
  refine ⟨by simp, ?_⟩
  rintro c (rfl | rfl | rfl) <;> decide

private theorem isGreedy_123 : IsGreedy ({1, 2, 3} : Set ℕ) := by
  have hC := isCoinSet_123
  rw [isGreedy_iff_forall_le hC]
  intro n _
  obtain ⟨q, r, hqr, hr_lt⟩ : ∃ q r, q * 3 + r = n ∧ r < 3 :=
    ⟨n / 3, n % 3, by rw [Nat.mul_comm]; exact Nat.div_add_mod n 3, Nat.mod_lt n (by decide)⟩
  have hmax : ∀ c ∈ ({1, 2, 3} : Set ℕ), c ≤ 3 := by
    rintro c (rfl | rfl | rfl) <;> omega
  have h3_mem : (3 : ℕ) ∈ ({1, 2, 3} : Set ℕ) := by simp
  have hgrd_r : grdCost ({1, 2, 3} : Set ℕ) r ≤ if r = 0 then 0 else 1 := by
    by_cases hr0 : r = 0
    · subst hr0
      simp
    · have hr_mem : r ∈ ({1, 2, 3} : Set ℕ) := by
        rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;> simp
      rw [grdCost_eq_one_of_mem hC hr_mem, ite_eq_right hr0]
  have hgrd_n : grdCost ({1, 2, 3} : Set ℕ) n ≤ q + (if r = 0 then 0 else 1) := by
    rw [← hqr, grdCost_add_max hC h3_mem hmax q r]
    omega
  refine le_trans hgrd_n (le_optCost hC fun α hα ↦ ?_)
  have hsupp : α.support ⊆ ({1, 2, 3} : Finset ℕ) := by
    intro x hx
    rcases hα.1 hx with rfl | rfl | rfl <;> simp
  have hsum := hα.2
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp)] at hsum
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, mul_one] at hsum
  rw [Finset.sum_pair (by decide)] at hsum
  have hcost : repCost α = α 1 + α 2 + α 3 := by
    rw [repCost_def, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl)]
    simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert]
    rw [Finset.sum_pair (by decide)]
    ring
  split_ifs with hr0 <;> omega

private theorem forall_subCoinSet_three {a b : ℕ} {P : Set ℕ → Prop}
    (h1 : P {1}) (h1a : P {1, a}) (h1b : P {1, b}) (h1ab : P {1, a, b}) :
    ∀ S, IsSubCoinSet S {1, a, b} → P S := by
  intro S hSC
  rw [isSubCoinSet_iff] at hSC
  rcases hSC with ⟨hsub, h1S⟩
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · have hEq : S = ({1, a, b} : Set ℕ) := by
      ext x
      refine ⟨fun hx ↦ hsub hx, ?_⟩
      rintro (rfl | rfl | rfl) <;> assumption
    exact hEq ▸ h1ab
  · have hEq : S = ({1, a} : Set ℕ) := by
      ext x
      refine ⟨fun hx ↦ ?_, ?_⟩
      · rcases hsub hx with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hx hb
      · rintro (rfl | rfl) <;> assumption
    exact hEq ▸ h1a
  · have hEq : S = ({1, b} : Set ℕ) := by
      ext x
      refine ⟨fun hx ↦ ?_, ?_⟩
      · rcases hsub hx with rfl | rfl | rfl
        · simp
        · exact absurd hx ha
        · simp
      · rintro (rfl | rfl) <;> assumption
    exact hEq ▸ h1b
  · have hEq : S = ({1} : Set ℕ) := by
      ext x
      refine ⟨fun hx ↦ ?_, ?_⟩
      · rcases hsub hx with rfl | rfl | rfl
        · simp
        · exact absurd hx ha
        · exact absurd hx hb
      · rintro rfl
        exact h1S
    exact hEq ▸ h1

private theorem isCompletelyGreedy_123 : IsCompletelyGreedy ({1, 2, 3} : Set ℕ) := by
  rw [isCompletelyGreedy_iff]
  exact forall_subCoinSet_three isGreedy_singleton_one
    (isGreedy_pair (by decide)) (isGreedy_pair (by decide)) isGreedy_123

private theorem isCoinSet_125 : IsCoinSet ({1, 2, 5} : Set ℕ) := by
  rw [isCoinSet_iff]
  refine ⟨by simp, ?_⟩
  rintro c (rfl | rfl | rfl) <;> decide

private theorem isGreedy_and_unique_125 :
    IsGreedy ({1, 2, 5} : Set ℕ) ∧ IsUnique ({1, 2, 5} : Set ℕ) := by
  have hC := isCoinSet_125
  have h5_mem : (5 : ℕ) ∈ ({1, 2, 5} : Set ℕ) := by simp
  have h2_mem : (2 : ℕ) ∈ ({1, 2, 5} : Set ℕ) := by simp
  have h1_mem : (1 : ℕ) ∈ ({1, 2, 5} : Set ℕ) := by simp
  have hmax : ∀ c ∈ ({1, 2, 5} : Set ℕ), c ≤ 5 := by
    rintro c (rfl | rfl | rfl) <;> omega
  have hgc3 : greatestCoin ({1, 2, 5} : Set ℕ) 3 = 2 := by
    rw [greatestCoin_eq_iff hC (by decide)]
    refine ⟨h2_mem, by decide, ?_⟩
    rintro x (rfl | rfl | rfl) hx <;> omega
  have hgc4 : greatestCoin ({1, 2, 5} : Set ℕ) 4 = 2 := by
    rw [greatestCoin_eq_iff hC (by decide)]
    refine ⟨h2_mem, by decide, ?_⟩
    rintro x (rfl | rfl | rfl) hx <;> omega
  have hgrd_rem : ∀ r < 5,
      grdCost ({1, 2, 5} : Set ℕ) r = if r = 0 then 0 else if r ≤ 2 then 1 else 2 := by
    intro r hr
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
      rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [grdCost_eq_one_of_mem hC h1_mem]
      decide
    · rw [grdCost_eq_one_of_mem hC h2_mem]
      decide
    · rw [grdCost_of_pos hC.1 (by decide), hgc3, grdCost_eq_one_of_mem hC h1_mem]
      decide
    · rw [grdCost_of_pos hC.1 (by decide), hgc4, grdCost_eq_one_of_mem hC h2_mem]
      decide
  have hkey : ∀ n : ℕ, ∃ α₀ : ℕ →₀ ℕ,
      IsRep ({1, 2, 5} : Set ℕ) n α₀ ∧
      repCost α₀ = grdCost ({1, 2, 5} : Set ℕ) n ∧
      ∀ β, IsRep ({1, 2, 5} : Set ℕ) n β →
        repCost α₀ ≤ repCost β ∧ (repCost β = repCost α₀ → β = α₀) := by
    intro n
    obtain ⟨q, r, hqr, hr_lt⟩ : ∃ q r, q * 5 + r = n ∧ r < 5 :=
      ⟨n / 5, n % 5, by rw [Nat.mul_comm]; exact Nat.div_add_mod n 5, Nat.mod_lt n (by decide)⟩
    have hgrd_n : grdCost ({1, 2, 5} : Set ℕ) n =
        q + (if r = 0 then 0 else if r ≤ 2 then 1 else 2) := by
      rw [← hqr, grdCost_add_max hC h5_mem hmax q r, hgrd_rem r hr_lt]
    let α₀ : ℕ →₀ ℕ :=
      Finsupp.single 5 q + Finsupp.single 2 (r / 2) + Finsupp.single 1 (r % 2)
    have hα₀_rep : IsRep ({1, 2, 5} : Set ℕ) n α₀ := by
      have h5 : IsRep ({1, 2, 5} : Set ℕ) (q * 5) (Finsupp.single 5 q) :=
        ⟨fun x hx ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)) ▸ h5_mem,
          by simp⟩
      have h2 : IsRep ({1, 2, 5} : Set ℕ) ((r / 2) * 2) (Finsupp.single 2 (r / 2)) :=
        ⟨fun x hx ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)) ▸ h2_mem,
          by simp⟩
      have h1 : IsRep ({1, 2, 5} : Set ℕ) (r % 2) (Finsupp.single 1 (r % 2)) :=
        IsRep.single_one hC (r % 2)
      have hsum : q * 5 + (r / 2) * 2 + r % 2 = n := by omega
      simpa [α₀, hsum] using (h5.add h2).add h1
    have hα₀_cost : repCost α₀ = grdCost ({1, 2, 5} : Set ℕ) n := by
      rw [hgrd_n]
      simp only [α₀, repCost_add, repCost_single]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
        rfl | rfl | rfl | rfl | rfl <;> simp
    refine ⟨α₀, hα₀_rep, hα₀_cost, fun β hβ ↦ ?_⟩
    have hsupp : β.support ⊆ ({1, 2, 5} : Finset ℕ) := by
      intro x hx
      rcases hβ.1 hx with rfl | rfl | rfl <;> simp
    have hsum := hβ.2
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp)] at hsum
    simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, mul_one] at hsum
    rw [Finset.sum_pair (by decide)] at hsum
    have hcost : repCost β = β 1 + β 2 + β 5 := by
      rw [repCost_def, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl)]
      simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
        not_false_eq_true, Finset.sum_insert]
      rw [Finset.sum_pair (by decide)]
      ring
    have hle_cost : repCost α₀ ≤ repCost β := by
      rw [hα₀_cost, hgrd_n, hcost]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
        rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    refine ⟨hle_cost, fun heq ↦ ?_⟩
    rw [hα₀_cost, hgrd_n, hcost] at heq
    have hb5 : β 5 = q := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
        rfl | rfl | rfl | rfl | rfl <;> simp at heq ⊢ <;> omega
    have hb2 : β 2 = r / 2 := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
        rfl | rfl | rfl | rfl | rfl <;> simp at heq ⊢ <;> omega
    have hb1 : β 1 = r % 2 := by omega
    ext x
    by_cases hx1 : x = 1
    · subst hx1
      simp only [α₀, hb1, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    · by_cases hx2 : x = 2
      · subst hx2
        simp only [α₀, hb2, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      · by_cases hx5 : x = 5
        · subst hx5
          simp only [α₀, hb5, Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega
        · have hnot : x ∉ β.support := fun h ↦ by
            rcases Finset.mem_insert.mp (hsupp h) with rfl | hmem
            · exact hx1 rfl
            · rcases Finset.mem_insert.mp hmem with rfl | hmem'
              · exact hx2 rfl
              · exact hx5 (Finset.mem_singleton.mp hmem')
          rw [Finsupp.notMem_support_iff.mp hnot]
          simp only [α₀, Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega
  refine ⟨?_, ?_⟩
  · rw [isGreedy_iff]
    intro n _
    obtain ⟨α₀, hα₀, hcost, hmin⟩ := hkey n
    have hopt : optCost ({1, 2, 5} : Set ℕ) n = repCost α₀ :=
      le_antisymm (optCost_le hα₀) (le_optCost hC fun β hβ ↦ (hmin β hβ).1)
    rw [hopt, hcost]
  · rw [isUnique_iff]
    intro n _
    obtain ⟨α₀, hα₀, _, hmin⟩ := hkey n
    have hopt : optCost ({1, 2, 5} : Set ℕ) n = repCost α₀ :=
      le_antisymm (optCost_le hα₀) (le_optCost hC fun β hβ ↦ (hmin β hβ).1)
    exact ⟨α₀, ⟨hα₀, hopt.symm⟩, fun β ⟨hβ, hbc⟩ ↦ (hmin β hβ).2 (hopt ▸ hbc)⟩

private theorem isCompletelyGreedy_and_unique_125 :
    IsCompletelyGreedy ({1, 2, 5} : Set ℕ) ∧ IsCompletelyUnique ({1, 2, 5} : Set ℕ) := by
  rw [isCompletelyGreedy_iff, isCompletelyUnique_iff]
  exact ⟨forall_subCoinSet_three isGreedy_singleton_one
      (isGreedy_pair (by decide)) (isGreedy_pair (by decide)) isGreedy_and_unique_125.1,
    forall_subCoinSet_three isUnique_singleton_one
      (isUnique_pair (by decide)) (isUnique_pair (by decide)) isGreedy_and_unique_125.2⟩

private theorem ncard_three_set {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set ℕ).ncard = 3 := by
  have ha : a ∉ ({b, c} : Set ℕ) := by
    simp [hab, hac]
  have hb : b ∉ ({c} : Set ℕ) := by
    simp [hbc]
  rw [Set.ncard_insert_of_notMem ha (Set.toFinite _),
    Set.ncard_insert_of_notMem hb (Set.toFinite _), Set.ncard_singleton]

private theorem coins_three_set {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    let C : Set ℕ := {a, b, c}
    coin C 1 = a ∧ coin C 2 = b ∧ coin C 3 = c := by
  intro C
  have hncard : C.ncard = 3 := ncard_three_set hab.ne (hab.trans hbc).ne hbc.ne
  have hcard : ∀ k ≤ 3, ∀ hf : C.Finite, k ≤ hf.toFinset.card := by
    intro k hk hf
    rw [← Set.ncard_eq_toFinset_card C hf, hncard]
    exact hk
  have hc1_mem : coin C 1 ∈ C := coin_mem (by decide) (hcard 1 (by decide))
  have hc2_mem : coin C 2 ∈ C := coin_mem (by decide) (hcard 2 (by decide))
  have hc3_mem : coin C 3 ∈ C := coin_mem (by decide) (hcard 3 (by decide))
  have h12 : coin C 1 < coin C 2 := coin_lt_coin (by decide) (by decide) (hcard 2 (by decide))
  have h23 : coin C 2 < coin C 3 := coin_lt_coin (by decide) (by decide) (hcard 3 (by decide))
  simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hc1_mem hc2_mem hc3_mem h12 h23 ⊢
  rcases hc1_mem with h1 | h1 | h1 <;>
    rcases hc2_mem with h2 | h2 | h2 <;>
    rcases hc3_mem with h3 | h3 | h3 <;>
    omega

/-- Counterexample to the claimed lower bound on `f_N(C)` for `C = {1, 2, 3}` and `N = 3`:
`C` is completely greedy with `c₁ = 1, c₂ = 2, c₃ = 3`, yet `f_3(C) ≤ 2 < 3`. -/
theorem counterexample_eq_greedy_coin_purse_123 :
    let C : Set ℕ := {1, 2, 3}
    IsCoinSet C ∧ IsCompletelyGreedy C ∧ C.ncard = 3 ∧ coin C 3 = 3 ∧
      optCoinPurseSize C 3 ≤ 2 ∧
      3 / coin C 3 + ((coin C 2 - 1) / coin C 1 + (coin C 3 - 1) / coin C 2) = 3 ∧
      optCoinPurseSize C 3 <
        3 / coin C 3 + ∑ k ∈ Finset.Icc 1 (C.ncard - 1), (coin C (k + 1) - 1) / coin C k := by
  intro C
  have hncard : C.ncard = 3 := ncard_three_set (by decide) (by decide) (by decide)
  obtain ⟨hc1, hc2, hc3⟩ := coins_three_set (a := 1) (b := 2) (c := 3) (by decide) (by decide)
  have hp : IsCoinPurse C 3 [1, 2] := by
    refine ⟨?_, by decide⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [C]
  have hopt : optCoinPurseSize C 3 ≤ 2 := optCoinPurseSize_le hp
  have hrhs1 : 3 / coin C 3 + ((coin C 2 - 1) / coin C 1 + (coin C 3 - 1) / coin C 2) = 3 := by
    rw [hc1, hc2, hc3]
  have hrhs2 :
      3 / coin C 3 + ∑ k ∈ Finset.Icc 1 (C.ncard - 1), (coin C (k + 1) - 1) / coin C k = 3 := by
    rw [hncard]
    have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    exact hrhs1
  exact ⟨isCoinSet_123, isCompletelyGreedy_123, hncard, hc3, hopt, hrhs1, by omega⟩

/-- Counterexample to the claimed lower bound on `f_N(C)` for `C = {1, 2, 5}` and `N = 5`:
`C` is both completely greedy and completely unique with `c₁ = 1, c₂ = 2, c₃ = 5`, yet
`f_5(C) ≤ 3 < 4`. -/
theorem counterexample_eq_greedy_coin_purse_125 :
    let C : Set ℕ := {1, 2, 5}
    IsCoinSet C ∧ IsCompletelyGreedy C ∧ IsCompletelyUnique C ∧ C.ncard = 3 ∧
      coin C 3 = 5 ∧ optCoinPurseSize C 5 ≤ 3 ∧
      5 / coin C 3 + ((coin C 2 - 1) / coin C 1 + (coin C 3 - 1) / coin C 2) = 4 ∧
      optCoinPurseSize C 5 <
        5 / coin C 3 + ∑ k ∈ Finset.Icc 1 (C.ncard - 1), (coin C (k + 1) - 1) / coin C k := by
  intro C
  have hncard : C.ncard = 3 := ncard_three_set (by decide) (by decide) (by decide)
  obtain ⟨hc1, hc2, hc3⟩ := coins_three_set (a := 1) (b := 2) (c := 5) (by decide) (by decide)
  have hp : IsCoinPurse C 5 [1, 2, 2] := by
    refine ⟨?_, by decide⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [C]
  have hopt : optCoinPurseSize C 5 ≤ 3 := optCoinPurseSize_le hp
  have hrhs1 : 5 / coin C 3 + ((coin C 2 - 1) / coin C 1 + (coin C 3 - 1) / coin C 2) = 4 := by
    rw [hc1, hc2, hc3]
  have hrhs2 :
      5 / coin C 3 + ∑ k ∈ Finset.Icc 1 (C.ncard - 1), (coin C (k + 1) - 1) / coin C k = 4 := by
    rw [hncard]
    have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    exact hrhs1
  exact ⟨isCoinSet_125, isCompletelyGreedy_and_unique_125.1, isCompletelyGreedy_and_unique_125.2,
    hncard, hc3, hopt, hrhs1, by omega⟩

/-- The lower bound claimed for `f_N(C)` fails even when `C` is restricted to finite completely
greedy and completely unique coin sets and `N ≥ coin C C.ncard`. -/
theorem not_eq_greedy_coin_purse :
    ¬ (∀ C : Set ℕ, IsCoinSet C → C.Finite → IsCompletelyGreedy C → IsCompletelyUnique C →
      ∀ N ≥ coin C C.ncard,
        N / coin C C.ncard +
          ∑ k ∈ Finset.Icc 1 (C.ncard - 1), (coin C (k + 1) - 1) / coin C k ≤
          optCoinPurseSize C N) := by
  intro h
  obtain ⟨hC, hcg, hcu, hcard, hc3, _, _, hlt⟩ := counterexample_eq_greedy_coin_purse_125
  have hN : coin ({1, 2, 5} : Set ℕ) ({1, 2, 5} : Set ℕ).ncard ≤ 5 := by
    rw [hcard, hc3]
  have hle := h ({1, 2, 5} : Set ℕ) hC (Set.toFinite _) hcg hcu 5 hN
  rw [hcard] at hle hlt
  omega

/-! ### Repaired greedy coin purse formula and greedy cost upper bound -/

/-- A list `ℓ` of denominations from `C` is a greedy coin purse for `N` if for every
`m ∈ {1, …, N}`, `ℓ` contains at least `greedyRep C m c` copies of every coin `c`. -/
def IsGreedyCoinPurse (C : Set ℕ) (N : ℕ) (ℓ : List ℕ) : Prop :=
  (∀ c ∈ ℓ, c ∈ C) ∧ ∀ m ∈ Finset.Icc 1 N, ∀ c, greedyRep C m c ≤ ℓ.count c

/-- Definitional unfolding lemma for `IsGreedyCoinPurse`. -/
theorem isGreedyCoinPurse_def (C : Set ℕ) (N : ℕ) (ℓ : List ℕ) :
    IsGreedyCoinPurse C N ℓ ↔
      (∀ c ∈ ℓ, c ∈ C) ∧ ∀ m ∈ Finset.Icc 1 N, ∀ c, greedyRep C m c ≤ ℓ.count c :=
  Iff.rfl

/-- Characterization of `IsGreedyCoinPurse`. -/
@[simp, grind =]
theorem isGreedyCoinPurse_iff (C : Set ℕ) (N : ℕ) (ℓ : List ℕ) :
    IsGreedyCoinPurse C N ℓ ↔
      (∀ c ∈ ℓ, c ∈ C) ∧ ∀ m ∈ Finset.Icc 1 N, ∀ c, greedyRep C m c ≤ ℓ.count c :=
  Iff.rfl

/-- The minimum size of a greedy coin purse for `C` covering transactions `1, …, N`. -/
noncomputable def greedyCoinPurseSize (C : Set ℕ) (N : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ ℓ, IsGreedyCoinPurse C N ℓ ∧ ℓ.length = n}

/-- Definitional unfolding lemma for `greedyCoinPurseSize`. -/
theorem greedyCoinPurseSize_def (C : Set ℕ) (N : ℕ) :
    greedyCoinPurseSize C N = sInf {n : ℕ | ∃ ℓ, IsGreedyCoinPurse C N ℓ ∧ ℓ.length = n} :=
  rfl

private theorem count_flatMap_replicate_of_injOn {ι : Type*} (l : List ι) (hl : l.Nodup)
    (g : ι → ℕ) (f : ι → ℕ) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y)
    {i : ι} (hi : i ∈ l) :
    (l.flatMap (fun x ↦ List.replicate (g x) (f x))).count (f i) = g i := by
  induction l with
  | nil => exact absurd hi List.not_mem_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨ha_not, ht⟩
    rw [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp hi with rfl | hit
    · have htail : (t.flatMap (fun x ↦ List.replicate (g x) (f x))).count (f i) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨x, hxt, hxrep⟩
        rw [List.mem_replicate] at hxrep
        have hxi : x = i := hinj x (List.mem_cons_of_mem i hxt) i List.mem_cons_self hxrep.2.symm
        exact ha_not (hxi ▸ hxt)
      simp [htail]
    · have hne : f i ≠ f a := fun heq ↦
        ha_not ((hinj i (List.mem_cons_of_mem a hit) a List.mem_cons_self heq) ▸ hit)
      have hhead : (List.replicate (g a) (f a)).count (f i) = 0 := by
        rw [List.count_eq_zero, List.mem_replicate]
        rintro ⟨_, hfa⟩
        exact hne hfa
      have hinj_t : ∀ x ∈ t, ∀ y ∈ t, f x = f y → x = y :=
        fun x hx y hy ↦ hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
      rw [hhead, zero_add, ih ht hinj_t hit]

private theorem length_flatMap_replicate {ι : Type*} (l : List ι) (g : ι → ℕ) (f : ι → ℕ) :
    (l.flatMap (fun x ↦ List.replicate (g x) (f x))).length = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

private theorem sum_count_le_length (S : Finset ℕ) (ℓ : List ℕ) :
    ∑ c ∈ S, ℓ.count c ≤ ℓ.length := by
  induction ℓ with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib]
    have hbeq : ∑ c ∈ S, (if a == c then 1 else 0) ≤ 1 := by
      have hcongr : ∑ c ∈ S, (if a == c then 1 else 0) = ∑ c ∈ S, (if c = a then 1 else 0) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hca : c = a
        · subst hca
          simp
        · have hne : ¬ (a == c) := by simp [Ne.symm hca]
          simp [hca, hne]
      rw [hcongr, Finset.sum_ite_eq']
      split_ifs <;> omega
    omega

private theorem exists_subset_sum_of_le_count (ℓ : List ℕ) (α : ℕ →₀ ℕ)
    (hα : ∀ c, α c ≤ ℓ.count c) :
    ∃ S : Finset (Fin ℓ.length),
      S.sum (fun i : Fin ℓ.length ↦ ℓ[i]) = α.sum (fun c k ↦ k * c) := by
  induction ℓ generalizing α with
  | nil =>
    have hzero : α = 0 := by
      ext c
      exact Nat.le_zero.mp (by simpa using hα c)
    subst hzero
    exact ⟨∅, by simp⟩
  | cons a t ih =>
    by_cases ha : α a = 0
    · have hα_t : ∀ c, α c ≤ t.count c := by
        intro c
        by_cases hca : c = a
        · subst hca
          omega
        · have hc := hα c
          rwa [List.count_cons_of_ne (Ne.symm hca)] at hc
      obtain ⟨S, hS⟩ := ih α hα_t
      refine ⟨S.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_⟩
      rw [Finset.sum_map]
      simpa using hS
    · have ha_pos : 1 ≤ α a := Nat.pos_of_ne_zero ha
      let α' : ℕ →₀ ℕ := Finsupp.update α a (α a - 1)
      have hα'_t : ∀ c, α' c ≤ t.count c := by
        intro c
        by_cases hca : c = a
        · subst hca
          have hc := hα c
          rw [List.count_cons_self] at hc
          simp only [α', Finsupp.coe_update, Function.update_self]
          omega
        · have hc := hα c
          rw [List.count_cons_of_ne (Ne.symm hca)] at hc
          simpa [α', Function.update_of_ne hca] using hc
      obtain ⟨S, hS⟩ := ih α' hα'_t
      let f : Fin t.length ↪ Fin (a :: t).length := ⟨Fin.succ, Fin.succ_injective _⟩
      have h0 : (0 : Fin (a :: t).length) ∉ S.map f := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
        exact Fin.succ_ne_zero i hi
      refine ⟨insert 0 (S.map f), ?_⟩
      rw [Finset.sum_insert h0, Finset.sum_map]
      have hsum_t : ∑ i ∈ S, (a :: t)[f i] = α'.sum (fun c k ↦ k * c) := by
        simpa [f] using hS
      have hdecomp : α' + Finsupp.single a 1 = α := by
        ext x
        by_cases hx : x = a
        · subst hx
          simp only [α', Finsupp.add_apply, Finsupp.coe_update, Function.update_self,
            Finsupp.single_eq_same]
          omega
        · simp [α', hx]
      have hsum_eq : α'.sum (fun c k ↦ k * c) + a = α.sum (fun c k ↦ k * c) := by
        have hs := congrArg (fun β : ℕ →₀ ℕ ↦ β.sum fun c k ↦ k * c) hdecomp
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)] at hs
        simpa using hs
      change (a :: t)[0] + ∑ i ∈ S, (a :: t)[f i] = α.sum (fun c k ↦ k * c)
      rw [hsum_t, add_comm]
      exact hsum_eq

/-- Every coin set admits a greedy coin purse for `N`. -/
theorem exists_isGreedyCoinPurse {C : Set ℕ} (hC : IsCoinSet C) (N : ℕ) :
    ∃ ℓ, IsGreedyCoinPurse C N ℓ := by
  classical
  set S : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ C)
  let ℓ : List ℕ := S.toList.flatMap (fun c ↦ List.replicate N c)
  refine ⟨ℓ, ?_, ?_⟩
  · intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨c, hcS, hxc⟩
    rw [List.eq_of_mem_replicate hxc]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hcS)).2
  · intro m hm c
    rw [Finset.mem_Icc] at hm
    by_cases hc : c ∈ (greedyRep C m).support
    · have hcC : c ∈ C := (isRep_greedyRep hC m).1 hc
      have hcm : c ≤ m := (isRep_greedyRep hC m).le_of_mem_support hc
      have hcS : c ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hC.one_le_of_mem hcC, hcm.trans hm.2⟩, hcC⟩
      have hcount : ℓ.count c = N :=
        count_flatMap_replicate_of_injOn S.toList (Finset.nodup_toList S)
          (fun _ ↦ N) id (fun _ _ _ _ h ↦ h) (Finset.mem_toList.mpr hcS)
      rw [hcount]
      have hmul : greedyRep C m c * c ≤ (greedyRep C m).sum (fun x k ↦ k * x) :=
        Finset.single_le_sum (fun x _ ↦ Nat.zero_le (greedyRep C m x * x)) hc
      rw [(isRep_greedyRep hC m).2] at hmul
      have hc1 : 1 ≤ c := hC.one_le_of_mem hcC
      have hle_mul : greedyRep C m c ≤ greedyRep C m c * c := Nat.le_mul_of_pos_right _ hc1
      omega
    · rw [Finsupp.notMem_support_iff.mp hc]
      exact Nat.zero_le _

/-- Every coin set admits an optimal greedy coin purse achieving `greedyCoinPurseSize C N`. -/
theorem exists_optGreedyCoinPurse {C : Set ℕ} (hC : IsCoinSet C) (N : ℕ) :
    ∃ ℓ, IsGreedyCoinPurse C N ℓ ∧ ℓ.length = greedyCoinPurseSize C N := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_isGreedyCoinPurse hC N
  exact Nat.sInf_mem (s := {n : ℕ | ∃ ℓ, IsGreedyCoinPurse C N ℓ ∧ ℓ.length = n})
    ⟨ℓ₀.length, ℓ₀, hℓ₀, rfl⟩

/-- Any greedy coin purse for `(C, N)` has length at least `greedyCoinPurseSize C N`. -/
theorem greedyCoinPurseSize_le {C : Set ℕ} {N : ℕ} {ℓ : List ℕ}
    (hℓ : IsGreedyCoinPurse C N ℓ) : greedyCoinPurseSize C N ≤ ℓ.length :=
  Nat.sInf_le ⟨ℓ, hℓ, rfl⟩

/-- Lower bound criterion for `greedyCoinPurseSize C N`. -/
theorem le_greedyCoinPurseSize {C : Set ℕ} (hC : IsCoinSet C) {N m : ℕ}
    (hm : ∀ ℓ, IsGreedyCoinPurse C N ℓ → m ≤ ℓ.length) : m ≤ greedyCoinPurseSize C N := by
  obtain ⟨ℓ, hℓ, hlen⟩ := exists_optGreedyCoinPurse hC N
  exact hlen ▸ hm ℓ hℓ

/-- Every greedy coin purse for `(C, N)` is in particular a coin purse for `(C, N)`. -/
theorem IsGreedyCoinPurse.isCoinPurse {C : Set ℕ} (hC : IsCoinSet C) {N : ℕ} {ℓ : List ℕ}
    (hℓ : IsGreedyCoinPurse C N ℓ) : IsCoinPurse C N ℓ := by
  refine ⟨hℓ.1, fun m hm ↦ ?_⟩
  rw [mem_purseSums]
  obtain ⟨S, hS⟩ := exists_subset_sum_of_le_count ℓ (greedyRep C m) (hℓ.2 m hm)
  rw [(isRep_greedyRep hC m).2] at hS
  have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hS
    omega
  exact ⟨S, hS_ne, hS⟩

/-- Optimal coin purse size never exceeds greedy coin purse size. -/
theorem optCoinPurseSize_le_greedyCoinPurseSize {C : Set ℕ} (hC : IsCoinSet C) (N : ℕ) :
    optCoinPurseSize C N ≤ greedyCoinPurseSize C N := by
  obtain ⟨ℓ, hℓ, hlen⟩ := exists_optGreedyCoinPurse hC N
  exact hlen ▸ optCoinPurseSize_le (hℓ.isCoinPurse hC)

/-- For any coin `c ∈ C` and any `m : ℕ`, `greedyRep C m c ≤ m / c`. -/
theorem greedyRep_apply_le_div {C : Set ℕ} (hC : IsCoinSet C) {c : ℕ} (hc : c ∈ C) (m : ℕ) :
    greedyRep C m c ≤ m / c := by
  by_cases hsupp : c ∈ (greedyRep C m).support
  · have hmul : greedyRep C m c * c ≤ (greedyRep C m).sum (fun x k ↦ k * x) :=
      Finset.single_le_sum (fun x _ ↦ Nat.zero_le (greedyRep C m x * x)) hsupp
    rw [(isRep_greedyRep hC m).2] at hmul
    exact (Nat.le_div_iff_mul_le (hC.pos_of_mem hc)).mpr hmul
  · rw [Finsupp.notMem_support_iff.mp hsupp]
    exact Nat.zero_le _

/-- If `c_max` is the maximum element of `C`, then `greedyRep C m c_max ≤ m / c_max`. -/
theorem greedyRep_max_le {C : Set ℕ} (hC : IsCoinSet C) {c_max : ℕ}
    (hc : c_max ∈ C) (_ : ∀ x ∈ C, x ≤ c_max) (m : ℕ) :
    greedyRep C m c_max ≤ m / c_max :=
  greedyRep_apply_le_div hC hc m

/-- For any `k ≥ 1` with `k + 1` within bounds of `C` and any `m : ℕ`, the greedy representation
of `m` uses at most `(coin C (k + 1) - 1) / coin C k` copies of `coin C k`. -/
theorem greedyRep_apply_coin_le {C : Set ℕ} (hC : IsCoinSet C) {k : ℕ} (hk : 1 ≤ k)
    (hcard : ∀ hf : C.Finite, k + 1 ≤ hf.toFinset.card) (m : ℕ) :
    greedyRep C m (coin C k) ≤ (coin C (k + 1) - 1) / coin C k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · by_cases hlt : m < coin C (k + 1)
      · have hck_mem : coin C k ∈ C := coin_mem hk fun hf ↦ le_trans (Nat.le_succ k) (hcard hf)
        exact (greedyRep_apply_le_div hC hck_mem m).trans (Nat.div_le_div_right (by omega))
      · have hle : coin C (k + 1) ≤ m := Nat.not_lt.mp hlt
        have hck1_mem : coin C (k + 1) ∈ C := coin_mem (by omega) hcard
        have hgc_ge : coin C (k + 1) ≤ greatestCoin C m := le_greatestCoin hC hck1_mem hle
        have hck_lt : coin C k < coin C (k + 1) := coin_lt_coin hk (Nat.lt_succ_self k) hcard
        have hne : greatestCoin C m ≠ coin C k := by omega
        rw [greedyRep_of_pos hC.1 hm, Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm,
          zero_add]
        exact ih (m - greatestCoin C m) (Nat.sub_lt hm (one_le_greatestCoin hC.1 hm))

private theorem coin_injOn_Icc {C : Set ℕ} {n : ℕ}
    (hcard : ∀ hf : C.Finite, n ≤ hf.toFinset.card) :
    Set.InjOn (coin C) (Finset.Icc 1 n : Set ℕ) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hab (coin_lt_coin ha.1 h fun hf ↦ le_trans hb.2 (hcard hf)).ne
  · rfl
  · exact absurd hab.symm (coin_lt_coin hb.1 h fun hf ↦ le_trans ha.2 (hcard hf)).ne

private theorem filter_Icc_eq_image_coin {C : Set ℕ} (hC : IsCoinSet C) (N : ℕ)
    [DecidablePred (· ∈ C)] :
    (Finset.Icc 1 N).filter (· ∈ C) = (Finset.Icc 1 (coinCount C N)).image (coin C) := by
  set S := (Finset.Icc 1 N).filter (· ∈ C)
  have hn_def : S.card = coinCount C N := (coinCount_eq_card C N).symm
  have hcard_n : ∀ hf : C.Finite, coinCount C N ≤ hf.toFinset.card := by
    intro hf
    rw [← hn_def]
    refine Finset.card_le_card fun x hx ↦ ?_
    exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hinj : Set.InjOn (coin C) (Finset.Icc 1 (coinCount C N) : Set ℕ) :=
    coin_injOn_Icc hcard_n
  have hsub : S ⊆ (Finset.Icc 1 (coinCount C N)).image (coin C) := by
    intro c hcS
    obtain ⟨hcIcc, hcC⟩ := Finset.mem_filter.mp hcS
    have hcN : c ≤ N := (Finset.mem_Icc.mp hcIcc).2
    obtain ⟨k, hk1, hkc, rfl⟩ := exists_coin_eq hcC
    have hsub_k : (Finset.Icc 1 k).image (coin C) ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      have hj_card : ∀ hf : C.Finite, j ≤ hf.toFinset.card := fun hf ↦ le_trans hj.2 (hkc hf)
      have hpos : 1 ≤ coin C j := hC.one_le_of_mem (coin_mem hj.1 hj_card)
      have hle : coin C j ≤ N := (coin_le_coin hj.1 hj.2 hkc).trans hcN
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, coin_mem hj.1 hj_card⟩
    have hinj_k : Set.InjOn (coin C) (Finset.Icc 1 k : Set ℕ) := coin_injOn_Icc hkc
    have hk_le : k ≤ coinCount C N := by
      have hcard_le := Finset.card_le_card hsub_k
      rw [Finset.card_image_of_injOn hinj_k, Nat.card_Icc, hn_def] at hcard_le
      omega
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hk_le⟩)
  have hcard_eq : ((Finset.Icc 1 (coinCount C N)).image (coin C)).card ≤ S.card := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, hn_def]
    omega
  exact Finset.eq_of_subset_of_card_le hsub hcard_eq

/-- Unconditional upper bound on greedy cost for any coin set `C` (finite or infinite) and
`N ≥ 1`:
`grd(N ; C) ≤ ⌊N / c_{n(N)}⌋ + ∑_{k=1}^{n(N)-1} ⌊(c_{k+1} - 1) / c_k⌋`. -/
theorem grdCost_le_sum_div {C : Set ℕ} (hC : IsCoinSet C) {N : ℕ} (hN : 1 ≤ N) :
    grdCost C N ≤
      N / coin C (coinCount C N) +
        ∑ k ∈ Finset.Icc 1 (coinCount C N - 1), (coin C (k + 1) - 1) / coin C k := by
  classical
  set n := coinCount C N
  have hn1 : 1 ≤ n := one_le_coinCount_of_pos hC hN
  have hfilt : (Finset.Icc 1 N).filter (· ∈ C) = (Finset.Icc 1 n).image (coin C) :=
    filter_Icc_eq_image_coin hC N
  have hcard_n : ∀ hf : C.Finite, n ≤ hf.toFinset.card := by
    intro hf
    change coinCount C N ≤ hf.toFinset.card
    rw [coinCount_eq_card]
    refine Finset.card_le_card fun x hx ↦ ?_
    exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hinj : Set.InjOn (coin C) (Finset.Icc 1 n : Set ℕ) := coin_injOn_Icc hcard_n
  have hsupp : (greedyRep C N).support ⊆ (Finset.Icc 1 n).image (coin C) := by
    rw [← hfilt]
    intro c hc
    have hcC : c ∈ C := (isRep_greedyRep hC N).1 hc
    have hcN : c ≤ N := (isRep_greedyRep hC N).le_of_mem_support hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hC.one_le_of_mem hcC, hcN⟩, hcC⟩
  have hgrd_sum : grdCost C N = ∑ k ∈ Finset.Icc 1 n, greedyRep C N (coin C k) := by
    rw [grdCost_def, repCost_def, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl),
      Finset.sum_image hinj]
  have hIcc_split : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn_not : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hgrd_sum, hIcc_split, Finset.sum_insert hn_not]
  refine add_le_add ?_ ?_
  · exact greedyRep_apply_le_div hC (coin_mem hn1 hcard_n) N
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk1_card : ∀ hf : C.Finite, k + 1 ≤ hf.toFinset.card :=
      fun hf ↦ le_trans (by omega : k + 1 ≤ n) (hcard_n hf)
    exact greedyRep_apply_coin_le hC hk.1 hk1_card N

/-- Exact formula for the minimum size of a greedy coin purse for any finite coin set `C` with
`n = C.ncard ≥ 1` and `N ≥ coin C n`:
`greedyCoinPurseSize C N = ⌊N / cₙ⌋ + ∑_{k=1}^{n-1} ⌊(c_{k+1} - 1) / c_k⌋`. -/
theorem greedyCoinPurseSize_eq_of_finite {C : Set ℕ} (hC : IsCoinSet C) (hf : C.Finite)
    (hn : 1 ≤ C.ncard) {N : ℕ} (hN : coin C C.ncard ≤ N) :
    greedyCoinPurseSize C N =
      N / coin C C.ncard +
        ∑ k ∈ Finset.Icc 1 (C.ncard - 1), (coin C (k + 1) - 1) / coin C k := by
  set n := C.ncard
  have hcard_n : ∀ hf' : C.Finite, n ≤ hf'.toFinset.card := by
    intro hf'
    rw [← Set.ncard_eq_toFinset_card C hf']
  have hinj : Set.InjOn (coin C) (Finset.Icc 1 n : Set ℕ) := coin_injOn_Icc hcard_n
  let M : ℕ → ℕ := fun k ↦ if k = n then N / coin C n else (coin C (k + 1) - 1) / coin C k
  have hIcc_split : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn_not : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsum_M :
      ∑ k ∈ Finset.Icc 1 n, M k =
        N / coin C n + ∑ k ∈ Finset.Icc 1 (n - 1), (coin C (k + 1) - 1) / coin C k := by
    rw [hIcc_split, Finset.sum_insert hn_not]
    have hMn : M n = N / coin C n := ite_eq_left rfl
    have hMk : ∑ k ∈ Finset.Icc 1 (n - 1), M k =
        ∑ k ∈ Finset.Icc 1 (n - 1), (coin C (k + 1) - 1) / coin C k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact ite_eq_right (by omega)
    rw [hMn, hMk]
  apply Nat.le_antisymm
  · let ℓ : List ℕ := (Finset.Icc 1 n).toList.flatMap (fun k ↦ List.replicate (M k) (coin C k))
    have hℓ_purse : IsGreedyCoinPurse C N ℓ := by
      refine ⟨?_, ?_⟩
      · intro c hc
        rw [List.mem_flatMap] at hc
        rcases hc with ⟨k, hk, hck⟩
        rw [List.eq_of_mem_replicate hck]
        have hkIcc := Finset.mem_Icc.mp (Finset.mem_toList.mp hk)
        exact coin_mem hkIcc.1 fun hf' ↦ le_trans hkIcc.2 (hcard_n hf')
      · intro m hm c
        rw [Finset.mem_Icc] at hm
        by_cases hc : c ∈ (greedyRep C m).support
        · have hcC : c ∈ C := (isRep_greedyRep hC m).1 hc
          obtain ⟨k, hk1, hkc, rfl⟩ := exists_coin_eq hcC
          have hkn : k ≤ n := by
            have hkc' := hkc hf
            rw [← Set.ncard_eq_toFinset_card C hf] at hkc'
            exact hkc'
          have hkIcc : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk1, hkn⟩
          have hcount : ℓ.count (coin C k) = M k :=
            count_flatMap_replicate_of_injOn (Finset.Icc 1 n).toList (Finset.nodup_toList _)
              M (coin C) (fun x hx y hy ↦
                hinj (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy))
              (Finset.mem_toList.mpr hkIcc)
          rw [hcount]
          by_cases hkn_eq : k = n
          · have hMn : M k = N / coin C k := by
              rw [hkn_eq]
              exact ite_eq_left rfl
            rw [hMn]
            exact (greedyRep_apply_le_div hC hcC m).trans (Nat.div_le_div_right hm.2)
          · have hMk : M k = (coin C (k + 1) - 1) / coin C k := ite_eq_right hkn_eq
            rw [hMk]
            have hk1_card : ∀ hf' : C.Finite, k + 1 ≤ hf'.toFinset.card :=
              fun hf' ↦ le_trans (by omega : k + 1 ≤ n) (hcard_n hf')
            exact greedyRep_apply_coin_le hC hk1 hk1_card m
        · rw [Finsupp.notMem_support_iff.mp hc]
          exact Nat.zero_le _
    have hℓ_len : ℓ.length = ∑ k ∈ Finset.Icc 1 n, M k := by
      rw [length_flatMap_replicate, Finset.sum_eq_multiset_sum,
        ← Multiset.coe_toList (Finset.Icc 1 n).1, Multiset.map_coe, Multiset.sum_coe]
      rfl
    rw [← hsum_M, ← hℓ_len]
    exact greedyCoinPurseSize_le hℓ_purse
  · refine le_greedyCoinPurseSize hC fun ℓ hℓ ↦ ?_
    have hM_le : ∀ k ∈ Finset.Icc 1 n, M k ≤ ℓ.count (coin C k) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      by_cases hkn_eq : k = n
      · have hMn : M k = N / coin C k := by
          rw [hkn_eq]
          exact ite_eq_left rfl
        rw [hMn]
        set q := N / coin C k
        have hck_pos : 0 < coin C k := coin_pos hC hk.1 (fun hf' ↦ le_trans hk.2 (hcard_n hf'))
        have hNk : coin C k ≤ N := hkn_eq ▸ hN
        have hq_pos : 1 ≤ q := Nat.div_pos hNk hck_pos
        have hqm_pos : 1 ≤ q * coin C k := Nat.mul_pos hq_pos hck_pos
        have hqm_le : q * coin C k ≤ N := Nat.div_mul_le_self N (coin C k)
        have hqm_mem : q * coin C k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hqm_pos, hqm_le⟩
        have hmax : ∀ x ∈ C, x ≤ coin C k := by
          intro x hx
          obtain ⟨j, hj1, hjc, rfl⟩ := exists_coin_eq hx
          have hjc' := hjc hf
          rw [← Set.ncard_eq_toFinset_card C hf] at hjc'
          exact coin_le_coin hj1 (by omega : j ≤ k) (fun hf' ↦ le_trans hk.2 (hcard_n hf'))
        have hgrep : greedyRep C (q * coin C k) (coin C k) = q := by
          have hadd := greedyRep_add_max hC
            (coin_mem hk.1 fun hf' ↦ le_trans hk.2 (hcard_n hf')) hmax q 0
          simp only [add_zero, greedyRep_zero] at hadd
          simp [hadd]
        rw [← hgrep]
        exact hℓ.2 (q * coin C k) hqm_mem (coin C k)
      · have hMk : M k = (coin C (k + 1) - 1) / coin C k := ite_eq_right hkn_eq
        rw [hMk]
        set q := (coin C (k + 1) - 1) / coin C k
        have hk1_card : ∀ hf' : C.Finite, k + 1 ≤ hf'.toFinset.card :=
          fun hf' ↦ le_trans (by omega : k + 1 ≤ n) (hcard_n hf')
        have hk_card : ∀ hf' : C.Finite, k ≤ hf'.toFinset.card :=
          fun hf' ↦ le_trans hk.2 (hcard_n hf')
        have hck_pos : 0 < coin C k := coin_pos hC hk.1 hk_card
        have hck1_pos : 0 < coin C (k + 1) := coin_pos hC (by omega) hk1_card
        have hlt_ck : coin C k < coin C (k + 1) := coin_lt_coin hk.1 (Nat.lt_succ_self k) hk1_card
        have hq_pos : 1 ≤ q := Nat.div_pos (by omega : coin C k ≤ coin C (k + 1) - 1) hck_pos
        have hqm_pos : 1 ≤ q * coin C k := Nat.mul_pos hq_pos hck_pos
        have hqm_lt : q * coin C k < coin C (k + 1) := by
          have hdiv_le : q * coin C k ≤ coin C (k + 1) - 1 :=
            Nat.div_mul_le_self (coin C (k + 1) - 1) (coin C k)
          omega
        have hck1_le_cn : coin C (k + 1) ≤ coin C n :=
          coin_le_coin (by omega) (by omega) hcard_n
        have hqm_mem : q * coin C k ∈ Finset.Icc 1 N :=
          Finset.mem_Icc.mpr ⟨hqm_pos, (hqm_lt.le.trans hck1_le_cn).trans hN⟩
        have hgrep : greedyRep C (q * coin C k) (coin C k) = q := by
          have hmul := greedyRep_mul_coin_of_lt hC hk.1 hk_card
            (fun _ _ ↦ hqm_lt) (fun hinf ↦ absurd hf hinf)
          simp [hmul]
        rw [← hgrep]
        exact hℓ.2 (q * coin C k) hqm_mem (coin C k)
    have himg :
        ∑ c ∈ (Finset.Icc 1 n).image (coin C), ℓ.count c =
          ∑ k ∈ Finset.Icc 1 n, ℓ.count (coin C k) :=
      Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)
    calc
      N / coin C n + ∑ k ∈ Finset.Icc 1 (n - 1), (coin C (k + 1) - 1) / coin C k
        = ∑ k ∈ Finset.Icc 1 n, M k := hsum_M.symm
      _ ≤ ∑ k ∈ Finset.Icc 1 n, ℓ.count (coin C k) := Finset.sum_le_sum hM_le
      _ = ∑ c ∈ (Finset.Icc 1 n).image (coin C), ℓ.count c := himg.symm
      _ ≤ ℓ.length := sum_count_le_length _ ℓ

end Papers.arxiv_2407_19137
