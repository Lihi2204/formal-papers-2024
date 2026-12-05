module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuqiang Liu, Guihai Yu, Lihua Feng,
   Yongjiang Wu, "Snevily's Conjecture about $\mathcal{L}$-intersecting Families on Set Systems
   and its Analogue on Vector Spaces", arXiv:2403.04139 (v1), https://arxiv.org/abs/2403.04139.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.LinearAlgebra
public import Papers.arxiv_2403_04139.Defs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Section 2 Preliminary Lemmas and Cross-Intersection Polynomial Bound (`arXiv:2403.04139v1`)

This module formalizes Lemmas 2.1--2.3, Corollary 2.4, Lemma 2.5, Theorem 2.6, Lemma 2.7 (together
with its internal Claims 1 and 2), and Corollary 2.8 from Section 2 of `arXiv:2403.04139v1`.

## Main declarations

- `Papers.arxiv_2403_04139.lem2_1`: Helly property (`H_d`-family for `d ≥ k + 1`) of bounded-size
  set families (`\label{lem2.1}`, `main.tex:345-349`).
- `Papers.arxiv_2403_04139.lem2_2`: union-intersection growth `|Q ∩ F| ≥ l₁ + 1` when
  `⋂_{H ∈ ℋ} H = ∅` (`\label{lem2.2}`, `main.tex:355-361`).
- `Papers.arxiv_2403_04139.lem2_3`, `Papers.arxiv_2403_04139.cor2_4`: union size bound
  `|⋃_{H ∈ ℋ} H| ≤ k + (t - 1)(k - 1)` for `k`-uniform and bounded-size intersecting families
  (`\label{lem2.3}`, `main.tex:363-374`).
- `Papers.arxiv_2403_04139.lem2_5`: binomial tail bound
  `∑_{j=0}^s (n - 2).choose j ≤ n.choose s` for `n ≥ s^2` (`\label{lem2.5}`, `main.tex:379-382`).
- `Papers.arxiv_2403_04139.thm2_6`: Liu--Zhang--Xiao shifted Frankl--Wilson bound
  `#𝒜 ≤ ∑_{j=0}^s (n - l₁).choose j` (`\label{thm2.6}`, `main.tex:398-402`).
- `Papers.arxiv_2403_04139.lem2_7_claim1`, `Papers.arxiv_2403_04139.lem2_7_claim2`,
  `Papers.arxiv_2403_04139.lem2_7`, `Papers.arxiv_2403_04139.cor2_8`: multilinear polynomial
  linear independence and `#𝒜 ≤ ∑_{j=0}^s (n - 1).choose j` for cross-`L`-intersecting families
  (`Claim 1`, `Claim 2`, `main.tex:414-495`).

## Source correspondence

- `main.tex` (`arXiv:2403.04139v1`), lines 337--496:
  `\label{lem2.1}`--`\label{cor2.8}`, `Claim 1`, and `Claim 2`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_04139

universe u

open Finset

section HellyAndUnionLemmas

/-- Helper step for Lemma 2.1: any nonempty subfamily `𝒮 ⊆ 𝒢` within a family `𝒢` having empty
intersection can be augmented by at most `#(𝒮.inf' h𝒮 id)` sets from `𝒢` to reach empty
intersection. -/
private lemma exists_superset_inf'_eq_empty {α : Type*} [DecidableEq α]
    {𝒢 : Finset (Finset α)} (h𝒢 : 𝒢.Nonempty) (hinf : 𝒢.inf' h𝒢 id = ∅) :
    ∀ (m : ℕ) (𝒮 : Finset (Finset α)) (h𝒮 : 𝒮.Nonempty),
      𝒮 ⊆ 𝒢 → #(𝒮.inf' h𝒮 id) = m →
      ∃ 𝒢' ⊆ 𝒢, ∃ h𝒢' : 𝒢'.Nonempty, #𝒢' ≤ #𝒮 + m ∧ 𝒢'.inf' h𝒢' id = ∅ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro 𝒮 h𝒮 h𝒮𝒢 hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact ⟨𝒮, h𝒮𝒢, h𝒮, by omega, card_eq_zero.mp hm⟩
    · have hne_inter : (𝒮.inf' h𝒮 id).Nonempty := card_pos.mp (hm ▸ hm_pos)
      obtain ⟨x, hx⟩ := hne_inter
      have hx_not : x ∉ 𝒢.inf' h𝒢 id := by
        rw [hinf]
        exact notMem_empty x
      rw [mem_inf'] at hx_not
      push Not at hx_not
      obtain ⟨G, hG, hxG⟩ := hx_not
      let 𝒮₁ : Finset (Finset α) := insert G 𝒮
      have h𝒮₁ : 𝒮₁.Nonempty := insert_nonempty G 𝒮
      have h𝒮₁𝒢 : 𝒮₁ ⊆ 𝒢 := insert_subset_iff.mpr ⟨hG, h𝒮𝒢⟩
      have hinf₁ : 𝒮₁.inf' h𝒮₁ id = G ∩ 𝒮.inf' h𝒮 id := by
        ext y
        simp [𝒮₁, mem_inf']
      have hssub : 𝒮₁.inf' h𝒮₁ id ⊂ 𝒮.inf' h𝒮 id := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by rw [hinf₁]; exact inter_subset_right, fun heq ↦ hxG ?_⟩
        have hx' : x ∈ G ∩ 𝒮.inf' h𝒮 id := by rwa [← hinf₁, heq]
        exact (mem_inter.mp hx').1
      have hlt : #(𝒮₁.inf' h𝒮₁ id) < m := hm ▸ card_lt_card hssub
      obtain ⟨𝒢', h𝒢'𝒢, h𝒢'ne, hcard, hempty⟩ :=
        ih #(𝒮₁.inf' h𝒮₁ id) hlt 𝒮₁ h𝒮₁ h𝒮₁𝒢 rfl
      have hcard₁ : #𝒮₁ ≤ #𝒮 + 1 := card_insert_le G 𝒮
      exact ⟨𝒢', h𝒢'𝒢, h𝒢'ne, by omega, hempty⟩

/-- **Lemma 2.1** (`\label{lem2.1}`, `main.tex:345-349`, Bollobás--Duchet): if every member of a
finite family `ℱ` of finite subsets of `α` has cardinality at most `k`, then `ℱ` is an `H_d`-family
for every `d ≥ k + 1`. -/
theorem lem2_1 {α : Type*} [DecidableEq α] {k d : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ∀ F ∈ ℱ, #F ≤ k) (hd : k + 1 ≤ d) :
    IsHellyFamily d ℱ := by
  rw [isHellyFamily_iff]
  refine ⟨by omega, fun 𝒢 h𝒢ℱ h𝒢 hinf ↦ ?_⟩
  have ⟨G₀, hG₀⟩ := h𝒢
  have hG₀_le : #G₀ ≤ k := hℱ G₀ (h𝒢ℱ hG₀)
  obtain ⟨𝒢', h𝒢'𝒢, h𝒢'ne, hcard, hempty⟩ :=
    exists_superset_inf'_eq_empty h𝒢 hinf #G₀ {G₀} (singleton_nonempty G₀)
      (singleton_subset_iff.mpr hG₀) (by simp)
  rw [card_singleton] at hcard
  exact ⟨𝒢', h𝒢'𝒢, h𝒢'ne, by omega, hempty⟩

/-- **Lemma 2.2** (`\label{lem2.2}`, `main.tex:355-361`, Hegedűs): let `1 ≤ l₁` and let `ℋ` be a
nonempty family of finite subsets of `α` with empty intersection `⋂_{H ∈ ℋ} H = ∅`. If a finite
subset `F` satisfies `l₁ ≤ #(F ∩ H)` for every `H ∈ ℋ`, then setting `Q = ⋃_{H ∈ ℋ} H` yields
`l₁ + 1 ≤ #(Q ∩ F)` (generalizing `main.tex:358` by omitting the unused assumption `F ∉ ℋ`). -/
theorem lem2_2 {α : Type*} [DecidableEq α] {l₁ : ℕ} (hl₁ : 1 ≤ l₁)
    {ℋ : Finset (Finset α)} (hℋ : ℋ.Nonempty) (hinf : ℋ.inf' hℋ id = ∅)
    {F : Finset α} (hFH : ∀ H ∈ ℋ, l₁ ≤ #(F ∩ H)) :
    l₁ + 1 ≤ #((ℋ.biUnion id) ∩ F) := by
  set Q : Finset α := ℋ.biUnion id
  have ⟨H₀, hH₀⟩ := hℋ
  have hge : l₁ ≤ #(Q ∩ F) := by
    have hsub : F ∩ H₀ ⊆ Q ∩ F := fun x hx ↦
      mem_inter.mpr ⟨mem_biUnion.mpr ⟨H₀, hH₀, (mem_inter.mp hx).2⟩, (mem_inter.mp hx).1⟩
    exact (hFH H₀ hH₀).trans (card_le_card hsub)
  by_contra hlt
  have heq_card : #(Q ∩ F) = l₁ := by omega
  have hall_eq : ∀ H ∈ ℋ, H ∩ F = Q ∩ F := by
    intro H hH
    have hsub : H ∩ F ⊆ Q ∩ F := inter_subset_inter_right (subset_biUnion_of_mem id hH)
    have hcard : #(Q ∩ F) ≤ #(H ∩ F) := by
      rw [heq_card, inter_comm]
      exact hFH H hH
    exact eq_of_subset_of_card_le hsub hcard
  obtain ⟨x, hx⟩ : (Q ∩ F).Nonempty := card_pos.mp (by omega)
  have hx_inf : x ∈ ℋ.inf' hℋ id := by
    rw [mem_inf']
    intro H hH
    have hxH : x ∈ H ∩ F := (hall_eq H hH).symm ▸ hx
    exact (mem_inter.mp hxH).1
  rw [hinf] at hx_inf
  exact notMem_empty x hx_inf

/-- **Corollary 2.4** (`\label{cor2.4}`, `main.tex:371-374`): if `ℋ` is an intersecting family of
finite subsets of `α` with `2 ≤ #ℋ` and `#H ≤ k` for every `H ∈ ℋ` (in particular for
`k = maxSubsetSize ℋ`), then `#(ℋ.biUnion id) ≤ k + (#ℋ - 1) * (k - 1)`. -/
theorem cor2_4 {α : Type*} [DecidableEq α] {k : ℕ} {ℋ : Finset (Finset α)}
    (ht : 2 ≤ #ℋ) (hk : ∀ H ∈ ℋ, #H ≤ k) (hint : (ℋ : Set (Finset α)).Intersecting) :
    #(ℋ.biUnion id) ≤ k + (#ℋ - 1) * (k - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, #ℋ = n + 2 := ⟨#ℋ - 2, by omega⟩
  induction n generalizing ℋ with
  | zero =>
    have hcard2 : #ℋ = 2 := hn
    rw [card_eq_two] at hcard2
    rcases hcard2 with ⟨H₁, H₂, hne, rfl⟩
    have hH₁ : #H₁ ≤ k := hk H₁ (mem_insert_self H₁ {H₂})
    have hH₂ : #H₂ ≤ k := hk H₂ (mem_insert_of_mem (mem_singleton_self H₂))
    obtain ⟨x, hx₁, hx₂⟩ := hint.exists_mem_finset (mem_insert_self H₁ {H₂})
      (mem_insert_of_mem (mem_singleton_self H₂))
    have hinter : 1 ≤ #(H₁ ∩ H₂) := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx₁, hx₂⟩⟩
    have hunion : #(H₁ ∪ H₂) + #(H₁ ∩ H₂) = #H₁ + #H₂ := card_union_add_card_inter H₁ H₂
    have hbi : ({H₁, H₂} : Finset (Finset α)).biUnion id = H₁ ∪ H₂ := by simp
    rw [hbi, card_pair hne]
    omega
  | succ n ih =>
    obtain ⟨H₀, hH₀⟩ : ℋ.Nonempty := card_pos.mp (by omega)
    set ℋ' : Finset (Finset α) := ℋ.erase H₀
    have hcard' : #ℋ' = n + 2 := by
      rw [card_erase_of_mem hH₀]
      omega
    have hsub' : (ℋ' : Set (Finset α)) ⊆ (ℋ : Set (Finset α)) := coe_subset.mpr (erase_subset H₀ ℋ)
    have h2' : 2 ≤ #ℋ' := by rw [hcard']; omega
    have hih := ih h2' (fun H hH ↦ hk H (mem_of_mem_erase hH)) (hint.mono hsub') hcard'
    obtain ⟨H₁, hH₁⟩ : ℋ'.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx₀, hx₁⟩ := hint.exists_mem_finset hH₀ (mem_of_mem_erase hH₁)
    have hx_bi : x ∈ H₀ ∩ ℋ'.biUnion id :=
      mem_inter.mpr ⟨hx₀, mem_biUnion.mpr ⟨H₁, hH₁, hx₁⟩⟩
    have hinter : 1 ≤ #(H₀ ∩ ℋ'.biUnion id) := card_pos.mpr ⟨x, hx_bi⟩
    have hH₀_card : #H₀ ≤ k := hk H₀ hH₀
    have hk_pos : 1 ≤ k := by
      have hle : #(H₀ ∩ ℋ'.biUnion id) ≤ #H₀ := card_le_card inter_subset_left
      omega
    have hbi_eq : ℋ.biUnion id = H₀ ∪ ℋ'.biUnion id := by
      rw [← insert_erase hH₀, biUnion_insert, id]
    have hunion := card_union_add_card_inter H₀ (ℋ'.biUnion id)
    have hih' : #(ℋ'.biUnion id) ≤ k + (n + 2 - 1) * (k - 1) := hcard' ▸ hih
    rw [hbi_eq, hn]
    calc #(H₀ ∪ ℋ'.biUnion id)
      _ ≤ #H₀ + #(ℋ'.biUnion id) - 1 := by omega
      _ ≤ k + (k + (n + 2 - 1) * (k - 1)) - 1 := by omega
      _ = k + (n + 3 - 1) * (k - 1) := by
        have hstep : n + 3 - 1 = (n + 2 - 1) + 1 := by omega
        rw [hstep, Nat.add_one_mul]
        omega

/-- **Lemma 2.3** (`\label{lem2.3}`, `main.tex:363-366`, Hegedűs): if `ℋ` is a `k`-uniform
intersecting family of finite subsets of `α` with `2 ≤ #ℋ`, then
`#(ℋ.biUnion id) ≤ k + (#ℋ - 1) * (k - 1)`. -/
theorem lem2_3 {α : Type*} [DecidableEq α] {k : ℕ} {ℋ : Finset (Finset α)}
    (ht : 2 ≤ #ℋ) (hsz : (ℋ : Set (Finset α)).Sized k)
    (hint : (ℋ : Set (Finset α)).Intersecting) :
    #(ℋ.biUnion id) ≤ k + (#ℋ - 1) * (k - 1) :=
  cor2_4 ht (fun _ hH ↦ (hsz hH).le) hint

end HellyAndUnionLemmas

section BinomialAndShiftedBounds

/-- Monotonicity of `m.choose j` below the midpoint: if `j ≤ r` and `2 * r ≤ m`, then
`m.choose j ≤ m.choose r`. -/
theorem choose_le_choose_of_le_half {m j r : ℕ} (hjr : j ≤ r) (hrm : 2 * r ≤ m) :
    m.choose j ≤ m.choose r := by
  induction r with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjr
    exact le_rfl
  | succ r ih =>
    rcases eq_or_lt_of_le hjr with rfl | hlt
    · exact le_rfl
    · have hjr' : j ≤ r := Nat.lt_succ_iff.mp hlt
      refine (ih hjr' (by omega)).trans ?_
      have hmul : m.choose (r + 1) * (r + 1) = m.choose r * (m - r) :=
        Nat.choose_succ_right_eq m r
      have hle : m.choose r * (r + 1) ≤ m.choose r * (m - r) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [← hmul] at hle
      exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos r)

/-- **Lemma 2.5** (`\label{lem2.5}`, `main.tex:379-382`): if `2 ≤ n` and `s ^ 2 ≤ n`, then
`∑ j ∈ range (s + 1), (n - 2).choose j ≤ n.choose s`. -/
theorem lem2_5 {n s : ℕ} (hn2 : 2 ≤ n) (hns : s ^ 2 ≤ n) :
    ∑ j ∈ range (s + 1), (n - 2).choose j ≤ n.choose s := by
  rcases s with _ | s
  · simp
  rcases s with _ | r
  · simp [sum_range_succ]
    omega
  -- Now `s = r + 2 ≥ 2`.
  change (r + 2) ^ 2 ≤ n at hns
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpascal : (m + 2).choose (r + 2) =
      m.choose (r + 2) + m.choose (r + 1) + (m + 1).choose (r + 1) := by
    rw [Nat.choose_succ_succ' (m + 1) (r + 1), Nat.choose_succ_succ' m (r + 1)]
    ac_rfl
  rw [sum_range_succ, sum_range_succ, hpascal]
  have hhalf : 2 * r ≤ m := by nlinarith
  have hsum_le : ∑ j ∈ range (r + 1), m.choose j ≤ (r + 1) * m.choose r := by
    calc ∑ j ∈ range (r + 1), m.choose j
      _ ≤ ∑ _ ∈ range (r + 1), m.choose r :=
        sum_le_sum fun j hj ↦ choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (mem_range.mp hj))
          hhalf
      _ = (r + 1) * m.choose r := by simp
  have hstep_mul : (r + 1) * ((m + 1).choose (r + 1)) = (m + 1) * m.choose r := by
    simpa [mul_comm] using (Nat.add_one_mul_choose_eq m r).symm
  have hr1_sq : (r + 1) * (r + 1) ≤ m + 1 := by nlinarith
  have hkey : (r + 1) * m.choose r ≤ (m + 1).choose (r + 1) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos r)
    calc (r + 1) * ((r + 1) * m.choose r)
      _ = ((r + 1) * (r + 1)) * m.choose r := by ring
      _ ≤ (m + 1) * m.choose r := Nat.mul_le_mul_right _ hr1_sq
      _ = (r + 1) * (m + 1).choose (r + 1) := hstep_mul.symm
  have hfinal := hsum_le.trans hkey
  omega

private lemma choose_le_choose_add (B b t : ℕ) :
    B.choose b ≤ (B + t).choose (b + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    refine ih.trans ?_
    rw [show B + (t + 1) = B + t + 1 by omega, show b + (t + 1) = b + t + 1 by omega,
      Nat.choose_succ_succ']
    exact Nat.le_add_right _ _

/-- Binomial shift inequality: if `B + t ≤ A`, then `B.choose b ≤ A.choose (b + t)`. -/
theorem choose_le_choose_add_of_add_le {B b t A : ℕ} (hBA : B + t ≤ A) :
    B.choose b ≤ A.choose (b + t) :=
  (choose_le_choose_add B b t).trans (Nat.choose_le_choose (b + t) hBA)

/-- **Theorem 2.6** (`\label{thm2.6}`, `main.tex:398-402`, Liu--Zhang--Xiao Corollary 1.8): let
`L : Finset ℕ` be a nonempty set of `s = #L` nonnegative integers with minimum `l₁ = L.min' hL`, and
let `𝒜` be an `L`-intersecting family of subsets of a finite ground type `α` (`n = Fintype.card α`)
with maximum subset size `k = maxSubsetSize 𝒜`. If `(k ^ 2).choose (l₁ + 1) * s + l₁ ≤ n`, then
`#𝒜 ≤ ∑ j ∈ range (s + 1), (n - l₁).choose j`. -/
theorem thm2_6 {α : Type u} [Fintype α] [DecidableEq α] {L : Finset ℕ} (hL : L.Nonempty)
    {𝒜 : Finset (Finset α)} (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α)))
    (hn : ((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card α) :
    #𝒜 ≤ ∑ j ∈ range (#L + 1), (Fintype.card α - L.min' hL).choose j := by
  set l₁ : ℕ := L.min' hL
  -- Strong induction on `l₁` over arbitrary finite ground type `β : Type u`.
  suffices hmain : ∀ (m : ℕ) {β : Type u} [Fintype β] [DecidableEq β] (L' : Finset ℕ)
      (hL' : L'.Nonempty) (ℬ : Finset (Finset β)),
      L'.min' hL' = m →
      Set.IsIntersectingOf (L' : Set ℕ) (ℬ : Set (Finset β)) →
      ((maxSubsetSize ℬ) ^ 2).choose (m + 1) * #L' + m ≤ Fintype.card β →
      #ℬ ≤ ∑ j ∈ range (#L' + 1), (Fintype.card β - m).choose j from
    hmain l₁ L hL 𝒜 rfl h𝒜 hn
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro β _ _ L' hL' ℬ hm hℬ hnβ
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simpa using Finset.card_le_sum_choose_of_isIntersectingOf hℬ
    by_cases hcard : #ℬ ≤ 1
    · have h0 : 1 ≤ ∑ j ∈ range (#L' + 1), (Fintype.card β - m).choose j := by
        rw [sum_range_succ']
        simp
      exact hcard.trans h0
    have hcard2 : 2 ≤ #ℬ := by omega
    obtain ⟨B₀, hB₀⟩ : ℬ.Nonempty := card_pos.mp (by omega)
    let Z : Finset β := ℬ.inf' ⟨B₀, hB₀⟩ id
    let t : ℕ := #Z
    by_cases ht_ge : m ≤ t
    · -- Case A: `m ≤ #Z`. Pick `Z₀ ⊆ Z` of size `m` and apply Babai--Frankl on `β \ Z₀`.
      obtain ⟨Z₀, hZ₀Z, hZ₀card⟩ := exists_subset_card_eq ht_ge
      let U : Finset β := univ \ Z₀
      let toSub : Finset β → Finset ↥U := fun B ↦ univ.filter fun u : ↥U ↦ u.1 ∈ B
      have hZ₀B : ∀ B ∈ ℬ, Z₀ ⊆ B := fun B hB ↦ hZ₀Z.trans (inf'_le id hB)
      have hinj : Set.InjOn toSub (ℬ : Set (Finset β)) := by
        intro B₁ hB₁ B₂ hB₂ heq
        ext x
        by_cases hxZ : x ∈ Z₀
        · exact iff_of_true (hZ₀B B₁ hB₁ hxZ) (hZ₀B B₂ hB₂ hxZ)
        · have hxU : x ∈ U := mem_sdiff.mpr ⟨mem_univ x, hxZ⟩
          simpa [toSub] using Finset.ext_iff.mp heq ⟨x, hxU⟩
      let ℬ' : Finset (Finset ↥U) := ℬ.image toSub
      let L'' : Finset ℕ := L'.image (· - m)
      have hℬ'_int : Set.IsIntersectingOf (L'' : Set ℕ) (ℬ' : Set (Finset ↥U)) := by
        intro C₁ hC₁ C₂ hC₂ hne
        rcases mem_image.mp (mem_coe.mp hC₁) with ⟨B₁, hB₁, rfl⟩
        rcases mem_image.mp (mem_coe.mp hC₂) with ⟨B₂, hB₂, rfl⟩
        have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg toSub h)
        have hinter_L : #(B₁ ∩ B₂) ∈ L' := mem_coe.mp (hℬ hB₁ hB₂ hBne)
        have hcard_inter : #(toSub B₁ ∩ toSub B₂) = #(B₁ ∩ B₂) - m := by
          have hbij : #(toSub B₁ ∩ toSub B₂) = #((B₁ ∩ B₂) \ Z₀) := by
            refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
            · intro u hu
              simp only [toSub, mem_inter, mem_filter, mem_univ, true_and] at hu
              exact mem_sdiff.mpr ⟨mem_inter.mpr hu, (mem_sdiff.mp u.2).2⟩
            · intro u₁ _ u₂ _ h12; exact Subtype.ext h12
            · intro x hx
              have hx' := mem_sdiff.mp hx
              exact ⟨⟨x, mem_sdiff.mpr ⟨mem_univ x, hx'.2⟩⟩, by
                simp [toSub, mem_inter.mp hx'.1], rfl⟩
          rw [hbij, card_sdiff_of_subset (subset_inter (hZ₀B B₁ hB₁) (hZ₀B B₂ hB₂)), hZ₀card]
        rw [mem_coe, hcard_inter]
        exact mem_image_of_mem (· - m) hinter_L
      have hfw := Finset.card_le_sum_choose_of_isIntersectingOf hℬ'_int
      have hcard_eq : #ℬ' = #ℬ := card_image_of_injOn hinj
      have hU_card : Fintype.card ↥U = Fintype.card β - m := by
        rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ Z₀), card_univ, hZ₀card]
      have hL''_le : #L'' ≤ #L' := card_image_le
      rw [hcard_eq, hU_card] at hfw
      exact hfw.trans (sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.add_le_add_right hL''_le 1)) fun _ _ _ ↦ Nat.zero_le _)
    · push Not at ht_ge
      -- Every `B ∈ ℬ` has `m + 1 ≤ #B`: if `#B ≤ m`, pick `B₂ ≠ B` in `ℬ`; `#(B ∩ B₂) ≥ m ≥ #B`
      -- forces `B ⊆ B₂`, hence `B ⊆ Z` and `m ≤ #B ≤ #Z = t`, contradicting `t < m`.
      have hB_gt : ∀ B ∈ ℬ, m + 1 ≤ #B := by
        intro B hB
        by_contra hle
        have hBm : #B ≤ m := by omega
        obtain ⟨B₂, hB₂⟩ : (ℬ.erase B).Nonempty := card_pos.mp (by rw [card_erase_of_mem hB]; omega)
        have hmin_le : m ≤ #(B ∩ B₂) := by
          rw [← hm]
          exact min'_le L' _ (mem_coe.mp (hℬ hB (mem_of_mem_erase hB₂) (ne_of_mem_erase hB₂).symm))
        have hle_B : #(B ∩ B₂) ≤ #B := card_le_card inter_subset_left
        have hBM : #B = m := by omega
        have hsub_all : ∀ D ∈ ℬ, B ⊆ D := by
          intro D hD
          by_cases hBD : B = D
          · exact hBD ▸ Subset.rfl
          · have hD_ge : #B ≤ #(B ∩ D) := by
              rw [hBM, ← hm]
              exact min'_le L' _ (mem_coe.mp (hℬ hB hD hBD))
            exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left hD_ge)
        have hBZ : B ⊆ Z := le_inf' ⟨B₀, hB₀⟩ id hsub_all
        have hle_t : m ≤ t := hBM ▸ card_le_card hBZ
        omega
      rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
      · -- Case C: `t = 0`, i.e. `Z = ∅` (`⋂_{B ∈ ℬ} B = ∅`).
        have hZ_empty : Z = ∅ := card_eq_zero.mp ht0
        let k : ℕ := maxSubsetSize ℬ
        have hk_ge : m + 1 ≤ k := (hB_gt B₀ hB₀).trans (card_le_maxSubsetSize hB₀)
        -- Apply Lemma 2.1 (`d = k + 1`) to find `ℋ ⊆ ℬ` with `#ℋ ≤ k + 1` and `⋂ ℋ = ∅`.
        have hHelly := lem2_1 (d := k + 1) (fun B hB ↦ card_le_maxSubsetSize hB) le_rfl
        obtain ⟨ℋ, hℋℬ, hℋne, hℋcard, hℋinf⟩ :=
          (isHellyFamily_iff.mp hHelly).2 Subset.rfl ⟨B₀, hB₀⟩ hZ_empty
        -- `#ℋ ≥ 2` since every `H ∈ ℋ` is nonempty (`m + 1 ≤ #H`).
        have hℋ2 : 2 ≤ #ℋ := by
          by_contra hlt2
          have ⟨H₁, hH₁⟩ := hℋne
          obtain ⟨x, hx₁⟩ : H₁.Nonempty := card_pos.mp (by
            have := hB_gt H₁ (hℋℬ hH₁); omega)
          have hx_inf : x ∈ ℋ.inf' hℋne id := by
            rw [mem_inf']
            intro H₂ hH₂
            have h12 : H₂ = H₁ := card_le_one.mp (by omega) H₂ hH₂ H₁ hH₁
            exact h12 ▸ hx₁
          rw [hℋinf] at hx_inf
          exact notMem_empty x hx_inf
        have hℬ_int : (ℬ : Set (Finset β)).Intersecting := by
          intro A hA B hB hdisj
          by_cases hAB : A = B
          · subst hAB
            have hA0 : A = ∅ := disjoint_self.mp hdisj
            have hgt := hB_gt A hA
            rw [hA0, card_empty] at hgt
            omega
          · have hmin_le : m ≤ #(A ∩ B) := by
              rw [← hm]
              exact min'_le L' _ (mem_coe.mp (hℬ hA hB hAB))
            rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty] at hmin_le
            omega
        let M : Finset β := ℋ.biUnion id
        have hM_card : #M ≤ k ^ 2 := by
          have hcor : #M ≤ k + (#ℋ - 1) * (k - 1) :=
            cor2_4 hℋ2 (fun H hH ↦ card_le_maxSubsetSize (hℋℬ hH))
              (hℬ_int.mono (coe_subset.mpr hℋℬ))
          have hcalc : k + (#ℋ - 1) * (k - 1) ≤ k + k * (k - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right (k - 1) (by omega)) k
          have hk2 : k + k * (k - 1) = k ^ 2 := by
            rcases k with _ | k'
            · simp
            · simp only [Nat.add_sub_cancel]
              ring
          exact hcor.trans (hcalc.trans_eq hk2)
        -- By Lemma 2.2, `m + 1 ≤ #(M ∩ B)` for every `B ∈ ℬ`.
        have hMB : ∀ B ∈ ℬ, m + 1 ≤ #(M ∩ B) := by
          intro B hB
          refine lem2_2 hm_pos hℋne hℋinf fun H hH ↦ ?_
          by_cases hBH : B = H
          · subst hBH; rw [inter_self]; exact (by omega : m ≤ m + 1).trans (hB_gt B hB)
          · rw [← hm]; exact min'_le L' _ (mem_coe.mp (hℬ hB (hℋℬ hH) hBH))
        -- Cover `ℬ` by `ℬ(T) = {B ∈ ℬ | T ⊆ B}` over `T ∈ powersetCard (m + 1) M`.
        have hcover : ℬ ⊆ (powersetCard (m + 1) M).biUnion
            (fun T ↦ ℬ.filter (fun B ↦ T ⊆ B)) := by
          intro B hB
          obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (hMB B hB)
          exact mem_biUnion.mpr ⟨T,
            mem_powersetCard.mpr ⟨hTsub.trans inter_subset_left, hTcard⟩,
            mem_filter.mpr ⟨hB, hTsub.trans inter_subset_right⟩⟩
        -- Bound each `#(ℬ.filter (T ⊆ ·))` via Frankl--Wilson on `univ \ T`.
        have hslice_bound : ∀ T ∈ powersetCard (m + 1) M,
            #(ℬ.filter fun B ↦ T ⊆ B) ≤
              ∑ j ∈ range #L', (Fintype.card β - m - 1).choose j := by
          intro T hT
          have hTcard : #T = m + 1 := (mem_powersetCard.mp hT).2
          let U : Finset β := univ \ T
          let toSub : Finset β → Finset ↥U := fun B ↦ univ.filter fun u : ↥U ↦ u.1 ∈ B
          let ℬT : Finset (Finset β) := ℬ.filter fun B ↦ T ⊆ B
          have hinjT : Set.InjOn toSub (ℬT : Set (Finset β)) := by
            intro B₁ hB₁ B₂ hB₂ heq
            have hT₁ : T ⊆ B₁ := (mem_filter.mp (mem_coe.mp hB₁)).2
            have hT₂ : T ⊆ B₂ := (mem_filter.mp (mem_coe.mp hB₂)).2
            ext x
            by_cases hxT : x ∈ T
            · exact iff_of_true (hT₁ hxT) (hT₂ hxT)
            · exact by simpa [toSub] using
                Finset.ext_iff.mp heq ⟨x, mem_sdiff.mpr ⟨mem_univ x, hxT⟩⟩
          let Lstar : Finset ℕ := (L'.erase m).image (· - (m + 1))
          have hm_mem : m ∈ L' := hm ▸ min'_mem L' hL'
          have hLstar_card : #Lstar ≤ #L' - 1 := by
            calc #Lstar ≤ #(L'.erase m) := card_image_le
              _ = #L' - 1 := card_erase_of_mem hm_mem
          have hintT : Set.IsIntersectingOf (Lstar : Set ℕ)
              ((ℬT.image toSub : Finset (Finset ↥U)) : Set (Finset ↥U)) := by
            intro C₁ hC₁ C₂ hC₂ hne
            rcases mem_image.mp (mem_coe.mp hC₁) with ⟨B₁, hB₁, rfl⟩
            rcases mem_image.mp (mem_coe.mp hC₂) with ⟨B₂, hB₂, rfl⟩
            have hB₁_mem := mem_filter.mp hB₁
            have hB₂_mem := mem_filter.mp hB₂
            have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg toSub h)
            have hinter_L : #(B₁ ∩ B₂) ∈ L' := mem_coe.mp (hℬ hB₁_mem.1 hB₂_mem.1 hBne)
            have hT_sub_inter : T ⊆ B₁ ∩ B₂ := subset_inter hB₁_mem.2 hB₂_mem.2
            have hinter_gt : m + 1 ≤ #(B₁ ∩ B₂) := hTcard ▸ card_le_card hT_sub_inter
            have hinter_erase : #(B₁ ∩ B₂) ∈ L'.erase m :=
              mem_erase.mpr ⟨by omega, hinter_L⟩
            have hcard_inter : #(toSub B₁ ∩ toSub B₂) = #(B₁ ∩ B₂) - (m + 1) := by
              have hbij : #(toSub B₁ ∩ toSub B₂) = #((B₁ ∩ B₂) \ T) := by
                refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
                · intro u hu
                  simp only [toSub, mem_inter, mem_filter, mem_univ, true_and] at hu
                  exact mem_sdiff.mpr ⟨mem_inter.mpr hu, (mem_sdiff.mp u.2).2⟩
                · intro u₁ _ u₂ _ h12; exact Subtype.ext h12
                · intro x hx
                  have hx' := mem_sdiff.mp hx
                  exact ⟨⟨x, mem_sdiff.mpr ⟨mem_univ x, hx'.2⟩⟩, by
                    simp [toSub, mem_inter.mp hx'.1], rfl⟩
              rw [hbij, card_sdiff_of_subset hT_sub_inter, hTcard]
            rw [mem_coe, hcard_inter]
            exact mem_image_of_mem (· - (m + 1)) hinter_erase
          have hfw := Finset.card_le_sum_choose_of_isIntersectingOf hintT
          rw [card_image_of_injOn hinjT] at hfw
          have hUcard : Fintype.card ↥U = Fintype.card β - m - 1 := by
            rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ T), card_univ, hTcard]
            omega
          rw [hUcard] at hfw
          have hL'_pos : 1 ≤ #L' := card_pos.mpr hL'
          exact hfw.trans (sum_le_sum_of_subset_of_nonneg
            (range_mono (by omega)) fun _ _ _ ↦ Nat.zero_le _)
        have htotal : #ℬ ≤ (k ^ 2).choose (m + 1) *
            ∑ j ∈ range #L', (Fintype.card β - m - 1).choose j := by
          calc #ℬ
            _ ≤ #((powersetCard (m + 1) M).biUnion (fun T ↦ ℬ.filter fun B ↦ T ⊆ B)) :=
              card_le_card hcover
            _ ≤ ∑ T ∈ powersetCard (m + 1) M, #(ℬ.filter fun B ↦ T ⊆ B) := card_biUnion_le
            _ ≤ ∑ _ ∈ powersetCard (m + 1) M,
                  ∑ j ∈ range #L', (Fintype.card β - m - 1).choose j :=
              sum_le_sum hslice_bound
            _ = (#M).choose (m + 1) *
                  ∑ j ∈ range #L', (Fintype.card β - m - 1).choose j := by
              simp [card_powersetCard]
            _ ≤ (k ^ 2).choose (m + 1) *
                  ∑ j ∈ range #L', (Fintype.card β - m - 1).choose j :=
              Nat.mul_le_mul_right _ (Nat.choose_le_choose (m + 1) hM_card)
        -- Termwise `c * (N - 1).choose j ≤ N.choose (j + 1)` since `c * (j + 1) ≤ c * s ≤ N`!
        set c : ℕ := (k ^ 2).choose (m + 1)
        set N : ℕ := Fintype.card β - m
        have hc_le : c * #L' ≤ N := by omega
        have hN_pos : 1 ≤ N := by
          have hc_pos : 1 ≤ c := Nat.choose_pos (by nlinarith : m + 1 ≤ k ^ 2)
          have hs_pos : 1 ≤ #L' := card_pos.mpr hL'
          have : 1 ≤ c * #L' := Nat.mul_pos hc_pos hs_pos
          omega
        have hterm : ∀ j ∈ range #L',
            c * (N - 1).choose j ≤ N.choose (j + 1) := by
          intro j hj
          have hj_lt : j < #L' := mem_range.mp hj
          refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos j)
          have hident : (j + 1) * N.choose (j + 1) = N * (N - 1).choose j := by
            obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
            rw [hN']
            simpa [mul_comm] using (Nat.add_one_mul_choose_eq N' j).symm
          calc (j + 1) * (c * (N - 1).choose j)
            _ = (c * (j + 1)) * (N - 1).choose j := by ring
            _ ≤ (c * #L') * (N - 1).choose j :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (by omega))
            _ ≤ N * (N - 1).choose j := Nat.mul_le_mul_right _ hc_le
            _ = (j + 1) * N.choose (j + 1) := hident.symm
        calc #ℬ
          _ ≤ c * ∑ j ∈ range #L', (N - 1).choose j := htotal
          _ = ∑ j ∈ range #L', c * (N - 1).choose j := mul_sum _ _ _
          _ ≤ ∑ j ∈ range #L', N.choose (j + 1) := sum_le_sum hterm
          _ ≤ ∑ j ∈ range #L', N.choose (j + 1) + N.choose 0 := Nat.le_add_right _ _
          _ = ∑ j ∈ range (#L' + 1), N.choose j := (sum_range_succ' _ _).symm
      · -- Case B: `1 ≤ t < m`. Remove `Z` and apply strong induction hypothesis at `m - t < m`.
        let U : Finset β := univ \ Z
        let toSub : Finset β → Finset ↥U := fun B ↦ univ.filter fun u : ↥U ↦ u.1 ∈ B
        have hZB : ∀ B ∈ ℬ, Z ⊆ B := fun B hB ↦ inf'_le id hB
        have hinj : Set.InjOn toSub (ℬ : Set (Finset β)) := by
          intro B₁ hB₁ B₂ hB₂ heq
          ext x
          by_cases hxZ : x ∈ Z
          · exact iff_of_true (hZB B₁ hB₁ hxZ) (hZB B₂ hB₂ hxZ)
          · exact by simpa [toSub] using
              Finset.ext_iff.mp heq ⟨x, mem_sdiff.mpr ⟨mem_univ x, hxZ⟩⟩
        let ℬ' : Finset (Finset ↥U) := ℬ.image toSub
        let L'' : Finset ℕ := L'.image (· - t)
        have hL''_ne : L''.Nonempty := hL'.image (· - t)
        have hmin'' : L''.min' hL''_ne = m - t := by
          apply le_antisymm
          · exact min'_le L'' (m - t) (mem_image_of_mem (· - t) (hm ▸ min'_mem L' hL'))
          · rw [le_min'_iff]
            intro y hy
            rcases mem_image.mp hy with ⟨x, hx, rfl⟩
            have hmx : m ≤ x := hm ▸ min'_le L' x hx
            omega
        have hL''_card : #L'' = #L' := by
          refine card_image_of_injOn fun x hx y hy hxy ↦ ?_
          have hmx : t ≤ x := ht_ge.le.trans (hm ▸ min'_le L' x (mem_coe.mp hx))
          have hmy : t ≤ y := ht_ge.le.trans (hm ▸ min'_le L' y (mem_coe.mp hy))
          omega
        have hℬ'_int : Set.IsIntersectingOf (L'' : Set ℕ) (ℬ' : Set (Finset ↥U)) := by
          intro C₁ hC₁ C₂ hC₂ hne
          rcases mem_image.mp (mem_coe.mp hC₁) with ⟨B₁, hB₁, rfl⟩
          rcases mem_image.mp (mem_coe.mp hC₂) with ⟨B₂, hB₂, rfl⟩
          have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg toSub h)
          have hinter_L : #(B₁ ∩ B₂) ∈ L' := mem_coe.mp (hℬ hB₁ hB₂ hBne)
          have hcard_inter : #(toSub B₁ ∩ toSub B₂) = #(B₁ ∩ B₂) - t := by
            have hbij : #(toSub B₁ ∩ toSub B₂) = #((B₁ ∩ B₂) \ Z) := by
              refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
              · intro u hu
                simp only [toSub, mem_inter, mem_filter, mem_univ, true_and] at hu
                exact mem_sdiff.mpr ⟨mem_inter.mpr hu, (mem_sdiff.mp u.2).2⟩
              · intro u₁ _ u₂ _ h12; exact Subtype.ext h12
              · intro x hx
                have hx' := mem_sdiff.mp hx
                exact ⟨⟨x, mem_sdiff.mpr ⟨mem_univ x, hx'.2⟩⟩, by
                  simp [toSub, mem_inter.mp hx'.1], rfl⟩
            rw [hbij, card_sdiff_of_subset (subset_inter (hZB B₁ hB₁) (hZB B₂ hB₂))]
          rw [mem_coe, hcard_inter]
          exact mem_image_of_mem (· - t) hinter_L
        have hk'_le : maxSubsetSize ℬ' ≤ maxSubsetSize ℬ - t := by
          rw [maxSubsetSize_def]
          refine Finset.sup_le fun C hC ↦ ?_
          rcases mem_image.mp hC with ⟨B, hB, rfl⟩
          have hcardC : #(toSub B) = #B - t := by
            have hbij : #(toSub B) = #(B \ Z) := by
              refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
              · intro u hu
                simp only [toSub, mem_filter, mem_univ, true_and] at hu
                exact mem_sdiff.mpr ⟨hu, (mem_sdiff.mp u.2).2⟩
              · intro u₁ _ u₂ _ h12; exact Subtype.ext h12
              · intro x hx
                have hx' := mem_sdiff.mp hx
                exact ⟨⟨x, mem_sdiff.mpr ⟨mem_univ x, hx'.2⟩⟩, by simp [toSub, hx'.1], rfl⟩
            rw [hbij, card_sdiff_of_subset (hZB B hB)]
          have hBk : #B ≤ maxSubsetSize ℬ := card_le_maxSubsetSize hB
          omega
        have hk_ge : m + 1 ≤ maxSubsetSize ℬ :=
          (hB_gt B₀ hB₀).trans (card_le_maxSubsetSize hB₀)
        have hchoose_le : ((maxSubsetSize ℬ') ^ 2).choose (m - t + 1) ≤
            ((maxSubsetSize ℬ) ^ 2).choose (m + 1) := by
          have h1 : ((maxSubsetSize ℬ') ^ 2).choose (m - t + 1) ≤
              ((maxSubsetSize ℬ - t) ^ 2).choose (m - t + 1) :=
            Nat.choose_le_choose _ (Nat.pow_le_pow_left hk'_le 2)
          have h2 : ((maxSubsetSize ℬ - t) ^ 2).choose (m - t + 1) ≤
              ((maxSubsetSize ℬ) ^ 2).choose ((m - t + 1) + t) := by
            refine choose_le_choose_add_of_add_le ?_
            set K₀ := maxSubsetSize ℬ
            have hKt : t + 1 ≤ K₀ := by omega
            obtain ⟨d, hd⟩ : ∃ d, K₀ = t + d := ⟨K₀ - t, by omega⟩
            rw [hd, Nat.add_sub_cancel_left]
            have hd1 : 1 ≤ d := by omega
            nlinarith
          have hmt : (m - t + 1) + t = m + 1 := by omega
          exact h1.trans (hmt ▸ h2)
        have hUcard : Fintype.card ↥U = Fintype.card β - t := by
          rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ Z), card_univ]
        have hnU : ((maxSubsetSize ℬ') ^ 2).choose (m - t + 1) * #L'' + (m - t) ≤
            Fintype.card ↥U := by
          rw [hL''_card, hUcard]
          have hmul := Nat.mul_le_mul_right #L' hchoose_le
          omega
        have hres := ih (m - t) (by omega) L'' hL''_ne ℬ' hmin'' hℬ'_int hnU
        rw [card_image_of_injOn hinj, hL''_card, hUcard] at hres
        have hsub_eq : Fintype.card β - t - (m - t) = Fintype.card β - m := by omega
        rwa [hsub_eq] at hres

end BinomialAndShiftedBounds

section CrossIntersectingPolynomials

/-- Multilinear polynomial `f_A(S) = ∏_{l ∈ L} (v_A · v_S - l)` used in Lemma 2.7
(`main.tex:428`). -/
def lem27PolyF {α : Type*} [Fintype α] [DecidableEq α] (L : Finset ℕ) (A : Finset α) :
    Finset α → ℚ :=
  fun S ↦ ∏ l ∈ L, (dotProd (charVec A) (charVec S) - (l : ℚ))

/-- Definitional unfolding of `lem27PolyF`. -/
theorem lem27PolyF_def {α : Type*} [Fintype α] [DecidableEq α] (L : Finset ℕ) (A : Finset α) :
    lem27PolyF L A = fun S ↦ ∏ l ∈ L, (dotProd (charVec A) (charVec S) - (l : ℚ)) := by rfl

@[simp]
theorem lem27PolyF_apply {α : Type*} [Fintype α] [DecidableEq α] (L : Finset ℕ) (A S : Finset α) :
    lem27PolyF L A S = ∏ l ∈ L, ((#(A ∩ S) : ℚ) - (l : ℚ)) := by
  simp [lem27PolyF]

/-- Multilinear polynomial `g_R(S) = (1 - x_{x₀}) ∏_{j ∈ R \ {x₀}} x_j` used in Lemma 2.7
(`main.tex:435`). -/
def lem27PolyG {α : Type*} [DecidableEq α] (x₀ : α) (R : Finset α) : Finset α → ℚ :=
  fun S ↦ (1 - charVec S x₀) * ∏ j ∈ R.erase x₀, charVec S j

/-- Definitional unfolding of `lem27PolyG`. -/
theorem lem27PolyG_def {α : Type*} [DecidableEq α] (x₀ : α) (R : Finset α) :
    lem27PolyG x₀ R = fun S ↦ (1 - charVec S x₀) * ∏ j ∈ R.erase x₀, charVec S j := by rfl

@[simp]
theorem lem27PolyG_apply_of_mem {α : Type*} [DecidableEq α] {x₀ : α} (R : Finset α)
    {S : Finset α} (hx₀ : x₀ ∈ S) :
    lem27PolyG x₀ R S = 0 := by
  simp [lem27PolyG, hx₀]

theorem lem27PolyG_apply_of_notMem {α : Type*} [DecidableEq α] {x₀ : α} (R : Finset α)
    {S : Finset α} (hx₀ : x₀ ∉ S) :
    lem27PolyG x₀ R S = Finset.subsetMonomial ℚ (R.erase x₀) S := by
  rw [lem27PolyG_def, Finset.subsetMonomial_apply]
  simp only [charVec_apply, hx₀, ↓reduceIte, sub_zero, one_mul]
  split_ifs with hsub
  · exact Finset.prod_eq_one fun j hj ↦ by simp [hsub hj]
  · obtain ⟨j, hjR, hjS⟩ := not_subset.mp hsub
    exact Finset.prod_eq_zero hjR (by simp [hjS])

private lemma lem27PolyF_mem_multilinearSubmodule {α : Type*} [Fintype α] [DecidableEq α]
    (L : Finset ℕ) (A : Finset α) :
    lem27PolyF L A ∈ Finset.multilinearSubmodule ℚ α #L := by
  have hrew : lem27PolyF L A =
      ∏ l ∈ L, ((∑ a ∈ A, Finset.subsetMonomial ℚ ({a} : Finset α)) -
        (l : ℚ) • Finset.subsetMonomial ℚ (∅ : Finset α)) := by
    ext S
    simp only [lem27PolyF_apply, Finset.prod_apply, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_subsetMonomial_singleton,
      Finset.subsetMonomial_empty, Pi.one_apply, mul_one]
  rw [hrew]
  refine Finset.prod_mem_multilinearSubmodule le_rfl fun l _ ↦ ?_
  exact Submodule.sub_mem _
    (Submodule.sum_mem _ fun a _ ↦
      Finset.subsetMonomial_mem_multilinearSubmodule (by simp))
    (Submodule.smul_mem _ _ (Finset.subsetMonomial_mem_multilinearSubmodule (by simp)))

private lemma lem27PolyG_mem_multilinearSubmodule {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (x₀ : α) {R : Finset α} (hx₀ : x₀ ∈ R) (hR : #R ≤ s) :
    lem27PolyG x₀ R ∈ Finset.multilinearSubmodule ℚ α s := by
  have hR_pos : 1 ≤ #R := card_pos.mpr ⟨x₀, hx₀⟩
  have hs_pos : 1 ≤ s := hR_pos.trans hR
  have hrew : lem27PolyG x₀ R =
      (Finset.subsetMonomial ℚ (∅ : Finset α) - Finset.subsetMonomial ℚ ({x₀} : Finset α)) *
        Finset.subsetMonomial ℚ (R.erase x₀) := by
    ext S
    by_cases hS : x₀ ∈ S
    · simp [hS]
    · rw [lem27PolyG_apply_of_notMem R hS]
      simp [hS]
  rw [hrew, show s = 1 + (s - 1) by omega]
  refine Finset.mul_mem_multilinearSubmodule ?_ ?_
  · exact Submodule.sub_mem _
      (Finset.subsetMonomial_mem_multilinearSubmodule (by simp))
      (Finset.subsetMonomial_mem_multilinearSubmodule (by simp))
  · refine Finset.subsetMonomial_mem_multilinearSubmodule ?_
    rw [card_erase_of_mem hx₀]
    omega

/-- **Lemma 2.7, Claim 1** (`main.tex:447`): in any zero linear combination
`∑ i, α_i f_{A_i} + ∑_{R ∈ Q} β_R g_R = 0`, every index `c` satisfying `x₀ ∈ A c` has
`α_coeff c = 0`. -/
theorem lem2_7_claim1 {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} {L : Finset ℕ}
    {A B : Fin m → Finset α} (hcross : IsCrossPairIntersectingOf (L : Set ℕ) A B)
    (hsub : ∀ i : Fin m, A i ⊆ B i) (hnotMem : ∀ i : Fin m, #(A i) ∉ L)
    (x₀ : α) {Q : Finset (Finset α)}
    {α_coeff : Fin m → ℚ} {β_coeff : ↥Q → ℚ}
    (hrel : ∑ i : Fin m, α_coeff i • lem27PolyF L (A i) +
      ∑ R : ↥Q, β_coeff R • lem27PolyG x₀ R.1 = 0)
    (c : Fin m) (hxc : x₀ ∈ A c) :
    α_coeff c = 0 := by
  have hxBc : x₀ ∈ B c := hsub c hxc
  have heval : (∑ i : Fin m, α_coeff i • lem27PolyF L (A i) +
      ∑ R : ↥Q, β_coeff R • lem27PolyG x₀ R.1) (B c) = 0 := by
    rw [hrel]; rfl
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    lem27PolyG_apply_of_mem _ hxBc, mul_zero, sum_const_zero, add_zero] at heval
  rw [Finset.sum_eq_single c] at heval
  · have hAcBc : A c ∩ B c = A c := inter_eq_left.mpr (hsub c)
    have hne0 : lem27PolyF L (A c) (B c) ≠ 0 := by
      rw [lem27PolyF_apply, hAcBc]
      refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr ?_
      intro hcast
      exact hnotMem c ((Nat.cast_injective hcast) ▸ hl)
    exact (mul_eq_zero.mp heval).resolve_right hne0
  · intro j _ hjc
    have hmem : #(A j ∩ B c) ∈ L := mem_coe.mp (isCrossPairIntersectingOf_iff.mp hcross j c hjc)
    have hzero : lem27PolyF L (A j) (B c) = 0 := by
      rw [lem27PolyF_apply]
      exact Finset.prod_eq_zero hmem (by simp)
    rw [hzero, mul_zero]
  · exact fun h ↦ absurd (mem_univ c) h

/-- **Lemma 2.7, Claim 2** (`main.tex:454`): in any zero linear combination
`∑ i, α_i f_{A_i} + ∑_{R ∈ Q} β_R g_R = 0`, every index `c` satisfying `x₀ ∉ A c` also has
`α_coeff c = 0`. -/
theorem lem2_7_claim2 {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} {L : Finset ℕ}
    {A B : Fin m → Finset α} (hcross : IsCrossPairIntersectingOf (L : Set ℕ) A B)
    (hsub : ∀ i : Fin m, A i ⊆ B i) (hnotMem : ∀ i : Fin m, #(A i) ∉ L)
    (x₀ : α) {Q : Finset (Finset α)}
    {α_coeff : Fin m → ℚ} {β_coeff : ↥Q → ℚ}
    (hrel : ∑ i : Fin m, α_coeff i • lem27PolyF L (A i) +
      ∑ R : ↥Q, β_coeff R • lem27PolyG x₀ R.1 = 0)
    (c : Fin m) (hxc : x₀ ∉ A c) :
    α_coeff c = 0 := by
  let B'c : Finset α := insert x₀ (B c)
  have hxB'c : x₀ ∈ B'c := mem_insert_self x₀ (B c)
  have heval : (∑ i : Fin m, α_coeff i • lem27PolyF L (A i) +
      ∑ R : ↥Q, β_coeff R • lem27PolyG x₀ R.1) B'c = 0 := by
    rw [hrel]; rfl
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    lem27PolyG_apply_of_mem _ hxB'c, mul_zero, sum_const_zero, add_zero] at heval
  rw [Finset.sum_eq_single c] at heval
  · have hinter_eq : A c ∩ B'c = A c := by
      have h1 : A c ∩ B'c = A c ∩ B c := by
        ext y
        simp only [B'c, mem_inter, mem_insert]
        exact ⟨fun ⟨hyA, hyB⟩ ↦ ⟨hyA, hyB.resolve_left fun hyx ↦ hxc (hyx ▸ hyA)⟩,
          fun ⟨hyA, hyB⟩ ↦ ⟨hyA, Or.inr hyB⟩⟩
      exact h1.trans (inter_eq_left.mpr (hsub c))
    have hne0 : lem27PolyF L (A c) B'c ≠ 0 := by
      rw [lem27PolyF_apply, hinter_eq]
      refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr ?_
      intro hcast
      exact hnotMem c ((Nat.cast_injective hcast) ▸ hl)
    exact (mul_eq_zero.mp heval).resolve_right hne0
  · intro j _ hjc
    by_cases hxj : x₀ ∈ A j
    · rw [lem2_7_claim1 hcross hsub hnotMem x₀ hrel j hxj, zero_mul]
    · have hinter_eq : A j ∩ B'c = A j ∩ B c := by
        ext y
        simp only [B'c, mem_inter, mem_insert]
        refine ⟨fun ⟨hyA, hyB⟩ ↦ ⟨hyA, hyB.resolve_left fun hyx ↦ hxj (hyx ▸ hyA)⟩,
          fun ⟨hyA, hyB⟩ ↦ ⟨hyA, Or.inr hyB⟩⟩
      have hmem : #(A j ∩ B c) ∈ L := mem_coe.mp (isCrossPairIntersectingOf_iff.mp hcross j c hjc)
      have hzero : lem27PolyF L (A j) B'c = 0 := by
        rw [lem27PolyF_apply, hinter_eq]
        exact Finset.prod_eq_zero hmem (by simp)
      rw [hzero, mul_zero]
  · exact fun h ↦ absurd (mem_univ c) h

/-- **Lemma 2.7** (`\label{lem2.7}`, `main.tex:414-419`): let `L : Finset ℕ` be a finite set of
`s = #L` nonnegative integers, and let `A, B : Fin m → Finset α` be indexed families of subsets of a
nonempty finite ground type `α` (`n = Fintype.card α ≥ 1`) such that (i) `#(A i ∩ B j) ∈ L` for all
`i ≠ j` and (ii) `A i ⊆ B i` and `#(A i) ∉ L` for all `i : Fin m`. Then `A` is injective and
`m = #(univ.image A) ≤ ∑ j ∈ range (#L + 1), (Fintype.card α - 1).choose j`. -/
theorem lem2_7 {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {m : ℕ}
    {L : Finset ℕ} {A B : Fin m → Finset α}
    (hcross : IsCrossPairIntersectingOf (L : Set ℕ) A B)
    (hsub : ∀ i : Fin m, A i ⊆ B i) (hnotMem : ∀ i : Fin m, #(A i) ∉ L) :
    #(univ.image A) = m ∧
      m ≤ ∑ j ∈ range (#L + 1), (Fintype.card α - 1).choose j := by
  have hinj : Function.Injective A := injective_of_isCrossPairIntersectingOf hcross hsub hnotMem
  refine ⟨by rw [card_image_of_injective _ hinj, card_fin], ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty α›
  let Q : Finset (Finset α) := univ.filter fun R : Finset α ↦ x₀ ∈ R ∧ #R ≤ #L
  let fg : Fin m ⊕ ↥Q → Finset α → ℚ :=
    Sum.elim (fun i ↦ lem27PolyF L (A i)) (fun R ↦ lem27PolyG x₀ R.1)
  have hfg_mem : ∀ u : Fin m ⊕ ↥Q, fg u ∈ Finset.multilinearSubmodule ℚ α #L := by
    rintro (i | R)
    · exact lem27PolyF_mem_multilinearSubmodule L (A i)
    · have hR := (mem_filter.mp R.2).2
      exact lem27PolyG_mem_multilinearSubmodule x₀ hR.1 hR.2
  have hfg_li : LinearIndependent ℚ fg := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrel : ∑ i : Fin m, c (Sum.inl i) • lem27PolyF L (A i) +
        ∑ R : ↥Q, c (Sum.inr R) • lem27PolyG x₀ R.1 = 0 := by
      simpa [fg, Fintype.sum_sum_type] using hc
    have hc_left : ∀ i : Fin m, c (Sum.inl i) = 0 := by
      intro i
      by_cases hxi : x₀ ∈ A i
      · exact lem2_7_claim1 hcross hsub hnotMem x₀ hrel i hxi
      · exact lem2_7_claim2 hcross hsub hnotMem x₀ hrel i hxi
    have hbeta_rel : ∑ R : ↥Q, c (Sum.inr R) • lem27PolyG x₀ R.1 = 0 := by
      have h0 : ∑ i : Fin m, c (Sum.inl i) • lem27PolyF L (A i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hc_left i]
      simpa [h0] using hrel
    have hc_right : ∀ d : ℕ, ∀ R : ↥Q, #(R.1.erase x₀) = d → c (Sum.inr R) = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro R₀ hR₀
        let J₀ : Finset α := R₀.1.erase x₀
        have hxJ₀ : x₀ ∉ J₀ := notMem_erase x₀ R₀.1
        have heval : (∑ R : ↥Q, c (Sum.inr R) • lem27PolyG x₀ R.1) J₀ = 0 := by
          rw [hbeta_rel]; rfl
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          lem27PolyG_apply_of_notMem _ hxJ₀] at heval
        rw [Finset.sum_eq_single R₀] at heval
        · simpa [J₀] using heval
        · intro R _ hRR₀
          by_cases hsubJ : R.1.erase x₀ ⊆ J₀
          · have hne_erase : R.1.erase x₀ ≠ J₀ := by
              intro heq
              have hxR : x₀ ∈ R.1 := (mem_filter.mp R.2).2.1
              have hxR₀ : x₀ ∈ R₀.1 := (mem_filter.mp R₀.2).2.1
              have hReq : R.1 = R₀.1 := by
                rw [← insert_erase hxR, ← insert_erase hxR₀, heq]
              exact hRR₀ (Subtype.ext hReq)
            have hlt : #(R.1.erase x₀) < d :=
              hR₀ ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubJ, hne_erase⟩)
            rw [ih #(R.1.erase x₀) hlt R rfl, zero_mul]
          · simp [Finset.subsetMonomial_apply, hsubJ]
        · exact fun h ↦ absurd (mem_univ R₀) h
    exact Sum.rec hc_left fun R ↦ hc_right #(R.1.erase x₀) R rfl
  let gSub : Fin m ⊕ ↥Q → Finset.multilinearSubmodule ℚ α #L := fun u ↦ ⟨fg u, hfg_mem u⟩
  have hgSub_li : LinearIndependent ℚ gSub := by
    rw [Fintype.linearIndependent_iff] at hfg_li ⊢
    exact fun c hc u ↦ hfg_li c (by simpa [gSub] using congrArg Subtype.val hc) u
  have hdim := hgSub_li.fintype_card_le_finrank
  rw [Finset.finrank_multilinearSubmodule, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_coe] at hdim
  -- Compute `#Q = ∑ j ∈ range #L, (Fintype.card α - 1).choose j` and use Pascal's identity.
  let M : Finset α := univ.erase x₀
  have hM_card : #M = Fintype.card α - 1 := by
    rw [card_erase_of_mem (mem_univ x₀), card_univ]
  have hQ_card : #Q = ∑ j ∈ range #L, (Fintype.card α - 1).choose j := by
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · simp only [card_empty, range_zero, sum_empty, card_eq_zero]
      ext R
      simp only [Q, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨hxR, h0⟩
      exact notMem_empty x₀ ((Nat.le_zero.mp h0 |> card_eq_zero.mp) ▸ hxR)
    · have hs_pos : 1 ≤ #L := card_pos.mpr hLne
      have hbij : #Q = #(M.powerset.filter fun I ↦ #I ≤ #L - 1) := by
        refine Finset.card_bij (fun R _ ↦ R.erase x₀) ?_ ?_ ?_
        · intro R hR
          have hR' := (mem_filter.mp hR).2
          refine mem_filter.mpr ⟨mem_powerset.mpr fun y hy ↦ ?_, ?_⟩
          · exact mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ y⟩
          · rw [card_erase_of_mem hR'.1]; omega
        · intro R₁ hR₁ R₂ hR₂ heq
          have hx₁ := (mem_filter.mp hR₁).2.1
          have hx₂ := (mem_filter.mp hR₂).2.1
          rw [← insert_erase hx₁, ← insert_erase hx₂, heq]
        · intro I hI
          have hI' := mem_filter.mp hI
          have hxI : x₀ ∉ I := fun hx ↦ (mem_erase.mp (mem_powerset.mp hI'.1 hx)).1 rfl
          refine ⟨insert x₀ I, mem_filter.mpr ⟨mem_univ _, mem_insert_self x₀ I, ?_⟩,
            erase_insert hxI⟩
          rw [card_insert_of_notMem hxI]
          omega
      rw [hbij]
      have hpart : #(M.powerset.filter fun I ↦ #I ≤ #L - 1) =
          ∑ j ∈ range #L, #(powersetCard j M) := by
        have hunion : (M.powerset.filter fun I ↦ #I ≤ #L - 1) =
            (range #L).biUnion (fun j ↦ powersetCard j M) := by
          ext I
          simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
          exact ⟨fun ⟨hIM, hle⟩ ↦ ⟨#I, by omega, hIM, rfl⟩,
            fun ⟨j, hj, hIM, hcard⟩ ↦ ⟨hIM, by omega⟩⟩
        rw [hunion, card_biUnion]
        intro j₁ _ j₂ _ hne
        exact disjoint_left.mpr fun I h₁ h₂ ↦
          hne ((mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2)
      rw [hpart]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [card_powersetCard, hM_card]
  have hpascal_sum : ∑ j ∈ range (#L + 1), (Fintype.card α).choose j =
      (∑ j ∈ range #L, (Fintype.card α - 1).choose j) +
        ∑ j ∈ range (#L + 1), (Fintype.card α - 1).choose j := by
    obtain ⟨n', hn'⟩ : ∃ n', Fintype.card α = n' + 1 := ⟨Fintype.card α - 1, by
      have := Fintype.card_pos (α := α); omega⟩
    rw [hn', Nat.add_sub_cancel]
    induction #L with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ (n := s + 1), ih, Nat.choose_succ_succ' n' s]
      conv_rhs => rw [sum_range_succ, sum_range_succ]
      ring
  rw [hQ_card, hpascal_sum] at hdim
  omega

/-- **Corollary 2.8** (`\label{cor2.8}`, `main.tex:490-495`): if `L : Finset ℕ` is a finite set of
nonnegative integers and `𝒜` is an `L`-intersecting family of subsets of a nonempty finite ground
type `α` such that `#A ∉ L` for every `A ∈ 𝒜`, then
`#𝒜 ≤ ∑ j ∈ range (#L + 1), (Fintype.card α - 1).choose j`. -/
theorem cor2_8 {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {L : Finset ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α)))
    (hnotMem : ∀ A ∈ 𝒜, #A ∉ L) :
    #𝒜 ≤ ∑ j ∈ range (#L + 1), (Fintype.card α - 1).choose j := by
  let e' : ↥𝒜 ≃ Fin (Fintype.card ↥𝒜) := Fintype.equivFin ↥𝒜
  let A : Fin (Fintype.card ↥𝒜) → Finset α := fun i ↦ (e'.symm i).1
  have hcross : IsCrossPairIntersectingOf (L : Set ℕ) A A := by
    rw [isCrossPairIntersectingOf_iff]
    intro i j hij
    exact h𝒜 (e'.symm i).2 (e'.symm j).2 fun h ↦ hij (e'.symm.injective (Subtype.ext h))
  have h27 := (lem2_7 hcross (fun _ ↦ Subset.rfl) (fun i ↦ hnotMem _ (e'.symm i).2)).2
  simpa [Fintype.card_coe] using h27

end CrossIntersectingPolynomials

end Papers.arxiv_2403_04139
end
