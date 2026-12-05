module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPrime
public import Papers.arxiv_2408_10338.EisensteinTreePoly
public import Papers.arxiv_2408_10338.FormulaEvalDefs
public import Papers.arxiv_2408_10338.LogSpaceStream
public import Papers.arxiv_2408_10338.TreeEulerCore

import Mathlib.Data.Nat.Count
import Mathlib.Tactic.Linarith

/-!
# Definitions and Building Blocks for Euler-Tour Tree Polynomial Formulas (§3–§4)

This module defines the computable components used to serialize the Eisenstein polynomial of a
rooted labelled tree into a preorder arithmetic formula:

1. **Bounded `k`-th prime (`nthPrimeSmall`, `nthPrimeSmall_eq`)**: trial-division search up to
   `16 * (k + 2)^2 + 1`.
2. **Bit-lexicographic color rank compression (`colorAtIdx`, `natBitsLt`, `isFirstColorIdx`,
   `colorRankIdx`, `numDistinctColors`, `colorIdxOfRank`, `sortedDistinctColors`)**: canonical
   rank compression of arbitrary `ℕ` vertex colors in `Graph × List ℕ` into `< G.vertices.length`.
3. **Preorder subformula building blocks (`IsValidSubformulaAt`, `powFormula`, `leafTreeFormula`,
   `internalPrefixFormula`)** and their shifted validity / evaluation lemmas.
4. **Euler-tour formula streaming definitions (`vertexHasNextSibling`, `vertexEmitCount`,
   `subtreeFormulaSize`, `remSiblingsFormulaSize`, `emitVertexFormulaNodes`, `tourEmitAtEdge`,
   `eulerTourOffset`, `treePolyFormulaStep`, `treePolyFormula`)**.
-/

public section

namespace Papers.arxiv_2408_10338

open Cslib.Complexity Polynomial SimpleGraph Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-! ### Part 1: Bounded `k`-th Prime `nthPrimeSmall` -/

/-- Fuel-bounded prime scan helper for `nthPrimeSmall`. -/
@[expose]
def nthPrimeSmall.go (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | fuel, p, cnt =>
    match fuel with
    | 0 => p
    | fuel' + 1 =>
      if PrimeSearch.isPrime p then
        if cnt = k then p else nthPrimeSmall.go k fuel' (p + 1) (cnt + 1)
      else nthPrimeSmall.go k fuel' (p + 1) cnt

/-- Computes the `k`-th prime (`0`-indexed: `nthPrimeSmall 0 = 2`, `nthPrimeSmall 1 = 3`, …) by
scanning `p = 2, 3, …` up to the Chebyshev bound `16 * (k + 2)^2 + 1`. -/
@[expose]
def nthPrimeSmall (k : ℕ) : ℕ :=
  nthPrimeSmall.go k (16 * (k + 2) ^ 2 + 1) 2 0

/-- Zero-fuel base case of `nthPrimeSmall.go`. -/
theorem nthPrimeSmall_go_zero (k p cnt : ℕ) : nthPrimeSmall.go k 0 p cnt = p := by
  rfl

/-- Successor step of `nthPrimeSmall.go`. -/
theorem nthPrimeSmall_go_succ (k fuel p cnt : ℕ) :
    nthPrimeSmall.go k (fuel + 1) p cnt =
      if PrimeSearch.isPrime p then
        if cnt = k then p else nthPrimeSmall.go k fuel (p + 1) (cnt + 1)
      else nthPrimeSmall.go k fuel (p + 1) cnt := by
  rfl

private theorem nthPrimeSmall_go_spec (k : ℕ) :
    ∀ fuel p cnt,
      cnt = Nat.count Nat.Prime p →
      cnt ≤ k →
      Nat.nth Nat.Prime k < p + fuel →
      nthPrimeSmall.go k fuel p cnt = Nat.nth Nat.Prime k := by
  intro fuel
  induction fuel with
  | zero =>
    intro p cnt hcnt hle hlt
    exfalso
    have hp_le : p ≤ Nat.nth Nat.Prime k := by
      by_contra hgt
      have h1 : Nat.nth Nat.Prime k < p := by omega
      have h2 := Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt h1)
      simp only [Nat.count_succ, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k,
        ↓reduceIte, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at h2
      omega
    omega
  | succ fuel ih =>
    intro p cnt hcnt hle hlt
    unfold nthPrimeSmall.go
    rw [PrimeSearch.isPrime_eq]
    by_cases hp : p.Prime
    · simp only [hp, decide_true, ↓reduceIte]
      by_cases hck : cnt = k
      · simp only [hck, ↓reduceIte]
        have hcnt_eq : Nat.count Nat.Prime p = k := hcnt.symm.trans hck
        rw [← hcnt_eq, Nat.nth_count hp]
      · simp only [hck, ↓reduceIte]
        have hcnt' : cnt + 1 = Nat.count Nat.Prime (p + 1) := by
          simp only [Nat.count_succ, hp, ↓reduceIte, hcnt]
        exact ih (p + 1) (cnt + 1) hcnt' (by omega) (by omega)
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hcnt' : cnt = Nat.count Nat.Prime (p + 1) := by
        simp only [Nat.count_succ, hp, ↓reduceIte, Nat.add_zero, hcnt]
      exact ih (p + 1) cnt hcnt' hle (by omega)

/-- `nthPrimeSmall k` computes `Nat.nth Nat.Prime k` for every `k : ℕ`. -/
theorem nthPrimeSmall_eq (k : ℕ) : nthPrimeSmall k = Nat.nth Nat.Prime k := by
  unfold nthPrimeSmall
  refine nthPrimeSmall_go_spec k (16 * (k + 2) ^ 2 + 1) 2 0 ?_ (Nat.zero_le k) ?_
  · decide
  · have h := nth_prime_le_poly k; omega

/-! ### Part 2: Bit-Lexicographic Color Rank Compression -/

/-- Raw vertex color of index `i` in `(G, cs)`: `colorOf G cs G.vertices[i]` when
`i < G.vertices.length`, and `0` otherwise. -/
@[expose]
def colorAtIdx (G : Graph) (cs : List ℕ) (i : ℕ) : ℕ :=
  if i < G.vertices.length then cs.getD (graphFirstVertIdx G i) 0 else 0

theorem colorAtIdx_firstVertOf (G : Graph) (cs : List ℕ) (v : {x // x ∈ G.vertices}) :
    colorAtIdx G cs (firstVertOf G v) = colorOf G cs v.1 := by
  have hlt := firstVertOf_lt G v
  unfold colorAtIdx colorOf
  simp only [hlt, ↓reduceIte, graphFirstVertIdx_eq_idxOf G hlt, getElem_firstVertOf]

/-- Strict total order on `ℕ` induced by `bitsLexLt` on `encNat`. -/
@[expose]
def natBitsLt (a b : ℕ) : Bool :=
  bitsLexLt (encNat a) (encNat b)

theorem natBitsLt_irrefl (a : ℕ) : natBitsLt a a = false :=
  bitsLexLt_irrefl _

theorem natBitsLt_trans {a b c : ℕ} (h1 : natBitsLt a b = true) (h2 : natBitsLt b c = true) :
    natBitsLt a c = true :=
  bitsLexLt_trans h1 h2

theorem natBitsLt_total {a b : ℕ} (hne : a ≠ b) :
    natBitsLt a b = true ∨ natBitsLt b a = true :=
  bitsLexLt_total (fun h => hne (encNat.injective h))

/-- Whether index `j` is the first-occurrence vertex witnessing a new distinct color. -/
@[expose]
def isFirstColorIdx (G : Graph) (cs : List ℕ) (j : ℕ) : Bool :=
  graphIsFirstVert G j &&
    !(List.range j).any (fun k =>
      graphIsFirstVert G k && decide (colorAtIdx G cs k = colorAtIdx G cs j))

/-- Compressed rank of vertex index `i` among the distinct colors of `(G, cs)` ordered by
`natBitsLt` (always `< G.vertices.length` when `G.vertices ≠ []`). -/
@[expose]
def colorRankIdx (G : Graph) (cs : List ℕ) (i : ℕ) : ℕ :=
  (List.range G.vertices.length).countP fun j =>
    isFirstColorIdx G cs j && natBitsLt (colorAtIdx G cs j) (colorAtIdx G cs i)

/-- Total number of distinct colors appearing on declared vertices of `(G, cs)`. -/
@[expose]
def numDistinctColors (G : Graph) (cs : List ℕ) : ℕ :=
  (List.range G.vertices.length).countP (isFirstColorIdx G cs)

/-- First-occurrence vertex index whose color has compressed rank `k` (or `0` if none). -/
@[expose]
def colorIdxOfRank (G : Graph) (cs : List ℕ) (k : ℕ) : ℕ :=
  ((List.range G.vertices.length).find? fun j =>
    isFirstColorIdx G cs j && decide (colorRankIdx G cs j = k)).getD 0

/-- The distinct colors of `(G, cs)` sorted in ascending `natBitsLt` order. -/
@[expose]
def sortedDistinctColors (G : Graph) (cs : List ℕ) : List ℕ :=
  (List.range (numDistinctColors G cs)).map fun k => colorAtIdx G cs (colorIdxOfRank G cs k)

/-- Expansion of `colorIdxOfRank G cs k`. -/
theorem colorIdxOfRank_eq (G : Graph) (cs : List ℕ) (k : ℕ) :
    colorIdxOfRank G cs k =
      ((List.range G.vertices.length).find? fun j =>
        isFirstColorIdx G cs j && decide (colorRankIdx G cs j = k)).getD 0 := by
  rfl

/-- Expansion of `sortedDistinctColors G cs`. -/
theorem sortedDistinctColors_eq (G : Graph) (cs : List ℕ) :
    sortedDistinctColors G cs =
      (List.range (numDistinctColors G cs)).map fun k =>
        colorAtIdx G cs (colorIdxOfRank G cs k) := by
  rfl

private theorem isFirstColorIdx_eq_true_iff (G : Graph) (cs : List ℕ) (j : ℕ) :
    isFirstColorIdx G cs j = true ↔
      graphIsFirstVert G j = true ∧
      ∀ k < j, graphIsFirstVert G k = true → colorAtIdx G cs k ≠ colorAtIdx G cs j := by
  unfold isFirstColorIdx
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range]
  constructor
  · rintro ⟨hj, hall⟩
    exact ⟨hj, fun k hk hkf heq => hall k hk ⟨hkf, decide_eq_true heq⟩⟩
  · rintro ⟨hj, hall⟩
    exact ⟨hj, fun k hk ⟨hkf, hdec⟩ => hall k hk hkf (of_decide_eq_true hdec)⟩

/-- The finite set of distinct colors occurring on declared vertices of `(G, cs)`. -/
def colorImageFinset (G : Graph) (cs : List ℕ) : Finset ℕ :=
  (List.range G.vertices.length).toFinset.filter (fun i => graphIsFirstVert G i = true) |>.image
    (colorAtIdx G cs)

theorem mem_colorImageFinset_iff (G : Graph) (cs : List ℕ) (c : ℕ) :
    c ∈ colorImageFinset G cs ↔ ∃ v : {x // x ∈ G.vertices}, colorOf G cs v.1 = c := by
  unfold colorImageFinset
  simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_range]
  constructor
  · rintro ⟨i, ⟨_, hi⟩, rfl⟩
    refine ⟨vertOfFirstIdx G hi, ?_⟩
    rw [← colorAtIdx_firstVertOf, firstVertOf_vertOfFirstIdx G hi]
  · rintro ⟨v, rfl⟩
    exact ⟨firstVertOf G v, ⟨firstVertOf_lt G v, graphIsFirstVert_firstVertOf G v⟩,
      colorAtIdx_firstVertOf G cs v⟩

theorem colorRankIdx_eq_card_lt (G : Graph) (cs : List ℕ) (i : ℕ) :
    colorRankIdx G cs i =
      ((colorImageFinset G cs).filter fun c => natBitsLt c (colorAtIdx G cs i) = true).card := by
  unfold colorRankIdx
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range G.vertices.length).filter fun j =>
      isFirstColorIdx G cs j && natBitsLt (colorAtIdx G cs j) (colorAtIdx G cs i)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun j _ => colorAtIdx G cs j) (fun j hj => ?_)
    (fun j₁ hj₁ j₂ hj₂ heq => ?_) (fun c hc => ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true] at hj
    have hjf := (isFirstColorIdx_eq_true_iff G cs j).mp hj.2.1 |>.1
    refine Finset.mem_filter.mpr ⟨?_, hj.2.2⟩
    unfold colorImageFinset
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_range.mpr hj.1), hjf⟩, rfl⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true] at hj₁ hj₂
    obtain ⟨hf1, hmin1⟩ := (isFirstColorIdx_eq_true_iff G cs j₁).mp hj₁.2.1
    obtain ⟨hf2, hmin2⟩ := (isFirstColorIdx_eq_true_iff G cs j₂).mp hj₂.2.1
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd heq (hmin2 j₁ hlt hf1)
    · rfl
    · exact absurd heq.symm (hmin1 j₂ hgt hf2)
  · simp only [Finset.mem_filter] at hc
    obtain ⟨v, hv⟩ := (mem_colorImageFinset_iff G cs c).mp hc.1
    have hex : ∃ j < G.vertices.length, graphIsFirstVert G j = true ∧ colorAtIdx G cs j = c :=
      ⟨firstVertOf G v, firstVertOf_lt G v, graphIsFirstVert_firstVertOf G v,
        (colorAtIdx_firstVertOf G cs v).trans hv⟩
    classical
    let j₀ := Nat.find hex
    obtain ⟨hj₀_lt, hj₀_f, hj₀_c⟩ := Nat.find_spec hex
    have hj₀_fc : isFirstColorIdx G cs j₀ = true :=
      (isFirstColorIdx_eq_true_iff G cs j₀).mpr ⟨hj₀_f, fun k hk hkf hkc =>
        Nat.find_min hex hk ⟨lt_trans hk hj₀_lt, hkf, hkc.trans hj₀_c⟩⟩
    refine ⟨j₀, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr hj₀_lt, by
        simp [hj₀_fc, show colorAtIdx G cs j₀ = c from hj₀_c, hc.2]⟩), hj₀_c⟩

theorem numDistinctColors_eq_card (G : Graph) (cs : List ℕ) :
    numDistinctColors G cs = (colorImageFinset G cs).card := by
  unfold numDistinctColors
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range G.vertices.length).filter (isFirstColorIdx G cs)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun j _ => colorAtIdx G cs j) (fun j hj => ?_)
    (fun j₁ hj₁ j₂ hj₂ heq => ?_) (fun c hc => ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
    have hjf := (isFirstColorIdx_eq_true_iff G cs j).mp hj.2 |>.1
    unfold colorImageFinset
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_range.mpr hj.1), hjf⟩, rfl⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj₁ hj₂
    obtain ⟨hf1, hmin1⟩ := (isFirstColorIdx_eq_true_iff G cs j₁).mp hj₁.2
    obtain ⟨hf2, hmin2⟩ := (isFirstColorIdx_eq_true_iff G cs j₂).mp hj₂.2
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd heq (hmin2 j₁ hlt hf1)
    · rfl
    · exact absurd heq.symm (hmin1 j₂ hgt hf2)
  · obtain ⟨v, hv⟩ := (mem_colorImageFinset_iff G cs c).mp hc
    have hex : ∃ j < G.vertices.length, graphIsFirstVert G j = true ∧ colorAtIdx G cs j = c :=
      ⟨firstVertOf G v, firstVertOf_lt G v, graphIsFirstVert_firstVertOf G v,
        (colorAtIdx_firstVertOf G cs v).trans hv⟩
    classical
    let j₀ := Nat.find hex
    obtain ⟨hj₀_lt, hj₀_f, hj₀_c⟩ := Nat.find_spec hex
    have hj₀_fc : isFirstColorIdx G cs j₀ = true :=
      (isFirstColorIdx_eq_true_iff G cs j₀).mpr ⟨hj₀_f, fun k hk hkf hkc =>
        Nat.find_min hex hk ⟨lt_trans hk hj₀_lt, hkf, hkc.trans hj₀_c⟩⟩
    exact ⟨j₀, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr hj₀_lt, hj₀_fc⟩), hj₀_c⟩

theorem colorRankIdx_lt_numDistinctColors (G : Graph) (cs : List ℕ)
    (v : {x // x ∈ G.vertices}) :
    colorRankIdx G cs (firstVertOf G v) < numDistinctColors G cs := by
  rw [colorRankIdx_eq_card_lt, numDistinctColors_eq_card]
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩)
  have hmem : colorAtIdx G cs (firstVertOf G v) ∈ colorImageFinset G cs :=
    (mem_colorImageFinset_iff G cs _).mpr ⟨v, (colorAtIdx_firstVertOf G cs v).symm⟩
  rw [← heq, Finset.mem_filter] at hmem
  have := natBitsLt_irrefl (colorAtIdx G cs (firstVertOf G v))
  simp [this] at hmem

theorem colorRankIdx_le_length (G : Graph) (cs : List ℕ) (i : ℕ) :
    colorRankIdx G cs i ≤ G.vertices.length := by
  unfold colorRankIdx
  exact (List.countP_le_length).trans (by simp)

private theorem card_filter_natBitsLt_bij (S : Finset ℕ) :
    (∀ a ∈ S, ∀ b ∈ S,
      (S.filter fun d => natBitsLt d a = true).card =
        (S.filter fun d => natBitsLt d b = true).card → a = b) ∧
    (∀ k < S.card, ∃ c ∈ S, (S.filter fun d => natBitsLt d c = true).card = k) := by
  have hinj : ∀ a ∈ S, ∀ b ∈ S,
      (S.filter fun d => natBitsLt d a = true).card =
        (S.filter fun d => natBitsLt d b = true).card → a = b := by
    intro a ha b hb heq
    by_contra hne
    rcases natBitsLt_total hne with hab | hba
    · have hsub : S.filter (fun d => natBitsLt d a = true) ⊂
          S.filter (fun d => natBitsLt d b = true) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter] at hd ⊢
          exact ⟨hd.1, natBitsLt_trans hd.2 hab⟩
        · have : a ∈ S.filter (fun d => natBitsLt d b = true) := Finset.mem_filter.mpr ⟨ha, hab⟩
          rw [← h, Finset.mem_filter] at this
          exact absurd this.2 (by rw [natBitsLt_irrefl]; decide)
      have := Finset.card_lt_card hsub; omega
    · have hsub : S.filter (fun d => natBitsLt d b = true) ⊂
          S.filter (fun d => natBitsLt d a = true) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter] at hd ⊢
          exact ⟨hd.1, natBitsLt_trans hd.2 hba⟩
        · have : b ∈ S.filter (fun d => natBitsLt d a = true) := Finset.mem_filter.mpr ⟨hb, hba⟩
          rw [← h, Finset.mem_filter] at this
          exact absurd this.2 (by rw [natBitsLt_irrefl]; decide)
      have := Finset.card_lt_card hsub; omega
  refine ⟨hinj, fun k hk => ?_⟩
  let f : ℕ → ℕ := fun c => (S.filter fun d => natBitsLt d c = true).card
  have hsub_range : S.image f ⊆ Finset.range S.card := by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_range.mpr (Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩))
    have : c ∈ S.filter (fun d => natBitsLt d c = true) := h.symm ▸ hc
    rw [Finset.mem_filter] at this
    exact absurd this.2 (by rw [natBitsLt_irrefl]; decide)
  have hcard_eq : (S.image f).card = (Finset.range S.card).card := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), Finset.card_range]
  have himg_eq : S.image f = Finset.range S.card :=
    Finset.eq_of_subset_of_card_le hsub_range (by omega)
  have hk_in : k ∈ S.image f := himg_eq ▸ Finset.mem_range.mpr hk
  exact Finset.mem_image.mp hk_in

/-- Looking up rank `k` in `sortedDistinctColors G cs` recovers the exact color of any vertex with
rank `k`. -/
theorem sortedDistinctColors_getElem_colorRank (G : Graph) (cs : List ℕ)
    (v : {x // x ∈ G.vertices}) :
    (sortedDistinctColors G cs)[colorRankIdx G cs (firstVertOf G v)]'(by
      simp [sortedDistinctColors, colorRankIdx_lt_numDistinctColors G cs v]) =
      colorOf G cs v.1 := by
  set k := colorRankIdx G cs (firstVertOf G v)
  have hk : k < numDistinctColors G cs := colorRankIdx_lt_numDistinctColors G cs v
  simp only [sortedDistinctColors, List.getElem_map, List.getElem_range]
  have hex : ∃ j < G.vertices.length, graphIsFirstVert G j = true ∧
      colorAtIdx G cs j = colorOf G cs v.1 :=
    ⟨firstVertOf G v, firstVertOf_lt G v, graphIsFirstVert_firstVertOf G v,
      colorAtIdx_firstVertOf G cs v⟩
  classical
  let j₀ := Nat.find hex
  obtain ⟨hj₀_lt, hj₀_f, hj₀_c⟩ := Nat.find_spec hex
  have hj₀_fc : isFirstColorIdx G cs j₀ = true :=
    (isFirstColorIdx_eq_true_iff G cs j₀).mpr ⟨hj₀_f, fun m hm hmf hmc =>
      Nat.find_min hex hm ⟨lt_trans hm hj₀_lt, hmf, hmc.trans hj₀_c⟩⟩
  have hj₀_rk : colorRankIdx G cs j₀ = k := by
    rw [colorRankIdx_eq_card_lt, show k = colorRankIdx G cs (firstVertOf G v) from rfl,
      colorRankIdx_eq_card_lt, show colorAtIdx G cs j₀ = colorOf G cs v.1 from hj₀_c,
      colorAtIdx_firstVertOf]
  have hpred : ∀ j < G.vertices.length,
      (isFirstColorIdx G cs j && decide (colorRankIdx G cs j = k)) = true ↔ j = j₀ := by
    intro j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hfc, hrk⟩
      obtain ⟨hjf, hjmin⟩ := (isFirstColorIdx_eq_true_iff G cs j).mp hfc
      have hc_eq : colorAtIdx G cs j = colorAtIdx G cs j₀ := by
        apply (card_filter_natBitsLt_bij (colorImageFinset G cs)).1
        · unfold colorImageFinset
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_range.mpr hj), hjf⟩, rfl⟩
        · unfold colorImageFinset
          exact Finset.mem_image.mpr ⟨j₀, Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_range.mpr hj₀_lt), hj₀_f⟩, rfl⟩
        · rw [← colorRankIdx_eq_card_lt, ← colorRankIdx_eq_card_lt, hrk, hj₀_rk]
      rcases lt_trichotomy j j₀ with hlt | rfl | hgt
      · exact absurd hc_eq ((isFirstColorIdx_eq_true_iff G cs j₀).mp hj₀_fc |>.2 j hlt hjf)
      · rfl
      · exact absurd hc_eq.symm (hjmin j₀ hgt hj₀_f)
    · rintro rfl; exact ⟨hj₀_fc, hj₀_rk⟩
  have hfind : ((List.range G.vertices.length).find? fun j =>
      isFirstColorIdx G cs j && decide (colorRankIdx G cs j = k)) = some j₀ := by
    refine List.find?_eq_some_iff_getElem.mpr ⟨(hpred j₀ hj₀_lt).mpr rfl, j₀,
      by simp only [List.length_range]; exact hj₀_lt, by simp, fun m hm => ?_⟩
    simp only [List.getElem_range]
    cases hval : (isFirstColorIdx G cs m && decide (colorRankIdx G cs m = k)) with
    | false => rfl
    | true =>
      have := (hpred m (lt_trans hm hj₀_lt)).mp hval
      omega
  rw [colorIdxOfRank, hfind, Option.getD_some, hj₀_c]

/-- Two colored graphs with identical `sortedDistinctColors` agree on raw colors at two vertices iff
they agree on compressed color ranks. -/
theorem colorOf_eq_iff_rank_eq_of_sortedDistinctColors_eq {G₁ G₂ : Graph} {cs₁ cs₂ : List ℕ}
    (hpal : sortedDistinctColors G₁ cs₁ = sortedDistinctColors G₂ cs₂)
    (v₁ : {x // x ∈ G₁.vertices}) (v₂ : {x // x ∈ G₂.vertices}) :
    colorOf G₁ cs₁ v₁.1 = colorOf G₂ cs₂ v₂.1 ↔
      colorRankIdx G₁ cs₁ (firstVertOf G₁ v₁) = colorRankIdx G₂ cs₂ (firstVertOf G₂ v₂) := by
  have hset : colorImageFinset G₁ cs₁ = colorImageFinset G₂ cs₂ := by
    ext c
    have hmem : ∀ (G : Graph) (cs : List ℕ),
        c ∈ colorImageFinset G cs ↔ c ∈ sortedDistinctColors G cs := fun G cs => by
      constructor
      · intro hc
        obtain ⟨v, rfl⟩ := (mem_colorImageFinset_iff G cs c).mp hc
        rw [← sortedDistinctColors_getElem_colorRank G cs v]
        exact List.getElem_mem _
      · intro hc
        simp only [sortedDistinctColors, List.mem_map, List.mem_range] at hc
        obtain ⟨k, hk, rfl⟩ := hc
        rw [numDistinctColors_eq_card] at hk
        obtain ⟨c₀, hc₀, hc₀rk⟩ := (card_filter_natBitsLt_bij (colorImageFinset G cs)).2 k hk
        obtain ⟨v, hv⟩ := (mem_colorImageFinset_iff G cs c₀).mp hc₀
        have hrk : colorRankIdx G cs (firstVertOf G v) = k := by
          rw [colorRankIdx_eq_card_lt, colorAtIdx_firstVertOf, hv, hc₀rk]
        have hget := sortedDistinctColors_getElem_colorRank G cs v
        simp only [sortedDistinctColors, List.getElem_map, List.getElem_range] at hget
        rw [hrk] at hget
        rw [hget, hv]; exact hc₀
    rw [hmem G₁ cs₁, hmem G₂ cs₂, hpal]
  constructor
  · intro hcol
    rw [colorRankIdx_eq_card_lt, colorRankIdx_eq_card_lt, colorAtIdx_firstVertOf,
      colorAtIdx_firstVertOf, hset, hcol]
  · intro hrk
    have h1 := sortedDistinctColors_getElem_colorRank G₁ cs₁ v₁
    have h2 := sortedDistinctColors_getElem_colorRank G₂ cs₂ v₂
    rw [← h1, ← h2]
    grind

/-- Any color-preserving bijection preserves `sortedDistinctColors`. -/
theorem sortedDistinctColors_eq_of_color_preserving_equiv {G₁ G₂ : Graph} {cs₁ cs₂ : List ℕ}
    (e : {x // x ∈ G₁.vertices} ≃ {x // x ∈ G₂.vertices})
    (hcol : ∀ v, colorOf G₂ cs₂ (e v).1 = colorOf G₁ cs₁ v.1) :
    sortedDistinctColors G₁ cs₁ = sortedDistinctColors G₂ cs₂ := by
  have hset : colorImageFinset G₁ cs₁ = colorImageFinset G₂ cs₂ := by
    ext c
    rw [mem_colorImageFinset_iff, mem_colorImageFinset_iff]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨e v, hcol v⟩
    · rintro ⟨w, rfl⟩; exact ⟨e.symm w, by rw [← hcol (e.symm w), e.apply_symm_apply]⟩
  have hlen : numDistinctColors G₁ cs₁ = numDistinctColors G₂ cs₂ := by
    rw [numDistinctColors_eq_card, numDistinctColors_eq_card, hset]
  refine List.ext_getElem (by simp [sortedDistinctColors, hlen]) fun k hk1 hk2 => ?_
  simp only [sortedDistinctColors, List.length_map, List.length_range] at hk1
  rw [numDistinctColors_eq_card] at hk1
  obtain ⟨c, hc, hcrk⟩ := (card_filter_natBitsLt_bij (colorImageFinset G₁ cs₁)).2 k hk1
  obtain ⟨v, hv⟩ := (mem_colorImageFinset_iff G₁ cs₁ c).mp hc
  have hrk1 : colorRankIdx G₁ cs₁ (firstVertOf G₁ v) = k := by
    rw [colorRankIdx_eq_card_lt, colorAtIdx_firstVertOf, hv, hcrk]
  have hrk2 : colorRankIdx G₂ cs₂ (firstVertOf G₂ (e v)) = k := by
    rw [colorRankIdx_eq_card_lt, colorAtIdx_firstVertOf, hcol v, ← hset, hv, hcrk]
  have h1 := sortedDistinctColors_getElem_colorRank G₁ cs₁ v
  have h2 := sortedDistinctColors_getElem_colorRank G₂ cs₂ (e v)
  have h1' : (sortedDistinctColors G₁ cs₁)[k]'(by
      simp [sortedDistinctColors, numDistinctColors_eq_card, hk1]) = colorOf G₁ cs₁ v.1 := by
    convert h1 using 2; exact hrk1.symm
  have h2' : (sortedDistinctColors G₂ cs₂)[k]'(by
      simp [sortedDistinctColors, numDistinctColors_eq_card, ← hset, hk1]) =
      colorOf G₂ cs₂ (e v).1 := by
    convert h2 using 2; exact hrk2.symm
  rw [h1', h2', hcol v]

/-! ### Part 3: Preorder Formula Building Blocks and Shifted Validity -/

/-- Preorder validity of a subformula `L` placed at offset `off` inside a larger formula. -/
@[expose]
def IsValidSubformulaAt (off : ℕ) (L : List FormulaNode) : Prop :=
  0 < L.length ∧
  (∀ h : 0 < L.length, L[0].subSize = L.length) ∧
  ∀ i (hi : i < L.length),
    L[i].op ≤ 4 ∧
    ((L[i].op = 0 ∨ L[i].op = 4) → L[i].subSize = 1) ∧
    ((L[i].op = 1 ∨ L[i].op = 2 ∨ L[i].op = 3) →
      off + i + 1 < L[i].rightChild ∧
      L[i].rightChild < off + i + L[i].subSize ∧
      i + L[i].subSize ≤ L.length ∧
      (∀ hl : i + 1 < L.length, L[i + 1].subSize = L[i].rightChild - (off + i + 1)) ∧
      (∀ hr : L[i].rightChild - off < L.length,
        L[L[i].rightChild - off].subSize = off + i + L[i].subSize - L[i].rightChild))

theorem isValidPreorderFormula_of_subformulaAt_zero {L : List FormulaNode}
    (h : IsValidSubformulaAt 0 L) : IsValidPreorderFormula L := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨hop, hleaf, hint⟩ := h.2.2 i hi
  refine ⟨hop, hleaf, fun hi' => ?_⟩
  obtain ⟨h1, h2, h3, hl, hr⟩ := hint hi'
  exact ⟨by omega, by omega, h3, fun hl' => by simpa using hl hl',
    fun hr' => by simpa using hr (by simpa using hr')⟩

/-- Single constant leaf node `const v`. -/
@[expose]
def constNode (v : ℕ) : FormulaNode := ⟨0, 1, 0, v⟩

/-- Right-leaning preorder formula for `a ^ s` (`s ≥ 1`), of length `2 * s - 1`, placed at `off`. -/
@[expose]
def powFormula (a : ℕ) : ℕ → ℕ → List FormulaNode
  | 0, _ => [constNode 1]
  | 1, _ => [constNode a]
  | s + 2, off =>
    ⟨3, 2 * (s + 2) - 1, off + 2, 0⟩ :: constNode a :: powFormula a (s + 1) (off + 2)

/-- Expansion of `constNode v`. -/
theorem constNode_eq (v : ℕ) : constNode v = ⟨0, 1, 0, v⟩ := by
  rfl

/-- Base case `s = 0` of `powFormula`. -/
theorem powFormula_zero (a off : ℕ) : powFormula a 0 off = [constNode 1] := by
  rfl

/-- Base case `s = 1` of `powFormula`. -/
theorem powFormula_one (a off : ℕ) : powFormula a 1 off = [constNode a] := by
  rfl

/-- Recursive step `s + 2` of `powFormula`. -/
theorem powFormula_add_two (a s off : ℕ) :
    powFormula a (s + 2) off =
      ⟨3, 2 * (s + 2) - 1, off + 2, 0⟩ :: constNode a :: powFormula a (s + 1) (off + 2) := by
  rfl

theorem length_powFormula (a s off : ℕ) (hs : 1 ≤ s) :
    (powFormula a s off).length = 2 * s - 1 := by
  induction s generalizing off with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero => simp [powFormula]
    | succ s =>
      simp only [powFormula, List.length_cons, ih (off + 2) (by omega)]
      omega

theorem isValidSubformulaAt_powFormula (a s off : ℕ) (hs : 1 ≤ s) :
    IsValidSubformulaAt off (powFormula a s off) := by
  induction s generalizing off with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero =>
      refine ⟨by simp [powFormula], fun _ => by simp [powFormula, constNode], fun i hi => ?_⟩
      have hi0 : i = 0 := by simp [powFormula] at hi; omega
      subst hi0
      simp [powFormula, constNode]
    | succ s =>
      have hih := ih (off + 2) (by omega)
      have hlen_sub : (powFormula a (s + 1) (off + 2)).length = 2 * (s + 1) - 1 :=
        length_powFormula a (s + 1) (off + 2) (by omega)
      have hlen : (powFormula a (s + 2) off).length = 2 * (s + 2) - 1 :=
        length_powFormula a (s + 2) off (by omega)
      change IsValidSubformulaAt off (powFormula a (s + 2) off)
      refine ⟨by omega, fun _ => by
          rw [hlen]; simp only [powFormula, List.getElem_cons_zero],
        fun i hi => ?_⟩
      rcases i with _ | _ | j
      · simp only [powFormula, List.getElem_cons_zero]
        refine ⟨by omega, by omega, fun _ => ⟨by omega, by omega, by simp [hlen_sub]; omega,
          fun _ => by simp [constNode], fun _ => ?_⟩⟩
        have hidx : off + 2 - off = 2 := by omega
        simp only [hidx, List.getElem_cons_succ]
        have h0 := hih.2.1 hih.1
        omega
      · simp [powFormula, constNode]
      · have hj : j < (powFormula a (s + 1) (off + 2)).length := by
          simp only [powFormula, List.length_cons] at hi; omega
        obtain ⟨hop, hleaf, hint⟩ := hih.2.2 j hj
        simp only [powFormula, List.getElem_cons_succ]
        refine ⟨hop, hleaf, fun hint' => ?_⟩
        obtain ⟨h1, h2, h3, hl, hr⟩ := hint hint'
        refine ⟨by omega, by omega, by simp only [List.length_cons]; omega, fun hl' => ?_,
          fun hr' => ?_⟩
        · have hj1 : j + 1 < (powFormula a (s + 1) (off + 2)).length := by
            simp only [List.length_cons] at hl'; omega
          have := hl hj1
          omega
        · have hsub_eq : (powFormula a (s + 1) (off + 2))[j].rightChild - off =
              ((powFormula a (s + 1) (off + 2))[j].rightChild - (off + 2)) + 2 := by omega
          have hr'' : (powFormula a (s + 1) (off + 2))[j].rightChild - (off + 2) <
              (powFormula a (s + 1) (off + 2)).length := by
            simp only [List.length_cons] at hr'; omega
          have := hr hr''
          simp only [hsub_eq, List.getElem_cons_succ]
          omega

/-- Combining two valid adjacent subformulas `L` (at `off + 1`) and `R` (at `off + 1 + L.length`)
under a binary operator `op ∈ {1, 2, 3}` at `off`. -/
theorem isValidSubformulaAt_binOp {op off : ℕ} (hop : op = 1 ∨ op = 2 ∨ op = 3)
    {L R : List FormulaNode}
    (hL : IsValidSubformulaAt (off + 1) L)
    (hR : IsValidSubformulaAt (off + 1 + L.length) R) :
    IsValidSubformulaAt off
      (⟨op, 1 + L.length + R.length, off + 1 + L.length, 0⟩ :: (L ++ R)) := by
  have hlen : (⟨op, 1 + L.length + R.length, off + 1 + L.length, 0⟩ :: (L ++ R)).length =
      1 + L.length + R.length := by simp; omega
  refine ⟨by omega, fun _ => by simp [hlen], fun i hi => ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero]
    refine ⟨by omega, by omega, fun _ => ⟨by have := hL.1; omega, by have := hR.1; omega,
      by omega, fun _ => ?_, fun _ => ?_⟩⟩
    · simp only [List.getElem_cons_succ, List.getElem_append_left hL.1, hL.2.1 hL.1]
      omega
    · have hidx : off + 1 + L.length - off = L.length + 1 := by omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_append_right le_rfl, Nat.sub_self,
        hR.2.1 hR.1]
      omega
  | succ i =>
    simp only [List.getElem_cons_succ]
    by_cases hlt : i < L.length
    · simp only [List.getElem_append_left hlt]
      obtain ⟨hopi, hleafi, hinti⟩ := hL.2.2 i hlt
      refine ⟨hopi, hleafi, fun hint' => ?_⟩
      obtain ⟨h1, h2, h3, hl, hr⟩ := hinti hint'
      refine ⟨by omega, by omega, by simp; omega, fun hl' => ?_, fun hr' => ?_⟩
      · have hi1 : i + 1 < L.length := by omega
        simp only [List.getElem_append_left hi1]
        have := hl hi1; omega
      · have hidx : L[i].rightChild - off = (L[i].rightChild - (off + 1)) + 1 := by omega
        have hrL : L[i].rightChild - (off + 1) < L.length := by omega
        simp only [hidx, List.getElem_cons_succ, List.getElem_append_left hrL]
        have := hr hrL; omega
    · have hj : i - L.length < R.length := by simp at hi; omega
      simp only [List.getElem_append_right (show L.length ≤ i by omega)]
      obtain ⟨hopj, hleafj, hintj⟩ := hR.2.2 (i - L.length) hj
      refine ⟨hopj, hleafj, fun hint' => ?_⟩
      obtain ⟨h1, h2, h3, hl, hr⟩ := hintj hint'
      refine ⟨by omega, by omega, by simp; omega, fun hl' => ?_, fun hr' => ?_⟩
      · have hj1 : i - L.length + 1 < R.length := by omega
        have hle' : L.length ≤ i + 1 := by omega
        simp only [List.getElem_append_right hle']
        have hsub : i + 1 - L.length = i - L.length + 1 := by omega
        have := hl hj1
        simp only [hsub]; omega
      · have hidx : R[i - L.length].rightChild - off =
            (R[i - L.length].rightChild - (off + 1 + L.length) + L.length) + 1 := by omega
        have hrR : R[i - L.length].rightChild - (off + 1 + L.length) < R.length := by omega
        simp only [hidx, List.getElem_cons_succ,
          List.getElem_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
        have := hr hrR; omega

theorem evalSeg_constNode {R : Type*} [CommRing R] {F : List FormulaNode} {u v : ℕ}
    (hu : u < F.length) (hget : F[u] = constNode v) :
    evalSeg (R := R) F u none 0 = (v : R) := by
  rw [evalSeg_unfold]
  simp [hu, hget, constNode]

theorem evalSeg_powFormula {R : Type*} [CommRing R] {F : List FormulaNode} {a s u : ℕ}
    (hs : 1 ≤ s) (hfit : u + (powFormula a s u).length ≤ F.length)
    (hslice : ∀ k (hk : k < (powFormula a s u).length),
      F[u + k]'(by omega) = (powFormula a s u)[k]) :
    evalSeg (R := R) F u none 0 = (a : R) ^ s := by
  induction s generalizing u with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero =>
      have hu : u < F.length := by simp [powFormula] at hfit; omega
      have h0 : F[u] = constNode a := by
        simpa [powFormula] using hslice 0 (by simp [powFormula])
      rw [evalSeg_constNode hu h0, pow_one]
    | succ s =>
      have hlen2 : (powFormula a (s + 1 + 1) u).length = 2 * (s + 2) - 1 :=
        length_powFormula a (s + 2) u (by omega)
      have hu : u < F.length := by omega
      have h0 : F[u] = ⟨3, 2 * (s + 2) - 1, u + 2, 0⟩ := by
        simpa [powFormula] using hslice 0 (by simp [powFormula])
      have h1 : F[u + 1]'(by omega) = constNode a := by
        simpa [powFormula] using hslice 1 (by simp [powFormula])
      rw [evalSeg_unfold]
      simp only [reduceCtorEq, ↓reduceIte, hu, ↓reduceDIte, h0, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 4 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
      have hlt : u + 1 < u + 2 ∧ u + 2 < F.length := by omega
      simp only [hlt, and_self, ↓reduceIte]
      rw [evalSeg_constNode (by omega) h1]
      have hrec := ih (u := u + 2) (by omega)
        (by simp [powFormula] at hfit; omega)
        (fun k hk => by
          have hk' : k + 2 < (powFormula a (s + 2) u).length := by simp [powFormula]; omega
          have hs' := hslice (k + 2) hk'
          simpa [powFormula, Nat.add_assoc, Nat.add_comm 2 k] using hs')
      rw [hrec]; ring

/-- Leaf formula `a + p` of size `3` at offset `off`. -/
@[expose]
def leafTreeFormula (a p off : ℕ) : List FormulaNode :=
  [⟨1, 3, off + 2, 0⟩, constNode a, constNode p]

/-- Expansion of `leafTreeFormula a p off`. -/
theorem leafTreeFormula_eq (a p off : ℕ) :
    leafTreeFormula a p off = [⟨1, 3, off + 2, 0⟩, constNode a, constNode p] := by
  rfl

theorem isValidSubformulaAt_leafTreeFormula (a p off : ℕ) :
    IsValidSubformulaAt off (leafTreeFormula a p off) := by
  have h1 : IsValidSubformulaAt (off + 1) [constNode a] :=
    ⟨by simp, fun _ => rfl, fun i hi => by
      obtain rfl : i = 0 := by simp at hi; omega
      simp [constNode]⟩
  have h2 : IsValidSubformulaAt (off + 1 + 1) [constNode p] :=
    ⟨by simp, fun _ => rfl, fun i hi => by
      obtain rfl : i = 0 := by simp at hi; omega
      simp [constNode]⟩
  simpa [leafTreeFormula] using isValidSubformulaAt_binOp (op := 1) (Or.inl rfl) h1 h2

/-- Prefix nodes emitted for an internal vertex `v` of subtree size `s ≥ 2`, total subtree
formula size `totalSize`, prime label `p`, evaluation point `a`, at offset `off`:
`(a^s + p) + (p * a) * [...]` (length `2 * s + 6`). -/
@[expose]
def internalPrefixFormula (a p s totalSize off : ℕ) : List FormulaNode :=
  ⟨1, totalSize, off + 2 * s + 2, 0⟩ ::
    ⟨1, 2 * s + 1, off + 2 * s + 1, 0⟩ ::
      powFormula a s (off + 2) ++
    [constNode p,
     ⟨3, totalSize - (2 * s + 2), off + 2 * s + 6, 0⟩,
     ⟨3, 3, off + 2 * s + 5, 0⟩,
     constNode p,
     constNode a]

theorem length_internalPrefixFormula (a p s totalSize off : ℕ) (hs : 2 ≤ s) :
    (internalPrefixFormula a p s totalSize off).length = 2 * s + 6 := by
  simp only [internalPrefixFormula, List.length_cons, List.length_append, List.length_nil,
    length_powFormula a s (off + 2) (by omega)]
  omega

theorem isValidSubformulaAt_internalPrefix_append {a p s off : ℕ} (hs : 2 ≤ s)
    {P : List FormulaNode} (hP : IsValidSubformulaAt (off + 2 * s + 6) P) :
    IsValidSubformulaAt off
      (internalPrefixFormula a p s (2 * s + 6 + P.length) off ++ P) := by
  have hpow := isValidSubformulaAt_powFormula a s (off + 2) (by omega)
  have hpow_len : (powFormula a s (off + 2)).length = 2 * s - 1 :=
    length_powFormula a s (off + 2) (by omega)
  have hp_node :
      IsValidSubformulaAt (off + 1 + 1 + (powFormula a s (off + 2)).length) [constNode p] :=
    ⟨by simp, fun _ => rfl, fun i hi => by
      obtain rfl : i = 0 := by simp at hi; omega
      simp [constNode]⟩
  have hLeft : IsValidSubformulaAt (off + 1)
      (⟨1, 2 * s + 1, off + 2 * s + 1, 0⟩ :: (powFormula a s (off + 2) ++ [constNode p])) := by
    have h := isValidSubformulaAt_binOp (op := 1) (off := off + 1) (Or.inl rfl) hpow hp_node
    have hsz : 1 + (powFormula a s (off + 2)).length + [constNode p].length = 2 * s + 1 := by
      simp [hpow_len]; omega
    have hrc : off + 1 + 1 + (powFormula a s (off + 2)).length = off + 2 * s + 1 := by omega
    rwa [hsz, hrc] at h
  have hLeft_len :
      (⟨1, 2 * s + 1, off + 2 * s + 1, 0⟩ :: (powFormula a s (off + 2) ++ [constNode p])).length =
      2 * s + 1 := by simp [hpow_len]; omega
  have hpa : IsValidSubformulaAt (off + 2 * s + 3)
      [⟨3, 3, off + 2 * s + 5, 0⟩, constNode p, constNode a] := by
    have h1 : IsValidSubformulaAt (off + 2 * s + 4) [constNode p] :=
      ⟨by simp, fun _ => rfl, fun i hi => by
        obtain rfl : i = 0 := by simp at hi; omega
        simp [constNode]⟩
    have h2 : IsValidSubformulaAt (off + 2 * s + 4 + 1) [constNode a] :=
      ⟨by simp, fun _ => rfl, fun i hi => by
        obtain rfl : i = 0 := by simp at hi; omega
        simp [constNode]⟩
    simpa [Nat.add_assoc] using
      isValidSubformulaAt_binOp (op := 3) (off := off + 2 * s + 3) (Or.inr (Or.inr rfl)) h1 h2
  have hRight : IsValidSubformulaAt (off + 1 + (2 * s + 1))
      (⟨3, 4 + P.length, off + 2 * s + 6, 0⟩ ::
        ([⟨3, 3, off + 2 * s + 5, 0⟩, constNode p, constNode a] ++ P)) := by
    have h := isValidSubformulaAt_binOp (op := 3) (off := off + 2 * s + 2) (Or.inr (Or.inr rfl))
      (by convert hpa using 1) (by convert hP using 1)
    convert h using 1
    omega
  have hAll := isValidSubformulaAt_binOp (op := 1) (off := off) (Or.inl rfl) hLeft
    (by convert hRight using 1; rw [hLeft_len])
  have hEq : (⟨1, 1 + (2 * s + 1) + (1 + 3 + P.length), off + 1 + (2 * s + 1), 0⟩ ::
      ((⟨1, 2 * s + 1, off + 2 * s + 1, 0⟩ :: (powFormula a s (off + 2) ++ [constNode p])) ++
       (⟨3, 4 + P.length, off + 2 * s + 6, 0⟩ ::
         ([⟨3, 3, off + 2 * s + 5, 0⟩, constNode p, constNode a] ++ P)))) =
      internalPrefixFormula a p s (2 * s + 6 + P.length) off ++ P := by
    simp only [internalPrefixFormula, List.cons_append, List.append_assoc]
    congr 1
    · congr 1 <;> omega
    · congr 1; congr 1; congr 1
      have : 2 * s + 6 + P.length - (2 * s + 2) = 4 + P.length := by omega
      simp [this]
  have hAll' : IsValidSubformulaAt off
      (⟨1, 1 + (2 * s + 1) + (1 + 3 + P.length), off + 1 + (2 * s + 1), 0⟩ ::
      ((⟨1, 2 * s + 1, off + 2 * s + 1, 0⟩ :: (powFormula a s (off + 2) ++ [constNode p])) ++
       (⟨3, 4 + P.length, off + 2 * s + 6, 0⟩ ::
         ([⟨3, 3, off + 2 * s + 5, 0⟩, constNode p, constNode a] ++ P)))) := by
    convert hAll using 2
    simp [hLeft_len]; omega
  rwa [hEq] at hAll'

theorem evalSeg_internalPrefix_append {R : Type*} [CommRing R] {F P : List FormulaNode}
    {a p s totalSize off : ℕ} (hs : 2 ≤ s) (hPpos : 0 < P.length)
    (hfit : off + (internalPrefixFormula a p s totalSize off ++ P).length ≤ F.length)
    (hslice : ∀ k (hk : k < (internalPrefixFormula a p s totalSize off ++ P).length),
      F[off + k]'(by omega) = (internalPrefixFormula a p s totalSize off ++ P)[k]) :
    evalSeg (R := R) F off none 0 =
      (a : R) ^ s + (p : R) * (a : R) * evalSeg (R := R) F (off + 2 * s + 6) none 0 + (p : R) := by
  have hplen := length_internalPrefixFormula a p s totalSize off hs
  have hpowlen := length_powFormula a s (off + 2) (by omega)
  have htot : off + (2 * s + 6 + P.length) ≤ F.length := by
    simp only [List.length_append, hplen] at hfit; omega
  have hget_pref : ∀ k (hk : k < 2 * s + 6),
      F[off + k]'(by omega) = (internalPrefixFormula a p s totalSize off)[k]'(by omega) := by
    intro k hk
    have h1 := hslice k (by simp [hplen]; omega)
    rwa [List.getElem_append_left (by omega)] at h1
  have h0 : F[off]'(by omega) = ⟨1, totalSize, off + 2 * s + 2, 0⟩ := by
    simpa [internalPrefixFormula] using hget_pref 0 (by omega)
  have h1 : F[off + 1]'(by omega) = ⟨1, 2 * s + 1, off + 2 * s + 1, 0⟩ := by
    simpa [internalPrefixFormula] using hget_pref 1 (by omega)
  have hpow_slice : ∀ k (hk : k < (powFormula a s (off + 2)).length),
      F[off + 2 + k]'(by omega) = (powFormula a s (off + 2))[k] := by
    intro k hk
    have h := hget_pref (k + 2) (by omega)
    simp only [show off + (k + 2) = off + 2 + k by omega] at h
    rw [h]
    simp only [internalPrefixFormula, List.cons_append, List.getElem_cons_succ,
      List.getElem_append_left hk]
  let tail : List FormulaNode :=
    [constNode p, ⟨3, totalSize - (2 * s + 2), off + 2 * s + 6, 0⟩,
     ⟨3, 3, off + 2 * s + 5, 0⟩, constNode p, constNode a]
  have htail_idx : ∀ j (hj : j < 5),
      F[off + (2 * s + 1 + j)]'(by omega) = tail[j]'(by simpa [tail] using hj) := by
    intro j hj
    have h := hget_pref (2 * s + 1 + j) (by omega)
    rw [h]
    have hge : (powFormula a s (off + 2)).length ≤ 2 * s - 1 + j := by omega
    have hidx : 2 * s + 1 + j = (2 * s - 1 + j) + 2 := by omega
    change (⟨1, totalSize, off + 2 * s + 2, 0⟩ :: ⟨1, 2 * s + 1, off + 2 * s + 1, 0⟩ ::
        (powFormula a s (off + 2) ++ tail))[2 * s + 1 + j]'(by simp [hpowlen, tail]; omega) =
      tail[j]'(by simpa [tail] using hj)
    simp only [hidx, List.getElem_cons_succ, List.getElem_append_right hge]
    congr 1; omega
  have hp1 : F[off + 2 * s + 1]'(by omega) = constNode p := by
    simpa [tail, Nat.add_assoc] using htail_idx 0 (by omega)
  have hr0 : F[off + 2 * s + 2]'(by omega) = ⟨3, totalSize - (2 * s + 2), off + 2 * s + 6, 0⟩ := by
    simpa [tail, Nat.add_assoc] using htail_idx 1 (by omega)
  have hr1 : F[off + 2 * s + 3]'(by omega) = ⟨3, 3, off + 2 * s + 5, 0⟩ := by
    simpa [tail, Nat.add_assoc] using htail_idx 2 (by omega)
  have hr2 : F[off + 2 * s + 4]'(by omega) = constNode p := by
    simpa [tail, Nat.add_assoc] using htail_idx 3 (by omega)
  have hr3 : F[off + 2 * s + 5]'(by omega) = constNode a := by
    simpa [tail, Nat.add_assoc] using htail_idx 4 (by omega)
  -- Unfold root `+`
  rw [evalSeg_unfold]
  simp only [reduceCtorEq, ↓reduceIte, show off < F.length by omega, ↓reduceDIte, h0,
    show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 4 by omega,
    show off + 1 < off + 2 * s + 2 ∧ off + 2 * s + 2 < F.length by omega, and_self]
  -- Unfold left child `+` (`a^s + p`)
  have hevL : evalSeg (R := R) F (off + 1) none 0 = (a : R) ^ s + (p : R) := by
    rw [evalSeg_unfold]
    simp only [reduceCtorEq, ↓reduceIte, show off + 1 < F.length by omega, ↓reduceDIte, h1,
      show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 4 by omega,
      show off + 1 + 1 < off + 2 * s + 1 ∧ off + 2 * s + 1 < F.length by omega, and_self]
    rw [evalSeg_powFormula (by omega) (by omega) hpow_slice, evalSeg_constNode (by omega) hp1]
  -- Unfold right child `*` (`(p * a) * P`)
  have hevR : evalSeg (R := R) F (off + 2 * s + 2) none 0 =
      ((p : R) * (a : R)) * evalSeg (R := R) F (off + 2 * s + 6) none 0 := by
    rw [evalSeg_unfold]
    simp only [reduceCtorEq, ↓reduceIte, show off + 2 * s + 2 < F.length by omega, ↓reduceDIte, hr0,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 4 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega,
      show off + 2 * s + 2 + 1 < off + 2 * s + 6 ∧ off + 2 * s + 6 < F.length by omega, and_self]
    congr 1
    rw [evalSeg_unfold]
    simp only [reduceCtorEq, ↓reduceIte, show off + 2 * s + 2 + 1 < F.length by omega, ↓reduceDIte,
      show off + 2 * s + 2 + 1 = off + 2 * s + 3 by omega, hr1,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 4 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega,
      show off + 2 * s + 3 + 1 < off + 2 * s + 5 ∧ off + 2 * s + 5 < F.length by omega, and_self]
    rw [evalSeg_constNode (by omega) (by simpa [Nat.add_assoc] using hr2),
      evalSeg_constNode (by omega) hr3]
  rw [hevL, hevR]
  ring

/-! ### Part 4: Euler-Tour Formula Sizes and Streaming Preorder Serializer -/

/-- Whether vertex `v` is a non-root vertex with a next cyclic sibling under its parent in
`(G, r)`. -/
@[expose]
def vertexHasNextSibling (G : Graph) (r v : ℕ) : Bool :=
  decide (v ≠ r) && (treeNextChildIdx G r (treeParentIdx G r v) v).isSome

/-- Number of preorder formula nodes emitted upon first entering vertex `v` in `(G, r)`:
`3` for a leaf, `2 * s_v + 6` for an internal vertex, plus `1` for a leading `*` node when `v` has
a next sibling. -/
@[expose]
def vertexEmitCount (G : Graph) (r v : ℕ) : ℕ :=
  let own := if treeSubtreeCardIdx G r v ≤ 1 then 3 else 2 * treeSubtreeCardIdx G r v + 6
  if vertexHasNextSibling G r v then own + 1 else own

/-- Total number of nodes in the subtree formula `C_v(a)` (excluding any leading `*` node before
`v` itself). -/
@[expose]
def subtreeFormulaSize (G : Graph) (r v : ℕ) : ℕ :=
  let tot := ((List.range G.vertices.length).map fun w =>
    if treeIsInSubtreeIdx G r v w then vertexEmitCount G r w else 0).sum
  if vertexHasNextSibling G r v then tot - 1 else tot

/-- Fuel-bounded sibling-size accumulation helper for `remSiblingsFormulaSize`. -/
@[expose]
def remSiblingsFormulaSize.go (G : Graph) (r par : ℕ) : ℕ → ℕ → ℕ → ℕ
  | fuel, acc, cur =>
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      match treeNextChildIdx G r par cur with
      | none => acc + subtreeFormulaSize G r cur
      | some nxt =>
          remSiblingsFormulaSize.go G r par fuel' (acc + 1 + subtreeFormulaSize G r cur) nxt

/-- Total size of the right-leaning product of `v` and all its subsequent cyclic siblings under
parent `par` (used as `subSize` of the `*` node emitted right before `v`). -/
@[expose]
def remSiblingsFormulaSize (G : Graph) (r par v : ℕ) : ℕ :=
  remSiblingsFormulaSize.go G r par G.vertices.length 0 v

/-- Nodes emitted upon entering vertex `v` at current output offset `off`: an optional leading `*`
node (if `v` has a next sibling) followed by `v`'s leaf or internal prefix nodes. -/
@[expose]
def emitVertexFormulaNodes (G : Graph) (cs : List ℕ) (r a v off : ℕ) : List FormulaNode :=
  let s := treeSubtreeCardIdx G r v
  let p := nthPrimeSmall (colorRankIdx G cs v)
  let fv := subtreeFormulaSize G r v
  let hasSib := vertexHasNextSibling G r v
  let baseOff := if hasSib then off + 1 else off
  let own := if s ≤ 1 then leafTreeFormula a p baseOff else internalPrefixFormula a p s fv baseOff
  if hasSib then
    ⟨3, remSiblingsFormulaSize G r (treeParentIdx G r v) v, off + 1 + fv, 0⟩ :: own
  else own

theorem length_emitVertexFormulaNodes (G : Graph) (cs : List ℕ) (r a v off : ℕ) :
    (emitVertexFormulaNodes G cs r a v off).length = vertexEmitCount G r v := by
  unfold emitVertexFormulaNodes vertexEmitCount
  dsimp only
  by_cases hs : treeSubtreeCardIdx G r v ≤ 1
  · by_cases hns : vertexHasNextSibling G r v = true <;> simp [hs, hns, leafTreeFormula]
  · have hge2 : 2 ≤ treeSubtreeCardIdx G r v := by omega
    by_cases hns : vertexHasNextSibling G r v = true <;>
      simp [hs, hns, length_internalPrefixFormula _ _ _ _ _ hge2]

/-- Nodes emitted at directed edge `e = (prev, cur)` and current output offset `off`. -/
@[expose]
def tourEmitAtEdge (G : Graph) (cs : List ℕ) (r a : ℕ) (e : ℕ × ℕ) (off : ℕ) : List FormulaNode :=
  if e.2 ≠ r ∧ e.1 = treeParentIdx G r e.2 then
    emitVertexFormulaNodes G cs r a e.2 off
  else []

/-- Number of nodes emitted at directed edge `e`. -/
@[expose]
def tourEmitLenAtEdge (G : Graph) (r : ℕ) (e : ℕ × ℕ) : ℕ :=
  if e.2 ≠ r ∧ e.1 = treeParentIdx G r e.2 then vertexEmitCount G r e.2 else 0

theorem length_tourEmitAtEdge (G : Graph) (cs : List ℕ) (r a : ℕ) (e : ℕ × ℕ) (off : ℕ) :
    (tourEmitAtEdge G cs r a e off).length = tourEmitLenAtEdge G r e := by
  unfold tourEmitAtEdge tourEmitLenAtEdge
  split_ifs
  · exact length_emitVertexFormulaNodes G cs r a e.2 off
  · rfl

/-- Computes `(edge, offset)` after `k` steps of `eulerStep G` starting from `(e₀, off₀)`. -/
@[expose]
def eulerTourOffset (G : Graph) (r : ℕ) (e₀ : ℕ × ℕ) (off₀ : ℕ) : ℕ → (ℕ × ℕ) × ℕ
  | 0 => (e₀, off₀)
  | k + 1 =>
    let st := eulerTourOffset G r e₀ off₀ k
    (eulerStep G st.1, st.2 + tourEmitLenAtEdge G r st.1)

theorem eulerTourOffset_fst (G : Graph) (r : ℕ) (e₀ : ℕ × ℕ) (off₀ k : ℕ) :
    (eulerTourOffset G r e₀ off₀ k).1 = (eulerStep G)^[k] e₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [eulerTourOffset, Function.iterate_succ_apply', ih]

theorem eulerTourOffset_add (G : Graph) (r : ℕ) (e₀ : ℕ × ℕ) (off₀ a b : ℕ) :
    eulerTourOffset G r e₀ off₀ (a + b) =
      eulerTourOffset G r (eulerTourOffset G r e₀ off₀ a).1
        (eulerTourOffset G r e₀ off₀ a).2 b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change eulerTourOffset G r e₀ off₀ ((a + b) + 1) = _
    simp only [eulerTourOffset, ih]

/-- Nodes emitted at step `t` (`0 ≤ t ≤ 2 * (s_r - 1)`) of the full Euler-tour formula stream for
rooted tree `(G, cs, r)` evaluated at `a`. -/
@[expose]
def treePolyFormulaStep (G : Graph) (cs : List ℕ) (r a t : ℕ) : List FormulaNode :=
  let s := treeSubtreeCardIdx G r r
  if s ≤ 1 then
    if t = 0 then leafTreeFormula a (nthPrimeSmall (colorRankIdx G cs r)) 0 else []
  else if t = 0 then
    internalPrefixFormula a (nthPrimeSmall (colorRankIdx G cs r)) s (subtreeFormulaSize G r r) 0
  else if t ≤ 2 * (s - 1) then
    let c₀ := graphNextCyclicNeighbor G r r
    let st := eulerTourOffset G r (r, c₀) (2 * s + 6) (t - 1)
    tourEmitAtEdge G cs r a st.1 st.2
  else []

/-- **Euler-tour preorder arithmetic formula** for `(labelledTreePolyInt hT r rank r).eval a`
(`main.tex:304-312`, `main.tex:405-414`),
  streamed directly over `2 * G.vertices.length` tour steps. -/
@[expose]
def treePolyFormula (G : Graph) (cs : List ℕ) (r a : ℕ) : List FormulaNode :=
  (List.range (2 * G.vertices.length + 1)).flatMap (treePolyFormulaStep G cs r a)

/-- Expansion of `vertexHasNextSibling G r v`. -/
theorem vertexHasNextSibling_eq (G : Graph) (r v : ℕ) :
    vertexHasNextSibling G r v =
      (decide (v ≠ r) && (treeNextChildIdx G r (treeParentIdx G r v) v).isSome) := by
  rfl

/-- Expansion of `vertexEmitCount G r v`. -/
theorem vertexEmitCount_eq (G : Graph) (r v : ℕ) :
    vertexEmitCount G r v =
      (let own := if treeSubtreeCardIdx G r v ≤ 1 then 3 else 2 * treeSubtreeCardIdx G r v + 6
       if vertexHasNextSibling G r v then own + 1 else own) := by
  rfl

/-- Expansion of `subtreeFormulaSize G r v`. -/
theorem subtreeFormulaSize_eq (G : Graph) (r v : ℕ) :
    subtreeFormulaSize G r v =
      (let tot := ((List.range G.vertices.length).map fun w =>
        if treeIsInSubtreeIdx G r v w then vertexEmitCount G r w else 0).sum
       if vertexHasNextSibling G r v then tot - 1 else tot) := by
  rfl

/-- Zero-fuel base case of `remSiblingsFormulaSize.go`. -/
theorem remSiblingsFormulaSize_go_zero (G : Graph) (r par acc cur : ℕ) :
    remSiblingsFormulaSize.go G r par 0 acc cur = acc := by
  rfl

/-- Successor step of `remSiblingsFormulaSize.go`. -/
theorem remSiblingsFormulaSize_go_succ (G : Graph) (r par fuel acc cur : ℕ) :
    remSiblingsFormulaSize.go G r par (fuel + 1) acc cur =
      match treeNextChildIdx G r par cur with
      | none => acc + subtreeFormulaSize G r cur
      | some nxt =>
          remSiblingsFormulaSize.go G r par fuel (acc + 1 + subtreeFormulaSize G r cur) nxt := by
  rfl

/-- Expansion of `remSiblingsFormulaSize G r par v`. -/
theorem remSiblingsFormulaSize_eq (G : Graph) (r par v : ℕ) :
    remSiblingsFormulaSize G r par v =
      remSiblingsFormulaSize.go G r par G.vertices.length 0 v := by
  rfl

/-- Expansion of `emitVertexFormulaNodes G cs r a v off`. -/
theorem emitVertexFormulaNodes_eq (G : Graph) (cs : List ℕ) (r a v off : ℕ) :
    emitVertexFormulaNodes G cs r a v off =
      (let s := treeSubtreeCardIdx G r v
       let p := nthPrimeSmall (colorRankIdx G cs v)
       let fv := subtreeFormulaSize G r v
       let hasSib := vertexHasNextSibling G r v
       let baseOff := if hasSib then off + 1 else off
       let own :=
         if s ≤ 1 then leafTreeFormula a p baseOff else internalPrefixFormula a p s fv baseOff
       if hasSib then
         ⟨3, remSiblingsFormulaSize G r (treeParentIdx G r v) v, off + 1 + fv, 0⟩ :: own
       else own) := by
  rfl

/-- Expansion of `tourEmitAtEdge G cs r a e off`. -/
theorem tourEmitAtEdge_eq (G : Graph) (cs : List ℕ) (r a : ℕ) (e : ℕ × ℕ) (off : ℕ) :
    tourEmitAtEdge G cs r a e off =
      if e.2 ≠ r ∧ e.1 = treeParentIdx G r e.2 then emitVertexFormulaNodes G cs r a e.2 off
      else [] := by
  rfl

/-- Expansion of `tourEmitLenAtEdge G r e`. -/
theorem tourEmitLenAtEdge_eq (G : Graph) (r : ℕ) (e : ℕ × ℕ) :
    tourEmitLenAtEdge G r e =
      if e.2 ≠ r ∧ e.1 = treeParentIdx G r e.2 then vertexEmitCount G r e.2 else 0 := by
  rfl

/-- Base case `k = 0` of `eulerTourOffset`. -/
theorem eulerTourOffset_zero (G : Graph) (r : ℕ) (e₀ : ℕ × ℕ) (off₀ : ℕ) :
    eulerTourOffset G r e₀ off₀ 0 = (e₀, off₀) := by
  rfl

/-- Successor step of `eulerTourOffset`. -/
theorem eulerTourOffset_succ (G : Graph) (r : ℕ) (e₀ : ℕ × ℕ) (off₀ k : ℕ) :
    eulerTourOffset G r e₀ off₀ (k + 1) =
      let st := eulerTourOffset G r e₀ off₀ k
      (eulerStep G st.1, st.2 + tourEmitLenAtEdge G r st.1) := by
  rfl

/-- Expansion of `treePolyFormulaStep G cs r a t`. -/
theorem treePolyFormulaStep_eq (G : Graph) (cs : List ℕ) (r a t : ℕ) :
    treePolyFormulaStep G cs r a t =
      (let s := treeSubtreeCardIdx G r r
       if s ≤ 1 then
         if t = 0 then leafTreeFormula a (nthPrimeSmall (colorRankIdx G cs r)) 0 else []
       else if t = 0 then
         internalPrefixFormula a (nthPrimeSmall (colorRankIdx G cs r)) s
           (subtreeFormulaSize G r r) 0
       else if t ≤ 2 * (s - 1) then
         let c₀ := graphNextCyclicNeighbor G r r
         let st := eulerTourOffset G r (r, c₀) (2 * s + 6) (t - 1)
         tourEmitAtEdge G cs r a st.1 st.2
       else []) := by
  rfl

/-- Expansion of `treePolyFormula G cs r a`. -/
theorem treePolyFormula_eq (G : Graph) (cs : List ℕ) (r a : ℕ) :
    treePolyFormula G cs r a =
      (List.range (2 * G.vertices.length + 1)).flatMap (treePolyFormulaStep G cs r a) := by
  rfl

end Papers.arxiv_2408_10338
