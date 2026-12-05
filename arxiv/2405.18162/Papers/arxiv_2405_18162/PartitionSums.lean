module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Chuet, Victor
   Falgas–Ravry, Amaury Jacques, Laure Morelle, "A note on locating-dominating sets in twin-free
   graphs", arXiv:2405.18162v2, https://arxiv.org/abs/2405.18162v2, DOI:
   https://doi.org/10.1016/j.disc.2024.114297. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18162.GoodSets
public import PaperLib.Combinatorics.SimpleGraph.TwinFree

import Mathlib.Data.Fintype.Card

/-!
# Bipartition and $k$-Partition Locating Power Extremal Questions

Formalization under standard Lean axioms of Questions 1.4, 3.1, and 3.2, the extremal
$k$-partition locating-power results, and the Section 3 order problem for
$\max_{2 \le k \le n} s_k(n)$ (`lines 75–77`, `276–289`) of Nicolas Bousquet, Quentin Chuet,
Victor Falgas–Ravry, Amaury Jacques, and Laure Morelle, *A note on locating-dominating sets in
twin-free graphs* (`rev.tex`, `arXiv:2405.18162v2`).

## Main declarations

- **Questions 1.4 & 3.1**: `PartitionLocatingSetsQuestion` (`.apply`, `_def`, `_iff`),
  `two_mul_locatingDominationNumber_le_add_two_of_hasLocatingBipartition`,
  `partitionLocatingSetsQuestion_implies_two_mul_locatingNumber_le`,
  `exists_isTwinFreeGraph_fin`, `not_exists_isTwinFreeGraph_fin_{two,three}`,
  `minMaxBipartitionLocatingPower` (`_def`, `_two_eq_zero`, `_three_eq_zero`, `_le_self`,
  `_le_maxBipartitionLocatingPower`),
  `partitionLocatingSetsQuestion_iff_forall_minMaxBipartitionLocatingPower_eq`.
- **$k$-partition locating power (Question 3.2)**: `maxKPartitionLocatingPower` (`_def`,
  `exists_finpartition_card_eq`, `finpartitionLocatingPower_le_maxKPartitionLocatingPower`,
  `exists_finpartitionLocatingPower_eq_maxKPartitionLocatingPower`, `_le`, `_eq_of_iso`,
  `_two_eq_maxBipartitionLocatingPower`), `minMaxKPartitionLocatingPower` (`_def`, `_le`,
  `_le_maxKPartitionLocatingPower`, `_two_eq`).
- **Discrete $n$-partition $s_n(n) = 2n - 1$ ($n \ge 5$) and small orders**:
  `maxKPartitionLocatingPower_card_eq_finpartitionLocatingPower_bot`,
  `two_mul_n_sub_one_le_minMaxKPartitionLocatingPower_self`,
  `finpartitionLocatingPower_bot_unit_sum_pathGraph`,
  `connected_unit_join_compl_pathGraph`, `finpartitionLocatingPower_bot_unit_join_compl_pathGraph`,
  `exists_connected_isTwinFreeGraph_maxKPartitionLocatingPower_eq`,
  `minMaxKPartitionLocatingPower_self_eq_two_mul_sub_one`, and exact values
  `minMaxKPartitionLocatingPower_four_four_eq_eight`,
  `minMaxKPartitionLocatingPower_one_one_eq_zero`,
  `minMaxKPartitionLocatingPower_two_two_eq_zero`,
  `minMaxKPartitionLocatingPower_three_three_eq_zero`.
- **Maximum over $2 \le k \le n$ and growth order**: `maxMinMaxKPartitionLocatingPower` (`_def`,
  `minMaxKPartitionLocatingPower_le_maxMinMaxKPartitionLocatingPower`,
  `exists_mem_Icc_minMaxKPartitionLocatingPower_eq`,
  `two_mul_sub_one_le_maxMinMaxKPartitionLocatingPower`, `_le`, `_eq_zero_of_le_one`,
  `_two_eq_zero`, `_three_eq_zero`, `_four_eq_eight`), `MaxMinMaxKPartitionLocatingPowerLinear`
  (`_def`, `_iff`, `_iff_asymptotic`, `_implies_theta`,
  `not_maxMinMaxKPartitionLocatingPowerLinear_iff`), and
  `MaxMinMaxKPartitionLocatingPowerSuperlinear` (`_def`, `_iff`,
  `not_maxMinMaxKPartitionLocatingPowerLinear_of_superlinear`).

## Source correspondence

Read against `rev.tex` (`lines 75–77`, `276–289`):
- `\label{question: partition locating sets}` (Question 1.4) &
  `\label{question: maximising locating powers over bipartitions}` (Question 3.1):
  `PartitionLocatingSetsQuestion`, `minMaxBipartitionLocatingPower`, and their equivalence.
- `\label{question: maximising locating powers over k-partitions}` (Question 3.2):
  `maxKPartitionLocatingPower`, `minMaxKPartitionLocatingPower`, $s_2(G)=S(G)$,
  $s_k(n) \le (k-1)n$, $s_n(n) = 2n - 1$ for $n \ge 5$ (via `K_1 ⊕ P_{n-1}` and connected
  `K_1 ∨ (P_{n-1})ᶜ`), plus $s_4(4) = 8 \ne 7$ and $s_1(1) = s_2(2) = s_3(3) = 0$.
- Section 3 asymptotic order question (`rev.tex:288`):
  `maxMinMaxKPartitionLocatingPower`, its linear lower bound $2n - 1$ (`4 ≤ n`) and quadratic
  upper bound $(n - 1)n$, and the linear-vs-superlinear growth predicates
  `MaxMinMaxKPartitionLocatingPowerLinear` and `MaxMinMaxKPartitionLocatingPowerSuperlinear`.
- For small-order cases ($n \le 4$) of $s_n(n)$, see `Papers/arxiv_2405_18162/README.md`
  (`Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_18162

open SimpleGraph
open scoped Finset

/-! ### 1. Locating Bipartitions and Questions 1.4 and 3.1 -/

section LocatingBipartitionQuestion

private def comapSymmIso {α β : Type*} (G : SimpleGraph α) (e : α ≃ β) :
    G ≃g G.comap e.symm where
  toEquiv := e
  map_rel_iff' := by intro a b; simp

/-- **Question 1.4** (`\label{question: partition locating sets}`): does every finite twin-free
graph admit a bipartition `X ⊔ Xᶜ` of its vertex set into two locating sets? -/
def PartitionLocatingSetsQuestion : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTwinFreeGraph → G.HasLocatingBipartition

theorem partitionLocatingSetsQuestion_def :
    PartitionLocatingSetsQuestion =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTwinFreeGraph → G.HasLocatingBipartition := by
  rfl

@[simp, grind =]
theorem partitionLocatingSetsQuestion_iff :
    PartitionLocatingSetsQuestion ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTwinFreeGraph → G.HasLocatingBipartition :=
  Iff.rfl

/-- Universe-polymorphic transfer of `PartitionLocatingSetsQuestion` from `Fin n` to arbitrary
finite vertex types. -/
theorem PartitionLocatingSetsQuestion.apply (hq : PartitionLocatingSetsQuestion) {V : Type*}
    [Finite V] {G : SimpleGraph V} (hG : G.IsTwinFreeGraph) : G.HasLocatingBipartition := by
  have : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : G ≃g G.comap e.symm := comapSymmIso G e
  exact iso.hasLocatingBipartition_iff.mpr
    (hq (Fintype.card V) (G.comap e.symm) (iso.isTwinFreeGraph_iff.mp hG))

/-- Any graph admitting a locating bipartition satisfies $2 \gamma_L(G) \le |V| + 2$, bringing an
affirmative answer to Question 1.4 within an additive constant `1` of Conjecture 1.1. -/
theorem two_mul_locatingDominationNumber_le_add_two_of_hasLocatingBipartition {V : Type*}
    [Fintype V] {G : SimpleGraph V} (h : G.HasLocatingBipartition) :
    2 * G.locatingDominationNumber ≤ Fintype.card V + 2 := by
  have h1 := h.two_mul_locatingNumber_le
  have h2 := G.locatingDominationNumber_le_locatingNumber_add_one
  omega

/-- An affirmative answer to Question 1.4 implies $2 \ln(G) \le |V|$ for every finite twin-free
graph `G`. -/
theorem partitionLocatingSetsQuestion_implies_two_mul_locatingNumber_le
    (hq : PartitionLocatingSetsQuestion) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) : 2 * G.locatingNumber ≤ Fintype.card V :=
  (hq.apply hG).two_mul_locatingNumber_le

/-- An affirmative answer to Question 1.4 implies $2 \gamma_L(G) \le |V| + 2$ for every finite
twin-free graph `G`. -/
theorem partitionLocatingSetsQuestion_implies_two_mul_locatingDominationNumber_le_add_two
    (hq : PartitionLocatingSetsQuestion) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) : 2 * G.locatingDominationNumber ≤ Fintype.card V + 2 :=
  two_mul_locatingDominationNumber_le_add_two_of_hasLocatingBipartition (hq.apply hG)

/-- A twin-free graph on `Fin n` exists whenever `n ≠ 2` and `n ≠ 3`. -/
theorem exists_isTwinFreeGraph_fin {n : ℕ} (hn2 : n ≠ 2) (hn3 : n ≠ 3) :
    ∃ G : SimpleGraph (Fin n), G.IsTwinFreeGraph := by
  match n with
  | 0 => exact ⟨⊥, isTwinFreeGraph_of_subsingleton ⊥⟩
  | 1 => exact ⟨⊥, isTwinFreeGraph_of_subsingleton ⊥⟩
  | 2 => exact absurd rfl hn2
  | 3 => exact absurd rfl hn3
  | n + 4 => exact ⟨pathGraph (n + 4), isTwinFreeGraph_pathGraph (by omega)⟩

/-- No twin-free simple graph exists on `2` vertices. -/
theorem not_exists_isTwinFreeGraph_fin_two :
    ¬ ∃ G : SimpleGraph (Fin 2), G.IsTwinFreeGraph := fun ⟨_, hG⟩ ↦
  not_isTwinFreeGraph_of_card_eq_two (Fintype.card_fin 2) hG

/-- No twin-free simple graph exists on `3` vertices. -/
theorem not_exists_isTwinFreeGraph_fin_three :
    ¬ ∃ G : SimpleGraph (Fin 3), G.IsTwinFreeGraph := fun ⟨_, hG⟩ ↦
  not_isTwinFreeGraph_of_card_eq_three (Fintype.card_fin 3) hG

private lemma sInf_twinFree_eq_zero {n : ℕ} (f : SimpleGraph (Fin n) → ℕ)
    (h : ¬ ∃ G : SimpleGraph (Fin n), G.IsTwinFreeGraph) :
    sInf {m | ∃ G : SimpleGraph (Fin n), G.IsTwinFreeGraph ∧ f G = m} = 0 := by
  have he : {m | ∃ G : SimpleGraph (Fin n), G.IsTwinFreeGraph ∧ f G = m} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨G, hG, _⟩ ↦ h ⟨G, hG⟩
  rw [he, Nat.sInf_empty]

/-- The **minimum maximum bipartition locating power** over all `n`-vertex twin-free graphs
(Question 3.1), returning `0` on the vacuous orders `n = 2` and `n = 3`. -/
noncomputable def minMaxBipartitionLocatingPower (n : ℕ) : ℕ :=
  sInf {m | ∃ G : SimpleGraph (Fin n), G.IsTwinFreeGraph ∧ maxBipartitionLocatingPower G = m}

theorem minMaxBipartitionLocatingPower_def (n : ℕ) :
    minMaxBipartitionLocatingPower n =
      sInf {m | ∃ G : SimpleGraph (Fin n), G.IsTwinFreeGraph ∧ maxBipartitionLocatingPower G = m} :=
  by rfl

/-- On `n = 2` vertices, `minMaxBipartitionLocatingPower 2 = 0` (vacuous infimum). -/
@[simp]
theorem minMaxBipartitionLocatingPower_two_eq_zero : minMaxBipartitionLocatingPower 2 = 0 :=
  sInf_twinFree_eq_zero _ not_exists_isTwinFreeGraph_fin_two

/-- On `n = 3` vertices, `minMaxBipartitionLocatingPower 3 = 0` (vacuous infimum). -/
@[simp]
theorem minMaxBipartitionLocatingPower_three_eq_zero : minMaxBipartitionLocatingPower 3 = 0 :=
  sInf_twinFree_eq_zero _ not_exists_isTwinFreeGraph_fin_three

/-- For every non-vacuous order (`n ≠ 2` and `n ≠ 3`), `minMaxBipartitionLocatingPower n ≤ n`. -/
theorem minMaxBipartitionLocatingPower_le_self {n : ℕ} (hn2 : n ≠ 2) (hn3 : n ≠ 3) :
    minMaxBipartitionLocatingPower n ≤ n := by
  obtain ⟨G, hG⟩ := exists_isTwinFreeGraph_fin hn2 hn3
  rw [minMaxBipartitionLocatingPower_def]
  exact (Nat.sInf_le (Set.mem_ofPred_eq.mpr ⟨G, hG, rfl⟩)).trans
    (by simpa [Fintype.card_fin] using maxBipartitionLocatingPower_le_card G)

/-- For any finite twin-free graph `G` on an arbitrary vertex type `V`,
`minMaxBipartitionLocatingPower (Fintype.card V) ≤ maxBipartitionLocatingPower G`. -/
theorem minMaxBipartitionLocatingPower_le_maxBipartitionLocatingPower {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTwinFreeGraph) :
    minMaxBipartitionLocatingPower (Fintype.card V) ≤ maxBipartitionLocatingPower G := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : G ≃g G.comap e.symm := comapSymmIso G e
  rw [minMaxBipartitionLocatingPower_def]
  exact (Nat.sInf_le (Set.mem_ofPred_eq.mpr ⟨G.comap e.symm,
    iso.isTwinFreeGraph_iff.mp hG, rfl⟩)).trans_eq
    (maxBipartitionLocatingPower_eq_of_iso iso).symm

/-- **Question 1.4 / Question 3.1 equivalence**: every finite twin-free graph admits a locating
bipartition if and only if `minMaxBipartitionLocatingPower n = n` for all `n ≠ 2, 3`. -/
theorem partitionLocatingSetsQuestion_iff_forall_minMaxBipartitionLocatingPower_eq :
    PartitionLocatingSetsQuestion ↔
      ∀ n : ℕ, n ≠ 2 → n ≠ 3 → minMaxBipartitionLocatingPower n = n := by
  refine ⟨fun hq n hn2 hn3 ↦ ?_, fun h n G hG ↦ ?_⟩
  · obtain ⟨G₀, hG₀⟩ := exists_isTwinFreeGraph_fin hn2 hn3
    rw [minMaxBipartitionLocatingPower_def]
    obtain ⟨G, hG, hmax⟩ := Set.mem_ofPred_eq.mp <| Nat.sInf_mem
      (s := {m | ∃ G : SimpleGraph (Fin n),
        G.IsTwinFreeGraph ∧ maxBipartitionLocatingPower G = m})
      (Set.mem_ofPred_eq.mpr ⟨maxBipartitionLocatingPower G₀, G₀, hG₀, rfl⟩)
    rw [← hmax]
    simpa [Fintype.card_fin] using
      maxBipartitionLocatingPower_eq_card_iff_hasLocatingBipartition.mpr (hq n G hG)
  · have hn2 : n ≠ 2 := fun h2 ↦ by subst h2; exact not_exists_isTwinFreeGraph_fin_two ⟨G, hG⟩
    have hn3 : n ≠ 3 := fun h3 ↦ by subst h3; exact not_exists_isTwinFreeGraph_fin_three ⟨G, hG⟩
    have hinf := h n hn2 hn3
    have hle : minMaxBipartitionLocatingPower n ≤ maxBipartitionLocatingPower G := by
      rw [minMaxBipartitionLocatingPower_def]
      exact Nat.sInf_le (Set.mem_ofPred_eq.mpr ⟨G, hG, rfl⟩)
    have hcard := maxBipartitionLocatingPower_le_card G
    rw [Fintype.card_fin] at hcard
    exact maxBipartitionLocatingPower_eq_card_iff_hasLocatingBipartition.mp
      (by rw [Fintype.card_fin]; omega)

end LocatingBipartitionQuestion

/-! ### 2. $k$-Partition Locating Power $s_k(G)$ and $s_k(n)$ (Question 3.2) -/

section KPartitionLocatingPower

variable {V W : Type*}

/-- The **maximum $k$-partition locating power** $s_k(G)$ of a finite graph `G`: the supremum of
`G.finpartitionLocatingPower P` over all `k`-part partitions `P` of `Finset.univ` (`0` if no
`k`-part partition exists). -/
noncomputable def maxKPartitionLocatingPower [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) : ℕ :=
  sSup {m | ∃ P : Finpartition (Finset.univ : Finset V),
    P.parts.card = k ∧ G.finpartitionLocatingPower P = m}

theorem maxKPartitionLocatingPower_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    maxKPartitionLocatingPower G k =
      sSup {m | ∃ P : Finpartition (Finset.univ : Finset V),
        P.parts.card = k ∧ G.finpartitionLocatingPower P = m} := by rfl

private lemma bddAbove_kPartitionLocatingPowers [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    BddAbove {m | ∃ P : Finpartition (Finset.univ : Finset V),
      P.parts.card = k ∧ G.finpartitionLocatingPower P = m} := by
  refine ⟨(k - 1) * Fintype.card V, ?_⟩
  rintro m ⟨P, hP, rfl⟩
  simpa [hP] using G.finpartitionLocatingPower_le P

/-- A `k`-part `Finpartition` of `Finset.univ : Finset V` exists whenever `k = 0 ∧ |V| = 0` or
`1 ≤ k ≤ |V|`. -/
theorem exists_finpartition_card_eq [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : (k = 0 ∧ Fintype.card V = 0) ∨ (1 ≤ k ∧ k ≤ Fintype.card V)) :
    ∃ P : Finpartition (Finset.univ : Finset V), P.parts.card = k := by
  rcases hk with ⟨rfl, hcard⟩ | ⟨hk1, hkle⟩
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨(Finpartition.empty (Finset V)).copy Finset.univ_eq_empty.symm, by simp⟩
  · obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (n := k - 1) (by rw [Finset.card_univ]; omega)
    have hne : (Finset.univ \ S) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp <| Finset.card_pos.mp
      (by rw [Finset.card_sdiff_of_subset S.subset_univ, Finset.card_univ, hScard]; omega)
    refine ⟨(⊥ : Finpartition S).extend hne disjoint_sdiff_self_right
      (sup_sdiff_cancel_right S.subset_univ), ?_⟩
    rw [Finpartition.card_extend, Finpartition.card_bot, hScard]; omega

/-- Any `k`-part partition `P` of `Finset.univ` satisfies
`G.finpartitionLocatingPower P ≤ maxKPartitionLocatingPower G k`. -/
theorem finpartitionLocatingPower_le_maxKPartitionLocatingPower [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : P.parts.card = k) :
    G.finpartitionLocatingPower P ≤ maxKPartitionLocatingPower G k := by
  rw [maxKPartitionLocatingPower_def]
  exact le_csSup (bddAbove_kPartitionLocatingPowers G k) (Set.mem_ofPred_eq.mpr ⟨P, hP, rfl⟩)

/-- Whenever a `k`-part partition exists (`k = 0 ∧ |V| = 0` or `1 ≤ k ≤ |V|`), some `k`-part
partition attains `maxKPartitionLocatingPower G k`. -/
theorem exists_finpartitionLocatingPower_eq_maxKPartitionLocatingPower [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ}
    (hk : (k = 0 ∧ Fintype.card V = 0) ∨ (1 ≤ k ∧ k ≤ Fintype.card V)) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      P.parts.card = k ∧ G.finpartitionLocatingPower P = maxKPartitionLocatingPower G k := by
  obtain ⟨P₀, hP₀⟩ := exists_finpartition_card_eq (V := V) hk
  rw [maxKPartitionLocatingPower_def]
  exact Set.mem_ofPred_eq.mp
    (Nat.sSup_mem ⟨G.finpartitionLocatingPower P₀, Set.mem_ofPred_eq.mpr ⟨P₀, hP₀, rfl⟩⟩
      (bddAbove_kPartitionLocatingPowers G k))

/-- Universal upper bound on $s_k(G)$: `maxKPartitionLocatingPower G k ≤ (k - 1) * |V|`. -/
theorem maxKPartitionLocatingPower_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    maxKPartitionLocatingPower G k ≤ (k - 1) * Fintype.card V := by
  rw [maxKPartitionLocatingPower_def]
  rcases Set.eq_empty_or_nonempty
      {m | ∃ P : Finpartition (Finset.univ : Finset V),
        P.parts.card = k ∧ G.finpartitionLocatingPower P = m} with h | h
  · simp [h]
  · exact csSup_le h fun m ⟨P, hP, hm⟩ ↦ hm ▸ hP ▸ G.finpartitionLocatingPower_le P

private def finsetOrderIso (e : V ≃ W) : Finset V ≃o Finset W where
  toFun := Finset.map e.toEmbedding
  invFun := Finset.map e.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv t := by ext y; simp
  map_rel_iff' {s t} := ⟨fun h ↦ Finset.subset_iff.mpr fun x hx ↦ by
    simpa using h (Finset.mem_map_of_mem _ hx), Finset.map_subset_map.mpr⟩

private def finpartitionMap [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (P : Finpartition (Finset.univ : Finset V)) : Finpartition (Finset.univ : Finset W) :=
  (P.map (finsetOrderIso e)).copy (by ext w; simp [finsetOrderIso])

private lemma finpartitionLocatingPower_map_eq [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (P : Finpartition (Finset.univ : Finset V)) :
    H.finpartitionLocatingPower (finpartitionMap e.toEquiv P) =
      G.finpartitionLocatingPower P := by
  rw [finpartitionLocatingPower_def, finpartitionLocatingPower_def]
  simp only [finpartitionMap, Finpartition.copy_parts, Finpartition.parts_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simpa [finsetOrderIso, Finset.coe_map] using e.locatingPower_image_eq (A : Set V)

/-- Graph isomorphisms preserve the maximum $k$-partition locating power $s_k(G)$. -/
theorem maxKPartitionLocatingPower_eq_of_iso [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    maxKPartitionLocatingPower G k = maxKPartitionLocatingPower H k := by
  rw [maxKPartitionLocatingPower_def, maxKPartitionLocatingPower_def]
  congr 1; ext m; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨P, hP, hm⟩ ↦ ⟨finpartitionMap e.toEquiv P, ?_, ?_⟩,
    fun ⟨Q, hQ, hm⟩ ↦ ⟨finpartitionMap e.symm.toEquiv Q, ?_, ?_⟩⟩
  · simpa [finpartitionMap] using hP
  · rw [finpartitionLocatingPower_map_eq e P, hm]
  · simpa [finpartitionMap] using hQ
  · rw [finpartitionLocatingPower_map_eq e.symm Q, hm]

/-- On every graph of order `|V| ≥ 2`, the $2$-partition maximum $s_2(G)$ equals the
unconstrained bipartition maximum `maxBipartitionLocatingPower G` (since trivial bipartitions
`∅ ⊔ V` achieve only `1 < 2 ≤ s({v}) + s({v}ᶜ)`). -/
theorem maxKPartitionLocatingPower_two_eq_maxBipartitionLocatingPower [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    maxKPartitionLocatingPower G 2 = maxBipartitionLocatingPower G := by
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hcard, hP⟩ :=
      exists_finpartitionLocatingPower_eq_maxKPartitionLocatingPower G (Or.inr ⟨by decide, hn⟩)
    obtain ⟨A, B, hAB, hparts⟩ := Finset.card_eq_two.mp hcard
    have hdisj : Disjoint A B := P.disjoint (hparts ▸ by simp) (hparts ▸ by simp) hAB
    have huniv : A ∪ B = Finset.univ := by rw [← P.biUnion_parts, hparts]; ext x; simp
    have hB : B = Aᶜ := Finset.ext fun x ↦ by
      have hx := huniv ▸ Finset.mem_univ x
      rw [Finset.mem_union] at hx; rw [Finset.mem_compl]
      exact ⟨fun hxB hxA ↦ Finset.disjoint_left.mp hdisj hxA hxB, fun hxA ↦ hx.resolve_left hxA⟩
    rw [← hP, finpartitionLocatingPower_def, hparts, Finset.sum_pair hAB, hB,
      Finset.coe_compl, ← bipartitionLocatingPower_def]
    exact bipartitionLocatingPower_le_maxBipartitionLocatingPower G (A : Set V)
  · classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    let v : V := Classical.arbitrary V
    have hne_univ : ({v} : Set V) ≠ Set.univ := fun heq ↦ by
      have hcard1 := Set.ncard_singleton v
      rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard1; omega
    have h2le : 2 ≤ maxBipartitionLocatingPower G := by
      have hp1 := Nat.pos_of_ne_zero (locatingPower_eq_zero_iff (G := G).not.mpr hne_univ)
      have hp2 : G.locatingPower {v}ᶜ = 1 := by
        rw [(G.isLocatingSet_compl_singleton v).locatingPower_eq, compl_compl, Set.ncard_singleton]
      have hbp := bipartitionLocatingPower_le_maxBipartitionLocatingPower G {v}
      rw [bipartitionLocatingPower_def] at hbp; omega
    obtain ⟨A, hA⟩ := exists_bipartitionLocatingPower_eq_maxBipartitionLocatingPower G
    let S : Finset V := A.toFinset
    have hS_coe : (S : Set V) = A := Set.coe_toFinset A
    have hSc_coe : ((Sᶜ : Finset V) : Set V) = Aᶜ := by rw [Finset.coe_compl, hS_coe]
    have hS_ne : S ≠ ∅ := fun hS0 ↦ by
      have hA0 : A = ∅ := by simpa [hS0] using hS_coe.symm
      rw [← hA, hA0, bipartitionLocatingPower_def, G.locatingPower_empty, Set.compl_empty,
        G.locatingPower_univ] at h2le; omega
    have hSc_ne : Sᶜ ≠ ∅ := fun hSc0 ↦ by
      have hAc0 : Aᶜ = ∅ := by simpa [hSc0] using hSc_coe.symm
      rw [← hA, bipartitionLocatingPower_def, hAc0, Set.compl_empty_iff.mp hAc0,
        G.locatingPower_univ, G.locatingPower_empty] at h2le; omega
    let P : Finpartition (Finset.univ : Finset V) :=
      (Finpartition.indiscrete hS_ne).extend hSc_ne disjoint_compl_right (sup_compl_eq_top (x := S))
    have hPcard : P.parts.card = 2 := by
      dsimp [P]; rw [Finpartition.card_extend, Finpartition.indiscrete_parts, Finset.card_singleton]
    have hSne : Sᶜ ≠ S := fun heq ↦ by
      have hdisj : Disjoint S S := by nth_rw 1 [← heq]; exact disjoint_compl_left
      exact hS_ne (disjoint_self.mp hdisj)
    have hPpow : G.finpartitionLocatingPower P = maxBipartitionLocatingPower G := by
      rw [← hA, bipartitionLocatingPower_def, finpartitionLocatingPower_def]; dsimp [P]
      rw [Finpartition.extend_parts, Finpartition.indiscrete_parts,
        Finset.sum_insert (Finset.mem_singleton.not.mpr hSne), Finset.sum_singleton,
        hSc_coe, hS_coe, add_comm]
    exact hPpow ▸ finpartitionLocatingPower_le_maxKPartitionLocatingPower hPcard

/-- The extremal function $s_k(n)$ (Question 3.2): the minimum of $s_k(G)$ over all $n$-vertex
twin-free graphs `G` (`0` on the vacuous orders `n = 2` and `n = 3`). -/
noncomputable def minMaxKPartitionLocatingPower (k n : ℕ) : ℕ :=
  sInf {m | ∃ G : SimpleGraph (Fin n), G.IsTwinFreeGraph ∧ maxKPartitionLocatingPower G k = m}

theorem minMaxKPartitionLocatingPower_def (k n : ℕ) :
    minMaxKPartitionLocatingPower k n =
      sInf {m | ∃ G : SimpleGraph (Fin n),
        G.IsTwinFreeGraph ∧ maxKPartitionLocatingPower G k = m} := by rfl

/-- Universal upper bound $s_k(n) \le (k - 1) n$ for every non-vacuous order `n ≠ 2, 3`. -/
theorem minMaxKPartitionLocatingPower_le {k n : ℕ} (hn2 : n ≠ 2) (hn3 : n ≠ 3) :
    minMaxKPartitionLocatingPower k n ≤ (k - 1) * n := by
  obtain ⟨G, hG⟩ := exists_isTwinFreeGraph_fin hn2 hn3
  rw [minMaxKPartitionLocatingPower_def]
  exact (Nat.sInf_le (Set.mem_ofPred_eq.mpr ⟨G, hG, rfl⟩)).trans
    (by simpa [Fintype.card_fin] using maxKPartitionLocatingPower_le G k)

/-- For any finite twin-free graph `G` on an arbitrary vertex type `V`,
`minMaxKPartitionLocatingPower k (Fintype.card V) ≤ maxKPartitionLocatingPower G k`. -/
theorem minMaxKPartitionLocatingPower_le_maxKPartitionLocatingPower {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTwinFreeGraph) (k : ℕ) :
    minMaxKPartitionLocatingPower k (Fintype.card V) ≤ maxKPartitionLocatingPower G k := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : G ≃g G.comap e.symm := comapSymmIso G e
  rw [minMaxKPartitionLocatingPower_def]
  exact (Nat.sInf_le (Set.mem_ofPred_eq.mpr ⟨G.comap e.symm,
    iso.isTwinFreeGraph_iff.mp hG, rfl⟩)).trans_eq
    (maxKPartitionLocatingPower_eq_of_iso iso k).symm

/-- For every order `n ≠ 1`, $s_2(n)$ coincides with `minMaxBipartitionLocatingPower n`. -/
theorem minMaxKPartitionLocatingPower_two_eq {n : ℕ} (hn : n ≠ 1) :
    minMaxKPartitionLocatingPower 2 n = minMaxBipartitionLocatingPower n := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    have := minMaxKPartitionLocatingPower_le (k := 2) (n := 0) (by decide) (by decide)
    have := minMaxBipartitionLocatingPower_le_self (n := 0) (by decide) (by decide)
    omega
  · exact absurd rfl hn
  · rw [minMaxKPartitionLocatingPower_def, minMaxBipartitionLocatingPower_def]
    congr 1; ext m; simp only [Set.mem_ofPred_eq]
    simp_rw [fun (G : SimpleGraph (Fin n)) ↦
      maxKPartitionLocatingPower_two_eq_maxBipartitionLocatingPower G (by simp; omega)]

end KPartitionLocatingPower

/-! ### 3. Discrete $n$-Partition Value $s_n(n) = 2n - 1$ and Small-Order Counterexamples -/

section DiscretePartitionValues

variable {V : Type*}

/-- For `k = |V|`, the unique `|V|`-part partition of `Finset.univ` is `⊥`, so
`maxKPartitionLocatingPower G (Fintype.card V) = G.finpartitionLocatingPower ⊥`. -/
theorem maxKPartitionLocatingPower_card_eq_finpartitionLocatingPower_bot
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    maxKPartitionLocatingPower G (Fintype.card V) = G.finpartitionLocatingPower ⊥ := by
  have hset :
      {m | ∃ P : Finpartition (Finset.univ : Finset V),
        P.parts.card = Fintype.card V ∧ G.finpartitionLocatingPower P = m} =
        {G.finpartitionLocatingPower ⊥} := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨P, hP, hm⟩ ↦ ?_, fun hm ↦ ⟨⊥, ?_, hm.symm⟩⟩
    · rw [finpartition_eq_bot_of_card_parts_eq hP] at hm; exact hm.symm
    · rw [Finpartition.card_bot, Finset.card_univ]
  rw [maxKPartitionLocatingPower_def, hset, csSup_singleton]

/-- Lower bound `2 * n - 1 ≤ s_n(n)` for every `n ≥ 4`. -/
theorem two_mul_n_sub_one_le_minMaxKPartitionLocatingPower_self {n : ℕ} (hn : 4 ≤ n) :
    2 * n - 1 ≤ minMaxKPartitionLocatingPower n n := by
  obtain ⟨G₀, hG₀⟩ := exists_isTwinFreeGraph_fin (by omega : n ≠ 2) (by omega : n ≠ 3)
  rw [minMaxKPartitionLocatingPower_def]
  refine le_csInf ⟨maxKPartitionLocatingPower G₀ n, G₀, hG₀, rfl⟩ ?_
  rintro m ⟨G, hG, rfl⟩
  have hbot_eq : maxKPartitionLocatingPower G n = G.finpartitionLocatingPower ⊥ := by
    simpa only [Fintype.card_fin] using
      maxKPartitionLocatingPower_card_eq_finpartitionLocatingPower_bot G
  have hbot := hG.two_mul_card_sub_one_le_finpartitionLocatingPower_bot
    (by simpa only [Fintype.card_fin] using (by omega : 2 ≤ n))
  rw [Fintype.card_fin] at hbot; omega

private lemma finpartitionLocatingPower_bot_eq_two_mul_sub_one_of_extremal
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTwinFreeGraph) (hn : 2 ≤ Fintype.card V) {v : V}
    (hv : G.degree v = 0 ∨ G.degree v = Fintype.card V - 1) :
    G.finpartitionLocatingPower ⊥ = 2 * Fintype.card V - 1 := by
  have hbot := G.finpartitionLocatingPower_bot hn
  have hle := hG.card_filter_degree_zero_or_pred_le_one hn
  have hpos : 1 ≤ #(Finset.univ.filter fun u : V ↦
      G.degree u = 0 ∨ G.degree u = Fintype.card V - 1) :=
    Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  omega

/-- For `n ≥ 5`, the disjoint union `K_1 ⊕ P_{n-1}` is twin-free. -/
theorem isTwinFreeGraph_unit_sum_pathGraph {n : ℕ} (hn : 5 ≤ n) :
    ((⊥ : SimpleGraph Unit) ⊕g pathGraph (n - 1)).IsTwinFreeGraph :=
  isTwinFreeGraph_sum_bot_of_subsingleton (isTwinFreeGraph_pathGraph (by omega))
    (neighborSet_pathGraph_nonempty (by omega))

/-- For `n ≥ 5`, the disjoint union `K_1 ⊕ P_{n-1}` has singleton-partition locating power
`2 * n - 1`. -/
theorem finpartitionLocatingPower_bot_unit_sum_pathGraph {n : ℕ} (hn : 5 ≤ n) :
    ((⊥ : SimpleGraph Unit) ⊕g pathGraph (n - 1)).finpartitionLocatingPower ⊥ = 2 * n - 1 := by
  classical
  let G : SimpleGraph (Unit ⊕ Fin (n - 1)) := (⊥ : SimpleGraph Unit) ⊕g pathGraph (n - 1)
  have hcard : Fintype.card (Unit ⊕ Fin (n - 1)) = n := by simp; omega
  have hdeg0 : G.degree (Sum.inl ()) = 0 := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; rw [mem_neighborFinset] at hx
    rcases x with u | w <;> simp [G] at hx
  exact (finpartitionLocatingPower_bot_eq_two_mul_sub_one_of_extremal
    (isTwinFreeGraph_unit_sum_pathGraph hn) (by omega) (Or.inl (by convert hdeg0))).trans
    (by rw [hcard])

/-- For every `n`, the join `K_1 ∨ (P_{n-1})ᶜ` is connected. -/
theorem connected_unit_join_compl_pathGraph (n : ℕ) :
    ((⊤ : SimpleGraph Unit).join (pathGraph (n - 1))ᶜ).Connected := by
  let G : SimpleGraph (Unit ⊕ Fin (n - 1)) := (⊤ : SimpleGraph Unit).join (pathGraph (n - 1))ᶜ
  have hr : ∀ x : Unit ⊕ Fin (n - 1), G.Reachable (Sum.inl ()) x := fun x ↦ by
    rcases x with ⟨⟩ | w
    · exact Reachable.refl _
    · exact (join_adj_inl_inr () w).reachable
  exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩

/-- For `n ≥ 5`, the connected join `K_1 ∨ (P_{n-1})ᶜ` is twin-free. -/
theorem isTwinFreeGraph_unit_join_compl_pathGraph {n : ℕ} (hn : 5 ≤ n) :
    ((⊤ : SimpleGraph Unit).join (pathGraph (n - 1))ᶜ).IsTwinFreeGraph := by
  refine isTwinFreeGraph_join_top_of_subsingleton
    (isTwinFreeGraph_compl_iff.mpr (isTwinFreeGraph_pathGraph (by omega))) fun w heq ↦ ?_
  obtain ⟨z, hz⟩ := neighborSet_pathGraph_nonempty (by omega : 2 ≤ n - 1) w
  have hmem : z ∈ (pathGraph (n - 1))ᶜ.closedNeighborSet w := heq ▸ Set.mem_univ z
  rw [mem_closedNeighborSet, compl_adj] at hmem
  rcases hmem with rfl | ⟨_, hnadj⟩
  · exact (pathGraph (n - 1)).ne_of_adj hz rfl
  · exact hnadj hz

/-- For `n ≥ 5`, the connected twin-free graph `K_1 ∨ (P_{n-1})ᶜ` has singleton-partition locating
power `2 * n - 1`. -/
theorem finpartitionLocatingPower_bot_unit_join_compl_pathGraph {n : ℕ} (hn : 5 ≤ n) :
    ((⊤ : SimpleGraph Unit).join (pathGraph (n - 1))ᶜ).finpartitionLocatingPower ⊥ =
      2 * n - 1 := by
  classical
  let G : SimpleGraph (Unit ⊕ Fin (n - 1)) := (⊤ : SimpleGraph Unit).join (pathGraph (n - 1))ᶜ
  have hcard : Fintype.card (Unit ⊕ Fin (n - 1)) = n := by simp; omega
  have hnbr : G.neighborFinset (Sum.inl ()) = Finset.univ.erase (Sum.inl ()) := by
    ext x; rw [mem_neighborFinset, Finset.mem_erase]
    rcases x with u | w
    · simp [G, Subsingleton.elim u ()]
    · simp [G]
  have hdeg : G.degree (Sum.inl ()) = Fintype.card (Unit ⊕ Fin (n - 1)) - 1 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  exact (finpartitionLocatingPower_bot_eq_two_mul_sub_one_of_extremal
    (isTwinFreeGraph_unit_join_compl_pathGraph hn) (by omega) (Or.inr (by convert hdeg))).trans
    (by rw [hcard])

private lemma maxKPartitionLocatingPower_comap_unit_sum {n : ℕ} (hn : 1 ≤ n)
    (G₀ : SimpleGraph (Unit ⊕ Fin (n - 1))) (e : Unit ⊕ Fin (n - 1) ≃ Fin n) :
    maxKPartitionLocatingPower (G₀.comap e.symm) n = G₀.finpartitionLocatingPower ⊥ := by
  have hcard : Fintype.card (Unit ⊕ Fin (n - 1)) = n := by simp; omega
  rw [← maxKPartitionLocatingPower_eq_of_iso (comapSymmIso G₀ e) n,
    congrArg (maxKPartitionLocatingPower G₀) hcard.symm,
    maxKPartitionLocatingPower_card_eq_finpartitionLocatingPower_bot]

/-- For every `n ≥ 5`, there exists a connected twin-free graph on `Fin n` (transported from
`K_1 ∨ (P_{n-1})ᶜ`) attaining `maxKPartitionLocatingPower G n = 2 * n - 1`. -/
theorem exists_connected_isTwinFreeGraph_maxKPartitionLocatingPower_eq {n : ℕ} (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ G.IsTwinFreeGraph ∧ maxKPartitionLocatingPower G n = 2 * n - 1 := by
  let G₀ : SimpleGraph (Unit ⊕ Fin (n - 1)) := (⊤ : SimpleGraph Unit).join (pathGraph (n - 1))ᶜ
  let e : Unit ⊕ Fin (n - 1) ≃ Fin n := Fintype.equivFinOfCardEq (by simp; omega)
  refine ⟨G₀.comap e.symm, { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨0, by omega⟩⟩ },
    (comapSymmIso G₀ e).isTwinFreeGraph_iff.mp (isTwinFreeGraph_unit_join_compl_pathGraph hn),
    (maxKPartitionLocatingPower_comap_unit_sum (by omega) G₀ e).trans
      (finpartitionLocatingPower_bot_unit_join_compl_pathGraph hn)⟩
  obtain ⟨w⟩ := (connected_unit_join_compl_pathGraph n).preconnected (e.symm x) (e.symm y)
  exact ⟨(w.map (comapSymmIso G₀ e).toHom).copy (by change e (e.symm x) = x; simp)
    (by change e (e.symm y) = y; simp)⟩

/-- **Section 3 identity**: for every `n ≥ 5`, $s_n(n) = 2n - 1$ (attained by both the
disconnected graph `K_1 ⊕ P_{n-1}` and the connected graph `K_1 ∨ (P_{n-1})ᶜ`). -/
theorem minMaxKPartitionLocatingPower_self_eq_two_mul_sub_one {n : ℕ} (hn : 5 ≤ n) :
    minMaxKPartitionLocatingPower n n = 2 * n - 1 := by
  refine le_antisymm ?_ (two_mul_n_sub_one_le_minMaxKPartitionLocatingPower_self (by omega))
  let G₀ : SimpleGraph (Unit ⊕ Fin (n - 1)) := (⊥ : SimpleGraph Unit) ⊕g pathGraph (n - 1)
  let e : Unit ⊕ Fin (n - 1) ≃ Fin n := Fintype.equivFinOfCardEq (by simp; omega)
  rw [minMaxKPartitionLocatingPower_def]
  exact Nat.sInf_le (Set.mem_ofPred_eq.mpr ⟨G₀.comap e.symm,
    (comapSymmIso G₀ e).isTwinFreeGraph_iff.mp (isTwinFreeGraph_unit_sum_pathGraph hn),
    (maxKPartitionLocatingPower_comap_unit_sum (by omega) G₀ e).trans
      (finpartitionLocatingPower_bot_unit_sum_pathGraph hn)⟩)

/-- **Small-order counterexample at `n = 4`**: $s_4(4) = 8 \ne 2 \cdot 4 - 1 = 7$, because every
`4`-vertex twin-free graph has no isolated or universal vertices. -/
theorem minMaxKPartitionLocatingPower_four_four_eq_eight :
    minMaxKPartitionLocatingPower 4 4 = 8 := by
  have h8 : ∀ G : SimpleGraph (Fin 4),
      G.IsTwinFreeGraph → maxKPartitionLocatingPower G 4 = 8 := fun G hG ↦ by
    have hbot : maxKPartitionLocatingPower G 4 = G.finpartitionLocatingPower ⊥ := by
      simpa only [Fintype.card_fin] using
        maxKPartitionLocatingPower_card_eq_finpartitionLocatingPower_bot G
    exact hbot.trans
      (hG.finpartitionLocatingPower_bot_eq_eight_of_card_eq_four (Fintype.card_fin 4))
  have hset :
      {m | ∃ G : SimpleGraph (Fin 4),
        G.IsTwinFreeGraph ∧ maxKPartitionLocatingPower G 4 = m} = {8} := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨G, hG, hm⟩ ↦ hm ▸ h8 G hG, fun hm ↦
      ⟨pathGraph 4, isTwinFreeGraph_pathGraph le_rfl,
        hm.symm ▸ h8 (pathGraph 4) (isTwinFreeGraph_pathGraph le_rfl)⟩⟩
  rw [minMaxKPartitionLocatingPower_def, hset, csInf_singleton]

/-- **Small-order counterexample at `n = 1`**: $s_1(1) = 0 \ne 2 \cdot 1 - 1 = 1$. -/
theorem minMaxKPartitionLocatingPower_one_one_eq_zero :
    minMaxKPartitionLocatingPower 1 1 = 0 := by
  have hle := minMaxKPartitionLocatingPower_le (k := 1) (n := 1) (by decide) (by decide)
  omega

/-- On `n = 2` vertices, $s_2(2) = 0$ (vacuous infimum, no twin-free graph exists). -/
@[simp]
theorem minMaxKPartitionLocatingPower_two_two_eq_zero :
    minMaxKPartitionLocatingPower 2 2 = 0 :=
  sInf_twinFree_eq_zero _ not_exists_isTwinFreeGraph_fin_two

/-- On `n = 3` vertices, $s_3(3) = 0$ (vacuous infimum, no twin-free graph exists). -/
@[simp]
theorem minMaxKPartitionLocatingPower_three_three_eq_zero :
    minMaxKPartitionLocatingPower 3 3 = 0 :=
  sInf_twinFree_eq_zero _ not_exists_isTwinFreeGraph_fin_three

end DiscretePartitionValues

/-! ### 4. Maximum Order Over `2 ≤ k ≤ n` and Linear Growth Question -/

section MaxOrderQuestion

/-- The maximum of $s_k(n)$ over `2 ≤ k ≤ n` ($\max_{2 \le k \le n} s_k(n)$ in Section 3,
returning `0` when `n ≤ 1` and on the vacuous twin-free orders `n = 2, 3`). -/
noncomputable def maxMinMaxKPartitionLocatingPower (n : ℕ) : ℕ :=
  (Finset.Icc 2 n).sup fun k ↦ minMaxKPartitionLocatingPower k n

theorem maxMinMaxKPartitionLocatingPower_def (n : ℕ) :
    maxMinMaxKPartitionLocatingPower n =
      (Finset.Icc 2 n).sup fun k ↦ minMaxKPartitionLocatingPower k n := by rfl

/-- For every `2 ≤ k ≤ n`, `minMaxKPartitionLocatingPower k n` is bounded above by
`maxMinMaxKPartitionLocatingPower n`. -/
theorem minMaxKPartitionLocatingPower_le_maxMinMaxKPartitionLocatingPower {k n : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ n) :
    minMaxKPartitionLocatingPower k n ≤ maxMinMaxKPartitionLocatingPower n := by
  rw [maxMinMaxKPartitionLocatingPower_def]
  exact Finset.le_sup (f := fun k ↦ minMaxKPartitionLocatingPower k n)
    (Finset.mem_Icc.mpr ⟨hk2, hkn⟩)

/-- Whenever `2 ≤ n`, the maximum `maxMinMaxKPartitionLocatingPower n` is attained at some
`k ∈ Finset.Icc 2 n`. -/
theorem exists_mem_Icc_minMaxKPartitionLocatingPower_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ k ∈ Finset.Icc 2 n,
      minMaxKPartitionLocatingPower k n = maxMinMaxKPartitionLocatingPower n := by
  obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Icc 2 n)
    (Finset.nonempty_Icc.mpr hn) (fun k ↦ minMaxKPartitionLocatingPower k n)
  exact ⟨k, hk, hsup.symm⟩

/-- For every `n ≥ 4`, `2 * n - 1 ≤ maxMinMaxKPartitionLocatingPower n`. -/
theorem two_mul_sub_one_le_maxMinMaxKPartitionLocatingPower {n : ℕ} (hn : 4 ≤ n) :
    2 * n - 1 ≤ maxMinMaxKPartitionLocatingPower n :=
  (two_mul_n_sub_one_le_minMaxKPartitionLocatingPower_self hn).trans
    (minMaxKPartitionLocatingPower_le_maxMinMaxKPartitionLocatingPower (by omega) le_rfl)

/-- Universal quadratic upper bound: `maxMinMaxKPartitionLocatingPower n ≤ (n - 1) * n` for all
`n : ℕ`. -/
theorem maxMinMaxKPartitionLocatingPower_le (n : ℕ) :
    maxMinMaxKPartitionLocatingPower n ≤ (n - 1) * n := by
  rw [maxMinMaxKPartitionLocatingPower_def]
  refine Finset.sup_le fun k hk ↦ ?_
  obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases hn2 : n = 2
  · subst hn2
    rw [minMaxKPartitionLocatingPower_def,
      sInf_twinFree_eq_zero _ not_exists_isTwinFreeGraph_fin_two]
    exact Nat.zero_le _
  · by_cases hn3 : n = 3
    · subst hn3
      rw [minMaxKPartitionLocatingPower_def,
        sInf_twinFree_eq_zero _ not_exists_isTwinFreeGraph_fin_three]
      exact Nat.zero_le _
    · exact (minMaxKPartitionLocatingPower_le hn2 hn3).trans (Nat.mul_le_mul_right n (by omega))

/-- For `n ≤ 1`, `Finset.Icc 2 n` is empty, so `maxMinMaxKPartitionLocatingPower n = 0`. -/
theorem maxMinMaxKPartitionLocatingPower_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) :
    maxMinMaxKPartitionLocatingPower n = 0 := by
  rw [maxMinMaxKPartitionLocatingPower_def, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ n),
    Finset.sup_empty]
  rfl

/-- On `n = 2` vertices, `maxMinMaxKPartitionLocatingPower 2 = 0` (vacuous infimum). -/
@[simp]
theorem maxMinMaxKPartitionLocatingPower_two_eq_zero :
    maxMinMaxKPartitionLocatingPower 2 = 0 := by
  rw [maxMinMaxKPartitionLocatingPower_def]
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Nat.zero_le _)
  rw [minMaxKPartitionLocatingPower_def, sInf_twinFree_eq_zero _ not_exists_isTwinFreeGraph_fin_two]

/-- On `n = 3` vertices, `maxMinMaxKPartitionLocatingPower 3 = 0` (vacuous infimum). -/
@[simp]
theorem maxMinMaxKPartitionLocatingPower_three_eq_zero :
    maxMinMaxKPartitionLocatingPower 3 = 0 := by
  rw [maxMinMaxKPartitionLocatingPower_def]
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Nat.zero_le _)
  rw [minMaxKPartitionLocatingPower_def,
    sInf_twinFree_eq_zero _ not_exists_isTwinFreeGraph_fin_three]

/-- Exact value at `n = 4`: `maxMinMaxKPartitionLocatingPower 4 = 8`. -/
theorem maxMinMaxKPartitionLocatingPower_four_eq_eight :
    maxMinMaxKPartitionLocatingPower 4 = 8 := by
  refine le_antisymm ?_ ?_
  · rw [maxMinMaxKPartitionLocatingPower_def]
    refine Finset.sup_le fun k hk ↦ ?_
    obtain ⟨hk2, hk4⟩ := Finset.mem_Icc.mp hk
    have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exact (minMaxKPartitionLocatingPower_le (k := 2) (n := 4) (by decide) (by decide)).trans
        (by decide)
    · exact (minMaxKPartitionLocatingPower_le (k := 3) (n := 4) (by decide) (by decide)).trans
        (by decide)
    · exact minMaxKPartitionLocatingPower_four_four_eq_eight.le
  · calc
      8 = minMaxKPartitionLocatingPower 4 4 :=
        minMaxKPartitionLocatingPower_four_four_eq_eight.symm
      _ ≤ maxMinMaxKPartitionLocatingPower 4 :=
        minMaxKPartitionLocatingPower_le_maxMinMaxKPartitionLocatingPower (by decide) le_rfl

/-- **Section 3 linear-growth question**: is $\max_{2 \le k \le n} s_k(n)$ linearly bounded in
`n`, i.e., `∃ C : ℕ, ∀ n : ℕ, maxMinMaxKPartitionLocatingPower n ≤ C * n`? -/
def MaxMinMaxKPartitionLocatingPowerLinear : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, maxMinMaxKPartitionLocatingPower n ≤ C * n

theorem maxMinMaxKPartitionLocatingPowerLinear_def :
    MaxMinMaxKPartitionLocatingPowerLinear =
      ∃ C : ℕ, ∀ n : ℕ, maxMinMaxKPartitionLocatingPower n ≤ C * n := by rfl

@[simp, grind =]
theorem maxMinMaxKPartitionLocatingPowerLinear_iff :
    MaxMinMaxKPartitionLocatingPowerLinear ↔
      ∃ C : ℕ, ∀ n : ℕ, maxMinMaxKPartitionLocatingPower n ≤ C * n :=
  Iff.rfl

/-- Global linearity (`∀ n`) is equivalent to asymptotic linearity (`∀ n ≥ N₀`). -/
theorem maxMinMaxKPartitionLocatingPowerLinear_iff_asymptotic :
    MaxMinMaxKPartitionLocatingPowerLinear ↔
      ∃ C N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → maxMinMaxKPartitionLocatingPower n ≤ C * n := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, 0, fun n _ ↦ hC n⟩, ?_⟩
  rintro ⟨C, N₀, hCN⟩
  refine ⟨max C (N₀ - 1), fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hCN n hn).trans (Nat.mul_le_mul_right n (le_max_left _ _))
  · exact (maxMinMaxKPartitionLocatingPower_le n).trans
      (Nat.mul_le_mul_right n ((by omega : n - 1 ≤ N₀ - 1).trans (le_max_right _ _)))

/-- Since `2 * n - 1 ≤ maxMinMaxKPartitionLocatingPower n` for `n ≥ 4`, linear upper growth yields
`Θ(n)` order (`n ≤ maxMinMaxKPartitionLocatingPower n ≤ C * n` for all `n ≥ 4`). -/
theorem maxMinMaxKPartitionLocatingPowerLinear_implies_theta
    (h : MaxMinMaxKPartitionLocatingPowerLinear) :
    ∃ C : ℕ, ∀ n : ℕ, 4 ≤ n →
      n ≤ maxMinMaxKPartitionLocatingPower n ∧ maxMinMaxKPartitionLocatingPower n ≤ C * n := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n hn ↦ ⟨?_, hC n⟩⟩
  have hlow := two_mul_sub_one_le_maxMinMaxKPartitionLocatingPower hn
  omega

/-- Unbounded linear ratio characterization: `¬ MaxMinMaxKPartitionLocatingPowerLinear` holds iff
for every `C : ℕ` there is some `n : ℕ` with `C * n < maxMinMaxKPartitionLocatingPower n`. -/
theorem not_maxMinMaxKPartitionLocatingPowerLinear_iff :
    ¬ MaxMinMaxKPartitionLocatingPowerLinear ↔
      ∀ C : ℕ, ∃ n : ℕ, C * n < maxMinMaxKPartitionLocatingPower n := by
  rw [maxMinMaxKPartitionLocatingPowerLinear_iff]
  push Not
  rfl

/-- **Section 3 strict superlinear-growth question**: does $\max_{2 \le k \le n} s_k(n)$ grow
strictly superlinearly ($\omega(n)$), i.e., `∀ C : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, C * n < ...`? -/
def MaxMinMaxKPartitionLocatingPowerSuperlinear : Prop :=
  ∀ C : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → C * n < maxMinMaxKPartitionLocatingPower n

theorem maxMinMaxKPartitionLocatingPowerSuperlinear_def :
    MaxMinMaxKPartitionLocatingPowerSuperlinear =
      ∀ C : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ,
        N₀ ≤ n → C * n < maxMinMaxKPartitionLocatingPower n := by
  rfl

@[simp, grind =]
theorem maxMinMaxKPartitionLocatingPowerSuperlinear_iff :
    MaxMinMaxKPartitionLocatingPowerSuperlinear ↔
      ∀ C : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ,
        N₀ ≤ n → C * n < maxMinMaxKPartitionLocatingPower n :=
  Iff.rfl

/-- Strict superlinear growth implies `¬ MaxMinMaxKPartitionLocatingPowerLinear`. -/
theorem not_maxMinMaxKPartitionLocatingPowerLinear_of_superlinear
    (h : MaxMinMaxKPartitionLocatingPowerSuperlinear) :
    ¬ MaxMinMaxKPartitionLocatingPowerLinear :=
  not_maxMinMaxKPartitionLocatingPowerLinear_iff.mpr fun C ↦ by
    obtain ⟨N₀, hN₀⟩ := h C
    exact ⟨N₀, hN₀ N₀ le_rfl⟩

end MaxOrderQuestion

end Papers.arxiv_2405_18162
