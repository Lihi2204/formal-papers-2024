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

public import Papers.arxiv_2405_18162.GoodDecomposition
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Greedy Class Separation, the Four Locating Bounds, and the $5n/8$ Theorem

Formalization under standard Lean axioms of Claims 2.4 and 2.5, Equations (2.1)–(2.4), the
combining linear bounds $2L(G) \le n + 2k - 1$ and $3L(G) \le 2n - k$, Remark 1.3
($L(G) \le \lfloor (5n - 1)/8 \rfloor$), Theorem 1.2 ($LD(G) \le \lceil 5n/8 \rceil$), and the
comparison with Conjecture 1.1 from Sections 1 and 2 (`lines 62–71`, `211–274`) of Nicolas
Bousquet, Quentin Chuet, Victor Falgas–Ravry, Amaury Jacques, and Laure Morelle, *A note on
locating-dominating sets in twin-free graphs* (`rev.tex`,
`arXiv:2405.18162v2`).

## Main declarations

- **Greedy class separation (Claim 2.4) and $k = 0$ boundary**:
  `exists_subset_goodNontrivialPart_locatingPartition_eq`,
  `exists_subset_goodNontrivialPart_locatingPartition_eq_nat`,
  `not_exists_subset_zcard_le_pred_pathGraph_four`.
- **Locating union $W = A' \cup Z \cup R_B \cup C$ (Claim 2.5)**:
  `compl_union_goodDualNontrivialVertices`,
  `IsGoodLocatingSet.isLocatingSet_union_goodDualNontrivialVertices`.
- **Equations (2.1)–(2.4) and linear bounds**:
  `ncard_union_goodNontrivialPart_sdiff`, `locatingNumber_le_eq1`,
  `ncard_goodNontrivialPart_union_goodTrivialPart`, `locatingNumber_le_eq2`,
  `ncard_self_union_goodTrivialPart`, `locatingNumber_le_eq3`,
  `ncard_union_goodDualNontrivialVertices_le`, `locatingNumber_le_eq4`,
  `locatingNumber_le_eq4_int`, `two_mul_locatingNumber_le_add_two_mul_count_sub_one`,
  `three_mul_locatingNumber_le_two_mul_card_sub_count`, `not_eq4_pathGraph_four`,
  `not_two_mul_locatingNumber_le_pathGraph_four`.
- **Remark 1.3, Theorem 1.2, and Conjecture 1.1**:
  `eight_mul_locatingNumber_le_five_mul_card_sub_one`,
  `locatingNumber_le_five_mul_sub_one_div_eight`,
  `locatingNumber_le_floor_five_mul_sub_one_div_eight`,
  `exists_isLocatingSet_card_le_floor_five_mul_sub_one_div_eight`,
  `not_locatingNumber_le_floor_empty`,
  `locatingDominationNumber_le_five_mul_add_seven_div_eight`,
  `locatingDominationNumber_le_ceil_five_eighths`,
  `exists_isLocatingDominatingSet_card_le_ceil_five_eighths`,
  `locatingDominationNumber_le_ceil_five_eighths_of_locationDominationBoundFor`,
  `locatingDominationNumber_le_ceil_five_eighths_of_conjecture`,
  `unit_sum_pathGraph_four_refutes_unrestricted_satisfies_main`.

## Source correspondence

Read against `rev.tex` (`lines 62–71`, `211–274`):
- `\label{claim: separate k classes with at most k-1 vertices}` (Claim 2.4, `lines 211–223`):
  `exists_subset_goodNontrivialPart_locatingPartition_eq` (with explicit $1 \le k$ hypothesis),
  `exists_subset_goodNontrivialPart_locatingPartition_eq_nat`, and the $k = 0$ counterexample
  `not_exists_subset_zcard_le_pred_pathGraph_four` on `pathGraph 4` with `A = {0, 3}`.
- `\label{claim: union o A, B', C and Z locating}` (Claim 2.5, `lines 231–246`):
  `compl_union_goodDualNontrivialVertices` and
  `IsGoodLocatingSet.isLocatingSet_union_goodDualNontrivialVertices`.
- `\label{eq1}`–`\label{eq4}` and `2L \le n + 2k - 1`, `3L \le 2n - k` (`lines 247–269`):
  `locatingNumber_le_eq1`, `locatingNumber_le_eq2`, `locatingNumber_le_eq3`,
  `locatingNumber_le_eq4`, `locatingNumber_le_eq4_int`,
  `two_mul_locatingNumber_le_add_two_mul_count_sub_one`,
  `three_mul_locatingNumber_le_two_mul_card_sub_count`, plus $k = 0$ counterexamples
  `not_eq4_pathGraph_four` and `not_two_mul_locatingNumber_le_pathGraph_four`.
- `\label{rem: actual result}` (Remark 1.3, `lines 69–71`, `258–274`):
  `locatingNumber_le_five_mul_sub_one_div_eight`,
  `locatingNumber_le_floor_five_mul_sub_one_div_eight`,
  `exists_isLocatingSet_card_le_floor_five_mul_sub_one_div_eight`, and the empty-graph boundary
  `not_locatingNumber_le_floor_empty`.
- `\label{theorem: main}` (Theorem 1.2, `lines 66–68`, `274`):
  `locatingDominationNumber_le_five_mul_add_seven_div_eight`,
  `locatingDominationNumber_le_ceil_five_eighths`,
  `exists_isLocatingDominatingSet_card_le_ceil_five_eighths`.
- `\label{conjecture: loc dom}` (Conjecture 1.1, `lines 62–64`):
  `locatingDominationNumber_le_ceil_five_eighths_of_locationDominationBoundFor`,
  `locatingDominationNumber_le_ceil_five_eighths_of_conjecture`,
  `unit_sum_pathGraph_four_refutes_unrestricted_satisfies_main`, and
  `SimpleGraph.not_unrestrictedLocationDominationConjecture`.
- For boundary conditions and small-case notes (Conjecture 1.1, Claim 2.4 / Equation (2.4) at
  `k = 0`, and Remark 1.3 at `n = 0`), see `Papers/arxiv_2405_18162/README.md` (`Formalization
  Notes`).
-/

public section

namespace Papers.arxiv_2405_18162

open SimpleGraph

/-! ### 1. Greedy Separation of the `k` Nontrivial Classes (Claim 2.4) -/

section Claim24

variable {V : Type*}

/-- Unconditional `ℕ`-truncated form of **Claim 2.4**: for every subset `A`, there exists `Z ⊆ A`
with `Z.ncard ≤ goodNontrivialCount G A - 1` inducing the same partition of
`goodNontrivialPart G A` as `A`. -/
theorem exists_subset_goodNontrivialPart_locatingPartition_eq_nat [Fintype V] (G : SimpleGraph V)
    (A : Set V) :
    ∃ Z ⊆ A,
      Z.ncard ≤ goodNontrivialCount G A - 1 ∧
      G.locatingPartition Z (goodNontrivialPart G A) =
        G.locatingPartition A (goodNontrivialPart G A) ∧
      (G.locatingPartition Z (goodNontrivialPart G A)).ncard = goodNontrivialCount G A := by
  obtain ⟨Z, hZA, hcard, hpart⟩ :=
    G.exists_subset_ncard_le_pred_locatingPartition_eq A (goodNontrivialPart G A)
  rw [ncard_locatingPartition_goodNontrivialPart] at hcard
  refine ⟨Z, hZA, hcard, hpart, ?_⟩
  rw [hpart, ncard_locatingPartition_goodNontrivialPart]

/-- **Claim 2.4**: whenever `1 ≤ goodNontrivialCount G A` (equivalently, `goodNontrivialPart G A`
is nonempty), there exists `Z ⊆ A` with `Z.ncard ≤ goodNontrivialCount G A - 1` (and
`(Z.ncard : ℤ) ≤ (goodNontrivialCount G A : ℤ) - 1`) such that the `Z`-partition of
`goodNontrivialPart G A` coincides with its `A`-partition and has `goodNontrivialCount G A`
classes. -/
theorem exists_subset_goodNontrivialPart_locatingPartition_eq [Fintype V] (G : SimpleGraph V)
    {A : Set V} (hk : 1 ≤ goodNontrivialCount G A) :
    ∃ Z ⊆ A,
      Z.ncard ≤ goodNontrivialCount G A - 1 ∧
      (Z.ncard : ℤ) ≤ (goodNontrivialCount G A : ℤ) - 1 ∧
      G.locatingPartition Z (goodNontrivialPart G A) =
        G.locatingPartition A (goodNontrivialPart G A) ∧
      (G.locatingPartition Z (goodNontrivialPart G A)).ncard = goodNontrivialCount G A := by
  have hne : (goodNontrivialPart G A).Nonempty :=
    goodNontrivialPart_nonempty_iff_one_le_goodNontrivialCount.mpr hk
  obtain ⟨Z, hZA, hzcard, hpart⟩ := G.exists_subset_zcard_le_pred_locatingPartition_eq A hne
  rw [ncard_locatingPartition_goodNontrivialPart] at hzcard
  refine ⟨Z, hZA, by omega, hzcard, hpart, ?_⟩
  rw [hpart, ncard_locatingPartition_goodNontrivialPart]

/-- Sharpness at `k = 0`: on `pathGraph 4`, the good locating set `{0, 3}` has
`goodNontrivialCount = 0`, refuting the unguarded integer bound `|Z| ≤ k - 1` of Claim 2.4. -/
theorem not_exists_subset_zcard_le_pred_pathGraph_four :
    ¬ ∃ Z ⊆ ({0, 3} : Set (Fin 4)),
      (Z.ncard : ℤ) ≤ (goodNontrivialCount (pathGraph 4) ({0, 3} : Set (Fin 4)) : ℤ) - 1 := by
  rintro ⟨Z, -, hZ⟩
  rw [goodNontrivialCount_pathGraph_four_ends] at hZ
  omega

end Claim24

/-! ### 2. Locating Set `W = A' ∪ Z ∪ R_B ∪ C` (Claim 2.5) -/

section Claim25

variable {V : Type*}

private lemma not_locatingRel_of_locatingPartition_eq {G : SimpleGraph V} {A B Z : Set V}
    (hpart : G.locatingPartition Z B = G.locatingPartition A B) {b b' : V}
    (hb : b ∈ B) (hb' : b' ∈ B) (hnot : ¬ G.locatingRel A b b') :
    ¬ G.locatingRel Z b b' := by
  intro hrelZ
  have hU : G.locatingClass Z B b ∈ G.locatingPartition A B :=
    hpart ▸ locatingClass_mem_locatingPartition hb
  have hbU : b ∈ G.locatingClass Z B b := mem_locatingClass_self hb
  have hb'U : b' ∈ G.locatingClass Z B b := mem_locatingClass_iff.mpr ⟨hb', LocatingRel.symm hrelZ⟩
  exact hnot (locatingRel_of_mem_of_mem_locatingPartition hU hbU hb'U)

/-- Exact complement decomposition of `W = goodDualNontrivialVertices G A R_B ∪ Z ∪ R_B ∪ C`:
`Wᶜ = (A \ (A' ∪ Z)) ∪ (B \ R_B)` whenever `R_B` represents the nontrivial classes of `A` and
`Z ⊆ A`. -/
theorem compl_union_goodDualNontrivialVertices {G : SimpleGraph V} {A R_B Z : Set V}
    (hRB : IsGoodNontrivialRepSet G A R_B) (hZ_sub : Z ⊆ A) :
    (goodDualNontrivialVertices G A R_B ∪ Z ∪ R_B ∪ goodTrivialPart G A)ᶜ =
      (A \ (goodDualNontrivialVertices G A R_B ∪ Z)) ∪ (goodNontrivialPart G A \ R_B) := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or]
  constructor
  · rintro ⟨⟨⟨hxA', hxZ⟩, hxRB⟩, hxC⟩
    by_cases hxA : x ∈ A
    · exact Or.inl ⟨hxA, ⟨hxA', hxZ⟩⟩
    · have hxAc : x ∈ goodNontrivialPart G A ∪ goodTrivialPart G A :=
        goodNontrivialPart_union_goodTrivialPart.symm ▸ hxA
      exact Or.inr ⟨hxAc.resolve_right hxC, hxRB⟩
  · rintro (⟨hxA, hnot⟩ | ⟨hxB, hxRB⟩)
    · have hxB : x ∉ goodNontrivialPart G A :=
        fun h ↦ goodNontrivialPart_subset_compl h hxA
      have hxC : x ∉ goodTrivialPart G A :=
        fun h ↦ goodTrivialPart_subset_compl h hxA
      exact ⟨⟨⟨hnot.1, hnot.2⟩,
        fun h ↦ hxB (hRB.subset h)⟩, hxC⟩
    · have hxAc : x ∈ Aᶜ := goodNontrivialPart_subset_compl hxB
      have hxC : x ∉ goodTrivialPart G A :=
        fun hxC ↦ disjoint_goodNontrivialPart_goodTrivialPart.notMem_of_mem_left hxB hxC
      exact ⟨⟨⟨fun hxA' ↦ hxAc (goodDualNontrivialVertices_subset hxA'),
        fun hxZ ↦ hxAc (hZ_sub hxZ)⟩, hxRB⟩, hxC⟩

private lemma distinguishes_of_mem_sdiff_goodDual_union {G : SimpleGraph V} {A R_B : Set V}
    (hA_loc : G.IsLocatingSet Aᶜ) (hRB : IsGoodNontrivialRepSet G A R_B)
    {a a' : V} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a') :
    G.Distinguishes (R_B ∪ goodTrivialPart G A) a a' := by
  have hdistAc : G.Distinguishes Aᶜ a a' :=
    isLocatingSet_iff_distinguishes.mp hA_loc (fun h ↦ h ha) (fun h ↦ h ha') hne
  obtain ⟨w, hwAc, hw_adj⟩ := distinguishes_iff_exists.mp hdistAc
  obtain ⟨u, huD, huw⟩ := hRB.isLocatingRepSet_union_goodTrivialPart.exists_mem_locatingRel hwAc
  have hrel := locatingRel_iff.mp huw
  have h1 := Set.ext_iff.mp hrel a
  have h2 := Set.ext_iff.mp hrel a'
  simp only [Set.mem_inter_iff, mem_neighborSet, ha, ha', and_true] at h1 h2
  exact distinguishes_iff_exists.mpr ⟨u, huD, by rwa [h1, h2]⟩

private lemma distinguishes_goodDual_cross {G : SimpleGraph V} {A R_B : Set V}
    (hRB : IsGoodNontrivialRepSet G A R_B) {a b : V} (ha : a ∈ A)
    (haA' : a ∉ goodDualNontrivialVertices G A R_B) (hbB : b ∈ goodNontrivialPart G A)
    (hbRB : b ∉ R_B) :
    G.Distinguishes (R_B ∪ goodTrivialPart G A) a b := by
  let D : Set V := R_B ∪ goodTrivialPart G A
  have hD_sub : D ⊆ Aᶜ :=
    Set.union_subset (hRB.subset.trans goodNontrivialPart_subset_compl)
      goodTrivialPart_subset_compl
  have haDc : a ∈ Dᶜ := fun haD ↦ hD_sub haD ha
  have hbC : b ∉ goodTrivialPart G A :=
    fun hbC ↦ disjoint_goodNontrivialPart_goodTrivialPart.notMem_of_mem_left hbB hbC
  have hbDc : b ∈ Dᶜ := fun hbD ↦ Or.elim hbD hbRB hbC
  have hne : b ≠ a := fun hba ↦ goodNontrivialPart_subset_compl hbB (hba ▸ ha)
  have ha_not_nt : a ∉ goodNontrivialPart G D := fun h ↦
    haA' (goodDualNontrivialVertices_def G A R_B ▸ ⟨ha, h⟩)
  refine not_locatingRel_iff_distinguishes.mp fun hrel ↦ ha_not_nt ?_
  exact mem_goodNontrivialPart_iff.mpr ⟨haDc, b, hbDc, hne, hrel⟩

/-- **Claim 2.5**: for any twin-free finite graph `G`, good locating set `A`, nontrivial-class
representative set `R_B`, and `Z ⊆ A` matching the `A`-partition of `goodNontrivialPart G A`, the
union `A' ∪ Z ∪ R_B ∪ C` is a locating set of `G` (for all `k ≥ 0`). -/
theorem IsGoodLocatingSet.isLocatingSet_union_goodDualNontrivialVertices [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTwinFreeGraph) {A R_B Z : Set V}
    (hA : IsGoodLocatingSet G A) (hRB : IsGoodNontrivialRepSet G A R_B) (hZ_sub : Z ⊆ A)
    (hZ_part : G.locatingPartition Z (goodNontrivialPart G A) =
      G.locatingPartition A (goodNontrivialPart G A)) :
    G.IsLocatingSet (goodDualNontrivialVertices G A R_B ∪ Z ∪ R_B ∪ goodTrivialPart G A) := by
  let W : Set V := goodDualNontrivialVertices G A R_B ∪ Z ∪ R_B ∪ goodTrivialPart G A
  have hsub_D : R_B ∪ goodTrivialPart G A ⊆ W :=
    Set.union_subset (Set.subset_union_of_subset_left Set.subset_union_right _)
      Set.subset_union_right
  have hsub_Z : Z ⊆ W :=
    Set.subset_union_of_subset_left
      (Set.subset_union_of_subset_left Set.subset_union_right _) _
  have hsub_C : goodTrivialPart G A ⊆ W := Set.subset_union_right
  rw [isLocatingSet_iff_distinguishes]
  intro x hx y hy hxy
  have hcompl := Set.ext_iff.mp (compl_union_goodDualNontrivialVertices hRB hZ_sub)
  rcases (hcompl x).mp hx with ⟨hxA, hxnot⟩ | ⟨hxB, hxRB⟩ <;>
    rcases (hcompl y).mp hy with ⟨hyA, hynot⟩ | ⟨hyB, hyRB⟩
  · exact (distinguishes_of_mem_sdiff_goodDual_union hA.isLocatingSet_compl hRB hxA hyA hxy).mono
      hsub_D
  · exact (distinguishes_goodDual_cross hRB hxA (fun h ↦ hxnot (Or.inl h)) hyB hyRB).mono hsub_D
  · exact ((distinguishes_goodDual_cross hRB hyA (fun h ↦ hynot (Or.inl h)) hxB hxRB).mono
      hsub_D).symm
  · by_cases hrel : G.locatingRel A x y
    · exact (hA.distinguishes_goodTrivialPart_of_locatingRel hG hxB hyB hxy hrel).mono hsub_C
    · exact (not_locatingRel_iff_distinguishes.mp
        (not_locatingRel_of_locatingPartition_eq hZ_part hxB hyB hrel)).mono hsub_Z

end Claim25

/-! ### 3. Equations (2.1)–(2.4) and Linear Bounds -/

section FourBounds

variable {V : Type*}

private lemma locatingNumber_le_ncard_of_isLocatingSet [Fintype V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsLocatingSet S) : G.locatingNumber ≤ S.ncard := by
  classical
  exact (G.locatingNumber_le_of_isLocatingSet (S := S.toFinset)
    (by simpa only [Set.coe_toFinset] using hS)).trans_eq
    (Set.ncard_eq_toFinset_card' S).symm

/-- Exact cardinality identity for the locating set in Equation (2.1):
`|A ∪ (B \ R_B)| = (n - b - c) + (b - k) = n - c - k`. -/
theorem ncard_union_goodNontrivialPart_sdiff [Fintype V] {G : SimpleGraph V} {A R_B : Set V}
    (hRB : IsGoodNontrivialRepSet G A R_B) :
    (A ∪ (goodNontrivialPart G A \ R_B)).ncard =
      Fintype.card V - (goodTrivialPart G A).ncard - goodNontrivialCount G A := by
  have hdisj : Disjoint A (goodNontrivialPart G A \ R_B) :=
    Disjoint.mono_right (Set.sdiff_subset.trans goodNontrivialPart_subset_compl)
      disjoint_compl_right
  have hsum := ncard_add_ncard_goodParts G A
  have hk_le : goodNontrivialCount G A ≤ (goodNontrivialPart G A).ncard := by
    rw [← hRB.ncard_eq]
    exact Set.ncard_le_ncard hRB.subset
  rw [Set.ncard_union_eq hdisj, Set.ncard_sdiff hRB.subset, hRB.ncard_eq]
  omega

/-- **Equation (2.1)**: `G.locatingNumber ≤ Fintype.card V - |C| - k`. -/
theorem locatingNumber_le_eq1 [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hA : IsGoodLocatingSet G A) :
    G.locatingNumber ≤ Fintype.card V - (goodTrivialPart G A).ncard - goodNontrivialCount G A := by
  obtain ⟨R_B, hRB⟩ := exists_isGoodNontrivialRepSet G A
  exact (locatingNumber_le_ncard_of_isLocatingSet
    (hA.isLocatingSet_union_goodNontrivialPart_sdiff hRB)).trans_eq
    (ncard_union_goodNontrivialPart_sdiff hRB)

/-- Exact cardinality identity for the locating set in Equation (2.2): `|B ∪ C| = b + c`. -/
theorem ncard_goodNontrivialPart_union_goodTrivialPart [Finite V] (G : SimpleGraph V)
    (A : Set V) :
    (goodNontrivialPart G A ∪ goodTrivialPart G A).ncard =
      (goodNontrivialPart G A).ncard + (goodTrivialPart G A).ncard :=
  Set.ncard_union_eq disjoint_goodNontrivialPart_goodTrivialPart

/-- **Equation (2.2)**: `G.locatingNumber ≤ |B| + |C|`. -/
theorem locatingNumber_le_eq2 [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hA : IsGoodLocatingSet G A) :
    G.locatingNumber ≤ (goodNontrivialPart G A).ncard + (goodTrivialPart G A).ncard :=
  (locatingNumber_le_ncard_of_isLocatingSet
    hA.isLocatingSet_goodNontrivialPart_union_goodTrivialPart).trans_eq
    (ncard_goodNontrivialPart_union_goodTrivialPart G A)

/-- Exact cardinality identity for the locating set in Equation (2.3):
`|A ∪ C| = (n - b - c) + c = n - b`. -/
theorem ncard_self_union_goodTrivialPart [Fintype V] (G : SimpleGraph V) (A : Set V) :
    (A ∪ goodTrivialPart G A).ncard = Fintype.card V - (goodNontrivialPart G A).ncard := by
  have hdisj : Disjoint A (goodTrivialPart G A) :=
    Disjoint.mono_right goodTrivialPart_subset_compl disjoint_compl_right
  have hsum := ncard_add_ncard_goodParts G A
  rw [Set.ncard_union_eq hdisj]
  omega

/-- **Equation (2.3)**: `G.locatingNumber ≤ Fintype.card V - |B|`. -/
theorem locatingNumber_le_eq3 [Fintype V] {G : SimpleGraph V} (hG : G.IsTwinFreeGraph)
    {A : Set V} (hA : IsGoodLocatingSet G A) :
    G.locatingNumber ≤ Fintype.card V - (goodNontrivialPart G A).ncard :=
  (locatingNumber_le_ncard_of_isLocatingSet
    (hA.isLocatingSet_self_union_goodTrivialPart hG)).trans_eq
    (ncard_self_union_goodTrivialPart G A)

/-- Cardinality bound for the locating set in Equation (2.4) when `1 ≤ k` and `|Z| ≤ k - 1`:
`|A' ∪ Z ∪ R_B ∪ C| ≤ |C| + 3k - 1`. -/
theorem ncard_union_goodDualNontrivialVertices_le [Fintype V] {G : SimpleGraph V}
    {A R_B Z : Set V} (hA : IsGoodLocatingSet G A)
    (hkmax : ∀ A₂ : Set V, IsGoodLocatingSet G A₂ →
      goodNontrivialCount G A₂ ≤ goodNontrivialCount G A)
    (hRB : IsGoodNontrivialRepSet G A R_B) (hk : 1 ≤ goodNontrivialCount G A)
    (hZ_card : Z.ncard ≤ goodNontrivialCount G A - 1) :
    (goodDualNontrivialVertices G A R_B ∪ Z ∪ R_B ∪ goodTrivialPart G A).ncard ≤
      (goodTrivialPart G A).ncard + 3 * goodNontrivialCount G A - 1 := by
  have hA' : (goodDualNontrivialVertices G A R_B).ncard ≤ goodNontrivialCount G A :=
    hA.ncard_goodDualNontrivialVertices_le hkmax hRB
  have hR : R_B.ncard = goodNontrivialCount G A := hRB.ncard_eq
  have hu1 := Set.ncard_union_le (goodDualNontrivialVertices G A R_B ∪ Z ∪ R_B)
    (goodTrivialPart G A)
  have hu2 := Set.ncard_union_le (goodDualNontrivialVertices G A R_B ∪ Z) R_B
  have hu3 := Set.ncard_union_le (goodDualNontrivialVertices G A R_B) Z
  omega

/-- **Equation (2.4)**: assuming `1 ≤ goodNontrivialCount G A` and maximality of `k(A)`,
`G.locatingNumber ≤ |C| + 3 * k - 1`. -/
theorem locatingNumber_le_eq4 [Fintype V] {G : SimpleGraph V} (hG : G.IsTwinFreeGraph)
    {A : Set V} (hA : IsGoodLocatingSet G A)
    (hkmax : ∀ A₂ : Set V, IsGoodLocatingSet G A₂ →
      goodNontrivialCount G A₂ ≤ goodNontrivialCount G A)
    (hk : 1 ≤ goodNontrivialCount G A) :
    G.locatingNumber ≤ (goodTrivialPart G A).ncard + 3 * goodNontrivialCount G A - 1 := by
  obtain ⟨R_B, hRB⟩ := exists_isGoodNontrivialRepSet G A
  obtain ⟨Z, hZ_sub, hZ_card, _, hZ_part, _⟩ :=
    exists_subset_goodNontrivialPart_locatingPartition_eq G hk
  exact (locatingNumber_le_ncard_of_isLocatingSet
    (hA.isLocatingSet_union_goodDualNontrivialVertices hG hRB hZ_sub hZ_part)).trans
    (ncard_union_goodDualNontrivialVertices_le hA hkmax hRB hk hZ_card)

/-- Integer-cast version of **Equation (2.4)** for `1 ≤ goodNontrivialCount G A`. -/
theorem locatingNumber_le_eq4_int [Fintype V] {G : SimpleGraph V} (hG : G.IsTwinFreeGraph)
    {A : Set V} (hA : IsGoodLocatingSet G A)
    (hkmax : ∀ A₂ : Set V, IsGoodLocatingSet G A₂ →
      goodNontrivialCount G A₂ ≤ goodNontrivialCount G A)
    (hk : 1 ≤ goodNontrivialCount G A) :
    (G.locatingNumber : ℤ) ≤
      (goodTrivialPart G A).ncard + 3 * (goodNontrivialCount G A : ℤ) - 1 := by
  have h4 := locatingNumber_le_eq4 hG hA hkmax hk
  omega

/-- Adding Equations (2.1) and (2.4) yields `2 * L(G) ≤ n + 2 * k - 1` whenever `1 ≤ k`. -/
theorem two_mul_locatingNumber_le_add_two_mul_count_sub_one [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) {A : Set V} (hA : IsGoodLocatingSet G A)
    (hkmax : ∀ A₂ : Set V, IsGoodLocatingSet G A₂ →
      goodNontrivialCount G A₂ ≤ goodNontrivialCount G A)
    (hk : 1 ≤ goodNontrivialCount G A) :
    2 * G.locatingNumber ≤ Fintype.card V + 2 * goodNontrivialCount G A - 1 := by
  have h1 := locatingNumber_le_eq1 hA
  have h4 := locatingNumber_le_eq4 hG hA hkmax hk
  have hsum := ncard_add_ncard_goodParts G A
  have h2k := two_mul_goodNontrivialCount_le_ncard_goodNontrivialPart G A
  omega

/-- Adding Equations (2.1), (2.2), and (2.3) yields `3 * L(G) ≤ 2 * n - k` for all `k ≥ 0`. -/
theorem three_mul_locatingNumber_le_two_mul_card_sub_count [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) {A : Set V} (hA : IsGoodLocatingSet G A) :
    3 * G.locatingNumber ≤ 2 * Fintype.card V - goodNontrivialCount G A := by
  have h1 := locatingNumber_le_eq1 hA
  have h2 := locatingNumber_le_eq2 hA
  have h3 := locatingNumber_le_eq3 hG hA
  have hsum := ncard_add_ncard_goodParts G A
  have h2k := two_mul_goodNontrivialCount_le_ncard_goodNontrivialPart G A
  omega

private lemma goodTrivialPart_ncard_pathGraph_four_ends :
    (goodTrivialPart (pathGraph 4) ({0, 3} : Set (Fin 4))).ncard = 2 := by
  have hsum := ncard_add_ncard_goodParts (pathGraph 4) ({0, 3} : Set (Fin 4))
  have hb : goodNontrivialPart (pathGraph 4) ({0, 3} : Set (Fin 4)) = ∅ :=
    goodNontrivialPart_eq_empty_iff_goodNontrivialCount_eq_zero.mpr
      goodNontrivialCount_pathGraph_four_ends
  have ha : ({0, 3} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
  rw [hb, Set.ncard_empty, ha, Fintype.card_fin] at hsum
  omega

/-- Sharpness at `k = 0`: on `pathGraph 4` with good locating set `{0, 3}` (`k = 0`, `c = 2`,
`L = 2`), the integer bound of Equation (2.4) fails (`2 ≤ 2 + 0 - 1 = 1` is false). -/
theorem not_eq4_pathGraph_four :
    ¬ ((pathGraph 4).locatingNumber : ℤ) ≤
      ((goodTrivialPart (pathGraph 4) ({0, 3} : Set (Fin 4))).ncard : ℤ) +
        3 * (goodNontrivialCount (pathGraph 4) ({0, 3} : Set (Fin 4)) : ℤ) - 1 := by
  rw [locatingNumber_pathGraph_four, goodTrivialPart_ncard_pathGraph_four_ends,
    goodNontrivialCount_pathGraph_four_ends]
  omega

/-- Sharpness at `k = 0`: on `pathGraph 4` with good locating set `{0, 3}` (`n = 4`, `k = 0`,
`L = 2`), the unguarded bound `2 * L ≤ n + 2k - 1` fails (`4 ≤ 4 + 0 - 1 = 3` is false). -/
theorem not_two_mul_locatingNumber_le_pathGraph_four :
    ¬ 2 * ((pathGraph 4).locatingNumber : ℤ) ≤
      (Fintype.card (Fin 4) : ℤ) +
        2 * (goodNontrivialCount (pathGraph 4) ({0, 3} : Set (Fin 4)) : ℤ) - 1 := by
  rw [locatingNumber_pathGraph_four, goodNontrivialCount_pathGraph_four_ends, Fintype.card_fin]
  omega

end FourBounds

/-! ### 4. Remark 1.3, Theorem 1.2, and Conjecture 1.1 -/

section MainTheorem

variable {V : Type*}

/-- Core multiplicative inequality for **Remark 1.3**: every finite twin-free graph `G` satisfies
`8 * G.locatingNumber ≤ 5 * Fintype.card V - 1`. -/
theorem eight_mul_locatingNumber_le_five_mul_card_sub_one [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTwinFreeGraph) :
    8 * G.locatingNumber ≤ 5 * Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · have hL : G.locatingNumber = 0 := locatingNumber_of_subsingleton G
    omega
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    obtain ⟨A, hA, hkmax⟩ := exists_isGoodLocatingSet_forall_goodNontrivialCount_le G
    by_cases hk0 : goodNontrivialCount G A = 0
    · have hbp : G.HasLocatingBipartition := hasLocatingBipartition_iff.mpr
        ⟨A, goodNontrivialCount_eq_zero_iff_isLocatingSet.mp hk0, hA.isLocatingSet_compl⟩
      have h2L := hbp.two_mul_locatingNumber_le
      omega
    · have hk1 : 1 ≤ goodNontrivialCount G A := Nat.pos_of_ne_zero hk0
      have h2L := two_mul_locatingNumber_le_add_two_mul_count_sub_one hG hA hkmax hk1
      have h3L := three_mul_locatingNumber_le_two_mul_card_sub_count hG hA
      have hsum := ncard_add_ncard_goodParts G A
      have h2k := two_mul_goodNontrivialCount_le_ncard_goodNontrivialPart G A
      by_cases hkn : 8 * goodNontrivialCount G A ≤ Fintype.card V + 3
      · omega
      · omega

/-- **Remark 1.3** (`\label{rem: actual result}`, `ℕ` division form): every finite twin-free graph
`G` satisfies `G.locatingNumber ≤ (5 * Fintype.card V - 1) / 8`. -/
theorem locatingNumber_le_five_mul_sub_one_div_eight [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) : G.locatingNumber ≤ (5 * Fintype.card V - 1) / 8 :=
  (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mpr
    (by have h := eight_mul_locatingNumber_le_five_mul_card_sub_one hG; omega)

/-- **Remark 1.3** (`\label{rem: actual result}`, integer floor form): every nonempty finite
twin-free graph `G` satisfies `(G.locatingNumber : ℤ) ≤ ⌊(5 * (Fintype.card V : ℚ) - 1) / 8⌋`. -/
theorem locatingNumber_le_floor_five_mul_sub_one_div_eight [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsTwinFreeGraph) :
    (G.locatingNumber : ℤ) ≤ ⌊(5 * (Fintype.card V : ℚ) - 1) / 8⌋ := by
  have hpos : 1 ≤ 5 * Fintype.card V := by
    have := Fintype.card_pos (α := V)
    omega
  have hmul : (8 * G.locatingNumber : ℚ) ≤ (5 * Fintype.card V - 1 : ℕ) := by
    exact_mod_cast eight_mul_locatingNumber_le_five_mul_card_sub_one hG
  rw [Int.le_floor, Int.cast_natCast, le_div_iff₀ (by norm_num : (0 : ℚ) < 8), Nat.cast_sub hpos]
    at *
  push_cast at hmul ⊢
  nlinarith

/-- **Remark 1.3** (existential set form): every nonempty finite twin-free graph `G` contains a
locating set of cardinality at most `⌊(5 * |V| - 1) / 8⌋`. -/
theorem exists_isLocatingSet_card_le_floor_five_mul_sub_one_div_eight [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsTwinFreeGraph) :
    ∃ S : Finset V, G.IsLocatingSet (S : Set V) ∧
      (S.card : ℤ) ≤ ⌊(5 * (Fintype.card V : ℚ) - 1) / 8⌋ := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isLocatingSet_card_eq_locatingNumber
  exact ⟨S, hS, hcard ▸ locatingNumber_le_floor_five_mul_sub_one_div_eight hG⟩

/-- Sharpness of `[Nonempty V]` in `locatingNumber_le_floor_five_mul_sub_one_div_eight`: on
`Empty` (`n = 0`), `L = 0 > -1 = ⌊(5 * 0 - 1) / 8⌋`. -/
theorem not_locatingNumber_le_floor_empty (G : SimpleGraph Empty) :
    ¬ (G.locatingNumber : ℤ) ≤ ⌊(5 * (Fintype.card Empty : ℚ) - 1) / 8⌋ := by
  rw [locatingNumber_of_subsingleton, Fintype.card_empty, Int.le_floor]
  norm_num

/-- **Theorem 1.2** (`ℕ` division form): every finite twin-free graph `G` satisfies
`G.locatingDominationNumber ≤ (5 * Fintype.card V + 7) / 8`. -/
theorem locatingDominationNumber_le_five_mul_add_seven_div_eight [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) : G.locatingDominationNumber ≤ (5 * Fintype.card V + 7) / 8 := by
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · have hLD : G.locatingDominationNumber ≤ 0 := by
      simpa only [Fintype.card_eq_zero] using G.locatingDominationNumber_le_card
    simpa only [Fintype.card_eq_zero] using hLD
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hLD := G.locatingDominationNumber_le_locatingNumber_add_one
    have hL := eight_mul_locatingNumber_le_five_mul_card_sub_one hG
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mpr (by omega)

/-- **Theorem 1.2** (`\label{theorem: main}`): every finite twin-free graph `G` on `n` vertices
satisfies $LD(G) \le \lceil 5n / 8 \rceil$. -/
theorem locatingDominationNumber_le_ceil_five_eighths [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) :
    G.locatingDominationNumber ≤ ⌈(5 * (Fintype.card V : ℚ)) / 8⌉₊ := by
  have h1 : G.locatingDominationNumber * 8 ≤ 5 * Fintype.card V + 7 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mp
      (locatingDominationNumber_le_five_mul_add_seven_div_eight hG)
  have hceil : (5 * (Fintype.card V : ℚ)) / 8 ≤ (⌈(5 * (Fintype.card V : ℚ)) / 8⌉₊ : ℚ) :=
    Nat.le_ceil _
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 8)] at hceil
  have h2 : 5 * Fintype.card V ≤ ⌈(5 * (Fintype.card V : ℚ)) / 8⌉₊ * 8 := by
    exact_mod_cast hceil
  omega

/-- **Theorem 1.2** (existential set form): every finite twin-free graph `G` on `n` vertices
contains a locating-dominating set of cardinality at most `⌈5n / 8⌉`. -/
theorem exists_isLocatingDominatingSet_card_le_ceil_five_eighths [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) :
    ∃ S : Finset V, G.IsLocatingDominatingSet (S : Set V) ∧
      S.card ≤ ⌈(5 * (Fintype.card V : ℚ)) / 8⌉₊ := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isLocatingDominatingSet_card_eq_locatingDominationNumber
  exact ⟨S, hS, hcard ▸ locatingDominationNumber_le_ceil_five_eighths hG⟩

/-- Every graph satisfying `SimpleGraph.LocationDominationBoundFor` (`2 * LD(G) ≤ n`) also
satisfies the weaker bound `LD(G) ≤ ⌈5n / 8⌉`. -/
theorem locatingDominationNumber_le_ceil_five_eighths_of_locationDominationBoundFor [Fintype V]
    {G : SimpleGraph V} (h : G.LocationDominationBoundFor) :
    G.locatingDominationNumber ≤ ⌈(5 * (Fintype.card V : ℚ)) / 8⌉₊ := by
  rw [locationDominationBoundFor_iff] at h
  have hceil : (5 * (Fintype.card V : ℚ)) / 8 ≤ (⌈(5 * (Fintype.card V : ℚ)) / 8⌉₊ : ℚ) :=
    Nat.le_ceil _
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 8)] at hceil
  have h2 : 5 * Fintype.card V ≤ ⌈(5 * (Fintype.card V : ℚ)) / 8⌉₊ * 8 := by
    exact_mod_cast hceil
  omega

/-- Under `SimpleGraph.LocationDominationConjecture` (**Conjecture 1.1**), every finite twin-free
graph without isolated vertices satisfies `LD(G) ≤ ⌈5n / 8⌉`; Theorem 1.2 removes the
no-isolated-vertices assumption at the cost of the weaker `5n/8` constant. -/
theorem locatingDominationNumber_le_ceil_five_eighths_of_conjecture
    (hconj : LocationDominationConjecture) [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) (hiso : ∀ v, (G.neighborSet v).Nonempty) :
    G.locatingDominationNumber ≤ ⌈(5 * (Fintype.card V : ℚ)) / 8⌉₊ :=
  locatingDominationNumber_le_ceil_five_eighths_of_locationDominationBoundFor
    (hconj.apply hG hiso)

/-- The five-vertex twin-free graph `K_1 ⊕ P_4` refutes the isolate-free-omitted form of
Conjecture 1.1 (`SimpleGraph.not_unrestrictedLocationDominationConjecture`), while satisfying
Theorem 1.2 with `LD(K_1 ⊕ P_4) = 3 ≤ 4 = ⌈5 · 5 / 8⌉`. -/
theorem unit_sum_pathGraph_four_refutes_unrestricted_satisfies_main :
    ¬ UnrestrictedLocationDominationConjecture ∧
      ((⊥ : SimpleGraph Unit) ⊕g pathGraph 4).IsTwinFreeGraph ∧
      ¬ ((⊥ : SimpleGraph Unit) ⊕g pathGraph 4).LocationDominationBoundFor ∧
      ((⊥ : SimpleGraph Unit) ⊕g pathGraph 4).locatingDominationNumber ≤
        ⌈(5 * (Fintype.card (Unit ⊕ Fin 4) : ℚ)) / 8⌉₊ := by
  have htf : ((⊥ : SimpleGraph Unit) ⊕g pathGraph 4).IsTwinFreeGraph :=
    isTwinFreeGraph_sum_bot_of_subsingleton (isTwinFreeGraph_pathGraph (by omega))
      (neighborSet_pathGraph_nonempty (by omega))
  refine ⟨not_unrestrictedLocationDominationConjecture, htf, ?_,
    locatingDominationNumber_le_ceil_five_eighths htf⟩
  rw [locationDominationBoundFor_iff, locatingDominationNumber_unit_sum_pathGraph_four]
  simp

end MainTheorem

end Papers.arxiv_2405_18162
