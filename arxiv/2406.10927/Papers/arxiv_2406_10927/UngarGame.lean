module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, "Ungar Games on
   the Young-Fibonacci and the Shifted Staircase Lattices", arXiv:2406.10927,
   https://arxiv.org/abs/2406.10927. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Remoteness
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Grade
public import Mathlib.Order.LatticeIntervals

import Mathlib.Data.Fintype.Order

/-!
# Ungar Moves and Ungar Games on Meet-Semilattices

This module formalizes the foundational order-theoretic and combinatorial game-theoretic definitions
from Sections 1 and 2 of Yunseo Choi and Katelyn Gan, *"Ungar Games on the Young-Fibonacci and the
Shifted Staircase Lattices"* (`arXiv:2406.10927v1`), under standard Lean axioms.

Given an element `v` of a meet-semilattice `L`, an *Ungar move* sends `v` to the meet of
`insert v T` for some subset `T` of `lowerCovers v = {w : L | w ⋖ v}`; the move is *trivial* when
`T = ∅` and *nontrivial* otherwise. In the *Ungar game* on `L`, Atniss and Eeta alternate making
nontrivial Ungar moves until the player with no nontrivial Ungar move loses. An element `v` is an
*Atniss win* if Atniss has a winning strategy on `[⊥, v]`, and an *Eeta win* otherwise.

## Main declarations

- `Papers.«arxiv-2406.10927».ncard_Icc_eq_two_iff_covBy`: `|[u, v]| = 2 ↔ u ⋖ v` on finite `[u, v]`.
- `Papers.«arxiv-2406.10927».lowerCovers`, `Papers.«arxiv-2406.10927».ungarMoves`: lower covers and
  Ungar moves `Ung(v)`, with binary-meet closure, nontrivial and `Finset.inf'` characterizations,
  and empty/singleton lower-cover specializations.
- `Papers.«arxiv-2406.10927».covBy_Iic_iff`, `Papers.«arxiv-2406.10927».mem_ungarMoves_Iic_iff`:
  invariance of covering and Ungar moves under restriction to principal ideals `Set.Iic v`.
- `Papers.«arxiv-2406.10927».ungarDigraph`, `Papers.«arxiv-2406.10927».IsAtnissWin`,
  `Papers.«arxiv-2406.10927».IsEetaWin`: the Ungar game digraph, Atniss wins, and Eeta wins on
  `[⊥, v]`, proved equivalent to P/N-positions on `Set.Iic v` and `ungarDigraph L`, with game
  recursions and `OrderIso` invariance.
- `Papers.«arxiv-2406.10927».atnissWins`, `Papers.«arxiv-2406.10927».eetaWins`,
  `Papers.«arxiv-2406.10927».atnissWinsRank`, `Papers.«arxiv-2406.10927».eetaWinsRank`: winning sets
  `𝐀(L)`, `𝐄(L)`, `𝐀_n(L)`, `𝐄_n(L)` with partition/disjointness lemmas and `Bool × Bool` witnesses.
- `Papers.«arxiv-2406.10927».GeneralLatticeFig1`,
  `Papers.«arxiv-2406.10927».fig1_not_a2_covBy_top`,
  `Papers.«arxiv-2406.10927».fig1_lowerCovers_top`,
  `Papers.«arxiv-2406.10927».fig1_lower_wins`,
  `Papers.«arxiv-2406.10927».fig1_isEetaWin_top`: the 7-element lattice from Figure 1
  (`\label{generallattice}`), proving `¬ (a2 ⋖ top)`, `lowerCovers top = {a3, a4}`, agreement with
  Figure 1's E/A labels on the six lower elements, and `IsEetaWin top`.

## Source correspondence

- `bjourdoc.tex`, Section 1 (lines 85–113, `\label{generallattice}`):
  Ungar moves, Ungar games, Atniss/Eeta wins on `[⊥, v]`, Figure 1, and `𝐀(L)`, `𝐄(L)`, `𝐀_n(L)`,
  `𝐄_n(L)`.
- `bjourdoc.tex`, Section 2 (`\label{prelims}`, lines 149–151):
  intervals `[u, v]`, `|[u, v]| = 2 ↔ u ⋖ v`, principal ideals, `⊥`, graded lattices, and `Ung(v)`.

## Formalization notes

In Figure 1 (`\label{generallattice}`, `bjourdoc.tex`, lines 89–113, `arXiv:2406.10927v1`), the
drawn poset contains a non-covering edge `(6.49, 13.65)--(7.41, 11.47)` between `a2` and `top` even
though `a2 < a3 < top` (`fig1_not_a2_covBy_top`), and `top` is colored red (`A`, Atniss win)
whereas `lowerCovers top = {a3, a4}` and `a3 ⊓ a4 = a1` are all Atniss wins, making `top` an Eeta
win (`fig1_isEetaWin_top`). Additionally, Section 3 (`bjourdoc.tex`, line 227) writes
`Ung(v) = {w}` when `lowerCovers v = {w}`, informally omitting the trivial move `v ∈ Ung(v)`
(cf. `Ung(v) \ {v}` on line 390); both `ungarMoves_of_lowerCovers_eq_singleton` and
`ungarMoves_sdiff_singleton_of_lowerCovers_eq_singleton` are provided below.
-/

@[expose] public section

namespace Papers.arxiv_2406_10927

/-! ### Covering relation and lower covers -/

/-- A finite closed interval `Set.Icc u v` has cardinality `2` if and only if `u ⋖ v`. -/
theorem ncard_Icc_eq_two_iff_covBy {L : Type*} [PartialOrder L] {u v : L}
    (hfin : (Set.Icc u v).Finite) : (Set.Icc u v).ncard = 2 ↔ u ⋖ v := by
  classical
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_two]
  constructor
  · rintro ⟨x, y, hxy, hset⟩
    have hmem : ∀ z, z ∈ Set.Icc u v ↔ z = x ∨ z = y := fun z ↦ by
      rw [← hfin.mem_toFinset, hset, Finset.mem_insert, Finset.mem_singleton]
    have hx_mem : x ∈ Set.Icc u v := (hmem x).mpr (.inl rfl)
    have huv : u ≤ v := hx_mem.1.trans hx_mem.2
    have hu := (hmem u).mp ⟨le_rfl, huv⟩
    have hv := (hmem v).mp ⟨huv, le_rfl⟩
    have hne : u ≠ v := by
      rintro rfl
      have hy_mem : y ∈ Set.Icc u u := (hmem y).mpr (.inr rfl)
      exact hxy ((le_antisymm hx_mem.2 hx_mem.1).trans (le_antisymm hy_mem.2 hy_mem.1).symm)
    refine covBy_of_eq_or_eq (lt_of_le_of_ne huv hne) fun c huc hcv ↦ ?_
    rcases (hmem c).mp ⟨huc, hcv⟩ with rfl | rfl <;> rcases hu with hu' | hu' <;>
      rcases hv with hv' | hv'
    · exact .inl hu'.symm
    · exact .inl hu'.symm
    · exact .inr hv'.symm
    · exact absurd (hu'.trans hv'.symm) hne
    · exact absurd (hu'.trans hv'.symm) hne
    · exact .inr hv'.symm
    · exact .inl hu'.symm
    · exact .inr hv'.symm
  · intro hcov
    refine ⟨u, v, hcov.ne, ?_⟩
    ext z
    rw [hfin.mem_toFinset, hcov.Icc_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]

/-- The set of elements covered by `v` in a preorder `L`. -/
def lowerCovers {L : Type*} [Preorder L] (v : L) : Set L := {w : L | w ⋖ v}

/-- Definitional unfolding of `lowerCovers`. -/
lemma lowerCovers_def {L : Type*} [Preorder L] (v : L) : lowerCovers v = {w : L | w ⋖ v} := rfl

/-- An element `w` belongs to `lowerCovers v` if and only if `w ⋖ v`. -/
@[simp, grind =] theorem mem_lowerCovers_iff {L : Type*} [Preorder L] {w v : L} :
    w ∈ lowerCovers v ↔ w ⋖ v := .rfl

/-- Every lower cover of `v` is strictly less than `v`. -/
theorem lowerCovers_subset_Iio {L : Type*} [Preorder L] (v : L) : lowerCovers v ⊆ Set.Iio v :=
  fun _ hw ↦ hw.lt

/-- Every lower cover of `v` belongs to `Set.Iic v`. -/
theorem lowerCovers_subset_Iic {L : Type*} [Preorder L] (v : L) : lowerCovers v ⊆ Set.Iic v :=
  fun _ hw ↦ hw.le

/-- The bottom element `⊥` has no lower covers. -/
@[simp] theorem lowerCovers_bot {L : Type*} [Preorder L] [OrderBot L] : lowerCovers (⊥ : L) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hw ↦ not_lt_bot hw.lt

/-! ### Ungar moves -/

/-- The set `\mathrm{Ung}(v)` of elements obtainable from `v` by an Ungar move in `L`, sending `v`
to the greatest lower bound of `insert v T` for some subset `T ⊆ lowerCovers v`. -/
def ungarMoves {L : Type*} [SemilatticeInf L] (v : L) : Set L :=
  {u : L | ∃ T ⊆ lowerCovers v, IsGLB (insert v T) u}

/-- Definitional unfolding of `ungarMoves`. -/
lemma ungarMoves_def {L : Type*} [SemilatticeInf L] (v : L) :
    ungarMoves v = {u : L | ∃ T ⊆ lowerCovers v, IsGLB (insert v T) u} := rfl

/-- Membership in `ungarMoves v` unfolds to existence of `T ⊆ lowerCovers v` with
`IsGLB (insert v T) u`. -/
@[simp, grind =] theorem mem_ungarMoves_iff {L : Type*} [SemilatticeInf L] {u v : L} :
    u ∈ ungarMoves v ↔ ∃ T ⊆ lowerCovers v, IsGLB (insert v T) u := .rfl

/-- The trivial Ungar move (`T = ∅`) sends `v` to itself. -/
@[simp high] theorem self_mem_ungarMoves {L : Type*} [SemilatticeInf L] (v : L) :
    v ∈ ungarMoves v :=
  ⟨∅, Set.empty_subset _, by simp⟩

/-- Every Ungar move from `v` produces an element `u ≤ v`. -/
theorem le_of_mem_ungarMoves {L : Type*} [SemilatticeInf L] {u v : L} (hu : u ∈ ungarMoves v) :
    u ≤ v := by
  obtain ⟨T, -, hglb⟩ := hu
  exact hglb.1 (Set.mem_insert v T)

/-- Every nontrivial Ungar move from `v` (`u ≠ v`) strictly decreases `v`. -/
theorem lt_of_mem_ungarMoves_of_ne {L : Type*} [SemilatticeInf L] {u v : L}
    (hu : u ∈ ungarMoves v) (hne : u ≠ v) : u < v :=
  (le_of_mem_ungarMoves hu).lt_of_ne hne

/-- Every element covered by `v` can be reached by a single-cover Ungar move from `v`. -/
theorem mem_ungarMoves_of_covBy {L : Type*} [SemilatticeInf L] {w v : L} (hw : w ⋖ v) :
    w ∈ ungarMoves v := by
  refine ⟨{w}, Set.singleton_subset_iff.mpr hw, ?_⟩
  have hinf : v ⊓ w = w := inf_eq_right.mpr hw.le
  simpa only [hinf] using (isGLB_pair (a := v) (b := w))

/-- The set `ungarMoves v` is closed under binary meets. -/
theorem inf_mem_ungarMoves {L : Type*} [SemilatticeInf L] {u₁ u₂ v : L}
    (h₁ : u₁ ∈ ungarMoves v) (h₂ : u₂ ∈ ungarMoves v) : u₁ ⊓ u₂ ∈ ungarMoves v := by
  obtain ⟨T₁, hT₁, hglb₁⟩ := h₁
  obtain ⟨T₂, hT₂, hglb₂⟩ := h₂
  refine ⟨T₁ ∪ T₂, Set.union_subset hT₁ hT₂, ?_⟩
  have hins : insert v (T₁ ∪ T₂) = insert v T₁ ∪ insert v T₂ := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_union]; tauto
  exact hins ▸ hglb₁.union hglb₂

/-- The meet of any two elements covered by `v` is an Ungar move from `v`. -/
theorem inf_mem_ungarMoves_of_covBy {L : Type*} [SemilatticeInf L] {w₁ w₂ v : L}
    (h₁ : w₁ ⋖ v) (h₂ : w₂ ⋖ v) : w₁ ⊓ w₂ ∈ ungarMoves v :=
  inf_mem_ungarMoves (mem_ungarMoves_of_covBy h₁) (mem_ungarMoves_of_covBy h₂)

private lemma isGLB_insert_iff_of_subset_lowerCovers {L : Type*} [Preorder L] {T : Set L} {u v : L}
    (hT : T ⊆ lowerCovers v) (hne : T.Nonempty) : IsGLB (insert v T) u ↔ IsGLB T u := by
  obtain ⟨w₀, hw₀⟩ := hne
  have hlb : lowerBounds (insert v T) = lowerBounds T := by
    ext z
    simp only [mem_lowerBounds, Set.mem_insert_iff, forall_eq_or_imp]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h w₀ hw₀).trans (hT hw₀).le, h⟩⟩
  simp only [IsGLB, IsGreatest, hlb]

/-- Nontrivial Ungar moves from `v` (`u ∈ ungarMoves v \ {v}`) are precisely the greatest lower
bounds of nonempty subsets `T ⊆ lowerCovers v`. -/
theorem mem_ungarMoves_sdiff_singleton_iff {L : Type*} [SemilatticeInf L] {u v : L} :
    u ∈ ungarMoves v \ {v} ↔ ∃ T ⊆ lowerCovers v, T.Nonempty ∧ IsGLB T u := by
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_ungarMoves_iff]
  constructor
  · rintro ⟨⟨T, hT, hglb⟩, hne⟩
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · have hsing : IsGLB {v} u := by simpa using hglb
      exact absurd (hsing.unique isGLB_singleton) hne
    · exact ⟨T, hT, hTne, (isGLB_insert_iff_of_subset_lowerCovers hT hTne).mp hglb⟩
  · rintro ⟨T, hT, hTne, hglb⟩
    obtain ⟨w₀, hw₀⟩ := hTne
    have hlt : u < v := (hglb.1 hw₀).trans_lt (hT hw₀).lt
    exact ⟨⟨T, hT, (isGLB_insert_iff_of_subset_lowerCovers hT ⟨w₀, hw₀⟩).mpr hglb⟩, hlt.ne⟩

/-- When `lowerCovers v` is finite, nontrivial Ungar moves from `v` are precisely the finite meets
`T.inf' hne id` of nonempty finite subsets `T` of `lowerCovers v`. -/
theorem mem_ungarMoves_sdiff_singleton_iff_exists_finset {L : Type*} [SemilatticeInf L] {u v : L}
    (hfin : (lowerCovers v).Finite) :
    u ∈ ungarMoves v \ {v} ↔
      ∃ T : Finset L, (↑T : Set L) ⊆ lowerCovers v ∧ ∃ hne : T.Nonempty, u = T.inf' hne id := by
  rw [mem_ungarMoves_sdiff_singleton_iff]
  constructor
  · rintro ⟨S, hS, hSne, hglb⟩
    have hSfin : S.Finite := hfin.subset hS
    have hne : hSfin.toFinset.Nonempty := by rwa [← Finset.coe_nonempty, hSfin.coe_toFinset]
    refine ⟨hSfin.toFinset, by rwa [hSfin.coe_toFinset], hne, hglb.unique ?_⟩
    simpa only [hSfin.coe_toFinset] using Finset.isGLB_inf' hne
  · rintro ⟨T, hT, hne, rfl⟩
    exact ⟨↑T, hT, Finset.coe_nonempty.mpr hne, Finset.isGLB_inf' hne⟩

/-- When `lowerCovers v` is finite, `u ∈ ungarMoves v` iff `u = v` or `u = T.inf' hne id` for some
nonempty `T : Finset L` with `↑T ⊆ lowerCovers v`. -/
theorem mem_ungarMoves_iff_exists_finset {L : Type*} [SemilatticeInf L] {u v : L}
    (hfin : (lowerCovers v).Finite) :
    u ∈ ungarMoves v ↔
      u = v ∨ ∃ T : Finset L, (↑T : Set L) ⊆ lowerCovers v ∧
        ∃ hne : T.Nonempty, u = T.inf' hne id := by
  rcases eq_or_ne u v with rfl | hne
  · exact iff_of_true (self_mem_ungarMoves u) (.inl rfl)
  · rw [← mem_ungarMoves_sdiff_singleton_iff_exists_finset hfin, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨fun hu ↦ .inr ⟨hu, hne⟩, fun h ↦ h.elim (fun heq ↦ absurd heq hne) And.left⟩

/-- If `v` covers no elements, then the only Ungar move from `v` is `v`. -/
theorem ungarMoves_of_lowerCovers_eq_empty {L : Type*} [SemilatticeInf L] {v : L}
    (h : lowerCovers v = ∅) : ungarMoves v = {v} := by
  ext u
  rw [Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ self_mem_ungarMoves v⟩
  by_contra hne
  obtain ⟨T, hT, hTne, -⟩ := mem_ungarMoves_sdiff_singleton_iff.mp ⟨hu, hne⟩
  exact hTne.ne_empty (Set.subset_empty_iff.mp (h ▸ hT))

/-- If `v` covers no elements, then `v` has no nontrivial Ungar moves. -/
theorem ungarMoves_sdiff_singleton_of_lowerCovers_eq_empty {L : Type*} [SemilatticeInf L] {v : L}
    (h : lowerCovers v = ∅) : ungarMoves v \ {v} = ∅ := by
  rw [ungarMoves_of_lowerCovers_eq_empty h, Set.sdiff_self]

/-- If `w` is the unique element covered by `v`, then `ungarMoves v = {v, w}`. -/
theorem ungarMoves_of_lowerCovers_eq_singleton {L : Type*} [SemilatticeInf L] {w v : L}
    (hw : lowerCovers v = {w}) : ungarMoves v = {v, w} := by
  have hwcov : w ⋖ v := mem_lowerCovers_iff.mp (hw ▸ Set.mem_singleton w)
  ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · rcases eq_or_ne u v with rfl | hne
    · exact .inl rfl
    · obtain ⟨T, hT, hTne, hglb⟩ := mem_ungarMoves_sdiff_singleton_iff.mp ⟨hu, hne⟩
      have hTeq : T = {w} := hTne.subset_singleton_iff.mp (hw ▸ hT)
      exact .inr ((hTeq ▸ hglb).unique isGLB_singleton)
  · rintro (rfl | rfl)
    · exact self_mem_ungarMoves u
    · exact mem_ungarMoves_of_covBy hwcov

/-- If `w` is the unique element covered by `v`, then `w` is the unique nontrivial Ungar move. -/
theorem ungarMoves_sdiff_singleton_of_lowerCovers_eq_singleton {L : Type*} [SemilatticeInf L]
    {w v : L} (hw : lowerCovers v = {w}) : ungarMoves v \ {v} = {w} := by
  have hwcov : w ⋖ v := mem_lowerCovers_iff.mp (hw ▸ Set.mem_singleton w)
  rw [ungarMoves_of_lowerCovers_eq_singleton hw]
  ext u
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun hu ↦ ⟨.inr hu, hu ▸ hwcov.ne⟩⟩

/-! ### Principal-ideal sublattice invariance and order-isomorphism transport -/

/-- Covering in `Set.Iic v` agrees with covering in the ambient preorder `L`. -/
theorem covBy_Iic_iff {L : Type*} [Preorder L] {v : L} {x y : Set.Iic v} :
    x ⋖ y ↔ (x : L) ⋖ (y : L) := by
  rw [CovBy, CovBy]
  exact ⟨fun h ↦ ⟨Subtype.coe_lt_coe.mpr h.1, fun w hxw hwy ↦ @h.2 ⟨w, hwy.le.trans y.2⟩ hxw hwy⟩,
    fun h ↦ ⟨Subtype.coe_lt_coe.mp h.1, fun _ hxz hzy ↦ h.2 hxz hzy⟩⟩

/-- Ungar moves in `Set.Iic v` agree with Ungar moves in the ambient meet-semilattice `L`. -/
theorem mem_ungarMoves_Iic_iff {L : Type*} [SemilatticeInf L] {v : L} {x y : Set.Iic v} :
    x ∈ ungarMoves y ↔ (x : L) ∈ ungarMoves (y : L) := by
  constructor
  · rintro ⟨T, hT, hglb⟩
    refine ⟨Subtype.val '' T, fun _ ⟨z, hz, hzw⟩ ↦ hzw ▸ covBy_Iic_iff.mp (hT hz), ?_, ?_⟩
    · rintro _ (hwy | ⟨z, hz, rfl⟩)
      · exact hwy ▸ Subtype.coe_le_coe.mpr (hglb.1 (Set.mem_insert y T))
      · exact Subtype.coe_le_coe.mpr (hglb.1 (Set.mem_insert_of_mem y hz))
    · intro b hb
      have hby : b ≤ (y : L) := hb (Set.mem_insert (y : L) _)
      have hb' : (⟨b, hby.trans y.2⟩ : Set.Iic v) ∈ lowerBounds (insert y T) := by
        rintro z (hzy | hz)
        · exact hzy ▸ hby
        · exact hb (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩)
      exact Subtype.coe_le_coe.mpr (hglb.2 hb')
  · rintro ⟨T', hT', hglb'⟩
    refine ⟨Subtype.val ⁻¹' T', fun z hz ↦ covBy_Iic_iff.mpr (hT' hz), ?_, ?_⟩
    · rintro z (hzy | hz)
      · exact hzy ▸ Subtype.coe_le_coe.mp (hglb'.1 (Set.mem_insert (y : L) T'))
      · exact Subtype.coe_le_coe.mp (hglb'.1 (Set.mem_insert_of_mem (y : L) hz))
    · intro b hb
      have hb' : (b : L) ∈ lowerBounds (insert (y : L) T') := by
        rintro w (hwy | hw)
        · exact hwy ▸ Subtype.coe_le_coe.mpr (hb (Set.mem_insert y _))
        · exact Subtype.coe_le_coe.mpr
            (hb (Set.mem_insert_of_mem y (show ⟨w, (hT' hw).le.trans y.2⟩ ∈ _ from hw)))
      exact Subtype.coe_le_coe.mp (hglb'.2 hb')

/-- Order isomorphisms map lower-cover sets to lower-cover sets. -/
theorem lowerCovers_orderIso {L₁ L₂ : Type*} [Preorder L₁] [Preorder L₂]
    (e : L₁ ≃o L₂) (v : L₁) : lowerCovers (e v) = e '' lowerCovers v := by
  ext w
  simp only [mem_lowerCovers_iff, Set.mem_image]
  exact ⟨fun hw ↦ ⟨e.symm w, by rwa [← apply_covBy_apply_iff e, e.apply_symm_apply],
      e.apply_symm_apply w⟩, fun ⟨u, hu, huw⟩ ↦ huw ▸ (apply_covBy_apply_iff e).mpr hu⟩

private lemma mem_ungarMoves_orderIso_imp {L₁ L₂ : Type*} [SemilatticeInf L₁] [SemilatticeInf L₂]
    (e : L₁ ≃o L₂) {u v : L₁} (hu : u ∈ ungarMoves v) : e u ∈ ungarMoves (e v) := by
  obtain ⟨T, hT, hglb⟩ := hu
  refine ⟨e '' T, lowerCovers_orderIso e v ▸ Set.image_mono hT, ?_⟩
  rw [← Set.image_insert_eq, e.isGLB_image, e.symm_apply_apply]
  exact hglb

/-- Order isomorphisms preserve and reflect Ungar moves. -/
theorem mem_ungarMoves_orderIso_iff {L₁ L₂ : Type*} [SemilatticeInf L₁] [SemilatticeInf L₂]
    (e : L₁ ≃o L₂) {u v : L₁} : e u ∈ ungarMoves (e v) ↔ u ∈ ungarMoves v :=
  ⟨fun h ↦ by simpa only [e.symm_apply_apply] using mem_ungarMoves_orderIso_imp e.symm h,
    mem_ungarMoves_orderIso_imp e⟩

/-! ### Ungar game digraph, Atniss wins, and Eeta wins -/

/-- The impartial normal-play game digraph of the Ungar game on `L`, whose directed arcs `v → u`
are the nontrivial Ungar moves `u ∈ ungarMoves v` with `u ≠ v`. -/
def ungarDigraph (L : Type*) [SemilatticeInf L] : Digraph L where
  Adj v u := u ∈ ungarMoves v ∧ u ≠ v

/-- Definitional unfolding of `ungarDigraph`. -/
lemma ungarDigraph_def (L : Type*) [SemilatticeInf L] :
    ungarDigraph L = { Adj := fun v u ↦ u ∈ ungarMoves v ∧ u ≠ v } := rfl

/-- Adjacency `v → u` in `ungarDigraph L` holds iff `u ∈ ungarMoves v` and `u ≠ v`. -/
@[simp, grind =] theorem ungarDigraph_adj_iff {L : Type*} [SemilatticeInf L] {v u : L} :
    (ungarDigraph L).Adj v u ↔ u ∈ ungarMoves v ∧ u ≠ v := .rfl

/-- Every legal move in `ungarDigraph L` strictly decreases the lattice element. -/
theorem lt_of_ungarDigraph_adj {L : Type*} [SemilatticeInf L] {v u : L}
    (h : (ungarDigraph L).Adj v u) : u < v :=
  lt_of_mem_ungarMoves_of_ne h.1 h.2

/-- When `<` on `L` is well-founded, `flip (ungarDigraph L).Adj` is well-founded. -/
theorem ungarDigraph_wellFounded_flip {L : Type*} [SemilatticeInf L] [WellFoundedLT L] :
    WellFounded (flip (ungarDigraph L).Adj) :=
  Subrelation.wf (fun {_ _} h ↦ lt_of_ungarDigraph_adj h) wellFounded_lt

/-- If every principal ideal `Set.Iic v` in `L` is finite, `ungarDigraph L` is out-locally finite.
-/
theorem ungarDigraph_isOutLocallyFinite_of_finite_Iic {L : Type*} [SemilatticeInf L]
    (hfin : ∀ v : L, (Set.Iic v).Finite) : (ungarDigraph L).IsOutLocallyFinite :=
  fun v ↦ (hfin v).subset fun _ hu ↦ le_of_mem_ungarMoves hu.1

/-- An order isomorphism induces an isomorphism of Ungar game digraphs. -/
def ungarDigraphIsoOfOrderIso {L₁ L₂ : Type*} [SemilatticeInf L₁] [SemilatticeInf L₂]
    (e : L₁ ≃o L₂) : (ungarDigraph L₁).Iso (ungarDigraph L₂) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro v u
    simp only [ungarDigraph_adj_iff, RelIso.coe_fn_toEquiv, mem_ungarMoves_orderIso_iff, ne_eq,
      e.injective.eq_iff]

/-- An element `v` of `L` is an **Atniss win** if `v` is an N-position in the Ungar game on the
sublattice `[⊥, v]`. -/
def IsAtnissWin {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] (v : L) : Prop :=
  (ungarDigraph (Set.Icc (⊥ : L) v)).IsNPosition ungarDigraph_wellFounded_flip ⟨v, bot_le, le_rfl⟩

/-- An element `v` of `L` is an **Eeta win** if it is not an Atniss win. -/
def IsEetaWin {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] (v : L) : Prop :=
  ¬ IsAtnissWin v

/-- Definitional unfolding of `IsAtnissWin`. -/
lemma isAtnissWin_def {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] (v : L) :
    IsAtnissWin v =
      (ungarDigraph (Set.Icc (⊥ : L) v)).IsNPosition ungarDigraph_wellFounded_flip
        ⟨v, bot_le, le_rfl⟩ := rfl

/-- Definitional unfolding of `IsEetaWin`. -/
lemma isEetaWin_def {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] (v : L) :
    IsEetaWin v = ¬ IsAtnissWin v := rfl

/-- An element is an Atniss win if and only if it is not an Eeta win. -/
theorem isAtnissWin_iff_not_isEetaWin {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L]
    {v : L} : IsAtnissWin v ↔ ¬ IsEetaWin v := not_not.symm

/-- An element is an Eeta win if and only if it is not an Atniss win. -/
theorem isEetaWin_iff_not_isAtnissWin {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L]
    {v : L} : IsEetaWin v ↔ ¬ IsAtnissWin v := .rfl

/-- Equivalence of `IsAtnissWin v` with being an N-position on `Set.Iic v`. -/
theorem isAtnissWin_iff_Iic {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] {v : L} :
    IsAtnissWin v ↔
      (ungarDigraph (Set.Iic v)).IsNPosition ungarDigraph_wellFounded_flip ⟨v, le_rfl⟩ := by
  rw [isAtnissWin_def]
  let e : Set.Icc (⊥ : L) v ≃o Set.Iic v := Set.orderIsoOfEq _ _ Set.Icc_bot
  exact ((ungarDigraphIsoOfOrderIso e).isNPosition_iff ungarDigraph_wellFounded_flip
    ungarDigraph_wellFounded_flip ⟨v, bot_le, le_rfl⟩).symm

private lemma isPPosition_ungarDigraph_Iic_iff {L : Type*} [SemilatticeInf L] [WellFoundedLT L]
    {v : L} (x : Set.Iic v) :
    (ungarDigraph (Set.Iic v)).IsPPosition ungarDigraph_wellFounded_flip x ↔
      (ungarDigraph L).IsPPosition ungarDigraph_wellFounded_flip (x : L) := by
  induction x using (ungarDigraph_wellFounded_flip (L := Set.Iic v)).induction with
  | h x ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    refine ⟨fun hx w hxw ↦ ?_, fun hx y hxy ↦ ?_⟩
    · let y : Set.Iic v := ⟨w, (le_of_mem_ungarMoves hxw.1).trans x.2⟩
      have hxy : (ungarDigraph (Set.Iic v)).Adj x y :=
        ⟨mem_ungarMoves_Iic_iff.mpr hxw.1, fun heq ↦ hxw.2 (congrArg Subtype.val heq)⟩
      exact (ih y hxy).not.mp (hx y hxy)
    · have hxw : (ungarDigraph L).Adj (x : L) (y : L) :=
        ⟨mem_ungarMoves_Iic_iff.mp hxy.1, fun heq ↦ hxy.2 (Subtype.ext heq)⟩
      exact (ih y hxy).not.mpr (hx (y : L) hxw)

/-- `IsAtnissWin v` is equivalent to `v` being an N-position of `ungarDigraph L`. -/
theorem isAtnissWin_iff_isNPosition {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L]
    {v : L} : IsAtnissWin v ↔ (ungarDigraph L).IsNPosition ungarDigraph_wellFounded_flip v := by
  rw [isAtnissWin_iff_Iic, Digraph.isNPosition_iff_not_isPPosition,
    Digraph.isNPosition_iff_not_isPPosition, isPPosition_ungarDigraph_Iic_iff]

/-- `IsEetaWin v` is equivalent to `v` being a P-position of `ungarDigraph L`. -/
theorem isEetaWin_iff_isPPosition {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L]
    {v : L} : IsEetaWin v ↔ (ungarDigraph L).IsPPosition ungarDigraph_wellFounded_flip v := by
  rw [isEetaWin_iff_not_isAtnissWin, isAtnissWin_iff_isNPosition,
    Digraph.isNPosition_iff_not_isPPosition, not_not]

/-- `v` is an Atniss win iff some nontrivial Ungar move from `v` is an Eeta win. -/
theorem isAtnissWin_iff {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] {v : L} :
    IsAtnissWin v ↔ ∃ u ∈ ungarMoves v \ {v}, IsEetaWin u := by
  rw [isAtnissWin_iff_isNPosition, Digraph.isNPosition_iff]
  simp only [ungarDigraph_adj_iff, Set.mem_sdiff, Set.mem_singleton_iff, isEetaWin_iff_isPPosition]

/-- `v` is an Eeta win iff every nontrivial Ungar move from `v` is an Atniss win. -/
theorem isEetaWin_iff {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] {v : L} :
    IsEetaWin v ↔ ∀ u ∈ ungarMoves v \ {v}, IsAtnissWin u := by
  rw [isEetaWin_iff_isPPosition, Digraph.isPPosition_iff_forall_isNPosition]
  simp only [ungarDigraph_adj_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    isAtnissWin_iff_isNPosition]

/-- `v` is an Eeta win iff no nontrivial Ungar move from `v` is an Eeta win. -/
theorem isEetaWin_iff_forall_not_isEetaWin {L : Type*} [SemilatticeInf L] [OrderBot L]
    [WellFoundedLT L] {v : L} : IsEetaWin v ↔ ∀ u ∈ ungarMoves v \ {v}, ¬ IsEetaWin u := by
  rw [isEetaWin_iff]; simp only [isAtnissWin_iff_not_isEetaWin]

/-- The bottom element `⊥` is always an Eeta win. -/
@[simp] theorem isEetaWin_bot {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] :
    IsEetaWin (⊥ : L) :=
  isEetaWin_iff.mpr fun _ hu ↦ absurd (lt_of_mem_ungarMoves_of_ne hu.1 hu.2) not_lt_bot

/-- The bottom element `⊥` is never an Atniss win. -/
@[simp] theorem not_isAtnissWin_bot {L : Type*} [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] :
    ¬ IsAtnissWin (⊥ : L) := isEetaWin_bot

/-- Any element with no lower covers is an Eeta win. -/
theorem isEetaWin_of_lowerCovers_eq_empty {L : Type*} [SemilatticeInf L] [OrderBot L]
    [WellFoundedLT L] {v : L} (h : lowerCovers v = ∅) : IsEetaWin v := by
  rw [isEetaWin_iff, ungarMoves_sdiff_singleton_of_lowerCovers_eq_empty h]
  exact fun _ hu ↦ hu.elim

/-- If `lowerCovers v = {w}`, then `v` is an Eeta win iff `w` is an Atniss win. -/
theorem isEetaWin_iff_of_lowerCovers_eq_singleton {L : Type*} [SemilatticeInf L] [OrderBot L]
    [WellFoundedLT L] {w v : L} (hw : lowerCovers v = {w}) : IsEetaWin v ↔ IsAtnissWin w := by
  rw [isEetaWin_iff, ungarMoves_sdiff_singleton_of_lowerCovers_eq_singleton hw,
    Set.forall_mem_singleton]

/-- If `lowerCovers v = {w}`, then `v` is an Atniss win iff `w` is an Eeta win. -/
theorem isAtnissWin_iff_of_lowerCovers_eq_singleton {L : Type*} [SemilatticeInf L] [OrderBot L]
    [WellFoundedLT L] {w v : L} (hw : lowerCovers v = {w}) : IsAtnissWin v ↔ IsEetaWin w := by
  rw [isAtnissWin_iff_not_isEetaWin, isEetaWin_iff_of_lowerCovers_eq_singleton hw,
    isEetaWin_iff_not_isAtnissWin]

/-- If `u` is a nontrivial Ungar move from `v` that is an Eeta win, then `v` is an Atniss win. -/
theorem isAtnissWin_of_mem_ungarMoves_ne_isEetaWin {L : Type*} [SemilatticeInf L] [OrderBot L]
    [WellFoundedLT L] {u v : L} (hu : u ∈ ungarMoves v) (hne : u ≠ v) (he : IsEetaWin u) :
    IsAtnissWin v :=
  isAtnissWin_iff.mpr ⟨u, ⟨hu, hne⟩, he⟩

/-- If `v` covers an Eeta win `w`, then `v` is an Atniss win. -/
theorem isAtnissWin_of_covBy_isEetaWin {L : Type*} [SemilatticeInf L] [OrderBot L]
    [WellFoundedLT L] {w v : L} (hw : w ⋖ v) (he : IsEetaWin w) : IsAtnissWin v :=
  isAtnissWin_of_mem_ungarMoves_ne_isEetaWin (mem_ungarMoves_of_covBy hw) hw.ne he

/-- Order isomorphisms preserve and reflect Atniss wins. -/
theorem isAtnissWin_orderIso_iff {L₁ L₂ : Type*} [SemilatticeInf L₁] [OrderBot L₁]
    [WellFoundedLT L₁] [SemilatticeInf L₂] [OrderBot L₂] [WellFoundedLT L₂]
    (e : L₁ ≃o L₂) {v : L₁} : IsAtnissWin (e v) ↔ IsAtnissWin v := by
  rw [isAtnissWin_iff_isNPosition, isAtnissWin_iff_isNPosition]
  exact (ungarDigraphIsoOfOrderIso e).isNPosition_iff
    ungarDigraph_wellFounded_flip ungarDigraph_wellFounded_flip v

/-- Order isomorphisms preserve and reflect Eeta wins. -/
theorem isEetaWin_orderIso_iff {L₁ L₂ : Type*} [SemilatticeInf L₁] [OrderBot L₁]
    [WellFoundedLT L₁] [SemilatticeInf L₂] [OrderBot L₂] [WellFoundedLT L₂]
    (e : L₁ ≃o L₂) {v : L₁} : IsEetaWin (e v) ↔ IsEetaWin v := by
  rw [isEetaWin_iff_not_isAtnissWin, isEetaWin_iff_not_isAtnissWin, isAtnissWin_orderIso_iff e]

/-! ### Winning sets and graded rank slices -/

/-- The set `𝐀(L)` of Atniss wins in `L`. -/
def atnissWins (L : Type*) [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] : Set L :=
  {v : L | IsAtnissWin v}

/-- The set `𝐄(L)` of Eeta wins in `L`. -/
def eetaWins (L : Type*) [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] : Set L :=
  {v : L | IsEetaWin v}

/-- Definitional unfolding of `atnissWins`. -/
lemma atnissWins_def (L : Type*) [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] :
    atnissWins L = {v : L | IsAtnissWin v} := rfl

/-- Membership in `atnissWins L` is `IsAtnissWin`. -/
@[simp, grind =] theorem mem_atnissWins_iff {L : Type*} [SemilatticeInf L] [OrderBot L]
    [WellFoundedLT L] {v : L} : v ∈ atnissWins L ↔ IsAtnissWin v := .rfl

/-- Definitional unfolding of `eetaWins`. -/
lemma eetaWins_def (L : Type*) [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] :
    eetaWins L = {v : L | IsEetaWin v} := rfl

/-- Membership in `eetaWins L` is `IsEetaWin`. -/
@[simp, grind =] theorem mem_eetaWins_iff {L : Type*} [SemilatticeInf L] [OrderBot L]
    [WellFoundedLT L] {v : L} : v ∈ eetaWins L ↔ IsEetaWin v := .rfl

/-- `atnissWins L` and `eetaWins L` cover `L`. -/
theorem atnissWins_union_eetaWins (L : Type*) [SemilatticeInf L] [OrderBot L] [WellFoundedLT L] :
    atnissWins L ∪ eetaWins L = Set.univ := by
  ext v
  simp only [Set.mem_union, mem_atnissWins_iff, mem_eetaWins_iff, isEetaWin_iff_not_isAtnissWin,
    Set.mem_univ, iff_true]
  exact em (IsAtnissWin v)

/-- `atnissWins L` and `eetaWins L` are disjoint. -/
theorem disjoint_atnissWins_eetaWins (L : Type*) [SemilatticeInf L] [OrderBot L]
    [WellFoundedLT L] : Disjoint (atnissWins L) (eetaWins L) :=
  Set.disjoint_left.mpr fun _ ha he ↦ he ha

/-- An order isomorphism preserves `(eetaWins L).ncard`. -/
theorem ncard_eetaWins_orderIso {L₁ L₂ : Type*} [SemilatticeInf L₁] [OrderBot L₁]
    [WellFoundedLT L₁] [SemilatticeInf L₂] [OrderBot L₂] [WellFoundedLT L₂] (e : L₁ ≃o L₂) :
    (eetaWins L₁).ncard = (eetaWins L₂).ncard := by
  have himg : e '' eetaWins L₁ = eetaWins L₂ := by
    ext w
    simp only [Set.mem_image, mem_eetaWins_iff]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (isEetaWin_orderIso_iff e).mpr hv,
      fun hw ↦ ⟨e.symm w, (isEetaWin_orderIso_iff e).mp (by simpa using hw), e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- The set `𝐀_n(L)` of Atniss wins of grade `n` in an `ℕ`-graded lattice `L` with bottom `⊥`. -/
def atnissWinsRank (L : Type*) [Lattice L] [OrderBot L] [GradeMinOrder ℕ L] (n : ℕ) : Set L :=
  {v : L | grade ℕ v = n ∧ IsAtnissWin v}

/-- The set `𝐄_n(L)` of Eeta wins of grade `n` in an `ℕ`-graded lattice `L` with bottom `⊥`. -/
def eetaWinsRank (L : Type*) [Lattice L] [OrderBot L] [GradeMinOrder ℕ L] (n : ℕ) : Set L :=
  {v : L | grade ℕ v = n ∧ IsEetaWin v}

/-- Definitional unfolding of `atnissWinsRank`. -/
lemma atnissWinsRank_def (L : Type*) [Lattice L] [OrderBot L] [GradeMinOrder ℕ L] (n : ℕ) :
    atnissWinsRank L n = {v : L | grade ℕ v = n ∧ IsAtnissWin v} := rfl

/-- Membership in `atnissWinsRank L n` holds iff `grade ℕ v = n` and `IsAtnissWin v`. -/
@[simp, grind =] theorem mem_atnissWinsRank_iff {L : Type*} [Lattice L] [OrderBot L]
    [GradeMinOrder ℕ L] {n : ℕ} {v : L} :
    v ∈ atnissWinsRank L n ↔ grade ℕ v = n ∧ IsAtnissWin v := .rfl

/-- Definitional unfolding of `eetaWinsRank`. -/
lemma eetaWinsRank_def (L : Type*) [Lattice L] [OrderBot L] [GradeMinOrder ℕ L] (n : ℕ) :
    eetaWinsRank L n = {v : L | grade ℕ v = n ∧ IsEetaWin v} := rfl

/-- Membership in `eetaWinsRank L n` holds iff `grade ℕ v = n` and `IsEetaWin v`. -/
@[simp, grind =] theorem mem_eetaWinsRank_iff {L : Type*} [Lattice L] [OrderBot L]
    [GradeMinOrder ℕ L] {n : ℕ} {v : L} :
    v ∈ eetaWinsRank L n ↔ grade ℕ v = n ∧ IsEetaWin v := .rfl

/-- Rank-`n` elements partition into `atnissWinsRank L n` and `eetaWinsRank L n`. -/
theorem setOf_grade_eq_union_winsRank (L : Type*) [Lattice L] [OrderBot L] [GradeMinOrder ℕ L]
    (n : ℕ) : {v : L | grade ℕ v = n} = atnissWinsRank L n ∪ eetaWinsRank L n := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_atnissWinsRank_iff, mem_eetaWinsRank_iff,
    isEetaWin_iff_not_isAtnissWin, ← and_or_left]
  exact (and_iff_left (em (IsAtnissWin v))).symm

/-- The rank-`n` winning sets `atnissWinsRank L n` and `eetaWinsRank L n` are disjoint. -/
theorem disjoint_atnissWinsRank_eetaWinsRank (L : Type*) [Lattice L] [OrderBot L]
    [GradeMinOrder ℕ L] (n : ℕ) : Disjoint (atnissWinsRank L n) (eetaWinsRank L n) :=
  Set.disjoint_left.mpr fun _ ha he ↦ he.2 ha.2

/-- Cardinality of a finite rank-`n` slice equals `|𝐀_n(L)| + |𝐄_n(L)|`. -/
theorem ncard_atnissWinsRank_add_ncard_eetaWinsRank {L : Type*} [Lattice L] [OrderBot L]
    [GradeMinOrder ℕ L] {n : ℕ} (hfin : {v : L | grade ℕ v = n}.Finite) :
    (atnissWinsRank L n).ncard + (eetaWinsRank L n).ncard = {v : L | grade ℕ v = n}.ncard := by
  rw [setOf_grade_eq_union_winsRank L n,
    Set.ncard_union_eq (disjoint_atnissWinsRank_eetaWinsRank L n) (hfin.subset fun _ hv ↦ hv.1)
      (hfin.subset fun _ hv ↦ hv.1)]

/-! ### Concrete benchmark on `Bool × Bool` -/

private lemma boolProd_covBy_of_decide {u v : Bool × Bool} (hne : u ≠ v) (hle : u ≤ v)
    (hmid : ∀ a b : Bool, (u.1 ≤ a ∧ u.2 ≤ b) → (a ≤ v.1 ∧ b ≤ v.2) → (a, b) = u ∨ (a, b) = v) :
    u ⋖ v :=
  covBy_of_eq_or_eq (lt_of_le_of_ne hle hne) fun ⟨a, b⟩ h₁ h₂ ↦
    hmid a b (Prod.mk_le_mk.mp h₁) (Prod.mk_le_mk.mp h₂)

/-- In `Bool × Bool`, the bottom element `(false, false)` is an Eeta win. -/
theorem boolProd_isEetaWin_false_false : IsEetaWin ((false, false) : Bool × Bool) := isEetaWin_bot

/-- In `Bool × Bool`, `(true, false)` covers `(false, false)` and is an Atniss win. -/
theorem boolProd_isAtnissWin_true_false : IsAtnissWin ((true, false) : Bool × Bool) :=
  isAtnissWin_of_covBy_isEetaWin
    (boolProd_covBy_of_decide (by decide) bot_le (by decide)) boolProd_isEetaWin_false_false

/-- In `Bool × Bool`, `(false, true)` covers `(false, false)` and is an Atniss win. -/
theorem boolProd_isAtnissWin_false_true : IsAtnissWin ((false, true) : Bool × Bool) :=
  isAtnissWin_of_covBy_isEetaWin
    (boolProd_covBy_of_decide (by decide) bot_le (by decide)) boolProd_isEetaWin_false_false

/-- In `Bool × Bool`, `(true, true)` is an Atniss win via the two-cover Ungar move
`(true, false) ⊓ (false, true) = (false, false)`, even though both of its lower covers are Atniss
wins. -/
theorem boolProd_isAtnissWin_true_true : IsAtnissWin ((true, true) : Bool × Bool) := by
  have h₁ : ((true, false) : Bool × Bool) ⋖ (true, true) :=
    boolProd_covBy_of_decide (by decide) le_top (by decide)
  have h₂ : ((false, true) : Bool × Bool) ⋖ (true, true) :=
    boolProd_covBy_of_decide (by decide) le_top (by decide)
  exact isAtnissWin_of_mem_ungarMoves_ne_isEetaWin
    (inf_mem_ungarMoves_of_covBy h₁ h₂) (by decide) boolProd_isEetaWin_false_false

/-! ### Figure 1 (`\label{generallattice}`) 7-element lattice -/

/-- The 7-element lattice depicted in Figure 1 (`\label{generallattice}`, `bjourdoc.tex`,
lines 89–113): `b` at `(6.25, 10.5)`, `a1` at `(5, 11.25)`, `a2` at `(7.5, 11.25)`, `e1` at
`(3.75, 12)`, `a3` at `(6.25, 12)`, `a4` at `(5, 12.75)`, and `top` at `(6.25, 13.75)`. -/
inductive GeneralLatticeFig1 : Type
  | b | a1 | a2 | e1 | a3 | a4 | top
  deriving DecidableEq, Repr

/-- Order matrix of the 7-element lattice in Figure 1 (`\label{generallattice}`). -/
def GeneralLatticeFig1.leBool : GeneralLatticeFig1 → GeneralLatticeFig1 → Bool
  | .b, _ | _, .top => true
  | .a1, .a1 | .a1, .e1 | .a1, .a3 | .a1, .a4 => true
  | .a2, .a2 | .a2, .a3 => true
  | .e1, .e1 | .e1, .a4 => true
  | .a3, .a3 | .a4, .a4 => true
  | _, _ => false

/-- Binary meet operation on `GeneralLatticeFig1`. -/
def GeneralLatticeFig1.infOp : GeneralLatticeFig1 → GeneralLatticeFig1 → GeneralLatticeFig1
  | .top, x | x, .top => x
  | .a4, .a4 => .a4
  | .a4, .e1 | .e1, .a4 | .e1, .e1 => .e1
  | .a4, .a1 | .a1, .a4 | .e1, .a1 | .a1, .e1 | .a3, .a1 | .a1, .a3 | .a1, .a1 => .a1
  | .a4, .a3 | .a3, .a4 | .e1, .a3 | .a3, .e1 => .a1
  | .a3, .a3 => .a3
  | .a3, .a2 | .a2, .a3 | .a2, .a2 => .a2
  | _, _ => .b

/-- Binary join operation on `GeneralLatticeFig1`. -/
def GeneralLatticeFig1.supOp : GeneralLatticeFig1 → GeneralLatticeFig1 → GeneralLatticeFig1
  | .b, x | x, .b => x
  | .a1, .a1 => .a1
  | .a2, .a2 => .a2
  | .e1, .e1 | .a1, .e1 | .e1, .a1 => .e1
  | .a3, .a3 | .a1, .a3 | .a3, .a1 | .a2, .a3 | .a3, .a2 | .a1, .a2 | .a2, .a1 => .a3
  | .a4, .a4 | .a1, .a4 | .a4, .a1 | .e1, .a4 | .a4, .e1 => .a4
  | _, _ => .top

/-- Rank function on `GeneralLatticeFig1` strictly increasing along `<`. -/
def GeneralLatticeFig1.rank : GeneralLatticeFig1 → ℕ
  | .b => 0 | .a1 => 1 | .a2 => 1 | .e1 => 2 | .a3 => 2 | .a4 => 3 | .top => 4

instance instDecidableForallGeneralLatticeFig1 (P : GeneralLatticeFig1 → Prop)
    [DecidablePred P] : Decidable (∀ x : GeneralLatticeFig1, P x) :=
  decidable_of_iff (P .b ∧ P .a1 ∧ P .a2 ∧ P .e1 ∧ P .a3 ∧ P .a4 ∧ P .top)
    ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ x ↦ match x with
      | .b => h0 | .a1 => h1 | .a2 => h2 | .e1 => h3 | .a3 => h4 | .a4 => h5 | .top => h6,
     fun h ↦ ⟨h _, h _, h _, h _, h _, h _, h _⟩⟩

instance instLatticeGeneralLatticeFig1 : Lattice GeneralLatticeFig1 where
  le x y := x.leBool y = true
  le_refl x := (by decide : ∀ u : GeneralLatticeFig1, u.leBool u = true) x
  le_trans x y z :=
    (by decide : ∀ u v w : GeneralLatticeFig1,
      u.leBool v = true → v.leBool w = true → u.leBool w = true) x y z
  le_antisymm x y :=
    (by decide : ∀ u v : GeneralLatticeFig1,
      u.leBool v = true → v.leBool u = true → u = v) x y
  inf := GeneralLatticeFig1.infOp
  inf_le_left x y := (by decide : ∀ u v : GeneralLatticeFig1, (u.infOp v).leBool u = true) x y
  inf_le_right x y := (by decide : ∀ u v : GeneralLatticeFig1, (u.infOp v).leBool v = true) x y
  le_inf x y z :=
    (by decide : ∀ u v w : GeneralLatticeFig1,
      u.leBool v = true → u.leBool w = true → u.leBool (v.infOp w) = true) x y z
  sup := GeneralLatticeFig1.supOp
  le_sup_left x y := (by decide : ∀ u v : GeneralLatticeFig1, u.leBool (u.supOp v) = true) x y
  le_sup_right x y := (by decide : ∀ u v : GeneralLatticeFig1, v.leBool (u.supOp v) = true) x y
  sup_le x y z :=
    (by decide : ∀ u v w : GeneralLatticeFig1,
      u.leBool w = true → v.leBool w = true → (u.supOp v).leBool w = true) x y z

instance instBoundedOrderGeneralLatticeFig1 : BoundedOrder GeneralLatticeFig1 where
  bot := .b
  bot_le x := (by decide : ∀ u : GeneralLatticeFig1, GeneralLatticeFig1.b.leBool u = true) x
  top := .top
  le_top x := (by decide : ∀ u : GeneralLatticeFig1, u.leBool .top = true) x

instance instDecidableLEGeneralLatticeFig1 :
    DecidableRel (· ≤ · : GeneralLatticeFig1 → GeneralLatticeFig1 → Prop) :=
  fun x y ↦ decidable_of_iff (x.leBool y = true) Iff.rfl

instance instDecidableLTGeneralLatticeFig1 :
    DecidableRel (· < · : GeneralLatticeFig1 → GeneralLatticeFig1 → Prop) :=
  fun x y ↦ decidable_of_iff (x.leBool y = true ∧ ¬ y.leBool x = true)
    (lt_iff_le_not_ge (a := x) (b := y)).symm

instance instWellFoundedLTGeneralLatticeFig1 : WellFoundedLT GeneralLatticeFig1 :=
  Subrelation.wf (fun {x y} (h : x < y) ↦
    (by decide : ∀ u v : GeneralLatticeFig1, u.leBool v = true → u ≠ v → u.rank < v.rank)
      x y h.le h.ne)
    (InvImage.wf GeneralLatticeFig1.rank Nat.lt_wfRel.wf)

private lemma fig1_covBy_of_forall {x y : GeneralLatticeFig1}
    (hlt : x < y) (hmid : ∀ z : GeneralLatticeFig1, ¬ (x < z ∧ z < y)) : x ⋖ y :=
  ⟨hlt, fun z hxz hzy ↦ hmid z ⟨hxz, hzy⟩⟩

/-- In `GeneralLatticeFig1`, `a2 < a3 < top`, so the diagonal edge between `a2` and `top` drawn
in Figure 1 is not a covering relation. -/
theorem fig1_not_a2_covBy_top : ¬ (GeneralLatticeFig1.a2 ⋖ GeneralLatticeFig1.top) := fun h ↦
  h.2 (by decide : GeneralLatticeFig1.a2 < .a3) (by decide : GeneralLatticeFig1.a3 < .top)

/-- In `GeneralLatticeFig1`, `lowerCovers top = {a3, a4}`. -/
theorem fig1_lowerCovers_top :
    lowerCovers GeneralLatticeFig1.top = {GeneralLatticeFig1.a3, GeneralLatticeFig1.a4} := by
  ext w
  rw [mem_lowerCovers_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases w
    · exact absurd (by decide : GeneralLatticeFig1.b < .a3) fun hlt ↦ h.2 hlt (by decide)
    · exact absurd (by decide : GeneralLatticeFig1.a1 < .a3) fun hlt ↦ h.2 hlt (by decide)
    · exact absurd h fig1_not_a2_covBy_top
    · exact absurd (by decide : GeneralLatticeFig1.e1 < .a4) fun hlt ↦ h.2 hlt (by decide)
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd rfl h.ne
  · rintro (rfl | rfl) <;> exact fig1_covBy_of_forall (by decide) (by decide)

/-- The six lower elements of `GeneralLatticeFig1` match Figure 1's E/A coloring: `b` and `e1` are
Eeta wins while `a1`, `a2`, `a3`, and `a4` are Atniss wins. -/
theorem fig1_lower_wins :
    IsEetaWin GeneralLatticeFig1.b ∧ IsAtnissWin GeneralLatticeFig1.a1 ∧
      IsAtnissWin GeneralLatticeFig1.a2 ∧ IsEetaWin GeneralLatticeFig1.e1 ∧
      IsAtnissWin GeneralLatticeFig1.a3 ∧ IsAtnissWin GeneralLatticeFig1.a4 := by
  have hb : IsEetaWin GeneralLatticeFig1.b := isEetaWin_bot
  have ha1 : IsAtnissWin GeneralLatticeFig1.a1 :=
    isAtnissWin_of_covBy_isEetaWin (fig1_covBy_of_forall (by decide) (by decide)) hb
  have ha2 : IsAtnissWin GeneralLatticeFig1.a2 :=
    isAtnissWin_of_covBy_isEetaWin (fig1_covBy_of_forall (by decide) (by decide)) hb
  have hlc_e1 : lowerCovers GeneralLatticeFig1.e1 = {GeneralLatticeFig1.a1} := by
    ext w
    rw [mem_lowerCovers_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · cases w
      · exact absurd (by decide : GeneralLatticeFig1.b < .a1) fun hlt ↦ h.2 hlt (by decide)
      · rfl
      all_goals exact absurd h.lt (by decide)
    · rintro rfl; exact fig1_covBy_of_forall (by decide) (by decide)
  have he1 : IsEetaWin GeneralLatticeFig1.e1 :=
    (isEetaWin_iff_of_lowerCovers_eq_singleton hlc_e1).mpr ha1
  have ha3 : IsAtnissWin GeneralLatticeFig1.a3 :=
    isAtnissWin_of_mem_ungarMoves_ne_isEetaWin
      (inf_mem_ungarMoves_of_covBy
        (fig1_covBy_of_forall (by decide) (by decide) : GeneralLatticeFig1.a1 ⋖ .a3)
        (fig1_covBy_of_forall (by decide) (by decide) : GeneralLatticeFig1.a2 ⋖ .a3))
      (by decide)
      (by simpa [show (GeneralLatticeFig1.a1 ⊓ .a2 : GeneralLatticeFig1) = .b from rfl] using hb)
  have ha4 : IsAtnissWin GeneralLatticeFig1.a4 :=
    isAtnissWin_of_covBy_isEetaWin (fig1_covBy_of_forall (by decide) (by decide)) he1
  exact ⟨hb, ha1, ha2, he1, ha3, ha4⟩

/-- In `GeneralLatticeFig1`, the top element `top` is an Eeta win (not an Atniss win as colored in
Figure 1), since `lowerCovers top = {a3, a4}` and `a3 ⊓ a4 = a1` are all Atniss wins. -/
theorem fig1_isEetaWin_top : IsEetaWin GeneralLatticeFig1.top := by
  obtain ⟨-, ha1, -, -, ha3, ha4⟩ := fig1_lower_wins
  rw [isEetaWin_iff]
  intro u hu
  have hfin : (lowerCovers GeneralLatticeFig1.top).Finite := by
    rw [fig1_lowerCovers_top]
    exact Set.toFinite _
  obtain ⟨T, hT, hne, rfl⟩ :=
    (mem_ungarMoves_sdiff_singleton_iff_exists_finset hfin).mp hu
  have hT34 : ∀ w ∈ T, w = GeneralLatticeFig1.a3 ∨ w = .a4 := by
    intro w hw
    have hw' : w ∈ lowerCovers GeneralLatticeFig1.top := hT hw
    rwa [fig1_lowerCovers_top, Set.mem_insert_iff, Set.mem_singleton_iff] at hw'
  have hTcases : T = {.a3} ∨ T = {.a4} ∨ T = {.a3, .a4} := by
    by_cases h3 : GeneralLatticeFig1.a3 ∈ T <;> by_cases h4 : GeneralLatticeFig1.a4 ∈ T
    · exact .inr (.inr (Finset.ext fun w ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hT34 w, by rintro (rfl | rfl) <;> assumption⟩))
    · exact .inl (Finset.ext fun w ↦ by
        simp only [Finset.mem_singleton]
        exact ⟨fun hw ↦ (hT34 w hw).resolve_right fun h ↦ h4 (h ▸ hw), fun h ↦ h ▸ h3⟩)
    · exact .inr (.inl (Finset.ext fun w ↦ by
        simp only [Finset.mem_singleton]
        exact ⟨fun hw ↦ (hT34 w hw).resolve_left fun h ↦ h3 (h ▸ hw), fun h ↦ h ▸ h4⟩))
    · exfalso
      obtain ⟨w, hw⟩ := hne
      rcases hT34 w hw with rfl | rfl <;> contradiction
  rcases hTcases with rfl | rfl | rfl
  · simpa using ha3
  · simpa using ha4
  · simpa [show (GeneralLatticeFig1.a3 ⊓ .a4 : GeneralLatticeFig1) = .a1 from rfl] using ha1

end Papers.arxiv_2406_10927
