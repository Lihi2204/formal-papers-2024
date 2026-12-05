module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Paul Ellis, Michael Richter,
   and Thotsaporn Aek Thanatipanonda, "The Penults of Tak: Adventures in impartial, normal-play,
   positional games", arXiv:2408.01837 (v1), https://arxiv.org/abs/2408.01837v1. Original paper
   copyright (c) 2024 Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek
   Thanatipanonda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.RectGrid
public import Papers.arxiv_2408_01837.Penult

/-!
# Impartial Tic, Dual Impartial Tic, Impartial Tak, and Square-Grid Symmetries

This module constructs the canonical game digraphs, winning predicates, extremal penult-size
invariants, and dihedral grid symmetries for **Impartial Tic**, dual **Impartial Tic**, and
**Impartial Tak** on `Fin n × Fin n` (`Combinatorics.Grid.rectGridGraph n n`):

1. **Impartial Tic and dual Impartial Tic**:
   - `IsTicWin`, `ticDigraph`, `IsDualTicEmpty`, `dualTicDigraph`, and complement duality
     `ticDualIso`.
2. **Impartial Tak and extremal invariants $L(n), U(n)$**:
   - `IsTakHorizWin`, `IsTakVertWin`, `IsTakWin`, `takDigraph`, walk/path characterizations,
     straight-line and component-tag helpers (`not_isTakWin_of_componentTag`),
     `takPenultSizes`, `takMinPenult` ($L(n)$), `takMaxPenult` ($U(n)$), and the $2 \times 2$
     empty-board penult `isPenult_takDigraph_two_empty`.
3. **Dihedral grid symmetries**:
   - `gridReflX`, `gridReflY`, `gridRot180`, `gridSwap`, preserving `rectGridGraph` adjacency,
     Tic/Dual-Tic/Tak winning predicates, and penults.

## Main declarations

- `Papers.arxiv_2408_01837.IsTicWin`, `Papers.arxiv_2408_01837.ticDigraph`,
  `Papers.arxiv_2408_01837.IsDualTicEmpty`, `Papers.arxiv_2408_01837.dualTicDigraph`,
  `Papers.arxiv_2408_01837.ticDualIso`
- `Papers.arxiv_2408_01837.IsTakHorizWin`, `Papers.arxiv_2408_01837.IsTakVertWin`,
  `Papers.arxiv_2408_01837.IsTakWin`, `Papers.arxiv_2408_01837.takDigraph`,
  `Papers.arxiv_2408_01837.takPenultSizes`, `Papers.arxiv_2408_01837.takMinPenult`,
  `Papers.arxiv_2408_01837.takMaxPenult`,
  `Papers.arxiv_2408_01837.isPenult_takDigraph_two_empty`
- `Papers.arxiv_2408_01837.gridReflX`, `Papers.arxiv_2408_01837.gridReflY`,
  `Papers.arxiv_2408_01837.gridRot180`, `Papers.arxiv_2408_01837.gridSwap`

## Source correspondence

- `main.tex` (`arXiv:2408.01837v1`):
  - Section 1 & Section 2 (lines 93–165): **Impartial Tic**, dual **Impartial Tic**, and
    **Impartial Tak**; $2 \times 2$ empty-board penult.
  - Section 3 (lines 301–305) & Section 4 (lines 684–710): $L(n)$ (`takMinPenult`), $U(n)$
    (`takMaxPenult`), and square symmetries.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01837

open Function Relation
open Combinatorics.Grid

section ImpartialTic

/-- Winning predicate for **Impartial Tic** on `Fin n × Fin n`: some complete row (`y = r`) or
complete column (`x = c`) is occupied by tokens in `S`. -/
def IsTicWin (n : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  (∃ r : Fin n, ∀ x : Fin n, (x, r) ∈ S) ∨ (∃ c : Fin n, ∀ y : Fin n, (c, y) ∈ S)

/-- Definitional unfolding of `IsTicWin`. -/
lemma isTicWin_def (n : ℕ) (S : Finset (Fin n × Fin n)) :
    IsTicWin n S =
      ((∃ r : Fin n, ∀ x : Fin n, (x, r) ∈ S) ∨ (∃ c : Fin n, ∀ y : Fin n, (c, y) ∈ S)) := by
  rfl

/-- Characterization of `IsTicWin`. -/
@[simp, grind =] theorem isTicWin_iff {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsTicWin n S ↔
      (∃ r : Fin n, ∀ x : Fin n, (x, r) ∈ S) ∨ (∃ c : Fin n, ∀ y : Fin n, (c, y) ∈ S) := .rfl

/-- `IsTicWin` is monotone under subset inclusion of token configurations. -/
theorem IsTicWin.mono {n : ℕ} {S T : Finset (Fin n × Fin n)} (hST : S ⊆ T) (hS : IsTicWin n S) :
    IsTicWin n T :=
  hS.elim (fun ⟨r, hr⟩ ↦ .inl ⟨r, fun x ↦ hST (hr x)⟩)
    (fun ⟨c, hc⟩ ↦ .inr ⟨c, fun y ↦ hST (hc y)⟩)

/-- Whenever `1 ≤ n`, the completely filled $n \times n$ board wins **Impartial Tic**. -/
theorem isTicWin_univ {n : ℕ} (hn : 1 ≤ n) : IsTicWin n Finset.univ :=
  .inl ⟨⟨0, hn⟩, fun _ ↦ Finset.mem_univ _⟩

/-- The empty $n \times n$ board never satisfies `IsTicWin`. -/
theorem not_isTicWin_empty (n : ℕ) : ¬ IsTicWin n ∅ := by
  rintro (⟨r, hr⟩ | ⟨c, hc⟩)
  · exact Finset.notMem_empty (r, r) (hr r)
  · exact Finset.notMem_empty (c, c) (hc c)

/-- Game digraph of **Impartial Tic** on `Fin n × Fin n`. -/
def ticDigraph (n : ℕ) : Digraph (Finset (Fin n × Fin n)) := positionalDigraph (IsTicWin n)

/-- Definitional unfolding of `ticDigraph`. -/
lemma ticDigraph_def (n : ℕ) : ticDigraph n = positionalDigraph (IsTicWin n) := by rfl

/-- Adjacency characterization for `ticDigraph`. -/
@[simp, grind =] theorem ticDigraph_adj_iff {n : ℕ} {S T : Finset (Fin n × Fin n)} :
    (ticDigraph n).Adj S T ↔ ¬ IsTicWin n S ∧ ∃ p ∉ S, T = insert p S := positionalDigraph_adj_iff

/-- Reverse adjacency in `ticDigraph` is well-founded. -/
theorem wellFounded_flip_ticDigraph (n : ℕ) : WellFounded (flip (ticDigraph n).Adj) :=
  wellFounded_flip_positionalDigraph (IsTicWin n)

/-- `ticDigraph` is out-locally finite. -/
theorem isOutLocallyFinite_ticDigraph (n : ℕ) : (ticDigraph n).IsOutLocallyFinite :=
  isOutLocallyFinite_positionalDigraph (IsTicWin n)

/-- When `1 ≤ n`, sinks of `ticDigraph` coincide with Tic-winning configurations. -/
theorem isSink_ticDigraph_iff {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n × Fin n)} :
    (ticDigraph n).IsSink S ↔ IsTicWin n S :=
  isSink_positionalDigraph_iff_of_univ (isTicWin_univ hn)

/-- Explicit penult characterization for `ticDigraph` when `1 ≤ n`. -/
theorem isPenult_ticDigraph_iff {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n × Fin n)} :
    IsPenult (ticDigraph n) S ↔
      ¬ IsTicWin n S ∧ ∀ p ∉ S, ¬ IsTicWin n (insert p S) ∧
        ∃ q ∉ insert p S, IsTicWin n (insert q (insert p S)) :=
  isPenult_positionalDigraph_iff_of_univ (isTicWin_univ hn)

/-- Terminal predicate for dual **Impartial Tic** on `Fin n × Fin n`: some row or some column
contains no tokens of `S`. -/
def IsDualTicEmpty (n : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  (∃ r : Fin n, ∀ x : Fin n, (x, r) ∉ S) ∨ (∃ c : Fin n, ∀ y : Fin n, (c, y) ∉ S)

/-- Definitional unfolding of `IsDualTicEmpty`. -/
lemma isDualTicEmpty_def (n : ℕ) (S : Finset (Fin n × Fin n)) :
    IsDualTicEmpty n S =
      ((∃ r : Fin n, ∀ x : Fin n, (x, r) ∉ S) ∨ (∃ c : Fin n, ∀ y : Fin n, (c, y) ∉ S)) := by
  rfl

/-- Characterization of `IsDualTicEmpty`. -/
@[simp, grind =] theorem isDualTicEmpty_iff {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsDualTicEmpty n S ↔
      (∃ r : Fin n, ∀ x : Fin n, (x, r) ∉ S) ∨ (∃ c : Fin n, ∀ y : Fin n, (c, y) ∉ S) := .rfl

/-- `IsDualTicEmpty` on `S` is equivalent to `IsTicWin` on `Finset.univ \ S`. -/
theorem isDualTicEmpty_iff_isTicWin_sdiff {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsDualTicEmpty n S ↔ IsTicWin n (Finset.univ \ S) := by
  simp only [isDualTicEmpty_iff, isTicWin_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]

/-- Whenever `1 ≤ n`, the empty board is terminal for dual **Impartial Tic**. -/
theorem isDualTicEmpty_empty {n : ℕ} (hn : 1 ≤ n) : IsDualTicEmpty n ∅ :=
  .inl ⟨⟨0, hn⟩, fun _ ↦ Finset.notMem_empty _⟩

/-- The full board `Finset.univ` never satisfies `IsDualTicEmpty`. -/
theorem not_isDualTicEmpty_univ (n : ℕ) : ¬ IsDualTicEmpty n Finset.univ := by
  rw [isDualTicEmpty_iff_isTicWin_sdiff, Finset.sdiff_self]; exact not_isTicWin_empty n

/-- Game digraph of the dual token-removal version of **Impartial Tic** on `Fin n × Fin n`. -/
def dualTicDigraph (n : ℕ) : Digraph (Finset (Fin n × Fin n)) :=
  dualPositionalDigraph (IsDualTicEmpty n)

/-- Definitional unfolding of `dualTicDigraph`. -/
lemma dualTicDigraph_def (n : ℕ) : dualTicDigraph n = dualPositionalDigraph (IsDualTicEmpty n) := by
  rfl

/-- Adjacency characterization for `dualTicDigraph`. -/
@[simp, grind =] theorem dualTicDigraph_adj_iff {n : ℕ} {S T : Finset (Fin n × Fin n)} :
    (dualTicDigraph n).Adj S T ↔ ¬ IsDualTicEmpty n S ∧ ∃ p ∈ S, T = S.erase p :=
  dualPositionalDigraph_adj_iff

/-- Reverse adjacency in `dualTicDigraph` is well-founded. -/
theorem wellFounded_flip_dualTicDigraph (n : ℕ) : WellFounded (flip (dualTicDigraph n).Adj) :=
  wellFounded_flip_dualPositionalDigraph (IsDualTicEmpty n)

/-- Canonical board-complement digraph isomorphism `S ↦ Finset.univ \ S` from **Impartial Tic**
(`ticDigraph n`) onto its dual token-removal game (`dualTicDigraph n`). -/
def ticDualIso (n : ℕ) : (ticDigraph n).Iso (dualTicDigraph n) :=
  positionalDualIso fun _ ↦ isDualTicEmpty_iff_isTicWin_sdiff

/-- Definitional unfolding of `ticDualIso`. -/
lemma ticDualIso_def (n : ℕ) (S : Finset (Fin n × Fin n)) :
    ticDualIso n S = Finset.univ \ S := by
  change (positionalDualIso fun _ ↦ isDualTicEmpty_iff_isTicWin_sdiff) S = Finset.univ \ S
  exact positionalDualIso_apply _ S

/-- Forward application of `ticDualIso`. -/
@[simp, grind =] theorem ticDualIso_apply {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ticDualIso n S = Finset.univ \ S := by
  change (positionalDualIso fun _ ↦ isDualTicEmpty_iff_isTicWin_sdiff) S = Finset.univ \ S
  exact positionalDualIso_apply _ S

/-- Inverse application of `ticDualIso`. -/
@[simp, grind =] theorem ticDualIso_symm_apply {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (ticDualIso n).symm S = Finset.univ \ S := by
  change (positionalDualIso fun _ ↦ isDualTicEmpty_iff_isTicWin_sdiff).symm S = Finset.univ \ S
  exact positionalDualIso_symm_apply _ S

/-- `S` is a penult of `dualTicDigraph n` if and only if `Finset.univ \ S` is a penult of
`ticDigraph n`. -/
theorem isPenult_dualTicDigraph_iff {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (dualTicDigraph n) S ↔ IsPenult (ticDigraph n) (Finset.univ \ S) :=
  isPenult_dualPositionalDigraph_iff (fun _ ↦ isDualTicEmpty_iff_isTicWin_sdiff) S

/-- Explicit token-removal penult characterization for `dualTicDigraph` when `1 ≤ n`. -/
theorem isPenult_dualTicDigraph_iff_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin n)} :
    IsPenult (dualTicDigraph n) S ↔
      ¬ IsDualTicEmpty n S ∧ ∀ p ∈ S, ¬ IsDualTicEmpty n (S.erase p) ∧
        ∃ q ∈ S.erase p, IsDualTicEmpty n ((S.erase p).erase q) :=
  isPenult_dualPositionalDigraph_iff_of_empty (isDualTicEmpty_empty hn)

end ImpartialTic

section ImpartialTak

private lemma reachable_induce_finset_iff_exists_walk {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {u v : S} :
    (G.induce (S : Set V)).Reachable u v ↔ ∃ w : G.Walk u.1 v.1, ∀ p ∈ w.support, p ∈ S := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | @nil a =>
      refine ⟨.nil, fun p hp ↦ ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp; exact hp ▸ a.2
    | @cons a _ _ hab _ ih =>
      obtain ⟨w', hw'⟩ := ih
      refine ⟨.cons (SimpleGraph.induce_adj.mp hab) w', fun p hp ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hp
      exact hp.elim (fun h ↦ h ▸ a.2) (hw' p)
  · rintro ⟨w, hw⟩
    have hlift : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ (S : Set V)) (hb : b ∈ (S : Set V)),
        (∀ z ∈ p.support, z ∈ S) → (G.induce (S : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b p
      induction p with
      | nil => intros; exact .refl _
      | @cons x y _ hxy rest ih =>
        intro hx hz hsupp
        have hy : y ∈ (S : Set V) :=
          hsupp y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support rest))
        exact (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hxy)).trans
          (ih hy hz fun q hq ↦ hsupp q (List.mem_cons_of_mem x hq))
    exact hlift w u.2 v.2 hw

/-- Horizontal road-connection winning predicate for **Impartial Tak** on `Fin n × Fin n`: two
cells `u, v ∈ S` on the left (`u.1 = 0`) and right (`v.1 = n - 1`) boundaries are connected in the
orthogonal grid subgraph induced on `S`. -/
def IsTakHorizWin (n : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  ∃ u : S, ∃ v : S, u.1.1.val = 0 ∧ v.1.1.val = n - 1 ∧
    ((rectGridGraph n n).induce (S : Set (Fin n × Fin n))).Reachable u v

/-- Definitional unfolding of `IsTakHorizWin`. -/
lemma isTakHorizWin_def (n : ℕ) (S : Finset (Fin n × Fin n)) :
    IsTakHorizWin n S =
      (∃ u : S, ∃ v : S, u.1.1.val = 0 ∧ v.1.1.val = n - 1 ∧
        ((rectGridGraph n n).induce (S : Set (Fin n × Fin n))).Reachable u v) := by
  rfl

/-- Vertical road-connection winning predicate for **Impartial Tak** on `Fin n × Fin n`: two cells
`u, v ∈ S` on the bottom (`u.2 = 0`) and top (`v.2 = n - 1`) boundaries are connected in the
orthogonal grid subgraph induced on `S`. -/
def IsTakVertWin (n : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  ∃ u : S, ∃ v : S, u.1.2.val = 0 ∧ v.1.2.val = n - 1 ∧
    ((rectGridGraph n n).induce (S : Set (Fin n × Fin n))).Reachable u v

/-- Definitional unfolding of `IsTakVertWin`. -/
lemma isTakVertWin_def (n : ℕ) (S : Finset (Fin n × Fin n)) :
    IsTakVertWin n S =
      (∃ u : S, ∃ v : S, u.1.2.val = 0 ∧ v.1.2.val = n - 1 ∧
        ((rectGridGraph n n).induce (S : Set (Fin n × Fin n))).Reachable u v) := by
  rfl

/-- Winning predicate for **Impartial Tak** on `Fin n × Fin n`: `S` contains either a horizontal
left-to-right orthogonal road or a vertical bottom-to-top orthogonal road. -/
def IsTakWin (n : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  IsTakHorizWin n S ∨ IsTakVertWin n S

/-- Definitional unfolding of `IsTakWin`. -/
lemma isTakWin_def (n : ℕ) (S : Finset (Fin n × Fin n)) :
    IsTakWin n S = (IsTakHorizWin n S ∨ IsTakVertWin n S) := by rfl

/-- Characterization of `IsTakWin`. -/
@[simp, grind =] theorem isTakWin_iff {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsTakWin n S ↔ IsTakHorizWin n S ∨ IsTakVertWin n S := .rfl

/-- Walk characterization of `IsTakHorizWin` in `rectGridGraph`. -/
theorem isTakHorizWin_iff_exists_walk {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsTakHorizWin n S ↔
      ∃ u v : Fin n × Fin n, u.1.val = 0 ∧ v.1.val = n - 1 ∧
        ∃ w : (rectGridGraph n n).Walk u v, ∀ p ∈ w.support, p ∈ S := by
  rw [isTakHorizWin_def]
  refine ⟨fun ⟨u, v, hu, hv, hr⟩ ↦ ?_, fun ⟨u, v, hu, hv, w, hw⟩ ↦ ⟨⟨u, hw u w.start_mem_support⟩,
    ⟨v, hw v w.end_mem_support⟩, hu, hv, reachable_induce_finset_iff_exists_walk.mpr ⟨w, hw⟩⟩⟩
  obtain ⟨w, hw⟩ := reachable_induce_finset_iff_exists_walk.mp hr
  exact ⟨u.1, v.1, hu, hv, w, hw⟩

/-- Simple-path characterization of `IsTakHorizWin` via `SimpleGraph.Walk.toPath`. -/
theorem isTakHorizWin_iff_exists_isPath {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsTakHorizWin n S ↔
      ∃ u v : Fin n × Fin n, u.1.val = 0 ∧ v.1.val = n - 1 ∧
        ∃ w : (rectGridGraph n n).Walk u v, w.IsPath ∧ ∀ p ∈ w.support, p ∈ S := by
  rw [isTakHorizWin_iff_exists_walk]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨w, hw⟩ ↦ ⟨w.toPath, w.toPath.2,
      fun p hp ↦ hw p (w.support_toPath_subset_support hp)⟩, fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩

/-- Walk characterization of `IsTakVertWin` in `rectGridGraph`. -/
theorem isTakVertWin_iff_exists_walk {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsTakVertWin n S ↔
      ∃ u v : Fin n × Fin n, u.2.val = 0 ∧ v.2.val = n - 1 ∧
        ∃ w : (rectGridGraph n n).Walk u v, ∀ p ∈ w.support, p ∈ S := by
  rw [isTakVertWin_def]
  refine ⟨fun ⟨u, v, hu, hv, hr⟩ ↦ ?_, fun ⟨u, v, hu, hv, w, hw⟩ ↦ ⟨⟨u, hw u w.start_mem_support⟩,
    ⟨v, hw v w.end_mem_support⟩, hu, hv, reachable_induce_finset_iff_exists_walk.mpr ⟨w, hw⟩⟩⟩
  obtain ⟨w, hw⟩ := reachable_induce_finset_iff_exists_walk.mp hr
  exact ⟨u.1, v.1, hu, hv, w, hw⟩

/-- Simple-path characterization of `IsTakVertWin` via `SimpleGraph.Walk.toPath`. -/
theorem isTakVertWin_iff_exists_isPath {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsTakVertWin n S ↔
      ∃ u v : Fin n × Fin n, u.2.val = 0 ∧ v.2.val = n - 1 ∧
        ∃ w : (rectGridGraph n n).Walk u v, w.IsPath ∧ ∀ p ∈ w.support, p ∈ S := by
  rw [isTakVertWin_iff_exists_walk]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨w, hw⟩ ↦ ⟨w.toPath, w.toPath.2,
      fun p hp ↦ hw p (w.support_toPath_subset_support hp)⟩, fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩

/-- Introduction rule for `IsTakHorizWin` from an explicit grid walk inside `S`. -/
theorem isTakHorizWin_of_walk_mem {n : ℕ} {S : Finset (Fin n × Fin n)} {u v : Fin n × Fin n}
    (hu : u.1.val = 0) (hv : v.1.val = n - 1) (w : (rectGridGraph n n).Walk u v)
    (hw : ∀ p ∈ w.support, p ∈ S) : IsTakHorizWin n S :=
  isTakHorizWin_iff_exists_walk.mpr ⟨u, v, hu, hv, w, hw⟩

/-- Introduction rule for `IsTakVertWin` from an explicit grid walk inside `S`. -/
theorem isTakVertWin_of_walk_mem {n : ℕ} {S : Finset (Fin n × Fin n)} {u v : Fin n × Fin n}
    (hu : u.2.val = 0) (hv : v.2.val = n - 1) (w : (rectGridGraph n n).Walk u v)
    (hw : ∀ p ∈ w.support, p ∈ S) : IsTakVertWin n S :=
  isTakVertWin_iff_exists_walk.mpr ⟨u, v, hu, hv, w, hw⟩

private lemma walk_tag_eq_of_mem {n : ℕ} {α : Type*} (tag : Fin n × Fin n → α)
    {S : Finset (Fin n × Fin n)}
    (hadj : ∀ u ∈ S, ∀ v ∈ S, (rectGridGraph n n).Adj u v → tag u = tag v)
    {u v : Fin n × Fin n} (w : (rectGridGraph n n).Walk u v) (hw : ∀ p ∈ w.support, p ∈ S) :
    tag u = tag v := by
  induction w with
  | nil => rfl
  | @cons a b _ hab rest ih =>
    have ha : a ∈ S := hw a (.head _)
    have hb : b ∈ S := hw b (List.mem_cons_of_mem a rest.start_mem_support)
    exact (hadj a ha b hb hab).trans (ih fun p hp ↦ hw p (List.mem_cons_of_mem a hp))

/-- Component-invariant criterion showing `¬ IsTakWin n S`: if a coloring `tag` is constant along
grid edges inside `S` and no monochromatic pair `(u, v)` spans opposite horizontal or vertical
edges of the board, then `S` is not a Tak win. -/
theorem not_isTakWin_of_componentTag {n : ℕ} {α : Type*} {S : Finset (Fin n × Fin n)}
    (tag : Fin n × Fin n → α)
    (hadj : ∀ u ∈ S, ∀ v ∈ S, (rectGridGraph n n).Adj u v → tag u = tag v)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, tag u = tag v →
      ¬ (u.1.val = 0 ∧ v.1.val = n - 1) ∧ ¬ (u.2.val = 0 ∧ v.2.val = n - 1)) :
    ¬ IsTakWin n S := by
  rintro (hH | hV)
  · obtain ⟨u, v, hu, hv, w, hw⟩ := isTakHorizWin_iff_exists_walk.mp hH
    exact (hsep u (hw u w.start_mem_support) v (hw v w.end_mem_support)
      (walk_tag_eq_of_mem tag hadj w hw)).1 ⟨hu, hv⟩
  · obtain ⟨u, v, hu, hv, w, hw⟩ := isTakVertWin_iff_exists_walk.mp hV
    exact (hsep u (hw u w.start_mem_support) v (hw v w.end_mem_support)
      (walk_tag_eq_of_mem tag hadj w hw)).2 ⟨hu, hv⟩

/-- A horizontal straight line segment `{(x, r) | a ≤ x ≤ b}` gives a grid walk in `S`. -/
theorem exists_walk_horiz_segment {n : ℕ} {S : Finset (Fin n × Fin n)} (r : Fin n)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n)
    (hmem : ∀ x : Fin n, a ≤ x.1 → x.1 ≤ b → (x, r) ∈ S) :
    ∃ w : (rectGridGraph n n).Walk (⟨a, by omega⟩, r) (⟨b, hb⟩, r),
      ∀ p ∈ w.support, p ∈ S := by
  induction b, hab using Nat.le_induction with
  | base =>
    exact ⟨.nil, fun p hp ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
      exact hp ▸ hmem ⟨a, hb⟩ le_rfl le_rfl⟩
  | @succ k hk ih =>
    have hk_lt : k < n := by omega
    obtain ⟨w, hw⟩ := ih hk_lt fun x hx1 hx2 ↦ hmem x hx1 (by omega)
    have hadj : (rectGridGraph n n).Adj (⟨k, hk_lt⟩, r) (⟨k + 1, hb⟩, r) := by
      rw [rectGridGraph_adj, rectGridDist_def]; dsimp only; omega
    refine ⟨w.append (.cons hadj .nil), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hw p h1
    · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_singleton] at h2
      exact h2 ▸ hmem ⟨k + 1, hb⟩ (Nat.le_succ_of_le hk) le_rfl

/-- A vertical straight line segment `{(c, y) | a ≤ y ≤ b}` gives a grid walk in `S`. -/
theorem exists_walk_vert_segment {n : ℕ} {S : Finset (Fin n × Fin n)} (c : Fin n)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n)
    (hmem : ∀ y : Fin n, a ≤ y.1 → y.1 ≤ b → (c, y) ∈ S) :
    ∃ w : (rectGridGraph n n).Walk (c, ⟨a, by omega⟩) (c, ⟨b, hb⟩),
      ∀ p ∈ w.support, p ∈ S := by
  induction b, hab using Nat.le_induction with
  | base =>
    exact ⟨.nil, fun p hp ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
      exact hp ▸ hmem ⟨a, hb⟩ le_rfl le_rfl⟩
  | @succ k hk ih =>
    have hk_lt : k < n := by omega
    obtain ⟨w, hw⟩ := ih hk_lt fun y hy1 hy2 ↦ hmem y hy1 (by omega)
    have hadj : (rectGridGraph n n).Adj (c, ⟨k, hk_lt⟩) (c, ⟨k + 1, hb⟩) := by
      rw [rectGridGraph_adj, rectGridDist_def]; dsimp only; omega
    refine ⟨w.append (.cons hadj .nil), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hw p h1
    · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_singleton] at h2
      exact h2 ▸ hmem ⟨k + 1, hb⟩ (Nat.le_succ_of_le hk) le_rfl

/-- A completely filled row yields a horizontal Tak win (when `1 ≤ n`). -/
theorem isTakHorizWin_of_mem_row {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n × Fin n)} (r : Fin n)
    (hr : ∀ x : Fin n, (x, r) ∈ S) : IsTakHorizWin n S := by
  obtain ⟨w, hw⟩ := exists_walk_horiz_segment r (Nat.zero_le (n - 1)) (by omega) fun x _ _ ↦ hr x
  exact isTakHorizWin_of_walk_mem rfl rfl w hw

/-- A completely filled column yields a vertical Tak win (when `1 ≤ n`). -/
theorem isTakVertWin_of_mem_col {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n × Fin n)} (c : Fin n)
    (hc : ∀ y : Fin n, (c, y) ∈ S) : IsTakVertWin n S := by
  obtain ⟨w, hw⟩ := exists_walk_vert_segment c (Nat.zero_le (n - 1)) (by omega) fun y _ _ ↦ hc y
  exact isTakVertWin_of_walk_mem rfl rfl w hw

/-- `IsTakHorizWin` is monotone under subset inclusion of token configurations. -/
theorem IsTakHorizWin.mono {n : ℕ} {S T : Finset (Fin n × Fin n)} (hST : S ⊆ T)
    (hS : IsTakHorizWin n S) : IsTakHorizWin n T := by
  obtain ⟨u, v, hu, hv, w, hw⟩ := isTakHorizWin_iff_exists_walk.mp hS
  exact isTakHorizWin_iff_exists_walk.mpr ⟨u, v, hu, hv, w, fun p hp ↦ hST (hw p hp)⟩

/-- `IsTakVertWin` is monotone under subset inclusion of token configurations. -/
theorem IsTakVertWin.mono {n : ℕ} {S T : Finset (Fin n × Fin n)} (hST : S ⊆ T)
    (hS : IsTakVertWin n S) : IsTakVertWin n T := by
  obtain ⟨u, v, hu, hv, w, hw⟩ := isTakVertWin_iff_exists_walk.mp hS
  exact isTakVertWin_iff_exists_walk.mpr ⟨u, v, hu, hv, w, fun p hp ↦ hST (hw p hp)⟩

/-- `IsTakWin` is monotone under subset inclusion of token configurations. -/
theorem IsTakWin.mono {n : ℕ} {S T : Finset (Fin n × Fin n)} (hST : S ⊆ T)
    (hS : IsTakWin n S) : IsTakWin n T :=
  hS.elim (fun h ↦ .inl (h.mono hST)) (fun h ↦ .inr (h.mono hST))

/-- Whenever `1 ≤ n`, the completely filled $n \times n$ board wins **Impartial Tak**. -/
theorem isTakWin_univ {n : ℕ} (hn : 1 ≤ n) : IsTakWin n Finset.univ :=
  .inl (isTakHorizWin_of_mem_row hn ⟨0, hn⟩ fun _ ↦ Finset.mem_univ _)

/-- The empty $n \times n$ board never satisfies `IsTakWin`. -/
theorem not_isTakWin_empty (n : ℕ) : ¬ IsTakWin n ∅ := by
  rintro (⟨u, -⟩ | ⟨u, -⟩) <;> exact Finset.notMem_empty u.1 u.2

/-- Game digraph of **Impartial Tak** on `Fin n × Fin n`. -/
def takDigraph (n : ℕ) : Digraph (Finset (Fin n × Fin n)) := positionalDigraph (IsTakWin n)

/-- Definitional unfolding of `takDigraph`. -/
lemma takDigraph_def (n : ℕ) : takDigraph n = positionalDigraph (IsTakWin n) := by rfl

/-- Adjacency characterization for `takDigraph`. -/
@[simp, grind =] theorem takDigraph_adj_iff {n : ℕ} {S T : Finset (Fin n × Fin n)} :
    (takDigraph n).Adj S T ↔ ¬ IsTakWin n S ∧ ∃ p ∉ S, T = insert p S := positionalDigraph_adj_iff

/-- Reverse adjacency in `takDigraph` is well-founded. -/
theorem wellFounded_flip_takDigraph (n : ℕ) : WellFounded (flip (takDigraph n).Adj) :=
  wellFounded_flip_positionalDigraph (IsTakWin n)

/-- `takDigraph` is out-locally finite. -/
theorem isOutLocallyFinite_takDigraph (n : ℕ) : (takDigraph n).IsOutLocallyFinite :=
  isOutLocallyFinite_positionalDigraph (IsTakWin n)

/-- When `1 ≤ n`, sinks of `takDigraph` coincide with Tak-winning configurations. -/
theorem isSink_takDigraph_iff {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n × Fin n)} :
    (takDigraph n).IsSink S ↔ IsTakWin n S :=
  isSink_positionalDigraph_iff_of_univ (isTakWin_univ hn)

/-- Explicit penult characterization for `takDigraph` when `1 ≤ n`. -/
theorem isPenult_takDigraph_iff {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n × Fin n)} :
    IsPenult (takDigraph n) S ↔
      ¬ IsTakWin n S ∧ ∀ p ∉ S, ¬ IsTakWin n (insert p S) ∧
        ∃ q ∉ insert p S, IsTakWin n (insert q (insert p S)) :=
  isPenult_positionalDigraph_iff_of_univ (isTakWin_univ hn)

/-- Set of token counts `{|S| : S is a penult of Impartial Tak on Fin n × Fin n}`. -/
def takPenultSizes (n : ℕ) : Set ℕ :=
  Finset.card '' {S : Finset (Fin n × Fin n) | IsPenult (takDigraph n) S}

/-- Definitional unfolding of `takPenultSizes`. -/
lemma takPenultSizes_def (n : ℕ) :
    takPenultSizes n = Finset.card '' {S : Finset (Fin n × Fin n) | IsPenult (takDigraph n) S} := by
  rfl

/-- Membership characterization for `takPenultSizes`. -/
@[simp, grind =] theorem mem_takPenultSizes_iff {n k : ℕ} :
    k ∈ takPenultSizes n ↔ ∃ S : Finset (Fin n × Fin n), IsPenult (takDigraph n) S ∧ S.card = k :=
  .rfl

/-- Minimum number of tokens $L(n)$ in a penult of **Impartial Tak** on an $n \times n$ board. -/
noncomputable def takMinPenult (n : ℕ) : ℕ := sInf (takPenultSizes n)

/-- Definitional unfolding of `takMinPenult`. -/
lemma takMinPenult_def (n : ℕ) : takMinPenult n = sInf (takPenultSizes n) := by rfl

/-- Maximum number of tokens $U(n)$ in a penult of **Impartial Tak** on an $n \times n$ board. -/
noncomputable def takMaxPenult (n : ℕ) : ℕ := sSup (takPenultSizes n)

/-- Definitional unfolding of `takMaxPenult`. -/
lemma takMaxPenult_def (n : ℕ) : takMaxPenult n = sSup (takPenultSizes n) := by rfl

/-- The set `takPenultSizes n` is bounded above by `n * n`. -/
theorem bddAbove_takPenultSizes (n : ℕ) : BddAbove (takPenultSizes n) :=
  ⟨n * n, by
    rintro _ ⟨S, -, rfl⟩; simpa only [Fintype.card_prod, Fintype.card_fin] using S.card_le_univ⟩

/-- Every penult `S` of **Impartial Tak** on `Fin n × Fin n` has `takMinPenult n ≤ S.card`. -/
theorem takMinPenult_le_of_isPenult {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsPenult (takDigraph n) S) : takMinPenult n ≤ S.card := Nat.sInf_le ⟨S, hS, rfl⟩

/-- Every penult `S` of **Impartial Tak** on `Fin n × Fin n` has `S.card ≤ takMaxPenult n`. -/
theorem le_takMaxPenult_of_isPenult {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsPenult (takDigraph n) S) : S.card ≤ takMaxPenult n :=
  le_csSup (bddAbove_takPenultSizes n) ⟨S, hS, rfl⟩

/-- When `takPenultSizes n` is nonempty, `takMinPenult n` is attained by a penult. -/
theorem takMinPenult_mem_of_nonempty {n : ℕ} (h : (takPenultSizes n).Nonempty) :
    takMinPenult n ∈ takPenultSizes n := Nat.sInf_mem h

/-- When `takPenultSizes n` is nonempty, `takMaxPenult n` is attained by a penult. -/
theorem takMaxPenult_mem_of_nonempty {n : ℕ} (h : (takPenultSizes n).Nonempty) :
    takMaxPenult n ∈ takPenultSizes n := Nat.sSup_mem h (bddAbove_takPenultSizes n)

/-- On an $n \times n$ board with `2 ≤ n`, no single-token configuration wins **Impartial Tak**. -/
theorem not_isTakWin_singleton_of_two_le {n : ℕ} (hn : 2 ≤ n) (p : Fin n × Fin n) :
    ¬ IsTakWin n {p} := by
  rintro (⟨u, v, hu0, hvn, -⟩ | ⟨u, v, hu0, hvn, -⟩)
  · rw [Finset.mem_singleton.mp u.2] at hu0; rw [Finset.mem_singleton.mp v.2] at hvn; omega
  · rw [Finset.mem_singleton.mp u.2] at hu0; rw [Finset.mem_singleton.mp v.2] at hvn; omega

/-- On a $2 \times 2$ board, the empty configuration `∅` is a penult of **Impartial Tak**. -/
theorem isPenult_takDigraph_two_empty : IsPenult (takDigraph 2) ∅ := by
  rw [isPenult_takDigraph_iff (by omega)]
  refine ⟨not_isTakWin_empty 2, fun p _ ↦ ?_⟩
  have hsing : insert p (∅ : Finset (Fin 2 × Fin 2)) = {p} := by ext; simp
  rw [hsing]
  refine ⟨not_isTakWin_singleton_of_two_le (by omega) p, (p.1.rev, p.2), ?_, .inl ?_⟩
  · rw [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    have hp := p.1.isLt; rw [Fin.val_rev]; omega
  · rw [isTakHorizWin_iff_exists_walk]
    have hp := p.1.isLt
    have hadj : (rectGridGraph 2 2).Adj p (p.1.rev, p.2) := by
      rw [rectGridGraph_adj, rectGridDist_def, Fin.val_rev]; dsimp only; omega
    rcases (by omega : p.1.val = 0 ∨ p.1.val = 1) with hp0 | hp1
    · refine ⟨p, (p.1.rev, p.2), hp0, by rw [Fin.val_rev, hp0], .cons hadj .nil, fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp
    · refine ⟨(p.1.rev, p.2), p, by rw [Fin.val_rev, hp1], hp1,
        .cons hadj.symm .nil, fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp

end ImpartialTak

section GridSymmetries

private lemma involutive_finset_map_self {α : Type*} {e : α ≃ α} (he : Involutive e)
    (S : Finset α) : (S.map e.toEmbedding).map e.toEmbedding = S := by
  rw [Finset.map_map]; convert Finset.map_refl (s := S); ext x; exact he x

private lemma involutive_finset_map_iff {α : Type*} {e : α ≃ α} (he : Involutive e)
    {P : Finset α → Prop} (hP : ∀ T, P T → P (T.map e.toEmbedding)) (S : Finset α) :
    P (S.map e.toEmbedding) ↔ P S :=
  ⟨fun h ↦ involutive_finset_map_self he S ▸ hP _ h, hP S⟩

private lemma sdiff_univ_map_equiv {α : Type*} [DecidableEq α] [Fintype α] (e : α ≃ α)
    (S : Finset α) :
    Finset.univ \ S.map e.toEmbedding = (Finset.univ \ S).map e.toEmbedding := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨e.symm x, fun hx ↦ h ⟨e.symm x, hx, e.apply_symm_apply x⟩,
    e.apply_symm_apply x⟩, fun ⟨y, hy, hxy⟩ ⟨z, hz, hzx⟩ ↦ hy (e.injective (hzx.trans hxy.symm) ▸
      hz)⟩

/-- Horizontal reflection `(x, y) ↦ (x.rev, y)` across the vertical centerline of
`Fin n × Fin n`. -/
def gridReflX (n : ℕ) : Fin n × Fin n ≃ Fin n × Fin n where
  toFun p := (p.1.rev, p.2)
  invFun p := (p.1.rev, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Definitional unfolding of `gridReflX`. -/
lemma gridReflX_def (n : ℕ) (p : Fin n × Fin n) : gridReflX n p = (p.1.rev, p.2) := by rfl

/-- Evaluation of `gridReflX`. -/
@[simp, grind =] theorem gridReflX_apply {n : ℕ} (p : Fin n × Fin n) :
    gridReflX n p = (p.1.rev, p.2) := by rfl

/-- Inverse of `gridReflX`. -/
@[simp, grind =] theorem gridReflX_symm (n : ℕ) : (gridReflX n).symm = gridReflX n := by rfl

/-- `gridReflX` is an involution on `Fin n × Fin n`. -/
theorem gridReflX_involutive (n : ℕ) : Involutive (gridReflX n) := fun p ↦ by ext <;> simp

/-- Vertical reflection `(x, y) ↦ (x, y.rev)` across the horizontal centerline of
`Fin n × Fin n`. -/
def gridReflY (n : ℕ) : Fin n × Fin n ≃ Fin n × Fin n where
  toFun p := (p.1, p.2.rev)
  invFun p := (p.1, p.2.rev)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Definitional unfolding of `gridReflY`. -/
lemma gridReflY_def (n : ℕ) (p : Fin n × Fin n) : gridReflY n p = (p.1, p.2.rev) := by rfl

/-- Evaluation of `gridReflY`. -/
@[simp, grind =] theorem gridReflY_apply {n : ℕ} (p : Fin n × Fin n) :
    gridReflY n p = (p.1, p.2.rev) := by rfl

/-- Inverse of `gridReflY`. -/
@[simp, grind =] theorem gridReflY_symm (n : ℕ) : (gridReflY n).symm = gridReflY n := by rfl

/-- `gridReflY` is an involution on `Fin n × Fin n`. -/
theorem gridReflY_involutive (n : ℕ) : Involutive (gridReflY n) := fun p ↦ by ext <;> simp

/-- Point reflection ($180^\circ$ rotation) `(x, y) ↦ (x.rev, y.rev)` about the center of
`Fin n × Fin n`. -/
def gridRot180 (n : ℕ) : Fin n × Fin n ≃ Fin n × Fin n where
  toFun p := (p.1.rev, p.2.rev)
  invFun p := (p.1.rev, p.2.rev)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Definitional unfolding of `gridRot180`. -/
lemma gridRot180_def (n : ℕ) (p : Fin n × Fin n) :
    gridRot180 n p = (p.1.rev, p.2.rev) := by rfl

/-- Evaluation of `gridRot180`. -/
@[simp, grind =] theorem gridRot180_apply {n : ℕ} (p : Fin n × Fin n) :
    gridRot180 n p = (p.1.rev, p.2.rev) := by rfl

/-- Inverse of `gridRot180`. -/
@[simp, grind =] theorem gridRot180_symm (n : ℕ) : (gridRot180 n).symm = gridRot180 n := by rfl

/-- `gridRot180` is an involution on `Fin n × Fin n`. -/
theorem gridRot180_involutive (n : ℕ) : Involutive (gridRot180 n) := fun p ↦ by ext <;> simp

/-- `gridRot180` factors as `gridReflX` followed by `gridReflY`. -/
theorem gridRot180_eq_trans (n : ℕ) : gridRot180 n = (gridReflX n).trans (gridReflY n) := by
  ext <;> rfl

/-- Coordinate transpose `(x, y) ↦ (y, x)` on `Fin n × Fin n`. -/
def gridSwap (n : ℕ) : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodComm (Fin n) (Fin n)

/-- Definitional unfolding of `gridSwap`. -/
lemma gridSwap_def (n : ℕ) : gridSwap n = Equiv.prodComm (Fin n) (Fin n) := by rfl

/-- Evaluation of `gridSwap`. -/
@[simp, grind =] theorem gridSwap_apply {n : ℕ} (p : Fin n × Fin n) :
    gridSwap n p = p.swap := by rfl

/-- Inverse of `gridSwap`. -/
@[simp, grind =] theorem gridSwap_symm (n : ℕ) : (gridSwap n).symm = gridSwap n := by rfl

/-- `gridSwap` is an involution on `Fin n × Fin n`. -/
theorem gridSwap_involutive (n : ℕ) : Involutive (gridSwap n) := Prod.swap_swap

private lemma natAbs_rev_sub_rev {n : ℕ} (a b : Fin n) :
    ((a.rev : ℤ) - (b.rev : ℤ)).natAbs = ((a : ℤ) - (b : ℤ)).natAbs := by
  have := a.isLt; have := b.isLt; rw [Fin.val_rev, Fin.val_rev]; omega

/-- Horizontal reflection `gridReflX` preserves adjacency in `rectGridGraph`. -/
theorem rectGridGraph_adj_gridReflX {n : ℕ} {u v : Fin n × Fin n} :
    (rectGridGraph n n).Adj (gridReflX n u) (gridReflX n v) ↔ (rectGridGraph n n).Adj u v := by
  rw [rectGridGraph_adj, rectGridGraph_adj, rectGridDist_def, rectGridDist_def,
    gridReflX_apply, gridReflX_apply, natAbs_rev_sub_rev]

/-- Vertical reflection `gridReflY` preserves adjacency in `rectGridGraph`. -/
theorem rectGridGraph_adj_gridReflY {n : ℕ} {u v : Fin n × Fin n} :
    (rectGridGraph n n).Adj (gridReflY n u) (gridReflY n v) ↔ (rectGridGraph n n).Adj u v := by
  rw [rectGridGraph_adj, rectGridGraph_adj, rectGridDist_def, rectGridDist_def,
    gridReflY_apply, gridReflY_apply, natAbs_rev_sub_rev]

/-- Half-turn rotation `gridRot180` preserves adjacency in `rectGridGraph`. -/
theorem rectGridGraph_adj_gridRot180 {n : ℕ} {u v : Fin n × Fin n} :
    (rectGridGraph n n).Adj (gridRot180 n u) (gridRot180 n v) ↔ (rectGridGraph n n).Adj u v := by
  rw [gridRot180_eq_trans, Equiv.trans_apply, Equiv.trans_apply, rectGridGraph_adj_gridReflY,
    rectGridGraph_adj_gridReflX]

/-- Coordinate transpose `gridSwap` preserves adjacency in `rectGridGraph`. -/
theorem rectGridGraph_adj_gridSwap {n : ℕ} {u v : Fin n × Fin n} :
    (rectGridGraph n n).Adj (gridSwap n u) (gridSwap n v) ↔ (rectGridGraph n n).Adj u v := by
  rw [rectGridGraph_adj, rectGridGraph_adj, gridSwap_apply, gridSwap_apply, rectGridDist_swap]

/-- Horizontal reflection `gridReflX` preserves `IsTicWin`. -/
theorem isTicWin_map_gridReflX {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTicWin n (S.map (gridReflX n).toEmbedding) ↔ IsTicWin n S :=
  involutive_finset_map_iff (gridReflX_involutive n) (fun _ h ↦ h.elim
    (fun ⟨r, hr⟩ ↦ .inl ⟨r, fun x ↦ Finset.mem_map.mpr ⟨(x.rev, r), hr x.rev, by ext <;> simp⟩⟩)
    (fun ⟨c, hc⟩ ↦ .inr ⟨c.rev, fun y ↦ Finset.mem_map.mpr ⟨(c, y), hc y, rfl⟩⟩)) S

/-- Coordinate transpose `gridSwap` preserves `IsTicWin`. -/
theorem isTicWin_map_gridSwap {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTicWin n (S.map (gridSwap n).toEmbedding) ↔ IsTicWin n S :=
  involutive_finset_map_iff (gridSwap_involutive n) (fun _ h ↦ h.elim
    (fun ⟨r, hr⟩ ↦ .inr ⟨r, fun y ↦ Finset.mem_map.mpr ⟨(y, r), hr y, rfl⟩⟩)
    (fun ⟨c, hc⟩ ↦ .inl ⟨c, fun x ↦ Finset.mem_map.mpr ⟨(c, x), hc x, rfl⟩⟩)) S

private lemma gridReflY_eq_conj_gridSwap (n : ℕ) :
    gridReflY n = ((gridSwap n).trans (gridReflX n)).trans (gridSwap n) := by ext <;> rfl

/-- Vertical reflection `gridReflY` preserves `IsTicWin`. -/
theorem isTicWin_map_gridReflY {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTicWin n (S.map (gridReflY n).toEmbedding) ↔ IsTicWin n S := by
  rw [gridReflY_eq_conj_gridSwap, Equiv.trans_toEmbedding, Equiv.trans_toEmbedding,
    ← Finset.map_map, ← Finset.map_map, isTicWin_map_gridSwap, isTicWin_map_gridReflX,
    isTicWin_map_gridSwap]

/-- Half-turn rotation `gridRot180` preserves `IsTicWin`. -/
theorem isTicWin_map_gridRot180 {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTicWin n (S.map (gridRot180 n).toEmbedding) ↔ IsTicWin n S := by
  rw [gridRot180_eq_trans, Equiv.trans_toEmbedding, ← Finset.map_map, isTicWin_map_gridReflY,
    isTicWin_map_gridReflX]

/-- Horizontal reflection `gridReflX` preserves `IsDualTicEmpty`. -/
theorem isDualTicEmpty_map_gridReflX {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsDualTicEmpty n (S.map (gridReflX n).toEmbedding) ↔ IsDualTicEmpty n S := by
  rw [isDualTicEmpty_iff_isTicWin_sdiff, sdiff_univ_map_equiv, isTicWin_map_gridReflX,
    ← isDualTicEmpty_iff_isTicWin_sdiff]

/-- Vertical reflection `gridReflY` preserves `IsDualTicEmpty`. -/
theorem isDualTicEmpty_map_gridReflY {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsDualTicEmpty n (S.map (gridReflY n).toEmbedding) ↔ IsDualTicEmpty n S := by
  rw [isDualTicEmpty_iff_isTicWin_sdiff, sdiff_univ_map_equiv, isTicWin_map_gridReflY,
    ← isDualTicEmpty_iff_isTicWin_sdiff]

/-- Half-turn rotation `gridRot180` preserves `IsDualTicEmpty`. -/
theorem isDualTicEmpty_map_gridRot180 {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsDualTicEmpty n (S.map (gridRot180 n).toEmbedding) ↔ IsDualTicEmpty n S := by
  rw [isDualTicEmpty_iff_isTicWin_sdiff, sdiff_univ_map_equiv, isTicWin_map_gridRot180,
    ← isDualTicEmpty_iff_isTicWin_sdiff]

/-- Coordinate transpose `gridSwap` preserves `IsDualTicEmpty`. -/
theorem isDualTicEmpty_map_gridSwap {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsDualTicEmpty n (S.map (gridSwap n).toEmbedding) ↔ IsDualTicEmpty n S := by
  rw [isDualTicEmpty_iff_isTicWin_sdiff, sdiff_univ_map_equiv, isTicWin_map_gridSwap,
    ← isDualTicEmpty_iff_isTicWin_sdiff]

private lemma exists_walk_map_of_equiv {n : ℕ} (e : Fin n × Fin n ≃ Fin n × Fin n)
    (hadj : ∀ {u v : Fin n × Fin n},
      (rectGridGraph n n).Adj (e u) (e v) ↔ (rectGridGraph n n).Adj u v)
    {S : Finset (Fin n × Fin n)} {u v : Fin n × Fin n}
    (w : (rectGridGraph n n).Walk u v) (hw : ∀ p ∈ w.support, p ∈ S) :
    ∃ w' : (rectGridGraph n n).Walk (e u) (e v), ∀ q ∈ w'.support, q ∈ S.map e.toEmbedding := by
  induction w with
  | nil =>
    refine ⟨.nil, fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
    exact hq ▸ Finset.mem_map.mpr ⟨_, hw _ (.head _), rfl⟩
  | @cons a _ _ hab _ ih =>
    obtain ⟨w', hw'⟩ := ih fun p hp ↦ hw p (List.mem_cons_of_mem a hp)
    refine ⟨.cons (hadj.mpr hab) w', fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
    exact hq.elim (fun h ↦ h ▸ Finset.mem_map.mpr ⟨a, hw a (.head _), rfl⟩) (hw' q)

/-- Horizontal reflection `gridReflX` preserves `IsTakHorizWin`. -/
theorem isTakHorizWin_map_gridReflX {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakHorizWin n (S.map (gridReflX n).toEmbedding) ↔ IsTakHorizWin n S :=
  involutive_finset_map_iff (gridReflX_involutive n) (fun _ hT ↦ by
    obtain ⟨u, v, hu0, hvn, w, hw⟩ := isTakHorizWin_iff_exists_walk.mp hT
    have : 1 ≤ n := by have := u.1.isLt; omega
    obtain ⟨w', hw'⟩ := exists_walk_map_of_equiv (gridReflX n) rectGridGraph_adj_gridReflX
      w.reverse (fun p hp ↦ hw p (by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp; exact hp))
    exact isTakHorizWin_iff_exists_walk.mpr ⟨gridReflX n v, gridReflX n u,
      by change v.1.rev.val = 0; rw [Fin.val_rev, hvn]; omega,
      by change u.1.rev.val = n - 1; rw [Fin.val_rev, hu0], w', hw'⟩) S

/-- Horizontal reflection `gridReflX` preserves `IsTakVertWin`. -/
theorem isTakVertWin_map_gridReflX {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakVertWin n (S.map (gridReflX n).toEmbedding) ↔ IsTakVertWin n S :=
  involutive_finset_map_iff (gridReflX_involutive n) (fun _ hT ↦ by
    obtain ⟨u, v, hu0, hvn, w, hw⟩ := isTakVertWin_iff_exists_walk.mp hT
    obtain ⟨w', hw'⟩ := exists_walk_map_of_equiv (gridReflX n) rectGridGraph_adj_gridReflX w hw
    exact isTakVertWin_iff_exists_walk.mpr ⟨gridReflX n u, gridReflX n v, hu0, hvn, w', hw'⟩) S

/-- Horizontal reflection `gridReflX` preserves `IsTakWin`. -/
theorem isTakWin_map_gridReflX {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakWin n (S.map (gridReflX n).toEmbedding) ↔ IsTakWin n S := by
  rw [isTakWin_iff, isTakWin_iff, isTakHorizWin_map_gridReflX, isTakVertWin_map_gridReflX]

/-- Coordinate transpose `gridSwap` exchanges `IsTakHorizWin` and `IsTakVertWin`. -/
theorem isTakHorizWin_map_gridSwap {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakHorizWin n (S.map (gridSwap n).toEmbedding) ↔ IsTakVertWin n S := by
  constructor
  · intro h
    obtain ⟨u, v, hu0, hvn, w, hw⟩ := isTakHorizWin_iff_exists_walk.mp h
    obtain ⟨w', hw'⟩ := exists_walk_map_of_equiv (gridSwap n) rectGridGraph_adj_gridSwap w hw
    rw [involutive_finset_map_self (gridSwap_involutive n)] at hw'
    exact isTakVertWin_iff_exists_walk.mpr ⟨gridSwap n u, gridSwap n v, hu0, hvn, w', hw'⟩
  · intro h
    obtain ⟨u, v, hu0, hvn, w, hw⟩ := isTakVertWin_iff_exists_walk.mp h
    obtain ⟨w', hw'⟩ := exists_walk_map_of_equiv (gridSwap n) rectGridGraph_adj_gridSwap w hw
    exact isTakHorizWin_iff_exists_walk.mpr ⟨gridSwap n u, gridSwap n v, hu0, hvn, w', hw'⟩

/-- Coordinate transpose `gridSwap` exchanges `IsTakVertWin` and `IsTakHorizWin`. -/
theorem isTakVertWin_map_gridSwap {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakVertWin n (S.map (gridSwap n).toEmbedding) ↔ IsTakHorizWin n S := by
  rw [← isTakHorizWin_map_gridSwap, involutive_finset_map_self (gridSwap_involutive n)]

/-- Coordinate transpose `gridSwap` preserves `IsTakWin`. -/
theorem isTakWin_map_gridSwap {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakWin n (S.map (gridSwap n).toEmbedding) ↔ IsTakWin n S := by
  rw [isTakWin_iff, isTakWin_iff, isTakHorizWin_map_gridSwap, isTakVertWin_map_gridSwap, or_comm]

/-- Vertical reflection `gridReflY` preserves `IsTakHorizWin`. -/
theorem isTakHorizWin_map_gridReflY {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakHorizWin n (S.map (gridReflY n).toEmbedding) ↔ IsTakHorizWin n S := by
  rw [gridReflY_eq_conj_gridSwap, Equiv.trans_toEmbedding, Equiv.trans_toEmbedding,
    ← Finset.map_map, ← Finset.map_map, isTakHorizWin_map_gridSwap, isTakVertWin_map_gridReflX,
    isTakVertWin_map_gridSwap]

/-- Vertical reflection `gridReflY` preserves `IsTakVertWin`. -/
theorem isTakVertWin_map_gridReflY {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakVertWin n (S.map (gridReflY n).toEmbedding) ↔ IsTakVertWin n S := by
  rw [gridReflY_eq_conj_gridSwap, Equiv.trans_toEmbedding, Equiv.trans_toEmbedding,
    ← Finset.map_map, ← Finset.map_map, isTakVertWin_map_gridSwap, isTakHorizWin_map_gridReflX,
    isTakHorizWin_map_gridSwap]

/-- Vertical reflection `gridReflY` preserves `IsTakWin`. -/
theorem isTakWin_map_gridReflY {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakWin n (S.map (gridReflY n).toEmbedding) ↔ IsTakWin n S := by
  rw [isTakWin_iff, isTakWin_iff, isTakHorizWin_map_gridReflY, isTakVertWin_map_gridReflY]

/-- Half-turn rotation `gridRot180` preserves `IsTakHorizWin`. -/
theorem isTakHorizWin_map_gridRot180 {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakHorizWin n (S.map (gridRot180 n).toEmbedding) ↔ IsTakHorizWin n S := by
  rw [gridRot180_eq_trans, Equiv.trans_toEmbedding, ← Finset.map_map, isTakHorizWin_map_gridReflY,
    isTakHorizWin_map_gridReflX]

/-- Half-turn rotation `gridRot180` preserves `IsTakVertWin`. -/
theorem isTakVertWin_map_gridRot180 {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakVertWin n (S.map (gridRot180 n).toEmbedding) ↔ IsTakVertWin n S := by
  rw [gridRot180_eq_trans, Equiv.trans_toEmbedding, ← Finset.map_map, isTakVertWin_map_gridReflY,
    isTakVertWin_map_gridReflX]

/-- Half-turn rotation `gridRot180` preserves `IsTakWin`. -/
theorem isTakWin_map_gridRot180 {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTakWin n (S.map (gridRot180 n).toEmbedding) ↔ IsTakWin n S := by
  rw [gridRot180_eq_trans, Equiv.trans_toEmbedding, ← Finset.map_map, isTakWin_map_gridReflY,
    isTakWin_map_gridReflX]

/-- Horizontal reflection `gridReflX` preserves penults of **Impartial Tic**. -/
theorem isPenult_ticDigraph_map_gridReflX {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (ticDigraph n) (S.map (gridReflX n).toEmbedding) ↔ IsPenult (ticDigraph n) S :=
  isPenult_positionalDigraph_map_iff (gridReflX n) isTicWin_map_gridReflX S

/-- Vertical reflection `gridReflY` preserves penults of **Impartial Tic**. -/
theorem isPenult_ticDigraph_map_gridReflY {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (ticDigraph n) (S.map (gridReflY n).toEmbedding) ↔ IsPenult (ticDigraph n) S :=
  isPenult_positionalDigraph_map_iff (gridReflY n) isTicWin_map_gridReflY S

/-- Half-turn rotation `gridRot180` preserves penults of **Impartial Tic**. -/
theorem isPenult_ticDigraph_map_gridRot180 {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (ticDigraph n) (S.map (gridRot180 n).toEmbedding) ↔ IsPenult (ticDigraph n) S :=
  isPenult_positionalDigraph_map_iff (gridRot180 n) isTicWin_map_gridRot180 S

/-- Coordinate transpose `gridSwap` preserves penults of **Impartial Tic**. -/
theorem isPenult_ticDigraph_map_gridSwap {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (ticDigraph n) (S.map (gridSwap n).toEmbedding) ↔ IsPenult (ticDigraph n) S :=
  isPenult_positionalDigraph_map_iff (gridSwap n) isTicWin_map_gridSwap S

/-- Horizontal reflection `gridReflX` preserves penults of dual **Impartial Tic**. -/
theorem isPenult_dualTicDigraph_map_gridReflX {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (dualTicDigraph n) (S.map (gridReflX n).toEmbedding) ↔
      IsPenult (dualTicDigraph n) S := by
  rw [isPenult_dualTicDigraph_iff, sdiff_univ_map_equiv, isPenult_ticDigraph_map_gridReflX,
    ← isPenult_dualTicDigraph_iff]

/-- Vertical reflection `gridReflY` preserves penults of dual **Impartial Tic**. -/
theorem isPenult_dualTicDigraph_map_gridReflY {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (dualTicDigraph n) (S.map (gridReflY n).toEmbedding) ↔
      IsPenult (dualTicDigraph n) S := by
  rw [isPenult_dualTicDigraph_iff, sdiff_univ_map_equiv, isPenult_ticDigraph_map_gridReflY,
    ← isPenult_dualTicDigraph_iff]

/-- Half-turn rotation `gridRot180` preserves penults of dual **Impartial Tic**. -/
theorem isPenult_dualTicDigraph_map_gridRot180 {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (dualTicDigraph n) (S.map (gridRot180 n).toEmbedding) ↔
      IsPenult (dualTicDigraph n) S := by
  rw [isPenult_dualTicDigraph_iff, sdiff_univ_map_equiv, isPenult_ticDigraph_map_gridRot180,
    ← isPenult_dualTicDigraph_iff]

/-- Coordinate transpose `gridSwap` preserves penults of dual **Impartial Tic**. -/
theorem isPenult_dualTicDigraph_map_gridSwap {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (dualTicDigraph n) (S.map (gridSwap n).toEmbedding) ↔
      IsPenult (dualTicDigraph n) S := by
  rw [isPenult_dualTicDigraph_iff, sdiff_univ_map_equiv, isPenult_ticDigraph_map_gridSwap,
    ← isPenult_dualTicDigraph_iff]

/-- Horizontal reflection `gridReflX` preserves penults of **Impartial Tak**. -/
theorem isPenult_takDigraph_map_gridReflX {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (takDigraph n) (S.map (gridReflX n).toEmbedding) ↔ IsPenult (takDigraph n) S :=
  isPenult_positionalDigraph_map_iff (gridReflX n) isTakWin_map_gridReflX S

/-- Vertical reflection `gridReflY` preserves penults of **Impartial Tak**. -/
theorem isPenult_takDigraph_map_gridReflY {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (takDigraph n) (S.map (gridReflY n).toEmbedding) ↔ IsPenult (takDigraph n) S :=
  isPenult_positionalDigraph_map_iff (gridReflY n) isTakWin_map_gridReflY S

/-- Half-turn rotation `gridRot180` preserves penults of **Impartial Tak**. -/
theorem isPenult_takDigraph_map_gridRot180 {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (takDigraph n) (S.map (gridRot180 n).toEmbedding) ↔ IsPenult (takDigraph n) S :=
  isPenult_positionalDigraph_map_iff (gridRot180 n) isTakWin_map_gridRot180 S

/-- Coordinate transpose `gridSwap` preserves penults of **Impartial Tak**. -/
theorem isPenult_takDigraph_map_gridSwap {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsPenult (takDigraph n) (S.map (gridSwap n).toEmbedding) ↔ IsPenult (takDigraph n) S :=
  isPenult_positionalDigraph_map_iff (gridSwap n) isTakWin_map_gridSwap S

end GridSymmetries

end Papers.arxiv_2408_01837
