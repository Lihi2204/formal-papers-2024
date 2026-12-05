module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
public import PaperLib.SetTheory.Game.Impartial
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2401_07943.Periodicity

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Sum.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Forest Nim, Sprague–Grundy Integration, and Grundy Periodicity Along Rays

This module formalizes Section 5 (*Forest Nim and Grundy Numbers*, Corollary 1) of Aidan Hennessey,
*Tree and Tripod Nim* (`arXiv:2401.07943v1`), connecting Forest Nim and Tree Nim positions over
arbitrary vertex types `V : Type u` to `SetTheory.PGame` and Sprague–Grundy theory:

1. **Canonical `PGame` embedding and Grundy values**:
   - `ForestNimPos.toPGame` and `TreeNimPos.toPGame` into `SetTheory.PGame.{u}`, with
     `SetTheory.PGame.IsImpartial` and `SetTheory.PGame.IsShort` instances;
   - outcome bridges `ForestNimPos.isP_iff_toPGame_equiv_zero` and
     `ForestNimPos.isP_iff_toPGame_grundy_eq_zero`, natural-number Grundy values
     `ForestNimPos.grundy` and `TreeNimPos.grundy`, ordinal cast bridge `natCast_grundy`,
     `mex` characterization `ForestNimPos.grundy_eq_iff`, and relabeling invariance
     `ForestNimPos.grundy_mapEmbedding`.
2. **Disjunctive sum of Forest Nim games & isolated-leaf ray characterization**:
   - disjoint union `ForestNimPos.sum` on `U ⊕ W`, Sprague–Grundy XOR formula
     `ForestNimPos.grundy_sum`, and Conway equivalence `ForestNimPos.toPGame_sum_equiv`;
   - Section 5 isolated-vertex ray `ForestNimPos.isolatedRay` on `Option V` and P-completion
     theorem `ForestNimPos.pCompletion_isolatedRay` (`p.isolatedRay.pCompletion = p.grundy`).
3. **Corollary 1 (Grundy sequences along Forest Nim and Tree Nim rays)**:
   - `ForestRay.existsUnique_grundy_seq`, `ForestRay.bijective_grundy_seq`,
     `ForestRay.isAddPeriodic_grundy_seq`, and `TreeRay` counterparts culminating in
     `TreeRay.isAddPeriodic_and_bijective_grundy_seq`.

## Main declarations

- `ForestNimPos.toPGame`, `ForestNimPos.instIsImpartialToPGame`, `ForestNimPos.instIsShortToPGame`,
  `ForestNimPos.isP_iff_toPGame_equiv_zero`, `ForestNimPos.grundy`, `ForestNimPos.natCast_grundy`,
  `ForestNimPos.grundy_eq_zero_iff_isP`, `ForestNimPos.grundy_eq_iff`,
  `ForestNimPos.grundy_mapEmbedding`
- `TreeNimPos.toPGame`, `TreeNimPos.grundy`, `TreeNimPos.grundy_eq_zero_iff_isP`
- `ForestNimPos.single`, `ForestNimPos.sum`, `ForestNimPos.toPGame_sum_equiv`,
  `ForestNimPos.grundy_sum`, `ForestNimPos.isolatedRay`, `ForestNimPos.pCompletion_isolatedRay`,
  `TreeNimPos.pCompletion_isolatedRay`
- `ForestRay.bijective_grundy_seq`, `ForestRay.isAddPeriodic_grundy_seq`,
  `TreeRay.bijective_grundy_seq`, `TreeRay.isAddPeriodic_grundy_seq`,
  `TreeRay.isAddPeriodic_and_bijective_grundy_seq`

## Source correspondence

- Section 5 (`main.tex`, lines 660–671, `arXiv:2401.07943v1`): Forest Nim as the disjunctive sum of
  Tree Nim games, isolated-vertex ray P-completion characterization of `G(p)`, and Corollary 1.

## Formalization Notes

None.
-/

public section

open Function Set SimpleGraph

namespace Papers.arxiv_2401_07943

universe u v

/-! ### 1. Canonical Pre-Game Embedding and Sprague–Grundy Values -/

namespace ForestNimPos

section PGameAndGrundy

variable {V : Type u}

private lemma finite_adj_subtype (p : ForestNimPos V) :
    Finite {q : ForestNimPos V // (forestNimDigraph V).Adj p q} := by
  classical
  let opts : Finset (Σ _ : V, ℕ) :=
    (p.verts.filter fun v ↦ p.IsPlayable v).sigma fun v ↦ Finset.range (p.size v)
  have hmem : ∀ x : opts, (forestNimDigraph V).Adj p (p.move x.1.1 x.1.2) := fun x ↦ by
    obtain ⟨hv, hm⟩ := Finset.mem_sigma.mp x.2
    exact forestNimDigraph_adj.mpr
      ⟨x.1.1, (Finset.mem_filter.mp hv).2, x.1.2, Finset.mem_range.mp hm, rfl⟩
  refine Finite.of_surjective (fun x : opts ↦ ⟨p.move x.1.1 x.1.2, hmem x⟩) ?_
  rintro ⟨q, hq⟩
  obtain ⟨v, hv, m, hm, rfl⟩ := forestNimDigraph_adj.mp hq
  exact ⟨⟨⟨v, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
    ⟨(isPlayable_iff.mp hv).1, hv⟩, Finset.mem_range.mpr hm⟩⟩, rfl⟩

/-- Canonical combinatorial pre-game `p.toPGame : SetTheory.PGame.{u}` of a Forest Nim position `p`,
defined by well-founded recursion along `wellFounded_forestNimDigraph V`. -/
noncomputable def toPGame (p : ForestNimPos V) : SetTheory.PGame.{u} :=
  (wellFounded_forestNimDigraph V).fix (fun q ih ↦
    SetTheory.PGame.mk
      {q' : ForestNimPos V // (forestNimDigraph V).Adj q q'}
      {q' : ForestNimPos V // (forestNimDigraph V).Adj q q'}
      (fun q' ↦ ih q'.1 q'.2)
      (fun q' ↦ ih q'.1 q'.2)) p

/-- Recursive unfolding equation for `ForestNimPos.toPGame`. -/
theorem toPGame_def (p : ForestNimPos V) :
    p.toPGame = SetTheory.PGame.mk
      {q : ForestNimPos V // (forestNimDigraph V).Adj p q}
      {q : ForestNimPos V // (forestNimDigraph V).Adj p q}
      (fun q ↦ q.1.toPGame)
      (fun q ↦ q.1.toPGame) := by
  conv_lhs => rw [toPGame, WellFounded.fix_eq]
  rfl

private lemma leftMoves_toPGame (p : ForestNimPos V) :
    p.toPGame.LeftMoves = {q : ForestNimPos V // (forestNimDigraph V).Adj p q} := by
  rw [toPGame_def, SetTheory.PGame.leftMoves_mk]

private noncomputable def toLeftMovesToPGame (p : ForestNimPos V) :
    p.toPGame.LeftMoves ≃ {q : ForestNimPos V // (forestNimDigraph V).Adj p q} :=
  Equiv.cast (leftMoves_toPGame p)

private lemma toPGame_moveLeft' {p : ForestNimPos V} (i : p.toPGame.LeftMoves) :
    p.toPGame.moveLeft i = (toLeftMovesToPGame p i).1.toPGame :=
  SetTheory.PGame.moveLeft_of_eq_mk (toPGame_def p) (leftMoves_toPGame p) i

private lemma toPGame_moveLeft {p : ForestNimPos V}
    (q : {q : ForestNimPos V // (forestNimDigraph V).Adj p q}) :
    p.toPGame.moveLeft ((toLeftMovesToPGame p).symm q) = q.1.toPGame := by
  rw [toPGame_moveLeft', Equiv.apply_symm_apply]

/-- Every Forest Nim position defines an impartial pre-game. -/
instance instIsImpartialToPGame (p : ForestNimPos V) :
    SetTheory.PGame.IsImpartial p.toPGame := by
  induction p using (wellFounded_forestNimDigraph V).induction with
  | h p ih =>
    rw [toPGame_def]
    have : ∀ q : {q : ForestNimPos V // (forestNimDigraph V).Adj p q},
        SetTheory.PGame.IsImpartial q.1.toPGame := fun q ↦ ih q.1 q.2
    exact SetTheory.PGame.IsImpartial.of_symm _

/-- Every Forest Nim position defines a short (hereditarily finite) pre-game. -/
instance instIsShortToPGame (p : ForestNimPos V) :
    SetTheory.PGame.IsShort p.toPGame := by
  induction p using (wellFounded_forestNimDigraph V).induction with
  | h p ih =>
    rw [toPGame_def, SetTheory.PGame.isShort_mk_iff]
    exact ⟨finite_adj_subtype p, finite_adj_subtype p, fun q ↦ ih q.1 q.2, fun q ↦ ih q.1 q.2⟩

/-- A Forest Nim position `p` is a normal-play P-position iff `p.toPGame.Equiv 0`. -/
theorem isP_iff_toPGame_equiv_zero (p : ForestNimPos V) :
    p.IsP ↔ p.toPGame.Equiv 0 := by
  induction p using (wellFounded_forestNimDigraph V).induction with
  | h p ih =>
    rw [isP_iff, SetTheory.PGame.IsImpartial.equiv_zero_iff_forall_moveLeft_fuzzy_zero]
    constructor
    · intro hp i
      rw [toPGame_moveLeft', ← SetTheory.PGame.IsImpartial.not_equiv_zero_iff_fuzzy_zero,
        ← ih (toLeftMovesToPGame p i).1 (toLeftMovesToPGame p i).2]
      exact hp _ (toLeftMovesToPGame p i).2
    · intro h q hpq
      rw [ih q hpq, SetTheory.PGame.IsImpartial.not_equiv_zero_iff_fuzzy_zero,
        ← toPGame_moveLeft ⟨q, hpq⟩]
      exact h _

/-- A Forest Nim position `p` is a normal-play P-position iff `p.toPGame.grundy = 0`. -/
theorem isP_iff_toPGame_grundy_eq_zero (p : ForestNimPos V) :
    p.IsP ↔ p.toPGame.grundy = 0 :=
  (p.isP_iff_toPGame_equiv_zero).trans SetTheory.PGame.IsImpartial.equiv_zero_iff_grundy_eq_zero

/-- The natural-number **Sprague–Grundy value** `G(p)` of a Forest Nim position `p`. -/
noncomputable def grundy (p : ForestNimPos V) : ℕ :=
  (SetTheory.PGame.IsShort.exists_nat_grundy p.toPGame).choose

@[simp]
theorem natCast_grundy (p : ForestNimPos V) :
    ((p.grundy : ℕ) : Ordinal.{u}) = p.toPGame.grundy :=
  (SetTheory.PGame.IsShort.exists_nat_grundy p.toPGame).choose_spec.symm

/-- Every Forest Nim pre-game `p.toPGame` is Conway-equivalent to `nim p.grundy`. -/
theorem toPGame_equiv_nim_grundy (p : ForestNimPos V) :
    p.toPGame.Equiv (SetTheory.PGame.nim p.grundy) := by
  rw [natCast_grundy]
  exact SetTheory.PGame.IsImpartial.equiv_nim_grundy p.toPGame

/-- A Forest Nim position has Grundy value `0` if and only if it is a P-position. -/
theorem grundy_eq_zero_iff_isP (p : ForestNimPos V) :
    p.grundy = 0 ↔ p.IsP := by
  rw [← Nat.cast_eq_zero (R := Ordinal.{u}), natCast_grundy, ← isP_iff_toPGame_grundy_eq_zero]

@[simp]
theorem grundy_zero : (0 : ForestNimPos V).grundy = 0 :=
  (grundy_eq_zero_iff_isP 0).mpr isP_zero

/-- Option `mex` characterization of `ForestNimPos.grundy`. -/
theorem grundy_eq_iff {p : ForestNimPos V} {g : ℕ} :
    p.grundy = g ↔
      (∀ q, (forestNimDigraph V).Adj p q → q.grundy ≠ g) ∧
        ∀ m < g, ∃ q, (forestNimDigraph V).Adj p q ∧ q.grundy = m := by
  rw [← Nat.cast_inj (R := Ordinal.{u}), natCast_grundy, SetTheory.PGame.grundy_eq_iff]
  constructor
  · rintro ⟨hne, hex⟩
    refine ⟨fun q hpq hqg ↦ ?_, fun m hm ↦ ?_⟩
    · have hi := hne ((toLeftMovesToPGame p).symm ⟨q, hpq⟩)
      rw [toPGame_moveLeft, ← natCast_grundy, hqg] at hi
      exact hi rfl
    · obtain ⟨i, hi⟩ := hex m (Nat.cast_lt.mpr hm)
      rw [toPGame_moveLeft', ← natCast_grundy, Nat.cast_inj] at hi
      exact ⟨(toLeftMovesToPGame p i).1, (toLeftMovesToPGame p i).2, hi⟩
  · rintro ⟨hne, hex⟩
    refine ⟨fun i ↦ ?_, fun b hb ↦ ?_⟩
    · rw [toPGame_moveLeft', ← natCast_grundy, ne_eq, Nat.cast_inj]
      exact hne (toLeftMovesToPGame p i).1 (toLeftMovesToPGame p i).2
    · obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hb.le
      obtain ⟨q, hpq, hqm⟩ := hex m (Nat.cast_lt.mp hb)
      refine ⟨(toLeftMovesToPGame p).symm ⟨q, hpq⟩, ?_⟩
      rw [toPGame_moveLeft, ← natCast_grundy, hqm]

/-- Injective vertex relabeling preserves the Sprague–Grundy value of any Forest Nim position. -/
@[simp]
theorem grundy_mapEmbedding {U : Type v} (e : U ↪ V) (p : ForestNimPos U) :
    (p.mapEmbedding e).grundy = p.grundy := by
  induction p using (wellFounded_forestNimDigraph U).induction with
  | h p ih =>
    rw [grundy_eq_iff]
    obtain ⟨hne, hex⟩ := grundy_eq_iff.mp (rfl : p.grundy = p.grundy)
    refine ⟨fun q hq ↦ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨p', hp', rfl⟩ := (forestNimDigraph_adj_mapEmbedding_iff e p q).mp hq
      rw [ih p' hp']; exact hne p' hp'
    · obtain ⟨p', hp', hp'm⟩ := hex m hm
      exact ⟨p'.mapEmbedding e,
        (forestNimDigraph_adj_mapEmbedding_iff e p _).mpr ⟨p', hp', rfl⟩,
        (ih p' hp').trans hp'm⟩

/-- Injective vertex relabeling within `Type u` preserves Conway equivalence of `toPGame`. -/
theorem toPGame_mapEmbedding_equiv {U : Type u} (e : U ↪ V) (p : ForestNimPos U) :
    (p.mapEmbedding e).toPGame.Equiv p.toPGame :=
  SetTheory.PGame.IsImpartial.equiv_iff_grundy_eq.mpr
    (by rw [← natCast_grundy, ← natCast_grundy, grundy_mapEmbedding])

end PGameAndGrundy

end ForestNimPos

namespace TreeNimPos

section PGameAndGrundy

variable {V : Type u}

/-- Canonical combinatorial pre-game `p.toPGame` of a Tree Nim position `p`. -/
noncomputable def toPGame (p : TreeNimPos V) : SetTheory.PGame.{u} :=
  p.toForestNimPos.toPGame

/-- Definitional bridge `TreeNimPos.toPGame = p.toForestNimPos.toPGame`. -/
theorem toPGame_def (p : TreeNimPos V) : p.toPGame = p.toForestNimPos.toPGame := by rfl

/-- Every Tree Nim position defines an impartial pre-game. -/
instance instIsImpartialToPGame (p : TreeNimPos V) :
    SetTheory.PGame.IsImpartial p.toPGame :=
  p.toForestNimPos.instIsImpartialToPGame

/-- Every Tree Nim position defines a short (hereditarily finite) pre-game. -/
instance instIsShortToPGame (p : TreeNimPos V) :
    SetTheory.PGame.IsShort p.toPGame :=
  p.toForestNimPos.instIsShortToPGame

/-- A Tree Nim position `p` is a P-position iff `p.toPGame.Equiv 0`. -/
theorem isP_iff_toPGame_equiv_zero (p : TreeNimPos V) :
    p.IsP ↔ p.toPGame.Equiv 0 :=
  (p.isP_iff_toForestNimPos).trans p.toForestNimPos.isP_iff_toPGame_equiv_zero

/-- A Tree Nim position `p` is a P-position iff `p.toPGame.grundy = 0`. -/
theorem isP_iff_toPGame_grundy_eq_zero (p : TreeNimPos V) :
    p.IsP ↔ p.toPGame.grundy = 0 :=
  (p.isP_iff_toForestNimPos).trans p.toForestNimPos.isP_iff_toPGame_grundy_eq_zero

/-- The natural-number **Sprague–Grundy value** `G(p)` of a Tree Nim position `p`. -/
noncomputable def grundy (p : TreeNimPos V) : ℕ :=
  p.toForestNimPos.grundy

/-- Definitional bridge `TreeNimPos.grundy = p.toForestNimPos.grundy`. -/
theorem grundy_def (p : TreeNimPos V) : p.grundy = p.toForestNimPos.grundy := by rfl

@[simp]
theorem natCast_grundy (p : TreeNimPos V) :
    ((p.grundy : ℕ) : Ordinal.{u}) = p.toPGame.grundy :=
  p.toForestNimPos.natCast_grundy

/-- A Tree Nim position has Grundy value `0` if and only if it is a P-position. -/
theorem grundy_eq_zero_iff_isP (p : TreeNimPos V) :
    p.grundy = 0 ↔ p.IsP :=
  (p.toForestNimPos.grundy_eq_zero_iff_isP).trans (p.isP_iff_toForestNimPos).symm

end PGameAndGrundy

end TreeNimPos

/-! ### 2. Single-Stack Positions, Disjunctive Sum of Forest Nim, and Isolated-Leaf Rays -/

namespace ForestNimPos

section SumAndIsolatedRay

/-- Single isolated vertex stack of size `n` at `v : V` (`graph = ⊥`). -/
noncomputable def single {V : Type*} (v : V) (n : ℕ) : ForestNimPos V where
  size := Finsupp.single v n
  graph := ⊥
  adj_mem _ _ h := h.elim
  acyclic := SimpleGraph.isAcyclic_bot

@[simp]
theorem single_size {V : Type*} (v : V) (n : ℕ) :
    (single v n).size = Finsupp.single v n := by rfl

@[simp]
theorem single_graph {V : Type*} (v : V) (n : ℕ) :
    (single v n).graph = ⊥ := by rfl

private lemma single_move_self {V : Type*} (v : V) (n m : ℕ) :
    (single v n).move v m = single v m := by
  refine ForestNimPos.ext (Finsupp.ext fun x ↦ ?_)
    (SimpleGraph.ext (funext fun x ↦ funext fun y ↦ propext ?_))
  · by_cases hx : x = v
    · subst hx; rw [move_size_self, single_size, Finsupp.single_eq_same]
    · rw [move_size_of_ne _ hx, single_size, single_size, Finsupp.single_eq_of_ne hx,
        Finsupp.single_eq_of_ne hx]
  · simp only [move_graph, single_graph]
    split_ifs <;> simp [SimpleGraph.deleteIncidenceSet_adj]

private lemma forestNimDigraph_adj_single_iff {V : Type*} {v : V} {n : ℕ} {q : ForestNimPos V} :
    (forestNimDigraph V).Adj (single v n) q ↔ ∃ m < n, q = single v m := by
  rw [forestNimDigraph_adj]
  constructor
  · rintro ⟨u, hu, m, hm, rfl⟩
    have huv : u = v := by
      by_contra hne
      have hpos := mem_verts_iff.mp (isPlayable_iff.mp hu).1
      rw [single_size, Finsupp.single_eq_of_ne hne] at hpos
      exact Nat.lt_irrefl 0 hpos
    cases huv
    rw [single_size, Finsupp.single_eq_same] at hm
    exact ⟨m, hm, single_move_self v n m⟩
  · rintro ⟨m, hm, rfl⟩
    have hplay : (single v n).IsPlayable v := by
      rw [isPlayable_iff, mem_verts_iff, single_size, Finsupp.single_eq_same, single_graph]
      exact ⟨Nat.zero_le m |>.trans_lt hm, fun _ ha ↦ ha.elim⟩
    refine ⟨v, hplay, m, ?_, (single_move_self v n m).symm⟩
    rwa [single_size, Finsupp.single_eq_same]

/-- A single isolated stack `single v n` has Sprague–Grundy value `n`. -/
@[simp]
theorem grundy_single {V : Type u} (v : V) (n : ℕ) : (single v n).grundy = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [grundy_eq_iff]
    refine ⟨fun q hq ↦ ?_, fun m hm ↦ ⟨single v m,
      forestNimDigraph_adj_single_iff.mpr ⟨m, hm, rfl⟩, ih m hm⟩⟩
    obtain ⟨m, hm, rfl⟩ := forestNimDigraph_adj_single_iff.mp hq
    rw [ih m hm]; exact hm.ne

/-- The pre-game of an isolated stack `single v n` is Conway-equivalent to `nim n`. -/
theorem toPGame_single_equiv_nim {V : Type u} (v : V) (n : ℕ) :
    (single v n).toPGame.Equiv (SetTheory.PGame.nim n) :=
  SetTheory.PGame.IsImpartial.equiv_nim_iff.mpr (by rw [← natCast_grundy, grundy_single])

/-- **Disjunctive sum of Forest Nim positions** (`main.tex`, line 662): disjoint union of `p` on
`Sum.inl '' U` and `q` on `Sum.inr '' W`. -/
noncomputable def sum {U : Type*} {W : Type*} (p : ForestNimPos U) (q : ForestNimPos W) :
    ForestNimPos (U ⊕ W) where
  size := p.size.embDomain Function.Embedding.inl + q.size.embDomain Function.Embedding.inr
  graph := p.graph.sum q.graph
  adj_mem x y hadj := by
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, ne_eq]
    rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
    · rw [SimpleGraph.sum_adj_inl] at hadj
      obtain ⟨hu₁, hu₂⟩ := p.adj_mem hadj
      rw [Finsupp.mem_support_iff] at hu₁ hu₂
      have h1 : (p.size.embDomain (Function.Embedding.inl : U ↪ U ⊕ W)) (Sum.inl u₁) = p.size u₁ :=
        Finsupp.embDomain_apply_self Function.Embedding.inl p.size u₁
      have h2 : (p.size.embDomain (Function.Embedding.inl : U ↪ U ⊕ W)) (Sum.inl u₂) = p.size u₂ :=
        Finsupp.embDomain_apply_self Function.Embedding.inl p.size u₂
      omega
    · exact (SimpleGraph.not_adj_sum_inl_inr u₁ w₂ hadj).elim
    · exact (SimpleGraph.not_adj_sum_inl_inr u₂ w₁ (hadj.symm)).elim
    · rw [SimpleGraph.sum_adj_inr] at hadj
      obtain ⟨hw₁, hw₂⟩ := q.adj_mem hadj
      rw [Finsupp.mem_support_iff] at hw₁ hw₂
      have h1 : (q.size.embDomain (Function.Embedding.inr : W ↪ U ⊕ W)) (Sum.inr w₁) = q.size w₁ :=
        Finsupp.embDomain_apply_self Function.Embedding.inr q.size w₁
      have h2 : (q.size.embDomain (Function.Embedding.inr : W ↪ U ⊕ W)) (Sum.inr w₂) = q.size w₂ :=
        Finsupp.embDomain_apply_self Function.Embedding.inr q.size w₂
      omega
  acyclic := SimpleGraph.isAcyclic_sum_iff.mpr ⟨p.acyclic, q.acyclic⟩

@[simp]
theorem sum_size_inl {U : Type*} {W : Type*} (p : ForestNimPos U) (q : ForestNimPos W) (u : U) :
    (p.sum q).size (Sum.inl u) = p.size u := by
  have hnot : (Sum.inl u : U ⊕ W) ∉ Set.range (Function.Embedding.inr : W ↪ U ⊕ W) := by simp
  have hinl : (p.size.embDomain (Function.Embedding.inl : U ↪ U ⊕ W)) (Sum.inl u) = p.size u :=
    Finsupp.embDomain_apply_self Function.Embedding.inl p.size u
  change p.size.embDomain (Function.Embedding.inl : U ↪ U ⊕ W) (Sum.inl u) +
    q.size.embDomain (Function.Embedding.inr : W ↪ U ⊕ W) (Sum.inl u) = p.size u
  rw [hinl, Finsupp.embDomain_of_notMem_range _ _ _ hnot, add_zero]

@[simp]
theorem sum_size_inr {U : Type*} {W : Type*} (p : ForestNimPos U) (q : ForestNimPos W) (w : W) :
    (p.sum q).size (Sum.inr w) = q.size w := by
  have hnot : (Sum.inr w : U ⊕ W) ∉ Set.range (Function.Embedding.inl : U ↪ U ⊕ W) := by simp
  have hinr : (q.size.embDomain (Function.Embedding.inr : W ↪ U ⊕ W)) (Sum.inr w) = q.size w :=
    Finsupp.embDomain_apply_self Function.Embedding.inr q.size w
  change p.size.embDomain (Function.Embedding.inl : U ↪ U ⊕ W) (Sum.inr w) +
    q.size.embDomain (Function.Embedding.inr : W ↪ U ⊕ W) (Sum.inr w) = q.size w
  rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot, hinr, zero_add]

@[simp]
theorem sum_graph {U : Type*} {W : Type*} (p : ForestNimPos U) (q : ForestNimPos W) :
    (p.sum q).graph = p.graph.sum q.graph := by rfl

private lemma isPlayable_sum_inl_iff {U : Type*} {W : Type*} (p : ForestNimPos U)
    (q : ForestNimPos W) (u : U) :
    (p.sum q).IsPlayable (Sum.inl u) ↔ p.IsPlayable u := by
  rw [isPlayable_iff, isPlayable_iff, mem_verts_iff, mem_verts_iff, sum_size_inl, sum_graph]
  refine and_congr_right fun _ ↦ ⟨fun h a ha b hb ↦ Sum.inl.inj (h ha hb), fun h x hx y hy ↦ ?_⟩
  rcases x with a | w <;> rcases y with b | w'
  · exact congrArg Sum.inl (h hx hy)
  · exact (SimpleGraph.not_adj_sum_inl_inr (G := p.graph) (H := q.graph) u w' hy).elim
  · exact (SimpleGraph.not_adj_sum_inl_inr (G := p.graph) (H := q.graph) u w hx).elim
  · exact (SimpleGraph.not_adj_sum_inl_inr (G := p.graph) (H := q.graph) u w hx).elim

private lemma isPlayable_sum_inr_iff {U : Type*} {W : Type*} (p : ForestNimPos U)
    (q : ForestNimPos W) (w : W) :
    (p.sum q).IsPlayable (Sum.inr w) ↔ q.IsPlayable w := by
  rw [isPlayable_iff, isPlayable_iff, mem_verts_iff, mem_verts_iff, sum_size_inr, sum_graph]
  refine and_congr_right fun _ ↦ ⟨fun h a ha b hb ↦ Sum.inr.inj (h ha hb), fun h x hx y hy ↦ ?_⟩
  rcases x with u | a <;> rcases y with u' | b
  · exact (SimpleGraph.not_adj_sum_inl_inr (G := p.graph) (H := q.graph) u w hx.symm).elim
  · exact (SimpleGraph.not_adj_sum_inl_inr (G := p.graph) (H := q.graph) u w hx.symm).elim
  · exact (SimpleGraph.not_adj_sum_inl_inr (G := p.graph) (H := q.graph) u' w hy.symm).elim
  · exact congrArg Sum.inr (h hx hy)

private lemma sum_move_inl {U : Type*} {W : Type*} (p : ForestNimPos U) (q : ForestNimPos W)
    (u : U) (m : ℕ) :
    (p.sum q).move (Sum.inl u) m = (p.move u m).sum q := by
  refine ForestNimPos.ext (Finsupp.ext fun z ↦ ?_)
    (SimpleGraph.ext (funext fun x ↦ funext fun y ↦ propext ?_))
  · rcases z with u' | w'
    · by_cases hu : u' = u
      · subst hu; rw [move_size_self, sum_size_inl, move_size_self]
      · rw [move_size_of_ne _ (Sum.inl_injective.ne hu), sum_size_inl, sum_size_inl,
          move_size_of_ne _ hu]
    · rw [move_size_of_ne _ Sum.inr_ne_inl, sum_size_inr, sum_size_inr]
  · simp only [move_graph, sum_graph]
    split_ifs with hm
    · rcases x with _ | _ <;> rcases y with _ | _ <;> simp [deleteIncidenceSet_adj]
    · rfl

private lemma sum_move_inr {U : Type*} {W : Type*} (p : ForestNimPos U) (q : ForestNimPos W)
    (w : W) (m : ℕ) :
    (p.sum q).move (Sum.inr w) m = p.sum (q.move w m) := by
  refine ForestNimPos.ext (Finsupp.ext fun z ↦ ?_)
    (SimpleGraph.ext (funext fun x ↦ funext fun y ↦ propext ?_))
  · rcases z with u' | w'
    · rw [move_size_of_ne _ Sum.inl_ne_inr, sum_size_inl, sum_size_inl]
    · by_cases hw : w' = w
      · subst hw; rw [move_size_self, sum_size_inr, move_size_self]
      · rw [move_size_of_ne _ (Sum.inr_injective.ne hw), sum_size_inr, sum_size_inr,
          move_size_of_ne _ hw]
  · simp only [move_graph, sum_graph]
    split_ifs with hm
    · rcases x with _ | _ <;> rcases y with _ | _ <;> simp [deleteIncidenceSet_adj]
    · rfl

/-- Legal moves in `p.sum q` decompose into a legal move in `p` or a legal move in `q`. -/
theorem forestNimDigraph_adj_sum_iff {U : Type*} {W : Type*} {p : ForestNimPos U}
    {q : ForestNimPos W} {r : ForestNimPos (U ⊕ W)} :
    (forestNimDigraph (U ⊕ W)).Adj (p.sum q) r ↔
      (∃ p', (forestNimDigraph U).Adj p p' ∧ r = p'.sum q) ∨
        (∃ q', (forestNimDigraph W).Adj q q' ∧ r = p.sum q') := by
  rw [forestNimDigraph_adj]
  constructor
  · rintro ⟨u | w, hplay, m, hm, rfl⟩
    · rw [isPlayable_sum_inl_iff] at hplay; rw [sum_size_inl] at hm
      exact Or.inl ⟨p.move u m, forestNimDigraph_adj.mpr ⟨u, hplay, m, hm, rfl⟩,
        sum_move_inl p q u m⟩
    · rw [isPlayable_sum_inr_iff] at hplay; rw [sum_size_inr] at hm
      exact Or.inr ⟨q.move w m, forestNimDigraph_adj.mpr ⟨w, hplay, m, hm, rfl⟩,
        sum_move_inr p q w m⟩
  · rintro (⟨p', hp', rfl⟩ | ⟨q', hq', rfl⟩)
    · obtain ⟨u, hu, m, hm, rfl⟩ := forestNimDigraph_adj.mp hp'
      exact ⟨Sum.inl u, (isPlayable_sum_inl_iff p q u).mpr hu, m, by simpa using hm,
        (sum_move_inl p q u m).symm⟩
    · obtain ⟨w, hw, m, hm, rfl⟩ := forestNimDigraph_adj.mp hq'
      exact ⟨Sum.inr w, (isPlayable_sum_inr_iff p q w).mpr hw, m, by simpa using hm,
        (sum_move_inr p q w m).symm⟩

/-- **Sprague–Grundy XOR Theorem for Forest Nim**: the Grundy value of `p.sum q` equals
`p.grundy ^^^ q.grundy`. -/
@[simp]
theorem grundy_sum {U : Type u} {W : Type v} (p : ForestNimPos U) (q : ForestNimPos W) :
    (p.sum q).grundy = p.grundy ^^^ q.grundy := by
  induction p using (wellFounded_forestNimDigraph U).induction generalizing q with
  | h p ihp =>
    induction q using (wellFounded_forestNimDigraph W).induction with
    | h q ihq =>
      obtain ⟨hnep, hexp⟩ := grundy_eq_iff.mp (rfl : p.grundy = p.grundy)
      obtain ⟨hneq, hexq⟩ := grundy_eq_iff.mp (rfl : q.grundy = q.grundy)
      rw [grundy_eq_iff]
      refine ⟨fun r hr hxor ↦ ?_, fun m hm ↦ ?_⟩
      · rcases forestNimDigraph_adj_sum_iff.mp hr with ⟨p', hp', rfl⟩ | ⟨q', hq', rfl⟩
        · rw [ihp p' hp' q] at hxor
          exact hnep p' hp' (by
            have h := congrArg (fun x ↦ x ^^^ q.grundy) hxor
            simpa only [Nat.xor_xor_cancel_right] using h)
        · rw [ihq q' hq'] at hxor
          exact hneq q' hq' (by
            have h := congrArg (fun x ↦ p.grundy ^^^ x) hxor
            simpa only [Nat.xor_xor_cancel_left] using h)
      · rcases Nat.lt_xor_cases hm with hmp | hmq
        · obtain ⟨p', hp', hp'g⟩ := hexp (m ^^^ q.grundy) hmp
          refine ⟨p'.sum q, forestNimDigraph_adj_sum_iff.mpr (Or.inl ⟨p', hp', rfl⟩), ?_⟩
          rw [ihp p' hp' q, hp'g, Nat.xor_xor_cancel_right]
        · obtain ⟨q', hq', hq'g⟩ := hexq (m ^^^ p.grundy) hmq
          refine ⟨p.sum q', forestNimDigraph_adj_sum_iff.mpr (Or.inr ⟨q', hq', rfl⟩), ?_⟩
          rw [ihq q' hq', hq'g, Nat.xor_comm m p.grundy, Nat.xor_xor_cancel_left]

/-- **Conway disjunctive-sum equivalence**: `(p.sum q).toPGame` is Conway-equivalent to
`p.toPGame + q.toPGame`. -/
theorem toPGame_sum_equiv {U W : Type u} (p : ForestNimPos U) (q : ForestNimPos W) :
    (p.sum q).toPGame.Equiv (p.toPGame + q.toPGame) := by
  refine SetTheory.PGame.IsImpartial.equiv_iff_grundy_eq.mpr ?_
  rw [← natCast_grundy, grundy_sum,
    SetTheory.PGame.IsImpartial.grundy_add_of_natCast p.natCast_grundy.symm q.natCast_grundy.symm]

/-- **Section 5 isolated-vertex ray** (`main.tex`, line 662): embeds `p` onto `some '' V` inside
`Option V` and varies an unattached isolated vertex at `none` (`attach = none`). -/
noncomputable def isolatedRay {V : Type u} (p : ForestNimPos V) : ForestRay (Option V) where
  base := p.mapEmbedding ⟨Option.some, Option.some_injective V⟩
  varLeaf := none
  varLeaf_notMem := by simp
  attach := none
  attach_mem _ h := by cases h

@[simp]
theorem isolatedRay_base {V : Type u} (p : ForestNimPos V) :
    p.isolatedRay.base = p.mapEmbedding ⟨Option.some, Option.some_injective V⟩ := by rfl

@[simp]
theorem isolatedRay_varLeaf {V : Type u} (p : ForestNimPos V) :
    p.isolatedRay.varLeaf = none := by rfl

@[simp]
theorem isolatedRay_attach {V : Type u} (p : ForestNimPos V) :
    p.isolatedRay.attach = none := by rfl

/-- The `m`-th position along `p.isolatedRay` has Grundy value `p.grundy ^^^ m`. -/
@[simp]
theorem grundy_isolatedRay_seq {V : Type u} (p : ForestNimPos V) (m : ℕ) :
    (p.isolatedRay.seq m).grundy = p.grundy ^^^ m := by
  let someEmb : V ↪ Option V := ⟨Option.some, Option.some_injective V⟩
  let emb : (V ⊕ Unit) ↪ Option V :=
    { toFun := fun | Sum.inl v => some v | Sum.inr () => none
      inj' := fun a b h ↦ by
        rcases a with v₁ | ⟨⟩ <;> rcases b with v₂ | ⟨⟩
        · exact congrArg Sum.inl (Option.some.inj h)
        · cases h
        · cases h
        · rfl }
  have hseq : p.isolatedRay.seq m = (p.sum (single () m)).mapEmbedding emb := by
    refine ForestNimPos.ext (Finsupp.ext fun z ↦ ?_)
      (SimpleGraph.ext (funext fun x ↦ funext fun y ↦ propext ?_))
    · rcases z with _ | v
      · change (p.isolatedRay.seq m).size p.isolatedRay.varLeaf =
          ((p.sum (single () m)).mapEmbedding emb).size (emb (Sum.inr ()))
        rw [ForestRay.size_seq_varLeaf, mapEmbedding_size_apply, sum_size_inr, single_size,
          Finsupp.single_eq_same]
      · rw [p.isolatedRay.size_seq_of_ne (Option.some_ne_none v) m]
        change (p.isolatedRay.base).size (someEmb v) =
          ((p.sum (single () m)).mapEmbedding emb).size (emb (Sum.inl v))
        rw [isolatedRay_base, mapEmbedding_size_apply, mapEmbedding_size_apply, sum_size_inl]
    · have hg_lhs : (p.isolatedRay.seq m).graph = SimpleGraph.map someEmb p.graph := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [ForestRay.seq_zero, isolatedRay_base, mapEmbedding_graph]
        · rw [p.isolatedRay.seq_graph_of_pos hm, ForestRay.posGraph_none rfl, isolatedRay_base,
            mapEmbedding_graph]
      rw [hg_lhs, mapEmbedding_graph, SimpleGraph.map_adj, SimpleGraph.map_adj]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨Sum.inl a, Sum.inl b, (SimpleGraph.sum_adj_inl).mpr hab, rfl, rfl⟩
      · rintro ⟨a | ⟨⟩, b | ⟨⟩, hab, hx, hy⟩
        · rw [sum_graph, SimpleGraph.sum_adj_inl] at hab
          exact ⟨a, b, hab, hx, hy⟩
        · exact (SimpleGraph.not_adj_sum_inl_inr a () (sum_graph p (single () m) ▸ hab)).elim
        · exact (SimpleGraph.not_adj_sum_inl_inr b ()
            ((sum_graph p (single () m) ▸ hab).symm)).elim
        · rw [sum_graph, SimpleGraph.sum_adj_inr, single_graph] at hab
          exact hab.elim
  rw [hseq, grundy_mapEmbedding, grundy_sum, grundy_single]

/-- **Hennessey's Section 5 Grundy characterization** (`main.tex`, line 662): the P-completion of
`p.isolatedRay` equals `p.grundy`. -/
@[simp]
theorem pCompletion_isolatedRay {V : Type u} (p : ForestNimPos V) :
    p.isolatedRay.pCompletion = p.grundy :=
  ((p.isolatedRay.isP_seq_iff_eq_pCompletion (n := p.grundy)).mp
    ((grundy_eq_zero_iff_isP _).mp (by rw [grundy_isolatedRay_seq, Nat.xor_self]))).symm

end SumAndIsolatedRay

end ForestNimPos

/-- **Section 5 Grundy characterization for Tree Nim** (`main.tex`, line 662): the P-completion of
`p.toForestNimPos.isolatedRay` equals `p.grundy`. -/
theorem TreeNimPos.pCompletion_isolatedRay {V : Type u} (p : TreeNimPos V) :
    p.toForestNimPos.isolatedRay.pCompletion = p.grundy := by
  rw [TreeNimPos.grundy_def, p.toForestNimPos.pCompletion_isolatedRay]

/-! ### 3. Corollary 1: Bijectivity and Eventual Additive Periodicity Along Rays -/

namespace ForestRay

section Corollary1

variable {V : Type u}

/-- Adjoin a fixed isolated vertex stack of size `g` on `Sum.inr ()` to a `ForestRay V`. -/
private noncomputable def addIsolatedStack (R : ForestRay V) (g : ℕ) : ForestRay (V ⊕ Unit) where
  base := R.base.sum (ForestNimPos.single () g)
  varLeaf := Sum.inl R.varLeaf
  varLeaf_notMem := by
    rw [ForestNimPos.mem_verts_iff, ForestNimPos.sum_size_inl, R.size_base_varLeaf]
    exact Nat.lt_irrefl 0
  attach := R.attach.map Sum.inl
  attach_mem z hz := by
    rcases ha : R.attach with _ | v
    · rw [ha] at hz; cases hz
    · rw [ha] at hz; cases Option.some.inj hz
      rw [ForestNimPos.mem_verts_iff, ForestNimPos.sum_size_inl]
      exact ForestNimPos.mem_verts_iff.mp (R.attach_mem v ha)

private lemma addIsolatedStack_seq (R : ForestRay V) (g n : ℕ) :
    (R.addIsolatedStack g).seq n = (R.seq n).sum (ForestNimPos.single () g) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [addIsolatedStack]
  · refine ForestNimPos.ext (Finsupp.ext fun z ↦ ?_)
      (SimpleGraph.ext (funext fun x ↦ funext fun y ↦ propext ?_))
    · rcases z with u | ⟨⟩
      · by_cases hu : u = R.varLeaf
        · subst hu
          change ((R.addIsolatedStack g).seq n).size (R.addIsolatedStack g).varLeaf = _
          rw [size_seq_varLeaf, ForestNimPos.sum_size_inl, size_seq_varLeaf]
        · rw [(R.addIsolatedStack g).size_seq_of_ne (Sum.inl_injective.ne hu) n,
            ForestNimPos.sum_size_inl, R.size_seq_of_ne hu n]
          exact ForestNimPos.sum_size_inl R.base (ForestNimPos.single () g) u
      · rw [(R.addIsolatedStack g).size_seq_of_ne Sum.inr_ne_inl n, ForestNimPos.sum_size_inr]
        exact ForestNimPos.sum_size_inr R.base (ForestNimPos.single () g) ()
    · rw [(R.addIsolatedStack g).seq_graph_of_pos hn, ForestNimPos.sum_graph,
        R.seq_graph_of_pos hn]
      rcases ha : R.attach with _ | v
      · have ha' : (R.addIsolatedStack g).attach = none := by simp [addIsolatedStack, ha]
        rw [posGraph_none ha', posGraph_none ha]; rfl
      · have ha' : (R.addIsolatedStack g).attach = some (Sum.inl v) := by
          simp [addIsolatedStack, ha]
        rw [posGraph_some ha', posGraph_some ha]
        change (R.base.graph.sum ⊥ ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inl R.varLeaf)).Adj x y ↔ _
        rcases x with u₁ | ⟨⟩ <;> rcases y with u₂ | ⟨⟩ <;>
          simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj]

/-- **Corollary 1 (Unique attainment on Forest Nim rays)**: for every ray `R : ForestRay V` and
`g : ℕ`, there is a unique index `n : ℕ` with `(R.seq n).grundy = g`. -/
theorem existsUnique_grundy_seq (R : ForestRay V) (g : ℕ) :
    ∃! n : ℕ, (R.seq n).grundy = g := by
  have hiff : ∀ n : ℕ, (R.seq n).grundy = g ↔ ((R.addIsolatedStack g).seq n).IsP := fun n ↦ by
    rw [addIsolatedStack_seq, ← ForestNimPos.grundy_eq_zero_iff_isP, ForestNimPos.grundy_sum,
      ForestNimPos.grundy_single, Nat.xor_eq_zero_iff]
  simp_rw [hiff]
  exact (R.addIsolatedStack g).existsUnique_isP_seq

/-- **Corollary 1 (Bijectivity on Forest Nim rays)** (`main.tex`, lines 664–666): along any Forest
Nim ray `R`, `n ↦ (R.seq n).grundy` is bijective ("contains every integer once"). -/
theorem bijective_grundy_seq (R : ForestRay V) :
    Bijective (fun n ↦ (R.seq n).grundy) :=
  (Function.bijective_iff_existsUnique _).mpr R.existsUnique_grundy_seq

private lemma pCompletion_eq_of_isP_seq_iff {U : Type*} {W : Type*} {R₁ : ForestRay U}
    {R₂ : ForestRay W} (h : ∀ m : ℕ, (R₁.seq m).IsP ↔ (R₂.seq m).IsP) :
    R₁.pCompletion = R₂.pCompletion :=
  ((R₁.isP_seq_iff_eq_pCompletion (n := R₂.pCompletion)).mp
    ((h R₂.pCompletion).mpr R₂.isP_seq_pCompletion)).symm

/-- **Corollary 1 (Additive periodicity on Forest Nim rays)** (`main.tex`, lines 664–666): for
every `R : ForestRay V`, `n ↦ (R.seq n).grundy` is eventually additively periodic. -/
theorem isAddPeriodic_grundy_seq (R : ForestRay V) :
    IsAddPeriodic (fun n ↦ (R.seq n).grundy) := by
  classical
  rw [← IsAddPeriodic.shift_iff]
  let someEmb : V ↪ Option V := ⟨Option.some, Option.some_injective V⟩
  let S : Finset V := (R.seq 1).verts
  have hS_eq : S = insert R.varLeaf R.base.verts := R.verts_seq_of_pos Nat.one_pos
  let Ufin : Finset (Option V) := insert none (S.map someEmb)
  let U : Type u := {x : Option V // x ∈ Ufin}
  let emb : U ↪ Option V := Function.Embedding.subtype _
  let G_opt : SimpleGraph (Option V) := SimpleGraph.map someEmb R.posGraph
  have hG_opt_acyc : G_opt.IsAcyclic := by
    have h1 : G_opt = ((R.seq 1).mapEmbedding someEmb).graph := by
      rw [ForestNimPos.mapEmbedding_graph, R.seq_graph_of_pos Nat.one_pos]
    exact h1 ▸ ((R.seq 1).mapEmbedding someEmb).acyclic
  let G : SimpleGraph U := G_opt.induce (Ufin : Set (Option V))
  let u_iso : U := ⟨none, Finset.mem_insert_self _ _⟩
  let u_var : U := ⟨some R.varLeaf, Finset.mem_insert_of_mem
    (Finset.mem_map.mpr ⟨R.varLeaf, hS_eq ▸ Finset.mem_insert_self _ _, rfl⟩)⟩
  have hsub_iso : (G.neighborSet u_iso).Subsingleton := by
    intro a ha; change G_opt.Adj none a.1 at ha; simp [G_opt, SimpleGraph.map_adj] at ha
  have hsub_var : (G.neighborSet u_var).Subsingleton := by
    intro a ha b hb
    change G_opt.Adj (some R.varLeaf) a.1 at ha
    change G_opt.Adj (some R.varLeaf) b.1 at hb
    rw [SimpleGraph.map_adj] at ha hb
    obtain ⟨x₁, y₁, hadj₁, hx₁, hy₁⟩ := ha
    obtain ⟨x₂, y₂, hadj₂, hx₂, hy₂⟩ := hb
    cases Option.some.inj hx₁; cases Option.some.inj hx₂
    have hns := R.neighborSet_posGraph_varLeaf
    have h₁ : R.attach = some y₁ := Set.ext_iff.mp hns y₁ |>.mp hadj₁
    have h₂ : R.attach = some y₂ := Set.ext_iff.mp hns y₂ |>.mp hadj₂
    exact Subtype.ext (hy₁.symm.trans (Option.some.inj (h₁.symm.trans h₂) ▸ hy₂))
  let baseSize : U → ℕ := fun u ↦ match u.1 with | none => 0 | some v => R.base.size v
  have hbaseSize_pos : ∀ u : U, u ≠ u_iso → u ≠ u_var → 0 < baseSize u := by
    rintro ⟨x, hx⟩ hne_iso hne_var
    rcases Finset.mem_insert.mp hx with rfl | hx_map
    · exact (hne_iso rfl).elim
    · obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hx_map
      rcases Finset.mem_insert.mp (hS_eq ▸ hvS) with rfl | hv_base
      · exact (hne_var rfl).elim
      · exact ForestNimPos.mem_verts_iff.mp hv_base
  let L := {u : U // (G.neighborSet u).Subsingleton}
  let W : NimWorld U (Fintype.card L) :=
    { graph := G
      acyclic := hG_opt_acyc.induce _
      innerSize := baseSize
      innerSize_pos := fun u hu ↦ hbaseSize_pos u (fun h ↦ hu (h ▸ hsub_iso))
        (fun h ↦ hu (h ▸ hsub_var))
      leafEquiv := (Fintype.equivFin L).symm }
  obtain ⟨ax₁, hax₁⟩ := W.exists_leaf_of_subsingleton hsub_iso
  obtain ⟨ax₂, hax₂⟩ := W.exists_leaf_of_subsingleton hsub_var
  have hax_ne : ax₁ ≠ ax₂ := fun h ↦ by
    cases congrArg Subtype.val (hax₁.symm.trans ((congrArg W.leaf h).trans hax₂))
  let B : Biray W :=
    { axis₁ := ax₁
      axis₂ := ax₂
      axis_ne := hax_ne
      fixed := fun j ↦ baseSize (W.leaf j)
      fixed_axis₁ := by rw [hax₁]
      fixed_axis₂ := by rw [hax₂]; exact R.size_base_varLeaf
      fixed_pos := fun j hj1 hj2 ↦ hbaseSize_pos (W.leaf j)
        (fun h ↦ hj1 (W.leaf_injective (h.trans hax₁.symm)))
        (fun h ↦ hj2 (W.leaf_injective (h.trans hax₂.symm))) }
  have hray_map : ∀ n m : ℕ,
      ((W.rayOf (B.ray (n + 1) (Nat.succ_pos n))).seq m).mapEmbedding emb =
        ((R.seq (n + 1)).isolatedRay).seq m := by
    intro n m
    rw [B.rayOf_ray_seq (n + 1) (Nat.succ_pos n) m]
    refine ForestNimPos.ext (Finsupp.ext fun z ↦ ?_)
      (SimpleGraph.ext (funext fun x ↦ funext fun y ↦ propext ?_))
    · by_cases hz : z ∈ Ufin
      · let u : U := ⟨z, hz⟩
        change ((B.pos m (n + 1) _).mapEmbedding emb).size (emb u) = _
        rw [ForestNimPos.mapEmbedding_size_apply, Biray.pos_def, W.posOf_size_apply]
        by_cases hu_iso : u = u_iso
        · have hzu : z = none := congrArg Subtype.val hu_iso
          have hul : W.leaf B.axis₁ = u := hax₁.trans hu_iso.symm
          rw [← hul, W.sizeFn_leaf, B.coords_apply_axis₁, hzu]
          exact (((R.seq (n + 1)).isolatedRay).size_seq_varLeaf m).symm
        · by_cases hu_var : u = u_var
          · have hzu : z = some R.varLeaf := congrArg Subtype.val hu_var
            have hul : W.leaf B.axis₂ = u := hax₂.trans hu_var.symm
            rw [← hul, W.sizeFn_leaf, B.coords_apply_axis₂, hzu,
              ((R.seq (n + 1)).isolatedRay).size_seq_of_ne (Option.some_ne_none _) m,
              ForestNimPos.isolatedRay_base]
            have h1 := ForestNimPos.mapEmbedding_size_apply
              (⟨Option.some, Option.some_injective V⟩ : V ↪ Option V) (R.seq (n + 1)) R.varLeaf
            have h2 : (R.seq (n + 1)).size R.varLeaf = n + 1 := R.size_seq_varLeaf (n + 1)
            exact (h1.trans h2).symm
          · rcases Finset.mem_insert.mp hz with rfl | hz_map
            · exact (hu_iso rfl).elim
            · obtain ⟨v, _, hzv⟩ := Finset.mem_map.mp hz_map
              have hzv' : z = some v := hzv.symm
              subst hzv'
              have hv_ne : v ≠ R.varLeaf := fun hv ↦ hu_var (Subtype.ext (congrArg some hv))
              have hlhs : W.sizeFn (B.coords m (n + 1) (Or.inr (Nat.succ_ne_zero n))).1 u =
                  R.base.size v := by
                by_cases hsub : (W.graph.neighborSet u).Subsingleton
                · obtain ⟨j, hj⟩ := W.exists_leaf_of_subsingleton hsub
                  have hj1 : j ≠ B.axis₁ := fun h ↦ hu_iso (hj.symm.trans (h ▸ hax₁))
                  have hj2 : j ≠ B.axis₂ := fun h ↦ hu_var (hj.symm.trans (h ▸ hax₂))
                  rw [← hj, W.sizeFn_leaf, B.coords_apply_of_ne _ _ _ hj1 hj2]
                  change baseSize (W.leaf j) = R.base.size v
                  rw [hj]
                · exact W.sizeFn_of_not_subsingleton _ hsub
              rw [hlhs, ((R.seq (n + 1)).isolatedRay).size_seq_of_ne (Option.some_ne_none v) m,
                ForestNimPos.isolatedRay_base]
              have h1 := ForestNimPos.mapEmbedding_size_apply
                (⟨Option.some, Option.some_injective V⟩ : V ↪ Option V) (R.seq (n + 1)) v
              have h2 : (R.seq (n + 1)).size v = R.base.size v := R.size_seq_of_ne hv_ne (n + 1)
              exact (h1.trans h2).symm
      · have hnot : z ∉ Set.range emb := by rintro ⟨⟨_, hmem⟩, rfl⟩; exact hz hmem
        rw [ForestNimPos.mapEmbedding_size, Finsupp.embDomain_of_notMem_range _ _ _ hnot]
        rcases z with _ | v
        · exact (hz (Finset.mem_insert_self _ _)).elim
        · have hv_notS : v ∉ S := fun hv ↦
            hz (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
          rw [((R.seq (n + 1)).isolatedRay).size_seq_of_ne (Option.some_ne_none v) m,
            ForestNimPos.isolatedRay_base]
          have h1 := ForestNimPos.mapEmbedding_size_apply
            (⟨Option.some, Option.some_injective V⟩ : V ↪ Option V) (R.seq (n + 1)) v
          change 0 = (ForestNimPos.mapEmbedding
            (⟨Option.some, Option.some_injective V⟩ : V ↪ Option V) (R.seq (n + 1))).size
            ((⟨Option.some, Option.some_injective V⟩ : V ↪ Option V) v)
          rw [h1]
          have hv_ne : v ≠ R.varLeaf := fun hv ↦ hv_notS (hS_eq ▸ hv ▸ Finset.mem_insert_self _ _)
          have hv_notB : v ∉ R.base.verts := fun hv ↦
            hv_notS (hS_eq ▸ Finset.mem_insert_of_mem hv)
          rw [R.size_seq_of_ne hv_ne (n + 1)]
          by_contra hpos
          exact hv_notB (ForestNimPos.mem_verts_iff.mpr (Nat.pos_of_ne_zero (Ne.symm hpos)))
    · have hg_rhs : (((R.seq (n + 1)).isolatedRay).seq m).graph = G_opt := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [ForestRay.seq_zero, ForestNimPos.isolatedRay_base, ForestNimPos.mapEmbedding_graph,
            R.seq_graph_of_pos (Nat.succ_pos n)]
        · rw [((R.seq (n + 1)).isolatedRay).seq_graph_of_pos hm, ForestRay.posGraph_none rfl,
            ForestNimPos.isolatedRay_base, ForestNimPos.mapEmbedding_graph,
            R.seq_graph_of_pos (Nat.succ_pos n)]
      have hg_lhs : (B.pos m (n + 1) (Or.inr (Nat.succ_ne_zero n))).graph = G := by
        rw [Biray.pos_def]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [W.posOf_graph_of_eq_zero (B.coords_apply_axis₁ 0 (n + 1) _)]
          change G.deleteIncidenceSet (W.leaf ax₁) = G
          rw [hax₁]; ext a b; simp only [deleteIncidenceSet_adj]
          refine ⟨fun h ↦ h.1, fun hab ↦ ⟨hab, ?_, ?_⟩⟩
          · intro ha; subst ha; change G_opt.Adj none b.1 at hab
            simp [G_opt, SimpleGraph.map_adj] at hab
          · intro hb; subst hb; change G_opt.Adj a.1 none at hab
            simp [G_opt, SimpleGraph.map_adj] at hab
        · refine W.posOf_graph_of_pos fun j ↦ ?_
          by_cases hj1 : j = B.axis₁
          · subst hj1; rw [B.coords_apply_axis₁]; exact hm
          · by_cases hj2 : j = B.axis₂
            · subst hj2; rw [B.coords_apply_axis₂]; exact Nat.succ_pos n
            · rw [B.coords_apply_of_ne _ _ _ hj1 hj2]; exact B.fixed_pos j hj1 hj2
      rw [ForestNimPos.mapEmbedding_graph, hg_lhs, hg_rhs, SimpleGraph.map_adj]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
      · intro hab
        have hab' : (SimpleGraph.map someEmb R.posGraph).Adj x y := hab
        rw [SimpleGraph.map_adj] at hab'
        obtain ⟨va, vb, hvab, rfl, rfl⟩ := hab'
        rw [← R.seq_graph_of_pos Nat.one_pos] at hvab
        obtain ⟨hva, hvb⟩ := (R.seq 1).adj_mem hvab
        rw [← ForestNimPos.verts_def] at hva hvb
        exact ⟨⟨some va, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨va, hva, rfl⟩)⟩,
          ⟨some vb, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨vb, hvb, rfl⟩)⟩,
          hab, rfl, rfl⟩
  have hcomp_eq : (fun n ↦ (R.seq (n + 1)).grundy) = B.completionSeq := by
    funext n
    rw [← (R.seq (n + 1)).pCompletion_isolatedRay, B.completionSeq_def]
    exact pCompletion_eq_of_isP_seq_iff fun m ↦ by
      rw [← hray_map n m, ForestNimPos.isP_mapEmbedding_iff]
  rw [hcomp_eq]
  exact B.isAddPeriodic_completionSeq

/-- **Corollary 1 for Forest Nim rays** (`main.tex`, lines 664–666): along any `ForestRay V`, the
Grundy sequence `n ↦ (R.seq n).grundy` is eventually additively periodic and bijective. -/
theorem isAddPeriodic_and_bijective_grundy_seq (R : ForestRay V) :
    IsAddPeriodic (fun n ↦ (R.seq n).grundy) ∧ Bijective (fun n ↦ (R.seq n).grundy) :=
  ⟨R.isAddPeriodic_grundy_seq, R.bijective_grundy_seq⟩

end Corollary1

end ForestRay

namespace TreeRay

section Corollary1

variable {V : Type u}

/-- **Corollary 1 (Unique attainment on Tree Nim rays)** (`main.tex`, lines 664–666): for every
`R : TreeRay V` and `g : ℕ`, there is a unique `n : ℕ` with `(R.seq n).grundy = g`. -/
theorem existsUnique_grundy_seq (R : TreeRay V) (g : ℕ) :
    ∃! n : ℕ, (R.seq n).grundy = g := by
  simp_rw [TreeNimPos.grundy_def, R.toForestNimPos_seq]
  exact R.toForestRay.existsUnique_grundy_seq g

/-- **Corollary 1 (Bijectivity on Tree Nim rays)** (`main.tex`, lines 664–666): along any Tree Nim
ray `R`, the sequence `n ↦ (R.seq n).grundy` contains every natural number once. -/
theorem bijective_grundy_seq (R : TreeRay V) :
    Bijective (fun n ↦ (R.seq n).grundy) := by
  have heq : (fun n ↦ (R.seq n).grundy) = fun n ↦ (R.toForestRay.seq n).grundy := by
    funext n; rw [TreeNimPos.grundy_def, R.toForestNimPos_seq]
  rw [heq]
  exact R.toForestRay.bijective_grundy_seq

/-- **Corollary 1 (Additive periodicity on Tree Nim rays)** (`main.tex`, lines 664–666): along any
Tree Nim ray `R`, the sequence `n ↦ (R.seq n).grundy` is eventually additively periodic. -/
theorem isAddPeriodic_grundy_seq (R : TreeRay V) :
    IsAddPeriodic (fun n ↦ (R.seq n).grundy) := by
  have heq : (fun n ↦ (R.seq n).grundy) = fun n ↦ (R.toForestRay.seq n).grundy := by
    funext n; rw [TreeNimPos.grundy_def, R.toForestNimPos_seq]
  rw [heq]
  exact R.toForestRay.isAddPeriodic_grundy_seq

/-- **Corollary 1** (`main.tex`, lines 664–666): given any ray `{r_n}_{n=0}^∞` of Tree Nim
positions, the Grundy sequence `{G(r_n)}_{n=0}^∞` is eventually additively periodic and contains
every natural number once. -/
theorem isAddPeriodic_and_bijective_grundy_seq (R : TreeRay V) :
    IsAddPeriodic (fun n ↦ (R.seq n).grundy) ∧ Bijective (fun n ↦ (R.seq n).grundy) :=
  ⟨R.isAddPeriodic_grundy_seq, R.bijective_grundy_seq⟩

end Corollary1

end TreeRay

end Papers.arxiv_2401_07943
