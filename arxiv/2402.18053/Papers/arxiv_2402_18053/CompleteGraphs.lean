module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Kritschgau, tahda queer, Cyrus
   Young, Wohua Zhou, "Note on vertex disjoint rainbow triangles in edge-colored graphs",
   arXiv:2402.18053, https://arxiv.org/abs/2402.18053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.AntiRamseyClique
public import Papers.arxiv_2402_18053.Constructions

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Proper `mK₃` Threshold for Complete Edge-Colored Graphs

This module formalizes Section 4 of `arXiv:2402.18053` (Kritschgau, queer, Young, Zhou), proving
the sharp color-count threshold guaranteeing `m` vertex-disjoint rainbow triangles (`HasProperMK3`)
in complete graphs on `n ≥ 9m + 8` vertices, proved under standard Lean axioms.

## Main declarations

- `induceTopColoring`: induced edge coloring of the complete graph on a vertex subset
  `S : Finset V`, together with `card_colorFinset_induceTopColoring_univ`,
  `card_colorFinset_induceTopColoring_sdiff`, and `card_colorFinset_induceTopColoring_erase`.
- `satStep`, `algoSeq`, `algoTermStep`: the greedy vertex-deletion algorithm deleting either a
  single vertex with high sequential ideal saturation (`seqIdealSatCount`) or a rainbow triangle
  with low color saturation (`saturatedColorCount`), together with cardinality-drop and termination
  API.
- `hasProperMK3_algoSeq`, `algoTermStep_lt_of_not_hasProperMK3`,
  `not_hasProperMK3_one_algoTermStep`, `card_colorFinset_algoTermStep_le`,
  `card_colorFinset_step_le`, `card_colorFinset_le_of_not_hasProperMK3`: the reverse-induction
  extension, termination triangle-freeness, per-step color loss bound, and telescoping color bound.
- `complete_top_properMK3_of_lt_card_colorFinset`, `complete_properMK3_of_lt_card_colorFinset`:
  if `G` is complete on `n ≥ 9m + 8` vertices (`m ≥ 1`) and
  `#C.colorFinset > m * n - (m + 1).choose 2`, then `C` admits a proper `mK₃`.
- `saturatedColorCount_gallaiTn_le_card`, `gallaiTn_satStep_zero_none`: saturation bound for
  Gallai colorings and explicit counterexample showing that the greedy algorithm terminates at step
  `0` on `gallaiTn 26` for `m = 2, n = 26`.
- `exists_thm_main2_witness_fin_twentySix`: algebraic non-vacuity witness on `Fin 26` (`325`
  colors).

## Source correspondence

Corresponds to Section 4 (the proof of the complete-graph theorem) of `arXiv:2402.18053`:
- Induced complete subgraphs and color-count deletion formulas (`c(G - A) = c(G) - d^s_G(A)`).
- The 4-step greedy deletion algorithm (`satStep`, `algoSeq`, `algoTermStep`).
- Reverse induction extending `(k - i)K₃` from `G_{i+1}` to `G_i` and deducing `k < m`.
- Triangle-freeness and color-count bound at termination `G_k`, per-step color-loss bound, and
  telescoping upper bound `#C.colorFinset ≤ m * n - (m + 1).choose 2`.
- Complete-graph theorem for both `⊤ : SimpleGraph V` and general `{G : SimpleGraph V}` with
  `G = ⊤`.

## Formalization notes

- In Section 4 (`paper.tex`, line 639, inside the second claim of the complete-graph proof), the
  proof assumes `m ≥ 2`, `n ≥ 9m + 8`, and that the complete graph `G` admits no proper `mK₃`
  (deferring the assumption `c(G) > m * n - (m + 1).choose 2` until after the second claim), and
  then asserts `k ≥ 1` at termination. This intermediate claim `k ≥ 1` does not follow from the
  hypotheses present at that point: for `m = 2` and `n = 26`, the Gallai coloring `gallaiTn 26`
  satisfies `9 * 2 + 8 ≤ 26` and `¬ HasProperMK3 (gallaiTn 26) 2`, yet terminates immediately at
  `k = 0` (`gallaiTn_satStep_zero_none`). The telescoping inequality `∑_{i=1}^k W(G_i) + c(G_k) ≤
  ∑_{i=1}^{k+1} (n - i) ≤ ∑_{i=1}^m (n - i)` still holds when `k = 0` because `k < m` gives
  `k + 1 ≤ m`, so `k ≥ 1` is unnecessary for the main theorem.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2402_18053

/-! ### 1. Induced Complete Subgraphs -/

section InducedCompleteSubgraphs

variable {V K : Type*}

/-- The edge coloring of the complete graph on `S : Finset V` induced by pulling back
`C : (⊤ : SimpleGraph V).EdgeLabeling K` along `Subtype.val`. -/
def induceTopColoring (C : (⊤ : SimpleGraph V).EdgeLabeling K) (S : Finset V) :
    (⊤ : SimpleGraph S).EdgeLabeling K :=
  C.pullback ⟨Subtype.val, Subtype.coe_ne_coe.mpr⟩

/-- Definitional expansion of `induceTopColoring`. -/
lemma induceTopColoring_def (C : (⊤ : SimpleGraph V).EdgeLabeling K) (S : Finset V) :
    induceTopColoring C S = C.pullback ⟨Subtype.val, Subtype.coe_ne_coe.mpr⟩ := rfl

/-- Evaluation of `induceTopColoring` on distinct vertices `a ≠ b` in `S`. -/
@[simp, grind =]
lemma induceTopColoring_get (C : (⊤ : SimpleGraph V).EdgeLabeling K) (S : Finset V)
    (a b : S) (h : a ≠ b) :
    (induceTopColoring C S).get a b h = C.get a.1 b.1 (Subtype.coe_ne_coe.mpr h) := rfl

/-- Evaluation of `induceTopColoring` on an edge of `⊤ : SimpleGraph S`. -/
@[simp]
lemma induceTopColoring_apply (C : (⊤ : SimpleGraph V).EdgeLabeling K) (S : Finset V)
    (e : (⊤ : SimpleGraph S).edgeSet) :
    induceTopColoring C S e =
      C (SimpleGraph.Hom.mapEdgeSet
        ({ toFun := Subtype.val, map_rel' := Subtype.coe_ne_coe.mpr } :
          (⊤ : SimpleGraph S) →g ⊤) e) :=
  rfl

private lemma card_colorFinset_pullback_iso {V₁ V₂ K : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] [DecidableEq K]
    (C : G₂.EdgeLabeling K) (e : G₁ ≃g G₂) :
    #(C.pullback e.toHom).colorFinset = #C.colorFinset := by
  congr 1
  ext r
  simp only [EdgeLabeling.mem_colorFinset_iff, EdgeLabeling.mem_colorSet_iff,
    EdgeLabeling.pullback_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e.toHom.mapEdgeSet x, hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm.mapEdgeSet y, (congrArg C (e.mapEdgeSet.apply_symm_apply y)).trans hy⟩⟩

/-- Restricting `C` to `Finset.univ` preserves the color finset cardinality. -/
lemma card_colorFinset_induceTopColoring_univ [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) :
    #(induceTopColoring C Finset.univ).colorFinset = #C.colorFinset := by
  let e : (⊤ : SimpleGraph (Finset.univ : Finset V)) ≃g (⊤ : SimpleGraph V) :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ Subtype.coe_ne_coe }
  exact card_colorFinset_pullback_iso C e

/-- Deleting a vertex subset `T : Finset S` from `S` reduces the number of colors in
`induceTopColoring C S` by exactly `(induceTopColoring C S).saturatedColorCount (T : Set S)`. -/
theorem card_colorFinset_induceTopColoring_sdiff [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (S : Finset V) (T : Finset S) :
    #(induceTopColoring C S).colorFinset =
      #(induceTopColoring C (S \ T.map ⟨Subtype.val, Subtype.val_injective⟩)).colorFinset +
        (induceTopColoring C S).saturatedColorCount (T : Set S) := by
  classical
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S' := S \ T.map emb
  let φ : S' ≃ ↑((T : Set S)ᶜ) :=
    { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, fun hxT ↦
        (Finset.mem_sdiff.mp x.2).2 (Finset.mem_map.mpr ⟨_, hxT, rfl⟩)⟩
      invFun := fun y ↦ ⟨y.1.1, Finset.mem_sdiff.mpr ⟨y.1.2, fun hy ↦ by
        obtain ⟨z, hzT, hzeq⟩ := Finset.mem_map.mp hy
        have hzy : z = y.1 := Subtype.ext hzeq
        exact y.2 (hzy ▸ hzT)⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let e : (⊤ : SimpleGraph S') ≃g (⊤ : SimpleGraph S).induce ((T : Set S)ᶜ) :=
    { toEquiv := φ
      map_rel_iff' := fun {a b} ↦ by
        simp only [SimpleGraph.induce_adj, top_adj, ne_eq, not_iff_not]
        exact ⟨fun h ↦ Subtype.ext (congrArg (fun x : S ↦ x.1) h), fun h ↦ by rw [h]⟩ }
  let CS := induceTopColoring C S
  let C' := CS.pullback (Embedding.induce ((T : Set S)ᶜ)).toHom
  have hpull : C'.pullback e.toHom = induceTopColoring C S' := by
    funext ⟨x, hx⟩
    induction x using Sym2.ind with | _ a b => rfl
  have hiso : #(induceTopColoring C S').colorFinset = #C'.colorFinset := by
    rw [← hpull]
    exact card_colorFinset_pullback_iso C' e
  rw [hiso]
  exact CS.card_colorFinset_eq_add_saturatedColorCount (T : Set S)

/-- Deleting a single vertex `v : S` from `S` reduces the number of colors in
`induceTopColoring C S` by `(induceTopColoring C S).saturatedColorCount {v}`. -/
theorem card_colorFinset_induceTopColoring_erase [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (S : Finset V) (v : S) :
    #(induceTopColoring C S).colorFinset =
      #(induceTopColoring C (S.erase v.1)).colorFinset +
        (induceTopColoring C S).saturatedColorCount ({v} : Set S) := by
  have heq : S.erase v.1 = S \ ({v} : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_map, Finset.mem_singleton,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hxv, hxS⟩
      refine ⟨hxS, fun ⟨y, hy, hyx⟩ ↦ hxv ?_⟩
      rw [← hyx, hy]
    · rintro ⟨hxS, hno⟩
      exact ⟨fun hxv ↦ hno ⟨v, rfl, hxv.symm⟩, hxS⟩
  have hcoe : (({v} : Finset S) : Set S) = ({v} : Set S) := Finset.coe_singleton v
  rw [← hcoe, heq]
  exact card_colorFinset_induceTopColoring_sdiff C S {v}

/-- `induceTopColoring C Finset.univ` admits a proper `mK₃` iff `C` does. -/
lemma hasProperMK3_induceTopColoring_univ_iff [Fintype V]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m : ℕ) :
    HasProperMK3 (induceTopColoring C Finset.univ) m ↔ HasProperMK3 C m := by
  refine ⟨fun h ↦ h.pullback_of_injective Subtype.val_injective, fun h ↦ ?_⟩
  let φ : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph (Finset.univ : Finset V)) :=
    { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      map_rel' := fun hab ↦ fun heq ↦ hab (congrArg Subtype.val heq) }
  have hpull : (induceTopColoring C Finset.univ).pullback φ = C := by
    funext ⟨x, hx⟩
    induction x using Sym2.ind with | _ a b => rfl
  have h' : HasProperMK3 ((induceTopColoring C Finset.univ).pullback φ) m := hpull.symm ▸ h
  exact h'.pullback_of_injective (fun a b h ↦ congrArg Subtype.val h)

end InducedCompleteSubgraphs

/-! ### 2. Greedy Deletion Algorithm -/

section GreedyDeletionAlgorithm

variable {V K : Type*}

/-- One step of the greedy deletion algorithm at step `i` on vertex subset `S : Finset V`.
Step 2 deletes `vs.head` if some duplicate-free list `vs` of length `1 ≤ vs.length ≤ 3` has
`3 * (m - i) + vs.length < CS.seqIdealSatCount vs`; otherwise Step 3 deletes a rainbow triangle `t`
with `CS.saturatedColorCount (t : Set S) ≤ n - i - 1`; otherwise Step 4 returns `none`. -/
noncomputable def satStep [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (n m i : ℕ) (S : Finset V) :
    Option (Finset V) :=
  @dite _ (∃ vs : List S, vs.Nodup ∧ 1 ≤ vs.length ∧ vs.length ≤ 3 ∧
      3 * (m - i) + vs.length < (induceTopColoring C S).seqIdealSatCount vs)
    (Classical.propDecidable _)
    (fun h2 ↦
      let vs := Classical.choose h2
      have hspec := Classical.choose_spec h2
      have hnn : vs ≠ [] := List.ne_nil_of_length_pos hspec.2.1
      some (S.erase (vs.head hnn).1))
    (fun _ ↦
      @dite _ (∃ t : Finset S, (⊤ : SimpleGraph S).IsNClique 3 t ∧
          Function.Injective
            ((induceTopColoring C S).pullback (Embedding.induce (t : Set S)).toHom) ∧
          (induceTopColoring C S).saturatedColorCount (t : Set S) ≤ n - i - 1)
        (Classical.propDecidable _)
        (fun h3 ↦
          let t := Classical.choose h3
          some (S \ t.map ⟨Subtype.val, Subtype.val_injective⟩))
        (fun _ ↦ none))

/-- Characterization of when `satStep` terminates (`= none`). -/
theorem satStep_eq_none_iff [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (n m i : ℕ) (S : Finset V) :
    satStep C n m i S = none ↔
      (∀ vs : List S, vs.Nodup → 1 ≤ vs.length → vs.length ≤ 3 →
        (induceTopColoring C S).seqIdealSatCount vs ≤ 3 * (m - i) + vs.length) ∧
      (∀ t : Finset S, (⊤ : SimpleGraph S).IsNClique 3 t →
        Function.Injective
          ((induceTopColoring C S).pullback (Embedding.induce (t : Set S)).toHom) →
        n - i - 1 < (induceTopColoring C S).saturatedColorCount (t : Set S)) := by
  dsimp only [satStep]
  split_ifs with h2 h3
  · constructor
    · intro h; simp at h
    · rintro ⟨hno2, _⟩
      obtain ⟨vs, hnd, h1, h3', hlt⟩ := h2
      have hle := hno2 vs hnd h1 h3'
      omega
  · constructor
    · intro h; simp at h
    · rintro ⟨_, hno3⟩
      obtain ⟨t, hclq, hrb, hsat⟩ := h3
      have hlt := hno3 t hclq hrb
      omega
  · constructor
    · intro _
      refine ⟨fun vs hnd h1 h3' ↦ ?_, fun t hclq hrb ↦ ?_⟩
      · by_contra hgt
        push Not at hgt
        exact h2 ⟨vs, hnd, h1, h3', hgt⟩
      · by_contra hle
        push Not at hle
        exact h3 ⟨t, hclq, hrb, hle⟩
    · intro _; rfl

/-- Eliminator unpacking the two ways `satStep C n m i S` can return `some S'`. -/
theorem satStep_eq_some_elim [DecidableEq V] [DecidableEq K]
    {C : (⊤ : SimpleGraph V).EdgeLabeling K} {n m i : ℕ} {S S' : Finset V}
    (h : satStep C n m i S = some S') :
    (∃ (vs : List S) (hnn : vs ≠ []), vs.Nodup ∧ 1 ≤ vs.length ∧ vs.length ≤ 3 ∧
      3 * (m - i) + vs.length < (induceTopColoring C S).seqIdealSatCount vs ∧
      S' = S.erase (vs.head hnn).1) ∨
    (∃ t : Finset S, (⊤ : SimpleGraph S).IsNClique 3 t ∧
      Function.Injective
        ((induceTopColoring C S).pullback (Embedding.induce (t : Set S)).toHom) ∧
      (induceTopColoring C S).saturatedColorCount (t : Set S) ≤ n - i - 1 ∧
      S' = S \ t.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  dsimp only [satStep] at h
  split_ifs at h with h2 h3
  · left
    let vs := Classical.choose h2
    have hspec := Classical.choose_spec h2
    have hnn : vs ≠ [] := List.ne_nil_of_length_pos hspec.2.1
    exact ⟨vs, hnn, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, (Option.some.inj h).symm⟩
  · right
    let t := Classical.choose h3
    have hspec := Classical.choose_spec h3
    exact ⟨t, hspec.1, hspec.2.1, hspec.2.2, (Option.some.inj h).symm⟩

/-- Any successful step `satStep C n m i S = some S'` decreases `#S` by between `1` and `3`, and
requires `1 ≤ #S`. -/
theorem satStep_card_bounds [DecidableEq V] [DecidableEq K]
    {C : (⊤ : SimpleGraph V).EdgeLabeling K} {n m i : ℕ} {S S' : Finset V}
    (h : satStep C n m i S = some S') :
    1 ≤ #S ∧ #S - 3 ≤ #S' ∧ #S' ≤ #S - 1 ∧ S' ⊆ S := by
  rcases satStep_eq_some_elim h with ⟨vs, hnn, _, _, _, _, hS'⟩ | ⟨t, hclq, _, _, hS'⟩
  · subst hS'
    have hmem : (vs.head hnn).1 ∈ S := (vs.head hnn).2
    have hcard : #(S.erase (vs.head hnn).1) = #S - 1 := Finset.card_erase_of_mem hmem
    have hpos : 1 ≤ #S := Finset.card_pos.mpr ⟨_, hmem⟩
    exact ⟨hpos, by omega, by omega, Finset.erase_subset _ _⟩
  · subst hS'
    have hsub : t.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ S := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    have hmap_card : #(t.map ⟨Subtype.val, Subtype.val_injective⟩) = 3 := by
      rw [Finset.card_map]
      exact hclq.card_eq
    have hcard : #(S \ t.map ⟨Subtype.val, Subtype.val_injective⟩) = #S - 3 := by
      rw [Finset.card_sdiff_of_subset hsub, hmap_card]
    have hle : 3 ≤ #S := by
      rw [← hmap_card]
      exact Finset.card_le_card hsub
    exact ⟨by omega, by omega, by omega, Finset.sdiff_subset⟩

/-- Any successful step `satStep C n m i S = some S'` strictly reduces `#S`. -/
lemma satStep_card_lt [DecidableEq V] [DecidableEq K]
    {C : (⊤ : SimpleGraph V).EdgeLabeling K} {n m i : ℕ} {S S' : Finset V}
    (h : satStep C n m i S = some S') : #S' < #S := by
  obtain ⟨h1, _, h2, _⟩ := satStep_card_bounds h
  omega

/-- The sequence of vertex subsets produced by iterating `satStep` from `Finset.univ`. -/
noncomputable def algoSeq [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m : ℕ) : ℕ → Option (Finset V)
  | 0 => some Finset.univ
  | i + 1 => (algoSeq C m i).bind (satStep C (Fintype.card V) m i)

/-- At step `0`, `algoSeq C m 0` is `some Finset.univ`. -/
@[simp]
lemma algoSeq_zero [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m : ℕ) :
    algoSeq C m 0 = some Finset.univ := rfl

/-- Step recurrence for `algoSeq`. -/
lemma algoSeq_succ [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m i : ℕ) :
    algoSeq C m (i + 1) = (algoSeq C m i).bind (satStep C (Fintype.card V) m i) := rfl

/-- Cardinality bounds along `algoSeq`: if `algoSeq C m i = some S`, then
`Fintype.card V - 3 * i ≤ #S ≤ Fintype.card V - i`. -/
theorem algoSeq_card_bounds [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m : ℕ) :
    ∀ {i : ℕ} {S : Finset V}, algoSeq C m i = some S →
      Fintype.card V - 3 * i ≤ #S ∧ #S ≤ Fintype.card V - i
  | 0, S, h => by
    rw [algoSeq_zero] at h
    have hS : S = Finset.univ := (Option.some.inj h).symm
    subst hS
    rw [Finset.card_univ]
    omega
  | i + 1, S, h => by
    rw [algoSeq_succ] at h
    cases hi : algoSeq C m i with
    | none => simp [hi] at h
    | some Si =>
      rw [hi, Option.bind_some] at h
      have ih := algoSeq_card_bounds C m hi
      obtain ⟨hpos, hlo, hhi, _⟩ := satStep_card_bounds h
      omega

/-- Monotonicity of `≠ none` down `algoSeq`: if `i ≤ j` and `algoSeq C m j ≠ none`, then
`algoSeq C m i ≠ none`. -/
lemma algoSeq_isSome_of_le [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m : ℕ) {i j : ℕ} (hij : i ≤ j)
    (hj : algoSeq C m j ≠ none) : algoSeq C m i ≠ none := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact hj
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · have hj_ne : algoSeq C m j ≠ none := by
        intro hnone
        apply hj
        rw [algoSeq_succ, hnone, Option.bind_none]
      exact ih (Nat.lt_succ_iff.mp hlt) hj_ne
    · exact hj

/-- The greedy deletion algorithm always terminates: there exists `k` with `algoSeq C m k ≠ none`
and `algoSeq C m (k + 1) = none`. -/
theorem exists_algoSeq_term [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m : ℕ) :
    ∃ k, algoSeq C m k ≠ none ∧ algoSeq C m (k + 1) = none := by
  classical
  have hnone_end : algoSeq C m (Fintype.card V + 1) = none := by
    by_contra hne
    obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.mp hne
    rw [algoSeq_succ] at hS
    cases hi : algoSeq C m (Fintype.card V) with
    | none => simp [hi] at hS
    | some Sn =>
      rw [hi, Option.bind_some] at hS
      have hcard_n := algoSeq_card_bounds C m hi
      have hpos := (satStep_card_bounds hS).1
      omega
  have hex : ∃ t, algoSeq C m t = none := ⟨Fintype.card V + 1, hnone_end⟩
  let j := Nat.find hex
  have hj_spec : algoSeq C m j = none := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, algoSeq_zero] at hj_spec
    simp at hj_spec
  refine ⟨j - 1, ?_, ?_⟩
  · exact Nat.find_min hex (by omega : j - 1 < j)
  · rwa [show j - 1 + 1 = j by omega]

/-- The termination step `k` of `algoSeq C m`. -/
noncomputable def algoTermStep [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_algoSeq_term C m)

/-- Definitional expansion of `algoTermStep`. -/
lemma algoTermStep_def [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m : ℕ) :
    algoTermStep C m = @Nat.find _ (Classical.decPred _) (exists_algoSeq_term C m) := rfl

/-- Specification of `algoTermStep`: `algoSeq C m (algoTermStep C m) ≠ none` and
`algoSeq C m (algoTermStep C m + 1) = none`. -/
theorem algoTermStep_spec [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m : ℕ) :
    algoSeq C m (algoTermStep C m) ≠ none ∧
      algoSeq C m (algoTermStep C m + 1) = none := by
  rw [algoTermStep_def]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_algoSeq_term C m)

/-- Uniqueness of the termination step `algoTermStep`. -/
theorem eq_algoTermStep_of_ne_none_of_succ_eq_none [Fintype V] [DecidableEq V] [DecidableEq K]
    {C : (⊤ : SimpleGraph V).EdgeLabeling K} {m k : ℕ}
    (hk1 : algoSeq C m k ≠ none) (hk2 : algoSeq C m (k + 1) = none) :
    k = algoTermStep C m := by
  obtain ⟨ht1, ht2⟩ := algoTermStep_spec C m
  rcases lt_trichotomy k (algoTermStep C m) with hlt | rfl | hgt
  · have := algoSeq_isSome_of_le C m (by omega : k + 1 ≤ algoTermStep C m) ht1
    exact absurd hk2 this
  · rfl
  · have := algoSeq_isSome_of_le C m (by omega : algoTermStep C m + 1 ≤ k) hk1
    exact absurd ht2 this

end GreedyDeletionAlgorithm

/-! ### 3. Main Complete-Graph Theorem -/

section MainCompleteTheorem

variable {V K : Type*}

private lemma isRainbow_induce_map {S' S : Finset V}
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (hsub : S' ⊆ S) {t : Finset S'}
    (hrb : Function.Injective
      ((induceTopColoring C S').pullback (Embedding.induce (t : Set S')).toHom)) :
    Function.Injective ((induceTopColoring C S).pullback
      (Embedding.induce ((t.map ⟨fun x ↦ ⟨x.1, hsub x.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ : Finset S) : Set S)).toHom) := by
  let e : S' ↪ S := ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let t' : Finset S := t.map e
  let G₁ := (⊤ : SimpleGraph S').induce (t : Set S')
  let G₂ := (⊤ : SimpleGraph S).induce (t' : Set S)
  let invFun : ↑(t' : Set S) → ↑(t : Set S') := fun y ↦
    let hyS' : y.1.1 ∈ S' := by
      obtain ⟨z, _, hz⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
      exact (congrArg Subtype.val hz) ▸ z.2
    ⟨⟨y.1.1, hyS'⟩, by
      obtain ⟨z, hz, hz_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
      have hze : z = ⟨y.1.1, hyS'⟩ := Subtype.ext (congrArg (fun x : S ↦ x.1) hz_eq)
      exact Finset.mem_coe.mpr (hze ▸ hz)⟩
  let φ : ↑(t : Set S') ≃ ↑(t' : Set S) :=
    { toFun := fun x ↦ ⟨e x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
      invFun := invFun
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let ψ : G₁ ≃g G₂ :=
    { toEquiv := φ
      map_rel_iff' := fun {a b} ↦ by
        dsimp only [G₁, G₂]
        simp only [SimpleGraph.induce_adj, top_adj, ne_eq, not_iff_not]
        exact ⟨fun h ↦ e.injective h, fun h ↦ congrArg e h⟩ }
  let C₂ := (induceTopColoring C S).pullback (Embedding.induce (t' : Set S)).toHom
  have h1 : C₂.pullback ψ.toHom =
      (induceTopColoring C S').pullback (Embedding.induce (t : Set S')).toHom := by
    funext ⟨x, hx⟩
    induction x using Sym2.ind with | _ a b => rfl
  have h2 : C₂ = (C₂.pullback ψ.toHom).pullback ψ.symm.toHom := by
    funext ⟨x, hx⟩
    induction x using Sym2.ind with | _ a b =>
    apply congrArg C₂
    apply Subtype.ext
    change s(a, b) = s(ψ (ψ.symm a), ψ (ψ.symm b))
    rw [ψ.apply_symm_apply, ψ.apply_symm_apply]
  change Function.Injective C₂
  rw [h2, h1]
  exact hrb.comp (Hom.mapEdgeSet.injective _ ψ.symm.injective)

private lemma hasProperMK3_adjoin_triangle {C : (⊤ : SimpleGraph V).EdgeLabeling K} {r : ℕ}
    (f : Fin r → Finset V)
    (hclq : ∀ j, (⊤ : SimpleGraph V).IsNClique 3 (f j))
    (hrb : ∀ j, Function.Injective (C.pullback (Embedding.induce (f j : Set V)).toHom))
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (f j₁) (f j₂))
    {t : Finset V} (ht_clq : (⊤ : SimpleGraph V).IsNClique 3 t)
    (ht_rb : Function.Injective (C.pullback (Embedding.induce (t : Set V)).toHom))
    (ht_disj : ∀ j, Disjoint (f j) t) :
    HasProperMK3 C (r + 1) := by
  let g : Fin (r + 1) → Finset V := Fin.snoc f t
  refine ⟨g, fun j ↦ ?_, fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · induction j using Fin.lastCases with
    | last => simpa [g] using ht_clq
    | cast k => simpa [g] using hclq k
  · induction j using Fin.lastCases with
    | last => rw [show g (Fin.last r) = t from Fin.snoc_last _ _]; exact ht_rb
    | cast k => rw [show g k.castSucc = f k from Fin.snoc_castSucc _ _ _]; exact hrb k
  · induction j₁ using Fin.lastCases with
    | last =>
      induction j₂ using Fin.lastCases with
      | last => exact absurd rfl hj
      | cast k₂ => simpa [g] using (ht_disj k₂).symm
    | cast k₁ =>
      induction j₂ using Fin.lastCases with
      | last => simpa [g] using ht_disj k₁
      | cast k₂ =>
        simpa [g] using hdisj (fun heq ↦ hj (congrArg Fin.castSucc heq))

private lemma is3Clique_triple_top [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (⊤ : SimpleGraph V).IsNClique 3 ({a, b, c} : Finset V) :=
  SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩

private lemma isRainbow_triple_top [DecidableEq V]
    {C : (⊤ : SimpleGraph V).EdgeLabeling K} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcol1 : C.get a b hab ≠ C.get a c hac)
    (hcol2 : C.get a b hab ≠ C.get b c hbc)
    (hcol3 : C.get a c hac ≠ C.get b c hbc) :
    Function.Injective (C.pullback (Embedding.induce (({a, b, c} : Finset V) : Set V)).toHom) := by
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcol
  induction e₁ using Sym2.ind with | _ x₁ y₁ =>
  induction e₂ using Sym2.ind with | _ x₂ y₂ =>
  have hxy₁ : x₁.1 ≠ y₁.1 := he₁
  have hxy₂ : x₂.1 ≠ y₂.1 := he₂
  have hmem : ∀ x y : ↑(({a, b, c} : Finset V) : Set V), x.1 ≠ y.1 →
      s(x.1, y.1) = s(a, b) ∨ s(x.1, y.1) = s(a, c) ∨ s(x.1, y.1) = s(b, c) := by
    intro x y hne
    have hx : x.1 = a ∨ x.1 = b ∨ x.1 = c := by simpa using x.2
    have hy : y.1 = a ∨ y.1 = b ∨ y.1 = c := by simpa using y.2
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
    · exact absurd (hx.trans hy.symm) hne
    · exact Or.inl (by rw [hx, hy])
    · exact Or.inr (Or.inl (by rw [hx, hy]))
    · exact Or.inl (by rw [hx, hy, Sym2.eq_swap])
    · exact absurd (hx.trans hy.symm) hne
    · exact Or.inr (Or.inr (by rw [hx, hy]))
    · exact Or.inr (Or.inl (by rw [hx, hy, Sym2.eq_swap]))
    · exact Or.inr (Or.inr (by rw [hx, hy, Sym2.eq_swap]))
    · exact absurd (hx.trans hy.symm) hne
  have step : ∀ (x y : ↑(({a, b, c} : Finset V) : Set V))
      (h : ((⊤ : SimpleGraph V).induce (({a, b, c} : Finset V) : Set V)).Adj x y),
      (C.pullback (Embedding.induce (({a, b, c} : Finset V) : Set V)).toHom) ⟨s(x, y), h⟩ =
        if s(x.1, y.1) = s(a, b) then C.get a b hab
        else if s(x.1, y.1) = s(a, c) then C.get a c hac
        else C.get b c hbc := by
    intro x y h
    have hxy : x.1 ≠ y.1 := h
    change C ⟨s(x.1, y.1), hxy⟩ = _
    rcases hmem x y hxy with hp | hp | hp
    · have hs : s(x.1, y.1) = s(a, b) := hp
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs hn)]
      exact congrArg C (Subtype.ext hs)
    · have hs : s(x.1, y.1) = s(a, c) := hp
      have hne_ab : s(x.1, y.1) ≠ s(a, b) := by
        intro h1
        have heq := hs.symm.trans h1
        have hbm : b ∈ s(a, c) := heq ▸ Sym2.mem_mk_right a b
        rcases Sym2.mem_iff.mp hbm with hba | hbc'
        · exact hab hba.symm
        · exact hbc hbc'
      rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hne_ab),
        ite_eq_left_iff.mpr (fun h2 ↦ absurd hs h2)]
      exact congrArg C (Subtype.ext hs)
    · have hs : s(x.1, y.1) = s(b, c) := hp
      have hne_ab : s(x.1, y.1) ≠ s(a, b) := by
        intro h1
        have heq := hs.symm.trans h1
        have ham : a ∈ s(b, c) := heq ▸ Sym2.mem_mk_left a b
        rcases Sym2.mem_iff.mp ham with hab' | hac'
        · exact hab hab'
        · exact hac hac'
      have hne_ac : s(x.1, y.1) ≠ s(a, c) := by
        intro h1
        have heq := hs.symm.trans h1
        have ham : a ∈ s(b, c) := heq ▸ Sym2.mem_mk_left a c
        rcases Sym2.mem_iff.mp ham with hab' | hac'
        · exact hab hab'
        · exact hac hac'
      rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hne_ab),
        ite_eq_right_iff.mpr (fun h2 ↦ absurd h2 hne_ac)]
      exact congrArg C (Subtype.ext hs)
  change (C.pullback (Embedding.induce _).toHom) ⟨s(x₁, y₁), he₁⟩ =
    (C.pullback (Embedding.induce _).toHom) ⟨s(x₂, y₂), he₂⟩ at hcol
  rw [step x₁ y₁ he₁, step x₂ y₂ he₂] at hcol
  have hpair : s(x₁.1, y₁.1) = s(x₂.1, y₂.1) := by
    rcases hmem x₁ y₁ hxy₁ with h1 | h1 | h1 <;> rcases hmem x₂ y₂ hxy₂ with h2 | h2 | h2
    · exact h1.trans h2.symm
    · split_ifs at hcol <;> simp_all
    · split_ifs at hcol <;> simp_all
    · split_ifs at hcol <;> simp_all
    · exact h1.trans h2.symm
    · split_ifs at hcol <;> simp_all
    · split_ifs at hcol <;> simp_all
    · split_ifs at hcol <;> simp_all
    · exact h1.trans h2.symm
  apply Subtype.ext
  rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)

/-- Reverse-induction invariant along `algoSeq`: for every `i ≤ min (algoTermStep C m) m`, if
`algoSeq C m i = some S`, then `induceTopColoring C S` admits a proper
`(min (algoTermStep C m) m - i)K₃`. -/
theorem hasProperMK3_algoSeq [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) (m : ℕ) :
    ∀ d : ℕ, ∀ i : ℕ, i ≤ min (algoTermStep C m) m → min (algoTermStep C m) m - i = d →
      ∀ S : Finset V, algoSeq C m i = some S →
        HasProperMK3 (induceTopColoring C S) d := by
  classical
  intro d
  induction d with
  | zero =>
    intro i _ _ S _
    exact hasProperMK3_zero (induceTopColoring C S)
  | succ r ih =>
    intro i hi hdiff S hiS
    have hilt : i < min (algoTermStep C m) m := by omega
    have hi1_le : i + 1 ≤ min (algoTermStep C m) m := hilt
    have hdiff1 : min (algoTermStep C m) m - (i + 1) = r := by omega
    have hk_ne : algoSeq C m (algoTermStep C m) ≠ none := (algoTermStep_spec C m).1
    have hi1_ne : algoSeq C m (i + 1) ≠ none :=
      algoSeq_isSome_of_le C m (by omega : i + 1 ≤ algoTermStep C m) hk_ne
    obtain ⟨S', hi1S'⟩ := Option.ne_none_iff_exists'.mp hi1_ne
    have hih : HasProperMK3 (induceTopColoring C S') r := ih (i + 1) hi1_le hdiff1 S' hi1S'
    have hstep : satStep C (Fintype.card V) m i S = some S' := by
      rw [algoSeq_succ, hiS, Option.bind_some] at hi1S'
      exact hi1S'
    have hsub : S' ⊆ S := (satStep_card_bounds hstep).2.2.2
    obtain ⟨f', hf'_clq, hf'_rb, hf'_disj⟩ := hih
    let e : S' ↪ S := ⟨fun x ↦ ⟨x.1, hsub x.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let f : Fin r → Finset S := fun j ↦ (f' j).map e
    have hf_clq : ∀ j, (⊤ : SimpleGraph S).IsNClique 3 (f j) := fun j ↦
      ⟨fun _ _ _ _ hab ↦ hab, by rw [Finset.card_map]; exact (hf'_clq j).card_eq⟩
    have hf_rb : ∀ j, Function.Injective ((induceTopColoring C S).pullback
        (Embedding.induce (f j : Set S)).toHom) := fun j ↦
      isRainbow_induce_map C hsub (hf'_rb j)
    have hf_disj : Pairwise fun j₁ j₂ ↦ Disjoint (f j₁) (f j₂) := by
      intro j₁ j₂ hj
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hx₂
      exact Finset.disjoint_left.mp (hf'_disj hj) ha ((e.injective hba.symm) ▸ hb)
    rcases satStep_eq_some_elim hstep with
      ⟨vs, hnn, hnd, hlen1, hlen3, hsat, rfl⟩ | ⟨t, ht_clq, ht_rb, _, rfl⟩
    · let CS := induceTopColoring C S
      let v₁ : S := vs.head hnn
      have hmi : r + 1 ≤ m - i := by omega
      change 3 * (m - i) + vs.length < CS.seqIdealSatCount vs at hsat
      have hksat : (3 * r + 2) + vs.length - 1 ≤ CS.seqIdealSatCount vs := by
        have hlen_pos : 1 ≤ vs.length := hlen1
        omega
      obtain ⟨E₀, hE₀_card, hE₀_head, hE₀_inj, hE₀_sat⟩ :=
        CS.exists_rainbow_star_edges_of_le_seqIdealSatCount hnd hnn hksat
      let H : Finset S := Finset.univ.biUnion f
      have hH_card : #H ≤ 3 * r := by
        calc #H ≤ ∑ j : Fin r, #(f j) := Finset.card_biUnion_le
          _ = ∑ _j : Fin r, 3 := Finset.sum_congr rfl fun j _ ↦ (hf_clq j).card_eq
          _ = 3 * r := by simp [Nat.mul_comm]
      have hv₁_not_H : v₁ ∉ H := by
        intro hvH
        obtain ⟨j, _, hmem⟩ := Finset.mem_biUnion.mp hvH
        obtain ⟨x, _, hxe⟩ := Finset.mem_map.mp hmem
        have hxS' : x.1 ∈ S.erase v₁.1 := x.2
        have hxv : x.1 = v₁.1 := congrArg Subtype.val hxe
        rw [hxv] at hxS'
        exact (Finset.mem_erase.mp hxS').1 rfl
      let badEdges : Finset (⊤ : SimpleGraph S).edgeSet := H.attach.image fun x ↦
        ⟨s(v₁, x.1), (⊤ : SimpleGraph S).mem_edgeSet.mpr (fun h ↦ hv₁_not_H (h ▸ x.2))⟩
      have hbad_card : #badEdges ≤ 3 * r :=
        Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hH_card)
      let E₁ : Finset (⊤ : SimpleGraph S).edgeSet := E₀ \ badEdges
      have hE₁_card : 2 ≤ #E₁ := by
        have := Finset.card_le_card_sdiff_add_card (s := E₀) (t := badEdges)
        change #E₀ ≤ #E₁ + #badEdges at this
        omega
      obtain ⟨e₁, he₁, e₂, he₂, hene⟩ := Finset.one_lt_card.mp (by omega : 1 < #E₁)
      have he₁₀ : e₁ ∈ E₀ := (Finset.mem_sdiff.mp he₁).1
      have he₂₀ : e₂ ∈ E₀ := (Finset.mem_sdiff.mp he₂).1
      have he₁_bad : e₁ ∉ badEdges := (Finset.mem_sdiff.mp he₁).2
      have he₂_bad : e₂ ∉ badEdges := (Finset.mem_sdiff.mp he₂).2
      have hex_other : ∀ e ∈ E₀, e ∉ badEdges →
          ∃ u : S, v₁ ≠ u ∧ (e : Sym2 S) = s(v₁, u) ∧ u ∉ vs ∧ u ∉ H := by
        intro e he₀ hebad
        have hv₁_mem : v₁ ∈ (e : Sym2 S) := (hE₀_head e he₀ v₁ (List.head_mem hnn)).mpr rfl
        obtain ⟨x, hx⟩ := e
        induction x using Sym2.ind with | _ a b =>
        have hab : a ≠ b := hx
        simp only [Sym2.mem_iff] at hv₁_mem
        have extract : ∀ u : S, ∀ hne : v₁ ≠ u,
            (⟨s(v₁, u), hne⟩ : (⊤ : SimpleGraph S).edgeSet) ∈ E₀ →
            (⟨s(v₁, u), hne⟩ : (⊤ : SimpleGraph S).edgeSet) ∉ badEdges →
            u ∉ vs ∧ u ∉ H := by
          intro u hne hue hnbad
          refine ⟨fun hu_vs ↦ ?_, fun huH ↦ hnbad ?_⟩
          · have hhead := (hE₀_head ⟨s(v₁, u), hne⟩ hue u hu_vs).mp (Sym2.mem_mk_right v₁ u)
            exact hne hhead.symm
          · exact Finset.mem_image.mpr ⟨⟨u, huH⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
        rcases hv₁_mem with rfl | rfl
        · obtain ⟨h1, h2⟩ := extract b hab he₀ hebad
          exact ⟨b, hab, rfl, h1, h2⟩
        · have hs : (⟨s(v₁, a), hab.symm⟩ : (⊤ : SimpleGraph S).edgeSet) = ⟨s(a, v₁), hab⟩ :=
            Subtype.ext Sym2.eq_swap
          rw [← hs] at he₀ hebad
          obtain ⟨h1, h2⟩ := extract a hab.symm he₀ hebad
          exact ⟨a, hab.symm, Sym2.eq_swap, h1, h2⟩
      obtain ⟨u, hvu, he₁_eq, hu_vs, hu_H⟩ := hex_other e₁ he₁₀ he₁_bad
      obtain ⟨w, hvw, he₂_eq, hw_vs, hw_H⟩ := hex_other e₂ he₂₀ he₂_bad
      have huw : u ≠ w := by
        intro h
        subst h
        exact hene (Subtype.ext (he₁_eq.trans he₂_eq.symm))
      have hcol_uv_uw : CS.get v₁ u hvu ≠ CS.get v₁ w hvw := by
        intro hcol
        apply hene
        apply hE₀_inj (Finset.mem_coe.mpr he₁₀) (Finset.mem_coe.mpr he₂₀)
        have h1 : CS e₁ = CS.get v₁ u hvu := congrArg CS (Subtype.ext he₁_eq)
        have h2 : CS e₂ = CS.get v₁ w hvw := congrArg CS (Subtype.ext he₂_eq)
        rw [h1, h2, hcol]
      obtain ⟨M₁, _, _, hsat₁⟩ := hE₀_sat e₁ he₁₀
      obtain ⟨M₂, _, _, hsat₂⟩ := hE₀_sat e₂ he₂₀
      have h1_eq : CS e₁ = CS.get v₁ u hvu := congrArg CS (Subtype.ext he₁_eq)
      have h2_eq : CS e₂ = CS.get v₁ w hvw := congrArg CS (Subtype.ext he₂_eq)
      rw [h1_eq] at hsat₁
      rw [h2_eq] at hsat₂
      have hcol_vu_uw : CS.get v₁ u hvu ≠ CS.get u w huw := by
        intro hcol
        obtain ⟨x, hxM, hxe⟩ := hsat₁.2 ⟨s(u, w), huw⟩ hcol.symm
        have hx_vs : x ∈ vs :=
          List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_coe.mp hxM))
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hu_vs hx_vs
        · exact hw_vs hx_vs
      have hcol_vw_uw : CS.get v₁ w hvw ≠ CS.get u w huw := by
        intro hcol
        obtain ⟨x, hxM, hxe⟩ := hsat₂.2 ⟨s(u, w), huw⟩ hcol.symm
        have hx_vs : x ∈ vs :=
          List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_coe.mp hxM))
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hu_vs hx_vs
        · exact hw_vs hx_vs
      have ht_clq : (⊤ : SimpleGraph S).IsNClique 3 ({v₁, u, w} : Finset S) :=
        is3Clique_triple_top hvu hvw huw
      have ht_rb : Function.Injective
          (CS.pullback (Embedding.induce (({v₁, u, w} : Finset S) : Set S)).toHom) :=
        isRainbow_triple_top hvu hvw huw hcol_uv_uw hcol_vu_uw hcol_vw_uw
      have ht_disj : ∀ j, Disjoint (f j) {v₁, u, w} := by
        intro j
        rw [Finset.disjoint_right]
        intro x hx hx_f
        have hxH : x ∈ H := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx_f⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv₁_not_H hxH
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact hu_H hxH
          · rw [Finset.mem_singleton.mp hx''] at hxH
            exact hw_H hxH
      exact hasProperMK3_adjoin_triangle f hf_clq hf_rb hf_disj ht_clq ht_rb ht_disj
    · have ht_disj : ∀ j, Disjoint (f j) t := by
        intro j
        rw [Finset.disjoint_left]
        intro x hx_f hx_t
        obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp hx_f
        have hyS' : y.1 ∈ S \ t.map ⟨Subtype.val, Subtype.val_injective⟩ := y.2
        have hy_not := (Finset.mem_sdiff.mp hyS').2
        apply hy_not
        refine Finset.mem_map.mpr ⟨x, hx_t, ?_⟩
        exact (congrArg Subtype.val hyx).symm
      exact hasProperMK3_adjoin_triangle f hf_clq hf_rb hf_disj ht_clq ht_rb ht_disj

/-- If `C` does not admit a proper `mK₃`, then the greedy algorithm terminates strictly before
step `m`: `algoTermStep C m < m`. -/
theorem algoTermStep_lt_of_not_hasProperMK3 [Fintype V] [DecidableEq V] [DecidableEq K]
    {C : (⊤ : SimpleGraph V).EdgeLabeling K} {m : ℕ} (hno : ¬ HasProperMK3 C m) :
    algoTermStep C m < m := by
  by_contra hle
  push Not at hle
  have hmin : min (algoTermStep C m) m = m := min_eq_right hle
  have hmk : HasProperMK3 (induceTopColoring C Finset.univ) m := by
    have h0 := hasProperMK3_algoSeq C m (min (algoTermStep C m) m) 0 (Nat.zero_le _)
      (by simp) Finset.univ (algoSeq_zero C m)
    rwa [hmin] at h0
  exact hno ((hasProperMK3_induceTopColoring_univ_iff C m).mp hmk)

private lemma seqIdealSatCount_two {G : SimpleGraph V} (C : G.EdgeLabeling K)
    [Fintype G.edgeSet] [DecidableEq V] [DecidableEq K] (u v : V) :
    C.seqIdealSatCount [u, v] =
      C.ideallySaturatedColorCount {u} + C.ideallySaturatedColorCount {u, v} := by
  rw [EdgeLabeling.seqIdealSatCount_def]
  simp [Finset.sum_range_succ, List.take]

private lemma seqIdealSatCount_three {G : SimpleGraph V} (C : G.EdgeLabeling K)
    [Fintype G.edgeSet] [DecidableEq V] [DecidableEq K] (u v w : V) :
    C.seqIdealSatCount [u, v, w] =
      C.ideallySaturatedColorCount {u} + C.ideallySaturatedColorCount {u, v} +
        C.ideallySaturatedColorCount {u, v, w} := by
  have h1 : (([u, v, w].take 1).toFinset : Set V) = {u} := by ext x; simp
  have h2 : (([u, v, w].take 2).toFinset : Set V) = {u, v} := by ext x; simp
  have h3 : (([u, v, w].take 3).toFinset : Set V) = {u, v, w} := by ext x; simp
  rw [EdgeLabeling.seqIdealSatCount_def]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, h1, h2, h3]

private lemma sum_powerset_pair [DecidableEq V] (g : Finset V → ℕ) {v w : V} (hvw : v ≠ w) :
    ∑ B ∈ ({v, w} : Finset V).powerset, g B = g ∅ + g {w} + g {v} + g {v, w} := by
  have hv_not : v ∉ ({w} : Finset V) := by simp [hvw]
  have hp : ({v, w} : Finset V).powerset =
      ({w} : Finset V).powerset ∪ (({w} : Finset V).powerset.image (insert v)) :=
    Finset.powerset_insert _ _
  have hd : Disjoint ({w} : Finset V).powerset
      (({w} : Finset V).powerset.image (insert v)) := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hB2
    exact hv_not (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self v B'))
  have hinj : Set.InjOn (insert v) (({w} : Finset V).powerset : Set (Finset V)) := by
    intro A hA B hB h
    have hvA : v ∉ A := fun hm ↦ hv_not (Finset.mem_powerset.mp hA hm)
    have hvB : v ∉ B := fun hm ↦ hv_not (Finset.mem_powerset.mp hB hm)
    rw [← Finset.erase_insert hvA, h, Finset.erase_insert hvB]
  have hp3 : ({w} : Finset V).powerset = {∅, {w}} := by
    ext B
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
      Finset.subset_singleton_iff]
  have hne : (∅ : Finset V) ≠ {w} := (Finset.singleton_ne_empty w).symm
  rw [hp, Finset.sum_union hd, Finset.sum_image hinj, hp3, Finset.sum_pair hne,
    Finset.sum_pair hne]
  change g ∅ + g {w} + (g {v} + g {v, w}) = g ∅ + g {w} + g {v} + g {v, w}
  ring

private lemma sum_powerset_triple [DecidableEq V] (g : Finset V → ℕ)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∑ B ∈ ({u, v, w} : Finset V).powerset, g B =
      g ∅ + g {w} + g {v} + g {v, w} + g {u} + g {u, w} + g {u, v} + g {u, v, w} := by
  have hu_not : u ∉ ({v, w} : Finset V) := by simp [huv, huw]
  have hp1 : ({u, v, w} : Finset V).powerset =
      ({v, w} : Finset V).powerset ∪ (({v, w} : Finset V).powerset.image (insert u)) :=
    Finset.powerset_insert _ _
  have hd1 : Disjoint ({v, w} : Finset V).powerset
      (({v, w} : Finset V).powerset.image (insert u)) := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hB2
    exact hu_not (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self u B'))
  have hinj_u : Set.InjOn (insert u) (({v, w} : Finset V).powerset : Set (Finset V)) := by
    intro A hA B hB h
    have huA : u ∉ A := fun hm ↦ hu_not (Finset.mem_powerset.mp hA hm)
    have huB : u ∉ B := fun hm ↦ hu_not (Finset.mem_powerset.mp hB hm)
    rw [← Finset.erase_insert huA, h, Finset.erase_insert huB]
  rw [hp1, Finset.sum_union hd1, Finset.sum_image hinj_u, sum_powerset_pair g hvw,
    sum_powerset_pair (fun B ↦ g (insert u B)) hvw]
  change g ∅ + g {w} + g {v} + g {v, w} + (g {u} + g {u, w} + g {u, v} + g {u, v, w}) =
    g ∅ + g {w} + g {v} + g {v, w} + g {u} + g {u, w} + g {u, v} + g {u, v, w}
  ring

/-- At termination `k = algoTermStep C m`, if `9 * m + 8 ≤ Fintype.card V` and
`¬ HasProperMK3 C m`, then the remaining subgraph `induceTopColoring C S` admits no rainbow
triangle (`¬ HasProperMK3 (induceTopColoring C S) 1`). -/
theorem not_hasProperMK3_one_algoTermStep [Fintype V] [DecidableEq V] [DecidableEq K]
    {C : (⊤ : SimpleGraph V).EdgeLabeling K} {m : ℕ}
    (hn : 9 * m + 8 ≤ Fintype.card V) (hno : ¬ HasProperMK3 C m)
    {S : Finset V} (hS : algoSeq C m (algoTermStep C m) = some S) :
    ¬ HasProperMK3 (induceTopColoring C S) 1 := by
  classical
  intro htri
  let k := algoTermStep C m
  have hk_lt : k < m := algoTermStep_lt_of_not_hasProperMK3 hno
  have hterm : algoSeq C m (k + 1) = none := (algoTermStep_spec C m).2
  have hnone : satStep C (Fintype.card V) m k S = none := by
    rw [algoSeq_succ, hS, Option.bind_some] at hterm
    exact hterm
  obtain ⟨hno2, hno3⟩ := (satStep_eq_none_iff C (Fintype.card V) m k S).mp hnone
  obtain ⟨t, hclq, hrb⟩ :=
    EdgeLabeling.hasRainbowClique_iff_exists_isNClique.mp (hasProperMK3_one_iff.mp htri)
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hclq.card_eq
  let CS := induceTopColoring C S
  have hb_uv : CS.seqIdealSatCount [u, v] ≤ 3 * (m - k) + 2 :=
    hno2 [u, v] (by simp [huv]) (by simp) (by simp)
  have hb_vw : CS.seqIdealSatCount [v, w] ≤ 3 * (m - k) + 2 :=
    hno2 [v, w] (by simp [hvw]) (by simp) (by simp)
  have hb_wuv : CS.seqIdealSatCount [w, u, v] ≤ 3 * (m - k) + 3 :=
    hno2 [w, u, v] (by simp [huw.symm, hvw.symm, huv]) (by simp) (by simp)
  rw [seqIdealSatCount_two] at hb_uv hb_vw
  rw [seqIdealSatCount_three] at hb_wuv
  have hsum := CS.saturatedColorCount_le_sum_ideallySaturated {u, v, w}
  have hpow := sum_powerset_triple (fun B : Finset S ↦ CS.ideallySaturatedColorCount (B : Set S))
    huv huw hvw
  rw [hpow] at hsum
  simp only [Finset.coe_empty, Finset.coe_insert, Finset.coe_singleton,
    EdgeLabeling.ideallySaturatedColorCount_empty, zero_add] at hsum
  have hwu : ({w, u} : Set S) = {u, w} := by ext x; simp [or_comm]
  have hwuv : ({w, u, v} : Set S) = {u, v, w} := by ext x; simp; tauto
  rw [hwu, hwuv] at hb_wuv
  have hsat_le : CS.saturatedColorCount ({u, v, w} : Set S) ≤ 9 * (m - k) + 7 := by
    omega
  have hsat_gt : Fintype.card V - k - 1 < CS.saturatedColorCount ({u, v, w} : Set S) := by
    convert hno3 {u, v, w} hclq hrb
    simp
  omega

/-- At termination `k = algoTermStep C m`, if `9 * m + 8 ≤ Fintype.card V` and
`¬ HasProperMK3 C m`, then `#(induceTopColoring C S).colorFinset ≤ Fintype.card V - k - 1`. -/
theorem card_colorFinset_algoTermStep_le [Fintype V] [DecidableEq V] [DecidableEq K]
    {C : (⊤ : SimpleGraph V).EdgeLabeling K} {m : ℕ}
    (hn : 9 * m + 8 ≤ Fintype.card V) (hno : ¬ HasProperMK3 C m)
    {S : Finset V} (hS : algoSeq C m (algoTermStep C m) = some S) :
    #(induceTopColoring C S).colorFinset ≤ Fintype.card V - algoTermStep C m - 1 := by
  have hk_lt : algoTermStep C m < m := algoTermStep_lt_of_not_hasProperMK3 hno
  obtain ⟨hcard_lo, hcard_hi⟩ := algoSeq_card_bounds C m hS
  have hS_pos : 0 < Fintype.card S := by
    rw [Fintype.card_coe]
    omega
  have hno_tri : ¬ HasProperMK3 (induceTopColoring C S) 1 :=
    not_hasProperMK3_one_algoTermStep hn hno hS
  have hlt_S : #(induceTopColoring C S).colorFinset < Fintype.card S := by
    by_contra hle
    push Not at hle
    have hEdge : #(⊤ : SimpleGraph S).edgeFinset = (Fintype.card S).choose 2 :=
      card_edgeFinset_top_eq_card_choose_two
    have hchoose : (Fintype.card S + 1).choose 2 =
        (Fintype.card S).choose 2 + Fintype.card S := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hbound : (Fintype.card S + 1).choose 2 ≤
        #(⊤ : SimpleGraph S).edgeFinset + #(induceTopColoring C S).colorFinset := by
      rw [hchoose, hEdge]
      omega
    exact hno_tri (hasProperMK3_one_iff.mpr
      (EdgeLabeling.hasRainbowClique_three_of_choose_le (induceTopColoring C S) hS_pos hbound))
  rw [Fintype.card_coe] at hlt_S
  omega

/-- Single-step color-loss bound along `algoSeq`: when `algoSeq C m i = some S` advances to
`algoSeq C m (i + 1) = some S'`, at most `Fintype.card V - (i + 1)` colors are lost. -/
theorem card_colorFinset_step_le [Fintype V] [DecidableEq V] [DecidableEq K]
    {C : (⊤ : SimpleGraph V).EdgeLabeling K} {m i : ℕ} {S S' : Finset V}
    (hi : algoSeq C m i = some S) (hi1 : algoSeq C m (i + 1) = some S') :
    #(induceTopColoring C S).colorFinset ≤
      #(induceTopColoring C S').colorFinset + (Fintype.card V - (i + 1)) := by
  have hstep : satStep C (Fintype.card V) m i S = some S' := by
    rw [algoSeq_succ, hi, Option.bind_some] at hi1
    exact hi1
  have hcard_le : #S ≤ Fintype.card V - i := (algoSeq_card_bounds C m hi).2
  rcases satStep_eq_some_elim hstep with
    ⟨vs, hnn, _, _, _, _, rfl⟩ | ⟨t, _, _, hsat, rfl⟩
  · have hdel := card_colorFinset_induceTopColoring_erase C S (vs.head hnn)
    have hdeg1 := (induceTopColoring C S).saturatedColorCount_singleton_le_degree (vs.head hnn)
    have hdeg2 : (⊤ : SimpleGraph S).degree (vs.head hnn) < Fintype.card S :=
      (⊤ : SimpleGraph S).degree_lt_card_verts (vs.head hnn)
    have hcardS : Fintype.card S = #S := Fintype.card_coe S
    omega
  · have hdel := card_colorFinset_induceTopColoring_sdiff C S t
    omega

private lemma sum_range_sub_succ {n m : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.range m, (n - (i + 1)) = m * n - (m + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hih : ∑ i ∈ Finset.range m, (n - (i + 1)) = m * n - (m + 1).choose 2 := ih (by omega)
    rw [Finset.sum_range_succ, hih]
    have hchoose : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]
    have h2m : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (by simpa using (Nat.even_mul_pred_self (m + 1)).two_dvd)
    have hle : (m + 1).choose 2 ≤ m * n := by nlinarith
    have hle2 : (m + 2).choose 2 ≤ (m + 1) * n := by nlinarith
    have hmul : (m + 1) * n = m * n + n := by ring
    zify [hle, hle2, hmn] at hchoose hmul ⊢
    linarith

/-- Contrapositive color-count bound for `9 * m + 8 ≤ Fintype.card V`: if `¬ HasProperMK3 C m`,
then `#C.colorFinset ≤ m * Fintype.card V - (m + 1).choose 2`. -/
theorem card_colorFinset_le_of_not_hasProperMK3 [Fintype V] [DecidableEq V] [DecidableEq K]
    {C : (⊤ : SimpleGraph V).EdgeLabeling K} {m : ℕ}
    (hn : 9 * m + 8 ≤ Fintype.card V) (hno : ¬ HasProperMK3 C m) :
    #C.colorFinset ≤ m * Fintype.card V - (m + 1).choose 2 := by
  let k := algoTermStep C m
  have hk_lt : k < m := algoTermStep_lt_of_not_hasProperMK3 hno
  have hprefix : ∀ j ≤ k, ∀ S : Finset V, algoSeq C m j = some S →
      #C.colorFinset ≤
        #(induceTopColoring C S).colorFinset +
          ∑ i ∈ Finset.range j, (Fintype.card V - (i + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _ S hS
      rw [algoSeq_zero] at hS
      have hSuniv : S = Finset.univ := (Option.some.inj hS).symm
      subst hSuniv
      rw [Finset.range_zero, Finset.sum_empty, add_zero,
        card_colorFinset_induceTopColoring_univ]
    | succ j ih =>
      intro hj S' hS'
      have hj_ne : algoSeq C m j ≠ none :=
        algoSeq_isSome_of_le C m (by omega : j ≤ k) (algoTermStep_spec C m).1
      obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.mp hj_ne
      have hih := ih (by omega) S hS
      have hstep := card_colorFinset_step_le hS hS'
      rw [Finset.sum_range_succ]
      omega
  obtain ⟨Sk, hSk⟩ := Option.ne_none_iff_exists'.mp (algoTermStep_spec C m).1
  have h1 := hprefix k le_rfl Sk hSk
  have h2 := card_colorFinset_algoTermStep_le hn hno hSk
  have h3 : #C.colorFinset ≤ ∑ i ∈ Finset.range (k + 1), (Fintype.card V - (i + 1)) := by
    rw [Finset.sum_range_succ]
    omega
  have h4 : ∑ i ∈ Finset.range (k + 1), (Fintype.card V - (i + 1)) ≤
      ∑ i ∈ Finset.range m, (Fintype.card V - (i + 1)) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : k + 1 ≤ m))
  rw [sum_range_sub_succ (by omega : m ≤ Fintype.card V)] at h4
  exact h3.trans h4

/-- Complete-graph proper `mK₃` theorem on `⊤ : SimpleGraph V`: for `m ≥ 1` and
`n = Fintype.card V ≥ 9 * m + 8`, any edge labeling `C` of `⊤` with more than
`m * n - (m + 1).choose 2` colors admits a proper `mK₃`. -/
theorem complete_top_properMK3_of_lt_card_colorFinset
    [Fintype V] [Fintype (⊤ : SimpleGraph V).edgeSet] [DecidableEq K]
    (C : (⊤ : SimpleGraph V).EdgeLabeling K) {m : ℕ}
    (hm : 1 ≤ m) (hn : 9 * m + 8 ≤ Fintype.card V)
    (hcol : m * Fintype.card V - (m + 1).choose 2 < #C.colorFinset) :
    HasProperMK3 C m := by
  classical
  by_cases hm1 : m = 1
  · subst hm1
    have hpos : 0 < Fintype.card V := by omega
    have hEdge : #(⊤ : SimpleGraph V).edgeFinset = (Fintype.card V).choose 2 := by
      have h := @card_edgeFinset_top_eq_card_choose_two V _ (Classical.decEq V)
      convert h
    have hchoose : (Fintype.card V + 1).choose 2 =
        (Fintype.card V).choose 2 + Fintype.card V := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hc2 : (1 + 1 : ℕ).choose 2 = 1 := by decide
    rw [one_mul, hc2] at hcol
    have hbound : (Fintype.card V + 1).choose 2 ≤
        #(⊤ : SimpleGraph V).edgeFinset + #C.colorFinset := by
      rw [hchoose, hEdge]
      omega
    exact hasProperMK3_one_iff.mpr (EdgeLabeling.hasRainbowClique_three_of_choose_le C hpos hbound)
  · by_contra hno
    have hle := card_colorFinset_le_of_not_hasProperMK3 (C := C) hn hno
    have hle' : #C.colorFinset ≤ m * Fintype.card V - (m + 1).choose 2 := by
      convert hle
    omega

/-- Complete-graph proper `mK₃` theorem for an arbitrary simple graph `G` satisfying `G = ⊤`:
for `m ≥ 1` and `n = Fintype.card V ≥ 9 * m + 8`, more than `m * n - (m + 1).choose 2` colors
forces a proper `mK₃`. -/
theorem complete_properMK3_of_lt_card_colorFinset {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] [DecidableEq K]
    (C : G.EdgeLabeling K) (hG : G = ⊤) {m : ℕ}
    (hm : 1 ≤ m) (hn : 9 * m + 8 ≤ Fintype.card V)
    (hcol : m * Fintype.card V - (m + 1).choose 2 < #C.colorFinset) :
    HasProperMK3 C m := by
  subst hG
  exact complete_top_properMK3_of_lt_card_colorFinset C hm hn hcol

end MainCompleteTheorem

/-! ### 4. Erratum Counterexample and Non-Vacuity Witness -/

section ErratumAndWitnesses

/-- In the Gallai coloring `gallaiTn n`, every vertex subset `A : Finset (Fin n)` saturates at most
`#A` colors. -/
theorem saturatedColorCount_gallaiTn_le_card (n : ℕ) (A : Finset (Fin n)) :
    (gallaiTn n).saturatedColorCount (A : Set (Fin n)) ≤ #A := by
  classical
  let Sat := (gallaiTn n).saturatedColorFinset (A : Set (Fin n))
  let Avals : Finset ℕ := A.image Fin.val
  let Sout := Sat \ Avals
  have hSout_prop : ∀ r ∈ Sout, r < n - 1 ∧ ∃ h : r < n, (⟨r, h⟩ : Fin n) ∉ A ∧
      ∀ j : Fin n, r < j.1 → j ∈ A := by
    intro r hr
    rw [Finset.mem_sdiff] at hr
    obtain ⟨hrSat, hrA⟩ := hr
    have hrCol : r ∈ (gallaiTn n).colorFinset :=
      (gallaiTn n).saturatedColorFinset_subset_colorFinset (A : Set (Fin n)) hrSat
    rw [colorFinset_gallaiTn, Finset.mem_range] at hrCol
    have hrn : r < n := by omega
    have hnotA : (⟨r, hrn⟩ : Fin n) ∉ A := fun hm ↦
      hrA (Finset.mem_image.mpr ⟨⟨r, hrn⟩, hm, rfl⟩)
    refine ⟨hrCol, hrn, hnotA, fun j hj ↦ ?_⟩
    have hne : (⟨r, hrn⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by simp; omega)
    have hsat := (EdgeLabeling.mem_saturatedColorFinset_iff.mp hrSat).2
    have hcol : (gallaiTn n) ⟨s(⟨r, hrn⟩, j), hne⟩ = r := by
      change (gallaiTn n).get ⟨r, hrn⟩ j hne = r
      rw [gallaiTn_get]
      exact min_eq_left hj.le
    obtain ⟨w, hwA, hwe⟩ := hsat ⟨s(⟨r, hrn⟩, j), hne⟩ hcol
    rw [Finset.mem_coe] at hwA
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact absurd hwA hnotA
    · exact hwA
  have hSout_card : #Sout ≤ 1 := by
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
    obtain ⟨_, hr₁_n, hr₁_notA, hr₁_all⟩ := hSout_prop r₁ hr₁
    obtain ⟨_, hr₂_n, hr₂_notA, hr₂_all⟩ := hSout_prop r₂ hr₂
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact absurd (hr₁_all ⟨r₂, hr₂_n⟩ hlt) hr₂_notA
    · rfl
    · exact absurd (hr₂_all ⟨r₁, hr₁_n⟩ hgt) hr₁_notA
  by_cases hSout_emp : Sout = ∅
  · have hsub : Sat ⊆ Avals := Finset.sdiff_eq_empty_iff_subset.mp hSout_emp
    calc (gallaiTn n).saturatedColorCount (A : Set (Fin n))
        = #Sat := rfl
      _ ≤ #Avals := Finset.card_le_card hsub
      _ ≤ #A := Finset.card_image_le
  · obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSout_emp
    obtain ⟨hr₀_lt, _, _, hr₀_all⟩ := hSout_prop r₀ hr₀
    have hn_ge2 : 2 ≤ n := by omega
    have htop_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ A := hr₀_all ⟨n - 1, by omega⟩ (by omega)
    have htop_vals : n - 1 ∈ Avals := Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩, htop_mem, rfl⟩
    have htop_not_sat : n - 1 ∉ Sat := by
      intro hm
      have hcol := (gallaiTn n).saturatedColorFinset_subset_colorFinset (A : Set (Fin n)) hm
      rw [colorFinset_gallaiTn, Finset.mem_range] at hcol
      omega
    have hSin_sub : Sat ∩ Avals ⊆ Avals.erase (n - 1) := by
      intro x hx
      rw [Finset.mem_inter] at hx
      exact Finset.mem_erase.mpr ⟨fun h ↦ htop_not_sat (h ▸ hx.1), hx.2⟩
    have hSin_card : #(Sat ∩ Avals) ≤ #A - 1 := by
      calc #(Sat ∩ Avals)
          ≤ #(Avals.erase (n - 1)) := Finset.card_le_card hSin_sub
        _ = #Avals - 1 := Finset.card_erase_of_mem htop_vals
        _ ≤ #A - 1 := Nat.sub_le_sub_right Finset.card_image_le 1
    have hA_pos : 1 ≤ #A := Finset.card_pos.mpr ⟨_, htop_mem⟩
    have hpart : #(Sat ∩ Avals) + #Sout = #Sat := Finset.card_inter_add_card_sdiff Sat Avals
    change #Sat ≤ #A
    omega

private lemma saturatedColorCount_pullback_iso {V₁ V₂ K : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] [DecidableEq K]
    (C : G₂.EdgeLabeling K) (e : G₁ ≃g G₂) (A : Set V₁) :
    (C.pullback e.toHom).saturatedColorCount A = C.saturatedColorCount (e '' A) := by
  rw [EdgeLabeling.saturatedColorCount_def, EdgeLabeling.saturatedColorCount_def]
  congr 1
  ext r
  simp only [EdgeLabeling.mem_saturatedColorFinset_iff, EdgeLabeling.mem_saturatedColors_iff,
    EdgeLabeling.mem_colorSet_iff, EdgeLabeling.pullback_apply]
  constructor
  · rintro ⟨⟨x, hx⟩, hsat⟩
    refine ⟨⟨e.toHom.mapEdgeSet x, hx⟩, fun y hy ↦ ?_⟩
    obtain ⟨v, hvA, hvx⟩ := hsat (e.symm.mapEdgeSet y)
      ((congrArg C (e.mapEdgeSet.apply_symm_apply y)).trans hy)
    refine ⟨e v, Set.mem_image_of_mem e hvA, ?_⟩
    obtain ⟨p, hp⟩ := y
    induction p using Sym2.ind with | _ a b =>
    have h1 : (e.symm.mapEdgeSet ⟨s(a, b), hp⟩ : Sym2 V₁) = s(e.symm a, e.symm b) := rfl
    rw [h1, Sym2.mem_iff] at hvx
    rw [Sym2.mem_iff]
    rcases hvx with h | h
    · left; exact (congrArg e h).trans (e.apply_symm_apply a)
    · right; exact (congrArg e h).trans (e.apply_symm_apply b)
  · rintro ⟨⟨y, hy⟩, hsat⟩
    refine ⟨⟨e.symm.mapEdgeSet y, (congrArg C (e.mapEdgeSet.apply_symm_apply y)).trans hy⟩,
      fun x hx ↦ ?_⟩
    obtain ⟨w, ⟨v, hvA, rfl⟩, hwx⟩ := hsat (e.toHom.mapEdgeSet x) hx
    refine ⟨v, hvA, ?_⟩
    obtain ⟨p, hp⟩ := x
    induction p using Sym2.ind with | _ a b =>
    have h1 : (e.toHom.mapEdgeSet ⟨s(a, b), hp⟩ : Sym2 V₂) = s(e a, e b) := rfl
    rw [h1, Sym2.mem_iff] at hwx
    rw [Sym2.mem_iff]
    rcases hwx with h | h
    · left; exact e.injective h
    · right; exact e.injective h

/-- Counterexample falsifying the intermediate termination claim `k ≥ 1` under the hypotheses of
the complete-graph proof setup before the global color-count inequality is used: for `m = 2` and
`n = 26`, `gallaiTn 26` satisfies `9 * 2 + 8 ≤ 26` and `¬ HasProperMK3 (gallaiTn 26) 2`, yet
`satStep (gallaiTn 26) 26 2 0 Finset.univ = none` and hence `algoTermStep (gallaiTn 26) 2 = 0`. -/
theorem gallaiTn_satStep_zero_none :
    ¬ HasProperMK3 (gallaiTn 26) 2 ∧
      9 * 2 + 8 ≤ Fintype.card (Fin 26) ∧
      satStep (gallaiTn 26) 26 2 0 Finset.univ = none ∧
      algoTermStep (gallaiTn 26) 2 = 0 := by
  have hno2 : ¬ HasProperMK3 (gallaiTn 26) 2 := fun h ↦
    not_hasProperMK3_one_gallaiTn 26 (h.mono (by decide))
  have hn26 : 9 * 2 + 8 ≤ Fintype.card (Fin 26) := by decide
  let S₀ : Finset (Fin 26) := Finset.univ
  let C₀ := induceTopColoring (gallaiTn 26) S₀
  have hsat_step : satStep (gallaiTn 26) 26 2 0 S₀ = none := by
    rw [satStep_eq_none_iff]
    refine ⟨fun vs _ _ hlen3 ↦ ?_, fun t hclq hrb ↦ ?_⟩
    · let e : (⊤ : SimpleGraph S₀) ≃g (⊤ : SimpleGraph (Fin 26)) :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {a b} ↦ Subtype.coe_ne_coe }
      have hsat_le : ∀ A : Finset S₀, C₀.saturatedColorCount (A : Set S₀) ≤ #A := by
        intro A
        have heq : C₀.saturatedColorCount (A : Set S₀) =
            (gallaiTn 26).saturatedColorCount (e '' (A : Set S₀)) :=
          saturatedColorCount_pullback_iso (gallaiTn 26) e (A : Set S₀)
        have himg : e '' (A : Set S₀) =
            ((A.image Subtype.val : Finset (Fin 26)) : Set (Fin 26)) := by
          ext x
          simp [e]
        rw [heq, himg]
        exact (saturatedColorCount_gallaiTn_le_card 26 _).trans Finset.card_image_le
      have hseq_le : C₀.seqIdealSatCount vs ≤ ∑ i ∈ Finset.range vs.length, (i + 1) := by
        rw [EdgeLabeling.seqIdealSatCount_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := C₀.ideallySaturatedColorCount_le_saturatedColorCount (vs.take (i + 1)).toFinset
        have h2 := hsat_le (vs.take (i + 1)).toFinset
        have h3 : #(vs.take (i + 1)).toFinset ≤ (vs.take (i + 1)).length := List.toFinset_card_le _
        have h4 : (vs.take (i + 1)).length ≤ i + 1 := by simp [List.length_take]
        omega
      have hsum_le : ∑ i ∈ Finset.range vs.length, (i + 1) ≤ 6 := by
        have hcases : vs.length = 0 ∨ vs.length = 1 ∨ vs.length = 2 ∨ vs.length = 3 := by omega
        rcases hcases with h | h | h | h <;> rw [h] <;> decide
      change (induceTopColoring (gallaiTn 26) S₀).seqIdealSatCount vs ≤ _ at hseq_le
      omega
    · have hmk1 : HasProperMK3 C₀ 1 :=
        hasProperMK3_one_iff.mpr
          (EdgeLabeling.hasRainbowClique_iff_exists_isNClique.mpr ⟨t, hclq, hrb⟩)
      exact absurd ((hasProperMK3_induceTopColoring_univ_iff (gallaiTn 26) 1).mp hmk1)
        (not_hasProperMK3_one_gallaiTn 26)
  have hterm : algoTermStep (gallaiTn 26) 2 = 0 := by
    symm
    refine eq_algoTermStep_of_ne_none_of_succ_eq_none ?_ ?_
    · rw [algoSeq_zero]; simp
    · rw [algoSeq_succ, algoSeq_zero, Option.bind_some]
      simpa [S₀] using hsat_step
  exact ⟨hno2, hn26, hsat_step, hterm⟩

private def rainbowTwentySix : (⊤ : SimpleGraph (Fin 26)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun i j _ ↦ min i.1 j.1 * 26 + max i.1 j.1)
    (fun i j _ ↦ by simp only [min_comm j.1 i.1, max_comm j.1 i.1])

private lemma injective_rainbowTwentySix : Function.Injective rainbowTwentySix := by
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcol
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have hval : min a₁.1 b₁.1 * 26 + max a₁.1 b₁.1 = min a₂.1 b₂.1 * 26 + max a₂.1 b₂.1 := hcol
  have ha₁ : a₁.1 < 26 := a₁.2
  have hb₁ : b₁.1 < 26 := b₁.2
  have ha₂ : a₂.1 < 26 := a₂.2
  have hb₂ : b₂.1 < 26 := b₂.2
  have hm : (a₁.1 = a₂.1 ∧ b₁.1 = b₂.1) ∨ (a₁.1 = b₂.1 ∧ b₁.1 = a₂.1) := by omega
  apply Subtype.ext
  rw [Sym2.eq_iff]
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
  · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩

/-- Non-vacuity witness at `m = 2` and `n = 26`: constructs an injective coloring `C` on
`⊤ : SimpleGraph (Fin 26)` with `#C.colorFinset = 325 > 49 = 2 * 26 - (2 + 1).choose 2` and
derives `HasProperMK3 C 2` from `complete_top_properMK3_of_lt_card_colorFinset`. -/
theorem exists_thm_main2_witness_fin_twentySix :
    ∃ C : (⊤ : SimpleGraph (Fin 26)).EdgeLabeling ℕ,
      9 * 2 + 8 ≤ Fintype.card (Fin 26) ∧
      2 * Fintype.card (Fin 26) - (2 + 1).choose 2 < #C.colorFinset ∧
      #C.colorFinset = 325 ∧
      HasProperMK3 C 2 := by
  have hcard : #rainbowTwentySix.colorFinset = 325 := by
    rw [rainbowTwentySix.card_colorFinset_eq_of_injective injective_rainbowTwentySix,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have h26 : 9 * 2 + 8 ≤ Fintype.card (Fin 26) := by decide
  have hcol : 2 * Fintype.card (Fin 26) - (2 + 1).choose 2 < #rainbowTwentySix.colorFinset := by
    rw [Fintype.card_fin, hcard]
    decide
  exact ⟨rainbowTwentySix, h26, hcol, hcard,
    complete_top_properMK3_of_lt_card_colorFinset rainbowTwentySix (by decide) h26 hcol⟩

end ErratumAndWitnesses

end Papers.arxiv_2402_18053
