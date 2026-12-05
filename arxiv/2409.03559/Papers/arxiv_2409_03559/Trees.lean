module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Nonlinear identifiability of directed acyclic graphs with partial excitation and
   measurement", arXiv:2409.03559, https://arxiv.org/abs/2409.03559. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03559.Necessary
public import Papers.arxiv_2409_03559.FullMeasurement
public import PaperLib.Combinatorics.Digraph.RootedForest

import PaperLib.Combinatorics.Digraph.OutForest

/-!
# Identifiability of Oriented Trees under Partial Excitation and Measurement

This module formalizes Section 5.1 of `arXiv:2409.03559` (Renato Vizuete and Julien M. Hendrickx,
"Nonlinear identifiability of directed acyclic graphs with partial excitation and measurement"),
establishing complete necessary and sufficient conditions for identifiability of finite oriented
trees (`Digraph.IsOrientedTree`) in the pure nonlinear class `\mathcal{F}_{Z,NL}`:

1. **Sufficiency for oriented trees**: reducing to full measurement via
   `prop_full_measurement_equivalence`, any finite oriented tree whose sources are excited, sinks
   are measured, and remaining nodes are excited or measured is uniformly identifiable in
   `PureNonlinear` (`networkIdentifiable_of_isOrientedTree`,
   `networkIdentifiableAt_of_isOrientedTree`).
   The proof injects single-source excitations along the unique simple-graph path from a reaching
   source `s` to each target arc `(i, j)`, using surjectivity of composition along the path and
   vanishing of non-reachable branches.
2. **Partial-pattern characterizations and symmetry for trees**: pointwise (`prop_trees_partial_at`)
   and uniform (`prop_trees_partial`) equivalences for nontrivial finite oriented trees, the
   minimal-action (`N^{m,e} = n`) disjoint-partition corollary
   (`prop_trees_partial_of_numActions_eq_card`), the full-measurement / full-excitation symmetry
   characterizations (`prop_trees_fullMeasurement_iff_sources_excited`,
   `prop_trees_fullExcitation_iff_sinks_measured`), and the canonical `n`-action sources-excited
   identification pattern (`sourcesExcitedPattern`,
   `sourcesExcited_nonSourcesMeasured_networkIdentifiable`).
3. **Canonical oriented tree witnesses**: concrete positive and negative witnesses on the 4-vertex
   directed path `Digraph.orientedPath 4` (`orientedPath_four_partial_patterns_witness`) and on
   the 4-vertex in-star `Digraph.inStar 3` (`inStar_three_partial_patterns_witness`), an oriented
   tree that is not a rooted forest.

## Main declarations

* `networkIdentifiable_of_isOrientedTree`, `networkIdentifiableAt_of_isOrientedTree`.
* `prop_trees_partial_at`, `prop_trees_partial`, `prop_trees_partial_of_numActions_eq_card`.
* `prop_trees_fullMeasurement_iff_sources_excited`,
  `prop_trees_fullExcitation_iff_sinks_measured`.
* `sourcesExcitedPattern`, `sourcesExcitedPattern_numActions`,
  `sourcesExcited_nonSourcesMeasured_networkIdentifiable`.
* `orientedPath_four_partial_patterns_witness`, `inStar_three_partial_patterns_witness`.

## Source correspondence

* `arXiv.tex` (`arXiv:2409.03559v1`, Section 5.1):
  - Proposition (`prop:trees_partial`, `arXiv.tex:534-553`):
    `networkIdentifiable_of_isOrientedTree`, `networkIdentifiableAt_of_isOrientedTree`,
    `prop_trees_partial_at`, `prop_trees_partial`, `prop_trees_partial_of_numActions_eq_card`.
  - Symmetry remark (`arXiv.tex:555-557`):
    `prop_trees_fullMeasurement_iff_sources_excited`,
    `prop_trees_fullExcitation_iff_sinks_measured`, `sourcesExcitedPattern`,
    `sourcesExcited_nonSourcesMeasured_networkIdentifiable`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation Set

namespace Papers.arxiv_2409_03559

/-! ### 1. Unique-Parent Tree Paths and Sufficiency for Oriented Trees -/

section OrientedTreeSufficiency

private lemma adj_toSimpleGraphInclusive_of_adj {V : Type*} {D : Digraph V}
    (hloop : D.IsLoopless) {u w : V} (h : D.Adj u w) : D.toSimpleGraphInclusive.Adj u w := by
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨hloop.ne_of_adj h, .inl h⟩

private def arrowWalkToSimpleWalk {V : Type*} {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V}, TauCeti.ArrowWalk D.AdjHom x y → D.toSimpleGraphInclusive.Walk x y
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (arrowWalkToSimpleWalk hloop p).concat (adj_toSimpleGraphInclusive_of_adj hloop e.down)

private lemma arrowWalkToSimpleWalk_support {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    {x : V} :
    ∀ {y : V} (p : TauCeti.ArrowWalk D.AdjHom x y),
      (arrowWalkToSimpleWalk hloop p).support =
        TauCeti.ArrowWalk.vertices (Q := D.AdjHom) p := by
  intro y p
  induction p with
  | nil => rfl
  | @cons u w p e ih =>
    have hcons : (arrowWalkToSimpleWalk hloop (TauCeti.ArrowWalk.cons p e)).support =
        ((arrowWalkToSimpleWalk hloop p).concat
          (adj_toSimpleGraphInclusive_of_adj hloop e.down)).support := rfl
    rw [hcons, SimpleGraph.Walk.support_concat, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append]

private lemma isPath_arrowWalkToSimpleWalk {V : Type*} {D : Digraph V} (hD : D.IsAcyclic)
    {x y : V} (p : TauCeti.ArrowWalk D.AdjHom x y) :
    (arrowWalkToSimpleWalk hD.isLoopless p).IsPath := by
  refine SimpleGraph.Walk.IsPath.mk' ?_
  rw [arrowWalkToSimpleWalk_support]
  exact (TauCeti.ArrowWalk.isPath_def p).mp (hD.isPath_arrowWalk p)

private lemma eq_of_adj_of_reflTransGen_of_isOrientedTree {V : Type*} {G : Digraph V}
    (htree : G.IsOrientedTree) {s a b₁ b₂ : V} (hb₁a : G.Adj b₁ a) (hb₂a : G.Adj b₂ a)
    (hsb₁ : Relation.ReflTransGen G.Adj s b₁) (hsb₂ : Relation.ReflTransGen G.Adj s b₂) :
    b₁ = b₂ := by
  obtain ⟨p₁⟩ := G.nonempty_arrowWalk_iff_reflTransGen.mpr hsb₁
  obtain ⟨p₂⟩ := G.nonempty_arrowWalk_iff_reflTransGen.mpr hsb₂
  let hloop := htree.isAcyclic.isLoopless
  let q₁ : TauCeti.ArrowWalk G.AdjHom s a := p₁.cons ⟨hb₁a⟩
  let q₂ : TauCeti.ArrowWalk G.AdjHom s a := p₂.cons ⟨hb₂a⟩
  let w₁ : G.toSimpleGraphInclusive.Path s a :=
    ⟨arrowWalkToSimpleWalk hloop q₁, isPath_arrowWalkToSimpleWalk htree.isAcyclic q₁⟩
  let w₂ : G.toSimpleGraphInclusive.Path s a :=
    ⟨arrowWalkToSimpleWalk hloop q₂, isPath_arrowWalkToSimpleWalk htree.isAcyclic q₂⟩
  have hw : w₁.1 = w₂.1 :=
    congrArg Subtype.val ((htree.2.isAcyclic.subsingleton_path s a).elim w₁ w₂)
  have hpen := congrArg SimpleGraph.Walk.penultimate hw
  change ((arrowWalkToSimpleWalk hloop p₁).concat
      (adj_toSimpleGraphInclusive_of_adj hloop hb₁a)).penultimate =
    ((arrowWalkToSimpleWalk hloop p₂).concat
      (adj_toSimpleGraphInclusive_of_adj hloop hb₂a)).penultimate at hpen
  rwa [SimpleGraph.Walk.penultimate_concat, SimpleGraph.Walk.penultimate_concat] at hpen

private lemma evalOutput_excSignal_eq_zero_of_not_reflTransGen {V : Type*} [Fintype V]
    {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+) {g : V → V → ℝ → ℝ}
    (hg0 : ∀ ⦃a b : V⦄, G.Adj b a → g a b 0 = 0) (N_e : Finset V) (s : V)
    {u : V → ℕ → ℝ} (hu : ∀ r : V, r ≠ s → ∀ t : ℕ, u r t = 0)
    {a : V} (hna : ¬ Relation.ReflTransGen G.Adj s a) (d : ℕ) :
    evalOutput hG m g (excSignal N_e u) a d = 0 := by
  refine evalOutput_zero_of_zero hG m hg0 a d fun r t hra _ ↦ ?_
  have hrs : r ≠ s := fun heq ↦ hna (heq ▸ hra)
  by_cases hr : r ∈ N_e
  · rw [excSignal_apply_of_mem hr, hu r hrs t]
  · exact excSignal_apply_of_notMem hr t

private lemma evalOutput_tree_path_eq_and_surjective {V : Type*} [Fintype V]
    {G : Digraph V} (htree : G.IsOrientedTree) (m : V → V → ℕ+) {P : IdentificationPattern V}
    {f f' : V → V → ℝ → ℝ} (hf : EdgeInClass G PureNonlinear f)
    (hf' : EdgeInClass G PureNonlinear f') {s j : V} (hs : G.IsSource s) (hse : s ∈ P.excited)
    (hagree : ∀ a b : V, Relation.ReflTransGen G.Adj a j → G.Adj b a → f a b = f' a b)
    (u : ℝ → V → ℕ → ℝ) (hu_self : ∀ z t, u z s t = z)
    (hu_ne : ∀ z r, r ≠ s → ∀ t, u z r t = 0) :
    ∀ a : V, Relation.ReflTransGen G.Adj s a → Relation.ReflTransGen G.Adj a j → ∀ d : ℕ,
      (∀ z : ℝ, evalOutput htree.isAcyclic m f (excSignal P.excited (u z)) a d =
          evalOutput htree.isAcyclic m f' (excSignal P.excited (u z)) a d) ∧
        Function.Surjective
          (fun z : ℝ ↦ evalOutput htree.isAcyclic m f (excSignal P.excited (u z)) a d) := by
  classical
  intro a hsa haj d
  induction a using (wellFounded_transGen_adj htree.isAcyclic).induction generalizing d with
  | h a ih =>
    by_cases has : a = s
    · subst has
      refine ⟨fun z ↦ ?_, fun y ↦ ⟨y, ?_⟩⟩
      · rw [evalOutput_of_isSource htree.isAcyclic m f _ hs,
          evalOutput_of_isSource htree.isAcyclic m f' _ hs]
      · dsimp only
        rw [evalOutput_of_isSource htree.isAcyclic m f _ hs, excSignal_apply_of_mem hse,
          hu_self y (d + 1)]
    · obtain ⟨p, hsp, hpa⟩ :=
        Relation.TransGen.tail'_iff.mp
          ((Relation.reflTransGen_iff_eq_or_transGen.mp hsa).resolve_left has)
      have hp_mem : p ∈ inNeighbors G a := mem_inNeighbors_iff.mpr hpa
      have ih_p := ih p (Relation.TransGen.single hpa) hsp (Relation.ReflTransGen.head hpa haj)
        (d + m a p)
      have heval (g : V → V → ℝ → ℝ) (hg0 : ∀ ⦃u v : V⦄, G.Adj v u → g u v 0 = 0) (z : ℝ) :
          evalOutput htree.isAcyclic m g (excSignal P.excited (u z)) a d =
            g a p (evalOutput htree.isAcyclic m g (excSignal P.excited (u z)) p (d + m a p)) := by
        rw [evalOutput_eq, ← Finset.add_sum_erase _ _ hp_mem]
        have hu_zero : excSignal P.excited (u z) a (d + 1) = 0 := by
          by_cases hae : a ∈ P.excited
          · rw [excSignal_apply_of_mem hae, hu_ne z a has (d + 1)]
          · exact excSignal_apply_of_notMem hae (d + 1)
        have hrest : ∑ k ∈ (inNeighbors G a).erase p,
            g a k (evalOutput htree.isAcyclic m g (excSignal P.excited (u z)) k (d + m a k)) =
              0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          obtain ⟨hkp, hka⟩ := Finset.mem_erase.mp hk
          have hka_adj : G.Adj k a := mem_inNeighbors_iff.mp hka
          have hnk : ¬ Relation.ReflTransGen G.Adj s k := fun hsk ↦
            hkp (eq_of_adj_of_reflTransGen_of_isOrientedTree htree hpa hka_adj hsp hsk).symm
          rw [evalOutput_excSignal_eq_zero_of_not_reflTransGen htree.isAcyclic m hg0 P.excited s
            (hu_ne z) hnk (d + m a k), hg0 hka_adj]
        rw [hu_zero, add_zero, hrest, add_zero]
      have hf0 : ∀ ⦃u v : V⦄, G.Adj v u → f u v 0 = 0 := fun _ _ huv ↦ (hf huv).map_zero
      have hf'0 : ∀ ⦃u v : V⦄, G.Adj v u → f' u v 0 = 0 := fun _ _ huv ↦ (hf' huv).map_zero
      have hfap : f a p = f' a p := hagree a p haj hpa
      refine ⟨fun z ↦ ?_, ?_⟩
      · rw [heval f hf0 z, heval f' hf'0 z, hfap, ih_p.1 z]
      · have hfun : (fun z : ℝ ↦
            evalOutput htree.isAcyclic m f (excSignal P.excited (u z)) a d) =
              fun z : ℝ ↦
                f a p (evalOutput htree.isAcyclic m f (excSignal P.excited (u z)) p (d + m a p)) :=
          funext (heval f hf0)
        rw [hfun]
        exact (hf hpa).surjective.comp ih_p.2

/-- **Sufficiency for oriented trees**: if `G` is a finite oriented tree and an identification
pattern `P` excites all sources, measures all sinks, and covers every vertex by excitation or
measurement, then `G` is uniformly identifiable in `PureNonlinear`. -/
theorem networkIdentifiable_of_isOrientedTree {V : Type*} [Fintype V] {G : Digraph V}
    (htree : G.IsOrientedTree) (m : V → V → ℕ+) {P : IdentificationPattern V}
    (hsrc : ∀ v : V, G.IsSource v → v ∈ P.excited)
    (hsink : ∀ v : V, G.IsSink v → v ∈ P.measured)
    (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured) :
    NetworkIdentifiable htree.isAcyclic m P PureNonlinear := by
  classical
  rw [prop_full_measurement_equivalence htree.isAcyclic m hsink hcover, networkIdentifiable_def]
  intro f hf
  rw [networkIdentifiableAt_iff]
  intro f' hf' hm i
  induction i using (wellFounded_transGen_adj htree.isAcyclic).induction with
  | h i ih =>
    intro j hij
    obtain ⟨s, hs, hsj⟩ := htree.isAcyclic.exists_isSource_reflTransGen j
    have hse : s ∈ P.excited := hsrc s hs
    have hagree : ∀ a b : V, Relation.ReflTransGen G.Adj a j → G.Adj b a → f a b = f' a b :=
      fun a _ haj hba ↦ ih a (Relation.TransGen.tail' haj hij) hba
    let u : ℝ → V → ℕ → ℝ := fun z r _ ↦ if r = s then z else 0
    have hu_self : ∀ z t, u z s t = z := fun z t ↦ by simp [u]
    have hu_ne : ∀ z r, r ≠ s → ∀ t, u z r t = 0 := fun z r hrs t ↦ by simp [u, hrs]
    obtain ⟨hj_eq, hj_surj⟩ := evalOutput_tree_path_eq_and_surjective htree m hf hf' hs hse
      hagree u hu_self hu_ne j hsj .refl (m i j)
    have hf0 : ∀ ⦃a b : V⦄, G.Adj b a → f a b 0 = 0 := fun _ _ hab ↦ (hf hab).map_zero
    have hf'0 : ∀ ⦃a b : V⦄, G.Adj b a → f' a b 0 = 0 := fun _ _ hab ↦ (hf' hab).map_zero
    have hio (g : V → V → ℝ → ℝ) (hg0 : ∀ ⦃a b : V⦄, G.Adj b a → g a b 0 = 0) (z : ℝ) :
        ioMap htree.isAcyclic m g P.excited i (u z) =
          g i j (evalOutput htree.isAcyclic m g (excSignal P.excited (u z)) j (m i j)) := by
      rw [ioMap_def, ← Finset.add_sum_erase _ _ (mem_inNeighbors_iff.mpr hij)]
      have hrest : ∑ k ∈ (inNeighbors G i).erase j,
          g i k (evalOutput htree.isAcyclic m g (excSignal P.excited (u z)) k (m i k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
        have hki_adj : G.Adj k i := mem_inNeighbors_iff.mp hki
        have hnk : ¬ Relation.ReflTransGen G.Adj s k := fun hsk ↦
          hkj (eq_of_adj_of_reflTransGen_of_isOrientedTree htree hij hki_adj hsj hsk).symm
        rw [evalOutput_excSignal_eq_zero_of_not_reflTransGen htree.isAcyclic m hg0 P.excited s
          (hu_ne z) hnk (m i k), hg0 hki_adj]
      rw [hrest, add_zero]
    ext x
    obtain ⟨z, hz⟩ := hj_surj x
    dsimp only at hz
    have hmi := congrFun (hm i (Finset.mem_univ i)) (u z)
    change ioMap htree.isAcyclic m f P.excited i (u z) =
      ioMap htree.isAcyclic m f' P.excited i (u z) at hmi
    rw [hio f hf0 z, hio f' hf'0 z, ← hj_eq z, hz] at hmi
    exact hmi

/-- Pointwise sufficiency for oriented trees at any edge-function family `f` in `PureNonlinear`.
-/
theorem networkIdentifiableAt_of_isOrientedTree {V : Type*} [Fintype V] {G : Digraph V}
    (htree : G.IsOrientedTree) (m : V → V → ℕ+) {P : IdentificationPattern V}
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G PureNonlinear f)
    (hsrc : ∀ v : V, G.IsSource v → v ∈ P.excited)
    (hsink : ∀ v : V, G.IsSink v → v ∈ P.measured)
    (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured) :
    NetworkIdentifiableAt htree.isAcyclic m P PureNonlinear f :=
  networkIdentifiable_of_isOrientedTree htree m hsrc hsink hcover f hf

end OrientedTreeSufficiency

/-! ### 2. Partial-Pattern Characterization and Symmetry for Oriented Trees -/

section TreeCharacterizations

/-- Pointwise characterization for oriented trees: a nontrivial finite oriented tree is
identifiable at `f ∈ PureNonlinear` under pattern `P` if and only if all sources are excited,
all sinks are measured, and every vertex is excited or measured. -/
theorem prop_trees_partial_at {V : Type*} [Fintype V] [Nontrivial V] {G : Digraph V}
    (htree : G.IsOrientedTree) (m : V → V → ℕ+) {P : IdentificationPattern V}
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G PureNonlinear f) :
    NetworkIdentifiableAt htree.isAcyclic m P PureNonlinear f ↔
      (∀ v : V, G.IsSource v → v ∈ P.excited) ∧
        (∀ v : V, G.IsSink v → v ∈ P.measured) ∧
        (∀ v : V, v ∈ P.excited ∨ v ∈ P.measured) := by
  refine ⟨fun hident ↦ ?_, fun ⟨hsrc, hsink, hcover⟩ ↦
    networkIdentifiableAt_of_isOrientedTree htree m hf hsrc hsink hcover⟩
  have hconn := htree.connected_toSimpleGraphInclusive
  exact ⟨fun _ hv ↦ source_mem_excited_of_networkIdentifiableAt hconn hf hident hv,
    fun _ hv ↦ sink_mem_measured_of_networkIdentifiableAt hconn hf hident hv,
    prop_excite_measure_at hconn hf hident⟩

/-- Uniform characterization for oriented trees: a nontrivial finite oriented tree is uniformly
identifiable in `PureNonlinear` under pattern `P` if and only if all sources are excited, all
sinks are measured, and every vertex is excited or measured. -/
theorem prop_trees_partial {V : Type*} [Fintype V] [Nontrivial V] {G : Digraph V}
    (htree : G.IsOrientedTree) (m : V → V → ℕ+) {P : IdentificationPattern V} :
    NetworkIdentifiable htree.isAcyclic m P PureNonlinear ↔
      (∀ v : V, G.IsSource v → v ∈ P.excited) ∧
        (∀ v : V, G.IsSink v → v ∈ P.measured) ∧
        (∀ v : V, v ∈ P.excited ∨ v ∈ P.measured) := by
  refine ⟨fun hident ↦ ?_, fun ⟨hsrc, hsink, hcover⟩ ↦
    networkIdentifiable_of_isOrientedTree htree m hsrc hsink hcover⟩
  obtain ⟨hsrc, hsink, hcover, -⟩ :=
    necessary_pattern_conditions_of_networkIdentifiable
      htree.connected_toSimpleGraphInclusive hident
  exact ⟨hsrc, hsink, hcover⟩

/-- Minimum-action (`P.numActions = Fintype.card V`) characterization for oriented trees: when the
action budget equals `Fintype.card V`, `P` achieves uniform identifiability with disjoint
excited and measured sets if and only if all sources are excited, all sinks are measured, and
every vertex is excited or measured. -/
theorem prop_trees_partial_of_numActions_eq_card {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} (htree : G.IsOrientedTree) (m : V → V → ℕ+) {P : IdentificationPattern V}
    (hnum : P.numActions = Fintype.card V) :
    (NetworkIdentifiable htree.isAcyclic m P PureNonlinear ∧ Disjoint P.excited P.measured) ↔
      (∀ v : V, G.IsSource v → v ∈ P.excited) ∧
        (∀ v : V, G.IsSink v → v ∈ P.measured) ∧
        (∀ v : V, v ∈ P.excited ∨ v ∈ P.measured) := by
  refine ⟨fun ⟨hident, _⟩ ↦ (prop_trees_partial htree m).mp hident,
    fun ⟨hsrc, hsink, hcover⟩ ↦ ⟨networkIdentifiable_of_isOrientedTree htree m hsrc hsink hcover,
      (P.numActions_eq_card_iff_disjoint hcover).mp hnum⟩⟩

/-- Full-measurement symmetry characterization for oriented trees: measuring every node, a
nontrivial finite oriented tree is uniformly identifiable in `PureNonlinear` under
`(N_e, Finset.univ)` if and only if every source lies in `N_e`. -/
theorem prop_trees_fullMeasurement_iff_sources_excited {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} (htree : G.IsOrientedTree) (m : V → V → ℕ+) (N_e : Finset V) :
    NetworkIdentifiable htree.isAcyclic m ⟨N_e, Finset.univ⟩ PureNonlinear ↔
      ∀ v : V, G.IsSource v → v ∈ N_e := by
  rw [prop_trees_partial htree m]
  exact ⟨fun h ↦ h.1, fun h ↦
    ⟨h, fun v _ ↦ Finset.mem_univ v, fun v ↦ Or.inr (Finset.mem_univ v)⟩⟩

/-- Dual full-excitation characterization for oriented trees: exciting every node, a nontrivial
finite oriented tree is uniformly identifiable in `PureNonlinear` under `(Finset.univ, N_m)` if
and only if every sink lies in `N_m`. -/
theorem prop_trees_fullExcitation_iff_sinks_measured {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} (htree : G.IsOrientedTree) (m : V → V → ℕ+) (N_m : Finset V) :
    NetworkIdentifiable htree.isAcyclic m ⟨Finset.univ, N_m⟩ PureNonlinear ↔
      ∀ v : V, G.IsSink v → v ∈ N_m := by
  rw [prop_trees_partial htree m]
  exact ⟨fun h ↦ h.2.1, fun h ↦
    ⟨fun v _ ↦ Finset.mem_univ v, h, fun v ↦ Or.inl (Finset.mem_univ v)⟩⟩

/-- The canonical identification pattern exciting all source vertices and measuring all non-source
vertices. -/
noncomputable def sourcesExcitedPattern {V : Type*} [Fintype V] (G : Digraph V) :
    IdentificationPattern V := by
  classical
  exact ⟨Finset.univ.filter G.IsSource, Finset.univ.filter (fun v ↦ ¬ G.IsSource v)⟩

/-- Definitional unfolding of `sourcesExcitedPattern`. -/
lemma sourcesExcitedPattern_def {V : Type*} [Fintype V] (G : Digraph V) :
    sourcesExcitedPattern G = by
      classical
      exact ⟨Finset.univ.filter G.IsSource, Finset.univ.filter (fun v ↦ ¬ G.IsSource v)⟩ :=
  rfl

/-- Membership in `(sourcesExcitedPattern G).excited`. -/
@[simp, grind =] theorem mem_sourcesExcitedPattern_excited {V : Type*} [Fintype V]
    {G : Digraph V} {v : V} : v ∈ (sourcesExcitedPattern G).excited ↔ G.IsSource v := by
  classical
  simp [sourcesExcitedPattern_def]

/-- Membership in `(sourcesExcitedPattern G).measured`. -/
@[simp, grind =] theorem mem_sourcesExcitedPattern_measured {V : Type*} [Fintype V]
    {G : Digraph V} {v : V} : v ∈ (sourcesExcitedPattern G).measured ↔ ¬ G.IsSource v := by
  classical
  simp [sourcesExcitedPattern_def]

/-- `sourcesExcitedPattern G` has total action count equal to `Fintype.card V`. -/
theorem sourcesExcitedPattern_numActions {V : Type*} [Fintype V] (G : Digraph V) :
    (sourcesExcitedPattern G).numActions = Fintype.card V := by
  classical
  rw [IdentificationPattern.numActions_eq_card_iff_disjoint]
  · rw [Finset.disjoint_left]
    intro v hve hvm
    exact (mem_sourcesExcitedPattern_measured.mp hvm)
      (mem_sourcesExcitedPattern_excited.mp hve)
  · intro v
    by_cases hv : G.IsSource v
    · exact Or.inl (mem_sourcesExcitedPattern_excited.mpr hv)
    · exact Or.inr (mem_sourcesExcitedPattern_measured.mpr hv)

/-- Exciting all source vertices and measuring all non-source vertices uses `Fintype.card V`
actions and uniformly identifies any nontrivial finite oriented tree in `PureNonlinear`. -/
theorem sourcesExcited_nonSourcesMeasured_networkIdentifiable {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} (htree : G.IsOrientedTree) (m : V → V → ℕ+) :
    (sourcesExcitedPattern G).numActions = Fintype.card V ∧
      NetworkIdentifiable htree.isAcyclic m (sourcesExcitedPattern G) PureNonlinear := by
  refine ⟨sourcesExcitedPattern_numActions G, ?_⟩
  refine networkIdentifiable_of_isOrientedTree htree m ?_ ?_ ?_
  · intro v hv
    exact mem_sourcesExcitedPattern_excited.mpr hv
  · intro v hv
    exact mem_sourcesExcitedPattern_measured.mpr
      (not_isSource_of_isSink_of_connected htree.connected_toSimpleGraphInclusive hv)
  · intro v
    by_cases hv : G.IsSource v
    · exact Or.inl (mem_sourcesExcitedPattern_excited.mpr hv)
    · exact Or.inr (mem_sourcesExcitedPattern_measured.mpr hv)

end TreeCharacterizations

/-! ### 3. Canonical Oriented Tree Witnesses on `orientedPath 4` and `inStar 3` -/

section Witnesses

/-- Intended-domain positive and negative witnesses on the 4-vertex directed path
`0 → 1 → 2 → 3` (`Digraph.orientedPath 4`): the sources-excited pattern `({0}, {1, 2, 3})`,
sinks-measured-others-excited pattern `({0, 1, 2}, {3})`, and mixed pattern `({0, 2}, {1, 3})`
each have 4 disjoint actions and uniformly identify the network for all positive delays `m`,
whereas omitting source `0` from `excited`, omitting sink `3` from `measured`, or leaving node `2`
unexcited and unmeasured destroys identifiability both at `x ↦ x ^ 3` and uniformly. -/
theorem orientedPath_four_partial_patterns_witness :
    let G : Digraph (Fin 4) := Digraph.orientedPath 4
    let f : Fin 4 → Fin 4 → ℝ → ℝ := fun _ _ x ↦ x ^ 3
    let P_src : IdentificationPattern (Fin 4) := ⟨{0}, {1, 2, 3}⟩
    let P_snk : IdentificationPattern (Fin 4) := ⟨{0, 1, 2}, {3}⟩
    let P_mix : IdentificationPattern (Fin 4) := ⟨{0, 2}, {1, 3}⟩
    let P_badSrc : IdentificationPattern (Fin 4) := ⟨{1, 2}, {0, 3}⟩
    let P_badSnk : IdentificationPattern (Fin 4) := ⟨{0, 1, 3}, {2}⟩
    let P_badCov : IdentificationPattern (Fin 4) := ⟨{0}, {1, 3}⟩
    ∃ htree : G.IsOrientedTree,
      G.IsRootedTree ∧
      EdgeInClass G PureNonlinear f ∧
      P_src.numActions = 4 ∧ Disjoint P_src.excited P_src.measured ∧
      P_snk.numActions = 4 ∧ Disjoint P_snk.excited P_snk.measured ∧
      P_mix.numActions = 4 ∧ Disjoint P_mix.excited P_mix.measured ∧
      ∀ m : Fin 4 → Fin 4 → ℕ+,
        NetworkIdentifiable htree.isAcyclic m P_src PureNonlinear ∧
        NetworkIdentifiable htree.isAcyclic m P_snk PureNonlinear ∧
        NetworkIdentifiable htree.isAcyclic m P_mix PureNonlinear ∧
        ¬ NetworkIdentifiableAt htree.isAcyclic m P_badSrc PureNonlinear f ∧
        ¬ NetworkIdentifiable htree.isAcyclic m P_badSrc PureNonlinear ∧
        ¬ NetworkIdentifiableAt htree.isAcyclic m P_badSnk PureNonlinear f ∧
        ¬ NetworkIdentifiable htree.isAcyclic m P_badSnk PureNonlinear ∧
        ¬ NetworkIdentifiableAt htree.isAcyclic m P_badCov PureNonlinear f ∧
        ¬ NetworkIdentifiable htree.isAcyclic m P_badCov PureNonlinear := by
  intro G f P_src P_snk P_mix P_badSrc P_badSnk P_badCov
  have hrt : G.IsRootedTree := Digraph.isRootedTree_orientedPath (n := 4) (by omega)
  have htree : G.IsOrientedTree := hrt.isOrientedTree
  have hf : EdgeInClass G PureNonlinear f := fun _ _ _ ↦ pureNonlinear_pow_three
  have hsrc_iff : ∀ v : Fin 4, G.IsSource v ↔ v = 0 :=
    Digraph.isSource_orientedPath_succ_iff 3
  have hsnk_iff : ∀ v : Fin 4, G.IsSink v ↔ v = 3 := fun v ↦ by
    rw [Digraph.isSink_orientedPath_iff, Fin.ext_iff]
    change v.1 + 1 = 4 ↔ v.1 = 3
    omega
  refine ⟨htree, hrt, hf, by decide, by decide, by decide, by decide, by decide, by decide,
    fun m ↦ ?_⟩
  have hpos_src : NetworkIdentifiable htree.isAcyclic m P_src PureNonlinear := by
    refine (prop_trees_partial_of_numActions_eq_card htree m (by decide)).mpr ⟨?_, ?_, ?_⟩ |>.1
    · intro v hv
      rw [(hsrc_iff v).mp hv]
      decide
    · intro v hv
      rw [(hsnk_iff v).mp hv]
      decide
    · intro v
      fin_cases v <;> decide
  have hpos_snk : NetworkIdentifiable htree.isAcyclic m P_snk PureNonlinear := by
    refine (prop_trees_partial_of_numActions_eq_card htree m (by decide)).mpr ⟨?_, ?_, ?_⟩ |>.1
    · intro v hv
      rw [(hsrc_iff v).mp hv]
      decide
    · intro v hv
      rw [(hsnk_iff v).mp hv]
      decide
    · intro v
      fin_cases v <;> decide
  have hpos_mix : NetworkIdentifiable htree.isAcyclic m P_mix PureNonlinear := by
    refine (prop_trees_partial_of_numActions_eq_card htree m (by decide)).mpr ⟨?_, ?_, ?_⟩ |>.1
    · intro v hv
      rw [(hsrc_iff v).mp hv]
      decide
    · intro v hv
      rw [(hsnk_iff v).mp hv]
      decide
    · intro v
      fin_cases v <;> decide
  have hneg_srcAt : ¬ NetworkIdentifiableAt htree.isAcyclic m P_badSrc PureNonlinear f := by
    intro h
    have h0 : (0 : Fin 4) ∈ P_badSrc.excited :=
      ((prop_trees_partial_at htree m hf).mp h).1 0 ((hsrc_iff 0).mpr rfl)
    exact absurd h0 (by decide)
  have hneg_snkAt : ¬ NetworkIdentifiableAt htree.isAcyclic m P_badSnk PureNonlinear f := by
    intro h
    have h3 : (3 : Fin 4) ∈ P_badSnk.measured :=
      ((prop_trees_partial_at htree m hf).mp h).2.1 3 ((hsnk_iff 3).mpr rfl)
    exact absurd h3 (by decide)
  have hneg_covAt : ¬ NetworkIdentifiableAt htree.isAcyclic m P_badCov PureNonlinear f := by
    intro h
    have h2 : (2 : Fin 4) ∈ P_badCov.excited ∨ (2 : Fin 4) ∈ P_badCov.measured :=
      ((prop_trees_partial_at htree m hf).mp h).2.2 2
    rcases h2 with h2e | h2m
    · exact absurd h2e (by decide)
    · exact absurd h2m (by decide)
  exact ⟨hpos_src, hpos_snk, hpos_mix, hneg_srcAt, fun h ↦ hneg_srcAt (h f hf),
    hneg_snkAt, fun h ↦ hneg_snkAt (h f hf), hneg_covAt, fun h ↦ hneg_covAt (h f hf)⟩

/-- Intended-domain positive and negative witnesses on the 4-vertex in-star `Digraph.inStar 3`
(`1 → 0`, `2 → 0`, `3 → 0`), an oriented tree that is not a rooted forest: the minimal 4-action
pattern `({1, 2, 3}, {0})` (exciting all sources and measuring the unique sink), the
sources-excited full-measurement pattern `({1, 2, 3}, univ)`, and the sinks-measured
full-excitation pattern `(univ, {0})` all uniformly identify the network for all positive delays
`m`, whereas leaving source `3` unexcited or sink `0` unmeasured breaks identifiability both at
`x ↦ x ^ 3 + x` and uniformly. -/
theorem inStar_three_partial_patterns_witness :
    let G : Digraph (Fin 4) := Digraph.inStar 3
    let f : Fin 4 → Fin 4 → ℝ → ℝ := fun _ _ x ↦ x ^ 3 + x
    let P_min : IdentificationPattern (Fin 4) := ⟨{1, 2, 3}, {0}⟩
    let P_fullMeas : IdentificationPattern (Fin 4) := ⟨{1, 2, 3}, Finset.univ⟩
    let P_fullExc : IdentificationPattern (Fin 4) := ⟨Finset.univ, {0}⟩
    let P_badSrc : IdentificationPattern (Fin 4) := ⟨{1, 2}, {0, 3}⟩
    let P_badSnk : IdentificationPattern (Fin 4) := ⟨{0, 1, 2, 3}, ∅⟩
    ∃ htree : G.IsOrientedTree,
      ¬ G.IsRootedForest ∧
      EdgeInClass G PureNonlinear f ∧
      P_min.numActions = 4 ∧ Disjoint P_min.excited P_min.measured ∧
      ∀ m : Fin 4 → Fin 4 → ℕ+,
        NetworkIdentifiable htree.isAcyclic m P_min PureNonlinear ∧
        NetworkIdentifiable htree.isAcyclic m P_fullMeas PureNonlinear ∧
        NetworkIdentifiable htree.isAcyclic m P_fullExc PureNonlinear ∧
        ¬ NetworkIdentifiableAt htree.isAcyclic m P_badSrc PureNonlinear f ∧
        ¬ NetworkIdentifiable htree.isAcyclic m P_badSrc PureNonlinear ∧
        ¬ NetworkIdentifiableAt htree.isAcyclic m P_badSnk PureNonlinear f ∧
        ¬ NetworkIdentifiable htree.isAcyclic m P_badSnk PureNonlinear := by
  intro G f P_min P_fullMeas P_fullExc P_badSrc P_badSnk
  have htree : G.IsOrientedTree := Digraph.isOrientedTree_inStar 3
  have hnrf : ¬ G.IsRootedForest := Digraph.not_isRootedForest_inStar (n := 3) (by omega)
  have hf : EdgeInClass G PureNonlinear f := fun _ _ _ ↦ pureNonlinear_pow_three_add_id
  have hsrc_iff : ∀ v : Fin 4, G.IsSource v ↔ v ≠ 0 := by
    intro v
    refine ⟨fun hv h0 ↦ ?_, fun hv u hu ↦ hv hu.2⟩
    subst h0
    exact hv 1 ⟨by decide, rfl⟩
  have hsnk_iff : ∀ v : Fin 4, G.IsSink v ↔ v = 0 := by
    intro v
    refine ⟨fun hv ↦ ?_, fun h0 w hw ↦ ?_⟩
    · by_contra hv0
      exact hv 0 ⟨hv0, rfl⟩
    · subst h0
      exact hw.1 rfl
  refine ⟨htree, hnrf, hf, by decide, by decide, fun m ↦ ?_⟩
  have hpos_min : NetworkIdentifiable htree.isAcyclic m P_min PureNonlinear := by
    refine (prop_trees_partial_of_numActions_eq_card htree m (by decide)).mpr ⟨?_, ?_, ?_⟩ |>.1
    · intro v hv
      have hne := (hsrc_iff v).mp hv
      fin_cases v
      · exact absurd rfl hne
      all_goals decide
    · intro v hv
      rw [(hsnk_iff v).mp hv]
      decide
    · intro v
      fin_cases v <;> decide
  have hpos_fullMeas : NetworkIdentifiable htree.isAcyclic m P_fullMeas PureNonlinear := by
    refine (prop_trees_fullMeasurement_iff_sources_excited htree m {1, 2, 3}).mpr ?_
    intro v hv
    have hne := (hsrc_iff v).mp hv
    fin_cases v
    · exact absurd rfl hne
    all_goals decide
  have hpos_fullExc : NetworkIdentifiable htree.isAcyclic m P_fullExc PureNonlinear := by
    refine (prop_trees_fullExcitation_iff_sinks_measured htree m {0}).mpr ?_
    intro v hv
    rw [(hsnk_iff v).mp hv]
    decide
  have hneg_srcAt : ¬ NetworkIdentifiableAt htree.isAcyclic m P_badSrc PureNonlinear f := by
    intro h
    have h3 : (3 : Fin 4) ∈ P_badSrc.excited :=
      ((prop_trees_partial_at htree m hf).mp h).1 3 ((hsrc_iff 3).mpr (by decide))
    exact absurd h3 (by decide)
  have hneg_snkAt : ¬ NetworkIdentifiableAt htree.isAcyclic m P_badSnk PureNonlinear f := by
    intro h
    have h0 : (0 : Fin 4) ∈ P_badSnk.measured :=
      ((prop_trees_partial_at htree m hf).mp h).2.1 0 ((hsnk_iff 0).mpr rfl)
    exact absurd h0 (by decide)
  exact ⟨hpos_min, hpos_fullMeas, hpos_fullExc, hneg_srcAt, fun h ↦ hneg_srcAt (h f hf),
    hneg_snkAt, fun h ↦ hneg_snkAt (h f hf)⟩

end Witnesses

end Papers.arxiv_2409_03559
