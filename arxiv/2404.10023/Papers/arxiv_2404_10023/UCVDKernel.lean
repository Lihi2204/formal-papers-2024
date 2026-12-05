module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.GreedyP3
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Cubic `O(k^3)` Vertex Kernel for `UCVD`: Reduction Rules and Structural Bounds

This module formalizes the isomorphism invariance of `UCVD` (`arXiv:2404.10023`, §2.1), all
reduction-rule safety lemmas (`Red1`, `Red2`, `Red3`, `Red3a`, `Red4`, batch `Red6`, `Red7`,
`Red8`, `Red10`), heavy-neighbor uniqueness, true twins in `C \ N(C)`, and the clique-count and
bad-set bounds (`|C| ≤ 4k^2 + 5k + 1`, `|N(C)| ≤ 15k^2`, `max |C| ≤ 15k^2 + 5k + 1`). The
executable kernelizer, polynomial-time certificates, and Theorem `\ref{UCVD}` are in
`UCVDKernelMain.lean`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity

/-! ### Isomorphism Invariance and Basic Solution Helpers for `UCVD` -/

theorem hasUCVDSolution_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (hG : HasUCVDSolution G k) : HasUCVDSolution H k := by
  classical
  obtain ⟨X, hXcard, hXuc⟩ := hG
  refine ⟨X.image e, (Finset.card_image_le).trans hXcard, ?_⟩
  let iso : G.induce {v : V | v ∉ X} ≃g H.induce {w : W | w ∉ X.image e} :=
    { toFun := fun v => ⟨e v.1, by
        intro hmem
        obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hmem
        exact v.2 (e.injective heu ▸ hu)⟩
      invFun := fun w => ⟨e.symm w.1, by
        intro hmem
        exact w.2 (Finset.mem_image.mpr ⟨e.symm w.1, hmem, e.apply_symm_apply w.1⟩)⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1)
      map_rel_iff' := fun {a b} => e.map_rel_iff }
  have h1 : IsUniformClusterGraph (H.induce {w : W | w ∉ X.image e}) :=
    isUniformClusterGraph_of_iso iso (by convert hXuc)
  convert h1

theorem UCVD_iso_invariant (G₁ G₂ : Graph) (k : ℕ)
    (e : G₁.induced ≃g G₂.induced) :
    (G₁, k) ∈ UCVD ↔ (G₂, k) ∈ UCVD :=
  ⟨hasUCVDSolution_of_iso e, hasUCVDSolution_of_iso e.symm⟩

/-- Induced-subgraph degree of a surviving vertex `v ∉ X` equals `|(N_G(v) \ X)|`. -/
theorem degree_induce_compl_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (v : {u : V // u ∉ X}) :
    (G.induce {u : V | u ∉ X}).degree v =
      (Finset.univ.filter fun u : V => u ∉ X ∧ G.Adj v.1 u).card := by
  classical
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext u
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.subtype_apply,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨w, hw⟩, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hu, hadj⟩; exact ⟨⟨u, hu⟩, hadj, rfl⟩

/-- Deleting a forced vertex set `D` from `G` reduces `HasUCVDSolution G k` to
`HasUCVDSolution (G - D) (k - |D|)` whenever `D` lies in every solution of size `≤ k`. -/
theorem ucvd_delete_forced_set {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (D : Finset V)
    (hforced : ∀ X : Finset V, X.card ≤ k →
      IsUniformClusterGraph (G.induce {v : V | v ∉ X}) → D ⊆ X) :
    HasUCVDSolution G k ↔
      D.card ≤ k ∧ HasUCVDSolution (G.induce {v : V | v ∉ D}) (k - D.card) := by
  classical
  constructor
  · rintro ⟨X, hXcard, hXuc⟩
    have hXuc0 : IsUniformClusterGraph (G.induce {v : V | v ∉ X}) := by convert hXuc
    have hDX : D ⊆ X := hforced X hXcard hXuc0
    have hDle : D.card ≤ k := (Finset.card_le_card hDX).trans hXcard
    refine ⟨hDle, ?_⟩
    let X' : Finset {v : V // v ∉ D} := Finset.univ.filter fun v => v.1 ∈ X
    have hX'card : X'.card = (X \ D).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        simp only [X', Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_sdiff.mpr ⟨hv, v.2⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro u hu
        obtain ⟨huX, huD⟩ := Finset.mem_sdiff.mp hu
        exact ⟨⟨u, huD⟩, by simp [X', huX], rfl⟩
    have hcard_le : X'.card ≤ k - D.card := by
      rw [hX'card, Finset.card_sdiff_of_subset hDX]; omega
    let iso : G.induce {v : V | v ∉ X} ≃g (G.induce {v : V | v ∉ D}).induce {v | v ∉ X'} :=
      { toFun := fun v => ⟨⟨v.1, fun h => v.2 (hDX h)⟩, by
          intro hmem; simp only [X', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact v.2 hmem⟩
        invFun := fun w => ⟨w.1.1, by
          intro hmem; exact w.2 (by simp [X', hmem])⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have h1 : IsUniformClusterGraph ((G.induce {v : V | v ∉ D}).induce {v | v ∉ X'}) :=
      isUniformClusterGraph_of_iso iso hXuc0
    refine ⟨X', hcard_le, ?_⟩
    convert h1
  · rintro ⟨hDle, X', hX'card, hX'uc⟩
    have hX'uc0 : IsUniformClusterGraph ((G.induce {v : V | v ∉ D}).induce {v | v ∉ X'}) := by
      convert hX'uc
    let X : Finset V := D ∪ X'.map (Function.Embedding.subtype _)
    have hXcard : X.card ≤ k := by
      calc X.card ≤ D.card + (X'.map (Function.Embedding.subtype _)).card :=
        Finset.card_union_le _ _
        _ = D.card + X'.card := by rw [Finset.card_map]
        _ ≤ k := by omega
    let iso : (G.induce {v : V | v ∉ D}).induce {v | v ∉ X'} ≃g G.induce {v : V | v ∉ X} :=
      { toFun := fun w => ⟨w.1.1, by
          intro hmem
          rcases Finset.mem_union.mp hmem with hD | hM
          · exact w.1.2 hD
          · obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hM
            exact w.2 (Subtype.ext heq ▸ hu)⟩
        invFun := fun v => ⟨⟨v.1, fun h => v.2 (Finset.mem_union_left _ h)⟩, by
          intro hmem
          exact v.2 (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨v.1, _⟩, hmem, rfl⟩))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have h1 : IsUniformClusterGraph (G.induce {v : V | v ∉ X}) :=
      isUniformClusterGraph_of_iso iso hX'uc0
    refine ⟨X, hXcard, ?_⟩
    convert h1

/-- A vertex `v ∉ X` in a uniform cluster graph `G - X` of clique size `c` has degree `c - 1`,
so any clique `Q ⊆ V \ X` containing `v` has `|Q| ≤ c`, and if `C` is a clique in `G`, then
`|C \ X| ≤ c`. -/
theorem clique_sdiff_card_le_of_ucvd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X : Finset V} {c : ℕ}
    (huc : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X}) c)
    {C : Finset V} (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    (hne : (C \ X).Nonempty) :
    (C \ X).card ≤ c := by
  classical
  obtain ⟨u, hu⟩ := hne
  obtain ⟨huC, huX⟩ := Finset.mem_sdiff.mp hu
  have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp huc).2 ⟨u, huX⟩
  rw [degree_induce_compl_eq] at hdeg
  dsimp only at hdeg
  have hsub : (C \ X).erase u ⊆ Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u w := by
    intro w hw
    obtain ⟨hwne, hwCX⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwC, hwX⟩ := Finset.mem_sdiff.mp hwCX
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwX, hC u huC w hwC hwne.symm⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hu] at h1
  omega

/-- Lower bound on `c`: if `C` is a clique in `G` and `X` is a UCVD solution of size `≤ k` with
`|C| > k`, then `|C| - k ≤ c`. -/
theorem clique_size_le_of_ucvd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X : Finset V} {k c : ℕ}
    (hX : X.card ≤ k)
    (huc : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X}) c)
    {C : Finset V} (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    (hCgt : k < C.card) :
    C.card - k ≤ c := by
  have hge : C.card - k ≤ (C \ X).card := by
    have := Finset.le_card_sdiff X C
    omega
  have hne : (C \ X).Nonempty := Finset.card_pos.mp (by omega)
  exact hge.trans (clique_sdiff_card_le_of_ucvd huc hC hne)

/-! ### Modulator-Clique Decomposition (`G - S` is a Cluster Graph) -/

/-- A cluster-modulator decomposition of `G`: `S` is a CVD set of `G` and `cliques` is a family of
pairwise disjoint nonempty cliques partitioning `V \ S` with no edges between distinct cliques. -/
structure ClusterDecomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  /-- Modulator set `S` whose deletion leaves a cluster graph. -/
  S : Finset V
  /-- Family of pairwise disjoint nonempty cliques partitioning `V \ S`. -/
  cliques : Finset (Finset V)
  nonempty : ∀ C ∈ cliques, C.Nonempty
  disj_S : ∀ C ∈ cliques, Disjoint C S
  pairwise_disj : (cliques : Set (Finset V)).PairwiseDisjoint id
  cover : ∀ v : V, v ∉ S → ∃ C ∈ cliques, v ∈ C
  is_clique : ∀ C ∈ cliques, ∀ u ∈ C, ∀ w ∈ C, u ≠ w → G.Adj u w
  no_cross : ∀ C₁ ∈ cliques, ∀ C₂ ∈ cliques, C₁ ≠ C₂ → ∀ u ∈ C₁, ∀ w ∈ C₂, ¬ G.Adj u w

namespace ClusterDecomp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : ClusterDecomp G)

theorem unique_clique {C₁ C₂ : Finset V} (h1 : C₁ ∈ D.cliques) (h2 : C₂ ∈ D.cliques)
    {v : V} (hv1 : v ∈ C₁) (hv2 : v ∈ C₂) : C₁ = C₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (D.pairwise_disj h1 h2 hne) hv1 hv2

theorem not_mem_S {C : Finset V} (hC : C ∈ D.cliques) {v : V} (hv : v ∈ C) : v ∉ D.S :=
  Finset.disjoint_left.mp (D.disj_S C hC) hv

/-- Isolated cliques `C₀` (no edges to `S`). -/
@[expose] def C0 [DecidableRel G.Adj] : Finset (Finset V) :=
  D.cliques.filter fun C => ∀ u ∈ C, ∀ s ∈ D.S, ¬ G.Adj u s

/-- Non-isolated cliques `C₁` (at least one edge to `S`). -/
@[expose] def C1 [DecidableRel G.Adj] : Finset (Finset V) :=
  D.cliques.filter fun C => ∃ u ∈ C, ∃ s ∈ D.S, G.Adj u s

theorem card_cliques_eq_C0_add_C1 [DecidableRel G.Adj] :
    D.cliques.card = D.C0.card + D.C1.card := by
  classical
  have hun : D.cliques = D.C0 ∪ D.C1 := by
    ext C
    simp only [C0, C1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hC
      by_cases h : ∃ u ∈ C, ∃ s ∈ D.S, G.Adj u s
      · exact Or.inr ⟨hC, h⟩
      · push Not at h; exact Or.inl ⟨hC, h⟩
    · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
  have hdisj : Disjoint D.C0 D.C1 := by
    rw [Finset.disjoint_left]
    intro C h0 h1
    obtain ⟨_, hno⟩ := Finset.mem_filter.mp h0
    obtain ⟨_, u, hu, s, hs, hadj⟩ := Finset.mem_filter.mp h1
    exact hno u hu s hs hadj
  rw [hun, Finset.card_union_of_disjoint hdisj]

/-- Every clique `C ∈ C₀` is a full connected component of `G` (no edges leaving `C`). -/
theorem C0_isolated [DecidableRel G.Adj] {C : Finset V} (hC : C ∈ D.C0)
    {u v : V} (hu : u ∈ C) (huv : G.Adj u v) : v ∈ C := by
  obtain ⟨hCcl, hnoS⟩ := Finset.mem_filter.mp hC
  by_cases hvS : v ∈ D.S
  · exact absurd huv (hnoS u hu v hvS)
  · obtain ⟨C', hC'cl, hvC'⟩ := D.cover v hvS
    by_cases heq : C = C'
    · exact heq ▸ hvC'
    · exact absurd huv (D.no_cross C hCcl C' hC'cl heq u hu v hvC')

/-- Heavy neighbor relation (Definition in §2.1): `s ∈ S` is adjacent to at least
`max (|C| - 4k) (k + 1)` vertices in `C`. -/
@[expose] def IsHeavy (_D : ClusterDecomp G) [DecidableRel G.Adj] (k : ℕ) (s : V)
    (C : Finset V) : Prop :=
  max (C.card - 4 * k) (k + 1) ≤ (C.filter fun u => G.Adj s u).card

instance [DecidableRel G.Adj] (k : ℕ) (s : V) (C : Finset V) : Decidable (D.IsHeavy k s C) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- `S_C`: vertices of `S` whose heavy neighbor is `C`. -/
@[expose] def heavyS [DecidableRel G.Adj] (k : ℕ) (C : Finset V) : Finset V :=
  D.S.filter fun s => D.IsHeavy k s C

/-- `N(C)`: exceptional vertices in `C` (non-neighbors of `S_C` or neighbors of `S \ S_C`). -/
@[expose] def badIn [DecidableRel G.Adj] (k : ℕ) (C : Finset V) : Finset V :=
  C.filter fun u =>
    (∃ s ∈ D.heavyS k C, ¬ G.Adj s u) ∨ (∃ s ∈ D.S \ D.heavyS k C, G.Adj s u)

/-- `C \ N(C)`: clean (true-twin) vertices of `C`. -/
@[expose] def cleanIn [DecidableRel G.Adj] (k : ℕ) (C : Finset V) : Finset V :=
  C \ D.badIn k C

theorem C0_def [DecidableRel G.Adj] :
    D.C0 = D.cliques.filter (fun C => ∀ u ∈ C, ∀ s ∈ D.S, ¬ G.Adj u s) := rfl

theorem IsHeavy_def [DecidableRel G.Adj] (k : ℕ) (s : V) (C : Finset V) :
    D.IsHeavy k s C ↔ max (C.card - 4 * k) (k + 1) ≤ (C.filter fun u => G.Adj s u).card := Iff.rfl

theorem heavyS_def [DecidableRel G.Adj] (k : ℕ) (C : Finset V) :
    D.heavyS k C = D.S.filter (fun s => D.IsHeavy k s C) := rfl

theorem badIn_def [DecidableRel G.Adj] (k : ℕ) (C : Finset V) :
    D.badIn k C = C.filter (fun u =>
      (∃ s ∈ D.heavyS k C, ¬ G.Adj s u) ∨ (∃ s ∈ D.S \ D.heavyS k C, G.Adj s u)) := rfl

theorem cleanIn_def [DecidableRel G.Adj] (k : ℕ) (C : Finset V) :
    D.cleanIn k C = C \ D.badIn k C := rfl

/-! ### Reduction Rule `Red1` (Forced vertex in `S`) -/

/-- **Lemma (Safety of `Red1`)**: If `s ∈ S` either has neighbors in at least `k + 2` distinct
cliques of `C`, OR has at least `k + 1` neighbors in some `C ∈ C` and at least `k + 1` neighbors
in `⋃_{C' ≠ C} C'`, then `s` belongs to every `UCVD` solution of size `≤ k`. -/
theorem red1_forced [DecidableRel G.Adj] {k : ℕ} {s : V} (_hs : s ∈ D.S)
    (hcond :
      k + 2 ≤ (D.cliques.filter fun C => ∃ u ∈ C, G.Adj s u).card ∨
      ∃ C ∈ D.cliques,
        k + 1 ≤ (C.filter fun u => G.Adj s u).card ∧
        k + 1 ≤ (Finset.univ.filter fun u : V => u ∉ D.S ∧ u ∉ C ∧ G.Adj s u).card) :
    ∀ X : Finset V, X.card ≤ k →
      IsUniformClusterGraph (G.induce {v : V | v ∉ X}) → s ∈ X := by
  classical
  intro X hXcard ⟨c, huc⟩
  by_contra hsX
  have hcl := (isClusterGraph_iff_adj_trans).mp huc.1
  rcases hcond with hmany | ⟨C, hC, hCge, hout⟩
  · -- At least `k + 2` cliques contain a neighbor of `s`, so at least 2 distinct cliques survive
    let hit := D.cliques.filter fun C => ∃ u ∈ C, G.Adj s u
    let dead := hit.filter fun C => ∀ u ∈ C, G.Adj s u → u ∈ X
    have hdead_le : dead.card ≤ X.card := by
      -- Pick one witness neighbor in `C ∩ X` per `C ∈ dead`; they are distinct by disjointness
      have hchoose : ∀ C ∈ dead, ∃ u ∈ C, u ∈ X := by
        intro C hCd
        obtain ⟨hChit, hall⟩ := Finset.mem_filter.mp hCd
        obtain ⟨_, u, huC, hsu⟩ := Finset.mem_filter.mp hChit
        exact ⟨u, huC, hall u huC hsu⟩
      let f : Finset V → V := fun C =>
        if h : C ∈ dead then Classical.choose (hchoose C h) else s
      have hinj : Set.InjOn f dead := by
        intro C₁ h1 C₂ h2 hfeq
        have h1m : C₁ ∈ dead := h1
        have h2m : C₂ ∈ dead := h2
        simp only [f, dite_eq_left h1m, dite_eq_left h2m] at hfeq
        have h1' := Classical.choose_spec (hchoose C₁ h1m)
        have h2' := Classical.choose_spec (hchoose C₂ h2m)
        have h1cl : C₁ ∈ D.cliques := (Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1).1
        have h2cl : C₂ ∈ D.cliques := (Finset.mem_filter.mp (Finset.mem_filter.mp h2m).1).1
        exact D.unique_clique h1cl h2cl h1'.1 (hfeq ▸ h2'.1)
      have hmaps : Finset.image f dead ⊆ X := by
        intro x hx
        obtain ⟨C, hCd, rfl⟩ := Finset.mem_image.mp hx
        simp only [f, dite_eq_left hCd]
        exact (Classical.choose_spec (hchoose C hCd)).2
      calc dead.card = (dead.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ X.card := Finset.card_le_card hmaps
    have hlive : 2 ≤ (hit \ dead).card := by
      have hsub : dead ⊆ hit := Finset.filter_subset _ _
      have hmany' : k + 2 ≤ hit.card := hmany
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (hit \ dead).card)
    have h1hit := (Finset.mem_sdiff.mp hC₁).1
    have h1nd := (Finset.mem_sdiff.mp hC₁).2
    have h2hit := (Finset.mem_sdiff.mp hC₂).1
    have h2nd := (Finset.mem_sdiff.mp hC₂).2
    have h1ex : ∃ u ∈ C₁, G.Adj s u ∧ u ∉ X := by
      by_contra hall; push Not at hall
      exact h1nd (Finset.mem_filter.mpr ⟨h1hit, hall⟩)
    have h2ex : ∃ w ∈ C₂, G.Adj s w ∧ w ∉ X := by
      by_contra hall; push Not at hall
      exact h2nd (Finset.mem_filter.mpr ⟨h2hit, hall⟩)
    obtain ⟨u, huC₁, hsu, huX⟩ := h1ex
    obtain ⟨w, hwC₂, hsw, hwX⟩ := h2ex
    have huw_ne : (⟨u, huX⟩ : {v : V // v ∉ X}) ≠ ⟨w, hwX⟩ := by
      intro h; exact hne (D.unique_clique (Finset.mem_filter.mp h1hit).1
        (Finset.mem_filter.mp h2hit).1 huC₁ (Subtype.mk.inj h ▸ hwC₂))
    have hadj : G.Adj u w := hcl ⟨u, huX⟩ ⟨s, hsX⟩ ⟨w, hwX⟩ huw_ne hsu.symm hsw
    exact D.no_cross C₁ (Finset.mem_filter.mp h1hit).1 C₂ (Finset.mem_filter.mp h2hit).1 hne
      u huC₁ w hwC₂ hadj
  · -- At least `k + 1` neighbors in `C` and at least `k + 1` outside `S ∪ C`
    have h1ne : ((C.filter fun u => G.Adj s u) \ X).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.le_card_sdiff X (C.filter fun u => G.Adj s u)
      omega
    have h2ne : ((Finset.univ.filter fun u : V => u ∉ D.S ∧ u ∉ C ∧ G.Adj s u) \ X).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.le_card_sdiff X
        (Finset.univ.filter fun u : V => u ∉ D.S ∧ u ∉ C ∧ G.Adj s u)
      omega
    obtain ⟨u, hu⟩ := h1ne
    obtain ⟨w, hw⟩ := h2ne
    obtain ⟨huF, huX⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨huC, hsu⟩ := Finset.mem_filter.mp huF
    obtain ⟨hwF, hwX⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨_, hwS, hwC, hsw⟩ := Finset.mem_filter.mp hwF
    obtain ⟨C₂, hC₂, hwC₂⟩ := D.cover w hwS
    have hne : C ≠ C₂ := fun h => hwC (h ▸ hwC₂)
    have huw_ne : (⟨u, huX⟩ : {v : V // v ∉ X}) ≠ ⟨w, hwX⟩ :=
      fun h => hwC (Subtype.mk.inj h ▸ huC)
    have hadj : G.Adj u w := hcl ⟨u, huX⟩ ⟨s, hsX⟩ ⟨w, hwX⟩ huw_ne hsu.symm hsw
    exact D.no_cross C hC C₂ hC₂ hne u huC w hwC₂ hadj

/-! ### Reduction Rules `Red2` and `Red3` on Isolated Cliques `C₀` -/

/-- **Lemma (Safety of `Red2`)**: If `D.C0` has more than `k + 1` cliques of size `r`, keeping
any subset `keep ⊆ D.C0.filter (·.card = r)` of size `k + 1` and deleting the remaining `r`-cliques
of `C₀` yields an equivalent `UCVD` instance. -/
theorem red2_safe [DecidableRel G.Adj] {k r : ℕ}
    (keep : Finset (Finset V))
    (hkeep_sub : keep ⊆ D.C0.filter fun C => C.card = r)
    (hkeep_card : keep.card = k + 1) :
    let dropCliques := (D.C0.filter fun C => C.card = r) \ keep
    let dropVerts : Finset V := dropCliques.biUnion id
    HasUCVDSolution G k ↔ HasUCVDSolution (G.induce {v : V | v ∉ dropVerts}) k := by
  classical
  intro dropCliques dropVerts
  -- Helper: any clique in `C0` has `r` vertices and no edges to any outside vertex
  have hkeep_C0 : ∀ C ∈ keep, C ∈ D.C0 ∧ C.card = r := fun C hC =>
    Finset.mem_filter.mp (hkeep_sub hC)
  have hdrop_C0 : ∀ C ∈ dropCliques, C ∈ D.C0 ∧ C.card = r := fun C hC =>
    Finset.mem_filter.mp (Finset.mem_sdiff.mp hC).1
  obtain ⟨Cbase, hCbase⟩ := Finset.card_pos.mp (by omega : 0 < keep.card)
  obtain ⟨v₀, _⟩ := D.nonempty Cbase (Finset.mem_filter.mp (hkeep_C0 Cbase hCbase).1).1
  -- Key observation: for ANY solution `X` of `G` (or `G'`) of size `≤ k`, at least one clique
  -- `C ∈ keep` is disjoint from `X`, forcing the uniform clique size to be `r`!
  have hforced_r : ∀ (W : Finset V) (X : Finset V) (c : ℕ),
      (∀ C ∈ keep, Disjoint C W) →
      X.card ≤ k →
      IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ W ∪ X}) c →
      c = r := by
    intro W X c hdisjW hXcard huc
    -- Some `C ∈ keep` is disjoint from `X` since `|keep| = k + 1 > k ≥ |X|`
    have hex : ∃ C ∈ keep, Disjoint C X := by
      by_contra hall; push Not at hall
      have hchoose : ∀ C ∈ keep, ∃ u ∈ C, u ∈ X := by
        intro C hC
        have hnd := hall C hC
        rw [Finset.not_disjoint_iff] at hnd
        exact hnd
      let f : Finset V → V := fun C =>
        if h : C ∈ keep then Classical.choose (hchoose C h) else v₀
      have hinj : Set.InjOn f keep := by
        intro C₁ h1 C₂ h2 heq
        have h1m : C₁ ∈ keep := h1
        have h2m : C₂ ∈ keep := h2
        simp only [f, dite_eq_left h1m, dite_eq_left h2m] at heq
        exact D.unique_clique (Finset.mem_filter.mp (hkeep_C0 C₁ h1m).1).1
          (Finset.mem_filter.mp (hkeep_C0 C₂ h2m).1).1
          (Classical.choose_spec (hchoose C₁ h1m)).1
          (heq ▸ (Classical.choose_spec (hchoose C₂ h2m)).1)
      have hmaps : keep.image f ⊆ X := by
        intro x hx
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
        simp only [f, dite_eq_left hC]
        exact (Classical.choose_spec (hchoose C hC)).2
      have hle : keep.card ≤ X.card := by
        rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hmaps
      omega
    obtain ⟨C, hCk, hdisjX⟩ := hex
    obtain ⟨hCC0, hCcard⟩ := hkeep_C0 C hCk
    obtain ⟨u, huC⟩ := D.nonempty C (Finset.mem_filter.mp hCC0).1
    have huWX : u ∉ W ∪ X := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hW | hX
      · exact Finset.disjoint_left.mp (hdisjW C hCk) huC hW
      · exact Finset.disjoint_left.mp hdisjX huC hX
    have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp huc).2 ⟨u, huWX⟩
    rw [degree_induce_compl_eq] at hdeg
    dsimp only at hdeg
    have hnbr : (Finset.univ.filter fun w : V => w ∉ W ∪ X ∧ G.Adj u w) = C.erase u := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨_, hadj⟩
        exact ⟨G.ne_of_adj hadj.symm, D.C0_isolated hCC0 huC hadj⟩
      · rintro ⟨hwne, hwC⟩
        refine ⟨?_, D.is_clique C (Finset.mem_filter.mp hCC0).1 u huC w hwC hwne.symm⟩
        intro hmem
        rcases Finset.mem_union.mp hmem with hW | hX
        · exact Finset.disjoint_left.mp (hdisjW C hCk) hwC hW
        · exact Finset.disjoint_left.mp hdisjX hwC hX
    rw [hnbr, Finset.card_erase_of_mem huC, hCcard] at hdeg
    have hrpos : 1 ≤ r := by rw [← hCcard]; exact Finset.card_pos.mpr ⟨u, huC⟩
    omega
  have hkeep_disj_drop : ∀ C ∈ keep, Disjoint C dropVerts := by
    intro C hCk
    rw [Finset.disjoint_left]
    intro v hvC hvDrop
    obtain ⟨C', hC'd, hvC'⟩ := Finset.mem_biUnion.mp hvDrop
    have hne : C ≠ C' := fun h => (Finset.mem_sdiff.mp hC'd).2 (h ▸ hCk)
    exact hne (D.unique_clique (Finset.mem_filter.mp (hkeep_C0 C hCk).1).1
      (Finset.mem_filter.mp (hdrop_C0 C' hC'd).1).1 hvC hvC')
  constructor
  · -- Forward: restrict `X` to `V \ dropVerts`
    rintro ⟨X, hXcard, c, huc⟩
    have huc0 : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X}) c := by convert huc
    have hc : c = r := by
      have h0 : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ ∅ ∪ X}) c := by
        rw [Finset.empty_union]; exact huc0
      exact hforced_r ∅ X c (fun _ _ => Finset.disjoint_empty_right _) hXcard h0
    let X' : Finset {v : V // v ∉ dropVerts} := Finset.univ.filter fun v => v.1 ∈ X
    have hX'le : X'.card ≤ k := by
      have hsub : X'.map (Function.Embedding.subtype _) ⊆ X := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
        exact (Finset.mem_filter.mp hu).2
      calc X'.card = (X'.map (Function.Embedding.subtype _)).card := (Finset.card_map _).symm
        _ ≤ X.card := Finset.card_le_card hsub
        _ ≤ k := hXcard
    have huc' : IsUniformClusterGraphOfSize
        ((G.induce {v : V | v ∉ dropVerts}).induce {v | v ∉ X'}) c := by
      rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at huc0 ⊢
      refine ⟨?_, ?_⟩
      · rw [isClusterGraph_iff_adj_trans] at huc0 ⊢
        intro u v w huw huv hvw
        have huX : u.1.1 ∉ X := fun h => u.2 (by simp [X', h])
        have hvX : v.1.1 ∉ X := fun h => v.2 (by simp [X', h])
        have hwX : w.1.1 ∉ X := fun h => w.2 (by simp [X', h])
        exact huc0.1 ⟨u.1.1, huX⟩ ⟨v.1.1, hvX⟩ ⟨w.1.1, hwX⟩
          (fun h => huw (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))) huv hvw
      · intro u
        have huX : u.1.1 ∉ X := fun h => u.2 (by simp [X', h])
        have hdeg := huc0.2 ⟨u.1.1, huX⟩
        rw [degree_induce_compl_eq] at hdeg
        dsimp only at hdeg
        have hdeg_eq : ((G.induce {v : V | v ∉ dropVerts}).induce {v | v ∉ X'}).degree u =
            (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u.1.1 w).card := by
          rw [SimpleGraph.degree]
          refine Finset.card_bij (fun w _ => w.1.1) ?_ ?_ ?_
          · intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            have hwX : w.1.1 ∉ X := fun h => w.2 (by simp [X', h])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwX, hw⟩
          · intro a _ b _ hab; exact Subtype.ext (Subtype.ext hab)
          · intro w hw
            obtain ⟨_, hwX, hadj⟩ := Finset.mem_filter.mp hw
            have hwD : w ∉ dropVerts := by
              intro hmem
              obtain ⟨C, hCd, hwC⟩ := Finset.mem_biUnion.mp hmem
              have huC : u.1.1 ∈ C := D.C0_isolated (hdrop_C0 C hCd).1 hwC hadj.symm
              exact u.1.2 (Finset.mem_biUnion.mpr ⟨C, hCd, huC⟩)
            refine ⟨⟨⟨w, hwD⟩, by simp [X', hwX]⟩, ?_, rfl⟩
            rw [SimpleGraph.mem_neighborFinset]
            exact hadj
        rw [hdeg_eq]; exact hdeg
    refine ⟨X', hX'le, c, ?_⟩
    convert huc'
  · -- Backward: lift `X'` to `X = X'.map subtype`, every dropped clique is an untouched isolated
    -- `r`-clique!
    rintro ⟨X', hX'card, c, huc'⟩
    have huc'0 : IsUniformClusterGraphOfSize
        ((G.induce {v : V | v ∉ dropVerts}).induce {v | v ∉ X'}) c := by convert huc'
    let X : Finset V := X'.map (Function.Embedding.subtype _)
    have hXcard : X.card ≤ k := by rw [Finset.card_map]; exact hX'card
    have hXdisj : Disjoint X dropVerts := by
      rw [Finset.disjoint_left]
      intro v hvX
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hvX
      exact u.2
    let iso : (G.induce {v : V | v ∉ dropVerts}).induce {v | v ∉ X'} ≃g
        G.induce {v : V | v ∉ dropVerts ∪ X} :=
      { toFun := fun w => ⟨w.1.1, by
          intro hmem
          rcases Finset.mem_union.mp hmem with hD | hX
          · exact w.1.2 hD
          · obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hX
            exact w.2 (Subtype.ext heq ▸ hz)⟩
        invFun := fun v => ⟨⟨v.1, fun h => v.2 (Finset.mem_union_left _ h)⟩, by
          intro hmem
          exact v.2 (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨v.1, _⟩, hmem, rfl⟩))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have huc_wx : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ dropVerts ∪ X}) c :=
      isUniformClusterGraphOfSize_of_iso iso huc'0
    have hc : c = r := hforced_r dropVerts X c hkeep_disj_drop hXcard huc_wx
    have huc_res : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X}) c := by
      rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at huc_wx ⊢
      refine ⟨?_, ?_⟩
      · rw [isClusterGraph_iff_adj_trans] at huc_wx ⊢
        intro u v w huw huv hvw
        by_cases huD : u.1 ∈ dropVerts
        · obtain ⟨C, hCd, huC⟩ := Finset.mem_biUnion.mp huD
          have hvC : v.1 ∈ C := D.C0_isolated (hdrop_C0 C hCd).1 huC huv
          have hwC : w.1 ∈ C := D.C0_isolated (hdrop_C0 C hCd).1 hvC hvw
          exact D.is_clique C (Finset.mem_filter.mp (hdrop_C0 C hCd).1).1 u.1 huC w.1 hwC
            (fun h => huw (Subtype.ext h))
        · have hvD : v.1 ∉ dropVerts := by
            intro hmem; obtain ⟨C, hCd, hvC⟩ := Finset.mem_biUnion.mp hmem
            exact huD (Finset.mem_biUnion.mpr
              ⟨C, hCd, D.C0_isolated (hdrop_C0 C hCd).1 hvC huv.symm⟩)
          have hwD : w.1 ∉ dropVerts := by
            intro hmem; obtain ⟨C, hCd, hwC⟩ := Finset.mem_biUnion.mp hmem
            exact hvD (Finset.mem_biUnion.mpr
              ⟨C, hCd, D.C0_isolated (hdrop_C0 C hCd).1 hwC hvw.symm⟩)
          have huX : u.1 ∉ X := u.2
          have hvX : v.1 ∉ X := v.2
          have hwX : w.1 ∉ X := w.2
          have huWX : u.1 ∉ dropVerts ∪ X := by simp [huD, huX]
          have hvWX : v.1 ∉ dropVerts ∪ X := by simp [hvD, hvX]
          have hwWX : w.1 ∉ dropVerts ∪ X := by simp [hwD, hwX]
          exact huc_wx.1 ⟨u.1, huWX⟩ ⟨v.1, hvWX⟩ ⟨w.1, hwWX⟩
            (fun h => huw (Subtype.ext (Subtype.mk.inj h))) huv hvw
      · intro u
        rw [degree_induce_compl_eq]
        by_cases huD : u.1 ∈ dropVerts
        · obtain ⟨C, hCd, huC⟩ := Finset.mem_biUnion.mp huD
          have hnbr : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u.1 w) = C.erase u.1 := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨_, hadj⟩; exact ⟨G.ne_of_adj hadj.symm,
              D.C0_isolated (hdrop_C0 C hCd).1 huC hadj⟩
            · rintro ⟨hwne, hwC⟩
              refine ⟨fun hwX => Finset.disjoint_left.mp hXdisj hwX
                (Finset.mem_biUnion.mpr ⟨C, hCd, hwC⟩),
                D.is_clique C (Finset.mem_filter.mp (hdrop_C0 C hCd).1).1 u.1 huC w hwC hwne.symm⟩
          dsimp only [id] at huC
          rw [hnbr, Finset.card_erase_of_mem huC, (hdrop_C0 C hCd).2, hc]
          have hrpos : 1 ≤ r := by
            rw [← (hdrop_C0 C hCd).2]; exact Finset.card_pos.mpr ⟨u.1, huC⟩
          omega
        · have huX : u.1 ∉ X := u.2
          have huWX : u.1 ∉ dropVerts ∪ X := by simp [huD, huX]
          have hdeg := huc_wx.2 ⟨u.1, huWX⟩
          rw [degree_induce_compl_eq] at hdeg
          dsimp only at hdeg
          have hfeq : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u.1 w) =
              (Finset.univ.filter fun w : V => w ∉ dropVerts ∪ X ∧ G.Adj u.1 w) := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or]
            refine ⟨fun ⟨hwX, hadj⟩ => ⟨⟨?_, hwX⟩, hadj⟩, fun ⟨⟨_, hwX⟩, hadj⟩ => ⟨hwX, hadj⟩⟩
            intro hwD
            obtain ⟨C, hCd, hwC⟩ := Finset.mem_biUnion.mp hwD
            exact huD (Finset.mem_biUnion.mpr ⟨C, hCd,
              D.C0_isolated (hdrop_C0 C hCd).1 hwC hadj.symm⟩)
          rw [hfeq]; exact hdeg
    refine ⟨X, hXcard, c, ?_⟩
    convert huc_res

/-- **Safety of `Red3`**: If `D.C0` contains cliques of more than `k + 1` distinct sizes, then
`(G, k)` is a no-instance of `UCVD`. -/
theorem red3_no [DecidableRel G.Adj] {k : ℕ}
    (hgt : k + 1 < (D.C0.image Finset.card).card) :
    ¬ HasUCVDSolution G k := by
  classical
  rintro ⟨X, hXcard, c, huc⟩
  have huc0 : IsUniformClusterGraphOfSize (G.induce {v : V | v ∉ X}) c := by convert huc
  obtain ⟨rbase, hrbase⟩ := Finset.card_pos.mp (by omega : 0 < (D.C0.image Finset.card).card)
  obtain ⟨Cbase, hCbase, _⟩ := Finset.mem_image.mp hrbase
  obtain ⟨v₀, _⟩ := D.nonempty Cbase (Finset.mem_filter.mp hCbase).1
  -- For every size `r ∈ D.C0.image Finset.card` with `r ≠ c`, pick a clique `C_r ∈ D.C0` of size
  -- `r`; `C_r` must intersect `X` (otherwise a surviving vertex in `C_r` has degree `r - 1 ≠ c -
  -- 1`).
  have hhit : ∀ r ∈ (D.C0.image Finset.card).erase c,
      ∃ C ∈ D.C0, C.card = r ∧ ∃ u ∈ C, u ∈ X := by
    intro r hr
    obtain ⟨hrc, hrim⟩ := Finset.mem_erase.mp hr
    obtain ⟨C, hCC0, hCcard⟩ := Finset.mem_image.mp hrim
    refine ⟨C, hCC0, hCcard, ?_⟩
    by_contra hno; push Not at hno
    obtain ⟨u, huC⟩ := D.nonempty C (Finset.mem_filter.mp hCC0).1
    have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp huc0).2 ⟨u, hno u huC⟩
    rw [degree_induce_compl_eq] at hdeg
    dsimp only at hdeg
    have hnbr : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj u w) = C.erase u := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨_, hadj⟩; exact ⟨G.ne_of_adj hadj.symm, D.C0_isolated hCC0 huC hadj⟩
      · rintro ⟨hwne, hwC⟩
        exact ⟨hno w hwC, D.is_clique C (Finset.mem_filter.mp hCC0).1 u huC w hwC hwne.symm⟩
    rw [hnbr, Finset.card_erase_of_mem huC, hCcard] at hdeg
    have hrpos : 1 ≤ r := by rw [← hCcard]; exact Finset.card_pos.mpr ⟨u, huC⟩
    omega
  let R := (D.C0.image Finset.card).erase c
  let f : ℕ → V := fun r =>
    if h : r ∈ R then Classical.choose (Classical.choose_spec (hhit r h)).2.2 else v₀
  have hinj : Set.InjOn f R := by
    intro r₁ h1 r₂ h2 heq
    have h1m : r₁ ∈ R := h1
    have h2m : r₂ ∈ R := h2
    simp only [f, dite_eq_left h1m, dite_eq_left h2m] at heq
    set C₁ := Classical.choose (hhit r₁ h1m)
    set C₂ := Classical.choose (hhit r₂ h2m)
    have hC₁ := Classical.choose_spec (hhit r₁ h1m)
    have hC₂ := Classical.choose_spec (hhit r₂ h2m)
    have hu₁ := Classical.choose_spec hC₁.2.2
    have hu₂ := Classical.choose_spec hC₂.2.2
    have hCeq : C₁ = C₂ := D.unique_clique (Finset.mem_filter.mp hC₁.1).1
      (Finset.mem_filter.mp hC₂.1).1 hu₁.1 (heq ▸ hu₂.1)
    have hc1 : C₁.card = r₁ := hC₁.2.1
    have hc2 : C₂.card = r₂ := hC₂.2.1
    rw [← hc1, hCeq, hc2]
  have hmaps : R.image f ⊆ X := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    simp only [f, dite_eq_left hr]
    exact (Classical.choose_spec (Classical.choose_spec (hhit r hr)).2.2).2
  have hRle : R.card ≤ X.card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hmaps
  have hRge : (D.C0.image Finset.card).card - 1 ≤ R.card := Finset.pred_card_le_card_erase
  omega

/-- **Lemma (Clique count bound after `Red1`, `Red2`, `Red3`)**:
If `|S| ≤ 3k`, every `s ∈ S` has neighbors in at most `k + 1` cliques, `C₀` has at most `k + 1`
distinct sizes and at most `k + 1` cliques of each size, then `|C| ≤ 4k^2 + 5k + 1`. -/
theorem cliques_card_le [DecidableRel G.Adj] {k : ℕ}
    (hS : D.S.card ≤ 3 * k)
    (hRed1 : ∀ s ∈ D.S, (D.cliques.filter fun C => ∃ u ∈ C, G.Adj s u).card ≤ k + 1)
    (hRed2 : ∀ r : ℕ, (D.C0.filter fun C => C.card = r).card ≤ k + 1)
    (hRed3 : (D.C0.image Finset.card).card ≤ k + 1) :
    D.cliques.card ≤ 4 * k ^ 2 + 5 * k + 1 := by
  classical
  have hC0 : D.C0.card ≤ (k + 1) * (k + 1) := by
    have hpart : D.C0.card =
        ∑ r ∈ D.C0.image Finset.card, (D.C0.filter fun C => C.card = r).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext C; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hC => ⟨C.card, ⟨C, hC, rfl⟩, hC, rfl⟩, fun ⟨_, _, hC, _⟩ => hC⟩
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro C h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc ∑ r ∈ D.C0.image Finset.card, (D.C0.filter fun C => C.card = r).card
        ≤ ∑ _r ∈ D.C0.image Finset.card, (k + 1) := Finset.sum_le_sum fun r _ => hRed2 r
      _ = (D.C0.image Finset.card).card * (k + 1) := by simp
      _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right _ hRed3
  have hC1 : D.C1.card ≤ 3 * k * (k + 1) := by
    have hsub : D.C1 ⊆ D.S.biUnion (fun s => D.cliques.filter fun C => ∃ u ∈ C, G.Adj s u) := by
      intro C hC
      obtain ⟨hCcl, u, hu, s, hs, hadj⟩ := Finset.mem_filter.mp hC
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hCcl, u, hu, hadj.symm⟩⟩
    calc D.C1.card
        ≤ (D.S.biUnion fun s => D.cliques.filter fun C => ∃ u ∈ C, G.Adj s u).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ s ∈ D.S, (D.cliques.filter fun C => ∃ u ∈ C, G.Adj s u).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ D.S, (k + 1) := Finset.sum_le_sum fun s hs => hRed1 s hs
      _ = D.S.card * (k + 1) := by simp
      _ ≤ 3 * k * (k + 1) := Nat.mul_le_mul_right _ hS
  rw [D.card_cliques_eq_C0_add_C1]
  nlinarith

/-! ### Case 2 (`ω(C) ≥ 8k`): `Red3a`, `Red4`, Heavy-Neighbor Uniqueness, True Twins, `Red6` -/

/-- **Lemma (Safety of `Red3a`)**: If `|S| ≤ 3k` and `C₁, C₂ ∈ C` satisfy `|C₁| > |C₂| + 4k`, then
every vertex of `C₂` must belong to every `UCVD` solution of size `≤ k`. -/
theorem red3a_forced {k : ℕ} (hS : D.S.card ≤ 3 * k)
    {C₁ C₂ : Finset V} (h1 : C₁ ∈ D.cliques) (h2 : C₂ ∈ D.cliques)
    (hgap : C₂.card + 4 * k < C₁.card) :
    ∀ X : Finset V, X.card ≤ k →
      IsUniformClusterGraph (G.induce {v : V | v ∉ X}) → C₂ ⊆ X := by
  classical
  intro X hXcard ⟨c, huc⟩ v hvC₂
  by_contra hvX
  -- Lower bound on `c` from `C₁`
  have hc_ge : C₁.card - k ≤ c :=
    clique_size_le_of_ucvd hXcard huc (D.is_clique C₁ h1) (by omega)
  -- Upper bound on `c` from `deg_{G - X}(v) + 1 = c`
  have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp huc).2 ⟨v, hvX⟩
  rw [degree_induce_compl_eq] at hdeg
  dsimp only at hdeg
  have hnbr_sub : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj v w) ⊆ C₂.erase v ∪ D.S := by
    intro w hw
    obtain ⟨_, _, hadj⟩ := Finset.mem_filter.mp hw
    by_cases hwS : w ∈ D.S
    · exact Finset.mem_union_right _ hwS
    · obtain ⟨C', hC', hwC'⟩ := D.cover w hwS
      have hC'eq : C' = C₂ := by
        by_contra hne
        exact D.no_cross C₂ h2 C' hC' (Ne.symm hne) v hvC₂ w hwC' hadj
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨G.ne_of_adj hadj.symm, hC'eq ▸ hwC'⟩)
  have hcard_le : (Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj v w).card ≤
      (C₂.card - 1) + D.S.card := by
    calc _ ≤ (C₂.erase v ∪ D.S).card := Finset.card_le_card hnbr_sub
      _ ≤ (C₂.erase v).card + D.S.card := Finset.card_union_le _ _
      _ = (C₂.card - 1) + D.S.card := by rw [Finset.card_erase_of_mem hvC₂]
  have hC₂pos : 1 ≤ C₂.card := Finset.card_pos.mpr ⟨v, hvC₂⟩
  omega

/-- **Lemma (Safety of `Red4`)**: In Case 2 (`∃ C₀ ∈ C, 8k ≤ |C₀|`), if `|S| ≤ 3k` and `s ∈ S` has
no heavy neighbor in `C`, then `s` must belong to every `UCVD` solution of size `≤ k`. -/
theorem red4_forced [DecidableRel G.Adj] {k : ℕ} (hS : D.S.card ≤ 3 * k)
    {C₀ : Finset V} (hC₀ : C₀ ∈ D.cliques) (hC₀ge : 8 * k ≤ C₀.card)
    {s : V} (hs : s ∈ D.S) (hnoheavy : ∀ C ∈ D.cliques, ¬ D.IsHeavy k s C) :
    ∀ X : Finset V, X.card ≤ k →
      IsUniformClusterGraph (G.induce {v : V | v ∉ X}) → s ∈ X := by
  classical
  intro X hXcard ⟨c, huc⟩
  by_contra hsX
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    simp only [Nat.mul_zero, Nat.le_zero, Finset.card_eq_zero] at hS
    rw [hS] at hs
    exact Finset.notMem_empty s hs
  have hc_ge_7k : 7 * k ≤ c := by
    have := clique_size_le_of_ucvd hXcard huc (D.is_clique C₀ hC₀) (by omega)
    omega
  have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp huc).2 ⟨s, hsX⟩
  rw [degree_induce_compl_eq] at hdeg
  dsimp only at hdeg
  have hcl := (isClusterGraph_iff_adj_trans).mp huc.1
  let Ns := Finset.univ.filter fun w : V => w ∉ X ∧ G.Adj s w
  have hdegNs : Ns.card + 1 = c := hdeg
  -- If `s` has no surviving neighbor outside `S`, then `deg_{G - X}(s) ≤ |S| - 1 < 7k - 1`
  by_cases hex : ∃ w ∈ Ns, w ∉ D.S
  · obtain ⟨w₀, hw₀Ns, hw₀S⟩ := hex
    obtain ⟨C, hC, hw₀C⟩ := D.cover w₀ hw₀S
    -- Every surviving neighbor of `s` outside `S` must lie in `C` (otherwise `P_3` through `s`!)
    have hsub : Ns ⊆ (C.filter fun u => G.Adj s u) ∪ D.S.erase s := by
      intro w hw
      obtain ⟨_, hwX, hsw⟩ := Finset.mem_filter.mp hw
      by_cases hwS : w ∈ D.S
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨G.ne_of_adj hsw.symm, hwS⟩)
      · obtain ⟨C', hC', hwC'⟩ := D.cover w hwS
        have hC'eq : C' = C := by
          by_contra hne
          obtain ⟨_, hw₀X, hsw₀⟩ := Finset.mem_filter.mp hw₀Ns
          have hwne : (⟨w₀, hw₀X⟩ : {v : V // v ∉ X}) ≠ ⟨w, hwX⟩ :=
            fun h => hne (D.unique_clique hC' hC hwC' (Subtype.mk.inj h ▸ hw₀C))
          have hadj : G.Adj w₀ w := hcl ⟨w₀, hw₀X⟩ ⟨s, hsX⟩ ⟨w, hwX⟩ hwne hsw₀.symm hsw
          exact D.no_cross C hC C' hC' (Ne.symm hne) w₀ hw₀C w hwC' hadj
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC'eq ▸ hwC', hsw⟩)
    have hns_le : Ns.card ≤ (C.filter fun u => G.Adj s u).card + (D.S.card - 1) := by
      calc Ns.card ≤ ((C.filter fun u => G.Adj s u) ∪ D.S.erase s).card := Finset.card_le_card hsub
        _ ≤ (C.filter fun u => G.Adj s u).card + (D.S.erase s).card := Finset.card_union_le _ _
        _ = (C.filter fun u => G.Adj s u).card + (D.S.card - 1) := by
          rw [Finset.card_erase_of_mem hs]
    have hnh : (C.filter fun u => G.Adj s u).card < max (C.card - 4 * k) (k + 1) :=
      Nat.lt_of_not_le (hnoheavy C hC)
    by_cases hmax : C.card - 4 * k ≤ k + 1
    · rw [max_eq_right hmax] at hnh
      have hSpos : 1 ≤ D.S.card := Finset.card_pos.mpr ⟨s, hs⟩
      omega
    · rw [max_eq_left (le_of_not_ge hmax)] at hnh
      have hc_ge_C : C.card - k ≤ c :=
        clique_size_le_of_ucvd hXcard huc (D.is_clique C hC) (by omega)
      have hSpos : 1 ≤ D.S.card := Finset.card_pos.mpr ⟨s, hs⟩
      omega
  · push Not at hex
    have hsub : Ns ⊆ D.S.erase s := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨G.ne_of_adj (Finset.mem_filter.mp hw).2.2.symm, hex w hw⟩
    have hle : Ns.card ≤ D.S.card - 1 := by
      calc Ns.card ≤ (D.S.erase s).card := Finset.card_le_card hsub
        _ = D.S.card - 1 := Finset.card_erase_of_mem hs
    have hSpos : 1 ≤ D.S.card := Finset.card_pos.mpr ⟨s, hs⟩
    omega

/-- **Lemma (Unique Heavy Neighbor)**: After `Red1` and `Red4`, every `s ∈ S` has a unique heavy
neighbor `C ∈ C`. -/
theorem existsUnique_heavy [DecidableRel G.Adj] {k : ℕ}
    (hRed1 : ∀ s ∈ D.S, ∀ C ∈ D.cliques,
      k + 1 ≤ (C.filter fun u => G.Adj s u).card →
      (Finset.univ.filter fun u : V => u ∉ D.S ∧ u ∉ C ∧ G.Adj s u).card ≤ k)
    (hRed4 : ∀ s ∈ D.S, ∃ C ∈ D.cliques, D.IsHeavy k s C)
    {s : V} (hs : s ∈ D.S) :
    ∃! C, C ∈ D.cliques ∧ D.IsHeavy k s C := by
  obtain ⟨C, hC, hH⟩ := hRed4 s hs
  refine ⟨C, ⟨hC, hH⟩, ?_⟩
  rintro C' ⟨hC', hH'⟩
  by_contra hne
  have hge1 : k + 1 ≤ (C.filter fun u => G.Adj s u).card := (le_max_right _ _).trans hH
  have hge2 : k + 1 ≤ (C'.filter fun u => G.Adj s u).card := (le_max_right _ _).trans hH'
  have hout := hRed1 s hs C hC hge1
  have hsub : (C'.filter fun u => G.Adj s u) ⊆
      Finset.univ.filter fun u : V => u ∉ D.S ∧ u ∉ C ∧ G.Adj s u := by
    intro u hu
    obtain ⟨huC', hsu⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.not_mem_S hC' huC',
      fun huC => hne (D.unique_clique hC' hC huC' huC), hsu⟩
  have hle := (Finset.card_le_card hsub).trans hout
  omega

/-- **Lemma (True Twins in `C \ N(C)`)**: For every `C ∈ C` and `x ∈ C \ N(C)`, the closed
neighborhood of `x` in `G` is exactly `C ∪ S_C`. Hence any two vertices in `C \ N(C)` are true
twins. -/
theorem adj_cleanIn_iff [DecidableRel G.Adj] {k : ℕ} {C : Finset V} (hC : C ∈ D.cliques)
    {x : V} (hx : x ∈ D.cleanIn k C) {w : V} :
    G.Adj x w ↔ (w ∈ C ∧ w ≠ x) ∨ w ∈ D.heavyS k C := by
  obtain ⟨hxC, hxnb⟩ := Finset.mem_sdiff.mp hx
  have hnb : ¬ ((∃ s ∈ D.heavyS k C, ¬ G.Adj s x) ∨ (∃ s ∈ D.S \ D.heavyS k C, G.Adj s x)) := by
    intro h; exact hxnb (Finset.mem_filter.mpr ⟨hxC, h⟩)
  push Not at hnb
  constructor
  · intro hadj
    by_cases hwS : w ∈ D.S
    · by_cases hwH : w ∈ D.heavyS k C
      · exact Or.inr hwH
      · exact absurd hadj.symm (hnb.2 w (Finset.mem_sdiff.mpr ⟨hwS, hwH⟩))
    · obtain ⟨C', hC', hwC'⟩ := D.cover w hwS
      have hC'eq : C' = C := by
        by_contra hne
        exact D.no_cross C hC C' hC' (Ne.symm hne) x hxC w hwC' hadj
      exact Or.inl ⟨hC'eq ▸ hwC', G.ne_of_adj hadj.symm⟩
  · rintro (⟨hwC, hne⟩ | hwH)
    · exact D.is_clique C hC x hxC w hwC hne.symm
    · exact (hnb.1 w hwH).symm

/-- **Claim (`|N(C)| ≤ 15k^2`)**: After `Red1` and `Red4`, if `|S| ≤ 3k`, then
`∑_{C ∈ C} |N(C)| ≤ 15k^2`. -/
theorem sum_badIn_card_le [DecidableRel G.Adj] {k : ℕ}
    (hS : D.S.card ≤ 3 * k)
    (hRed1 : ∀ s ∈ D.S, ∀ C ∈ D.cliques,
      k + 1 ≤ (C.filter fun u => G.Adj s u).card →
      (Finset.univ.filter fun u : V => u ∉ D.S ∧ u ∉ C ∧ G.Adj s u).card ≤ k)
    (hRed4 : ∀ s ∈ D.S, ∃ C ∈ D.cliques, D.IsHeavy k s C) :
    ∑ C ∈ D.cliques, (D.badIn k C).card ≤ 15 * k ^ 2 := by
  classical
  -- Every bad vertex `u ∈ N(C)` is charged to some `s ∈ S`: either `s ∈ S_C ∧ ¬ G.Adj s u`
  -- (at most `4k` per `s`, using the unique heavy neighbor `C_s`), or `s ∈ S \ S_C ∧ G.Adj s u`
  -- (at most `k` per `s` across ALL `C ≠ C_s` by `Red1`).
  let heavyOf : V → Finset V := fun s =>
    if h : s ∈ D.S then Classical.choose (hRed4 s h) else ∅
  have hheavy_spec : ∀ s (hs : s ∈ D.S),
      heavyOf s ∈ D.cliques ∧ D.IsHeavy k s (heavyOf s) := by
    intro s hs; simp only [heavyOf, dite_eq_left hs]; exact Classical.choose_spec (hRed4 s hs)
  have hheavy_eq : ∀ s (hs : s ∈ D.S) C (hC : C ∈ D.cliques),
      D.IsHeavy k s C → C = heavyOf s := by
    intro s hs C hC hH
    obtain ⟨C₀, ⟨_, _⟩, huniq⟩ := D.existsUnique_heavy hRed1 hRed4 hs
    exact (huniq C ⟨hC, hH⟩).trans (huniq (heavyOf s) (hheavy_spec s hs)).symm
  let badAll : Finset V := D.cliques.biUnion (D.badIn k)
  have hsum_eq : ∑ C ∈ D.cliques, (D.badIn k C).card = badAll.card := by
    rw [Finset.card_biUnion]
    intro C₁ h1 C₂ h2 hne
    change Disjoint (D.badIn k C₁) (D.badIn k C₂)
    unfold badIn
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (D.pairwise_disj h1 h2 hne)
  rw [hsum_eq]
  let charge : V → Finset V := fun s =>
    ((heavyOf s).filter fun u => ¬ G.Adj s u) ∪
      (Finset.univ.filter fun u : V => u ∉ D.S ∧ u ∉ heavyOf s ∧ G.Adj s u)
  have hsub : badAll ⊆ D.S.biUnion charge := by
    intro u hu
    obtain ⟨C, hC, huBad⟩ := Finset.mem_biUnion.mp hu
    unfold badIn at huBad
    obtain ⟨huC, hdisj⟩ := Finset.mem_filter.mp huBad
    rcases hdisj with ⟨s, hsH, hnadj⟩ | ⟨s, hsNH, hadj⟩
    · obtain ⟨hsS, hH⟩ := Finset.mem_filter.mp hsH
      have hCeq : C = heavyOf s := hheavy_eq s hsS C hC hH
      exact Finset.mem_biUnion.mpr ⟨s, hsS,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hCeq ▸ huC, hnadj⟩)⟩
    · obtain ⟨hsS, hsNH'⟩ := Finset.mem_sdiff.mp hsNH
      have hne : C ≠ heavyOf s := by
        intro hCeq
        exact hsNH' (Finset.mem_filter.mpr ⟨hsS, hCeq ▸ (hheavy_spec s hsS).2⟩)
      have huNH : u ∉ heavyOf s := fun h => hne (D.unique_clique hC (hheavy_spec s hsS).1 huC h)
      exact Finset.mem_biUnion.mpr ⟨s, hsS,
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.not_mem_S hC huC,
          huNH, hadj⟩)⟩
  have hcharge_le : ∀ s ∈ D.S, (charge s).card ≤ 5 * k := by
    intro s hs
    have hspec := hheavy_spec s hs
    have hnon : ((heavyOf s).filter fun u => ¬ G.Adj s u).card ≤ 4 * k := by
      have htot := Finset.card_filter_add_card_filter_not (s := heavyOf s) (p := fun u => G.Adj s u)
      have h1 : (heavyOf s).card - 4 * k ≤ ((heavyOf s).filter fun u => G.Adj s u).card :=
        (le_max_left _ _).trans hspec.2
      omega
    have hout : (Finset.univ.filter fun u : V => u ∉ D.S ∧ u ∉ heavyOf s ∧ G.Adj s u).card ≤ k :=
      hRed1 s hs (heavyOf s) hspec.1 ((le_max_right _ _).trans hspec.2)
    calc (charge s).card
        ≤ ((heavyOf s).filter fun u => ¬ G.Adj s u).card +
            (Finset.univ.filter fun u : V => u ∉ D.S ∧ u ∉ heavyOf s ∧ G.Adj s u).card :=
          Finset.card_union_le _ _
      _ ≤ 4 * k + k := Nat.add_le_add hnon hout
      _ = 5 * k := by ring
  calc badAll.card ≤ (D.S.biUnion charge).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ D.S, (charge s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ D.S, 5 * k := Finset.sum_le_sum hcharge_le
    _ = D.S.card * (5 * k) := by simp
    _ ≤ 3 * k * (5 * k) := Nat.mul_le_mul_right _ hS
    _ = 15 * k ^ 2 := by ring

end ClusterDecomp

end Papers.arxiv_2404_10023
