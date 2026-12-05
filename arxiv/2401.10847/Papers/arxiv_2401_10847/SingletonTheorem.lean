module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10847.QuasiFinitePart1
public import Papers.arxiv_2401_10847.SingletonLemma

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Saturation Asymptotics for Singleton Families

This module proves the asymptotic dichotomy and minimum-tree characterization for single-graph
saturation numbers `graphSat n F` under standard Lean axioms, together with its sparse-regime
consequences for `SimpleGraph.TuzaSaturationConjecture`, concrete realization of
`(1 - 1/r) n + O(1)` saturation for every `r ≥ 1`, and finite connected-component decidability of
the `(1 - 1/r) n + O(1)` property.

## Main declarations

- `Papers.arxiv_2401_10847.isGraphSaturatedBlueprint_iff_isFamilySaturatedBlueprint_singleton`,
  `Papers.arxiv_2401_10847.mem_blueprintResidues_singleton_iff`: equivalence between single-graph
  blueprints `IsGraphSaturatedBlueprint F H T` and singleton-family blueprints
  `IsFamilySaturatedBlueprint {⟨m, F⟩} H T`.
- `Papers.arxiv_2401_10847.treeExtCreatesNewComponent_of_isGraphSaturatedBlueprint`: necessity of
  `TreeExtCreatesNewComponent F T` for any `F`-saturated blueprint `(H, T)`.
- `Papers.arxiv_2401_10847.blueprintResidues_singleton_eq_univ_iff`,
  `Papers.arxiv_2401_10847.blueprintResidues_singleton_eq_empty_iff`,
  `Papers.arxiv_2401_10847.blueprintResidues_singleton_eq_empty_or_univ`: for singleton families,
  each residue set `blueprintResidues {⟨m, F⟩} r` is either `∅` or `Set.univ`, determined by the
  existence of an `r`-vertex tree satisfying `TreeExtCreatesNewComponent F T`.
- `Papers.arxiv_2401_10847.singleton_family_saturation_dichotomy`: for every finite graph
  `F ≠ ⊥`, either `graphSat n F = ((r - 1) n + k_C) / r` for each residue class `C : ZMod r` and
  all sufficiently large `n ∈ C` (which occurs with parameter `r ≥ 1` if and only if `r` is the
  minimum order of a tree satisfying `TreeExtCreatesNewComponent F T`) or
  `graphSat n F ≥ n + o(n)`.
- `Papers.arxiv_2401_10847.exists_residue_linear_graphSat_iff_min_tree`,
  `Papers.arxiv_2401_10847.isBigO_graphSat_sub_one_sub_inv_mul_iff_min_tree`,
  `Papers.arxiv_2401_10847.isLittleO_graphSat_sub_one_sub_inv_mul_iff_min_tree`,
  `Papers.arxiv_2401_10847.tendsto_graphSat_div_eq_one_sub_inv_iff_min_tree`,
  `Papers.arxiv_2401_10847.exists_residue_linear_graphSat_iff_exists_tree`: equivalences between
  the minimum-tree condition and exact modular, `O(1)`, `o(n)`, and `Tendsto` asymptotics.
- `Papers.arxiv_2401_10847.exists_tendsto_graphSat_div_of_not_dense`,
  `Papers.arxiv_2401_10847.exists_limit_graphSat_div_of_upper_sublinear`,
  `Papers.arxiv_2401_10847.tuzaSaturationConjecture_iff_of_dense`: sparse-regime verification of
  `SimpleGraph.TuzaSaturationConjecture`.
- `Papers.arxiv_2401_10847.exists_graph_graphSat_eq_one_sub_inv_mul_add_bigO`: for every
  `r ≥ 1`, construction of a graph `F ≠ ⊥` with `graphSat n F = (1 - 1/r) n + O(1)`.
- `Papers.arxiv_2401_10847.exists_finite_component_collection_determining_singleton_asymptotics`:
  for every `r ≥ 1`, existence of a finite family of connected graphs on at most `2 * r` vertices
  whose occurrence as connected components of `F` determines whether
  `graphSat n F = (1 - 1/r) n + O(1)`.

## Source correspondence

- `main.tex` (`arXiv:2401.10847`):
  - Sparse-regime consequence for Tuza's conjecture (line 226):
    `exists_tendsto_graphSat_div_of_not_dense`,
    `exists_limit_graphSat_div_of_upper_sublinear`,
    `tuzaSaturationConjecture_iff_of_dense`.
  - Theorem 3 (`\label{sinfam}`, lines 228–240 and 1392–1417):
    `singleton_family_saturation_dichotomy`,
    `exists_residue_linear_graphSat_iff_min_tree`,
    `isBigO_graphSat_sub_one_sub_inv_mul_iff_min_tree`,
    `isLittleO_graphSat_sub_one_sub_inv_mul_iff_min_tree`,
    `tendsto_graphSat_div_eq_one_sub_inv_iff_min_tree`,
    `exists_residue_linear_graphSat_iff_exists_tree`.
  - Remark on existence of `F` with `sat(n, F) = (1 - 1/r) n + O(1)` (lines 244–246):
    `exists_graph_graphSat_eq_one_sub_inv_mul_add_bigO`.
  - Remark on finite connected-component characterization (lines 248–250):
    `exists_finite_component_collection_determining_singleton_asymptotics`.
  - Section 4 Claim 1 and blueprint-residue dichotomy (lines 1410–1416):
    `treeExtCreatesNewComponent_of_isGraphSaturatedBlueprint`,
    `blueprintResidues_singleton_eq_univ_iff`,
    `blueprintResidues_singleton_eq_empty_iff`,
    `blueprintResidues_singleton_eq_empty_or_univ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

/-! ### Singleton Blueprint Equivalence and Necessity of Tree Extension -/

section BlueprintBridge

private def botBoxProdIsoReplicateGraph (k : ℕ) {W : Type*} (T : SimpleGraph W) :
    ((⊥ : SimpleGraph (Fin k)) □ T) ≃g replicateGraph k T where
  toEquiv := Equiv.refl (Fin k × W)
  map_rel_iff' := by
    intro ⟨i, u⟩ ⟨j, v⟩
    simp [boxProd_adj, replicateGraph_adj, and_comm]

/-- A pair `(H, T)` is a single-graph `F`-saturated blueprint if and only if it is a
singleton-family `{⟨m, F⟩}`-saturated blueprint. -/
theorem isGraphSaturatedBlueprint_iff_isFamilySaturatedBlueprint_singleton
    {m : ℕ} {V W : Type*} {F : SimpleGraph (Fin m)} {H : SimpleGraph V} {T : SimpleGraph W} :
    IsGraphSaturatedBlueprint F H T ↔ IsFamilySaturatedBlueprint {⟨m, F⟩} H T := by
  rw [isGraphSaturatedBlueprint_iff, isFamilySaturatedBlueprint_iff]
  refine and_congr_right fun _ ↦ exists_congr fun K ↦ forall₂_congr fun k _ ↦ ?_
  rw [isFamilySaturated_singleton_iff]
  exact (Iso.sumCongr Iso.refl (botBoxProdIsoReplicateGraph k T)).isGraphSaturated_iff_right

/-- Membership in `blueprintResidues {⟨m, F⟩} r` is equivalent to the existence of an
`F`-saturated blueprint `(H, T)` with `|V(H)| ≡ C (mod r)` and `|V(T)| = r`. -/
theorem mem_blueprintResidues_singleton_iff {m r : ℕ} {F : SimpleGraph (Fin m)} {C : ZMod r} :
    C ∈ blueprintResidues {⟨m, F⟩} r ↔
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (T : SimpleGraph (Fin r)),
        IsGraphSaturatedBlueprint F H T ∧ (n : ZMod r) = C := by
  simp only [mem_blueprintResidues_iff,
    isGraphSaturatedBlueprint_iff_isFamilySaturatedBlueprint_singleton]

private lemma mem_of_walk_of_adj_closed {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : ∀ ⦃a b : V⦄, a ∈ s → G.Adj a b → b ∈ s) {u v : V} (p : G.Walk u v) (hu : u ∈ s) :
    ∀ x ∈ p.support, x ∈ s := by
  induction p with
  | nil => intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | @cons u w v huw _ ih =>
    intro x hx; simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'; exacts [hu, ih (hs hu huw) x hx']

private lemma copy_connected_subset_of_closed {V W : Type*} {G : SimpleGraph V}
    {K : SimpleGraph W} (hK : K.Connected) (f : Copy K G) {s : Set V}
    (hs : ∀ ⦃a b : V⦄, a ∈ s → G.Adj a b → b ∈ s) {w₀ : W} (hw₀ : f w₀ ∈ s) :
    ∀ w : W, f w ∈ s := fun w ↦
  let ⟨p⟩ := (hK w₀ w).map f.toHom; mem_of_walk_of_adj_closed hs p hw₀ (f w) p.end_mem_support

private noncomputable def isoSumInduceCompl {U : Type*} (F : SimpleGraph U) (S : Set U)
    (hS : ∀ ⦃u v : U⦄, u ∈ S → F.Adj u v → v ∈ S) : ((F.induce S) ⊕g (F.induce Sᶜ)) ≃g F := by
  classical
  refine ⟨Equiv.Set.sumCompl S, ?_⟩
  rintro (⟨u, hu⟩ | ⟨u, hu⟩) (⟨v, hv⟩ | ⟨v, hv⟩)
  · simp [sum_adj]
  · exact ⟨fun h ↦ False.elim (hv (hS hu h)), fun h ↦ False.elim (by simp [sum_adj] at h)⟩
  · exact ⟨fun h ↦ False.elim (hu (hS hv h.symm)), fun h ↦ False.elim (by simp [sum_adj] at h)⟩
  · simp [sum_adj]

private lemma iso_connectedComponent_induce {U : Type*} {F : SimpleGraph U} {S : Set U}
    (hS : ∀ ⦃u v : U⦄, u ∈ S → F.Adj u v → v ∈ S) (D : (F.induce S).ConnectedComponent) :
    ∃ C : F.ConnectedComponent, C.supp ⊆ S ∧ Nonempty (D.toSimpleGraph ≃g C.toSimpleGraph) := by
  classical
  have hreach_iff : ∀ {u v : U} (hu : u ∈ S) (hv : v ∈ S),
      (F.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔ F.Reachable u v :=
    fun {u v} hu _ ↦ ⟨fun h ↦ h.map (Embedding.induce S).toHom,
      fun ⟨p⟩ ↦ ⟨p.induce S (mem_of_walk_of_adj_closed hS p hu)⟩⟩
  obtain ⟨⟨u₀, hu₀⟩, hD₀⟩ := D.nonempty_supp; let C := F.connectedComponentMk u₀
  have hCsub : C.supp ⊆ S := fun v hv ↦ let ⟨p⟩ := C.reachable_of_mem_supp rfl hv
    mem_of_walk_of_adj_closed hS p hu₀ v p.end_mem_support
  exact ⟨C, hCsub, ⟨⟨{
    toFun := fun x ↦ ⟨x.1.1, ConnectedComponent.sound
      ((hreach_iff x.1.2 hu₀).mp (D.reachable_of_mem_supp x.2 hD₀))⟩
    invFun := fun y ↦ ⟨⟨y.1, hCsub y.2⟩, (D.mem_supp_iff _).mpr ((ConnectedComponent.sound
      ((hreach_iff (hCsub y.2) hu₀).mpr
        (C.reachable_of_mem_supp y.2 rfl))).trans ((D.mem_supp_iff _).mp hD₀))⟩
    left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl }, Iff.rfl⟩⟩⟩

private lemma isContained_boxProd_of_forall_connectedComponent {J W X : Type*} [Fintype J]
    [Finite X] (G : SimpleGraph X) (T : SimpleGraph W)
    (hcomp : ∀ C : G.ConnectedComponent, C.toSimpleGraph ⊑ T)
    (hcard : Nat.card G.ConnectedComponent ≤ Fintype.card J) : G ⊑ ((⊥ : SimpleGraph J) □ T) := by
  classical
  have hft : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let φ : ∀ C : G.ConnectedComponent, C.toSimpleGraph.Copy T := fun C ↦ (hcomp C).some
  have hinj_cc : ∀ {x₁ x₂ : X}, G.connectedComponentMk x₁ = G.connectedComponentMk x₂ →
      φ (G.connectedComponentMk x₁) ⟨x₁, rfl⟩ = φ (G.connectedComponentMk x₂) ⟨x₂, rfl⟩ →
      x₁ = x₂ := fun {x₁ x₂} hC hW ↦ (show ∀ {C₁ C₂ : G.ConnectedComponent}, C₁ = C₂ →
        ∀ {a₁ : ↥C₁} {a₂ : ↥C₂}, φ C₁ a₁ = φ C₂ a₂ → a₁.1 = a₂.1 from
        by rintro C₁ _ rfl a₁ a₂ heq; exact congrArg Subtype.val ((φ C₁).injective heq)) hC hW
  have hadj_cc : ∀ {x₁ x₂ : X}, G.Adj x₁ x₂ →
      T.Adj (φ (G.connectedComponentMk x₁) ⟨x₁, rfl⟩)
        (φ (G.connectedComponentMk x₂) ⟨x₂, rfl⟩) := fun {x₁ x₂} ha ↦
    (show ∀ {C₁ C₂ : G.ConnectedComponent}, C₁ = C₂ → ∀ {a₁ : ↥C₁} {a₂ : ↥C₂},
        G.Adj a₁.1 a₂.1 → T.Adj (φ C₁ a₁) (φ C₂ a₂) from
      by rintro C₁ _ rfl _ _ hb; exact (φ C₁).toHom.map_rel hb)
      (ConnectedComponent.connectedComponentMk_eq_of_adj ha) ha
  refine ⟨⟨⟨fun x ↦ (emb (G.connectedComponentMk x), φ (G.connectedComponentMk x) ⟨x, rfl⟩),
    fun {x₁ x₂} ha ↦ Or.inr ⟨hadj_cc ha,
      congrArg emb (ConnectedComponent.connectedComponentMk_eq_of_adj ha)⟩⟩,
    fun _ _ hEq ↦ hinj_cc (emb.injective (congrArg Prod.fst hEq)) (congrArg Prod.snd hEq)⟩⟩

private lemma exists_new_component_of_saturated_edge {U V W Z : Type*} [Finite U]
    {F : SimpleGraph U} {H : SimpleGraph V} {T : SimpleGraph W} {E : SimpleGraph Z}
    {k : ℕ} (hk : Nat.card U ≤ k)
    (hsat : IsGraphSaturated F (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)))
    {p q : Fin k × W} (hne : p ≠ q) (hadj : ¬ ((⊥ : SimpleGraph (Fin k)) □ T).Adj p q)
    (S_act : Set (Fin k)) (hp : p.1 ∈ S_act) (hq : q.1 ∈ S_act)
    (proj : {z : V ⊕ (Fin k × W) // ∃ i ∈ S_act, ∃ w : W, z = Sum.inr (i, w)} → Z)
    (hproj_inj : Function.Injective proj)
    (hproj_adj : ∀ {a b : {z : V ⊕ (Fin k × W) // ∃ i ∈ S_act, ∃ w : W, z = Sum.inr (i, w)}},
      ((H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)) ⊔
        SimpleGraph.edge (Sum.inr p) (Sum.inr q)).Adj a.1 b.1 → E.Adj (proj a) (proj b)) :
    ∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧ C.toSimpleGraph ⊑ E := by
  classical
  by_contra hnone
  let G := H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)
  let G' := G ⊔ SimpleGraph.edge (Sum.inr p) (Sum.inr q)
  have hne_inr : (Sum.inr p : V ⊕ (Fin k × W)) ≠ Sum.inr q := fun h ↦ hne (Sum.inr.inj h)
  obtain ⟨φ⟩ := hsat.isContained_sup_edge hne_inr hadj
  let S_star : Set U := {u : U | ¬ ((F.connectedComponentMk u).toSimpleGraph ⊑ T)}
  let F_star := F.induce S_star; let F_T := F.induce S_starᶜ
  have hclosed_star : ∀ ⦃u v : U⦄, u ∈ S_star → F.Adj u v → v ∈ S_star := fun u v hu hF ↦ by
    change ¬ ((F.connectedComponentMk v).toSimpleGraph ⊑ T)
    rw [← ConnectedComponent.connectedComponentMk_eq_of_adj hF]; exact hu
  have hclosed_compl : ∀ ⦃u v : U⦄, u ∈ S_starᶜ → F.Adj u v → v ∈ S_starᶜ :=
    fun _ _ hu hF hv ↦ hu (hclosed_star hv hF.symm)
  have hisoF : (F_star ⊕g F_T) ≃g F := isoSumInduceCompl F S_star hclosed_star
  -- Every vertex of `F_star` must map into `Sum.inl '' Set.univ` (`H`).
  have h_inl : ∀ u₀ : ↥S_star, ∃ v : V, φ u₀.1 = Sum.inl v := fun ⟨u₀, hu₀⟩ ↦ by
    cases hφu : φ u₀ with
    | inl v => exact ⟨v, rfl⟩
    | inr jw =>
      rcases jw with ⟨j, w₀⟩
      let C := F.connectedComponentMk u₀
      let φC : Copy C.toSimpleGraph G' := φ.comp (Copy.induce F C.supp)
      by_cases hj : j ∈ S_act
      · let B : Set (V ⊕ (Fin k × W)) := {z | ∃ i ∈ S_act, ∃ w : W, z = Sum.inr (i, w)}
        have hB_closed : ∀ ⦃a b : V ⊕ (Fin k × W)⦄, a ∈ B → G'.Adj a b → b ∈ B := by
          rintro a b ⟨i, hi, w, rfl⟩ (hbase | hedge)
          · rcases b with _ | ⟨i', w'⟩
            · exact False.elim (by simp [G] at hbase)
            · rcases hbase with ⟨hbot, _⟩ | ⟨_, hfst⟩
              · exact False.elim hbot
              · have hfst' : i = i' := hfst
                exact ⟨i', hfst' ▸ hi, w', rfl⟩
          · rw [edge_adj] at hedge
            rcases hedge.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact ⟨q.1, hq, q.2, rfl⟩
            · exact ⟨p.1, hp, p.2, rfl⟩
        have hmem := copy_connected_subset_of_closed C.connected_toSimpleGraph φC hB_closed
          (w₀ := ⟨u₀, rfl⟩) ⟨j, hj, w₀, hφu⟩
        have hCE : C.toSimpleGraph ⊑ E :=
          ⟨⟨⟨fun x ↦ proj ⟨φC x, hmem x⟩, fun hadj_x ↦ hproj_adj (φC.toHom.map_rel hadj_x)⟩,
            fun x₁ x₂ hEq ↦ φC.injective (congrArg Subtype.val (hproj_inj hEq))⟩⟩
        exact False.elim (hnone ⟨C, hu₀, hCE⟩)
      · let B_j : Set (V ⊕ (Fin k × W)) := {z | ∃ w : W, z = Sum.inr (j, w)}
        have hBj_closed : ∀ ⦃a b : V ⊕ (Fin k × W)⦄, a ∈ B_j → G'.Adj a b → b ∈ B_j := by
          rintro a b ⟨w, rfl⟩ (hbase | hedge)
          · rcases b with _ | ⟨i', w'⟩
            · exact False.elim (by simp [G] at hbase)
            · rcases hbase with ⟨hbot, _⟩ | ⟨_, hfst⟩
              · exact False.elim hbot
              · exact ⟨w', congrArg (fun idx ↦ Sum.inr (idx, w')) hfst.symm⟩
          · rw [edge_adj] at hedge
            rcases hedge.1 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact False.elim (hj ((Prod.mk.inj (Sum.inr.inj h1)).1 ▸ hp))
            · exact False.elim (hj ((Prod.mk.inj (Sum.inr.inj h1)).1 ▸ hq))
        have hmem := copy_connected_subset_of_closed C.connected_toSimpleGraph φC hBj_closed
          (w₀ := ⟨u₀, rfl⟩) ⟨w₀, hφu⟩
        let g : ↥C → W := fun x ↦ (hmem x).choose
        have hg_spec : ∀ x : ↥C, φC x = Sum.inr (j, g x) := fun x ↦ (hmem x).choose_spec
        have hCT : C.toSimpleGraph ⊑ T := ⟨⟨⟨g, fun {x₁ x₂} hadj_x ↦ by
          have h' : G'.Adj (φC x₁) (φC x₂) := φC.toHom.map_rel hadj_x
          rw [hg_spec x₁, hg_spec x₂] at h'
          rcases h' with (⟨hbot, _⟩ | ⟨hTadj, _⟩) | hedge
          · exact False.elim hbot
          · exact hTadj
          · rw [edge_adj] at hedge
            rcases hedge.1 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact False.elim (hj ((Prod.mk.inj (Sum.inr.inj h1)).1 ▸ hp))
            · exact False.elim (hj ((Prod.mk.inj (Sum.inr.inj h1)).1 ▸ hq))⟩,
          fun x₁ x₂ hEq ↦ by
            have hEq' : g x₁ = g x₂ := hEq
            exact φC.injective (show φC x₁ = φC x₂ by rw [hg_spec x₁, hg_spec x₂, hEq'])⟩⟩
        exact False.elim (hu₀ hCT)
  let ψ_star : F_star.Copy H :=
    { toHom :=
        { toFun := fun u ↦ (h_inl u).choose
          map_rel' := by
            intro u₁ u₂ hadj_u
            have h' : G'.Adj (φ u₁.1) (φ u₂.1) := φ.toHom.map_rel hadj_u
            rw [(h_inl u₁).choose_spec, (h_inl u₂).choose_spec] at h'
            rcases h' with hbase | hedge
            · exact hbase
            · rw [edge_adj] at hedge
              rcases hedge.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1 }
      injective' := fun u₁ u₂ hEq ↦ by
        have hEq' : (h_inl u₁).choose = (h_inl u₂).choose := hEq
        exact Subtype.ext (φ.injective (show φ u₁.1 = φ u₂.1 by
          rw [(h_inl u₁).choose_spec, (h_inl u₂).choose_spec, hEq'])) }
  -- Meanwhile `F_T` has at most `Nat.card U ≤ k` connected components, each contained in `T`.
  have hcomp_FT : ∀ D : F_T.ConnectedComponent, D.toSimpleGraph ⊑ T := fun D ↦ by
    obtain ⟨C, hCsub, ⟨e⟩⟩ := iso_connectedComponent_induce hclosed_compl D
    obtain ⟨u₀, hu₀⟩ := C.nonempty_supp; rw [← (C.mem_supp_iff u₀).mp hu₀] at e
    exact (isContained_congr_left e).mpr (by simpa [S_star] using hCsub hu₀)
  have hcard_FT : Nat.card F_T.ConnectedComponent ≤ Fintype.card (Fin k) := by
    have hftU : Fintype U := Fintype.ofFinite U
    have hftFT : Fintype ↥S_starᶜ := Fintype.ofFinite _
    have hftCC : Fintype F_T.ConnectedComponent := Fintype.ofFinite _
    have hsurj : Function.Surjective F_T.connectedComponentMk := fun D ↦ by
      obtain ⟨x, hx⟩ := D.nonempty_supp; exact ⟨x, (D.mem_supp_iff x).mp hx⟩
    calc
      Nat.card F_T.ConnectedComponent = Fintype.card F_T.ConnectedComponent :=
        Nat.card_eq_fintype_card
      _ ≤ Fintype.card ↥S_starᶜ := Fintype.card_le_of_surjective _ hsurj
      _ ≤ Fintype.card U := Fintype.card_subtype_le _
      _ = Nat.card U := Nat.card_eq_fintype_card.symm
      _ ≤ k := hk
      _ = Fintype.card (Fin k) := (Fintype.card_fin k).symm
  obtain ⟨ψ_FT⟩ := isContained_boxProd_of_forall_connectedComponent F_T T hcomp_FT hcard_FT
  have hFG : F ⊑ G := (isContained_congr_left hisoF).mp
    ⟨⟨⟨Sum.elim (fun u ↦ Sum.inl (ψ_star u)) (fun v ↦ Sum.inr (ψ_FT v)), by
      rintro (u₁ | v₁) (u₂ | v₂) hadj_f
      · exact ψ_star.toHom.map_rel hadj_f
      · exact False.elim (by simp at hadj_f)
      · exact False.elim (by simp at hadj_f)
      · exact ψ_FT.toHom.map_rel hadj_f⟩, by
      rintro (u₁ | v₁) (u₂ | v₂) hEq
      · exact congrArg Sum.inl (ψ_star.injective (Sum.inl.inj hEq))
      · cases hEq
      · cases hEq
      · exact congrArg Sum.inr (ψ_FT.injective (Sum.inr.inj hEq))⟩⟩
  exact hsat.free hFG

/-- If `(H, T)` is an `F`-saturated blueprint for a finite graph `F`, then
`TreeExtCreatesNewComponent F T` holds. -/
theorem treeExtCreatesNewComponent_of_isGraphSaturatedBlueprint {U V W : Type*} [Finite U]
    {F : SimpleGraph U} {H : SimpleGraph V} {T : SimpleGraph W}
    (hbp : IsGraphSaturatedBlueprint F H T) :
    TreeExtCreatesNewComponent F T := by
  classical
  obtain ⟨_, K, hK⟩ := isGraphSaturatedBlueprint_iff.mp hbp
  let k : ℕ := max K (max (Nat.card U) 2)
  have hkK : K ≤ k := le_max_left _ _
  have hkU : Nat.card U ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk2 : 2 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hsat : IsGraphSaturated F (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)) := hK k hkK
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simp [i₀, i₁] at h
  rw [treeExtCreatesNewComponent_iff]
  refine ⟨fun u v hne hadj ↦ ?_, fun u v ↦ ?_⟩
  · let proj₁ : {z : V ⊕ (Fin k × W) // ∃ i ∈ ({i₀} : Set (Fin k)), ∃ w : W, z = Sum.inr (i, w)} →
        W := fun ⟨_, hz⟩ ↦ hz.choose_spec.2.choose
    have hproj₁_spec : ∀ x : {z : V ⊕ (Fin k × W) //
        ∃ i ∈ ({i₀} : Set (Fin k)), ∃ w : W, z = Sum.inr (i, w)},
        x.1 = Sum.inr (i₀, proj₁ x) := by
      rintro ⟨z, hz⟩
      have hi : hz.choose = i₀ := Set.mem_singleton_iff.mp hz.choose_spec.1
      exact hz.choose_spec.2.choose_spec.trans
        (congrArg (fun j ↦ Sum.inr (j, hz.choose_spec.2.choose)) hi)
    refine exists_new_component_of_saturated_edge hkU hsat
      (p := (i₀, u)) (q := (i₀, v))
      (fun h ↦ hne (Prod.mk.inj h).2)
      (by rintro (⟨hbot, _⟩ | ⟨hTadj, _⟩); exacts [hbot, hadj hTadj])
      {i₀} (Set.mem_singleton i₀) (Set.mem_singleton i₀)
      proj₁
      (fun a b hEq ↦ Subtype.ext ((hproj₁_spec a).trans
        (by rw [hEq]; exact (hproj₁_spec b).symm)))
      (fun {a b} hab ↦ ?_)
    rw [hproj₁_spec a, hproj₁_spec b] at hab
    rcases hab with (⟨hbot, _⟩ | ⟨hTadj, _⟩) | hedge
    · exact False.elim hbot
    · exact Or.inl hTadj
    · rw [edge_adj] at hedge
      refine Or.inr ((edge_adj _ _ _ _).mpr ⟨?_, fun hEq ↦ hedge.2 (by rw [hEq])⟩)
      rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(Prod.mk.inj (Sum.inr.inj h1)).2, (Prod.mk.inj (Sum.inr.inj h2)).2⟩
      · exact Or.inr ⟨(Prod.mk.inj (Sum.inr.inj h1)).2, (Prod.mk.inj (Sum.inr.inj h2)).2⟩
  · let proj₂ :
        {z : V ⊕ (Fin k × W) // ∃ i ∈ ({i₀, i₁} : Set (Fin k)), ∃ w : W, z = Sum.inr (i, w)} →
          W ⊕ W :=
      fun ⟨_, hz⟩ ↦
        if hz.choose = i₀ then Sum.inl hz.choose_spec.2.choose
        else Sum.inr hz.choose_spec.2.choose
    have hproj₂_spec : ∀ x : {z : V ⊕ (Fin k × W) //
        ∃ i ∈ ({i₀, i₁} : Set (Fin k)), ∃ w : W, z = Sum.inr (i, w)},
        (∃ w : W, x.1 = Sum.inr (i₀, w) ∧ proj₂ x = Sum.inl w) ∨
          (∃ w : W, x.1 = Sum.inr (i₁, w) ∧ proj₂ x = Sum.inr w) := by
      rintro ⟨z, hz⟩
      let w : W := hz.choose_spec.2.choose
      have hw : z = Sum.inr (hz.choose, w) := hz.choose_spec.2.choose_spec
      rcases hz.choose_spec.1 with h0 | h1
      · refine Or.inl ⟨w, hw.trans (congrArg (fun j ↦ Sum.inr (j, w)) h0), ?_⟩
        dsimp only [proj₂]; split_ifs with hc
        · rfl
        · exact absurd h0 hc
      · have h1' : hz.choose = i₁ := Set.mem_singleton_iff.mp h1
        have hne0 : hz.choose ≠ i₀ := h1'.symm ▸ hi₀₁.symm
        refine Or.inr ⟨w, hw.trans (congrArg (fun j ↦ Sum.inr (j, w)) h1'), ?_⟩
        dsimp only [proj₂]; split_ifs with hc
        · exact absurd hc hne0
        · rfl
    refine exists_new_component_of_saturated_edge hkU hsat
      (p := (i₀, u)) (q := (i₁, v))
      (fun h ↦ hi₀₁ (Prod.mk.inj h).1)
      (by rintro (⟨hbot, _⟩ | ⟨_, hfst⟩); exacts [hbot, hi₀₁ hfst])
      {i₀, i₁} (Set.mem_insert i₀ _) (Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁))
      proj₂
      (fun a b hEq ↦ Subtype.ext (by
        rcases hproj₂_spec a with ⟨wa, ha1, ha2⟩ | ⟨wa, ha1, ha2⟩ <;>
          rcases hproj₂_spec b with ⟨wb, hb1, hb2⟩ | ⟨wb, hb1, hb2⟩ <;>
          rw [ha2, hb2] at hEq
        · rw [ha1, hb1, Sum.inl.inj hEq]
        · cases hEq
        · cases hEq
        · rw [ha1, hb1, Sum.inr.inj hEq]))
      (fun {a b} hab ↦ ?_)
    rcases hproj₂_spec a with ⟨wa, ha1, ha2⟩ | ⟨wa, ha1, ha2⟩ <;>
      rcases hproj₂_spec b with ⟨wb, hb1, hb2⟩ | ⟨wb, hb1, hb2⟩ <;>
      rw [ha1, hb1] at hab <;> rw [ha2, hb2]
    · rcases hab with (⟨hbot, _⟩ | ⟨hTadj, _⟩) | hedge
      · exact False.elim hbot
      · exact Or.inl hTadj
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact False.elim (hi₀₁ (Prod.mk.inj (Sum.inr.inj h2)).1)
        · exact False.elim (hi₀₁ (Prod.mk.inj (Sum.inr.inj h1)).1)
    · rcases hab with (⟨hbot, _⟩ | ⟨_, hfst⟩) | hedge
      · exact False.elim hbot
      · exact False.elim (hi₀₁ hfst)
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hu' : wa = u := (Prod.mk.inj (Sum.inr.inj h1)).2
          have hv' : wb = v := (Prod.mk.inj (Sum.inr.inj h2)).2
          exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨congrArg Sum.inl hu',
            congrArg Sum.inr hv'⟩, by simp⟩)
        · exact False.elim (hi₀₁ (Prod.mk.inj (Sum.inr.inj h1)).1)
    · rcases hab with (⟨hbot, _⟩ | ⟨_, hfst⟩) | hedge
      · exact False.elim hbot
      · exact False.elim (hi₀₁ hfst.symm)
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact False.elim (hi₀₁ (Prod.mk.inj (Sum.inr.inj h1)).1.symm)
        · have hv' : wa = v := (Prod.mk.inj (Sum.inr.inj h1)).2
          have hu' : wb = u := (Prod.mk.inj (Sum.inr.inj h2)).2
          exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨congrArg Sum.inr hv',
            congrArg Sum.inl hu'⟩, by simp⟩)
    · rcases hab with (⟨hbot, _⟩ | ⟨hTadj, _⟩) | hedge
      · exact False.elim hbot
      · exact Or.inl hTadj
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (hi₀₁ (Prod.mk.inj (Sum.inr.inj h1)).1.symm)
        · exact False.elim (hi₀₁ (Prod.mk.inj (Sum.inr.inj h2)).1.symm)

end BlueprintBridge

/-! ### Singleton Blueprint Residue Dichotomy -/

section SingletonResidues

/-- For a singleton family `{⟨m, F⟩}`, `blueprintResidues {⟨m, F⟩} r` equals `Set.univ` if and
only if there exists an `r`-vertex tree `T` satisfying `TreeExtCreatesNewComponent F T`. -/
theorem blueprintResidues_singleton_eq_univ_iff {m r : ℕ} {F : SimpleGraph (Fin m)} :
    blueprintResidues {⟨m, F⟩} r = Set.univ ↔
      ∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtCreatesNewComponent F T := by
  constructor
  · intro huniv
    have h0 : (0 : ZMod r) ∈ blueprintResidues {⟨m, F⟩} r := huniv ▸ Set.mem_univ _
    obtain ⟨n, H, T, hbp, _⟩ := mem_blueprintResidues_singleton_iff.mp h0
    exact ⟨T, hbp.isTree, treeExtCreatesNewComponent_of_isGraphSaturatedBlueprint hbp⟩
  · rintro ⟨T, hT, hExt⟩
    refine Set.eq_univ_of_forall fun C ↦ mem_blueprintResidues_singleton_iff.mpr ?_
    obtain ⟨n, H, hn, hbp⟩ := exists_isGraphSaturatedBlueprint_mod F T hT hExt C
    exact ⟨n, H, T, hbp, hn⟩

/-- For a singleton family `{⟨m, F⟩}`, `blueprintResidues {⟨m, F⟩} r` is empty if and only if no
`r`-vertex tree `T` satisfies `TreeExtCreatesNewComponent F T`. -/
theorem blueprintResidues_singleton_eq_empty_iff {m r : ℕ} {F : SimpleGraph (Fin m)} :
    blueprintResidues {⟨m, F⟩} r = ∅ ↔
      ∀ T : SimpleGraph (Fin r), T.IsTree → ¬ TreeExtCreatesNewComponent F T := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hempty T hT hExt
    obtain ⟨n, H, hn, hbp⟩ := exists_isGraphSaturatedBlueprint_mod F T hT hExt 0
    exact hempty 0 (mem_blueprintResidues_singleton_iff.mpr ⟨n, H, T, hbp, hn⟩)
  · rintro hno C hC
    obtain ⟨n, H, T, hbp, _⟩ := mem_blueprintResidues_singleton_iff.mp hC
    exact hno T hbp.isTree (treeExtCreatesNewComponent_of_isGraphSaturatedBlueprint hbp)

/-- For every graph `F : SimpleGraph (Fin m)` and every `r : ℕ`, `blueprintResidues {⟨m, F⟩} r` is
either empty or all of `ZMod r`. -/
theorem blueprintResidues_singleton_eq_empty_or_univ {m : ℕ} (F : SimpleGraph (Fin m)) (r : ℕ) :
    blueprintResidues {⟨m, F⟩} r = ∅ ∨ blueprintResidues {⟨m, F⟩} r = Set.univ := by
  by_cases hex : ∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtCreatesNewComponent F T
  · exact Or.inr (blueprintResidues_singleton_eq_univ_iff.mpr hex)
  · push Not at hex
    exact Or.inl (blueprintResidues_singleton_eq_empty_iff.mpr hex)

end SingletonResidues

/-! ### Singleton-Family Saturation Dichotomy and Asymptotic Characterizations -/

section Dichotomy

private lemma exists_residue_linear_of_min_tree {m r : ℕ} {F : SimpleGraph (Fin m)} (hF : F ≠ ⊥)
    (hr : 1 ≤ r)
    (hex : ∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtCreatesNewComponent F T)
    (hmin : ∀ q : ℕ, 1 ≤ q → q < r →
      ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F T') :
    ∃ k : ZMod r → ℤ, ∀ C : ZMod r, ∃ N : ℕ, ∀ n ≥ N, (n : ZMod r) = C →
      (r : ℤ) * (graphSat n F : ℤ) = ((r : ℤ) - 1) * (n : ℤ) + k C ∧
        (graphSat n F : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k C : ℝ)) / (r : ℝ) := by
  let ℱ : Set (Σ j : ℕ, SimpleGraph (Fin j)) := {⟨m, F⟩}
  have hℱ_pos : ∀ G ∈ ℱ, G.2 ≠ ⊥ := by rintro _ rfl; exact hF
  have hℱ_qf : IsQuasiFiniteFamily ℱ := IsQuasiFiniteFamily.of_finite (Set.finite_singleton _)
  obtain ⟨hpart1, _, _, _⟩ := quasi_finite_family_blueprint_residues_asymptotics hℱ_pos hℱ_qf
  have huniv : blueprintResidues ℱ r = Set.univ :=
    blueprintResidues_singleton_eq_univ_iff.mpr hex
  have hempty : ∀ q : ℕ, 1 ≤ q → q < r → blueprintResidues ℱ q = ∅ := fun q hq1 hqr ↦
    blueprintResidues_singleton_eq_empty_iff.mpr (hmin q hq1 hqr)
  have hall : ∀ C : ZMod r, ∃ (k_C : ℤ) (N : ℕ), ∀ n ≥ N, (n : ZMod r) = C →
      (r : ℤ) * (graphSat n F : ℤ) = ((r : ℤ) - 1) * (n : ℤ) + k_C ∧
        (graphSat n F : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k_C : ℝ)) / (r : ℝ) := by
    intro C
    obtain ⟨k_C, N, hN⟩ := hpart1 r hr C (huniv ▸ Set.mem_univ C)
    refine ⟨k_C, N, fun n hn hnC ↦ ?_⟩
    have h := hN n hn hnC (fun q hq1 hqr ↦ by rw [hempty q hq1 hqr]; exact Set.notMem_empty _)
    simpa [ℱ, familySat_singleton_eq_graphSat] using h
  choose k N hN using hall
  exact ⟨k, fun C ↦ ⟨N C, hN C⟩⟩

private lemma dense_lower_bound_of_forall_not_tree {m : ℕ} {F : SimpleGraph (Fin m)} (hF : F ≠ ⊥)
    (hnone : ∀ (r : ℕ) (T : SimpleGraph (Fin r)), T.IsTree → ¬ TreeExtCreatesNewComponent F T) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (1 - ε) * (n : ℝ) ≤ (graphSat n F : ℝ) := by
  let ℱ : Set (Σ j : ℕ, SimpleGraph (Fin j)) := {⟨m, F⟩}
  have hℱ_pos : ∀ G ∈ ℱ, G.2 ≠ ⊥ := by rintro _ rfl; exact hF
  have hℱ_qf : IsQuasiFiniteFamily ℱ := IsQuasiFiniteFamily.of_finite (Set.finite_singleton _)
  obtain ⟨_, _, hpart3, _⟩ := quasi_finite_family_blueprint_residues_asymptotics hℱ_pos hℱ_qf
  intro ε hε
  obtain ⟨N, hN⟩ := hpart3 ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hempty : ∀ r : ℕ, 1 ≤ r → (n : ZMod r) ∉ blueprintResidues ℱ r := fun r _ ↦ by
    rw [blueprintResidues_singleton_eq_empty_iff.mpr (hnone r)]
    exact Set.notMem_empty _
  simpa [ℱ, familySat_singleton_eq_graphSat] using hN n hn hempty

private lemma isBigO_of_exists_eventually_residue_linear {m r : ℕ} {F : SimpleGraph (Fin m)}
    (hr : 1 ≤ r)
    (h : ∃ k : ZMod r → ℤ, ∀ C : ZMod r, ∀ᶠ n : ℕ in Filter.atTop, (n : ZMod r) = C →
      (graphSat n F : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k C : ℝ)) / (r : ℝ)) :
    (fun n : ℕ ↦ (graphSat n F : ℝ) - (1 - 1 / (r : ℝ)) * (n : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨k, hk⟩ := h
  have : NeZero r := ⟨by omega⟩
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop, ∀ C : ZMod r, (n : ZMod r) = C →
      (graphSat n F : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k C : ℝ)) / (r : ℝ) :=
    Filter.eventually_all.mpr hk
  let M : ℝ := (Finset.univ : Finset (ZMod r)).sup' Finset.univ_nonempty
    fun C : ZMod r ↦ |(k C : ℝ) / (r : ℝ)|
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  refine Asymptotics.IsBigO.of_bound M (hev_all.mono fun n hn ↦ ?_)
  have hEq := hn (n : ZMod r) rfl
  have hdiff : (graphSat n F : ℝ) - (1 - 1 / (r : ℝ)) * (n : ℝ) =
      (k (n : ZMod r) : ℝ) / (r : ℝ) := by
    rw [hEq]
    field_simp [hr_ne]
    ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact Finset.le_sup' (fun C : ZMod r ↦ |(k C : ℝ) / (r : ℝ)|) (Finset.mem_univ (n : ZMod r))

private lemma isLittleO_of_isBigO_one {f : ℕ → ℝ}
    (hO : f =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hc
  let M : ℝ := max c 0
  have hM_nonneg : 0 ≤ M := le_max_right c 0
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (M / ε)
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have h1 : ‖f n‖ ≤ M := by
    have hb := hN₀ n ((le_max_left _ _).trans hn)
    rw [Real.norm_eq_abs (1 : ℝ), abs_one, mul_one] at hb
    exact hb.trans (le_max_left c 0)
  have h2 : M ≤ ε * (n : ℝ) := by
    have hn₁ : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hn)
    have hdiv : M / ε ≤ (n : ℝ) := hN₁.trans hn₁
    have hmul : M ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hdiv
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact h1.trans h2

private lemma tendsto_div_of_isLittleO_sub {g : ℕ → ℝ} {L : ℝ}
    (ho : (fun n : ℕ ↦ g n - L * (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    Filter.Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (Asymptotics.isLittleO_iff.mp ho) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn))
  have hb := hN₀ n ((le_max_left _ _).trans hn)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hb
  rw [Real.dist_eq, show g n / (n : ℝ) - L = (g n - L * (n : ℝ)) / (n : ℝ) by
    field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos]
  have hdiv : |g n - L * (n : ℝ)| / (n : ℝ) ≤ ε / 2 := (div_le_iff₀ hn_pos).mpr hb
  linarith

private lemma min_tree_of_tendsto_graphSat_div {m r : ℕ} {F : SimpleGraph (Fin m)} (hF : F ≠ ⊥)
    (hr : 1 ≤ r)
    (htend : Filter.Tendsto (fun n : ℕ ↦ (graphSat n F : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 - 1 / (r : ℝ)))) :
    (∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtCreatesNewComponent F T) ∧
      (∀ q : ℕ, 1 ≤ q → q < r →
        ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F T') := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  by_cases hex_any : ∃ (q : ℕ) (T : SimpleGraph (Fin q)), T.IsTree ∧ TreeExtCreatesNewComponent F T
  · let r' : ℕ := Nat.find hex_any
    have hr'_spec : ∃ T : SimpleGraph (Fin r'), T.IsTree ∧ TreeExtCreatesNewComponent F T :=
      Nat.find_spec hex_any
    have hr'_pos : 1 ≤ r' := by
      obtain ⟨T, hT, _⟩ := hr'_spec
      exact Nat.succ_le_of_lt (by simpa using Fintype.card_pos_iff.mpr hT.connected.nonempty)
    have hr'_min : ∀ q : ℕ, 1 ≤ q → q < r' →
        ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F T' := by
      intro q _ hqr' T' hT' hExt'
      exact Nat.find_min hex_any hqr' ⟨T', hT', hExt'⟩
    obtain ⟨k', hk'⟩ := exists_residue_linear_of_min_tree hF hr'_pos hr'_spec hr'_min
    have htend' : Filter.Tendsto (fun n : ℕ ↦ (graphSat n F : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 - 1 / (r' : ℝ))) :=
      tendsto_div_of_isLittleO_sub (isLittleO_of_isBigO_one
        (isBigO_of_exists_eventually_residue_linear hr'_pos
          ⟨k', fun C ↦ let ⟨N, hN⟩ := hk' C
            Filter.eventually_atTop.mpr ⟨N, fun n hn hnC ↦ (hN n hn hnC).2⟩⟩))
    have hEqL : 1 - 1 / (r : ℝ) = 1 - 1 / (r' : ℝ) := tendsto_nhds_unique htend htend'
    have hr'_Rpos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (by omega : 0 < r')
    have hEqR : (r : ℝ) = (r' : ℝ) := by
      have hinv : 1 / (r : ℝ) = 1 / (r' : ℝ) := by linarith
      field_simp [hr_pos.ne', hr'_Rpos.ne'] at hinv
      linarith
    have hrr' : r = r' := Nat.cast_inj.mp hEqR
    subst hrr'
    exact ⟨hr'_spec, hr'_min⟩
  · exfalso
    push Not at hex_any
    have hdense := dense_lower_bound_of_forall_not_tree hF hex_any
    have hε : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
    obtain ⟨N₀, hN₀⟩ := hdense (1 / (2 * (r : ℝ))) hε
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        1 - 1 / (2 * (r : ℝ)) ≤ (graphSat n F : ℝ) / (n : ℝ) := by
      rw [Filter.eventually_atTop]
      refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn))
      exact (le_div_iff₀ hn_pos).mpr (hN₀ n ((le_max_left _ _).trans hn))
    have hle : 1 - 1 / (2 * (r : ℝ)) ≤ 1 - 1 / (r : ℝ) := ge_of_tendsto htend hev
    have hgt : 1 / (2 * (r : ℝ)) < 1 / (r : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hr_pos]; linarith
    linarith

/-- For every `F : SimpleGraph (Fin m)` with `F ≠ ⊥` and every `r ≥ 1`, `graphSat n F` admits an
eventually exact modular formula `((r - 1) n + k_C) / r` on each residue class `C : ZMod r` if and
only if `r` is the minimum number of vertices in a tree satisfying
`TreeExtCreatesNewComponent F T`. -/
theorem exists_residue_linear_graphSat_iff_min_tree {m r : ℕ} {F : SimpleGraph (Fin m)}
    (hF : F ≠ ⊥) (hr : 1 ≤ r) :
    (∃ k : ZMod r → ℤ, ∀ C : ZMod r, ∀ᶠ n : ℕ in Filter.atTop, (n : ZMod r) = C →
        (graphSat n F : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k C : ℝ)) / (r : ℝ)) ↔
      (∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtCreatesNewComponent F T) ∧
        (∀ q : ℕ, 1 ≤ q → q < r →
          ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F T') := by
  constructor
  · intro h
    exact min_tree_of_tendsto_graphSat_div hF hr
      (tendsto_div_of_isLittleO_sub (isLittleO_of_isBigO_one
        (isBigO_of_exists_eventually_residue_linear hr h)))
  · rintro ⟨hex, hmin⟩
    obtain ⟨k, hk⟩ := exists_residue_linear_of_min_tree hF hr hex hmin
    exact ⟨k, fun C ↦ let ⟨N, hN⟩ := hk C
      Filter.eventually_atTop.mpr ⟨N, fun n hn hnC ↦ (hN n hn hnC).2⟩⟩

/-- For every `F : SimpleGraph (Fin m)` with `F ≠ ⊥` and every `r ≥ 1`,
`graphSat n F - (1 - 1/r) n = O(1)` holds if and only if `r` is the minimum number of vertices in
a tree satisfying `TreeExtCreatesNewComponent F T`. -/
theorem isBigO_graphSat_sub_one_sub_inv_mul_iff_min_tree {m r : ℕ} {F : SimpleGraph (Fin m)}
    (hF : F ≠ ⊥) (hr : 1 ≤ r) :
    ((fun n : ℕ ↦ (graphSat n F : ℝ) - (1 - 1 / (r : ℝ)) * (n : ℝ)) =O[Filter.atTop]
        (fun _ : ℕ ↦ (1 : ℝ))) ↔
      (∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtCreatesNewComponent F T) ∧
        (∀ q : ℕ, 1 ≤ q → q < r →
          ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F T') := by
  constructor
  · intro hO
    exact min_tree_of_tendsto_graphSat_div hF hr
      (tendsto_div_of_isLittleO_sub (isLittleO_of_isBigO_one hO))
  · intro hmin
    exact isBigO_of_exists_eventually_residue_linear hr
      ((exists_residue_linear_graphSat_iff_min_tree hF hr).mpr hmin)

/-- For every `F : SimpleGraph (Fin m)` with `F ≠ ⊥` and every `r ≥ 1`,
`graphSat n F - (1 - 1/r) n = o(n)` holds if and only if `r` is the minimum number of vertices in
a tree satisfying `TreeExtCreatesNewComponent F T`. -/
theorem isLittleO_graphSat_sub_one_sub_inv_mul_iff_min_tree {m r : ℕ} {F : SimpleGraph (Fin m)}
    (hF : F ≠ ⊥) (hr : 1 ≤ r) :
    ((fun n : ℕ ↦ (graphSat n F : ℝ) - (1 - 1 / (r : ℝ)) * (n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ))) ↔
      (∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtCreatesNewComponent F T) ∧
        (∀ q : ℕ, 1 ≤ q → q < r →
          ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F T') := by
  constructor
  · intro ho
    exact min_tree_of_tendsto_graphSat_div hF hr (tendsto_div_of_isLittleO_sub ho)
  · intro hmin
    exact isLittleO_of_isBigO_one
      ((isBigO_graphSat_sub_one_sub_inv_mul_iff_min_tree hF hr).mpr hmin)

/-- For every `F : SimpleGraph (Fin m)` with `F ≠ ⊥` and every `r ≥ 1`,
`graphSat n F / n → 1 - 1/r` as `n → ∞` if and only if `r` is the minimum number of vertices in a
tree satisfying `TreeExtCreatesNewComponent F T`. -/
theorem tendsto_graphSat_div_eq_one_sub_inv_iff_min_tree {m r : ℕ} {F : SimpleGraph (Fin m)}
    (hF : F ≠ ⊥) (hr : 1 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦ (graphSat n F : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 - 1 / (r : ℝ))) ↔
      (∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtCreatesNewComponent F T) ∧
        (∀ q : ℕ, 1 ≤ q → q < r →
          ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F T') := by
  constructor
  · exact min_tree_of_tendsto_graphSat_div hF hr
  · intro hmin
    exact tendsto_div_of_isLittleO_sub
      ((isLittleO_graphSat_sub_one_sub_inv_mul_iff_min_tree hF hr).mpr hmin)

/-- For every `F : SimpleGraph (Fin m)` with `F ≠ ⊥`, there exist `r ≥ 1` and residue constants
`k : ZMod r → ℤ` giving `graphSat n F = ((r - 1) n + k_C) / r` for all sufficiently large `n ∈ C`
if and only if there exists a finite tree `T` satisfying `TreeExtCreatesNewComponent F T`. -/
theorem exists_residue_linear_graphSat_iff_exists_tree {m : ℕ} {F : SimpleGraph (Fin m)}
    (hF : F ≠ ⊥) :
    (∃ (r : ℕ), 1 ≤ r ∧ ∃ k : ZMod r → ℤ, ∀ C : ZMod r, ∃ N : ℕ, ∀ n ≥ N,
        (n : ZMod r) = C →
          (r : ℤ) * (graphSat n F : ℤ) = ((r : ℤ) - 1) * (n : ℤ) + k C ∧
            (graphSat n F : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k C : ℝ)) / (r : ℝ)) ↔
      ∃ (r : ℕ) (T : SimpleGraph (Fin r)), T.IsTree ∧ TreeExtCreatesNewComponent F T := by
  classical
  constructor
  · rintro ⟨r, hr, k, hk⟩
    have hev : ∃ k' : ZMod r → ℤ, ∀ C : ZMod r, ∀ᶠ n : ℕ in Filter.atTop, (n : ZMod r) = C →
        (graphSat n F : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k' C : ℝ)) / (r : ℝ) :=
      ⟨k, fun C ↦ let ⟨N, hN⟩ := hk C
        Filter.eventually_atTop.mpr ⟨N, fun n hn hnC ↦ (hN n hn hnC).2⟩⟩
    obtain ⟨⟨T, hT, hExt⟩, _⟩ := (exists_residue_linear_graphSat_iff_min_tree hF hr).mp hev
    exact ⟨r, T, hT, hExt⟩
  · intro hex
    let r : ℕ := Nat.find hex
    have hr_spec : ∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtCreatesNewComponent F T :=
      Nat.find_spec hex
    have hr_pos : 1 ≤ r := by
      obtain ⟨T, hT, _⟩ := hr_spec
      exact Nat.succ_le_of_lt (by simpa using Fintype.card_pos_iff.mpr hT.connected.nonempty)
    have hr_min : ∀ q : ℕ, 1 ≤ q → q < r →
        ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F T' := by
      intro q _ hqr T' hT' hExt'
      exact Nat.find_min hex hqr ⟨T', hT', hExt'⟩
    exact ⟨r, hr_pos, exists_residue_linear_of_min_tree hF hr_pos hr_spec hr_min⟩

/-- Asymptotic dichotomy and minimum-tree characterization for single-graph saturation:
for every `F : SimpleGraph (Fin m)` with `F ≠ ⊥`,
1. Either there exist `r ≥ 1` and `k : ZMod r → ℤ` such that for every `C : ZMod r` and all
   sufficiently large `n : ℕ` with `(n : ZMod r) = C`, `(r : ℤ) * graphSat n F = (r - 1) * n + k C`
   and `(graphSat n F : ℝ) = ((r - 1) * n + k C) / r`, or `graphSat n F ≥ (1 - ε) * n` eventually
   for every `ε > 0`.
2. For each `r ≥ 1`, the first alternative holds with parameter `r` if and only if `r` is the
   minimum number of vertices in a tree `T` satisfying `TreeExtCreatesNewComponent F T`. -/
theorem singleton_family_saturation_dichotomy {m : ℕ} (F : SimpleGraph (Fin m)) (hF : F ≠ ⊥) :
    ((∃ (r : ℕ), 1 ≤ r ∧ ∃ k : ZMod r → ℤ, ∀ C : ZMod r, ∃ N : ℕ, ∀ n ≥ N,
        (n : ZMod r) = C →
          (r : ℤ) * (graphSat n F : ℤ) = ((r : ℤ) - 1) * (n : ℤ) + k C ∧
            (graphSat n F : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k C : ℝ)) / (r : ℝ)) ∨
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (1 - ε) * (n : ℝ) ≤ (graphSat n F : ℝ))) ∧
    (∀ r : ℕ, 1 ≤ r →
      ((∃ k : ZMod r → ℤ, ∀ C : ZMod r, ∃ N : ℕ, ∀ n ≥ N,
          (n : ZMod r) = C →
            (r : ℤ) * (graphSat n F : ℤ) = ((r : ℤ) - 1) * (n : ℤ) + k C ∧
              (graphSat n F : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k C : ℝ)) / (r : ℝ)) ↔
        (∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtCreatesNewComponent F T) ∧
          (∀ q : ℕ, 1 ≤ q → q < r →
            ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F T'))) := by
  refine ⟨?_, fun r hr ↦ ⟨?_, fun ⟨hex, hmin⟩ ↦ exists_residue_linear_of_min_tree hF hr hex hmin⟩⟩
  · by_cases hex : ∃ (r : ℕ) (T : SimpleGraph (Fin r)), T.IsTree ∧ TreeExtCreatesNewComponent F T
    · exact Or.inl ((exists_residue_linear_graphSat_iff_exists_tree hF).mpr hex)
    · push Not at hex
      exact Or.inr (dense_lower_bound_of_forall_not_tree hF hex)
  · rintro ⟨k, hk⟩
    exact (exists_residue_linear_graphSat_iff_min_tree hF hr).mp
      ⟨k, fun C ↦ let ⟨N, hN⟩ := hk C
        Filter.eventually_atTop.mpr ⟨N, fun n hn hnC ↦ (hN n hn hnC).2⟩⟩

/-! ### Sparse-Regime Consequences for Tuza's Saturation Conjecture -/

/-- Whenever `F ≠ ⊥` does not satisfy `graphSat n F ≥ (1 - ε) n` eventually for every `ε > 0`,
there exists `r ≥ 1` such that `graphSat n F / n → 1 - 1/r` as `n → ∞`. -/
theorem exists_tendsto_graphSat_div_of_not_dense {m : ℕ} {F : SimpleGraph (Fin m)} (hF : F ≠ ⊥)
    (hsparse : ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (n : ℝ) ≤ (graphSat n F : ℝ)) :
    ∃ r : ℕ, 1 ≤ r ∧ Filter.Tendsto (fun n : ℕ ↦ (graphSat n F : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 - 1 / (r : ℝ))) := by
  rcases (singleton_family_saturation_dichotomy F hF).1 with ⟨r, hr, k, hk⟩ | hdense
  · have hmin := ((singleton_family_saturation_dichotomy F hF).2 r hr).mp ⟨k, hk⟩
    exact ⟨r, hr, (tendsto_graphSat_div_eq_one_sub_inv_iff_min_tree hF hr).mpr hmin⟩
  · exfalso
    refine hsparse fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hdense ε hε
    exact Filter.eventually_atTop.mpr ⟨N, hN⟩

/-- Verification of Tuza's saturation conjecture in the sparse regime `graphSat n F ≤ n + o(n)`:
for every `F ≠ ⊥` satisfying `graphSat n F ≤ (1 + ε) n` eventually for all `ε > 0`, the ratio
`graphSat n F / n` converges to a finite limit as `n → ∞`. -/
theorem exists_limit_graphSat_div_of_upper_sublinear {m : ℕ} {F : SimpleGraph (Fin m)}
    (hF : F ≠ ⊥)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (graphSat n F : ℝ) ≤ (1 + ε) * (n : ℝ)) :
    ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (graphSat n F : ℝ) / (n : ℝ)) Filter.atTop (nhds L) := by
  by_cases hdense : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (n : ℝ) ≤ (graphSat n F : ℝ)
  · refine ⟨1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    have hlow := hdense (ε / 2) (half_pos hε)
    have hup := hupper (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlow.and hup)
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    obtain ⟨hl, hu⟩ := hN₀ n ((le_max_left _ _).trans hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn))
    have hdiv_low : 1 - ε / 2 ≤ (graphSat n F : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hl
    have hdiv_up : (graphSat n F : ℝ) / (n : ℝ) ≤ 1 + ε / 2 := (div_le_iff₀ hn_pos).mpr hu
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · obtain ⟨r, _, htend⟩ := exists_tendsto_graphSat_div_of_not_dense hF hdense
    exact ⟨1 - 1 / (r : ℝ), htend⟩

/-- `SimpleGraph.TuzaSaturationConjecture` reduces to graphs in the dense regime
`graphSat n F ≥ n + o(n)`. -/
theorem tuzaSaturationConjecture_iff_of_dense :
    TuzaSaturationConjecture ↔
      ∀ (m : ℕ) (F : SimpleGraph (Fin m)), F ≠ ⊥ →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (1 - ε) * (n : ℝ) ≤ (graphSat n F : ℝ)) →
        ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (graphSat n F : ℝ) / (n : ℝ))
          Filter.atTop (nhds L) := by
  rw [tuzaSaturationConjecture_iff]
  refine ⟨fun h m F hF _ ↦ h m F hF, fun h m F hF ↦ ?_⟩
  by_cases hdense : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (n : ℝ) ≤ (graphSat n F : ℝ)
  · exact h m F hF hdense
  · obtain ⟨r, _, htend⟩ := exists_tendsto_graphSat_div_of_not_dense hF hdense
    exact ⟨1 - 1 / (r : ℝ), htend⟩

end Dichotomy

/-! ### Existence of Graphs Realizing `(1 - 1/r) n + O(1)` Saturation -/

section RealizationRemark

private def sigmaGraph {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj x y := ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2
  symm := ⟨fun {x y} ⟨h, hadj⟩ ↦ by
    cases x; cases y
    dsimp only at h hadj ⊢
    subst h
    exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun ⟨i, u⟩ ⟨_, hadj⟩ ↦ (G i).loopless.irrefl u hadj⟩

private lemma sigmaGraph_reachable_fst_eq {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {x y : Σ i, V i}
    (h : (sigmaGraph G).Reachable x y) : x.1 = y.1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact hadj.1.trans ih

private lemma sigmaGraph_reachable_iff_of_connected {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected) (x y : Σ i, V i) :
    (sigmaGraph G).Reachable x y ↔ x.1 = y.1 := by
  refine ⟨sigmaGraph_reachable_fst_eq, fun hEq ↦ ?_⟩
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
  subst hEq
  let hom : G i →g sigmaGraph G := ⟨fun w ↦ ⟨i, w⟩, fun hadj ↦ ⟨rfl, hadj⟩⟩
  exact ((hconn i) u v).map hom

private def sigmaGraphComponentIso {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected) {i : ι} (u₀ : V i) :
    G i ≃g ((sigmaGraph G).connectedComponentMk ⟨i, u₀⟩).toSimpleGraph :=
  let C := (sigmaGraph G).connectedComponentMk ⟨i, u₀⟩
  have hmem_iff : ∀ z : Σ j, V j, z ∈ C.supp ↔ z.1 = i := fun z ↦ by
    rw [C.mem_supp_iff, ConnectedComponent.eq, sigmaGraph_reachable_iff_of_connected hconn]
  { toEquiv :=
      { toFun := fun u ↦ ⟨⟨i, u⟩, (hmem_iff ⟨i, u⟩).mpr rfl⟩
        invFun := fun ⟨⟨j, u⟩, hz⟩ ↦ ((hmem_iff ⟨j, u⟩).mp hz) ▸ u
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨j, u⟩, hz⟩ ↦ by
          have hj : j = i := (hmem_iff ⟨j, u⟩).mp hz
          subst hj; rfl }
    map_rel_iff' := fun {u v} ↦ by
      change (∃ h : i = i, (G i).Adj (h ▸ u) v) ↔ (G i).Adj u v
      exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩ }

private lemma sigmaGraph_component_iso_of_connected {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected) (i : ι) :
    ∃ C : (sigmaGraph G).ConnectedComponent, Nonempty (G i ≃g C.toSimpleGraph) := by
  obtain ⟨u₀⟩ := (hconn i).nonempty
  exact ⟨(sigmaGraph G).connectedComponentMk ⟨i, u₀⟩, ⟨sigmaGraphComponentIso hconn u₀⟩⟩

private lemma sigmaGraph_forall_component_iso {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected)
    (C : (sigmaGraph G).ConnectedComponent) :
    ∃ i : ι, Nonempty (C.toSimpleGraph ≃g G i) := by
  obtain ⟨⟨i, u₀⟩, hz₀⟩ := C.nonempty_supp
  have hC : (sigmaGraph G).connectedComponentMk ⟨i, u₀⟩ = C := (C.mem_supp_iff _).mp hz₀
  subst hC
  exact ⟨i, ⟨(sigmaGraphComponentIso hconn u₀).symm⟩⟩

private lemma not_isAcyclic_sup_edge_of_isTree {r : ℕ} {T : SimpleGraph (Fin r)} (hT : T.IsTree)
    {u v : Fin r} (hne : u ≠ v) (hadj : ¬ T.Adj u v) :
    ¬ (T ⊔ SimpleGraph.edge u v).IsAcyclic := by
  classical
  intro hAcyc
  have hTree' : (T ⊔ SimpleGraph.edge u v).IsTree := ⟨hT.connected.mono le_sup_left, hAcyc⟩
  have h1 := hT.ncard_edgeSet_add_one
  have h2 := hTree'.ncard_edgeSet_add_one
  rw [Nat.card_fin] at h1 h2
  have hssub : T.edgeSet ⊂ (T ⊔ SimpleGraph.edge u v).edgeSet := by
    refine Set.ssubset_iff_of_subset (SimpleGraph.edgeSet_mono le_sup_left) |>.mpr ?_
    refine ⟨s(u, v), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet]
      exact Or.inr ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    · rw [SimpleGraph.mem_edgeSet]
      exact hadj
  have hlt : T.edgeSet.ncard < (T ⊔ SimpleGraph.edge u v).edgeSet.ncard :=
    Set.ncard_lt_ncard hssub (Set.toFinite _)
  omega

private lemma isTree_two_sum_sup_edge {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (u v : W) : ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)).IsTree := by
  classical
  have hsum_acyc : (T ⊕g T).IsAcyclic := by
    rintro (x | y) c hc
    · have hmem := mem_of_walk_of_adj_closed (s := Set.range Sum.inl) (by
        rintro a (b₁ | b₂) ⟨a₁, rfl⟩ hadj
        · exact ⟨b₁, rfl⟩
        · exact False.elim (not_adj_sum_inl_inr a₁ b₂ hadj)) c ⟨x, rfl⟩
      let hom : ((T ⊕g T).induce (Set.range Sum.inl)) →g T :=
        ⟨fun ⟨_, hz⟩ ↦ hz.choose, by
          rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hadj
          change (T ⊕g T).Adj z₁ z₂ at hadj
          rw [← hz₁.choose_spec, ← hz₂.choose_spec] at hadj; exact hadj⟩
      exact hT.isAcyclic.comap hom (fun ⟨_, hz₁⟩ ⟨_, hz₂⟩ heq ↦
        Subtype.ext (hz₁.choose_spec.symm.trans ((congrArg Sum.inl heq).trans hz₂.choose_spec)))
        _ (Walk.IsCycle.of_map (p := c.induce _ hmem) (f := (Embedding.induce _).toHom)
          (by simpa using hc))
    · have hmem := mem_of_walk_of_adj_closed (s := Set.range Sum.inr) (by
        rintro a (b₁ | b₂) ⟨a₂, rfl⟩ hadj
        · exact False.elim (by simp at hadj)
        · exact ⟨b₂, rfl⟩) c ⟨y, rfl⟩
      let hom : ((T ⊕g T).induce (Set.range Sum.inr)) →g T :=
        ⟨fun ⟨_, hz⟩ ↦ hz.choose, by
          rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hadj
          change (T ⊕g T).Adj z₁ z₂ at hadj
          rw [← hz₁.choose_spec, ← hz₂.choose_spec] at hadj; exact hadj⟩
      exact hT.isAcyclic.comap hom (fun ⟨_, hz₁⟩ ⟨_, hz₂⟩ heq ↦
        Subtype.ext (hz₁.choose_spec.symm.trans ((congrArg Sum.inr heq).trans hz₂.choose_spec)))
        _ (Walk.IsCycle.of_map (p := c.induce _ hmem) (f := (Embedding.induce _).toHom)
          (by simpa using hc))
  exact ⟨hT.connected.sum_sup_edge hT.connected,
    hsum_acyc.sup_edge_of_not_reachable (not_reachable_sum_inl_inr u v)⟩

/-- For every `r ≥ 1`, there exists a nonempty finite simple graph `F : SimpleGraph (Fin m)` with
`F ≠ ⊥` such that `graphSat n F = (1 - 1/r) n + O(1)` (and `graphSat n F = ((r - 1) n + k_C) / r`
eventually on each residue class modulo `r`). -/
theorem exists_graph_graphSat_eq_one_sub_inv_mul_add_bigO (r : ℕ) (hr : 1 ≤ r) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F ≠ ⊥ ∧
      ((fun n : ℕ ↦ (graphSat n F : ℝ) - (1 - 1 / (r : ℝ)) * (n : ℝ)) =O[Filter.atTop]
        (fun _ : ℕ ↦ (1 : ℝ))) ∧
      (∃ k : ZMod r → ℤ, ∀ C : ZMod r, ∃ N : ℕ, ∀ n ≥ N, (n : ZMod r) = C →
        (r : ℤ) * (graphSat n F : ℤ) = ((r : ℤ) - 1) * (n : ℤ) + k C ∧
          (graphSat n F : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k C : ℝ)) / (r : ℝ)) := by
  classical
  let v₀ : Fin r := ⟨0, hr⟩
  let T : SimpleGraph (Fin r) := starGraph v₀
  have hT : T.IsTree := SimpleGraph.isTree_starGraph v₀
  let I₁ : Type := {p : Fin r × Fin r // p.1 ≠ p.2 ∧ ¬ T.Adj p.1 p.2}
  let ι : Type := I₁ ⊕ (Fin r × Fin r)
  let V_fam : ι → Type
    | Sum.inl _ => Fin r
    | Sum.inr _ => Fin r ⊕ Fin r
  have : ∀ x : ι, Fintype (V_fam x)
    | Sum.inl _ => inferInstance
    | Sum.inr _ => inferInstance
  let G_fam : (x : ι) → SimpleGraph (V_fam x)
    | Sum.inl p => T ⊔ SimpleGraph.edge p.1.1 p.1.2
    | Sum.inr uv => (T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl uv.1) (Sum.inr uv.2)
  have hconn : ∀ x : ι, (G_fam x).Connected
    | Sum.inl _ => hT.connected.mono le_sup_left
    | Sum.inr _ => hT.connected.sum_sup_edge hT.connected
  let F_raw : SimpleGraph (Σ x : ι, V_fam x) := sigmaGraph G_fam
  have hF_raw_ne : F_raw ≠ ⊥ := by
    intro hbot
    let i₀ : ι := Sum.inr (v₀, v₀)
    have hadj : F_raw.Adj ⟨i₀, Sum.inl v₀⟩ ⟨i₀, Sum.inr v₀⟩ :=
      ⟨rfl, Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩)⟩
    rw [hbot] at hadj
    exact hadj
  have hExt_raw : TreeExtCreatesNewComponent F_raw T := by
    rw [treeExtCreatesNewComponent_iff]
    refine ⟨fun u v hne hadj ↦ ?_, fun u v ↦ ?_⟩
    · let p : I₁ := ⟨(u, v), hne, hadj⟩
      obtain ⟨C, ⟨e⟩⟩ := sigmaGraph_component_iso_of_connected hconn (Sum.inl p)
      have hnot_acyc := not_isAcyclic_sup_edge_of_isTree hT hne hadj
      have hnot_sub : ¬ (C.toSimpleGraph ⊑ T) := fun hle ↦ by
        obtain ⟨φ⟩ := (isContained_congr_left e).mpr hle
        exact hnot_acyc (hT.isAcyclic.comap φ.toHom φ.injective)
      exact ⟨C, hnot_sub, (isContained_congr_left e).mp (IsContained.refl _)⟩
    · obtain ⟨C, ⟨e⟩⟩ := sigmaGraph_component_iso_of_connected hconn (Sum.inr (u, v))
      have hnot_sub : ¬ (C.toSimpleGraph ⊑ T) := fun hle ↦ by
        obtain ⟨φ⟩ := (isContained_congr_left e).mpr hle
        have hcard := Fintype.card_le_of_embedding φ.toEmbedding
        simp only [V_fam, Fintype.card_sum, Fintype.card_fin] at hcard
        omega
      exact ⟨C, hnot_sub, (isContained_congr_left e).mp (IsContained.refl _)⟩
  have hmin_raw : ∀ q : ℕ, 1 ≤ q → q < r →
      ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F_raw T' := by
    intro q hq1 hqr T' hT' hExt'
    let w₀ : Fin q := ⟨0, hq1⟩
    obtain ⟨C, _, hsub⟩ := (treeExtCreatesNewComponent_iff.mp hExt').2 w₀ w₀
    have hT₂ : ((T' ⊕g T') ⊔ SimpleGraph.edge (Sum.inl w₀) (Sum.inr w₀)).IsTree :=
      isTree_two_sum_sup_edge hT' w₀ w₀
    obtain ⟨x, ⟨e⟩⟩ := sigmaGraph_forall_component_iso hconn C
    obtain ⟨φ⟩ := (isContained_congr_left e).mp hsub
    rcases x with p | uv
    · exact not_isAcyclic_sup_edge_of_isTree hT p.2.1 p.2.2
        (hT₂.isAcyclic.comap φ.toHom φ.injective)
    · have hcard := Fintype.card_le_of_embedding φ.toEmbedding
      simp only [V_fam, Fintype.card_sum, Fintype.card_fin] at hcard
      omega
  let m : ℕ := Fintype.card (Σ x : ι, V_fam x)
  let eV : (Σ x : ι, V_fam x) ≃ Fin m := Fintype.equivFin _
  let F : SimpleGraph (Fin m) := F_raw.map eV.toEmbedding
  have hisoF : F_raw ≃g F := Iso.map eV F_raw
  have hF_ne : F ≠ ⊥ := fun hbot ↦ hF_raw_ne (by
    have hisoBot : F_raw ≃g (⊥ : SimpleGraph (Fin m)) := hbot ▸ hisoF
    ext a b
    simp only [bot_adj]
    exact ⟨fun ha ↦ hisoBot.map_rel_iff.mpr ha, False.elim⟩)
  have hExt : TreeExtCreatesNewComponent F T :=
    (TreeExtCreatesNewComponent.congr_left hisoF).mp hExt_raw
  have hmin : ∀ q : ℕ, 1 ≤ q → q < r →
      ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtCreatesNewComponent F T' :=
    fun q hq1 hqr T' hT' hExt' ↦
      hmin_raw q hq1 hqr T' hT' ((TreeExtCreatesNewComponent.congr_left hisoF).mpr hExt')
  exact ⟨m, F, hF_ne,
    (isBigO_graphSat_sub_one_sub_inv_mul_iff_min_tree hF_ne hr).mpr ⟨⟨T, hT, hExt⟩, hmin⟩,
    exists_residue_linear_of_min_tree hF_ne hr ⟨T, hT, hExt⟩ hmin⟩

end RealizationRemark

/-! ### Finite Connected-Component Characterization of `(1 - 1/r) n + O(1)` Saturation -/

section FiniteComponentCollection

private def TreeExtProfile (S : Set (Σ k : ℕ, SimpleGraph (Fin k)))
    {q : ℕ} (T : SimpleGraph (Fin q)) : Prop :=
  (∀ ⦃u v : Fin q⦄, u ≠ v → ¬ T.Adj u v →
    ∃ G ∈ S, ¬ (G.2 ⊑ T) ∧ G.2 ⊑ (T ⊔ SimpleGraph.edge u v)) ∧
  (∀ (u v : Fin q),
    ∃ G ∈ S, ¬ (G.2 ⊑ T) ∧
      G.2 ⊑ ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)))

private lemma treeExtCreatesNewComponent_iff_treeExtProfile {m q r : ℕ} (hqr : q ≤ r)
    (F : SimpleGraph (Fin m)) (T : SimpleGraph (Fin q)) :
    let 𝒞 : Set (Σ k : ℕ, SimpleGraph (Fin k)) :=
      {G | 1 ≤ G.1 ∧ G.1 ≤ 2 * r ∧ G.2.Connected}
    TreeExtCreatesNewComponent F T ↔
      TreeExtProfile {G ∈ 𝒞 | ∃ K : F.ConnectedComponent, Nonempty (K.toSimpleGraph ≃g G.2)} T := by
  classical
  dsimp only
  let 𝒞 : Set (Σ k : ℕ, SimpleGraph (Fin k)) := {G | 1 ≤ G.1 ∧ G.1 ≤ 2 * r ∧ G.2.Connected}
  let S : Set (Σ k : ℕ, SimpleGraph (Fin k)) :=
    {G ∈ 𝒞 | ∃ K : F.ConnectedComponent, Nonempty (K.toSimpleGraph ≃g G.2)}
  have hbridge : ∀ {Z : Type} [Fintype Z] (E : SimpleGraph Z),
      Fintype.card Z ≤ 2 * r →
      ((∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧ C.toSimpleGraph ⊑ E) ↔
        ∃ G ∈ S, ¬ (G.2 ⊑ T) ∧ G.2 ⊑ E) := by
    intro Z _ E hZ
    constructor
    · rintro ⟨K, hnot, hsub⟩
      let k : ℕ := Fintype.card ↥K
      let eK : ↥K ≃ Fin k := Fintype.equivFin ↥K
      let G₀ : SimpleGraph (Fin k) := K.toSimpleGraph.map eK.toEmbedding
      let isoK : K.toSimpleGraph ≃g G₀ := Iso.map eK K.toSimpleGraph
      have hk1 : 1 ≤ k := by
        obtain ⟨x, hx⟩ := K.nonempty_supp
        exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
      have hk2r : k ≤ 2 * r := by
        obtain ⟨φ⟩ := hsub
        exact (Fintype.card_le_of_embedding φ.toEmbedding).trans hZ
      have hG₀_conn : G₀.Connected := isoK.connected_iff.mp K.connected_toSimpleGraph
      have hmemS : (⟨k, G₀⟩ : Σ j : ℕ, SimpleGraph (Fin j)) ∈ S :=
        ⟨⟨hk1, hk2r, hG₀_conn⟩, K, ⟨isoK⟩⟩
      exact ⟨⟨k, G₀⟩, hmemS, fun hle ↦ hnot ((isContained_congr_left isoK).mpr hle),
        (isContained_congr_left isoK).mp hsub⟩
    · rintro ⟨G, ⟨_, K, ⟨isoK⟩⟩, hnot, hsub⟩
      exact ⟨K, fun hle ↦ hnot ((isContained_congr_left isoK).mp hle),
        (isContained_congr_left isoK).mpr hsub⟩
  rw [treeExtCreatesNewComponent_iff, TreeExtProfile]
  refine and_congr (forall₄_congr fun u v _ _ ↦ hbridge _ ?_)
    (forall₂_congr fun u v ↦ hbridge _ ?_)
  · simp only [Fintype.card_fin]; omega
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- For every `r ≥ 1`, there exist a finite collection `𝒞` of connected graphs on at most `2 * r`
vertices and a predicate `P` on subcollections of `𝒞` such that for every graph
`F : SimpleGraph (Fin m)` with `F ≠ ⊥`, `graphSat n F = (1 - 1/r) n + O(1)` holds if and only if
`P` holds on the subcollection of graphs in `𝒞` occurring as connected components of `F`. -/
theorem exists_finite_component_collection_determining_singleton_asymptotics
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ (𝒞 : Set (Σ k : ℕ, SimpleGraph (Fin k)))
      (P : Set (Σ k : ℕ, SimpleGraph (Fin k)) → Prop),
      𝒞.Finite ∧
      (∀ G ∈ 𝒞, 1 ≤ G.1 ∧ G.1 ≤ 2 * r ∧ G.2.Connected) ∧
      ∀ (m : ℕ) (F : SimpleGraph (Fin m)), F ≠ ⊥ →
        (((fun n : ℕ ↦ (graphSat n F : ℝ) - (1 - 1 / (r : ℝ)) * (n : ℝ)) =O[Filter.atTop]
            (fun _ : ℕ ↦ (1 : ℝ))) ↔
          P {G ∈ 𝒞 | ∃ K : F.ConnectedComponent, Nonempty (K.toSimpleGraph ≃g G.2)}) := by
  let 𝒞 : Set (Σ k : ℕ, SimpleGraph (Fin k)) :=
    {G | 1 ≤ G.1 ∧ G.1 ≤ 2 * r ∧ G.2.Connected}
  let P : Set (Σ k : ℕ, SimpleGraph (Fin k)) → Prop := fun S ↦
    (∃ T : SimpleGraph (Fin r), T.IsTree ∧ TreeExtProfile S T) ∧
      (∀ q : ℕ, 1 ≤ q → q < r → ∀ T' : SimpleGraph (Fin q), T'.IsTree → ¬ TreeExtProfile S T')
  have hfin : 𝒞.Finite := by
    let pack : (Σ k : Fin (2 * r + 1), SimpleGraph (Fin k.val)) →
        Σ k : ℕ, SimpleGraph (Fin k) := fun ⟨k, G⟩ ↦ ⟨k.val, G⟩
    have hsub : 𝒞 ⊆ Set.range pack := by
      rintro ⟨k, G⟩ hG
      have hk2r : k ≤ 2 * r := hG.2.1
      exact ⟨⟨⟨k, by omega⟩, G⟩, rfl⟩
    exact (Set.finite_range pack).subset hsub
  refine ⟨𝒞, P, hfin, fun _ hG ↦ hG, fun m F hF ↦ ?_⟩
  rw [isBigO_graphSat_sub_one_sub_inv_mul_iff_min_tree hF hr]
  refine and_congr ?_ (forall₃_congr fun q _ hqr ↦ forall₂_congr fun T' _ ↦ not_congr ?_)
  · exact exists_congr fun T ↦ and_congr_right fun _ ↦
      treeExtCreatesNewComponent_iff_treeExtProfile le_rfl F T
  · exact treeExtCreatesNewComponent_iff_treeExtProfile hqr.le F T'

end FiniteComponentCollection

end Papers.arxiv_2401_10847
