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

public import Papers.arxiv_2401_10847.QuasiFiniteCycleFamily
public import Papers.arxiv_2401_10847.QuasiFinitePart1

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Classification of Blueprints and Complete Sparse Asymptotics for Quasi-Finite Families

This module completes the classification of sparse saturation numbers `familySat n ℱ` for
quasi-finite families `ℱ` under standard Lean axioms:
1. Classifies every `(qfConstructedFamily S)`-saturated blueprint `(H, T)`: either
   `H ≃g cycleGraph (qfCycleLen r C) ⊕g replicateGraph k (qfTree r)` and `T ≃g qfTree r` for some
   `r ≥ 1`, `C ∈ effectiveResidues S r`, and `k : ℕ`, or `S r = Set.univ` for some `1 ≤ r ≤ |T|`.
2. Deduces by strong induction on `r ≥ 1` that
   `effectiveResidues (blueprintResidues (qfConstructedFamily S)) r = effectiveResidues S r`.
3. Establishes the realizability half (`quasi_finite_family_asymptotics_part_two`) and the full
   two-part sparse asymptotic theorem (`quasi_finite_family_saturation_asymptotics`).

## Main declarations

- `Papers.arxiv_2401_10847.classify_blueprint_qfConstructedFamily`: structural classification
  of `(qfConstructedFamily S)`-saturated blueprints `(H, T)`.
- `Papers.arxiv_2401_10847.effectiveResidues_blueprintResidues_qfConstructedFamily`:
  `effectiveResidues (blueprintResidues (qfConstructedFamily S)) r = effectiveResidues S r` for
  all `r ≥ 1`.
- `Papers.arxiv_2401_10847.quasi_finite_family_asymptotics_part_two`: realizability of any
  prescribed modular saturation profile `S` obeying `S r = ∅ ∨ S r = Set.univ` for
  `r ∈ {1, 2, 3, 4, 5, 7}` by a quasi-finite (and conditionally finite) family `ℱ`.
- `Papers.arxiv_2401_10847.quasi_finite_family_saturation_asymptotics`: complete two-part
  sparse saturation characterization for quasi-finite families.

## Source correspondence

- `main.tex` (`arXiv:2401.10847`), Theorem `\label{quasfinfam}`:
  - Claim 7 (lines 1366–1376): `classify_blueprint_qfConstructedFamily`.
  - Induction $S_r''' = S_r'$ (line 1378):
    `effectiveResidues_blueprintResidues_qfConstructedFamily`.
  - Theorem `\label{quasfinfam}` part 2 (lines 199–215, 1358–1380):
    `quasi_finite_family_asymptotics_part_two`.
  - Combined Theorem `\label{quasfinfam}` parts 1 and 2 (lines 179–218):
    `quasi_finite_family_saturation_asymptotics`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

/-! ### Tree Leaf, Acyclic Bridge, and Component Decomposition Helpers -/

section Helpers

/-- Membership in `(G.connectedComponentMk v).supp` is equivalent to `G.Reachable v z`. -/
private lemma mem_supp_mk_iff {V : Type*} {G : SimpleGraph V} {v z : V} :
    z ∈ (G.connectedComponentMk v).supp ↔ G.Reachable v z :=
  ⟨fun h ↦ (ConnectedComponent.eq.mp h).symm, fun h ↦ ConnectedComponent.eq.mpr h.symm⟩

/-- Connected component supports are closed under `G.Reachable`. -/
private lemma mem_supp_of_reachable {V : Type*} {G : SimpleGraph V}
    {K : G.ConnectedComponent} {x y : V} (hx : x ∈ K.supp) (hxy : G.Reachable x y) :
    y ∈ K.supp :=
  (ConnectedComponent.eq.mpr hxy.symm).trans hx

/-- Every finite tree `T` on `Fin q` has a leaf vertex `ℓ` with at most one neighbor. -/
private lemma exists_leaf_of_isTree {q : ℕ} {T : SimpleGraph (Fin q)}
    (hT : T.IsTree) :
    ∃ ℓ : Fin q, ∀ y₁ y₂ : Fin q, T.Adj ℓ y₁ → T.Adj ℓ y₂ → y₁ = y₂ := by
  classical
  have hex_deg : ∃ ℓ : Fin q, T.degree ℓ ≤ 1 := by
    by_contra hall
    push Not at hall
    have hsum_ge : 2 * q ≤ ∑ v : Fin q, T.degree v := by
      calc
        2 * q = ∑ _ : Fin q, 2 := by
          simp [Finset.sum_const, Fintype.card_fin, mul_comm]
        _ ≤ ∑ v : Fin q, T.degree v := Finset.sum_le_sum fun v _ ↦ hall v
    have hsum_eq : ∑ v : Fin q, T.degree v = 2 * T.edgeFinset.card :=
      sum_degrees_eq_twice_card_edges T
    have hedge : T.edgeFinset.card + 1 = q := by
      have h1 := hT.ncard_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← coe_edgeFinset,
        Set.ncard_coe_finset] at h1
      exact h1
    omega
  obtain ⟨ℓ, hℓ⟩ := hex_deg
  refine ⟨ℓ, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  have hcard_le : (T.neighborFinset ℓ).card ≤ 1 := hℓ
  exact Finset.card_le_one.mp hcard_le y₁ ((mem_neighborFinset _ _ _).mpr hy₁)
    y₂ ((mem_neighborFinset _ _ _).mpr hy₂)

/-- Adding an edge between two vertices in distinct connected components of an acyclic graph
preserves acyclicity. -/
private lemma isAcyclic_sup_edge_of_not_reachable {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {x y : V} (hnr : ¬ G.Reachable x y) :
    (G ⊔ SimpleGraph.edge x y).IsAcyclic := by
  rw [isAcyclic_iff_free_cycleGraph]
  intro k hk ⟨f⟩
  exact (isAcyclic_iff_free_cycleGraph.mp hG) k hk
    ⟨copyCycleGraphOfSupEdgeNotReachable hnr hk f⟩

/-- Disjoint sum of two acyclic graphs is acyclic. -/
private lemma isAcyclic_sum {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (G₁ ⊕g G₂).IsAcyclic := by
  rw [isAcyclic_iff_free_cycleGraph]
  intro k hk ⟨f⟩
  rcases copy_connected_sum_inl_or_inr (connected_cycleGraph (by omega)) f with
    ⟨f₁, _⟩ | ⟨f₂, _⟩
  · exact (isAcyclic_iff_free_cycleGraph.mp h₁) k hk ⟨f₁⟩
  · exact (isAcyclic_iff_free_cycleGraph.mp h₂) k hk ⟨f₂⟩

/-- Acyclicity is inherited along graph containment `H ⊑ G`. -/
private lemma isAcyclic_of_isContained {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (hsub : H ⊑ G) (hG : G.IsAcyclic) : H.IsAcyclic := by
  obtain ⟨f⟩ := hsub
  rw [isAcyclic_iff_free_cycleGraph]
  intro k hk ⟨c⟩
  exact (isAcyclic_iff_free_cycleGraph.mp hG) k hk ⟨f.comp c⟩

/-- Any finite graph `G` is isomorphic to `(G.induce S) ⊕g (G.induce Sᶜ)` when no edge of `G`
crosses between `S` and `Sᶜ`. -/
private def isoSumInduceComplOfClosed {V : Type*} (G : SimpleGraph V) (S : Set V)
    [DecidablePred (· ∈ S)]
    (hclosed : ∀ {u v : V}, u ∈ S → G.Adj u v → v ∈ S) :
    G ≃g (G.induce S) ⊕g (G.induce Sᶜ) where
  toEquiv := (Equiv.Set.sumCompl S).symm
  map_rel_iff' := by
    intro a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [Equiv.Set.sumCompl_symm_apply_of_mem ha, Equiv.Set.sumCompl_symm_apply_of_mem hb]
    · simp only [Equiv.Set.sumCompl_symm_apply_of_mem ha,
        Equiv.Set.sumCompl_symm_apply_of_notMem hb, sum_adj, false_iff]
      exact fun hadj ↦ hb (hclosed ha hadj)
    · simp only [Equiv.Set.sumCompl_symm_apply_of_notMem ha,
        Equiv.Set.sumCompl_symm_apply_of_mem hb, sum_adj, false_iff]
      exact fun hadj ↦ ha (hclosed hb hadj.symm)
    · simp [Equiv.Set.sumCompl_symm_apply_of_notMem ha,
        Equiv.Set.sumCompl_symm_apply_of_notMem hb]

/-- If every connected component of a finite graph `G` is isomorphic to `T₀`, then `G` is
isomorphic to `replicateGraph k T₀` for some `k : ℕ`. -/
private lemma exists_iso_replicateGraph_of_forall_connectedComponent {V W : Type*} [Finite V]
    (G : SimpleGraph V) (T₀ : SimpleGraph W)
    (hall : ∀ K : G.ConnectedComponent, Nonempty (K.toSimpleGraph ≃g T₀)) :
    ∃ k : ℕ, Nonempty (G ≃g replicateGraph k T₀) := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype G.ConnectedComponent
  let k := Fintype.card G.ConnectedComponent
  let eComp : G.ConnectedComponent ≃ Fin k := Fintype.equivFin G.ConnectedComponent
  have hchoice : ∀ K : G.ConnectedComponent, K.toSimpleGraph ≃g T₀ :=
    fun K ↦ Classical.choice (hall K)
  let toFun : V → Fin k × W := fun v ↦
    let K := G.connectedComponentMk v
    (eComp K, hchoice K ⟨v, ConnectedComponent.connectedComponentMk_mem⟩)
  let invFun : Fin k × W → V := fun ⟨i, w⟩ ↦
    ((hchoice (eComp.symm i)).symm w).1
  have hleft : Function.LeftInverse invFun toFun := fun v ↦ by
    dsimp only [toFun, invFun]
    have hK : eComp.symm (eComp (G.connectedComponentMk v)) = G.connectedComponentMk v :=
      eComp.symm_apply_apply _
    have hcast : ∀ (K₁ K₂ : G.ConnectedComponent) (h : K₁ = K₂) (x : K₂.supp),
        ((hchoice K₁).symm (hchoice K₂ x)).1 = x.1 := by
      rintro K₁ _ rfl x
      exact congrArg Subtype.val ((hchoice K₁).symm_apply_apply x)
    exact hcast _ _ hK ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  have hright : Function.RightInverse invFun toFun := fun ⟨i, w⟩ ↦ by
    dsimp only [toFun, invFun]
    set K := eComp.symm i
    set x := (hchoice K).symm w
    have hmk : G.connectedComponentMk x.1 = K := x.2
    refine Prod.ext ?_ ?_
    · change eComp (G.connectedComponentMk x.1) = i
      rw [hmk]; exact eComp.apply_symm_apply i
    · dsimp only
      have hcast : ∀ (K₁ K₂ : G.ConnectedComponent) (h : K₁ = K₂) (z : V)
          (hz₁ : z ∈ K₁.supp) (hz₂ : z ∈ K₂.supp),
          hchoice K₁ ⟨z, hz₁⟩ = hchoice K₂ ⟨z, hz₂⟩ := by
        rintro K₁ _ rfl _ _ _; rfl
      rw [hcast _ K hmk x.1 ConnectedComponent.connectedComponentMk_mem x.2]
      exact (hchoice K).apply_symm_apply w
  refine ⟨k, ⟨{
    toEquiv := ⟨toFun, invFun, hleft, hright⟩
    map_rel_iff' := by
      intro a b
      change (toFun a).1 = (toFun b).1 ∧ T₀.Adj (toFun a).2 (toFun b).2 ↔ G.Adj a b
      have hcast : ∀ (K₁ K₂ : G.ConnectedComponent) (h : K₁ = K₂) (z : V)
          (hz₁ : z ∈ K₁.supp) (hz₂ : z ∈ K₂.supp),
          hchoice K₁ ⟨z, hz₁⟩ = hchoice K₂ ⟨z, hz₂⟩ := by
        rintro K₁ _ rfl _ _ _; rfl
      constructor
      · rintro ⟨hi, hadj⟩
        have hKeq : G.connectedComponentMk a = G.connectedComponentMk b :=
          eComp.injective hi
        let Ka := G.connectedComponentMk a
        have hb_in : b ∈ Ka.supp := hKeq.symm
        dsimp only [toFun] at hadj
        rw [hcast _ Ka hKeq.symm b ConnectedComponent.connectedComponentMk_mem hb_in] at hadj
        exact (hchoice Ka).map_rel_iff.mp hadj
      · intro hadj
        have hKeq : G.connectedComponentMk a = G.connectedComponentMk b :=
          ConnectedComponent.connectedComponentMk_eq_of_adj hadj
        refine ⟨congrArg eComp hKeq, ?_⟩
        let Ka := G.connectedComponentMk a
        have hb_in : b ∈ Ka.supp := hKeq.symm
        dsimp only [toFun]
        rw [hcast _ Ka hKeq.symm b ConnectedComponent.connectedComponentMk_mem hb_in]
        exact (hchoice Ka).map_rel_iff.mpr hadj }⟩⟩

/-- Every `i`-th copy of a connected graph `T` in `H ⊕g replicateGraph m T` forms a connected
component whose `toSimpleGraph` is isomorphic to `T`. -/
private lemma connectedComponent_inr_iso {U W : Type*} {H : SimpleGraph U}
    {T : SimpleGraph W} (hT : T.Connected) {m : ℕ} (i : Fin m) (w₀ : W) :
    let G := H ⊕g replicateGraph m T
    let K := G.connectedComponentMk (Sum.inr (i, w₀))
    (∀ z : U ⊕ (Fin m × W), z ∈ K.supp ↔ ∃ w : W, z = Sum.inr (i, w)) ∧
      Nonempty (K.toSimpleGraph ≃g T) := by
  intro G K
  have hsupp : ∀ z : U ⊕ (Fin m × W), z ∈ K.supp ↔ ∃ w : W, z = Sum.inr (i, w) := by
    intro z
    rw [mem_supp_mk_iff]
    constructor
    · rintro ⟨p⟩
      have hwalk : ∀ {a b : U ⊕ (Fin m × W)} (q : G.Walk a b),
          (∃ w, a = Sum.inr (i, w)) → ∃ w, b = Sum.inr (i, w) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y _ hadj _ ih =>
          rintro ⟨wx, rfl⟩
          cases y with
          | inl u => exact absurd hadj (by simp [G])
          | inr jwy =>
            rcases jwy with ⟨j, wy⟩
            have hj : i = j := (replicateGraph_adj.mp (sum_adj_inr.mp hadj)).1
            subst hj
            exact ih ⟨wy, rfl⟩
      exact hwalk p ⟨w₀, rfl⟩
    · rintro ⟨w, rfl⟩
      exact (hT w₀ w).map (sumReplicateCopyEmb H T m i).toHom
  refine ⟨hsupp, ?_⟩
  let invFun : W → K.supp := fun w ↦ ⟨Sum.inr (i, w), (hsupp _).mpr ⟨w, rfl⟩⟩
  have hsurj : Function.Surjective invFun := by
    rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (hsupp z).mp hz
    exact ⟨w, rfl⟩
  have hinj : Function.Injective invFun := fun w₁ w₂ h ↦
    (Prod.mk.inj (Sum.inr.inj (congrArg Subtype.val h))).2
  let eqv : W ≃ K.supp := Equiv.ofBijective invFun ⟨hinj, hsurj⟩
  have hiso : T ≃g K.toSimpleGraph :=
    { toEquiv := eqv
      map_rel_iff' := fun {w₁ w₂} ↦ by
        change G.Adj (Sum.inr (i, w₁)) (Sum.inr (i, w₂)) ↔ T.Adj w₁ w₂
        simp [G] }
  exact ⟨hiso.symm⟩

end Helpers

/-! ### Unique Cycle Component and Bridge Type-1 Extraction -/

section CycleComponentExtraction

/-- In any `(qfConstructedFamily S)`-free graph `G`, a copy `f₀` of `cycleGraph (qfCycleLen r C)`
(`1 ≤ r`, `C ∈ effectiveResidues S r`) is an induced connected component `K₀` of `G`, and every
copy `f'` of `cycleGraph (qfCycleLen r' C')` (`1 ≤ r'`, `C' ∈ effectiveResidues S r'`) in `G`
forces `(r', C') = (r, C)` and `Set.range f' = K₀.supp`. -/
private lemma cycle_component_rigidity {S : ∀ r : ℕ, Set (ZMod r)} {V : Type*}
    {G : SimpleGraph V} (hfree : FamilyFree (qfConstructedFamily S) G)
    {r : ℕ} (hr : 1 ≤ r) {C : ZMod r} (hC : C ∈ effectiveResidues S r)
    (f₀ : (cycleGraph (qfCycleLen r C)).Copy G) :
    let k₀ := qfCycleLen r C
    have hk₀ : 3 ≤ k₀ := three_le_qfCycleLen r C
    let K₀ := G.connectedComponentMk (f₀ ⟨0, by omega⟩)
    (∀ a b : Fin k₀, G.Adj (f₀ a) (f₀ b) → (cycleGraph k₀).Adj a b) ∧
    K₀.supp = Set.range f₀ ∧
    Nonempty (K₀.toSimpleGraph ≃g cycleGraph k₀) ∧
    (∀ {r' : ℕ}, 1 ≤ r' → ∀ {C' : ZMod r'}, C' ∈ effectiveResidues S r' →
      ∀ f' : (cycleGraph (qfCycleLen r' C')).Copy G,
        (⟨r', C'⟩ : Σ q : ℕ, ZMod q) = ⟨r, C⟩ ∧ Set.range f' = K₀.supp) := by
  let k₀ := qfCycleLen r C
  have hk₀ : 3 ≤ k₀ := three_le_qfCycleLen r C
  let K₀ := G.connectedComponentMk (f₀ ⟨0, by omega⟩)
  -- 1. `f₀` is induced (no chords, otherwise Type 2 embeds into `G`).
  have hind : ∀ a b : Fin k₀, G.Adj (f₀ a) (f₀ b) → (cycleGraph k₀).Adj a b := by
    intro a b hadj
    by_contra hnadj
    obtain ⟨hne, hsub⟩ := chorded_cycleGraph_isContained_of_not_induced f₀ hadj
    have hmem : (⟨k₀, cycleGraph k₀ ⊔ SimpleGraph.edge a b⟩ : Σ m, SimpleGraph (Fin m)) ∈
        qfConstructedFamily S :=
      mem_qfConstructedFamily_iff.mpr
        ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inr (Or.inl ⟨a, b, hne, hnadj, rfl⟩))⟩
    exact (familyFree_iff.mp hfree) _ hmem hsub
  -- 2. `Set.range f₀` is closed under `G.Adj` (otherwise Type 3 embeds into `G`).
  have hclosed : ∀ (a : Fin k₀) (y : V), G.Adj (f₀ a) y → y ∈ Set.range f₀ := by
    intro a y hadj
    by_contra hnot
    have hsub := cyclePendant_isContained_of_adj_notMem (by omega : 1 ≤ k₀) f₀ hnot hadj
    have hmem : (⟨k₀ + 1, cyclePendant k₀⟩ : Σ m, SimpleGraph (Fin m)) ∈
        qfConstructedFamily S :=
      mem_qfConstructedFamily_iff.mpr
        ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    exact (familyFree_iff.mp hfree) _ hmem hsub
  -- 3. `K₀.supp = Set.range f₀` and `K₀.toSimpleGraph ≃g cycleGraph k₀`.
  have hsupp_eq : K₀.supp = Set.range f₀ := by
    ext z
    rw [mem_supp_mk_iff]
    constructor
    · rintro ⟨p⟩
      have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ Set.range f₀ → y ∈ Set.range f₀ := by
        intro x y q
        induction q with
        | nil => exact id
        | cons hadj _ ih =>
          rintro ⟨a, rfl⟩
          exact ih (hclosed a _ hadj)
      exact hwalk p ⟨⟨0, by omega⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (connected_cycleGraph (by omega : 1 ≤ k₀) ⟨0, by omega⟩ a).map f₀.toHom
  let toK₀ : Fin k₀ → K₀.supp := fun a ↦ ⟨f₀ a, hsupp_eq.symm ▸ ⟨a, rfl⟩⟩
  have htoK₀_bij : Function.Bijective toK₀ :=
    ⟨fun a b h ↦ f₀.injective (congrArg Subtype.val h), fun ⟨z, hz⟩ ↦ by
      rw [hsupp_eq] at hz
      obtain ⟨a, rfl⟩ := hz
      exact ⟨a, rfl⟩⟩
  let isoK₀ : cycleGraph k₀ ≃g K₀.toSimpleGraph :=
    { toEquiv := Equiv.ofBijective toK₀ htoK₀_bij
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ hind a b h, fun h ↦ f₀.toHom.map_rel h⟩ }
  -- 4. Uniqueness of `(r', C')` and range `K₀.supp` for any cycle copy `f'`.
  refine ⟨hind, hsupp_eq, ⟨isoK₀.symm⟩, ?_⟩
  intro r' hr' C' hC' f'
  let k' := qfCycleLen r' C'
  have hk' : 3 ≤ k' := three_le_qfCycleLen r' C'
  -- First show `Set.range f'` cannot be disjoint from `Set.range f₀` (else Type 4 embeds into `G`).
  have hnot_disj : ¬ Disjoint (Set.range f₀) (Set.range f') := by
    intro hdisj
    let gSum : Fin k₀ ⊕ Fin k' → V := Sum.elim f₀ f'
    have hg_inj : Function.Injective gSum := by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (f₀.injective h)
      · exact absurd (Set.disjoint_left.mp hdisj ⟨a, rfl⟩ ⟨b, h.symm⟩) id
      · exact absurd (Set.disjoint_left.mp hdisj ⟨b, rfl⟩ ⟨a, h⟩) id
      · exact congrArg Sum.inr (f'.injective h)
    have hg_hom : ∀ {p q : Fin k₀ ⊕ Fin k'},
        (cycleGraph k₀ ⊕g cycleGraph k').Adj p q → G.Adj (gSum p) (gSum q) := by
      rintro (a | a) (b | b) hpq
      · exact f₀.toHom.map_rel (sum_adj_inl.mp hpq)
      · exact absurd hpq (by simp)
      · exact absurd hpq (by simp)
      · exact f'.toHom.map_rel (sum_adj_inr.mp hpq)
    have hsub : (cycleGraph k₀ ⊕g cycleGraph k').map finSumFinEquiv.toEmbedding ⊑ G :=
      (Iso.map finSumFinEquiv _).symm.isContained.trans ⟨⟨⟨gSum, hg_hom⟩, hg_inj⟩⟩
    have hmem : (⟨k₀ + k',
        (cycleGraph k₀ ⊕g cycleGraph k').map finSumFinEquiv.toEmbedding⟩ :
        Σ m, SimpleGraph (Fin m)) ∈ qfConstructedFamily S :=
      mem_qfConstructedFamily_iff.mpr
        ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inr (Or.inr (Or.inr ⟨r', hr', C', hC', rfl⟩)))⟩
    exact (familyFree_iff.mp hfree) _ hmem hsub
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨z₀, hz₀_0, b₀, rfl⟩ := hnot_disj
  rw [← hsupp_eq] at hz₀_0
  -- Since `cycleGraph k'` is connected and `f' b₀ ∈ K₀.supp`, all of `Set.range f'` lies in `K₀`.
  have hf'_in : ∀ b : Fin k', f' b ∈ K₀.supp := by
    intro b
    have hreach : G.Reachable (f' b₀) (f' b) :=
      (connected_cycleGraph (by omega : 1 ≤ k') b₀ b).map f'.toHom
    exact mem_supp_of_reachable hz₀_0 hreach
  let f'ToK₀ : (cycleGraph k').Copy K₀.toSimpleGraph :=
    ⟨⟨fun b ↦ ⟨f' b, hf'_in b⟩, fun hab ↦ f'.toHom.map_rel hab⟩,
     fun a b h ↦ f'.injective (congrArg Subtype.val h)⟩
  let f'ToCyc : (cycleGraph k').Copy (cycleGraph k₀) := isoK₀.symm.toCopy.comp f'ToK₀
  obtain ⟨hsurj, hk'_eq, _⟩ := copy_cycleGraph_surjective_and_induced hk' hk₀ f'ToCyc
  refine ⟨qfCycleLen_inj hr' hk'_eq, ?_⟩
  ext z
  constructor
  · rintro ⟨b, rfl⟩
    exact hf'_in b
  · intro hz
    obtain ⟨b, hb⟩ := hsurj (isoK₀.symm ⟨z, hz⟩)
    refine ⟨b, ?_⟩
    have hb' : isoK₀ (f'ToCyc b) = ⟨z, hz⟩ := by
      rw [hb, isoK₀.apply_symm_apply]
    have hval : (f'ToK₀ b).1 = z := by
      have h1 : isoK₀ (isoK₀.symm (f'ToK₀ b)) = ⟨z, hz⟩ := hb'
      rw [isoK₀.apply_symm_apply] at h1
      exact congrArg Subtype.val h1
    exact hval

/-- In a `(qfConstructedFamily S)`-saturated graph `G` with cycle component `K₀` for `(r, C)`,
adding an edge `s(x, y)` between two distinct connected components `K_x ≠ K_y` both distinct from
`K₀` forces a graph `H_r ∈ qfFamily r` to embed into `(K_x ⊕g K_y) ⊔ edge (inl x) (inr y)` via a
copy hitting `Sum.inl x`. -/
private lemma exists_mem_qfFamily_copy_component_pair_sup_edge
    {S : ∀ r : ℕ, Set (ZMod r)} {V : Type*} {G : SimpleGraph V}
    (hsat : IsFamilySaturated (qfConstructedFamily S) G)
    {r : ℕ} (hr : 1 ≤ r) {C : ZMod r} (hC : C ∈ effectiveResidues S r)
    (f₀ : (cycleGraph (qfCycleLen r C)).Copy G)
    {x y : V} (hnr : ¬ G.Reachable x y)
    (hx_not : x ∉ (G.connectedComponentMk (f₀ ⟨0, by
      exact lt_of_lt_of_le (by decide) (three_le_qfCycleLen r C)⟩)).supp)
    (hy_not : y ∉ (G.connectedComponentMk (f₀ ⟨0, by
      exact lt_of_lt_of_le (by decide) (three_le_qfCycleLen r C)⟩)).supp) :
    let K_x := G.connectedComponentMk x
    let K_y := G.connectedComponentMk y
    ∃ H_r ∈ qfFamily r,
      ∃ h : H_r.2.Copy ((K_x.toSimpleGraph ⊕g K_y.toSimpleGraph) ⊔
        SimpleGraph.edge (Sum.inl ⟨x, ConnectedComponent.connectedComponentMk_mem⟩)
          (Sum.inr ⟨y, ConnectedComponent.connectedComponentMk_mem⟩)),
      ∃ p₀ : Fin H_r.1, h p₀ = Sum.inl ⟨x, ConnectedComponent.connectedComponentMk_mem⟩ := by
  let k₀ := qfCycleLen r C
  have hk₀ : 3 ≤ k₀ := three_le_qfCycleLen r C
  let K₀ := G.connectedComponentMk (f₀ ⟨0, by omega⟩)
  change x ∉ K₀.supp at hx_not
  change y ∉ K₀.supp at hy_not
  obtain ⟨_, hK₀_supp, _, huniq⟩ := cycle_component_rigidity hsat.familyFree hr hC f₀
  have hxy_ne : x ≠ y := fun h ↦ hnr (h ▸ Reachable.refl x)
  have hxy_nadj : ¬ G.Adj x y := fun h ↦ hnr h.reachable
  have hnf := hsat.not_familyFree_sup_edge hxy_ne hxy_nadj
  rw [familyFree_iff] at hnf
  push Not at hnf
  obtain ⟨F, hF, ⟨g⟩⟩ := hnf
  rw [mem_qfConstructedFamily_iff] at hF
  obtain ⟨r', hr', C', hC', hcell⟩ := hF
  -- Force `(r', C') = (r, C)` via the cycle copy inside `F`.
  obtain ⟨c₀⟩ := cycleGraph_isContained_of_mem_qfCycleCell hcell
  have hk' : 3 ≤ qfCycleLen r' C' := three_le_qfCycleLen r' C'
  let f'G := copyCycleGraphOfSupEdgeNotReachable hnr hk' (g.comp c₀)
  obtain ⟨hpair_eq, _⟩ := huniq hr' hC' f'G
  have hr_eq : r' = r := congrArg Sigma.fst hpair_eq
  subst r'
  have hC_eq : C' = C := eq_of_heq (Sigma.mk.inj hpair_eq).2
  subst C'
  -- Helper: any vertex in `K₀.supp` has NO incident `SimpleGraph.edge x y` edge!
  have hno_bridge_on_K₀ : ∀ {a b : V}, a ∈ K₀.supp →
      (G ⊔ SimpleGraph.edge x y).Adj a b → G.Adj a b := by
    intro a b ha hsup
    rcases hsup with hadj | hedge
    · exact hadj
    · exfalso
      rw [edge_adj] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx_not ha
      · exact hy_not ha
  -- Rule out Types 2, 3, and 4 in `qfCycleCell S r C`.
  rw [mem_qfCycleCell_iff] at hcell
  rcases hcell with
    ⟨H_r, hHr, rfl⟩ | ⟨u, v, huv_ne, hnadj_uv, rfl⟩ | rfl | ⟨r'', hr'', C'', hC'', rfl⟩
  · -- Type 1: `cycleGraph k₀ ⊕g H_r.2`!
    let gSum : (cycleGraph k₀ ⊕g H_r.2).Copy (G ⊔ SimpleGraph.edge x y) :=
      g.comp (Iso.map finSumFinEquiv (cycleGraph k₀ ⊕g H_r.2)).toCopy
    let gL_sup : (cycleGraph k₀).Copy (G ⊔ SimpleGraph.edge x y) :=
      gSum.comp Embedding.sumInl.toCopy
    let gR_sup : H_r.2.Copy (G ⊔ SimpleGraph.edge x y) :=
      gSum.comp Embedding.sumInr.toCopy
    -- `gR_sup` MUST use `SimpleGraph.edge x y`, otherwise all of `gSum` lies in `G`.
    have huses_xy : ∃ p q : Fin H_r.1, H_r.2.Adj p q ∧ ¬ G.Adj (gR_sup p) (gR_sup q) := by
      by_contra hallG
      push Not at hallG
      have hg_in_G : ∀ p q : Fin k₀ ⊕ Fin H_r.1,
          (cycleGraph k₀ ⊕g H_r.2).Adj p q → G.Adj (gSum p) (gSum q) := by
        rintro (a | a) (b | b) hpq
        · exact copy_cycleGraph_of_sup_edge_not_reachable hnr hk₀ gL_sup a b (sum_adj_inl.mp hpq)
        · exact absurd hpq (by simp)
        · exact absurd hpq (by simp)
        · exact hallG a b (sum_adj_inr.mp hpq)
      have hsubG : (cycleGraph k₀ ⊕g H_r.2).map finSumFinEquiv.toEmbedding ⊑ G :=
        (Iso.map finSumFinEquiv _).symm.isContained.trans ⟨⟨⟨gSum, @hg_in_G⟩, gSum.injective⟩⟩
      have hmem : (⟨k₀ + H_r.1,
          (cycleGraph k₀ ⊕g H_r.2).map finSumFinEquiv.toEmbedding⟩ :
          Σ m, SimpleGraph (Fin m)) ∈ qfConstructedFamily S :=
        mem_qfConstructedFamily_iff.mpr
          ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inl ⟨H_r, hHr, rfl⟩)⟩
      exact (familyFree_iff.mp hsat.familyFree) _ hmem hsubG
    obtain ⟨p₁, q₁, hpq₁, hnotG₁⟩ := huses_xy
    have hpq_sup : (G ⊔ SimpleGraph.edge x y).Adj (gR_sup p₁) (gR_sup q₁) :=
      gR_sup.toHom.map_rel hpq₁
    have hit_x : ∃ p₀ : Fin H_r.1, gR_sup p₀ = x := by
      rcases hpq_sup with hadjG | hedge
      · exact absurd hadjG hnotG₁
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨hp, _⟩ | ⟨_, hq⟩
        · exact ⟨p₁, hp⟩
        · exact ⟨q₁, hq⟩
    obtain ⟨p₀, hp₀x⟩ := hit_x
    -- Every vertex of `H_r.2` is reachable from `p₀`, hence lands in `K_x.supp ∪ K_y.supp`.
    let K_x := G.connectedComponentMk x
    let K_y := G.connectedComponentMk y
    have hland : ∀ p : Fin H_r.1, gR_sup p ∈ K_x.supp ∨ gR_sup p ∈ K_y.supp := by
      intro p
      have hreach_sup : (G ⊔ SimpleGraph.edge x y).Reachable x (gR_sup p) := by
        have hr0 : (G ⊔ SimpleGraph.edge x y).Reachable (gR_sup p₀) (gR_sup p) :=
          (connected_of_mem_qfFamily hr hHr p₀ p).map gR_sup.toHom
        rwa [hp₀x] at hr0
      rcases hreach_sup with ⟨w⟩
      have hwalk : ∀ {u v : V} (q : (G ⊔ SimpleGraph.edge x y).Walk u v),
          (u ∈ K_x.supp ∨ u ∈ K_y.supp) → (v ∈ K_x.supp ∨ v ∈ K_y.supp) := by
        intro u v q
        induction q with
        | nil => exact id
        | @cons a b _ hadj _ ih =>
          intro ha
          apply ih
          rcases hadj with hadjG | hedge
          · rcases ha with hax | hay
            · exact Or.inl (mem_supp_of_reachable hax hadjG.reachable)
            · exact Or.inr (mem_supp_of_reachable hay hadjG.reachable)
          · rw [edge_adj] at hedge
            rcases hedge.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inr ConnectedComponent.connectedComponentMk_mem
            · exact Or.inl ConnectedComponent.connectedComponentMk_mem
      exact hwalk w (Or.inl ConnectedComponent.connectedComponentMk_mem)
    -- Map `gR_sup` into `(K_x.toSimpleGraph ⊕g K_y.toSimpleGraph) ⊔ edge (inl x) (inr y)`.
    classical
    let toPair : Fin H_r.1 → K_x.supp ⊕ K_y.supp := fun p ↦
      if hpx : gR_sup p ∈ K_x.supp then Sum.inl ⟨gR_sup p, hpx⟩
      else Sum.inr ⟨gR_sup p, (hland p).resolve_left hpx⟩
    have htoPair_inj : Function.Injective toPair := by
      intro a b hab
      by_cases hax : gR_sup a ∈ K_x.supp <;> by_cases hbx : gR_sup b ∈ K_x.supp <;>
        simp only [toPair, hax, hbx, ↓reduceDIte] at hab
      · exact gR_sup.injective (congrArg Subtype.val (Sum.inl.inj hab))
      · exact absurd hab Sum.inl_ne_inr
      · exact absurd hab Sum.inr_ne_inl
      · exact gR_sup.injective (congrArg Subtype.val (Sum.inr.inj hab))
    let x' : K_x.supp := ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
    let y' : K_y.supp := ⟨y, ConnectedComponent.connectedComponentMk_mem⟩
    have htoPair_hom : ∀ {a b : Fin H_r.1}, H_r.2.Adj a b →
        ((K_x.toSimpleGraph ⊕g K_y.toSimpleGraph) ⊔
          SimpleGraph.edge (Sum.inl x') (Sum.inr y')).Adj (toPair a) (toPair b) := by
      intro a b hab
      have hsup : (G ⊔ SimpleGraph.edge x y).Adj (gR_sup a) (gR_sup b) :=
        gR_sup.toHom.map_rel hab
      dsimp only [toPair]
      rcases hsup with hadjG | hedge
      · by_cases hax : gR_sup a ∈ K_x.supp <;> by_cases hbx : gR_sup b ∈ K_x.supp <;>
          simp only [hax, hbx, ↓reduceDIte]
        · exact Or.inl (sum_adj_inl.mpr hadjG)
        · exact absurd (mem_supp_of_reachable hax hadjG.reachable) hbx
        · exact absurd (mem_supp_of_reachable hbx hadjG.symm.reachable) hax
        · exact Or.inl (sum_adj_inr.mpr hadjG)
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
        · have hax : gR_sup a ∈ K_x.supp := congrArg G.connectedComponentMk ha_eq
          have hby_not : gR_sup b ∉ K_x.supp := fun hbx ↦
            hnr (mem_supp_mk_iff.mp (hb_eq ▸ hbx : y ∈ K_x.supp))
          simp only [hax, hby_not, ↓reduceDIte]
          refine Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨?_, ?_⟩, Sum.inl_ne_inr⟩)
          · exact congrArg Sum.inl (Subtype.ext ha_eq)
          · exact congrArg Sum.inr (Subtype.ext hb_eq)
        · have hay_not : gR_sup a ∉ K_x.supp := fun hax ↦
            hnr (mem_supp_mk_iff.mp (ha_eq ▸ hax : y ∈ K_x.supp))
          have hbx : gR_sup b ∈ K_x.supp := congrArg G.connectedComponentMk hb_eq
          simp only [hay_not, hbx, ↓reduceDIte]
          refine Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨?_, ?_⟩, Sum.inr_ne_inl⟩)
          · exact congrArg Sum.inr (Subtype.ext ha_eq)
          · exact congrArg Sum.inl (Subtype.ext hb_eq)
    have htoPair_p0 : toPair p₀ = Sum.inl x' := by
      dsimp only [toPair]
      have hp0x_in : gR_sup p₀ ∈ K_x.supp := congrArg G.connectedComponentMk hp₀x
      simp only [hp0x_in, ↓reduceDIte]
      exact congrArg Sum.inl (Subtype.ext hp₀x)
    exact ⟨H_r, hHr, ⟨⟨toPair, htoPair_hom⟩, htoPair_inj⟩, p₀, htoPair_p0⟩
  · -- Type 2: impossible because `Set.range g = K₀.supp`, which avoids `x` and `y`.
    exfalso
    let gCyc_sup : (cycleGraph k₀).Copy (G ⊔ SimpleGraph.edge x y) :=
      ⟨⟨g, fun hab ↦ g.toHom.map_rel (Or.inl hab)⟩, g.injective⟩
    let gCyc_G := copyCycleGraphOfSupEdgeNotReachable hnr hk₀ gCyc_sup
    obtain ⟨_, hrange_eq⟩ := huniq hr hC gCyc_G
    have hgG : ∀ {a b : Fin k₀}, (cycleGraph k₀ ⊔ SimpleGraph.edge u v).Adj a b →
        G.Adj (g a) (g b) := by
      intro a b hab
      have ha_in : g a ∈ K₀.supp := hrange_eq ▸ ⟨a, rfl⟩
      exact hno_bridge_on_K₀ ha_in (g.toHom.map_rel hab)
    have hmem : (⟨k₀, cycleGraph k₀ ⊔ SimpleGraph.edge u v⟩ : Σ m, SimpleGraph (Fin m)) ∈
        qfConstructedFamily S :=
      mem_qfConstructedFamily_iff.mpr
        ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inr (Or.inl ⟨u, v, huv_ne, hnadj_uv, rfl⟩))⟩
    exact (familyFree_iff.mp hsat.familyFree) _ hmem ⟨⟨⟨g, hgG⟩, g.injective⟩⟩
  · -- Type 3: impossible because the pendant edge has one endpoint in `K₀.supp`, hence lies in `G`.
    exfalso
    have hk1 : 1 ≤ k₀ := by omega
    let gSum : (cyclePendantSum k₀).Copy (G ⊔ SimpleGraph.edge x y) :=
      g.comp (Iso.map finSumFinEquiv (cyclePendantSum k₀)).toCopy
    let gL_sup : (cycleGraph k₀).Copy (G ⊔ SimpleGraph.edge x y) :=
      ⟨⟨fun a ↦ gSum (Sum.inl a), fun {a b} hab ↦ gSum.toHom.map_rel (by
        rw [cyclePendantSum_eq_of_one_le hk1]
        exact Or.inl (sum_adj_inl.mpr hab))⟩,
       fun a b h ↦ Sum.inl.inj (gSum.injective h)⟩
    let gL_G := copyCycleGraphOfSupEdgeNotReachable hnr hk₀ gL_sup
    obtain ⟨_, hrange_eq⟩ := huniq hr hC gL_G
    have hgG : ∀ {p q : Fin k₀ ⊕ Fin 1}, (cyclePendantSum k₀).Adj p q →
        G.Adj (gSum p) (gSum q) := by
      intro p q hpq
      have hpq' := hpq
      rw [cyclePendantSum_eq_of_one_le hk1] at hpq'
      rcases hpq' with hsum | hedge
      · rcases p with a | a <;> rcases q with b | b
        · have ha_in : gSum (Sum.inl a) ∈ K₀.supp := hrange_eq ▸ ⟨a, rfl⟩
          exact hno_bridge_on_K₀ ha_in (gSum.toHom.map_rel hpq)
        · exact absurd hsum (by simp)
        · exact absurd hsum (by simp)
        · exact absurd (sum_adj_inr.mp hsum) id
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h0_in : gSum (Sum.inl ⟨0, hk1⟩) ∈ K₀.supp := hrange_eq ▸ ⟨⟨0, hk1⟩, rfl⟩
          exact hno_bridge_on_K₀ h0_in (gSum.toHom.map_rel hpq)
        · have h0_in : gSum (Sum.inl ⟨0, hk1⟩) ∈ K₀.supp := hrange_eq ▸ ⟨⟨0, hk1⟩, rfl⟩
          exact (hno_bridge_on_K₀ h0_in (gSum.toHom.map_rel hpq.symm)).symm
    have hsubG : cyclePendant k₀ ⊑ G :=
      (Iso.map finSumFinEquiv _).symm.isContained.trans ⟨⟨⟨gSum, hgG⟩, gSum.injective⟩⟩
    have hmem : (⟨k₀ + 1, cyclePendant k₀⟩ : Σ m, SimpleGraph (Fin m)) ∈
        qfConstructedFamily S :=
      mem_qfConstructedFamily_iff.mpr
        ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    exact (familyFree_iff.mp hsat.familyFree) _ hmem hsubG
  · -- Type 4: impossible because both cycles avoid the bridge edge, hence lie in `G`.
    exfalso
    let k'' := qfCycleLen r'' C''
    have hk'' : 3 ≤ k'' := three_le_qfCycleLen r'' C''
    let gSum : (cycleGraph k₀ ⊕g cycleGraph k'').Copy (G ⊔ SimpleGraph.edge x y) :=
      g.comp (Iso.map finSumFinEquiv (cycleGraph k₀ ⊕g cycleGraph k'')).toCopy
    let gL_sup : (cycleGraph k₀).Copy (G ⊔ SimpleGraph.edge x y) :=
      gSum.comp Embedding.sumInl.toCopy
    let gR_sup : (cycleGraph k'').Copy (G ⊔ SimpleGraph.edge x y) :=
      gSum.comp Embedding.sumInr.toCopy
    have hgG : ∀ {p q : Fin k₀ ⊕ Fin k''},
        (cycleGraph k₀ ⊕g cycleGraph k'').Adj p q → G.Adj (gSum p) (gSum q) := by
      rintro (a | a) (b | b) hpq
      · exact copy_cycleGraph_of_sup_edge_not_reachable hnr hk₀ gL_sup a b (sum_adj_inl.mp hpq)
      · exact absurd hpq (by simp)
      · exact absurd hpq (by simp)
      · exact copy_cycleGraph_of_sup_edge_not_reachable hnr hk'' gR_sup a b (sum_adj_inr.mp hpq)
    have hsubG : (cycleGraph k₀ ⊕g cycleGraph k'').map finSumFinEquiv.toEmbedding ⊑ G :=
      (Iso.map finSumFinEquiv _).symm.isContained.trans ⟨⟨⟨gSum, hgG⟩, gSum.injective⟩⟩
    have hmem : (⟨k₀ + k'',
        (cycleGraph k₀ ⊕g cycleGraph k'').map finSumFinEquiv.toEmbedding⟩ :
        Σ m, SimpleGraph (Fin m)) ∈ qfConstructedFamily S :=
      mem_qfConstructedFamily_iff.mpr ⟨r, hr, C, hC,
        mem_qfCycleCell_iff.mpr (Or.inr (Or.inr (Or.inr ⟨r'', hr'', C'', hC'', rfl⟩)))⟩
    exact (familyFree_iff.mp hsat.familyFree) _ hmem hsubG

/-- Local degree-class transfer from `(K ⊕g T₃) ⊔ edge (inl v') (inr ℓ')` into `K` when `ℓ'` has
at most `1` neighbor in `T₃` and `r ∈ {6} ∪ ℤ_{≥ 8}`: if a graph `H_r` satisfying `InQfPrime r`
embeds via `h` with `h p₀ = Sum.inl v'`, then `v'` satisfies the `InQfPrime r` witness condition
inside `K`. -/
private lemma inQfPrime_at_vertex_of_copy_sum_sup_leaf {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {U W U' : Type*} {K : SimpleGraph U} {T₃ : SimpleGraph W}
    {v' : U} {ℓ' : W} (hleaf : ∀ w₁ w₂ : W, T₃.Adj ℓ' w₁ → T₃.Adj ℓ' w₂ → w₁ = w₂)
    {H_r : SimpleGraph U'} (hprime : InQfPrime r H_r)
    (h : H_r.Copy ((K ⊕g T₃) ⊔ SimpleGraph.edge (Sum.inl v') (Sum.inr ℓ')))
    {p₀ : U'} (hp₀ : h p₀ = Sum.inl v') :
    (Even r → ∃ u : U, K.Adj v' u ∧
      ∃ S : Finset U, S.card = r / 2 ∧ ∀ x ∈ S, K.Adj u x) ∧
    (Odd r →
      (∃ u : U, K.Adj v' u ∧ ∃ S : Finset U, S.card = r - 5 ∧ ∀ x ∈ S, K.Adj u x) ∨
      (∃ u w : U, K.Adj v' u ∧ K.Adj u w ∧ w ≠ v' ∧
        (∃ S₁ : Finset U, S₁.card = 3 ∧ ∀ x ∈ S₁, K.Adj u x) ∧
        (∃ S₂ : Finset U, S₂.card = 3 ∧ ∀ x ∈ S₂, K.Adj w x))) := by
  classical
  let Gstar := (K ⊕g T₃) ⊔ SimpleGraph.edge (Sum.inl v') (Sum.inr ℓ')
  -- Key observation 1: `Sum.inr ℓ'` cannot have `≥ 3` distinct neighbors in `Gstar`.
  have hnot_deg3_leaf : ∀ (b : U') (Sb : Finset U'), 3 ≤ Sb.card →
      (∀ z ∈ Sb, H_r.Adj b z) → h b ≠ Sum.inr ℓ' := by
    intro b Sb hcard3 hSadj hb_eq
    -- Map `Sb` injectively via `h` into neighbors of `Sum.inr ℓ'` in `Gstar`.
    let Tset : Finset (U ⊕ W) := Sb.image h
    have hTcard : 3 ≤ Tset.card := by
      have hinj : Function.Injective (h : U' → U ⊕ W) := h.injective
      dsimp only [Tset]
      rwa [Finset.card_image_of_injective Sb hinj]
    have hTadj : ∀ y ∈ Tset, Gstar.Adj (Sum.inr ℓ') y := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hadj : Gstar.Adj (h b) (h z) := h.toHom.map_rel (hSadj z hz)
      rwa [hb_eq] at hadj
    -- Every neighbor of `Sum.inr ℓ'` in `Gstar` is `Sum.inl v'` or `Sum.inr w` with `T₃.Adj ℓ' w`.
    have hTpair : ∀ y₁ ∈ Tset, ∀ y₂ ∈ Tset, ∀ y₃ ∈ Tset,
        y₁ = y₂ ∨ y₂ = y₃ ∨ y₃ = y₁ := by
      intro y₁ hy₁ y₂ hy₂ y₃ hy₃
      have hform : ∀ y ∈ Tset, y = Sum.inl v' ∨ ∃ w : W, y = Sum.inr w ∧ T₃.Adj ℓ' w := by
        intro y hy
        rcases hTadj y hy with hsum | hedge
        · cases y with
          | inl u => exact absurd hsum (by simp)
          | inr w => exact Or.inr ⟨w, rfl, sum_adj_inr.mp hsum⟩
        · rw [edge_adj] at hedge
          rcases hedge.1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 Sum.inr_ne_inl
          · exact Or.inl h2
      rcases hform y₁ hy₁ with rfl | ⟨w₁, rfl, hw₁⟩ <;>
        rcases hform y₂ hy₂ with rfl | ⟨w₂, rfl, hw₂⟩ <;>
        rcases hform y₃ hy₃ with rfl | ⟨w₃, rfl, hw₃⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (congrArg Sum.inr (hleaf w₂ w₃ hw₂ hw₃)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (congrArg Sum.inr (hleaf w₃ w₁ hw₃ hw₁)))
      · exact Or.inl (congrArg Sum.inr (hleaf w₁ w₂ hw₁ hw₂))
      · exact Or.inl (congrArg Sum.inr (hleaf w₁ w₂ hw₁ hw₂))
    -- Pick 3 distinct elements from `Tset` (`3 ≤ Tset.card`), contradiction!
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < Tset.card)
    have hc1 : 2 ≤ (Tset.erase y₁).card := by
      rw [Finset.card_erase_of_mem hy₁]; omega
    obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (by omega : 0 < (Tset.erase y₁).card)
    have hc2 : 1 ≤ ((Tset.erase y₁).erase y₂).card := by
      rw [Finset.card_erase_of_mem hy₂]; omega
    obtain ⟨y₃, hy₃⟩ := Finset.card_pos.mp (by omega : 0 < ((Tset.erase y₁).erase y₂).card)
    have hne32 : y₃ ≠ y₂ := (Finset.mem_erase.mp hy₃).1
    have hy₃_1 : y₃ ∈ Tset.erase y₁ := (Finset.mem_erase.mp hy₃).2
    have hne31 : y₃ ≠ y₁ := (Finset.mem_erase.mp hy₃_1).1
    have hy₃_0 : y₃ ∈ Tset := (Finset.mem_erase.mp hy₃_1).2
    have hne21 : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂).1
    have hy₂_0 : y₂ ∈ Tset := (Finset.mem_erase.mp hy₂).2
    rcases hTpair y₁ hy₁ y₂ hy₂_0 y₃ hy₃_0 with h12 | h23 | h31
    · exact hne21 h12.symm
    · exact hne32 h23.symm
    · exact hne31 h31
  -- Key observation 2: for any `u : U` with `u ≠ v'`, ALL neighbors of `Sum.inl u` in `Gstar`
  -- have the form `Sum.inl z` with `K.Adj u z`!
  have hpush_nbrs : ∀ {b : U'} {u : U}, h b = Sum.inl u → u ≠ v' →
      ∀ (Sb : Finset U'), (∀ z ∈ Sb, H_r.Adj b z) →
        ∃ S' : Finset U, S'.card = Sb.card ∧ ∀ x ∈ S', K.Adj u x := by
    intro b u hbu hu_ne Sb hSadj
    have hinl_all : ∀ z ∈ Sb, ∃ x : U, h z = Sum.inl x ∧ K.Adj u x := by
      intro z hz
      have hadj : Gstar.Adj (Sum.inl u) (h z) := by
        have h1 : Gstar.Adj (h b) (h z) := h.toHom.map_rel (hSadj z hz)
        rwa [hbu] at h1
      rcases hadj with hsum | hedge
      · cases hhz : h z with
        | inl x =>
          rw [hhz] at hsum
          exact ⟨x, rfl, sum_adj_inl.mp hsum⟩
        | inr w =>
          rw [hhz] at hsum
          exact absurd hsum (by simp)
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (Sum.inl.inj h1) hu_ne
        · exact absurd h1 Sum.inl_ne_inr
    let fU : {z // z ∈ Sb} → U := fun z ↦ Classical.choose (hinl_all z.1 z.2)
    have hfU_spec : ∀ z : {z // z ∈ Sb}, h z.1 = Sum.inl (fU z) ∧ K.Adj u (fU z) :=
      fun z ↦ Classical.choose_spec (hinl_all z.1 z.2)
    have hfU_inj : Function.Injective fU := fun z₁ z₂ heq ↦
      Subtype.ext (h.injective (show h z₁.1 = h z₂.1 by
        rw [(hfU_spec z₁).1, (hfU_spec z₂).1, heq]))
    refine ⟨Finset.univ.image fU, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hfU_inj, Finset.card_univ, Fintype.card_coe]
    · intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hfU_spec z).2
  -- Key observation 3: any neighbor `b` of `p₀` (`h p₀ = Sum.inl v'`) with `h b ≠ Sum.inr ℓ'`
  -- satisfies `h b = Sum.inl u` with `K.Adj v' u` and `u ≠ v'`.
  have hp₀_nbr_inl : ∀ {b : U'}, H_r.Adj p₀ b → h b ≠ Sum.inr ℓ' →
      ∃ u : U, h b = Sum.inl u ∧ K.Adj v' u ∧ u ≠ v' := by
    intro b hp0b hne_leaf
    have hadj : Gstar.Adj (Sum.inl v') (h b) := by
      have h1 : Gstar.Adj (h p₀) (h b) := h.toHom.map_rel hp0b
      rwa [hp₀] at h1
    rcases hadj with hsum | hedge
    · cases hhb : h b with
      | inl u =>
        rw [hhb] at hsum
        have hvu : K.Adj v' u := sum_adj_inl.mp hsum
        exact ⟨u, rfl, hvu, (K.ne_of_adj hvu).symm⟩
      | inr w =>
        rw [hhb] at hsum
        exact absurd hsum (by simp)
    · rw [edge_adj] at hedge
      rcases hedge.1 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h2 hne_leaf
      · exact absurd h1 Sum.inl_ne_inr
  refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · -- Even `r ≥ 6`: `r / 2 ≥ 3`.
    have hr6 : 6 ≤ r := by omega
    obtain ⟨b, hp0b, Sb, hSbc, hSba⟩ := (inQfPrime_even_iff heven).mp hprime p₀
    have hne_leaf : h b ≠ Sum.inr ℓ' := hnot_deg3_leaf b Sb (by omega) hSba
    obtain ⟨u, hbu, hvu, hu_ne⟩ := hp₀_nbr_inl hp0b hne_leaf
    obtain ⟨S', hS'c, hS'a⟩ := hpush_nbrs hbu hu_ne Sb hSba
    exact ⟨u, hvu, S', hS'c.trans hSbc, hS'a⟩
  · -- Odd `r ≥ 9`: `r - 5 ≥ 4 ≥ 3`.
    have hr9 : 9 ≤ r := by
      rcases hodd with ⟨k, rfl⟩
      omega
    rcases (inQfPrime_odd_iff hodd).mp hprime p₀ with
      ⟨b, hp0b, Sb, hSbc, hSba⟩ | ⟨b, c, hp0b, hbc, hcp0, ⟨Sb, hSbc, hSba⟩, ⟨Sc, hScc, hSca⟩⟩
    · left
      have hne_leaf : h b ≠ Sum.inr ℓ' := hnot_deg3_leaf b Sb (by omega) hSba
      obtain ⟨u, hbu, hvu, hu_ne⟩ := hp₀_nbr_inl hp0b hne_leaf
      obtain ⟨S', hS'c, hS'a⟩ := hpush_nbrs hbu hu_ne Sb hSba
      exact ⟨u, hvu, S', hS'c.trans hSbc, hS'a⟩
    · right
      have hne_leaf_b : h b ≠ Sum.inr ℓ' := hnot_deg3_leaf b Sb (by omega) hSba
      obtain ⟨u, hbu, hvu, hu_ne⟩ := hp₀_nbr_inl hp0b hne_leaf_b
      -- Since `c` is adjacent to `b` (`h b = Sum.inl u` with `u ≠ v'`), `h c` ALSO lies in `K`!
      have hc_inl : ∃ w : U, h c = Sum.inl w ∧ K.Adj u w := by
        have hadj_bc : Gstar.Adj (Sum.inl u) (h c) := by
          have h1 : Gstar.Adj (h b) (h c) := h.toHom.map_rel hbc
          rwa [hbu] at h1
        rcases hadj_bc with hsum | hedge
        · cases hhc : h c with
          | inl w => rw [hhc] at hsum; exact ⟨w, rfl, sum_adj_inl.mp hsum⟩
          | inr w => rw [hhc] at hsum; exact absurd hsum (by simp)
        · rw [edge_adj] at hedge
          rcases hedge.1 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (Sum.inl.inj h1) hu_ne
          · exact absurd h1 Sum.inl_ne_inr
      obtain ⟨w, hcw, huw⟩ := hc_inl
      have hw_ne : w ≠ v' := fun hwv ↦
        hcp0 (h.injective (show h c = h p₀ by rw [hcw, hp₀, hwv]))
      obtain ⟨S₁, hS1c, hS1a⟩ := hpush_nbrs hbu hu_ne Sb hSba
      obtain ⟨S₂, hS2c, hS2a⟩ := hpush_nbrs hcw hw_ne Sc hSca
      exact ⟨u, w, hvu, huw, hw_ne, ⟨S₁, hS1c.trans hSbc, hS1a⟩, ⟨S₂, hS2c.trans hScc, hS2a⟩⟩

end CycleComponentExtraction

/-! ### Structural Classification of `(qfConstructedFamily S)`-Saturated Blueprints -/

section BlueprintClassification

/-- Every `(qfConstructedFamily S)`-saturated blueprint `(H, T)` (`H : SimpleGraph (Fin m₀)`,
`T : SimpleGraph (Fin q)`) satisfies one of the two alternatives:
1. `H ≃g cycleGraph (qfCycleLen r C) ⊕g replicateGraph k (qfTree r)` and `T ≃g qfTree r` for some
   `r ≥ 1`, `k : ℕ`, and `C ∈ effectiveResidues S r`; or
2. `S r = Set.univ` for some `1 ≤ r ≤ q` (under the small-modulus dichotomy on `S`). -/
theorem classify_blueprint_qfConstructedFamily
    {S : ∀ r : ℕ, Set (ZMod r)}
    (hS_small : ∀ r ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ), S r = ∅ ∨ S r = Set.univ)
    {m₀ q : ℕ} {H : SimpleGraph (Fin m₀)} {T : SimpleGraph (Fin q)}
    (hbp : IsFamilySaturatedBlueprint (qfConstructedFamily S) H T) :
    (∃ (r k : ℕ) (_ : 1 ≤ r) (C : ZMod r),
      C ∈ effectiveResidues S r ∧
      Nonempty (H ≃g cycleGraph (qfCycleLen r C) ⊕g replicateGraph k (qfTree r)) ∧
      Nonempty (T ≃g qfTree r)) ∨
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ q ∧ S r = Set.univ) := by
  obtain ⟨hT, K_thr, hsat_ge⟩ := hbp
  have hne_q : Nonempty (Fin q) := hT.connected.nonempty
  have hq0 : 0 < q := by simpa using Fintype.card_pos_iff.mpr hne_q
  let w₀ : Fin q := ⟨0, hq0⟩
  let m : ℕ := max K_thr 2
  have hm2 : 2 ≤ m := le_max_right _ _
  have hsat : IsFamilySaturated (qfConstructedFamily S) (H ⊕g replicateGraph m T) :=
    hsat_ge m (le_max_left _ _)
  let G := H ⊕g replicateGraph m T
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let u : Fin m₀ ⊕ (Fin m × Fin q) := Sum.inr (i₀, w₀)
  let w : Fin m₀ ⊕ (Fin m × Fin q) := Sum.inr (i₁, w₀)
  obtain ⟨hsupp_u, ⟨isoTu⟩⟩ := connectedComponent_inr_iso (H := H) hT.connected i₀ w₀
  obtain ⟨hsupp_w, ⟨isoTw⟩⟩ := connectedComponent_inr_iso (H := H) hT.connected i₁ w₀
  have hnr_uw : ¬ G.Reachable u w := by
    intro hreach
    have hw_in : w ∈ (G.connectedComponentMk u).supp := mem_supp_mk_iff.mpr hreach
    obtain ⟨y, hy⟩ := (hsupp_u w).mp hw_in
    have hi_eq : i₁ = i₀ := (Prod.mk.inj (Sum.inr.inj hy)).1
    have hval : (i₁ : ℕ) = (i₀ : ℕ) := congrArg Fin.val hi_eq
    simp [i₀, i₁] at hval
  -- Adding edge `s(u, w)` produces a graph in `qfConstructedFamily S`, yielding `(r, C)` and `f₀`.
  have huw_ne : u ≠ w := fun h ↦ hnr_uw (h ▸ Reachable.refl u)
  have huw_nadj : ¬ G.Adj u w := fun h ↦ hnr_uw h.reachable
  have hnf_uw := hsat.not_familyFree_sup_edge huw_ne huw_nadj
  rw [familyFree_iff] at hnf_uw
  push Not at hnf_uw
  obtain ⟨F₀, hF₀, ⟨g₀⟩⟩ := hnf_uw
  rw [mem_qfConstructedFamily_iff] at hF₀
  obtain ⟨r, hr, C, hC, hcell₀⟩ := hF₀
  obtain ⟨c₀⟩ := cycleGraph_isContained_of_mem_qfCycleCell hcell₀
  let k₀ := qfCycleLen r C
  have hk₀ : 3 ≤ k₀ := three_le_qfCycleLen r C
  let f₀ : (cycleGraph k₀).Copy G :=
    copyCycleGraphOfSupEdgeNotReachable hnr_uw hk₀ (g₀.comp c₀)
  let K₀ := G.connectedComponentMk (f₀ ⟨0, by omega⟩)
  obtain ⟨_, hK₀_supp, ⟨isoK₀⟩, _⟩ := cycle_component_rigidity hsat.familyFree hr hC f₀
  -- Because `replicateGraph m T` is acyclic, `f₀` (and hence `K₀.supp`) lies inside `Sum.inl`.
  have hf₀_inl : ∃ fH : (cycleGraph k₀).Copy H, ∀ a : Fin k₀, f₀ a = Sum.inl (fH a) := by
    rcases copy_connected_sum_inl_or_inr (connected_cycleGraph (by omega)) f₀ with
      ⟨fH, hfH⟩ | ⟨fR, _⟩
    · exact ⟨fH, hfH⟩
    · exfalso
      exact (isAcyclic_iff_free_cycleGraph.mp (isAcyclic_replicateGraph hT.isAcyclic))
        k₀ hk₀ ⟨fR⟩
  obtain ⟨_, hfH_eq⟩ := hf₀_inl
  have hK₀_in_inl : ∀ z ∈ K₀.supp, ∃ x : Fin m₀, z = Sum.inl x := by
    intro z hz
    rw [hK₀_supp] at hz
    obtain ⟨a, rfl⟩ := hz
    exact ⟨_, hfH_eq a⟩
  have hinr_not_K₀ : ∀ (i : Fin m) (y : Fin q), (Sum.inr (i, y) : Fin m₀ ⊕ _) ∉ K₀.supp := by
    intro i y hmem
    obtain ⟨x, hx⟩ := hK₀_in_inl _ hmem
    exact Sum.inr_ne_inl hx
  -- Split into small `r ∈ {1, 2, 3, 4, 5, 7}` vs large `r ∈ {6} ∪ ℤ_{≥ 8}`.
  by_cases h68 : r = 6 ∨ 8 ≤ r
  · -- Large `r ∈ {6} ∪ ℤ_{≥ 8}`: prove every component `K ≠ K₀` of `G` is isomorphic to `qfTree r`.
    left
    obtain ⟨ℓ₀, hT_leaf⟩ := exists_leaf_of_isTree hT
    have hcomp_iso : ∀ K : G.ConnectedComponent, K ≠ K₀ →
        Nonempty (K.toSimpleGraph ≃g qfTree r) := by
      intro K hK_ne
      -- Pick `i ∈ {i₀, i₁}` so that `T₃ := G.connectedComponentMk (Sum.inr (i, w₀)) ≠ K`.
      have hex_i : ∃ i : Fin m, G.connectedComponentMk (Sum.inr (i, w₀)) ≠ K := by
        by_cases h0 : G.connectedComponentMk (Sum.inr (i₀, w₀)) = K
        · refine ⟨i₁, fun h1 ↦ hnr_uw ?_⟩
          exact ConnectedComponent.eq.mp (h0.trans h1.symm)
        · exact ⟨i₀, h0⟩
      obtain ⟨i, hi_ne⟩ := hex_i
      let T₃ := G.connectedComponentMk (Sum.inr (i, w₀))
      obtain ⟨hsupp_3, _⟩ := connectedComponent_inr_iso (H := H) hT.connected i w₀
      let ℓ : Fin m₀ ⊕ (Fin m × Fin q) := Sum.inr (i, ℓ₀)
      have hℓ_in : ℓ ∈ T₃.supp := (hsupp_3 ℓ).mpr ⟨ℓ₀, rfl⟩
      have hT₃_eq : G.connectedComponentMk ℓ = T₃ := hℓ_in
      have hℓ_not_K₀ : ℓ ∉ K₀.supp := hinr_not_K₀ i ℓ₀
      have hleaf_T₃ : ∀ w₁ w₂ : T₃.supp,
          T₃.toSimpleGraph.Adj ⟨ℓ, hℓ_in⟩ w₁ → T₃.toSimpleGraph.Adj ⟨ℓ, hℓ_in⟩ w₂ → w₁ = w₂ := by
        intro w₁ w₂ hw₁ hw₂
        obtain ⟨y₁, hy₁⟩ := (hsupp_3 w₁.1).mp w₁.2
        obtain ⟨y₂, hy₂⟩ := (hsupp_3 w₂.1).mp w₂.2
        change G.Adj ℓ w₁.1 at hw₁
        change G.Adj ℓ w₂.1 at hw₂
        rw [hy₁, sum_adj_inr, replicateGraph_adj] at hw₁
        rw [hy₂, sum_adj_inr, replicateGraph_adj] at hw₂
        have hy_eq : y₁ = y₂ := hT_leaf y₁ y₂ hw₁.2 hw₂.2
        exact Subtype.ext (hy₁.trans (hy_eq ▸ hy₂.symm))
      -- Show `InQfPrime r K.toSimpleGraph` by probing every `v' : K.supp` with bridge `s(v', ℓ)`.
      have hK_prime : InQfPrime r K.toSimpleGraph := by
        have hwitness : ∀ v' : K.supp,
            (Even r → ∃ u' : K.supp, K.toSimpleGraph.Adj v' u' ∧
              ∃ S' : Finset K.supp, S'.card = r / 2 ∧ ∀ x ∈ S', K.toSimpleGraph.Adj u' x) ∧
            (Odd r →
              (∃ u' : K.supp, K.toSimpleGraph.Adj v' u' ∧
                ∃ S' : Finset K.supp, S'.card = r - 5 ∧ ∀ x ∈ S', K.toSimpleGraph.Adj u' x) ∨
              (∃ u' w' : K.supp, K.toSimpleGraph.Adj v' u' ∧ K.toSimpleGraph.Adj u' w' ∧
                w' ≠ v' ∧
                (∃ S₁ : Finset K.supp, S₁.card = 3 ∧ ∀ x ∈ S₁, K.toSimpleGraph.Adj u' x) ∧
                (∃ S₂ : Finset K.supp, S₂.card = 3 ∧ ∀ x ∈ S₂, K.toSimpleGraph.Adj w' x))) := by
          intro v'
          have hKv : G.connectedComponentMk v'.1 = K := v'.2
          have hnr_vℓ : ¬ G.Reachable v'.1 ℓ := fun hr_vℓ ↦
            hi_ne ((hT₃_eq.symm.trans (ConnectedComponent.eq.mpr hr_vℓ).symm).trans hKv)
          have hv_not_K₀ : v'.1 ∉ K₀.supp := fun hv0 ↦
            hK_ne (hKv.symm.trans hv0)
          obtain ⟨H_r, hHr, hcopy, p₀, hp₀⟩ :=
            exists_mem_qfFamily_copy_component_pair_sup_edge hsat hr hC f₀
              hnr_vℓ hv_not_K₀ hℓ_not_K₀
          -- Transport `hcopy` along `(G.connectedComponentMk v'.1).supp ≃ K.supp` and
          -- `(G.connectedComponentMk ℓ).supp ≃ T₃.supp` without `subst`.
          let mapPair : (G.connectedComponentMk v'.1).supp ⊕ (G.connectedComponentMk ℓ).supp →
              K.supp ⊕ T₃.supp :=
            Sum.map (fun x ↦ ⟨x.1, x.2.trans hKv⟩) (fun y ↦ ⟨y.1, y.2.trans hT₃_eq⟩)
          have hmapPair_inj : Function.Injective mapPair :=
            Sum.map_injective.mpr
              ⟨fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h),
               fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
          let h' : H_r.2.Copy ((K.toSimpleGraph ⊕g T₃.toSimpleGraph) ⊔
              SimpleGraph.edge (Sum.inl v') (Sum.inr ⟨ℓ, hℓ_in⟩)) :=
            ⟨⟨fun p ↦ mapPair (hcopy p), fun {a b} hab ↦ by
              have hrel : (((G.connectedComponentMk v'.1).toSimpleGraph ⊕g
                  (G.connectedComponentMk ℓ).toSimpleGraph) ⊔
                SimpleGraph.edge (Sum.inl ⟨v'.1, ConnectedComponent.connectedComponentMk_mem⟩)
                  (Sum.inr ⟨ℓ, ConnectedComponent.connectedComponentMk_mem⟩)).Adj
                (hcopy a) (hcopy b) := hcopy.toHom.map_rel hab
              rcases hrel with hsum | hedge
              · cases hca : hcopy a with
                | inl xa =>
                  cases hcb : hcopy b with
                  | inl xb =>
                    rw [hca, hcb, sum_adj_inl] at hsum
                    exact Or.inl (sum_adj_inl.mpr (show G.Adj xa.1 xb.1 from hsum))
                  | inr xb => rw [hca, hcb] at hsum; exact absurd hsum (by simp)
                | inr xa =>
                  cases hcb : hcopy b with
                  | inl xb => rw [hca, hcb] at hsum; exact absurd hsum (by simp)
                  | inr xb =>
                    rw [hca, hcb, sum_adj_inr] at hsum
                    exact Or.inl (sum_adj_inr.mpr (show G.Adj xa.1 xb.1 from hsum))
              · rw [edge_adj] at hedge
                refine Or.inr ((edge_adj _ _ _ _).mpr ⟨?_,
                  fun heq ↦ hedge.2 (hmapPair_inj heq)⟩)
                rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨by simp [mapPair, h1], by simp [mapPair, h2]⟩
                · exact Or.inr ⟨by simp [mapPair, h1], by simp [mapPair, h2]⟩⟩,
             fun a b h ↦ hcopy.injective (hmapPair_inj h)⟩
          have hp₀' : h' p₀ = Sum.inl v' := by
            change mapPair (hcopy p₀) = Sum.inl v'
            rw [hp₀]
            rfl
          exact inQfPrime_at_vertex_of_copy_sum_sup_leaf h68 hleaf_T₃
            (inQfPrime_of_mem_qfFamily h68 hHr) h' hp₀'
        rcases Nat.even_or_odd r with heven | hodd
        · exact (inQfPrime_even_iff heven).mpr fun v' ↦ (hwitness v').1 heven
        · exact (inQfPrime_odd_iff hodd).mpr fun v' ↦ (hwitness v').2 hodd
      -- If `IsEmpty (K.toSimpleGraph ≃g qfTree r)`, `K` contains some `H_r ∈ qfFamily r`,
      -- giving Type 1 in `G` and contradicting `hsat.familyFree`!
      by_contra hK_empty_not
      have hK_empty : IsEmpty (K.toSimpleGraph ≃g qfTree r) :=
        not_nonempty_iff.mp hK_empty_not
      obtain ⟨H_r, hHr, ⟨fHr⟩⟩ :=
        exists_mem_qfFamily_isContained_of_inQfPrime_not_iso h68
          K.connected_toSimpleGraph hK_prime hK_empty
      let gSum : Fin k₀ ⊕ Fin H_r.1 → Fin m₀ ⊕ (Fin m × Fin q)
        | Sum.inl a => f₀ a
        | Sum.inr b => (fHr b).1
      have hg_inj : Function.Injective gSum := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (f₀.injective h)
        · exfalso
          dsimp only [gSum] at h
          have ha0 : f₀ a ∈ K₀.supp := hK₀_supp.symm ▸ ⟨a, rfl⟩
          have hbK : (fHr b).1 ∈ K.supp := (fHr b).2
          rw [← h] at hbK
          exact hK_ne (hbK.symm.trans ha0)
        · exfalso
          dsimp only [gSum] at h
          have hb0 : f₀ b ∈ K₀.supp := hK₀_supp.symm ▸ ⟨b, rfl⟩
          have haK : (fHr a).1 ∈ K.supp := (fHr a).2
          rw [h] at haK
          exact hK_ne (haK.symm.trans hb0)
        · exact congrArg Sum.inr (fHr.injective (Subtype.ext h))
      have hg_hom : ∀ {p₁ p₂ : Fin k₀ ⊕ Fin H_r.1},
          (cycleGraph k₀ ⊕g H_r.2).Adj p₁ p₂ → G.Adj (gSum p₁) (gSum p₂) := by
        rintro (a | a) (b | b) hpq
        · exact f₀.toHom.map_rel (sum_adj_inl.mp hpq)
        · exact absurd hpq (by simp)
        · exact absurd hpq (by simp)
        · exact fHr.toHom.map_rel (sum_adj_inr.mp hpq)
      have hsubG : (cycleGraph k₀ ⊕g H_r.2).map finSumFinEquiv.toEmbedding ⊑ G :=
        (Iso.map finSumFinEquiv _).symm.isContained.trans ⟨⟨⟨gSum, hg_hom⟩, hg_inj⟩⟩
      have hmem : (⟨k₀ + H_r.1,
          (cycleGraph k₀ ⊕g H_r.2).map finSumFinEquiv.toEmbedding⟩ :
          Σ n, SimpleGraph (Fin n)) ∈ qfConstructedFamily S :=
        mem_qfConstructedFamily_iff.mpr
          ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inl ⟨H_r, hHr, rfl⟩)⟩
      exact (familyFree_iff.mp hsat.familyFree) _ hmem hsubG
    -- Conclude `T ≃g qfTree r` from component `i₀`!
    have hKu_ne_K₀ : G.connectedComponentMk u ≠ K₀ := fun heq ↦
      hinr_not_K₀ i₀ w₀ heq
    obtain ⟨isoKu_qf⟩ := hcomp_iso (G.connectedComponentMk u) hKu_ne_K₀
    have hT_iso : Nonempty (T ≃g qfTree r) := ⟨isoTu.symm.trans isoKu_qf⟩
    -- Decompose `H` along `A := {x : Fin m₀ | Sum.inl x ∈ K₀.supp}`!
    classical
    let A : Set (Fin m₀) := {x : Fin m₀ | Sum.inl x ∈ K₀.supp}
    have hA_closed : ∀ {a b : Fin m₀}, a ∈ A → H.Adj a b → b ∈ A := by
      intro a b ha hab
      have hadjG : G.Adj (Sum.inl a) (Sum.inl b) := sum_adj_inl.mpr hab
      exact mem_supp_of_reachable ha hadjG.reachable
    let isoHA : H ≃g (H.induce A) ⊕g (H.induce Aᶜ) := isoSumInduceComplOfClosed H A hA_closed
    -- `H.induce A ≃g K₀.toSimpleGraph ≃g cycleGraph k₀`:
    let toK₀A : A → K₀.supp := fun ⟨x, hx⟩ ↦ ⟨Sum.inl x, hx⟩
    have htoK₀A_bij : Function.Bijective toK₀A :=
      ⟨fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)),
       fun ⟨z, hz⟩ ↦ by
        obtain ⟨x, rfl⟩ := hK₀_in_inl z hz
        exact ⟨⟨x, hz⟩, rfl⟩⟩
    let isoIndA : H.induce A ≃g K₀.toSimpleGraph :=
      { toEquiv := Equiv.ofBijective toK₀A htoK₀A_bij
        map_rel_iff' := fun {a b} ↦ by
          change G.Adj (Sum.inl a.1) (Sum.inl b.1) ↔ H.Adj a.1 b.1
          exact sum_adj_inl }
    -- Every connected component `L` of `H.induce Aᶜ` maps isomorphically onto a component
    -- `K_L ≠ K₀` of `G`, hence is isomorphic to `qfTree r`!
    have hAc_comps : ∀ L : (H.induce Aᶜ).ConnectedComponent,
        Nonempty (L.toSimpleGraph ≃g qfTree r) := by
      intro L
      induction L using ConnectedComponent.ind with | h x₀ =>
      let K_L := G.connectedComponentMk (Sum.inl x₀.1)
      have hKL_ne : K_L ≠ K₀ := fun heq ↦ x₀.2 heq
      obtain ⟨isoKL_qf⟩ := hcomp_iso K_L hKL_ne
      -- Show `L.toSimpleGraph ≃g K_L.toSimpleGraph`.
      have hKL_supp : ∀ z : Fin m₀ ⊕ (Fin m × Fin q), z ∈ K_L.supp ↔
          ∃ x : (Aᶜ : Set (Fin m₀)), x ∈ ((H.induce Aᶜ).connectedComponentMk x₀).supp ∧
            z = Sum.inl x.1 := by
        intro z
        rw [mem_supp_mk_iff]
        constructor
        · rintro ⟨p⟩
          have hwalk : ∀ {u' v' : Fin m₀ ⊕ (Fin m × Fin q)} (pw : G.Walk u' v'),
              (∃ x : (Aᶜ : Set (Fin m₀)),
                (H.induce Aᶜ).Reachable x₀ x ∧ u' = Sum.inl x.1) →
              (∃ x : (Aᶜ : Set (Fin m₀)),
                (H.induce Aᶜ).Reachable x₀ x ∧ v' = Sum.inl x.1) := by
            intro u' v' pw
            induction pw with
            | nil => exact id
            | @cons c₁ c₂ _ hadj _ ih =>
              rintro ⟨x₁, hx₁, rfl⟩
              cases c₂ with
              | inr _ => exact absurd hadj (by simp [G])
              | inl y₂ =>
                have hadjH : H.Adj x₁.1 y₂ := sum_adj_inl.mp hadj
                have hy₂_Ac : y₂ ∈ Aᶜ := fun hy₂A ↦ x₁.2 (hA_closed hy₂A hadjH.symm)
                exact ih ⟨⟨y₂, hy₂_Ac⟩, hx₁.trans (Adj.reachable hadjH), rfl⟩
          obtain ⟨x, hx_reach, hz_eq⟩ := hwalk p ⟨x₀, Reachable.refl x₀, rfl⟩
          exact ⟨x, mem_supp_mk_iff.mpr hx_reach, hz_eq⟩
        · rintro ⟨x, hx, rfl⟩
          have hx_reach : (H.induce Aᶜ).Reachable x₀ x := mem_supp_mk_iff.mp hx
          have hreachH : H.Reachable x₀.1 x.1 :=
            hx_reach.map (Embedding.induce (Aᶜ : Set (Fin m₀))).toHom
          exact hreachH.map (Embedding.sumInl (G := H)).toHom
      let toKL : ((H.induce Aᶜ).connectedComponentMk x₀).supp → K_L.supp :=
        fun ⟨x, hx⟩ ↦ ⟨Sum.inl x.1, (hKL_supp _).mpr ⟨x, hx, rfl⟩⟩
      have htoKL_bij : Function.Bijective toKL :=
        ⟨fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦ Subtype.ext (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))),
         fun ⟨z, hz⟩ ↦ by
          obtain ⟨x, hx, rfl⟩ := (hKL_supp z).mp hz
          exact ⟨⟨x, hx⟩, rfl⟩⟩
      let isoL_KL : ((H.induce Aᶜ).connectedComponentMk x₀).toSimpleGraph ≃g K_L.toSimpleGraph :=
        { toEquiv := Equiv.ofBijective toKL htoKL_bij
          map_rel_iff' := fun {a b} ↦ by
            change G.Adj (Sum.inl a.1.1) (Sum.inl b.1.1) ↔ H.Adj a.1.1 b.1.1
            exact sum_adj_inl }
      exact ⟨isoL_KL.trans isoKL_qf⟩
    obtain ⟨k, ⟨isoIndAc⟩⟩ :=
      exists_iso_replicateGraph_of_forall_connectedComponent (H.induce Aᶜ) (qfTree r) hAc_comps
    refine ⟨r, k, hr, C, hC, ?_, hT_iso⟩
    exact ⟨isoHA.trans (SimpleGraph.Iso.sumCongr (isoIndA.trans isoK₀) isoIndAc)⟩
  · -- Small `r ∈ {1, 2, 3, 4, 5, 7}`: prove `1 ≤ r ≤ q` and `S r = Set.univ`.
    right
    have hr_mem : r ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have hSr_univ : S r = Set.univ := by
      rcases hS_small r hr_mem with hempty | huniv
      · exfalso
        have hCS : C ∈ S r := hC.1
        rw [hempty] at hCS
        exact hCS
      · exact huniv
    obtain ⟨H_r, hHr, hcopy, _, _⟩ :=
      exists_mem_qfFamily_copy_component_pair_sup_edge hsat hr hC f₀
        hnr_uw (hinr_not_K₀ i₀ w₀) (hinr_not_K₀ i₁ w₀)
    let Ku := G.connectedComponentMk u
    let Kw := G.connectedComponentMk w
    have hKu_acyc : Ku.toSimpleGraph.IsAcyclic := isoTu.symm.isAcyclic_iff.mp hT.isAcyclic
    have hKw_acyc : Kw.toSimpleGraph.IsAcyclic := isoTw.symm.isAcyclic_iff.mp hT.isAcyclic
    have hsum_acyc : (Ku.toSimpleGraph ⊕g Kw.toSimpleGraph).IsAcyclic :=
      isAcyclic_sum hKu_acyc hKw_acyc
    have hnr_inl_inr : ¬ (Ku.toSimpleGraph ⊕g Kw.toSimpleGraph).Reachable
        (Sum.inl ⟨u, ConnectedComponent.connectedComponentMk_mem⟩)
        (Sum.inr ⟨w, ConnectedComponent.connectedComponentMk_mem⟩) := by
      rintro ⟨p⟩
      have hwalk : ∀ {a b : Ku.supp ⊕ Kw.supp}
          (pw : (Ku.toSimpleGraph ⊕g Kw.toSimpleGraph).Walk a b),
          (∃ x, a = Sum.inl x) → ∃ x, b = Sum.inl x := by
        intro a b pw
        induction pw with
        | nil => exact id
        | @cons c₁ c₂ _ hadj _ ih =>
          rintro ⟨x₁, rfl⟩
          cases c₂ with
          | inl x₂ => exact ih ⟨x₂, rfl⟩
          | inr y₂ => exact absurd hadj (by simp)
      obtain ⟨_, hbad⟩ := hwalk p ⟨_, rfl⟩
      exact Sum.inr_ne_inl hbad
    have htarget_acyc := isAcyclic_sup_edge_of_not_reachable hsum_acyc hnr_inl_inr
    have hHr_acyc : H_r.2.IsAcyclic := isAcyclic_of_isContained ⟨hcopy⟩ htarget_acyc
    have h2r_le : 2 * r ≤ H_r.1 :=
      two_mul_le_of_mem_qfFamily_small_isAcyclic hr h68 hHr hHr_acyc
    -- Bound `H_r.1 ≤ 2 * q` by injectivity of `hcopy` into `Ku.supp ⊕ Kw.supp ≃ Fin q ⊕ Fin q`.
    classical
    have hcard_Ku : Fintype.card Ku.supp = q := by
      have hc := Fintype.card_congr isoTu.toEquiv
      rw [Fintype.card_fin] at hc
      exact hc
    have hcard_Kw : Fintype.card Kw.supp = q := by
      have hc := Fintype.card_congr isoTw.toEquiv
      rw [Fintype.card_fin] at hc
      exact hc
    have hle_2q : H_r.1 ≤ q + q := by
      have h1 := Fintype.card_le_of_injective hcopy hcopy.injective
      rw [Fintype.card_fin, Fintype.card_sum] at h1
      exact h1.trans (Nat.add_le_add hcard_Ku.le hcard_Kw.le)
    exact ⟨r, hr, by omega, hSr_univ⟩

end BlueprintClassification

/-! ### Induction `S'''_r = S'_r` and Main Realizability & Two-Part Theorems -/

section MainTheorems

/-- For every sequence `S : ∀ r : ℕ, Set (ZMod r)` obeying `S r = ∅ ∨ S r = Set.univ` on
`r ∈ {1, 2, 3, 4, 5, 7}` and every `r ≥ 1`, the effective blueprint residue classes of
`qfConstructedFamily S` coincide with `effectiveResidues S r`. -/
theorem effectiveResidues_blueprintResidues_qfConstructedFamily
    (S : ∀ r : ℕ, Set (ZMod r))
    (hS_small : ∀ r ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ), S r = ∅ ∨ S r = Set.univ) :
    ∀ r : ℕ, 1 ≤ r →
      effectiveResidues (blueprintResidues (qfConstructedFamily S)) r = effectiveResidues S r := by
  let ℱ := qfConstructedFamily S
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    have hav_iff : ∀ n : ℕ,
        (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ blueprintResidues ℱ q) ↔
        (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q) :=
      forall_notMem_lt_iff_of_effectiveResidues_eq (fun q hq1 hqr ↦ ih q hqr hq1)
    ext C
    constructor
    · -- `effectiveResidues (blueprintResidues ℱ) r ⊆ effectiveResidues S r`
      rintro ⟨hC_bp, n₀, rfl, hnav_bp⟩
      have hnav_S : ∀ q : ℕ, 1 ≤ q → q < r → (n₀ : ZMod q) ∉ S q :=
        (hav_iff n₀).mp hnav_bp
      refine ⟨?_, n₀, rfl, hnav_S⟩
      obtain ⟨m₀, H, T, hbp, hm₀_eq⟩ := hC_bp
      rcases classify_blueprint_qfConstructedFamily hS_small hbp with
        ⟨r', k, hr', C', hC'_eff, ⟨isoH⟩, ⟨isoT⟩⟩ | ⟨r', hr'1, hr'le, hSr'_univ⟩
      · have hr_eq : r = r' := by
          have hc := Fintype.card_congr isoT.toEquiv
          simpa only [Fintype.card_fin] using hc
        subst r'
        have hm₀_card : m₀ = qfCycleLen r C' + k * r := by
          have hc := Fintype.card_congr isoH.toEquiv
          simpa only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod] using hc
        have hm₀_mod : (m₀ : ZMod r) = C' := by
          rw [hm₀_card, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
            natCast_qfCycleLen hr C']
        have hC_eq : (n₀ : ZMod r) = C' := hm₀_eq.symm.trans hm₀_mod
        rw [hC_eq]
        exact hC'_eff.1
      · -- If `r' < r`, then `n₀` hits `S r' = Set.univ`, contradicting `hnav_S`!
        have hr'_eq : r' = r := by
          by_contra hne_r'
          have hlt : r' < r := by omega
          have hin : (n₀ : ZMod r') ∈ S r' := by rw [hSr'_univ]; trivial
          exact hnav_S r' hr'1 hlt hin
        subst r'
        rw [hSr'_univ]
        trivial
    · -- `effectiveResidues S r ⊆ effectiveResidues (blueprintResidues ℱ) r`
      rintro ⟨hC_S, n₀, hC_eq, hnav_S⟩
      have hC_eff : C ∈ effectiveResidues S r := ⟨hC_S, n₀, hC_eq, hnav_S⟩
      exact ⟨mem_blueprintResidues_qfConstructedFamily hr hC_eff, n₀, hC_eq,
        (hav_iff n₀).mpr hnav_S⟩

/-- The singleton family `{⟨3, cycleGraph 3⟩}` has no saturated blueprints. -/
private lemma blueprintResidues_singleton_cycleGraph_three (r : ℕ) :
    blueprintResidues ({⟨3, cycleGraph 3⟩} : Set (Σ m : ℕ, SimpleGraph (Fin m))) r = ∅ := by
  ext C
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨m₀, H, T, ⟨hT, K_thr, hsat_ge⟩, _⟩
  have hq0 : 0 < r := by simpa using Fintype.card_pos_iff.mpr hT.connected.nonempty
  let w₀ : Fin r := ⟨0, hq0⟩
  let m : ℕ := max K_thr 2
  have hsat := hsat_ge m (le_max_left _ _)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  obtain ⟨hsupp_u, _⟩ := connectedComponent_inr_iso (H := H) hT.connected i₀ w₀
  let u : Fin m₀ ⊕ (Fin m × Fin r) := Sum.inr (i₀, w₀)
  let w : Fin m₀ ⊕ (Fin m × Fin r) := Sum.inr (i₁, w₀)
  have hnr : ¬ (H ⊕g replicateGraph m T).Reachable u w := fun hreach ↦ by
    obtain ⟨_, hy⟩ := (hsupp_u w).mp (mem_supp_mk_iff.mpr hreach)
    have hval := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj hy)).1
    simp [i₀, i₁] at hval
  have huw_ne : u ≠ w := fun h ↦ hnr (h ▸ Reachable.refl u)
  have hnf := hsat.not_familyFree_sup_edge huw_ne fun h ↦ hnr h.reachable
  rw [familyFree_iff] at hnf
  push Not at hnf
  obtain ⟨F₀, hF₀, ⟨g₀⟩⟩ := hnf
  rw [Set.mem_singleton_iff] at hF₀
  subst hF₀
  let f := copyCycleGraphOfSupEdgeNotReachable hnr (le_refl 3) g₀
  exact (familyFree_iff.mp hsat.familyFree) _ (Set.mem_singleton _) ⟨f⟩

/-- Realizability of sparse saturation asymptotics by a nonempty quasi-finite family: given sets
`S r : Set (ZMod r)` of residue classes modulo `r` such that `S r = ∅` or `S r = Set.univ` for
`r ∈ {1, 2, 3, 4, 5, 7}`, there exists a nonempty quasi-finite family `ℱ` of finite simple graphs
each having at least one edge such that:
1. For every `r ≥ 1`, `familySat n ℱ = (1 - 1 / r) * n + O(1)` over all `n : ℕ` with
   `(n : ZMod r) ∈ S r` and `(n : ZMod q) ∉ S q` for `1 ≤ q < r`.
2. For `n` avoiding `S r` for all `r ≥ 1`, `familySat n ℱ ≥ n + o(n)`.
3. If `{r : ℕ | 1 ≤ r ∧ ∃ n : ℕ, (n : ZMod r) ∈ S r ∧ ∀ q, 1 ≤ q → q < r → (n : ZMod q) ∉ S q}`
   is finite, then `ℱ` is finite. -/
theorem quasi_finite_family_asymptotics_part_two
    (S : ∀ r : ℕ, Set (ZMod r))
    (hS_small : ∀ r ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ), S r = ∅ ∨ S r = Set.univ) :
    ∃ ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)),
      ℱ.Nonempty ∧
      IsQuasiFiniteFamily ℱ ∧
      (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
      (∀ r : ℕ, 1 ≤ r → ∃ M : ℝ, ∀ n : ℕ,
        (n : ZMod r) ∈ S r → (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q) →
        |(familySat n ℱ : ℝ) - (1 - 1 / (r : ℝ)) * (n : ℝ)| ≤ M) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        (∀ r : ℕ, 1 ≤ r → (n : ZMod r) ∉ S r) →
        (1 - ε) * (n : ℝ) ≤ (familySat n ℱ : ℝ)) ∧
      ({r : ℕ | 1 ≤ r ∧ ∃ n : ℕ, (n : ZMod r) ∈ S r ∧
        ∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q}.Finite → ℱ.Finite) := by
  classical
  by_cases hex : (qfConstructedFamily S).Nonempty
  · let ℱ := qfConstructedFamily S
    have hqf : IsQuasiFiniteFamily ℱ := isQuasiFiniteFamily_qfConstructedFamily S
    have hpos : ∀ F ∈ ℱ, F.2 ≠ ⊥ := fun _ hF ↦ ne_bot_of_mem_qfConstructedFamily hF
    have heff_eq := effectiveResidues_blueprintResidues_qfConstructedFamily S hS_small
    obtain ⟨h1, _, h3, _⟩ := quasi_finite_family_blueprint_residues_asymptotics hpos hqf
    refine ⟨ℱ, hex, hqf, hpos, ?_, ?_, ?_⟩
    · intro r hr
      have : NeZero r := ⟨by omega⟩
      let kFn : ZMod r → ℤ := fun C ↦
        if hC : C ∈ blueprintResidues ℱ r then Classical.choose (h1 r hr C hC) else 0
      let NFn : ZMod r → ℕ := fun C ↦
        if hC : C ∈ blueprintResidues ℱ r then
          Classical.choose (Classical.choose_spec (h1 r hr C hC))
        else 0
      have hspec : ∀ (C : ZMod r) (hC : C ∈ blueprintResidues ℱ r) (n : ℕ),
          NFn C ≤ n → (n : ZMod r) = C →
          (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ blueprintResidues ℱ q) →
          (familySat n ℱ : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (kFn C : ℝ)) / (r : ℝ) := by
        intro C hC n hn hnC hnav
        have hN : Classical.choose (Classical.choose_spec (h1 r hr C hC)) ≤ n := by
          simpa only [NFn, hC, ↓reduceDIte] using hn
        have hk := (Classical.choose_spec (Classical.choose_spec (h1 r hr C hC)) n hN hnC hnav).2
        simpa only [kFn, hC, ↓reduceDIte] using hk
      let Nmax : ℕ := Finset.univ.sup NFn
      let Kmax : ℝ := ∑ C : ZMod r, |(kFn C : ℝ)|
      let Bsmall : ℕ := (Finset.range Nmax).sup (fun m ↦ familySat m ℱ + m)
      refine ⟨Kmax + (Bsmall : ℝ), fun n hnS hnavS ↦ ?_⟩
      obtain ⟨hn_bp, hnav_bp⟩ := (firstHit_iff_of_effectiveResidues_eq hr
        (fun q hq1 _ ↦ heff_eq q hq1) n).mpr ⟨hnS, hnavS⟩
      by_cases hn_ge : Nmax ≤ n
      · have hNC_le : NFn (n : ZMod r) ≤ n :=
          (Finset.le_sup (f := NFn) (Finset.mem_univ (n : ZMod r))).trans hn_ge
        have hform := hspec (n : ZMod r) hn_bp n hNC_le rfl hnav_bp
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hdiff : (familySat n ℱ : ℝ) - (1 - 1 / (r : ℝ)) * (n : ℝ) =
            (kFn (n : ZMod r) : ℝ) / (r : ℝ) := by
          rw [hform]; field_simp [hr_pos.ne']; ring
        have habs_le_k : |(kFn (n : ZMod r) : ℝ) / (r : ℝ)| ≤ |(kFn (n : ZMod r) : ℝ)| := by
          rw [abs_div, abs_of_pos hr_pos]
          exact div_le_self (abs_nonneg _) (by exact_mod_cast hr)
        have hk_le_Kmax : |(kFn (n : ZMod r) : ℝ)| ≤ Kmax :=
          Finset.single_le_sum (fun c _ ↦ abs_nonneg (kFn c : ℝ)) (Finset.mem_univ _)
        rw [hdiff]
        linarith [Nat.cast_nonneg (α := ℝ) Bsmall]
      · push Not at hn_ge
        have hle_B : familySat n ℱ + n ≤ Bsmall :=
          Finset.le_sup (f := fun m ↦ familySat m ℱ + m) (Finset.mem_range.mpr hn_ge)
        have hle_BR : (familySat n ℱ : ℝ) + (n : ℝ) ≤ (Bsmall : ℝ) := by exact_mod_cast hle_B
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hcoef_nn : 0 ≤ 1 - 1 / (r : ℝ) := by
          linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1) hr1]
        have habs : |(familySat n ℱ : ℝ) - (1 - 1 / (r : ℝ)) * (n : ℝ)| ≤
            (familySat n ℱ : ℝ) + (n : ℝ) := by
          rw [abs_le]
          refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (familySat n ℱ),
            Nat.cast_nonneg (α := ℝ) n, show (0 : ℝ) ≤ 1 / (r : ℝ) by positivity],
            by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
        linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) ↦ abs_nonneg (kFn c : ℝ)]
    · intro ε hε
      obtain ⟨N, hN⟩ := h3 ε hε
      exact ⟨N, fun n hn hnavS ↦
        hN n hn ((forall_notMem_iff_of_effectiveResidues_eq heff_eq n).mpr hnavS)⟩
    · exact fun hfin ↦ finite_qfConstructedFamily
        (hfin.subset fun r ⟨hr, hne⟩ ↦ ⟨hr, nonempty_effectiveResidues_iff.mp hne⟩)
  · -- Empty-profile case (`qfConstructedFamily S = ∅`): use `{⟨3, cycleGraph 3⟩}`.
    let ℱ₀ : Set (Σ m : ℕ, SimpleGraph (Fin m)) := {⟨3, cycleGraph 3⟩}
    have hqf₀ : IsQuasiFiniteFamily ℱ₀ := IsQuasiFiniteFamily.of_finite (Set.finite_singleton _)
    have hpos₀ : ∀ F ∈ ℱ₀, F.2 ≠ ⊥ := by rintro _ rfl; exact ne_bot_cycleGraph (le_refl 3)
    obtain ⟨_, _, h3, _⟩ := quasi_finite_family_blueprint_residues_asymptotics hpos₀ hqf₀
    refine ⟨ℱ₀, Set.singleton_nonempty _, hqf₀, hpos₀, ?_, ?_, fun _ ↦ Set.finite_singleton _⟩
    · intro r hr
      refine ⟨0, fun n hnS hnavS ↦ False.elim (hex ⟨⟨qfCycleLen r (n : ZMod r) + 1,
        cyclePendant (qfCycleLen r (n : ZMod r))⟩, mem_qfConstructedFamily_iff.mpr
          ⟨r, hr, (n : ZMod r), ⟨hnS, n, rfl, hnavS⟩,
            mem_qfCycleCell_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩)⟩
    · intro ε hε
      obtain ⟨N, hN⟩ := h3 ε hε
      refine ⟨N, fun n hn _ ↦ hN n hn fun r _ ↦ ?_⟩
      rw [blueprintResidues_singleton_cycleGraph_three]
      exact Set.notMem_empty _

/-- Complete two-part characterization of the sparse saturation asymptotics `familySat n ℱ`
for quasi-finite families `ℱ`:
1. Every quasi-finite family `ℱ` of finite simple graphs with `∀ F ∈ ℱ, F.2 ≠ ⊥` admits modular
   residue sets `S r : Set (ZMod r)` obeying the `{1, 2, 3, 4, 5, 7}` all-or-nothing law, exact
   piecewise-linear formulas `((r - 1) * n + k_C) / r` for large `n` on each first-hit class, and
   `familySat n ℱ ≥ n + o(n)` outside `⋃_{r ≥ 1} S r`.
2. Conversely, any sequence `S r : Set (ZMod r)` obeying the `{1, 2, 3, 4, 5, 7}` all-or-nothing
   law is realized up to `O(1)` by a nonempty quasi-finite family `ℱ` with `∀ F ∈ ℱ, F.2 ≠ ⊥`,
   which is finite whenever only finitely many moduli `r ≥ 1` contribute new integers. -/
theorem quasi_finite_family_saturation_asymptotics :
    (∀ ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)),
      (∀ F ∈ ℱ, F.2 ≠ ⊥) → IsQuasiFiniteFamily ℱ →
      ∃ (S : ∀ r : ℕ, Set (ZMod r)),
        (∀ (r : ℕ), 1 ≤ r → ∀ C ∈ S r,
          ∃ (k_C : ℤ) (N : ℕ), ∀ n ≥ N,
            (n : ZMod r) = C → (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q) →
            (familySat n ℱ : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k_C : ℝ)) / (r : ℝ)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
          (∀ r : ℕ, 1 ≤ r → (n : ZMod r) ∉ S r) →
          (1 - ε) * (n : ℝ) ≤ (familySat n ℱ : ℝ)) ∧
        (∀ r ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ), S r = ∅ ∨ S r = Set.univ)) ∧
    (∀ S : ∀ r : ℕ, Set (ZMod r),
      (∀ r ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ), S r = ∅ ∨ S r = Set.univ) →
      ∃ ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)),
        ℱ.Nonempty ∧
        IsQuasiFiniteFamily ℱ ∧
        (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
        (∀ r : ℕ, 1 ≤ r → ∃ M : ℝ, ∀ n : ℕ,
          (n : ZMod r) ∈ S r → (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q) →
          |(familySat n ℱ : ℝ) - (1 - 1 / (r : ℝ)) * (n : ℝ)| ≤ M) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
          (∀ r : ℕ, 1 ≤ r → (n : ZMod r) ∉ S r) →
          (1 - ε) * (n : ℝ) ≤ (familySat n ℱ : ℝ)) ∧
        ({r : ℕ | 1 ≤ r ∧ ∃ n : ℕ, (n : ZMod r) ∈ S r ∧
          ∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q}.Finite → ℱ.Finite)) :=
  ⟨fun _ hpos hqf ↦ quasi_finite_family_asymptotics_part_one hpos hqf,
   quasi_finite_family_asymptotics_part_two⟩

end MainTheorems

end Papers.arxiv_2401_10847
