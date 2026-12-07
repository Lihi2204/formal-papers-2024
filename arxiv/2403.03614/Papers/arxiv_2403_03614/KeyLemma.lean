module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oothan Nweit, Daqing Yang, "On the mod $k$
   chromatic index of graphs", arXiv:2403.03614v3 (arXiv:2403.03614),
   https://arxiv.org/abs/2403.03614, DOI: https://doi.org/10.46298/dmtcs.13187. Original paper
   copyright (c) 2024 Oothan Nweit, Daqing Yang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ModColoring
public import PaperLib.Combinatorics.Digraph.Basic

import PaperLib.Combinatorics.SimpleGraph.OrientationDensity
import Papers.arxiv_2403_03614.PartialColoring

/-!
# Key Oriented Mod `k` Edge-Coloring Lemma (`arXiv:2403.03614v3`)

Formalizes Lemma 2.2 of Nweit–Yang (`arXiv:2403.03614v3`), *"On the mod $k$ chromatic
index of graphs"*, proved completely under standard Lean axioms:

1. **Inductive partial star-coloring invariant (`IsGoodPartial`)**:
   - Processes vertices sequentially along Yang's backward-peeling linear ordering `σ` of a
     `d`-outdegree orientation `D` of `G`, partitioning the color palette into disjoint sets `C₁`
     (`|C₁| = 3d - 1`) for forward outgoing arcs and `C₂` (`|C₂| = 4d + 2k - 2`) for backward
     incoming arcs.
   - At step `v_i`, greedily colors unprocessed outgoing arcs in `C₁`, splits `C₂ \ X(v_i)` into
     disjoint sets `A(v_i)` (`|A(v_i)| = d + k`) and `B(v_i)` (`|B(v_i)| ≥ 2d + k - 2`), applies
     maximal `1 mod k` bipartite double counting on `A(v_i)`, and greedily assigns distinct colors
     from `B(v_i)` to the remaining `< d + k` incoming arcs.
2. **Key oriented edge-coloring bounds (`7d + 2k - 3`)**:
   - Exported in both `[Fintype V]` (`D.outDegree`) and `[Finite V]` (`D.outNeighborSet`)
     universe-polymorphic (`V : Type u`) forms for `SimpleGraph.IsModEdgeColorable` and
     `SimpleGraph.modEdgeChromaticIndex`.

## Main declarations

- `Papers.arxiv_2403_03614.isModEdgeColorable_of_isOrientationOf_outDegree_le`
- `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_of_isOrientationOf_outDegree_le`
- `Papers.arxiv_2403_03614.isModEdgeColorable_of_isOrientationOf_outNeighborSet_le`
- `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_of_isOrientationOf_outNeighborSet_le`

## Source correspondence

- `mkkk-11-07-dmtcs-episciences.tex` (`arXiv:2403.03614v3`):
  - Section 2 Lemma 2.2 (`lines 258–369`):
    `isModEdgeColorable_of_isOrientationOf_outDegree_le`,
    `modEdgeChromaticIndex_le_of_isOrientationOf_outDegree_le`,
    `isModEdgeColorable_of_isOrientationOf_outNeighborSet_le`,
    `modEdgeChromaticIndex_le_of_isOrientationOf_outNeighborSet_le`.
-/

public section

namespace Papers.arxiv_2403_03614

open Finset SimpleGraph

universe u

/-! ### Good partial `1 mod k` coloring invariant and step engine -/

private def IsGoodPartial {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (D : Digraph V) (C₁ C₂ : Finset α) (k : ℕ)
    (σ : Fin (Fintype.card V) ≃ V) (m : ℕ) (c : Sym2 V → Option α) : Prop :=
  (∀ e, (c e).isSome → e ∈ G.edgeSet) ∧
  (∀ u v, D.Adj u v → ((c s(u, v)).isSome ↔ (σ.symm u).1 < m ∨ (σ.symm v).1 < m)) ∧
  (∀ u v a, D.Adj u v → c s(u, v) = some a →
    ((σ.symm u).1 < (σ.symm v).1 → a ∈ C₁) ∧
    ((σ.symm v).1 < (σ.symm u).1 → a ∈ C₂)) ∧
  (∀ v w₁ w₂ a, a ∈ C₁ → c s(v, w₁) = some a → c s(v, w₂) = some a → w₁ = w₂) ∧
  (∀ u w₁ w₂ a, D.Adj u w₁ → D.Adj u w₂ → c s(u, w₁) = some a → c s(u, w₂) = some a → w₁ = w₂) ∧
  (∀ v, (σ.symm v).1 < m → ∀ x w a, a ∈ C₂ → D.Adj v x → D.Adj w v →
    (σ.symm v).1 < (σ.symm w).1 → c s(v, x) = some a → c s(w, v) ≠ some a) ∧
  (∀ v, (σ.symm v).1 < m → ∀ a ∈ C₂,
    ({w : V | (σ.symm v).1 < (σ.symm w).1 ∧ D.Adj w v ∧ c s(w, v) = some a} : Set V).Nonempty →
    ({w : V | (σ.symm v).1 < (σ.symm w).1 ∧ D.Adj w v ∧ c s(w, v) = some a} : Set V).ncard ≡
      1 [MOD k])

private lemma isGoodPartial_zero {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (D : Digraph V) (C₁ C₂ : Finset α) (k : ℕ)
    (σ : Fin (Fintype.card V) ≃ V) :
    IsGoodPartial G D C₁ C₂ k σ 0 (fun _ ↦ none) :=
  ⟨fun _ h ↦ by simp at h, fun _ _ _ ↦ by simp, fun _ _ _ _ h ↦ by simp at h,
    fun _ _ _ _ _ h ↦ by simp at h, fun _ _ _ _ _ _ h ↦ by simp at h,
    fun _ hv ↦ by simp at hv, fun _ hv ↦ by simp at hv⟩

private lemma usedC1_card_le_inNeighbors {V α : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {C₁ C₂ : Finset α} (hdisj : Disjoint C₁ C₂) {k : ℕ} {σ : Fin (Fintype.card V) ≃ V}
    {m : ℕ} {c₀ : Sym2 V → Option α} (hc₀ : IsGoodPartial G D C₁ C₂ k σ m c₀) {x : V}
    (hmx : m ≤ (σ.symm x).1) :
    (usedC1 C₁ c₀ x).card ≤
      #(Finset.univ.filter fun y : V ↦ (σ.symm y).1 < m ∧ D.Adj y x) := by
  classical
  obtain ⟨h₀edge, h₀dom, h₀part, _, _, _, _⟩ := hc₀
  refine Finset.card_le_card_of_injOn
    (fun a ↦ if h : ∃ y, c₀ s(x, y) = some a then h.choose else x) ?_ ?_
  · intro a ha
    obtain ⟨haC1, hex⟩ := mem_usedC1.mp (Finset.mem_coe.mp ha)
    let y := hex.choose
    have hycol : c₀ s(x, y) = some a := hex.choose_spec
    have hyG : G.Adj x y := (G.mem_edgeSet).mp (h₀edge s(x, y) (by simp [hycol]))
    have hy_lt : (σ.symm y).1 < m := by
      rcases hD.adj_or_adj_of_adj hyG with hxy | hyx
      · have hdom := (h₀dom x y hxy).mp (by simp [hycol])
        omega
      · have hdom := (h₀dom y x hyx).mp (by rw [Sym2.eq_swap]; simp [hycol])
        omega
    have hyx : D.Adj y x := by
      rcases hD.adj_or_adj_of_adj hyG with hxy | hyx
      · exfalso
        have hgt : (σ.symm y).1 < (σ.symm x).1 := lt_of_lt_of_le hy_lt hmx
        exact Finset.disjoint_left.mp hdisj haC1 ((h₀part x y a hxy hycol).2 hgt)
      · exact hyx
    simp only [hex, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hy_lt, hyx⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have hex₁ := (mem_usedC1.mp (Finset.mem_coe.mp ha₁)).2
    have hex₂ := (mem_usedC1.mp (Finset.mem_coe.mp ha₂)).2
    simp only [hex₁, hex₂, ↓reduceDIte] at heq
    exact Option.some.inj (hex₁.choose_spec.symm.trans
      (congrArg (fun y ↦ c₀ s(x, y)) heq |>.trans hex₂.choose_spec))

private lemma usedX_card_le_outNeighbors_earlier {V α : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} [DecidableRel D.Adj]
    {C₁ C₂ : Finset α} {k : ℕ} {σ : Fin (Fintype.card V) ≃ V}
    {m : ℕ} {c₀ : Sym2 V → Option α} (hc₀ : IsGoodPartial G D C₁ C₂ k σ m c₀)
    {w : V} (hmw : m < (σ.symm w).1) :
    (usedX D C₂ c₀ w).card ≤
      #(Finset.univ.filter fun y : V ↦ (σ.symm y).1 < m ∧ D.Adj w y) := by
  classical
  have h₀dom := hc₀.2.1
  refine Finset.card_le_card_of_injOn
    (fun a ↦ if h : ∃ y, D.Adj w y ∧ c₀ s(w, y) = some a then h.choose else w) ?_ ?_
  · intro a ha
    have hex := (mem_usedX.mp (Finset.mem_coe.mp ha)).2
    let y := hex.choose
    have hwy : D.Adj w y := hex.choose_spec.1
    have hycol : c₀ s(w, y) = some a := hex.choose_spec.2
    have h0 := (h₀dom w y hwy).mp (by simp [hycol])
    have hy_lt : (σ.symm y).1 < m := by omega
    simp only [hex, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hy_lt, hwy⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have hex₁ := (mem_usedX.mp (Finset.mem_coe.mp ha₁)).2
    have hex₂ := (mem_usedX.mp (Finset.mem_coe.mp ha₂)).2
    simp only [hex₁, hex₂, ↓reduceDIte] at heq
    exact Option.some.inj (hex₁.choose_spec.2.symm.trans
      (congrArg (fun y ↦ c₀ s(w, y)) heq |>.trans hex₂.choose_spec.2))

private lemma extend_isGoodPartial {V α : Type*} [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {C₁ C₂ : Finset α} (hdisj : Disjoint C₁ C₂) {k : ℕ} (hk : 1 ≤ k)
    (σ : Fin (Fintype.card V) ≃ V) {m : ℕ} (hm : m < Fintype.card V)
    {c₀ : Sym2 V → Option α} (hc₀ : IsGoodPartial G D C₁ C₂ k σ m c₀)
    (hstep1 : ∀ z ∈ Finset.univ.filter (fun z : V ↦ m < (σ.symm z).1 ∧ D.Adj (σ ⟨m, hm⟩) z),
      (usedC1 C₁ c₀ (σ ⟨m, hm⟩) ∪ usedC1 C₁ c₀ z).card +
        #(Finset.univ.filter (fun z : V ↦ m < (σ.symm z).1 ∧ D.Adj (σ ⟨m, hm⟩) z)) ≤ C₁.card)
    (A B : Finset α) (hAne : A.Nonempty) (hABdisj : Disjoint A B)
    (hAsub : A ⊆ C₂ \ usedX D C₂ c₀ (σ ⟨m, hm⟩))
    (hBsub : B ⊆ C₂ \ usedX D C₂ c₀ (σ ⟨m, hm⟩))
    (hAavail : ∀ w ∈ Finset.univ.filter (fun w : V ↦ m < (σ.symm w).1 ∧ D.Adj w (σ ⟨m, hm⟩)),
      k + 1 ≤ (A \ usedX D C₂ c₀ w).card)
    (hBbound : ∀ w ∈ Finset.univ.filter (fun w : V ↦ m < (σ.symm w).1 ∧ D.Adj w (σ ⟨m, hm⟩)),
      (usedX D C₂ c₀ w ∩ B).card + (A.card - 1) ≤ B.card) :
    ∃ c₂ : Sym2 V → Option α, IsGoodPartial G D C₁ C₂ k σ (m + 1) c₂ := by
  classical
  have : Nonempty α := ⟨hAne.choose⟩
  let v : V := σ ⟨m, hm⟩
  have hv_idx : (σ.symm v).1 = m := congrArg Fin.val (σ.symm_apply_apply ⟨m, hm⟩)
  let Uplus : Finset V := Finset.univ.filter fun z : V ↦ m < (σ.symm z).1 ∧ D.Adj v z
  let Rverts : Finset V := Finset.univ.filter fun w : V ↦ m < (σ.symm w).1 ∧ D.Adj w v
  have hv_not_Uplus : v ∉ Uplus := fun h ↦ by have := (Finset.mem_filter.mp h).2.1; omega
  have hv_not_Rverts : v ∉ Rverts := fun h ↦ by have := (Finset.mem_filter.mp h).2.1; omega
  have ⟨h₀edge, h₀dom, h₀part, h₀c1, h₀out, h₀noreuse, h₀mod⟩ := hc₀
  obtain ⟨col₁, hcol₁_inj, hcol₁_avoid⟩ := exists_injOn_avoiding Uplus C₁
    (fun z ↦ usedC1 C₁ c₀ v ∪ usedC1 C₁ c₀ z) hstep1
  let c₁ : Sym2 V → Option α := updateStar v Uplus col₁ c₀
  have hc₁_edge : ∀ e, (c₁ e).isSome → e ∈ G.edgeSet := by
    intro e he
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp he
    rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ e a).mp ha with
      ⟨w, hw, rfl, _⟩ | ⟨_, hprev⟩
    · exact (G.mem_edgeSet).mpr (hD.adj_of_adj (Finset.mem_filter.mp hw).2.2)
    · exact h₀edge e (by simp [hprev])
  have hc₁_c1 : ∀ x w₁ w₂ a, a ∈ C₁ → c₁ s(x, w₁) = some a → c₁ s(x, w₂) = some a → w₁ = w₂ := by
    intro x w₁ w₂ a haC1 h1 h2
    have hcontra : ∀ (z : V), z ∈ Uplus → ∀ (u w : V), s(u, w) = s(v, z) →
        col₁ z = a → ∀ (w' : V), c₀ s(u, w') = some a → False := by
      intro z hz u w huw hcol w' hprev
      have hnot := hcol₁_avoid z hz
      rcases Sym2.mem_iff.mp (huw ▸ Sym2.mem_mk_left u w) with rfl | rfl
      · exact hnot.2 (Finset.mem_union_left _ (mem_usedC1.mpr ⟨hcol ▸ haC1, w', hcol ▸ hprev⟩))
      · exact hnot.2 (Finset.mem_union_right _ (mem_usedC1.mpr ⟨hcol ▸ haC1, w', hcol ▸ hprev⟩))
    rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(x, w₁) a).mp h1 with
      ⟨z₁, hz₁, h1eq, h1col⟩ | ⟨_, h1prev⟩ <;>
    rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(x, w₂) a).mp h2 with
      ⟨z₂, hz₂, h2eq, h2col⟩ | ⟨_, h2prev⟩
    · have hz_eq : z₁ = z₂ := hcol₁_inj hz₁ hz₂ (h1col.trans h2col.symm)
      subst hz_eq
      rcases Sym2.eq_iff.mp (h1eq.trans h2eq.symm) with ⟨_, h⟩ | ⟨hxw₂, hw₁x⟩
      · exact h
      · exact hw₁x.trans hxw₂
    · exact (hcontra z₁ hz₁ x w₁ h1eq h1col w₂ h2prev).elim
    · exact (hcontra z₂ hz₂ x w₂ h2eq h2col w₁ h1prev).elim
    · exact h₀c1 x w₁ w₂ a haC1 h1prev h2prev
  have hc₁_out : ∀ u w₁ w₂ a, D.Adj u w₁ → D.Adj u w₂ →
      c₁ s(u, w₁) = some a → c₁ s(u, w₂) = some a → w₁ = w₂ := by
    intro u w₁ w₂ a hu₁ hu₂ h1 h2
    by_cases haC1 : a ∈ C₁
    · exact hc₁_c1 u w₁ w₂ a haC1 h1 h2
    · have hc0_of : ∀ w, c₁ s(u, w) = some a → c₀ s(u, w) = some a := fun w hw ↦ by
        rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(u, w) a).mp hw with
          ⟨z, hz, _, rfl⟩ | ⟨_, hp⟩
        · exact (haC1 (hcol₁_avoid z hz).1).elim
        · exact hp
      exact h₀out u w₁ w₂ a hu₁ hu₂ (hc0_of w₁ h1) (hc0_of w₂ h2)
  have hc₁_c0_pres : ∀ u x, ((σ.symm u).1 < m ∨ (σ.symm x).1 < m) → D.Adj u x →
      c₁ s(u, x) = c₀ s(u, x) := by
    intro u x hlt _
    refine updateStar_of_ne col₁ c₀ fun w hw heq ↦ ?_
    have hw_idx := (Finset.mem_filter.mp hw).2.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hAavail' : ∀ w ∈ Rverts, (A \ usedX D C₂ c₀ w) ⊆ A ∧ k + 1 ≤ (A \ usedX D C₂ c₀ w).card :=
    fun w hw ↦ ⟨Finset.sdiff_subset, hAavail w hw⟩
  obtain ⟨W₁, colA, hW₁sub, hW₁rem_lt, hcolA_avail, hcolA_mod⟩ :=
    exists_max_modEq_partial_assignment hk Rverts A hAne (fun w ↦ A \ usedX D C₂ c₀ w) hAavail'
  let W₂ := Rverts \ W₁
  have hW₂_card : W₂.card ≤ A.card - 1 := by dsimp only [W₂]; omega
  obtain ⟨colB, hcolB_inj, hcolB_avoid⟩ :=
    exists_injOn_avoiding W₂ B (fun w ↦ usedX D C₂ c₀ w ∩ B)
      fun w hw ↦ (Nat.add_le_add_left hW₂_card _).trans (hBbound w (Finset.sdiff_subset hw))
  let col₂ : V → α := fun w ↦ if w ∈ W₁ then colA w else colB w
  let c₂ : Sym2 V → Option α := updateStar v Rverts col₂ c₁
  have hcol₂_mem : ∀ w ∈ Rverts, col₂ w ∈ A ∪ B := fun w hw ↦ by
    by_cases hw1 : w ∈ W₁
    · simp only [col₂, hw1, ↓reduceIte]
      exact Finset.mem_union_left _ (Finset.sdiff_subset (hcolA_avail w hw1))
    · simp only [col₂, hw1, ↓reduceIte]
      exact Finset.mem_union_right _ (hcolB_avoid w (Finset.mem_sdiff.mpr ⟨hw, hw1⟩)).1
  have hcol₂_C₂ : ∀ w ∈ Rverts, col₂ w ∈ C₂ := fun w hw ↦ by
    rcases Finset.mem_union.mp (hcol₂_mem w hw) with hA | hB
    · exact (Finset.mem_sdiff.mp (hAsub hA)).1
    · exact (Finset.mem_sdiff.mp (hBsub hB)).1
  have hcol₂_not_usedX_v : ∀ w ∈ Rverts, col₂ w ∉ usedX D C₂ c₀ v := fun w hw ↦ by
    rcases Finset.mem_union.mp (hcol₂_mem w hw) with hA | hB
    · exact (Finset.mem_sdiff.mp (hAsub hA)).2
    · exact (Finset.mem_sdiff.mp (hBsub hB)).2
  have hcol₂_not_usedX_w : ∀ w ∈ Rverts, col₂ w ∉ usedX D C₂ c₀ w := fun w hw ↦ by
    by_cases hw1 : w ∈ W₁
    · simp only [col₂, hw1, ↓reduceIte]
      exact (Finset.mem_sdiff.mp (hcolA_avail w hw1)).2
    · simp only [col₂, hw1, ↓reduceIte]
      have hbw := hcolB_avoid w (Finset.mem_sdiff.mpr ⟨hw, hw1⟩)
      exact fun hu ↦ hbw.2 (Finset.mem_inter.mpr ⟨hu, hbw.1⟩)
  have hRverts_disj_Uplus : ∀ w ∈ Rverts, ∀ z ∈ Uplus, s(v, w) ≠ s(v, z) := by
    intro w hw z hz heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hwv⟩
    · exact hD.isOriented.not_adj_symm (Finset.mem_filter.mp hz).2.2
        (Finset.mem_filter.mp hw).2.2
    · exact hv_not_Rverts (hwv ▸ hw)
  have hc₂_old_pres : ∀ u x, ((σ.symm u).1 < m ∨ (σ.symm x).1 < m) → D.Adj u x →
      c₂ s(u, x) = c₀ s(u, x) := by
    intro u x hlt hux
    rw [← hc₁_c0_pres u x hlt hux]
    refine updateStar_of_ne col₂ c₁ fun w hw heq ↦ ?_
    have hw_idx := (Finset.mem_filter.mp hw).2.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hc₂_step1_pres : ∀ z ∈ Uplus, c₂ s(v, z) = some (col₁ z) := fun z hz ↦ by
    dsimp only [c₂]
    rw [updateStar_of_ne col₂ c₁ (fun w hw heq ↦ hRverts_disj_Uplus w hw z hz heq)]
    exact updateStar_mk_self hv_not_Uplus col₁ c₀ hz
  have hc₂_step2_pres : ∀ w ∈ Rverts, c₂ s(w, v) = some (col₂ w) := fun w hw ↦
    updateStar_mk_self_swap hv_not_Rverts col₂ c₁ hw
  refine ⟨c₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp he
    rcases (updateStar_eq_some_iff hv_not_Rverts col₂ c₁ e a).mp ha with
      ⟨w, hw, rfl, _⟩ | ⟨_, hprev⟩
    · exact (G.mem_edgeSet).mpr (hD.adj_of_adj (Finset.mem_filter.mp hw).2.2).symm
    · exact hc₁_edge e (by simp [hprev])
  · intro u x hux
    constructor
    · intro hsome
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
      rcases (updateStar_eq_some_iff hv_not_Rverts col₂ c₁ s(u, x) a).mp ha with
        ⟨w, hw, hweq, _⟩ | ⟨_, hprev⟩
      · rcases Sym2.eq_iff.mp hweq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(u, x) a).mp hprev with
          ⟨z, hz, hzeq, _⟩ | ⟨_, hprev0⟩
        · rcases Sym2.eq_iff.mp hzeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · have h0 := (h₀dom u x hux).mp (by simp [hprev0])
          omega
    · intro hlt
      rcases hlt with hu | hx
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hu_lt | hu_eq
        · rw [hc₂_old_pres u x (Or.inl hu_lt) hux]
          exact (h₀dom u x hux).mpr (Or.inl hu_lt)
        · have huv : u = v := σ.symm.injective (Fin.ext (hu_eq.trans hv_idx.symm))
          subst huv
          by_cases hx_lt : (σ.symm x).1 < m
          · rw [hc₂_old_pres v x (Or.inr hx_lt) hux]
            exact (h₀dom v x hux).mpr (Or.inr hx_lt)
          · have hx_ne : x ≠ v := (hD.isLoopless.ne_of_adj hux).symm
            have hx_gt : m < (σ.symm x).1 := by
              have hneq : (σ.symm x).1 ≠ m := fun h ↦
                hx_ne (σ.symm.injective (Fin.ext (h.trans hv_idx.symm)))
              omega
            rw [hc₂_step1_pres x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_gt, hux⟩)]
            rfl
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hx_lt | hx_eq
        · rw [hc₂_old_pres u x (Or.inr hx_lt) hux]
          exact (h₀dom u x hux).mpr (Or.inr hx_lt)
        · have hxv : x = v := σ.symm.injective (Fin.ext (hx_eq.trans hv_idx.symm))
          subst hxv
          by_cases hu_lt : (σ.symm u).1 < m
          · rw [hc₂_old_pres u v (Or.inl hu_lt) hux]
            exact (h₀dom u v hux).mpr (Or.inl hu_lt)
          · have hu_ne : u ≠ v := hD.isLoopless.ne_of_adj hux
            have hu_gt : m < (σ.symm u).1 := by
              have hneq : (σ.symm u).1 ≠ m := fun h ↦
                hu_ne (σ.symm.injective (Fin.ext (h.trans hv_idx.symm)))
              omega
            rw [hc₂_step2_pres u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_gt, hux⟩)]
            rfl
  · intro u x a hux hcol
    rcases (updateStar_eq_some_iff hv_not_Rverts col₂ c₁ s(u, x) a).mp hcol with
      ⟨w, hw, hweq, rfl⟩ | ⟨_, hprev⟩
    · have hw_gt := (Finset.mem_filter.mp hw).2.1
      have hwv : D.Adj w v := (Finset.mem_filter.mp hw).2.2
      rcases Sym2.eq_iff.mp hweq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hD.isOriented.not_adj_symm hux hwv).elim
      · exact ⟨fun h ↦ by omega, fun _ ↦ hcol₂_C₂ u hw⟩
    · rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(u, x) a).mp hprev with
        ⟨z, hz, hzeq, rfl⟩ | ⟨_, hprev0⟩
      · have hz_gt := (Finset.mem_filter.mp hz).2.1
        have hvz : D.Adj v z := (Finset.mem_filter.mp hz).2.2
        rcases Sym2.eq_iff.mp hzeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ ↦ (hcol₁_avoid x hz).1, fun h ↦ by omega⟩
        · exact (hD.isOriented.not_adj_symm hux hvz).elim
      · exact h₀part u x a hux hprev0
  · intro x w₁ w₂ a haC1 h1 h2
    have hc1_of : ∀ w, c₂ s(x, w) = some a → c₁ s(x, w) = some a := fun w hw ↦ by
      rcases (updateStar_eq_some_iff hv_not_Rverts col₂ c₁ s(x, w) a).mp hw with
        ⟨r, hr, _, rfl⟩ | ⟨_, hprev⟩
      · exact (Finset.disjoint_left.mp hdisj haC1 (hcol₂_C₂ r hr)).elim
      · exact hprev
    exact hc₁_c1 x w₁ w₂ a haC1 (hc1_of w₁ h1) (hc1_of w₂ h2)
  · intro u w₁ w₂ a hu₁ hu₂ h1 h2
    have hc0_of_C2 : ∀ w, w ∈ Rverts → col₂ w = a →
        ∀ w', D.Adj w w' → c₁ s(w, w') = some a → False := by
      intro w hw hcol w' hww' hprev
      have haC2 : a ∈ C₂ := hcol ▸ hcol₂_C₂ w hw
      have h0 : c₀ s(w, w') = some a := by
        rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(w, w') a).mp hprev with
          ⟨z, hz, _, rfl⟩ | ⟨_, h0⟩
        · exact (Finset.disjoint_right.mp hdisj haC2 (hcol₁_avoid z hz).1).elim
        · exact h0
      exact (hcol ▸ hcol₂_not_usedX_w w hw) (mem_usedX.mpr ⟨haC2, w', hww', h0⟩)
    rcases (updateStar_eq_some_iff hv_not_Rverts col₂ c₁ s(u, w₁) a).mp h1 with
      ⟨x₁, hx₁, h1eq, h1col⟩ | ⟨_, h1prev⟩ <;>
    rcases (updateStar_eq_some_iff hv_not_Rverts col₂ c₁ s(u, w₂) a).mp h2 with
      ⟨x₂, hx₂, h2eq, h2col⟩ | ⟨_, h2prev⟩
    · have hw₁v : w₁ = v := by
        rcases Sym2.eq_iff.mp h1eq with ⟨rfl, rfl⟩ | ⟨_, h⟩
        · exact (hD.isOriented.not_adj_symm hu₁ (Finset.mem_filter.mp hx₁).2.2).elim
        · exact h
      have hw₂v : w₂ = v := by
        rcases Sym2.eq_iff.mp h2eq with ⟨rfl, rfl⟩ | ⟨_, h⟩
        · exact (hD.isOriented.not_adj_symm hu₂ (Finset.mem_filter.mp hx₂).2.2).elim
        · exact h
      exact hw₁v.trans hw₂v.symm
    · exfalso
      rcases Sym2.eq_iff.mp h1eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hD.isOriented.not_adj_symm hu₁ (Finset.mem_filter.mp hx₁).2.2
      · exact hc0_of_C2 u hx₁ h1col w₂ hu₂ h2prev
    · exfalso
      rcases Sym2.eq_iff.mp h2eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hD.isOriented.not_adj_symm hu₂ (Finset.mem_filter.mp hx₂).2.2
      · exact hc0_of_C2 u hx₂ h2col w₁ hu₁ h1prev
    · exact hc₁_out u w₁ w₂ a hu₁ hu₂ h1prev h2prev
  · intro y hy_lt x w a haC2 hyx hwy hyw_lt hcol_yx hcol_wy
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy_lt) with hy_m | hy_eq
    · rw [hc₂_old_pres y x (Or.inl hy_m) hyx] at hcol_yx
      rw [hc₂_old_pres w y (Or.inr hy_m) hwy] at hcol_wy
      exact h₀noreuse y hy_m x w a haC2 hyx hwy hyw_lt hcol_yx hcol_wy
    · have hyv : y = v := σ.symm.injective (Fin.ext (hy_eq.trans hv_idx.symm))
      subst hyv
      have hwR : w ∈ Rverts := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hy_eq ▸ hyw_lt, hwy⟩
      rw [hc₂_step2_pres w hwR, Option.some.injEq] at hcol_wy
      have hused : a ∈ usedX D C₂ c₀ v := by
        refine mem_usedX.mpr ⟨haC2, x, hyx, ?_⟩
        rcases (updateStar_eq_some_iff hv_not_Rverts col₂ c₁ s(v, x) a).mp hcol_yx with
          ⟨w', hw', hweq, _⟩ | ⟨_, hprev⟩
        · rcases Sym2.eq_iff.mp hweq with ⟨_, rfl⟩ | ⟨hvw', _⟩
          · exact (hD.isOriented.not_adj_symm hyx (Finset.mem_filter.mp hw').2.2).elim
          · exact (hv_not_Rverts (hvw' ▸ hw')).elim
        · rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(v, x) a).mp hprev with
            ⟨z, hz, _, rfl⟩ | ⟨_, h0⟩
          · exact (Finset.disjoint_right.mp hdisj haC2 (hcol₁_avoid z hz).1).elim
          · exact h0
      exact hcol₂_not_usedX_v w hwR (hcol_wy ▸ hused)
  · intro y hy_lt a haC2 hne
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy_lt) with hy_m | hy_eq
    · have hset_eq :
          ({w : V | (σ.symm y).1 < (σ.symm w).1 ∧ D.Adj w y ∧ c₂ s(w, y) = some a} : Set V) =
          {w : V | (σ.symm y).1 < (σ.symm w).1 ∧ D.Adj w y ∧ c₀ s(w, y) = some a} := by
        ext w
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨hlt, hwy, hc⟩ ↦ ⟨hlt, hwy, ?_⟩, fun ⟨hlt, hwy, hc⟩ ↦ ⟨hlt, hwy, ?_⟩⟩
        · rwa [← hc₂_old_pres w y (Or.inr hy_m) hwy]
        · rwa [hc₂_old_pres w y (Or.inr hy_m) hwy]
      rw [hset_eq]
      exact h₀mod y hy_m a haC2 (hset_eq ▸ hne)
    · have hyv : y = v := σ.symm.injective (Fin.ext (hy_eq.trans hv_idx.symm))
      subst hyv
      have hset_eq :
          ({w : V | (σ.symm v).1 < (σ.symm w).1 ∧ D.Adj w v ∧ c₂ s(w, v) = some a} : Set V) =
          ((Rverts.filter fun w : V ↦ col₂ w = a) : Set V) := by
        ext w
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and, Rverts, hv_idx]
        constructor
        · rintro ⟨hw_gt, hwv, hcol⟩
          have hwR : w ∈ Rverts := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_gt, hwv⟩
          rw [hc₂_step2_pres w hwR, Option.some.injEq] at hcol
          exact ⟨⟨hw_gt, hwv⟩, hcol⟩
        · rintro ⟨⟨hw_gt, hwv⟩, rfl⟩
          exact ⟨hw_gt, hwv,
            hc₂_step2_pres w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_gt, hwv⟩)⟩
      rw [hset_eq, Set.ncard_coe_finset]
      by_cases haA : a ∈ A
      · have hsub_eq : (Rverts.filter fun w : V ↦ col₂ w = a) = W₁.filter fun w ↦ colA w = a := by
          ext w
          simp only [Finset.mem_filter, col₂]
          constructor
          · rintro ⟨hwR, hcol⟩
            by_cases hw1 : w ∈ W₁
            · exact ⟨hw1, by simpa [hw1] using hcol⟩
            · simp only [hw1, ↓reduceIte] at hcol
              have hb := (hcolB_avoid w (Finset.mem_sdiff.mpr ⟨hwR, hw1⟩)).1
              exact (Finset.disjoint_left.mp hABdisj haA (hcol ▸ hb)).elim
          · rintro ⟨hw1, hcol⟩
            exact ⟨hW₁sub hw1, by simpa [hw1] using hcol⟩
        rw [hsub_eq]
        refine hcolA_mod a haA ?_
        rwa [← hsub_eq, ← Finset.coe_nonempty, ← hset_eq]
      · have hsub_eq : (Rverts.filter fun w : V ↦ col₂ w = a) = W₂.filter fun w ↦ colB w = a := by
          ext w
          simp only [Finset.mem_filter, col₂, W₂, Finset.mem_sdiff]
          constructor
          · rintro ⟨hwR, hcol⟩
            by_cases hw1 : w ∈ W₁
            · simp only [hw1, ↓reduceIte] at hcol
              exact (haA (hcol ▸ Finset.sdiff_subset (hcolA_avail w hw1))).elim
            · exact ⟨⟨hwR, hw1⟩, by simpa [hw1] using hcol⟩
          · rintro ⟨⟨hwR, hw1⟩, hcol⟩
            exact ⟨hwR, by simpa [hw1] using hcol⟩
        rw [hsub_eq]
        have hne' : (W₂.filter fun w : V ↦ colB w = a).Nonempty := by
          rwa [← hsub_eq, ← Finset.coe_nonempty, ← hset_eq]
        obtain ⟨w₀, hw₀⟩ := hne'
        have hw₀_mem := (Finset.mem_filter.mp hw₀).1
        have hw₀_col : colB w₀ = a := (Finset.mem_filter.mp hw₀).2
        have hsing : (W₂.filter fun w : V ↦ colB w = a) = {w₀} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hw2, hcol⟩ ↦ hcolB_inj hw2 hw₀_mem (hcol.trans hw₀_col.symm),
            fun h ↦ h ▸ ⟨hw₀_mem, hw₀_col⟩⟩
        rw [hsing, Finset.card_singleton]

private lemma isModEdgeColorable_of_isGoodPartial {V α : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G)
    {C₁ C₂ : Finset α} (hdisj : Disjoint C₁ C₂) {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) {c : Sym2 V → Option α}
    (hc : IsGoodPartial G D C₁ C₂ k σ (Fintype.card V) c) :
    G.IsModEdgeColorable k (C₁.card + C₂.card) := by
  classical
  obtain ⟨_, hdom, hpart, hc1, hout, hnoreuse, hmod⟩ := hc
  have hedge_some : ∀ e : G.edgeSet, (c e.1).isSome := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := (G.mem_edgeSet).mp he
      rcases hD.adj_or_adj_of_adj hadj with huv | hvu
      · exact (hdom u v huv).mpr (Or.inl (σ.symm u).2)
      · have hvu_dom := (hdom v u hvu).mpr (Or.inl (σ.symm v).2)
        simpa [Sym2.eq_swap] using hvu_dom
  let C : G.EdgeLabeling α := fun e ↦ (c e.1).get (hedge_some e)
  have hC_apply : ∀ u v (h : G.Adj u v), c s(u, v) = some (C ⟨s(u, v), h⟩) := fun u v h ↦
    (Option.some_get (hedge_some ⟨s(u, v), h⟩)).symm
  have hC_mem : ∀ e : G.edgeSet, C e ∈ C₁ ∪ C₂ := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := (G.mem_edgeSet).mp he
      have hcol := hC_apply u v hadj
      rcases hD.adj_or_adj_of_adj hadj with huv | hvu
      · rcases Nat.lt_trichotomy (σ.symm u).1 (σ.symm v).1 with hlt | heq | hgt
        · exact Finset.mem_union_left _ ((hpart u v _ huv hcol).1 hlt)
        · exact (hD.isLoopless.ne_of_adj huv (σ.symm.injective (Fin.ext heq))).elim
        · exact Finset.mem_union_right _ ((hpart u v _ huv hcol).2 hgt)
      · rcases Nat.lt_trichotomy (σ.symm v).1 (σ.symm u).1 with hlt | heq | hgt
        · exact Finset.mem_union_left _
            ((hpart v u _ hvu (by rw [Sym2.eq_swap]; exact hcol)).1 hlt)
        · exact (hD.isLoopless.ne_of_adj hvu (σ.symm.injective (Fin.ext heq))).elim
        · exact Finset.mem_union_right _
            ((hpart v u _ hvu (by rw [Sym2.eq_swap]; exact hcol)).2 hgt)
  have hC_mod : C.IsModEdgeColoring k := by
    rw [EdgeLabeling.isModEdgeColoring_iff_degree]
    intro a v hdeg
    obtain ⟨w₀, hw₀⟩ :=
      (degree_pos_iff_exists_adj (C.labelGraph a) v).mp (Nat.pos_iff_ne_zero.mpr hdeg)
    obtain ⟨hvw₀, hcol₀⟩ := (EdgeLabeling.labelGraph_adj v w₀).mp hw₀
    have ha_mem : a ∈ C₁ ∪ C₂ := hcol₀ ▸ hC_mem ⟨s(v, w₀), hvw₀⟩
    rcases Finset.mem_union.mp ha_mem with haC1 | haC2
    · have hsing : (C.labelGraph a).neighborFinset v = {w₀} := by
        ext w
        simp only [mem_neighborFinset, EdgeLabeling.labelGraph_adj, Finset.mem_singleton]
        refine ⟨fun ⟨hvw, hcol⟩ ↦ ?_, fun h ↦ h ▸ ⟨hvw₀, hcol₀⟩⟩
        exact hc1 v w w₀ a haC1 ((hC_apply v w hvw).trans (congrArg some hcol))
          ((hC_apply v w₀ hvw₀).trans (congrArg some hcol₀))
      rw [← card_neighborFinset_eq_degree, hsing, Finset.card_singleton]
    · by_cases hex_out : ∃ x : V, D.Adj v x ∧ c s(v, x) = some a
      · obtain ⟨x₀, hvx₀, hx₀col⟩ := hex_out
        have hsing : (C.labelGraph a).neighborFinset v = {x₀} := by
          ext w
          simp only [mem_neighborFinset, EdgeLabeling.labelGraph_adj, Finset.mem_singleton]
          refine ⟨fun ⟨hvw, hcol⟩ ↦ ?_, fun h ↦ ?_⟩
          · have hvw_col : c s(v, w) = some a := (hC_apply v w hvw).trans (congrArg some hcol)
            rcases hD.adj_or_adj_of_adj hvw with hvwD | hwvD
            · exact hout v w x₀ a hvwD hvx₀ hvw_col hx₀col
            · exfalso
              rcases Nat.lt_trichotomy (σ.symm w).1 (σ.symm v).1 with hlt | heq | hgt
              · have haC1 := (hpart w v a hwvD (by rwa [Sym2.eq_swap])).1 hlt
                exact Finset.disjoint_left.mp hdisj haC1 haC2
              · exact hD.isLoopless.ne_of_adj hwvD (σ.symm.injective (Fin.ext heq))
              · exact hnoreuse v (σ.symm v).2 x₀ w a haC2 hvx₀ hwvD hgt hx₀col
                  (by rwa [Sym2.eq_swap])
          · rw [h]
            have hx₀G : G.Adj v x₀ := hD.adj_of_adj hvx₀
            exact ⟨hx₀G, Option.some.inj ((hC_apply v x₀ hx₀G).symm.trans hx₀col)⟩
        rw [← card_neighborFinset_eq_degree, hsing, Finset.card_singleton]
      · have hset_eq :
            (C.labelGraph a).neighborSet v =
            {w : V | (σ.symm v).1 < (σ.symm w).1 ∧ D.Adj w v ∧ c s(w, v) = some a} := by
          ext w
          simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hvw, hcol⟩
            have hvw_col : c s(v, w) = some a := (hC_apply v w hvw).trans (congrArg some hcol)
            rcases hD.adj_or_adj_of_adj hvw with hvwD | hwvD
            · exact (hex_out ⟨w, hvwD, hvw_col⟩).elim
            · have hwv_col : c s(w, v) = some a := by rwa [Sym2.eq_swap]
              rcases Nat.lt_trichotomy (σ.symm v).1 (σ.symm w).1 with hlt | heq | hgt
              · exact ⟨hlt, hwvD, hwv_col⟩
              · exact (hD.isLoopless.ne_of_adj hwvD
                  (σ.symm.injective (Fin.ext heq)).symm).elim
              · have haC1 := (hpart w v a hwvD hwv_col).1 hgt
                exact (Finset.disjoint_left.mp hdisj haC1 haC2).elim
          · rintro ⟨_, hwvD, hwv_col⟩
            have hvwG : G.Adj v w := (hD.adj_of_adj hwvD).symm
            exact ⟨hvwG, Option.some.inj ((hC_apply v w hvwG).symm.trans (by rwa [Sym2.eq_swap]))⟩
        rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset, hset_eq]
        refine hmod v (σ.symm v).2 a haC2 ?_
        rw [← hset_eq]
        exact ⟨w₀, hw₀⟩
  let S : Finset α := C₁ ∪ C₂
  let φ : S → Fin (C₁.card + C₂.card) := fun s ↦
    Fin.castLE ((Fintype.card_coe S).symm ▸ Finset.card_union_le C₁ C₂) ((Fintype.equivFin S) s)
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    (Fintype.equivFin S).injective (Fin.castLE_injective _ hab)
  let C' : G.EdgeLabeling S := fun e ↦ ⟨C e, hC_mem e⟩
  have hC'_mod : C'.IsModEdgeColoring k := by
    rw [EdgeLabeling.isModEdgeColoring_iff]
    intro b v ⟨u, hu⟩
    obtain ⟨hvu, hb⟩ := (EdgeLabeling.labelGraph_adj v u).mp hu
    have hlg : C'.labelGraph b = C.labelGraph b.1 := by
      ext x y
      rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
      dsimp only [C']
      exact ⟨fun ⟨h, heq⟩ ↦ ⟨h, congrArg Subtype.val heq⟩,
        fun ⟨h, heq⟩ ↦ ⟨h, Subtype.ext heq⟩⟩
    rw [hlg]
    exact EdgeLabeling.isModEdgeColoring_iff.mp hC_mod b.1 v
      ⟨u, (EdgeLabeling.labelGraph_adj v u).mpr ⟨hvu, congrArg Subtype.val hb⟩⟩
  exact isModEdgeColorable_iff.mpr ⟨C'.compRight φ, hC'_mod.compRight_of_injective hφ_inj⟩

private lemma step1_bound_of_in_bound {V α : Type*} [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {C₁ C₂ : Finset α} (hdisj : Disjoint C₁ C₂) {k d : ℕ} (hC₁_card : C₁.card = 3 * d - 1)
    (σ : Fin (Fintype.card V) ≃ V) {m : ℕ} (hm : m < Fintype.card V)
    {c₀ : Sym2 V → Option α} (hc₀ : IsGoodPartial G D C₁ C₂ k σ m c₀)
    (hUplus_le : #(Finset.univ.filter fun z : V ↦
      m < (σ.symm z).1 ∧ D.Adj (σ ⟨m, hm⟩) z) ≤ d)
    (hin_v : ∀ x : V, ({y : V | (σ.symm y).1 < (σ.symm x).1 ∧ D.Adj y x} : Set V).ncard ≤ d) :
    ∀ z ∈ Finset.univ.filter (fun z : V ↦ m < (σ.symm z).1 ∧ D.Adj (σ ⟨m, hm⟩) z),
      (usedC1 C₁ c₀ (σ ⟨m, hm⟩) ∪ usedC1 C₁ c₀ z).card +
        #(Finset.univ.filter (fun z : V ↦ m < (σ.symm z).1 ∧ D.Adj (σ ⟨m, hm⟩) z)) ≤ C₁.card := by
  classical
  let v : V := σ ⟨m, hm⟩
  have hv_idx : (σ.symm v).1 = m := congrArg Fin.val (σ.symm_apply_apply ⟨m, hm⟩)
  have hncard_eq : ∀ x : V,
      #(Finset.univ.filter fun y : V ↦ (σ.symm y).1 < (σ.symm x).1 ∧ D.Adj y x) =
        ({y : V | (σ.symm y).1 < (σ.symm x).1 ∧ D.Adj y x} : Set V).ncard := by
    intro x; rw [← Set.ncard_coe_finset]; simp
  have husedC1_v : (usedC1 C₁ c₀ v).card ≤ d := by
    have hle := usedC1_card_le_inNeighbors hD hdisj hc₀ hv_idx.ge
    have hsub :
        (Finset.univ.filter fun y : V ↦ (σ.symm y).1 < m ∧ D.Adj y v) ⊆
          Finset.univ.filter fun y : V ↦ (σ.symm y).1 < (σ.symm v).1 ∧ D.Adj y v := fun y hy ↦ by
      obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hv_idx ▸ hlt, hadj⟩
    exact hle.trans ((Finset.card_le_card hsub).trans (by rw [hncard_eq v]; exact hin_v v))
  intro z hz
  obtain ⟨hz_gt, hvz⟩ := (Finset.mem_filter.mp hz).2
  let Yz := Finset.univ.filter fun y : V ↦ (σ.symm y).1 < (σ.symm z).1 ∧ D.Adj y z
  have hv_mem_Yz : v ∈ Yz := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_idx ▸ hz_gt, hvz⟩
  have hle := usedC1_card_le_inNeighbors hD hdisj hc₀ hz_gt.le
  have hsub : (Finset.univ.filter fun y : V ↦ (σ.symm y).1 < m ∧ D.Adj y z) ⊆ Yz.erase v :=
    fun y hy ↦ by
      obtain ⟨hy_lt, hyz⟩ := (Finset.mem_filter.mp hy).2
      have hy_ne : y ≠ v := fun h ↦ by rw [h, hv_idx] at hy_lt; exact Nat.lt_irrefl m hy_lt
      exact Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega, hyz⟩⟩
  have hcard_er : (Yz.erase v).card = Yz.card - 1 := Finset.card_erase_of_mem hv_mem_Yz
  have hYz_le : Yz.card ≤ d := by rw [hncard_eq z]; exact hin_v z
  have husedC1_z : (usedC1 C₁ c₀ z).card ≤ d - 1 :=
    (hle.trans (Finset.card_le_card hsub)).trans (by omega)
  have hu := Finset.card_union_le (usedC1 C₁ c₀ v) (usedC1 C₁ c₀ z)
  rw [show v = σ ⟨m, hm⟩ from rfl] at husedC1_v hu
  rw [hC₁_card]
  omega

/-! ### Key oriented edge-coloring theorems (`7d + 2k - 3`) -/

/-- If `1 ≤ k`, `1 ≤ d`, and a finite simple graph `G` on a `Fintype` vertex type `V` admits an
orientation `D` with `D.outDegree v ≤ d` at every vertex, then `G` is `1 mod k`
`(7 * d + 2 * k - 3)`-edge-colorable. -/
theorem isModEdgeColorable_of_isOrientationOf_outDegree_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G) {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hout : ∀ v : V, D.outDegree v ≤ d) :
    G.IsModEdgeColorable k (7 * d + 2 * k - 3) := by
  classical
  obtain ⟨σ, hin⟩ := D.exists_equiv_fin_ncard_inNeighbors_lt_le hout
  let n₁ : ℕ := 3 * d - 1
  let n₂ : ℕ := 4 * d + 2 * k - 2
  have hn_eq : n₁ + n₂ = 7 * d + 2 * k - 3 := by omega
  let C₁ : Finset (Fin n₁ ⊕ Fin n₂) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let C₂ : Finset (Fin n₁ ⊕ Fin n₂) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hC₁_card : C₁.card = n₁ := by simp [C₁]
  have hC₂_card : C₂.card = n₂ := by simp [C₂]
  have hdisj : Disjoint C₁ C₂ := disjoint_inl_inr
  have hin_bound : ∀ x : V,
      ({y : V | (σ.symm y).1 < (σ.symm x).1 ∧ D.Adj y x} : Set V).ncard ≤ d := fun x ↦ by
    let i := σ.symm x
    have himg : (σ.symm '' {y : V | (σ.symm y).1 < (σ.symm x).1 ∧ D.Adj y x}) =
        {j : Fin (Fintype.card V) | j < i ∧ D.Adj (σ j) (σ i)} := by
      ext j
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨y, ⟨hlt, hadj⟩, h⟩ ↦ h ▸ ⟨hlt, by simpa [i] using hadj⟩,
        fun ⟨hlt, hadj⟩ ↦ ⟨σ j, ⟨by simpa using hlt, by simpa [i] using hadj⟩,
          σ.symm_apply_apply j⟩⟩
    rw [← Set.ncard_image_of_injective _ σ.symm.injective, himg]
    exact hin i
  have hstep : ∀ m : ℕ, m ≤ Fintype.card V →
      ∃ c : Sym2 V → Option (Fin n₁ ⊕ Fin n₂), IsGoodPartial G D C₁ C₂ k σ m c := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨fun _ ↦ none, isGoodPartial_zero G D C₁ C₂ k σ⟩
    | succ m ih =>
      intro hm_le
      have hm : m < Fintype.card V := hm_le
      obtain ⟨c₀, hc₀⟩ := ih (Nat.le_of_lt hm)
      let v : V := σ ⟨m, hm⟩
      have hv_idx : (σ.symm v).1 = m := congrArg Fin.val (σ.symm_apply_apply ⟨m, hm⟩)
      let Uplus := Finset.univ.filter fun z : V ↦ m < (σ.symm z).1 ∧ D.Adj v z
      let Rverts := Finset.univ.filter fun w : V ↦ m < (σ.symm w).1 ∧ D.Adj w v
      have hUplus_card : Uplus.card ≤ d := by
        calc Uplus.card
            ≤ #(Finset.univ.filter fun z : V ↦ D.Adj v z) :=
                Finset.card_le_card fun z hz ↦ Finset.mem_filter.mpr
                  ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.2⟩
          _ = D.outDegree v := (D.outDegree_eq_card_filter v).symm
          _ ≤ d := hout v
      have hstep1 := step1_bound_of_in_bound hD hdisj hC₁_card σ hm hc₀ hUplus_card hin_bound
      have husedX_v : (usedX D C₂ c₀ v).card ≤ d :=
        (usedX_card_le_outNeighbors D C₂ c₀ v).trans (hout v)
      have husedX_w : ∀ w ∈ Rverts, (usedX D C₂ c₀ w).card ≤ d - 1 := fun w hw ↦ by
        obtain ⟨hw_gt, hwv⟩ := (Finset.mem_filter.mp hw).2
        let Nout := Finset.univ.filter fun y : V ↦ D.Adj w y
        have hv_mem : v ∈ Nout := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hwv⟩
        have hle := usedX_card_le_outNeighbors_earlier hc₀ hw_gt
        have hsub : (Finset.univ.filter fun y : V ↦ (σ.symm y).1 < m ∧ D.Adj w y) ⊆
            Nout.erase v := fun y hy ↦ by
          obtain ⟨hy_lt, hwy⟩ := (Finset.mem_filter.mp hy).2
          have hy_ne : y ≠ v := fun h ↦ by rw [h, hv_idx] at hy_lt; exact Nat.lt_irrefl m hy_lt
          exact Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hwy⟩⟩
        have hcard_er : (Nout.erase v).card = Nout.card - 1 := Finset.card_erase_of_mem hv_mem
        have hNout_le : Nout.card ≤ d := by
          simpa [Nout, D.outDegree_eq_card_filter w] using hout w
        exact (hle.trans (Finset.card_le_card hsub)).trans (by omega)
      have hrem_eq := Finset.card_sdiff_add_card_eq_card (usedX_subset D C₂ c₀ v)
      have hrem_ge : d + k ≤ (C₂ \ usedX D C₂ c₀ v).card := by omega
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hrem_ge
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      let B := (C₂ \ usedX D C₂ c₀ v) \ A
      have hB_eq := Finset.card_sdiff_add_card_eq_card hAsub
      have hB_card : 2 * d + k - 2 ≤ B.card := by dsimp only [B]; omega
      have hBbound : ∀ w ∈ Rverts, (usedX D C₂ c₀ w ∩ B).card + (A.card - 1) ≤ B.card :=
        fun w hw ↦ by
          have h1 : (usedX D C₂ c₀ w ∩ B).card ≤ d - 1 :=
            (Finset.card_le_card Finset.inter_subset_left).trans (husedX_w w hw)
          omega
      have hAavail : ∀ w ∈ Rverts, k + 1 ≤ (A \ usedX D C₂ c₀ w).card := fun w hw ↦ by
        have h1 := Finset.card_sdiff_add_card_inter A (usedX D C₂ c₀ w)
        have h2 : (A ∩ usedX D C₂ c₀ w).card ≤ d - 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (husedX_w w hw)
        omega
      exact extend_isGoodPartial hD hdisj hk σ hm hc₀ hstep1 A B hAne
        disjoint_sdiff_self_right hAsub Finset.sdiff_subset hAavail hBbound
  obtain ⟨c_tot, hc_tot⟩ := hstep (Fintype.card V) le_rfl
  have hcol := isModEdgeColorable_of_isGoodPartial hD hdisj σ hc_tot
  rwa [hC₁_card, hC₂_card, hn_eq] at hcol

/-- If `1 ≤ k`, `1 ≤ d`, and a finite simple graph `G` on a `Fintype` vertex type `V` admits an
orientation `D` with `D.outDegree v ≤ d` at every vertex, then
`G.modEdgeChromaticIndex k ≤ 7 * d + 2 * k - 3`. -/
theorem modEdgeChromaticIndex_le_of_isOrientationOf_outDegree_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G) {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hout : ∀ v : V, D.outDegree v ≤ d) :
    G.modEdgeChromaticIndex k ≤ ((7 * d + 2 * k - 3 : ℕ) : ℕ∞) :=
  (isModEdgeColorable_of_isOrientationOf_outDegree_le hD hk hd hout).modEdgeChromaticIndex_le

/-- If `1 ≤ k`, `1 ≤ d`, and a finite simple graph `G` admits an orientation `D` whose
out-neighborhoods satisfy `(D.outNeighborSet v).ncard ≤ d` at every vertex, then `G` is `1 mod k`
`(7 * d + 2 * k - 3)`-edge-colorable. -/
theorem isModEdgeColorable_of_isOrientationOf_outNeighborSet_le {V : Type u} [Finite V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G) {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hout : ∀ v : V, (D.outNeighborSet v).ncard ≤ d) :
    G.IsModEdgeColorable k (7 * d + 2 * k - 3) := by
  let _ : Fintype V := Fintype.ofFinite V
  refine isModEdgeColorable_of_isOrientationOf_outDegree_le hD hk hd fun v ↦ ?_
  rw [D.outDegree_eq_ncard]
  exact hout v

/-- If `1 ≤ k`, `1 ≤ d`, and a finite simple graph `G` admits an orientation `D` whose
out-neighborhoods satisfy `(D.outNeighborSet v).ncard ≤ d` at every vertex, then
`G.modEdgeChromaticIndex k ≤ 7 * d + 2 * k - 3`. -/
theorem modEdgeChromaticIndex_le_of_isOrientationOf_outNeighborSet_le {V : Type u} [Finite V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G) {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hout : ∀ v : V, (D.outNeighborSet v).ncard ≤ d) :
    G.modEdgeChromaticIndex k ≤ ((7 * d + 2 * k - 3 : ℕ) : ℕ∞) :=
  (isModEdgeColorable_of_isOrientationOf_outNeighborSet_le hD hk hd hout).modEdgeChromaticIndex_le

end Papers.arxiv_2403_03614
