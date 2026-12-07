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
# Split-Ordering Mod `k` Edge-Coloring Engine (`arXiv:2403.03614v3`)

Formalizes the tweaked split-ordering edge-coloring procedure described in the closing remark of
Section 2 of Nweit–Yang (`arXiv:2403.03614v3`), *"On the mod $k$ chromatic index of graphs"*,
proved completely under standard Lean axioms:

Given an orientation `D` of a finite simple graph `G` and a sink subset `I : Set V` such that
every vertex `u ∉ I` has at most `d₀` out-neighbors outside `I` and at most `k - 1` out-neighbors
in `I` (with `2 ≤ k` and `2 * k - 2 ≤ d₀`), ordering `I` before a backward-peeling ordering of
`Iᶜ` and allowing incoming stars at `v` to reuse previously assigned outgoing `C₂`-colors of `v`
with multiplicity `0 mod k` yields a `1 mod k` edge coloring using `7 * d₀ + 3 * k - 4` colors.
Specializing to `d₀ = 24 * k - 12` yields `171 * k - 88` colors on `G \ H` and the exact
`171 * k - 87` bound on `G`.

## Main declarations

- `Papers.arxiv_2403_03614.isModEdgeColorable_of_split_orientation`
- `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_of_split_orientation`

## Source correspondence

- `mkkk-11-07-dmtcs-episciences.tex` (`arXiv:2403.03614v3`):
  - Section 2 `\remark` (`lines 413–418`), tweaking Lemma `\label{Key}` (`lines 258–369`) along
    the split linear ordering `σ'`:
    `isModEdgeColorable_of_split_orientation`,
    `modEdgeChromaticIndex_le_of_split_orientation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_03614

open Finset SimpleGraph

universe u

/-! ### Split partial-coloring invariant and step-by-step extension -/

private def IsSplitGoodPartial {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (D : Digraph V) (C₁ C₂ : Finset α) (k : ℕ)
    (σ : Fin (Fintype.card V) ≃ V) (m : ℕ) (c : Sym2 V → Option α) : Prop :=
  (∀ e, (c e).isSome → e ∈ G.edgeSet) ∧
  (∀ u x, D.Adj u x → ((c s(u, x)).isSome ↔ (σ.symm u).1 < m ∨ (σ.symm x).1 < m)) ∧
  (∀ u x a, D.Adj u x → c s(u, x) = some a →
    ((σ.symm u).1 < (σ.symm x).1 → a ∈ C₁) ∧
    ((σ.symm x).1 < (σ.symm u).1 → a ∈ C₂)) ∧
  (∀ x w₁ w₂ a, a ∈ C₁ → c s(x, w₁) = some a → c s(x, w₂) = some a → w₁ = w₂) ∧
  (∀ u w₁ w₂ a, D.Adj u w₁ → D.Adj u w₂ → c s(u, w₁) = some a → c s(u, w₂) = some a → w₁ = w₂) ∧
  (∀ y, (σ.symm y).1 < m → ∀ a ∈ C₂,
    ({z : V | c s(y, z) = some a} : Set V).Nonempty →
    ({z : V | c s(y, z) = some a} : Set V).ncard ≡ 1 [MOD k])

private lemma isSplitGoodPartial_zero {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (D : Digraph V) (C₁ C₂ : Finset α) (k : ℕ)
    (σ : Fin (Fintype.card V) ≃ V) :
    IsSplitGoodPartial G D C₁ C₂ k σ 0 (fun _ ↦ none) :=
  ⟨fun _ h ↦ by simp at h, fun _ _ _ ↦ by simp, fun _ _ _ _ h ↦ by simp at h,
    fun _ _ _ _ _ h ↦ by simp at h, fun _ _ _ _ _ _ h ↦ by simp at h,
    fun _ hy ↦ by simp at hy⟩

private lemma usedC1_card_le_inNeighbors {V α : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {C₁ C₂ : Finset α} (hdisj : Disjoint C₁ C₂) {k : ℕ} {σ : Fin (Fintype.card V) ≃ V}
    {m : ℕ} {c₀ : Sym2 V → Option α} (hc₀ : IsSplitGoodPartial G D C₁ C₂ k σ m c₀) {x : V}
    (hmx : m ≤ (σ.symm x).1) :
    (usedC1 C₁ c₀ x).card ≤
      #(Finset.univ.filter fun y : V ↦ (σ.symm y).1 < m ∧ D.Adj y x) := by
  classical
  obtain ⟨h₀edge, h₀dom, h₀part, _, _, _⟩ := hc₀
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
    simp only [hex, ↓reduceDIte]
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hy_lt, hyx⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have hex₁ := (mem_usedC1.mp (Finset.mem_coe.mp ha₁)).2
    have hex₂ := (mem_usedC1.mp (Finset.mem_coe.mp ha₂)).2
    simp only [hex₁, hex₂, ↓reduceDIte] at heq
    exact Option.some.inj (hex₁.choose_spec.symm.trans
      (congrArg (fun y ↦ c₀ s(x, y)) heq |>.trans hex₂.choose_spec))

private lemma usedX_card_le_outNeighbors_earlier {V α : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} [DecidableRel D.Adj]
    {C₁ C₂ : Finset α} {k : ℕ} {σ : Fin (Fintype.card V) ≃ V}
    {m : ℕ} {c₀ : Sym2 V → Option α} (hc₀ : IsSplitGoodPartial G D C₁ C₂ k σ m c₀)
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
    simp only [hex, ↓reduceDIte]
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hy_lt, hwy⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have hex₁ := (mem_usedX.mp (Finset.mem_coe.mp ha₁)).2
    have hex₂ := (mem_usedX.mp (Finset.mem_coe.mp ha₂)).2
    simp only [hex₁, hex₂, ↓reduceDIte] at heq
    exact Option.some.inj (hex₁.choose_spec.2.symm.trans
      (congrArg (fun y ↦ c₀ s(w, y)) heq |>.trans hex₂.choose_spec.2))

private lemma step1_bound_of_in_bound {V α : Type*} [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {C₁ C₂ : Finset α} (hdisj : Disjoint C₁ C₂) {k d : ℕ} (hC₁_card : C₁.card = 3 * d - 1)
    (σ : Fin (Fintype.card V) ≃ V) {m : ℕ} (hm : m < Fintype.card V)
    {c₀ : Sym2 V → Option α} (hc₀ : IsSplitGoodPartial G D C₁ C₂ k σ m c₀)
    (hUplus_le : #(Finset.univ.filter fun z : V ↦
      m < (σ.symm z).1 ∧ D.Adj (σ ⟨m, hm⟩) z) ≤ d)
    (hin_v : ∀ x : V, x = σ ⟨m, hm⟩ ∨ (m < (σ.symm x).1 ∧ D.Adj (σ ⟨m, hm⟩) x) →
      ({y : V | (σ.symm y).1 < (σ.symm x).1 ∧ D.Adj y x} : Set V).ncard ≤ d) :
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
          Finset.univ.filter fun y : V ↦ (σ.symm y).1 < (σ.symm v).1 ∧ D.Adj y v := by
      intro y hy
      obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hv_idx ▸ hlt, hadj⟩
    exact hle.trans
      ((Finset.card_le_card hsub).trans (by rw [hncard_eq v]; exact hin_v v (Or.inl rfl)))
  intro z hz
  obtain ⟨hz_gt, hvz⟩ := (Finset.mem_filter.mp hz).2
  let Yz := Finset.univ.filter fun y : V ↦ (σ.symm y).1 < (σ.symm z).1 ∧ D.Adj y z
  have hv_mem_Yz : v ∈ Yz := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_idx ▸ hz_gt, hvz⟩
  have hle := usedC1_card_le_inNeighbors hD hdisj hc₀ hz_gt.le
  have hsub : (Finset.univ.filter fun y : V ↦ (σ.symm y).1 < m ∧ D.Adj y z) ⊆ Yz.erase v := by
    intro y hy
    obtain ⟨hy_lt, hyz⟩ := (Finset.mem_filter.mp hy).2
    have hy_ne : y ≠ v := fun h ↦ by rw [h, hv_idx] at hy_lt; exact Nat.lt_irrefl m hy_lt
    exact Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega, hyz⟩⟩
  have hcard_er : (Yz.erase v).card = Yz.card - 1 := Finset.card_erase_of_mem hv_mem_Yz
  have hYz_le : Yz.card ≤ d := by
    rw [hncard_eq z]
    exact hin_v z (Or.inr ⟨hz_gt, hvz⟩)
  have husedC1_z : (usedC1 C₁ c₀ z).card ≤ d - 1 := (hle.trans (Finset.card_le_card hsub)).trans
    (by omega)
  have hu := Finset.card_union_le (usedC1 C₁ c₀ v) (usedC1 C₁ c₀ z)
  rw [show v = σ ⟨m, hm⟩ from rfl] at husedC1_v hu
  rw [hC₁_card]
  omega

private lemma extend_isSplitGoodPartial {V α : Type*} [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {C₁ C₂ : Finset α} (hdisj : Disjoint C₁ C₂) {k : ℕ} (hk : 1 ≤ k)
    (σ : Fin (Fintype.card V) ≃ V) {m : ℕ} (hm : m < Fintype.card V)
    {c₀ : Sym2 V → Option α} (hc₀ : IsSplitGoodPartial G D C₁ C₂ k σ m c₀)
    (hstep1 : ∀ z ∈ Finset.univ.filter (fun z : V ↦ m < (σ.symm z).1 ∧ D.Adj (σ ⟨m, hm⟩) z),
      (usedC1 C₁ c₀ (σ ⟨m, hm⟩) ∪ usedC1 C₁ c₀ z).card +
        #(Finset.univ.filter (fun z : V ↦ m < (σ.symm z).1 ∧ D.Adj (σ ⟨m, hm⟩) z)) ≤ C₁.card)
    (A : Finset α) (hAne : A.Nonempty)
    (hUX_sub : usedX D C₂ c₀ (σ ⟨m, hm⟩) ⊆ A) (hA_sub : A ⊆ C₂)
    (hAavail : ∀ w ∈ Finset.univ.filter (fun w : V ↦ m < (σ.symm w).1 ∧ D.Adj w (σ ⟨m, hm⟩)),
      k + 1 ≤ (A \ usedX D C₂ c₀ w).card)
    (hBbound : ∀ w ∈ Finset.univ.filter (fun w : V ↦ m < (σ.symm w).1 ∧ D.Adj w (σ ⟨m, hm⟩)),
      (usedX D C₂ c₀ w ∩ (C₂ \ A)).card + (A.card - 1) ≤ (C₂ \ A).card) :
    ∃ c₂ : Sym2 V → Option α, IsSplitGoodPartial G D C₁ C₂ k σ (m + 1) c₂ := by
  classical
  have : Nonempty α := ⟨hAne.choose⟩
  let v : V := σ ⟨m, hm⟩
  have hv_idx : (σ.symm v).1 = m := congrArg Fin.val (σ.symm_apply_apply ⟨m, hm⟩)
  let Uplus : Finset V := Finset.univ.filter fun z : V ↦ m < (σ.symm z).1 ∧ D.Adj v z
  let Rverts : Finset V := Finset.univ.filter fun w : V ↦ m < (σ.symm w).1 ∧ D.Adj w v
  have hv_not_Uplus : v ∉ Uplus := fun h ↦ by have := (Finset.mem_filter.mp h).2.1; omega
  have hv_not_Rverts : v ∉ Rverts := fun h ↦ by have := (Finset.mem_filter.mp h).2.1; omega
  obtain ⟨h₀edge, h₀dom, h₀part, h₀c1, h₀out, h₀mod⟩ := hc₀
  obtain ⟨col₁, hcol₁_inj, hcol₁_avoid⟩ := exists_injOn_avoiding Uplus C₁
    (fun z ↦ usedC1 C₁ c₀ v ∪ usedC1 C₁ c₀ z) hstep1
  let c₁ : Sym2 V → Option α := updateStar v Uplus col₁ c₀
  have hc₁_edge : ∀ e, (c₁ e).isSome → e ∈ G.edgeSet := fun e he ↦ by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp he
    rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ e a).mp ha with
      ⟨w, hw, rfl, _⟩ | ⟨_, hprev⟩
    · exact (G.mem_edgeSet).mpr (hD.adj_of_adj (Finset.mem_filter.mp hw).2.2)
    · exact h₀edge e (by simp [hprev])
  have hc₁_c1 : ∀ x w₁ w₂ a, a ∈ C₁ → c₁ s(x, w₁) = some a → c₁ s(x, w₂) = some a → w₁ = w₂ := by
    intro x w₁ w₂ a haC1 h1 h2
    have hcontra : ∀ z ∈ Uplus, ∀ u w, s(u, w) = s(v, z) → col₁ z = a →
        ∀ w', c₀ s(u, w') = some a → False := fun z hz u w huw hcol w' hprev ↦ by
      have hnot := (hcol₁_avoid z hz).2
      rcases Sym2.mem_iff.mp (huw ▸ Sym2.mem_mk_left u w) with rfl | rfl
      · exact hnot (Finset.mem_union_left _ (mem_usedC1.mpr ⟨hcol ▸ haC1, w', hcol ▸ hprev⟩))
      · exact hnot (Finset.mem_union_right _ (mem_usedC1.mpr ⟨hcol ▸ haC1, w', hcol ▸ hprev⟩))
    rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(x, w₁) a).mp h1 with
      ⟨z₁, hz₁, h1eq, h1col⟩ | ⟨_, h1prev⟩ <;>
    rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(x, w₂) a).mp h2 with
      ⟨z₂, hz₂, h2eq, h2col⟩ | ⟨_, h2prev⟩
    · cases hcol₁_inj hz₁ hz₂ (h1col.trans h2col.symm)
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
  have hc₁_c0_pres : ∀ u x, ((σ.symm u).1 < m ∨ (σ.symm x).1 < m) → c₁ s(u, x) = c₀ s(u, x) := by
    intro u x hlt
    refine updateStar_of_ne col₁ c₀ fun w hw heq ↦ ?_
    have hw_idx := (Finset.mem_filter.mp hw).2.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let UX : Finset α := usedX D C₂ c₀ v
  let B : Finset α := C₂ \ A
  have hABdisj : Disjoint A B := disjoint_sdiff_self_right
  obtain ⟨W₁, colA, hW₁sub, hW₁rem_lt, hcolA_avail, hcolA_mod0, hcolA_mod1⟩ :=
    exists_max_modEq_mixed_partial_assignment hk Rverts A UX hUX_sub hAne
      (fun w ↦ A \ usedX D C₂ c₀ w) fun w hw ↦ ⟨Finset.sdiff_subset, hAavail w hw⟩
  let W₂ := Rverts \ W₁
  have hW₂_card : W₂.card ≤ A.card - 1 := by dsimp only [W₂]; omega
  obtain ⟨colB, hcolB_inj, hcolB_avoid⟩ :=
    exists_injOn_avoiding W₂ B (fun w ↦ usedX D C₂ c₀ w ∩ B)
      fun w hw ↦ (Nat.add_le_add_left hW₂_card _).trans (hBbound w (Finset.sdiff_subset hw))
  let col₂ : V → α := fun w ↦ if w ∈ W₁ then colA w else colB w
  let c₂ : Sym2 V → Option α := updateStar v Rverts col₂ c₁
  have hcol₂_C₂ : ∀ w ∈ Rverts, col₂ w ∈ C₂ := fun w hw ↦ by
    by_cases hw1 : w ∈ W₁ <;> simp only [col₂, hw1, ↓reduceIte]
    · exact hA_sub (Finset.sdiff_subset (hcolA_avail w hw1))
    · exact Finset.sdiff_subset (hcolB_avoid w (Finset.mem_sdiff.mpr ⟨hw, hw1⟩)).1
  have hcol₂_not_usedX_w : ∀ w ∈ Rverts, col₂ w ∉ usedX D C₂ c₀ w := fun w hw ↦ by
    by_cases hw1 : w ∈ W₁ <;> simp only [col₂, hw1, ↓reduceIte]
    · exact (Finset.mem_sdiff.mp (hcolA_avail w hw1)).2
    · have hbw := hcolB_avoid w (Finset.mem_sdiff.mpr ⟨hw, hw1⟩)
      exact fun hu ↦ hbw.2 (Finset.mem_inter.mpr ⟨hu, hbw.1⟩)
  have hRverts_disj_Uplus : ∀ w ∈ Rverts, ∀ z ∈ Uplus, s(v, w) ≠ s(v, z) := fun w hw z hz heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hwv⟩
    · exact hD.isOriented.not_adj_symm (Finset.mem_filter.mp hz).2.2 (Finset.mem_filter.mp hw).2.2
    · exact hv_not_Rverts (hwv ▸ hw)
  have hc₂_old_pres : ∀ u x, ((σ.symm u).1 < m ∨ (σ.symm x).1 < m) → c₂ s(u, x) = c₀ s(u, x) := by
    intro u x hlt
    rw [← hc₁_c0_pres u x hlt]
    refine updateStar_of_ne col₂ c₁ fun w hw heq ↦ ?_
    have hw_idx := (Finset.mem_filter.mp hw).2.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hc₂_step1_pres : ∀ z ∈ Uplus, c₂ s(v, z) = some (col₁ z) := fun z hz ↦
    (updateStar_of_ne col₂ c₁ fun w hw heq ↦ hRverts_disj_Uplus w hw z hz heq).trans
      (updateStar_mk_self hv_not_Uplus col₁ c₀ hz)
  have hc₂_step2_pres : ∀ w ∈ Rverts, c₂ s(w, v) = some (col₂ w) := fun w hw ↦
    updateStar_mk_self_swap hv_not_Rverts col₂ c₁ hw
  refine ⟨c₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
        ⟨_, _, hweq, _⟩ | ⟨_, hprev⟩
      · rcases Sym2.eq_iff.mp hweq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(u, x) a).mp hprev with
          ⟨_, _, hzeq, _⟩ | ⟨_, hprev0⟩
        · rcases Sym2.eq_iff.mp hzeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · have h0 := (h₀dom u x hux).mp (by simp [hprev0])
          omega
    · rintro (hu | hx)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hu_lt | hu_eq
        · rw [hc₂_old_pres u x (Or.inl hu_lt)]
          exact (h₀dom u x hux).mpr (Or.inl hu_lt)
        · cases σ.symm.injective (Fin.ext (hu_eq.trans hv_idx.symm))
          by_cases hx_lt : (σ.symm x).1 < m
          · rw [hc₂_old_pres v x (Or.inr hx_lt)]
            exact (h₀dom v x hux).mpr (Or.inr hx_lt)
          · have hx_ne : (σ.symm x).1 ≠ m := fun h ↦ hD.isLoopless.ne_of_adj hux
              (σ.symm.injective (Fin.ext (h.trans hv_idx.symm))).symm
            rw [hc₂_step1_pres x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega, hux⟩)]
            rfl
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hx_lt | hx_eq
        · rw [hc₂_old_pres u x (Or.inr hx_lt)]
          exact (h₀dom u x hux).mpr (Or.inr hx_lt)
        · cases σ.symm.injective (Fin.ext (hx_eq.trans hv_idx.symm))
          by_cases hu_lt : (σ.symm u).1 < m
          · rw [hc₂_old_pres u v (Or.inl hu_lt)]
            exact (h₀dom u v hux).mpr (Or.inl hu_lt)
          · have hu_ne : (σ.symm u).1 ≠ m := fun h ↦
              hD.isLoopless.ne_of_adj hux (σ.symm.injective (Fin.ext (h.trans hv_idx.symm)))
            rw [hc₂_step2_pres u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega, hux⟩)]
            rfl
  · intro u x a hux hcol
    rcases (updateStar_eq_some_iff hv_not_Rverts col₂ c₁ s(u, x) a).mp hcol with
      ⟨w, hw, hweq, rfl⟩ | ⟨_, hprev⟩
    · obtain ⟨hw_gt, hwv⟩ := (Finset.mem_filter.mp hw).2
      rcases Sym2.eq_iff.mp hweq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hD.isOriented.not_adj_symm hux hwv).elim
      · exact ⟨fun h ↦ by omega, fun _ ↦ hcol₂_C₂ u hw⟩
    · rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(u, x) a).mp hprev with
        ⟨z, hz, hzeq, rfl⟩ | ⟨_, hprev0⟩
      · obtain ⟨hz_gt, hvz⟩ := (Finset.mem_filter.mp hz).2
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
    have hc0_of_C2 : ∀ w ∈ Rverts, col₂ w = a → ∀ w', D.Adj w w' → c₁ s(w, w') = some a → False :=
      fun w hw hcol w' hww' hprev ↦ by
        have haC2 : a ∈ C₂ := hcol ▸ hcol₂_C₂ w hw
        rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(w, w') a).mp hprev with
          ⟨z, hz, _, rfl⟩ | ⟨_, h0⟩
        · exact Finset.disjoint_right.mp hdisj haC2 (hcol₁_avoid z hz).1
        · exact (hcol ▸ hcol₂_not_usedX_w w hw) (mem_usedX.mpr ⟨haC2, w', hww', h0⟩)
    rcases (updateStar_eq_some_iff hv_not_Rverts col₂ c₁ s(u, w₁) a).mp h1 with
      ⟨x₁, hx₁, h1eq, h1col⟩ | ⟨_, h1prev⟩ <;>
    rcases (updateStar_eq_some_iff hv_not_Rverts col₂ c₁ s(u, w₂) a).mp h2 with
      ⟨x₂, hx₂, h2eq, h2col⟩ | ⟨_, h2prev⟩
    · rcases Sym2.eq_iff.mp h1eq with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · exact (hD.isOriented.not_adj_symm hu₁ (Finset.mem_filter.mp hx₁).2.2).elim
      · rcases Sym2.eq_iff.mp h2eq with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
        · exact (hD.isOriented.not_adj_symm hu₂ (Finset.mem_filter.mp hx₂).2.2).elim
        · rfl
    · rcases Sym2.eq_iff.mp h1eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hD.isOriented.not_adj_symm hu₁ (Finset.mem_filter.mp hx₁).2.2).elim
      · exact (hc0_of_C2 u hx₁ h1col w₂ hu₂ h2prev).elim
    · rcases Sym2.eq_iff.mp h2eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hD.isOriented.not_adj_symm hu₂ (Finset.mem_filter.mp hx₂).2.2).elim
      · exact (hc0_of_C2 u hx₂ h2col w₁ hu₁ h1prev).elim
    · exact hc₁_out u w₁ w₂ a hu₁ hu₂ h1prev h2prev
  · intro y hy_lt a haC2 hne
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy_lt) with hy_m | hy_eq
    · have hset_eq :
          ({z : V | c₂ s(y, z) = some a} : Set V) = {z : V | c₀ s(y, z) = some a} := by
        ext z; simp only [Set.mem_ofPred_eq, hc₂_old_pres y z (Or.inl hy_m)]
      rw [hset_eq]
      exact h₀mod y hy_m a haC2 (hset_eq ▸ hne)
    · cases σ.symm.injective (Fin.ext (hy_eq.trans hv_idx.symm))
      let Xa : Finset V := Finset.univ.filter fun z : V ↦ D.Adj v z ∧ c₀ s(v, z) = some a
      let Ra : Finset V := Rverts.filter fun w : V ↦ col₂ w = a
      have hXa_Ra_disj : Disjoint Xa Ra := Finset.disjoint_left.mpr fun z hzX hzR ↦
        hD.isOriented.not_adj_symm (Finset.mem_filter.mp hzX).2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hzR).1).2.2
      have hset_eq :
          ({z : V | c₂ s(v, z) = some a} : Set V) = ((Xa ∪ Ra : Finset V) : Set V) := by
        ext z
        simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe,
          Finset.mem_filter, Finset.mem_univ, true_and, Xa, Ra]
        constructor
        · intro hc₂z
          by_cases hzR : z ∈ Rverts
          · exact Or.inr ⟨hzR,
              Option.some.inj ((updateStar_mk_self hv_not_Rverts col₂ c₁ hzR).symm.trans hc₂z)⟩
          · have hneR : ∀ w ∈ Rverts, s(v, w) ≠ s(v, z) := fun w hw heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact hzR hw
              · exact hv_not_Rverts hw
            have hc₁z : c₁ s(v, z) = some a := (updateStar_of_ne col₂ c₁ hneR).symm.trans hc₂z
            have hc₀z : c₀ s(v, z) = some a := by
              rcases (updateStar_eq_some_iff hv_not_Uplus col₁ c₀ s(v, z) a).mp hc₁z with
                ⟨u, hu, _, rfl⟩ | ⟨_, hc₀z⟩
              · exact (Finset.disjoint_left.mp hdisj (hcol₁_avoid u hu).1 haC2).elim
              · exact hc₀z
            rcases hD.adj_or_adj_of_adj
              ((G.mem_edgeSet).mp (h₀edge s(v, z) (by simp [hc₀z]))) with hvz | hzv
            · exact Or.inl ⟨hvz, hc₀z⟩
            · have hc₀zv : c₀ s(z, v) = some a := by rwa [Sym2.eq_swap]
              have hdom := (h₀dom z v hzv).mp (by simp [hc₀zv])
              exact (Finset.disjoint_left.mp hdisj
                ((h₀part z v a hzv hc₀zv).1 (by omega)) haC2).elim
        · rintro (⟨hvz, hc₀z⟩ | ⟨hzR, rfl⟩)
          · have hneR : ∀ w ∈ Rverts, s(v, w) ≠ s(v, z) := fun w hw heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact hD.isOriented.not_adj_symm hvz (Finset.mem_filter.mp hw).2.2
              · exact hv_not_Rverts hw
            have hneU : ∀ u ∈ Uplus, s(v, u) ≠ s(v, z) := fun u hu heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · have hdom := (h₀dom v u hvz).mp (by simp [hc₀z])
                have hu_gt := (Finset.mem_filter.mp hu).2.1
                omega
              · exact hv_not_Uplus hu
            exact (updateStar_of_ne col₂ c₁ hneR).trans
              ((updateStar_of_ne col₁ c₀ hneU).trans hc₀z)
          · exact updateStar_mk_self hv_not_Rverts col₂ c₁ hzR
      have hne_union : (Xa ∪ Ra).Nonempty := Finset.coe_nonempty.mp (hset_eq ▸ hne)
      rw [hset_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hXa_Ra_disj]
      have hXa_empty_of_not_UX : a ∉ UX → Xa = ∅ := fun hnot ↦
        Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
          hnot (mem_usedX.mpr ⟨haC2, z, (Finset.mem_filter.mp hz).2.1,
            (Finset.mem_filter.mp hz).2.2⟩)
      by_cases haA : a ∈ A
      · have hRa_eq : Ra = W₁.filter fun w ↦ colA w = a := by
          ext w
          simp only [Ra, Finset.mem_filter, col₂]
          refine ⟨fun ⟨hwR, hcol⟩ ↦ ?_, fun ⟨hw1, hcol⟩ ↦ ⟨hW₁sub hw1, by simpa [hw1] using hcol⟩⟩
          by_cases hw1 : w ∈ W₁
          · exact ⟨hw1, by simpa [hw1] using hcol⟩
          · simp only [hw1, ↓reduceIte] at hcol
            exact (Finset.disjoint_left.mp hABdisj haA
              (hcol ▸ (hcolB_avoid w (Finset.mem_sdiff.mpr ⟨hwR, hw1⟩)).1)).elim
        by_cases haUX : a ∈ UX
        · obtain ⟨_, z₀, hvz₀, hc₀z₀⟩ := mem_usedX.mp haUX
          have hXa_sing : Xa = {z₀} := by
            ext z
            simp only [Xa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨hvz, hc₀z⟩ ↦ h₀out v z z₀ a hvz hvz₀ hc₀z hc₀z₀,
              fun h ↦ h ▸ ⟨hvz₀, hc₀z₀⟩⟩
          rw [hXa_sing, Finset.card_singleton, hRa_eq]
          simpa using (Nat.ModEq.refl 1).add (hcolA_mod0 a haUX)
        · have hXa_emp := hXa_empty_of_not_UX haUX
          rw [hXa_emp, Finset.empty_union] at hne_union
          rw [hXa_emp, Finset.card_empty, zero_add, hRa_eq]
          exact hcolA_mod1 a (Finset.mem_sdiff.mpr ⟨haA, haUX⟩) (hRa_eq ▸ hne_union)
      · have hXa_emp := hXa_empty_of_not_UX fun h ↦ haA (hUX_sub h)
        rw [hXa_emp, Finset.empty_union] at hne_union
        have hRa_eq : Ra = W₂.filter fun w ↦ colB w = a := by
          ext w
          simp only [Ra, Finset.mem_filter, col₂, W₂, Finset.mem_sdiff]
          refine ⟨fun ⟨hwR, hcol⟩ ↦ ?_, fun ⟨⟨hwR, hw1⟩, hcol⟩ ↦ ⟨hwR, by simpa [hw1] using hcol⟩⟩
          by_cases hw1 : w ∈ W₁
          · simp only [hw1, ↓reduceIte] at hcol
            exact (haA (hcol ▸ Finset.sdiff_subset (hcolA_avail w hw1))).elim
          · exact ⟨⟨hwR, hw1⟩, by simpa [hw1] using hcol⟩
        obtain ⟨w₀, hw₀⟩ := hRa_eq ▸ hne_union
        obtain ⟨hw₀_mem, hw₀_col⟩ := Finset.mem_filter.mp hw₀
        have hsing : (W₂.filter fun w ↦ colB w = a) = {w₀} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hw2, hcol⟩ ↦ hcolB_inj hw2 hw₀_mem (hcol.trans hw₀_col.symm),
            fun h ↦ h ▸ ⟨hw₀_mem, hw₀_col⟩⟩
        rw [hXa_emp, Finset.card_empty, zero_add, hRa_eq, hsing, Finset.card_singleton]

private lemma isModEdgeColorable_of_isSplitGoodPartial {V α : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G)
    {C₁ C₂ : Finset α} {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) {c : Sym2 V → Option α}
    (hc : IsSplitGoodPartial G D C₁ C₂ k σ (Fintype.card V) c) :
    G.IsModEdgeColorable k (C₁.card + C₂.card) := by
  classical
  obtain ⟨hedge, hdom, hpart, hc1, _, hmod⟩ := hc
  have hedge_some : ∀ e : G.edgeSet, (c e.1).isSome := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      rcases hD.adj_or_adj_of_adj ((G.mem_edgeSet).mp he) with huv | hvu
      · exact (hdom u v huv).mpr (Or.inl (σ.symm u).2)
      · simpa [Sym2.eq_swap] using (hdom v u hvu).mpr (Or.inl (σ.symm v).2)
  let C : G.EdgeLabeling α := fun e ↦ (c e.1).get (hedge_some e)
  have hC_apply : ∀ u v (h : G.Adj u v), c s(u, v) = some (C ⟨s(u, v), h⟩) := fun u v h ↦
    (Option.some_get (hedge_some ⟨s(u, v), h⟩)).symm
  have hmem_arc : ∀ {u v a}, D.Adj u v → c s(u, v) = some a → a ∈ C₁ ∪ C₂ := fun huv hcol ↦ by
    rcases Nat.lt_trichotomy (σ.symm _).1 (σ.symm _).1 with hlt | heq | hgt
    · exact Finset.mem_union_left _ ((hpart _ _ _ huv hcol).1 hlt)
    · exact (hD.isLoopless.ne_of_adj huv (σ.symm.injective (Fin.ext heq))).elim
    · exact Finset.mem_union_right _ ((hpart _ _ _ huv hcol).2 hgt)
  have hC_mem : ∀ e : G.edgeSet, C e ∈ C₁ ∪ C₂ := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := (G.mem_edgeSet).mp he
      rcases hD.adj_or_adj_of_adj hadj with huv | hvu
      · exact hmem_arc huv (hC_apply u v hadj)
      · exact hmem_arc hvu (by rw [Sym2.eq_swap]; exact hC_apply u v hadj)
  have hC_mod : C.IsModEdgeColoring k := by
    rw [EdgeLabeling.isModEdgeColoring_iff_degree]
    intro a v hdeg
    obtain ⟨w₀, hw₀⟩ :=
      (degree_pos_iff_exists_adj (C.labelGraph a) v).mp (Nat.pos_iff_ne_zero.mpr hdeg)
    obtain ⟨hvw₀, hcol₀⟩ := (EdgeLabeling.labelGraph_adj v w₀).mp hw₀
    rcases Finset.mem_union.mp (hcol₀ ▸ hC_mem ⟨s(v, w₀), hvw₀⟩) with haC1 | haC2
    · have hsing : (C.labelGraph a).neighborFinset v = {w₀} := by
        ext w
        simp only [mem_neighborFinset, EdgeLabeling.labelGraph_adj, Finset.mem_singleton]
        refine ⟨fun ⟨hvw, hcol⟩ ↦ ?_, fun h ↦ h ▸ ⟨hvw₀, hcol₀⟩⟩
        exact hc1 v w w₀ a haC1 ((hC_apply v w hvw).trans (congrArg some hcol))
          ((hC_apply v w₀ hvw₀).trans (congrArg some hcol₀))
      rw [← card_neighborFinset_eq_degree, hsing, Finset.card_singleton]
    · have hset_eq : (C.labelGraph a).neighborSet v = {z : V | c s(v, z) = some a} := by
        ext z
        simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hvz, hcol⟩ ↦ (hC_apply v z hvz).trans (congrArg some hcol), fun hcz ↦ ?_⟩
        have hvz : G.Adj v z := (G.mem_edgeSet).mp (hedge s(v, z) (by simp [hcz]))
        exact ⟨hvz, Option.some.inj ((hC_apply v z hvz).symm.trans hcz)⟩
      rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset, hset_eq]
      exact hmod v (σ.symm v).2 a haC2 (hset_eq ▸ ⟨w₀, hw₀⟩)
  let S : Finset α := C₁ ∪ C₂
  let φ : S → Fin (C₁.card + C₂.card) := fun s ↦
    Fin.castLE ((Fintype.card_coe S).symm ▸ Finset.card_union_le C₁ C₂) ((Fintype.equivFin S) s)
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    (Fintype.equivFin S).injective (Fin.castLE_injective _ hab)
  let C' : G.EdgeLabeling S := fun e ↦ ⟨C e, hC_mem e⟩
  have hC'_mod : C'.IsModEdgeColoring k := fun b v ⟨u, hu⟩ ↦ by
    obtain ⟨hvu, hb⟩ := (EdgeLabeling.labelGraph_adj v u).mp hu
    have hlg : C'.labelGraph b = C.labelGraph b.1 := by
      ext x y
      rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
      exact ⟨fun ⟨h, heq⟩ ↦ ⟨h, congrArg Subtype.val heq⟩, fun ⟨h, heq⟩ ↦ ⟨h, Subtype.ext heq⟩⟩
    rw [hlg]
    exact hC_mod b.1 v ⟨u, (EdgeLabeling.labelGraph_adj v u).mpr ⟨hvu, congrArg Subtype.val hb⟩⟩
  exact ⟨C'.compRight φ, hC'_mod.compRight_of_injective hφ_inj⟩

/-! ### Split vertex ordering and main `7 * d₀ + 3 * k - 4` bound -/

private lemma exists_split_equiv_fin {V : Type u} [Fintype V]
    {D : Digraph V} (I : Set V) (hI_sink : ∀ v ∈ I, ∀ w : V, ¬ D.Adj v w) {d₀ : ℕ}
    (hS_out : ∀ u : V, u ∉ I → ({w : V | w ∉ I ∧ D.Adj u w} : Set V).ncard ≤ d₀) :
    ∃ (nI : ℕ) (σ : Fin (Fintype.card V) ≃ V),
      (∀ j : Fin (Fintype.card V), j.1 < nI ↔ σ j ∈ I) ∧
      (∀ x : V, x ∉ I →
        ({y : V | (σ.symm y).1 < (σ.symm x).1 ∧ D.Adj y x} : Set V).ncard ≤ d₀) := by
  classical
  let DS : Digraph (Iᶜ : Set V) := D.induce (Iᶜ : Set V)
  have hDS_out : ∀ u : (Iᶜ : Set V), DS.outDegree u ≤ d₀ := by
    intro u
    rw [Digraph.outDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hS_out u.1 u.2)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.2, Digraph.induce_adj.mp hw⟩
  obtain ⟨σ_S, hin_S⟩ := DS.exists_equiv_fin_ncard_inNeighbors_lt_le hDS_out
  let nI : ℕ := Fintype.card I
  let nS : ℕ := Fintype.card (Iᶜ : Set V)
  have hcard_sum : nI + nS = Fintype.card V := by
    simpa [nI, nS] using
      (@Fintype.card_sum I (Iᶜ : Set V)).symm.trans (Fintype.card_congr (Equiv.Set.sumCompl I))
  let e_I : Fin nI ≃ I := (Fintype.equivFin I).symm
  let e_sum : Fin (Fintype.card V) ≃ I ⊕ (Iᶜ : Set V) :=
    ((finCongr hcard_sum.symm).trans finSumFinEquiv.symm).trans (Equiv.sumCongr e_I σ_S)
  let σ : Fin (Fintype.card V) ≃ V := e_sum.trans (Equiv.Set.sumCompl I)
  have hσ_cases : ∀ j : Fin (Fintype.card V),
      (j.1 < nI ∧ σ j ∈ I) ∨ (∃ b : Fin nS, b.1 + nI = j.1 ∧ σ j = (σ_S b).1 ∧ σ j ∉ I) := by
    intro j
    cases h : finSumFinEquiv.symm (finCongr hcard_sum.symm j) with
    | inl a =>
      have h1 := congrArg Fin.val (congrArg finSumFinEquiv h)
      rw [Equiv.apply_symm_apply, finCongr_apply] at h1
      simp only [Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd] at h1
      have hσj : σ j = (e_I a).1 := by dsimp [σ, e_sum]; rw [h]; rfl
      exact Or.inl ⟨by have := a.2; omega, hσj ▸ (e_I a).2⟩
    | inr b =>
      have h1 := congrArg Fin.val (congrArg finSumFinEquiv h)
      rw [Equiv.apply_symm_apply, finCongr_apply] at h1
      simp only [Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd] at h1
      have hσj : σ j = (σ_S b).1 := by dsimp [σ, e_sum]; rw [h]; rfl
      exact Or.inr ⟨b, by omega, hσj, hσj ▸ (σ_S b).2⟩
  have hσ_lt_I : ∀ j : Fin (Fintype.card V), j.1 < nI ↔ σ j ∈ I := fun j ↦ by
    rcases hσ_cases j with ⟨hlt, hm⟩ | ⟨b, hjeq, _, hnot⟩
    · exact ⟨fun _ ↦ hm, fun _ ↦ hlt⟩
    · exact ⟨fun hlt ↦ by omega, fun hm ↦ (hnot hm).elim⟩
  have hσ_S_val : ∀ j : Fin (Fintype.card V), nI ≤ j.1 →
      ∃ b : Fin nS, b.1 + nI = j.1 ∧ σ j = (σ_S b).1 := fun j hj ↦ by
    rcases hσ_cases j with ⟨hlt, _⟩ | ⟨b, hjeq, hσj, _⟩
    · omega
    · exact ⟨b, hjeq, hσj⟩
  refine ⟨nI, σ, hσ_lt_I, fun x hx ↦ ?_⟩
  have hx_ge : nI ≤ (σ.symm x).1 := by
    by_contra! hlt
    exact hx (by simpa using (hσ_lt_I (σ.symm x)).mp hlt)
  obtain ⟨bx, hbx_idx, hbx_eq⟩ := hσ_S_val (σ.symm x) hx_ge
  rw [σ.apply_symm_apply] at hbx_eq
  let f : V → Fin nS := fun y ↦ if _ : nI ≤ (σ.symm y).1 then
    ⟨(σ.symm y).1 - nI, by have := (σ.symm y).2; omega⟩ else bx
  have hy_ge_of_adj : ∀ y, D.Adj y x → nI ≤ (σ.symm y).1 := fun y hadj ↦ by
    by_contra! hylt
    exact hI_sink y (by simpa using (hσ_lt_I (σ.symm y)).mp hylt) x hadj
  have himg : f '' {y : V | (σ.symm y).1 < (σ.symm x).1 ∧ D.Adj y x} ⊆
      {jb : Fin nS | jb < bx ∧ DS.Adj (σ_S jb) (σ_S bx)} := by
    rintro _ ⟨y, ⟨hlt, hadj⟩, rfl⟩
    have hy_ge := hy_ge_of_adj y hadj
    obtain ⟨by_, hby_idx, hby_eq⟩ := hσ_S_val (σ.symm y) hy_ge
    rw [σ.apply_symm_apply] at hby_eq
    have hby_eq' : (⟨(σ.symm y).1 - nI, by have := (σ.symm y).2; omega⟩ : Fin nS) = by_ :=
      Fin.ext (Nat.sub_eq_of_eq_add hby_idx.symm)
    simp only [f, hy_ge, ↓reduceDIte, hby_eq', Set.mem_ofPred_eq]
    refine ⟨Fin.lt_def.mpr (by omega), ?_⟩
    rw [Digraph.induce_adj, ← hby_eq, ← hbx_eq]
    exact hadj
  have hinj : Set.InjOn f {y : V | (σ.symm y).1 < (σ.symm x).1 ∧ D.Adj y x} := by
    intro y₁ ⟨_, hadj₁⟩ y₂ ⟨_, hadj₂⟩ heq
    have h1 := hy_ge_of_adj y₁ hadj₁
    have h2 := hy_ge_of_adj y₂ hadj₂
    simp only [f, h1, h2, ↓reduceDIte] at heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact σ.symm.injective (Fin.ext (by omega))
  rw [← hinj.ncard_image]
  exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans (hin_S bx)

/-- Given an orientation `D` of a finite simple graph `G` and a sink set `I : Set V` such that
every `u ∉ I` has at most `d₀` out-neighbors outside `I` and at most `k - 1` out-neighbors in `I`,
if `2 ≤ k` and `2 * k - 2 ≤ d₀`, then `G` admits a `1 mod k` edge coloring with
`7 * d₀ + 3 * k - 4` colors. -/
theorem isModEdgeColorable_of_split_orientation {V : Type u} [Finite V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G)
    (I : Set V) (hI_sink : ∀ v ∈ I, ∀ w : V, ¬ D.Adj v w)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hd₀ : 2 * k - 2 ≤ d₀)
    (hS_out : ∀ u : V, u ∉ I → ({w : V | w ∉ I ∧ D.Adj u w} : Set V).ncard ≤ d₀)
    (hI_out : ∀ u : V, u ∉ I → ({w : V | w ∈ I ∧ D.Adj u w} : Set V).ncard ≤ k - 1) :
    G.IsModEdgeColorable k (7 * d₀ + 3 * k - 4) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨nI, σ, hσ_lt_I, hσ_S_in⟩ := exists_split_equiv_fin I hI_sink hS_out
  have hout_all : ∀ u : V, D.outDegree u ≤ d₀ + k - 1 := by
    intro u
    rw [D.outDegree_eq_ncard]
    by_cases huI : u ∈ I
    · have hemp : D.outNeighborSet u = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun w hw ↦ hI_sink u huI w (Digraph.mem_outNeighborSet_iff.mp hw)
      simp [hemp]
    · have hsub : D.outNeighborSet u ⊆
          {w : V | w ∉ I ∧ D.Adj u w} ∪ {w : V | w ∈ I ∧ D.Adj u w} := by
        intro w hw
        have hadj : D.Adj u w := Digraph.mem_outNeighborSet_iff.mp hw
        exact if hwI : w ∈ I then Or.inr ⟨hwI, hadj⟩ else Or.inl ⟨hwI, hadj⟩
      have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h2 := hS_out u huI
      have h3 := hI_out u huI
      omega
  let n₁ : ℕ := 3 * d₀ - 1
  let n₂ : ℕ := 4 * d₀ + 3 * k - 3
  have hn_eq : n₁ + n₂ = 7 * d₀ + 3 * k - 4 := by omega
  let C₁ : Finset (Fin n₁ ⊕ Fin n₂) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let C₂ : Finset (Fin n₁ ⊕ Fin n₂) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hC₁_card : C₁.card = n₁ := by simp [C₁]
  have hC₂_card : C₂.card = n₂ := by simp [C₂]
  have hdisj : Disjoint C₁ C₂ := disjoint_inl_inr
  have hstep : ∀ m : ℕ, m ≤ Fintype.card V →
      ∃ c : Sym2 V → Option (Fin n₁ ⊕ Fin n₂), IsSplitGoodPartial G D C₁ C₂ k σ m c := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨fun _ ↦ none, isSplitGoodPartial_zero G D C₁ C₂ k σ⟩
    | succ m ih =>
      intro hm_le
      have hm : m < Fintype.card V := hm_le
      obtain ⟨c₀, hc₀⟩ := ih (Nat.le_of_lt hm)
      let v : V := σ ⟨m, hm⟩
      have hv_idx : (σ.symm v).1 = m := congrArg Fin.val (σ.symm_apply_apply ⟨m, hm⟩)
      let Uplus := Finset.univ.filter fun z : V ↦ m < (σ.symm z).1 ∧ D.Adj v z
      let Rverts := Finset.univ.filter fun w : V ↦ m < (σ.symm w).1 ∧ D.Adj w v
      have hstep1 : ∀ z ∈ Uplus,
          (usedC1 C₁ c₀ v ∪ usedC1 C₁ c₀ z).card + Uplus.card ≤ C₁.card := by
        by_cases hvI : v ∈ I
        · intro z hz
          exact (hI_sink v hvI z (Finset.mem_filter.mp hz).2.2).elim
        · have hm_ge : nI ≤ m := by
            by_contra! hlt
            exact hvI ((hσ_lt_I ⟨m, hm⟩).mp hlt)
          have hz_notI : ∀ z : V, m < (σ.symm z).1 → z ∉ I := by
            intro z hz_gt hzI
            have hz_lt : (σ.symm z).1 < nI :=
              (hσ_lt_I (σ.symm z)).mpr (by simpa using hzI)
            omega
          have hUplus_card : Uplus.card ≤ d₀ := by
            rw [← Set.ncard_coe_finset]
            refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hS_out v hvI)
            intro z hz
            obtain ⟨hz_gt, hvz⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
            exact ⟨hz_notI z hz_gt, hvz⟩
          exact step1_bound_of_in_bound hD hdisj hC₁_card σ hm hc₀ hUplus_card fun x hx ↦ by
            rcases hx with rfl | ⟨hx_gt, _⟩
            · exact hσ_S_in v hvI
            · exact hσ_S_in x (hz_notI x hx_gt)
      let UX : Finset (Fin n₁ ⊕ Fin n₂) := usedX D C₂ c₀ v
      have hUX_sub_C₂ : UX ⊆ C₂ := usedX_subset D C₂ c₀ v
      have hUX_card : UX.card ≤ d₀ + k - 1 :=
        (usedX_card_le_outNeighbors D C₂ c₀ v).trans (hout_all v)
      have hA'_le : (d₀ + 2 * k - 1) - UX.card ≤ (C₂ \ UX).card := by
        have h1 := Finset.card_sdiff_add_card_inter C₂ UX
        rw [Finset.inter_eq_right.mpr hUX_sub_C₂, hC₂_card] at h1
        omega
      obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hA'_le
      let A : Finset (Fin n₁ ⊕ Fin n₂) := UX ∪ A'
      have hUX_A'_disj : Disjoint UX A' :=
        Finset.disjoint_of_subset_right hA'_sub disjoint_sdiff_self_right
      have hUX_sub_A : UX ⊆ A := Finset.subset_union_left
      have hA_sub_C₂ : A ⊆ C₂ :=
        Finset.union_subset hUX_sub_C₂ (hA'_sub.trans Finset.sdiff_subset)
      have hA_card : A.card = d₀ + 2 * k - 1 := by
        rw [Finset.card_union_of_disjoint hUX_A'_disj, hA'_card]
        omega
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hB_card : (C₂ \ A).card = 3 * d₀ + k - 2 := by
        have h1 := Finset.card_sdiff_add_card_inter C₂ A
        rw [Finset.inter_eq_right.mpr hA_sub_C₂, hC₂_card, hA_card] at h1
        omega
      have husedX_w : ∀ w ∈ Rverts, (usedX D C₂ c₀ w).card ≤ d₀ + k - 2 := by
        intro w hw
        obtain ⟨hw_gt, hwv⟩ := (Finset.mem_filter.mp hw).2
        let Nout := Finset.univ.filter fun y : V ↦ D.Adj w y
        have hv_mem : v ∈ Nout := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hwv⟩
        have hle := usedX_card_le_outNeighbors_earlier hc₀ hw_gt
        have hsub : (Finset.univ.filter fun y : V ↦ (σ.symm y).1 < m ∧ D.Adj w y) ⊆
            Nout.erase v := by
          intro y hy
          obtain ⟨hy_lt, hwy⟩ := (Finset.mem_filter.mp hy).2
          have hy_ne : y ≠ v := fun h ↦ by rw [h, hv_idx] at hy_lt; exact Nat.lt_irrefl m hy_lt
          exact Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hwy⟩⟩
        have hcard_er : (Nout.erase v).card = Nout.card - 1 := Finset.card_erase_of_mem hv_mem
        have hNout_le : Nout.card ≤ d₀ + k - 1 := by
          simpa [Nout, D.outDegree_eq_card_filter w] using hout_all w
        exact (hle.trans (Finset.card_le_card hsub)).trans (by omega)
      have hAavail : ∀ w ∈ Rverts, k + 1 ≤ (A \ usedX D C₂ c₀ w).card := by
        intro w hw
        have h1 := Finset.card_sdiff_add_card_inter A (usedX D C₂ c₀ w)
        have h2 : (A ∩ usedX D C₂ c₀ w).card ≤ d₀ + k - 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (husedX_w w hw)
        omega
      have hBbound : ∀ w ∈ Rverts,
          (usedX D C₂ c₀ w ∩ (C₂ \ A)).card + (A.card - 1) ≤ (C₂ \ A).card := by
        intro w hw
        have hw' : (usedX D C₂ c₀ w ∩ (C₂ \ A)).card ≤ d₀ + k - 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (husedX_w w hw)
        omega
      exact extend_isSplitGoodPartial hD hdisj (by omega) σ hm hc₀ hstep1 A hAne hUX_sub_A
        hA_sub_C₂ hAavail hBbound
  obtain ⟨c_tot, hc_tot⟩ := hstep (Fintype.card V) le_rfl
  have hcol := isModEdgeColorable_of_isSplitGoodPartial hD σ hc_tot
  rwa [hC₁_card, hC₂_card, hn_eq] at hcol

/-- Chromatic-index form of `isModEdgeColorable_of_split_orientation`: under a split orientation
with sink set `I : Set V`, `2 ≤ k`, `2 * k - 2 ≤ d₀`, out-degree outside `I` at most `d₀`, and
out-degree into `I` at most `k - 1`, `G.modEdgeChromaticIndex k ≤ 7 * d₀ + 3 * k - 4`. -/
theorem modEdgeChromaticIndex_le_of_split_orientation {V : Type u} [Finite V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G)
    (I : Set V) (hI_sink : ∀ v ∈ I, ∀ w : V, ¬ D.Adj v w)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hd₀ : 2 * k - 2 ≤ d₀)
    (hS_out : ∀ u : V, u ∉ I → ({w : V | w ∉ I ∧ D.Adj u w} : Set V).ncard ≤ d₀)
    (hI_out : ∀ u : V, u ∉ I → ({w : V | w ∈ I ∧ D.Adj u w} : Set V).ncard ≤ k - 1) :
    G.modEdgeChromaticIndex k ≤ ((7 * d₀ + 3 * k - 4 : ℕ) : ℕ∞) :=
  (isModEdgeColorable_of_split_orientation hD I hI_sink hk hd₀
    hS_out hI_out).modEdgeChromaticIndex_le

end Papers.arxiv_2403_03614
