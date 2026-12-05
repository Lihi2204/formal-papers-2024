module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v1, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05352.EngineStep12

/-!
# Regular Precoloring Completion Engine: Step 3 Alternating-Path Completion

This module formalizes Step 3 of Section 3 of Gao, Shan, and Wang (`arXiv:2412.05352v1`) under
standard Lean axioms: starting from the balanced `k`-color partial extension `φ₂` of Step 2 on
`G*_{A,B}`, we iteratively swap colors along `E_Q`-avoiding 5-edge and 7-edge alternating paths
connecting missing-common-color (MCC) vertex pairs until all `k` color classes in `C₂` become
perfect matchings of `G*`, while preserving `φ₀` on `E_Q` and establishing conditions `(C1)`–`(C3)`
on the uncolored internal subgraphs `R_A` and `R_B` and the colored cross-edges of `H`.

## Main declarations

- `Papers.«arxiv-2412.05352».uncoloredInternal`, `Papers.«arxiv-2412.05352».rDeg`,
  `Papers.«arxiv-2412.05352».coloredCrossDeg`
- `Papers.«arxiv-2412.05352».exists_step3_perfect_matchings`

## Source correspondence

- `arxiv.tex`, Section 3, Step 3 (lines 826–991, conditions
  `(C1)`–`(C3)`, `\label{eq5}`, `\label{eq6}`, Figure `\label{figure3}`(a)–(b)).
-/

public section

namespace Papers.arxiv_2412_05352

open Finset Set SimpleGraph
open scoped Graph

/-! ### 1. Uncolored Internal Edges, Degrees, Parity & Cross-Edge Counts -/

/-- Uncolored internal edges of `G` inside `S` under a partial edge coloring `φ`. -/
noncomputable def uncoloredInternal {V β κ : Type*} (G : Graph V β) [Fintype E(G)]
    (S : Finset V) (φ : E(G) → Option κ) : Finset E(G) := by
  classical exact (internalEdges G S).filter fun e ↦ φ e = none

@[simp]
theorem mem_uncoloredInternal {V β κ : Type*} {G : Graph V β} {_ : Fintype E(G)} {S : Finset V}
    {φ : E(G) → Option κ} {e : E(G)} :
    e ∈ uncoloredInternal G S φ ↔ e ∈ internalEdges G S ∧ φ e = none := by
  classical simp [uncoloredInternal]

/-- Uncolored internal edges of `G` inside `S` form a subset of all internal edges of `S`. -/
lemma uncoloredInternal_subset {V β κ : Type*} (G : Graph V β) [Fintype E(G)]
    (S : Finset V) (φ : E(G) → Option κ) :
    uncoloredInternal G S φ ⊆ internalEdges G S :=
  fun _ he ↦ (mem_uncoloredInternal.mp he).1

/-- Incidence degree of vertex `v` in `uncoloredInternal G S φ`. -/
noncomputable def rDeg {V β κ : Type*} (G : Graph V β) [Fintype E(G)]
    (S : Finset V) (φ : E(G) → Option κ) (v : V) : ℕ := by
  classical exact ((uncoloredInternal G S φ).filter fun e ↦ G.Inc e.1 v).card

/-- Unfolding equation for `rDeg`. -/
lemma rDeg_def {V β κ : Type*} (G : Graph V β) [Fintype E(G)]
    (S : Finset V) (φ : E(G) → Option κ) (v : V) :
    rDeg G S φ v =
      (by classical exact ((uncoloredInternal G S φ).filter fun e ↦ G.Inc e.1 v).card) := (rfl)

/-- Number of `φ`-colored cross-edges between `A` and `B` incident to `v`. -/
noncomputable def coloredCrossDeg {V β κ : Type*} (G : Graph V β) [Fintype E(G)]
    (A B : Finset V) (φ : E(G) → Option κ) (v : V) : ℕ := by
  classical exact ((crossEdges G A B).filter fun e ↦ G.Inc e.1 v ∧ (φ e).isSome).card

/-- Unfolding equation for `coloredCrossDeg`. -/
lemma coloredCrossDeg_def {V β κ : Type*} (G : Graph V β) [Fintype E(G)]
    (A B : Finset V) (φ : E(G) → Option κ) (v : V) :
    coloredCrossDeg G A B φ v =
      (by classical exact
        ((crossEdges G A B).filter fun e ↦ G.Inc e.1 v ∧ (φ e).isSome).card) := (rfl)

private lemma coloredCrossDeg_comm {V β κ : Type*} (G : Graph V β) [Fintype E(G)]
    (A B : Finset V) (φ : E(G) → Option κ) (v : V) :
    coloredCrossDeg G A B φ v = coloredCrossDeg G B A φ v := by
  simp only [coloredCrossDeg_def, crossEdges_comm G A B]

/-- If `φ` properly extends `c₀` on `E_Q`, then `uncoloredInternal G S φ` is disjoint from `E_Q`. -/
lemma disjoint_uncoloredInternal_of_isProperExt {V β κ : Type*} (G : Graph V β) [Fintype E(G)]
    {E_Q : Finset E(G)} {c₀ : E_Q → κ} {φ : E(G) → Option κ} (hφ : IsProperExt G E_Q c₀ φ)
    (S : Finset V) : Disjoint (uncoloredInternal G S φ) E_Q :=
  Finset.disjoint_left.mpr fun e he heQ ↦ by
    have hnone := (mem_uncoloredInternal.mp he).2
    have hsome := (isProperExt_iff.mp hφ).2 ⟨e, heQ⟩
    rw [hnone] at hsome; simp at hsome

private lemma partialMissingCount_mod_two {V β κ : Type*} [Fintype V] (G : Graph V β)
    [G.Loopless] [Finite E(G)] {E_Q : Finset E(G)} {c₀ : E_Q → κ} {φ : E(G) → Option κ}
    (hV : V(G) = Set.univ) (hφ : IsProperExt G E_Q c₀ φ) (α : κ) :
    partialMissingCount G φ α % 2 = Fintype.card V % 2 := by
  classical
  let F : Set β := {b : β | ∃ h : b ∈ E(G), φ ⟨b, h⟩ = some α}
  let G_α : Graph V β := G.restrict F
  have : G_α.Loopless := Graph.Loopless.anti Graph.restrict_le
  have hV_α : V(G_α) = Set.univ := by simp [G_α, hV]
  have : Finite V(G_α) := Set.finite_coe_iff.mpr (by rw [hV_α]; exact Set.finite_univ)
  have : Finite E(G_α) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset Set.inter_subset_left)
  let colU : G_α.EdgeColoring Unit := Graph.EdgeColoring.mk (fun _ ↦ ())
    fun {f₁ f₂} {x} hne h₁ h₂ _ ↦ hne <| by
      obtain ⟨h₁G, he₁, hc₁⟩ := Graph.restrict_inc.mp h₁
      obtain ⟨h₂G, he₂, hc₂⟩ := Graph.restrict_inc.mp h₂
      have heq := (isProperExt_iff.mp hφ).1 ⟨f₁.1, he₁⟩ ⟨f₂.1, he₂⟩ x α h₁G h₂G hc₁ hc₂
      exact Subtype.ext (congrArg (Subtype.val : E(G) → β) heq)
  have hmiss : partialMissingCount G φ α = graphMissingCount G_α colU () := by
    rw [partialMissingCount_def, graphMissingCount_def, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun v _ ↦ ⟨v, by simp [hV_α]⟩)
      (fun v hv ↦ mem_graphMissingVertices.mpr fun f hf_inc _ ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      fun v hv ↦ ⟨v.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isFree_iff.mpr fun e he_inc he_col ↦ ?_⟩), Subtype.ext rfl⟩
    · obtain ⟨hincG, heG, hc⟩ := Graph.restrict_inc.mp hf_inc
      exact isFree_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2 ⟨f.1, heG⟩ hincG hc
    · exact mem_graphMissingVertices.mp hv ⟨e.1, ⟨e.2, e.2, he_col⟩⟩
        (Graph.restrict_inc.mpr ⟨he_inc, e.2, he_col⟩) rfl
  have hcard : Nat.card V(G_α) = Fintype.card V := by
    let _ : Fintype V(G_α) := Fintype.ofFinite V(G_α)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr ⟨fun v ↦ v.1, fun v ↦ ⟨v, by simp [hV_α]⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  rw [hmiss, graphMissingCount_mod_two G_α colU (), hcard]

private def Step3Inv {V β : Type*} [Fintype V] (m : ℕ)
    (Gstar : Graph V β) [Fintype E(Gstar)] [DecidableEq E(Gstar)]
    (A B : Finset V) (E_Q : Finset E(Gstar)) {C₂ : Finset ℕ}
    (c₀ : E_Q → C₂) (φ₂ φ : E(Gstar) → Option C₂) : Prop :=
  IsProperExt Gstar E_Q c₀ φ ∧
  (uncoloredInternal Gstar A φ).card + ∑ α : C₂, partialMissingCount Gstar φ α ≤
    ∑ α : C₂, partialMissingCount Gstar φ₂ α ∧
  (uncoloredInternal Gstar B φ).card + ∑ α : C₂, partialMissingCount Gstar φ α ≤
    ∑ α : C₂, partialMissingCount Gstar φ₂ α ∧
  (∀ v : V, (rDeg Gstar A φ v : ℝ) < (mRoot m) ^ 5 ∧
    (rDeg Gstar B φ v : ℝ) < (mRoot m) ^ 5) ∧
  (∀ α : C₂, partialMissingCount Gstar φ α ≤ partialMissingCount Gstar φ₂ α) ∧
  ∀ α : C₂, (by classical exact
    ((crossEdges Gstar A B \ E_Q).filter fun e ↦ φ e = some α).card) ≤
      2 * (partialMissingCount Gstar φ₂ α - partialMissingCount Gstar φ α)

private lemma step3Inv_symm {V β : Type*} [Fintype V] {m : ℕ}
    {Gstar : Graph V β} [Fintype E(Gstar)] [DecidableEq E(Gstar)]
    {A B : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {c₀ : E_Q → C₂} {φ₂ φ : E(Gstar) → Option C₂}
    (h : Step3Inv m Gstar A B E_Q c₀ φ₂ φ) : Step3Inv m Gstar B A E_Q c₀ φ₂ φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h3, h2, fun v ↦ ⟨(h4 v).2, (h4 v).1⟩, h5, fun α ↦ ?_⟩
  rw [crossEdges_comm Gstar B A]; exact h6 α

/-- Algebraic bound on colored cross-edges incident to `u ∈ S` from properness and `rDeg`. -/
private lemma card_colored_crossEdges_lt {ε : ℝ} (hε0 : 0 < ε) {m dstar : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    {V β : Type*} (Gstar : Graph V β) [Fintype E(Gstar)]
    {S T : Finset V} (hdisj : Disjoint S T)
    (hdegS : ∀ u ∈ S, ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤
      (crossDegreeCount Gstar u S : ℝ))
    {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ} (hC₂_card : C₂.card = step2ColorCount m dstar)
    {c₀ : E_Q → C₂} {φ : E(Gstar) → Option C₂} (hφ : IsProperExt Gstar E_Q c₀ φ)
    (hrDeg : ∀ u ∈ S, (rDeg Gstar S φ u : ℝ) < (mRoot m) ^ 5)
    {u : V} (huS : u ∈ S) :
    (coloredCrossDeg Gstar S T φ u : ℝ) < 2 * (mRoot m) ^ 5 := by
  classical
  obtain ⟨_, _, _, hk_ub, _⟩ := step2ColorCount_bounds hε0 hm hdstar
  have hr : 1000 ≤ mRoot m := one_thousand_le_mRoot hm
  have hr0 : 0 ≤ mRoot m := mRoot_nonneg m
  have hm4 : (mRoot m) ^ 4 = (m : ℝ) ^ ((2 : ℝ) / 3) := mRoot_pow_four m
  let I_S := (internalEdges Gstar S).filter fun e ↦ Gstar.Inc e.1 u
  let I_S_some := I_S.filter fun e ↦ (φ e).isSome
  let I_H_some := (crossEdges Gstar S T).filter fun e ↦ Gstar.Inc e.1 u ∧ (φ e).isSome
  have hpart_IS : I_S_some.card + rDeg Gstar S φ u = crossDegreeCount Gstar u S := by
    have h := Finset.card_filter_add_card_filter_not (s := I_S) (p := fun e ↦ (φ e).isSome)
    have hnone : (I_S.filter fun e ↦ ¬ (φ e).isSome) =
        (uncoloredInternal Gstar S φ).filter fun e ↦ Gstar.Inc e.1 u := by
      ext e; simp [I_S, and_comm, and_left_comm]
    rw [hnone, ← rDeg_def, card_filter_inc_internalEdges_eq_crossDegreeCount Gstar huS] at h
    exact h
  have hdisj_SH : Disjoint I_S_some I_H_some := Finset.disjoint_left.mpr fun e heS heH ↦ by
    obtain ⟨x, hxS, y, hyS, hxy⟩ := mem_internalEdges.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp heS).1).1
    obtain ⟨a, _, b, hbT, hab⟩ := mem_crossEdges.mp (Finset.mem_filter.mp heH).1
    rcases hab.inc_right.eq_or_eq_of_isLink hxy with rfl | rfl
    exacts [Finset.disjoint_left.mp hdisj hxS hbT, Finset.disjoint_left.mp hdisj hyS hbT]
  have hmem_inc {e : E(Gstar)} (he : e ∈ I_S_some ∪ I_H_some) :
      Gstar.Inc e.1 u ∧ (φ e).isSome := by
    rcases Finset.mem_union.mp he with heS | heH
    · exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp heS).1).2, (Finset.mem_filter.mp heS).2⟩
    · exact (Finset.mem_filter.mp heH).2
  have hcol_le_k : I_S_some.card + I_H_some.card ≤ step2ColorCount m dstar := by
    rw [← Finset.card_union_of_disjoint hdisj_SH, ← Finset.card_attach]
    let fcol : ↥(I_S_some ∪ I_H_some) → C₂ := fun e ↦ (φ e.1).get (hmem_inc e.2).2
    have hinj : Set.InjOn fcol ↑(I_S_some ∪ I_H_some).attach := fun e₁ _ e₂ _ heq ↦
      Subtype.ext ((isProperExt_iff.mp hφ).1 e₁.1 e₂.1 u (fcol e₁)
        (hmem_inc e₁.2).1 (hmem_inc e₂.2).1 (Option.some_get (hmem_inc e₁.2).2).symm
        (heq ▸ (Option.some_get (hmem_inc e₂.2).2).symm))
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_coe, hC₂_card])
  have hnat : crossDegreeCount Gstar u S + I_H_some.card ≤
      step2ColorCount m dstar + rDeg Gstar S φ u := by omega
  have hreal : (crossDegreeCount Gstar u S : ℝ) + (I_H_some.card : ℝ) ≤
      (step2ColorCount m dstar : ℝ) + (rDeg Gstar S φ u : ℝ) := by exact_mod_cast hnat
  have hlbS : ((dstar : ℝ) - (mRoot m) ^ 4) / 2 ≤ (crossDegreeCount Gstar u S : ℝ) := by
    rw [hm4]; exact hdegS u huS
  have hrd := hrDeg u huS
  have hr2 : 1000 ^ 2 ≤ (mRoot m) ^ 2 := by nlinarith
  have hr4_ge : 1000 ^ 4 ≤ (mRoot m) ^ 4 := by nlinarith
  have hr5_ge : 1000 * (mRoot m) ^ 4 ≤ (mRoot m) ^ 5 := by
    have : (mRoot m) ^ 5 = mRoot m * (mRoot m) ^ 4 := by ring
    nlinarith
  have hdeg_eq : coloredCrossDeg Gstar S T φ u = I_H_some.card := by rw [coloredCrossDeg_def]
  rw [hdeg_eq]; linarith

/-! ### 2. Matching List Helper & Alternating-Path Switch Lemma -/

private lemma inc_iff_of_isLink {V β : Type*} {G : Graph V β} {e : β} {u v : V}
    (h : G.IsLink e u v) (z : V) : G.Inc e z ↔ z = u ∨ z = v :=
  ⟨fun hz ↦ hz.eq_or_eq_of_isLink h, fun hz ↦ hz.elim (· ▸ h.inc_left) (· ▸ h.inc_right)⟩

private lemma matching_of_nodup_links {V β : Type*} [DecidableEq V] (G : Graph V β)
    [DecidableEq E(G)] :
    ∀ (L : List (E(G) × V × V)),
      (∀ t ∈ L, G.IsLink t.1.1 t.2.1 t.2.2) →
      (L.flatMap fun t ↦ [t.2.1, t.2.2]).Nodup →
      (∀ e₁ ∈ (L.map Prod.fst).toFinset, ∀ e₂ ∈ (L.map Prod.fst).toFinset,
        ∀ z : V, G.Inc e₁.1 z → G.Inc e₂.1 z → e₁ = e₂) ∧
      (∀ z : V, (∃ e ∈ (L.map Prod.fst).toFinset, G.Inc e.1 z) ↔
        z ∈ (L.flatMap fun t ↦ [t.2.1, t.2.2]).toFinset) ∧
      (L.map Prod.fst).toFinset.card ≤ L.length
  | [], _, _ => by simp
  | (e, u, v) :: tl, hlinks, hnodup => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons] at hnodup
    obtain ⟨hu_rest, hv_not_tl, hnodup_tl⟩ := hnodup
    have huv : u ≠ v := fun h ↦ hu_rest (Or.inl h)
    have hu_not_tl : u ∉ tl.flatMap fun t ↦ [t.2.1, t.2.2] := fun h ↦ hu_rest (Or.inr h)
    have he_link : G.IsLink e.1 u v := hlinks (e, u, v) List.mem_cons_self
    obtain ⟨hM_tl, hC_tl, hcard_tl⟩ :=
      matching_of_nodup_links G tl (fun t ht ↦ hlinks t (List.mem_cons_of_mem _ ht)) hnodup_tl
    let U_tl := (tl.map Prod.fst).toFinset
    let W_tl := (tl.flatMap fun t ↦ [t.2.1, t.2.2]).toFinset
    have hcov (z : V) : (∃ e' ∈ insert e U_tl, G.Inc e'.1 z) ↔ z ∈ insert u (insert v W_tl) := by
      simp only [Finset.mem_insert, exists_eq_or_imp, inc_iff_of_isLink he_link]
      rw [hC_tl z, or_assoc]
    have hmatch : ∀ e₁ ∈ insert e U_tl, ∀ e₂ ∈ insert e U_tl,
        ∀ z : V, G.Inc e₁.1 z → G.Inc e₂.1 z → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ z hz₁ hz₂
      have hdisj_uv {e' : E(G)} (he' : e' ∈ U_tl) (hze : G.Inc e.1 z) (hze' : G.Inc e'.1 z) :
          False := by
        have hzW : z ∈ W_tl := (hC_tl z).mp ⟨e', he', hze'⟩
        rcases (inc_iff_of_isLink he_link z).mp hze with rfl | rfl
        exacts [hu_not_tl (List.mem_toFinset.mp hzW), hv_not_tl (List.mem_toFinset.mp hzW)]
      rcases Finset.mem_insert.mp he₁ with rfl | he₁_tl <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂_tl
      · rfl
      · exact False.elim (hdisj_uv he₂_tl hz₁ hz₂)
      · exact False.elim (hdisj_uv he₁_tl hz₂ hz₁)
      · exact hM_tl e₁ he₁_tl e₂ he₂_tl z hz₁ hz₂
    have hcard : (insert e U_tl).card ≤ tl.length + 1 :=
      (Finset.card_insert_le e U_tl).trans (Nat.add_le_add_right hcard_tl 1)
    simp only [List.map_cons, List.toFinset_cons, List.flatMap_cons, List.cons_append,
      List.nil_append, List.length_cons]
    exact ⟨hmatch, hcov, hcard⟩

private lemma apply_alternating_switch {V β : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {Gstar : Graph V β} [Fintype E(Gstar)] [DecidableEq E(Gstar)]
    {A B : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ} {c₀ : E_Q → C₂} {φ₂ φ : E(Gstar) → Option C₂}
    (hInv : Step3Inv m Gstar A B E_Q c₀ φ₂ φ) (α : C₂)
    (U_off U_on : Finset E(Gstar)) (V_int : Finset V) (x y : V)
    (hxy : x ≠ y) (hx_not : x ∉ V_int) (hy_not : y ∉ V_int)
    (hOff_sub : U_off ⊆ (internalEdges Gstar A ∪ internalEdges Gstar B) \ E_Q)
    (hOn_sub : U_on ⊆ crossEdges Gstar A B \ E_Q)
    (hOff_col : ∀ e ∈ U_off, φ e = some α)
    (hOn_col : ∀ e ∈ U_on, φ e = none)
    (hOff_match : ∀ e₁ ∈ U_off, ∀ e₂ ∈ U_off, ∀ z : V,
      Gstar.Inc e₁.1 z → Gstar.Inc e₂.1 z → e₁ = e₂)
    (hOff_cov : ∀ z : V, (∃ e ∈ U_off, Gstar.Inc e.1 z) ↔ z ∈ V_int)
    (hOn_match : ∀ e₁ ∈ U_on, ∀ e₂ ∈ U_on, ∀ z : V,
      Gstar.Inc e₁.1 z → Gstar.Inc e₂.1 z → e₁ = e₂)
    (hOn_cov : ∀ z : V, (∃ e ∈ U_on, Gstar.Inc e.1 z) ↔ z = x ∨ z = y ∨ z ∈ V_int)
    (hx_free : IsFree Gstar φ x α) (hy_free : IsFree Gstar φ y α)
    (hOff_A : (U_off ∩ internalEdges Gstar A).card ≤ 2)
    (hOff_B : (U_off ∩ internalEdges Gstar B).card ≤ 2)
    (hOn_card : U_on.card ≤ 4)
    (hGood_A : ∀ e ∈ U_off ∩ internalEdges Gstar A, ∀ z : V, Gstar.Inc e.1 z →
      (rDeg Gstar A φ z : ℝ) + 1 < (mRoot m) ^ 5)
    (hGood_B : ∀ e ∈ U_off ∩ internalEdges Gstar B, ∀ z : V, Gstar.Inc e.1 z →
      (rDeg Gstar B φ z : ℝ) + 1 < (mRoot m) ^ 5) :
    ∃ φ' : E(Gstar) → Option C₂, Step3Inv m Gstar A B E_Q c₀ φ₂ φ' ∧
      (∑ β : C₂, partialMissingCount Gstar φ' β) + 2 =
        ∑ β : C₂, partialMissingCount Gstar φ β := by
  classical
  obtain ⟨hφ_prop, hRA_sum, hRB_sum, hrDeg_lt, hmiss_le, hH_cnt⟩ := hInv
  obtain ⟨hAB_disj, hAH_disj, hBH_disj, _⟩ := internal_and_cross_partition Gstar hdisj hunion
  have hOff_On_disj : Disjoint U_off U_on := Finset.disjoint_left.mpr fun e heOff heOn ↦ by
    have heAB := (Finset.mem_sdiff.mp (hOff_sub heOff)).1
    have heH := (Finset.mem_sdiff.mp (hOn_sub heOn)).1
    rcases Finset.mem_union.mp heAB with heA | heB
    exacts [Finset.disjoint_left.mp hAH_disj heA heH, Finset.disjoint_left.mp hBH_disj heB heH]
  let φ' : E(Gstar) → Option C₂ :=
    fun e ↦ if e ∈ U_off then none else if e ∈ U_on then some α else φ e
  have hφ'_prop : IsProperExt Gstar E_Q c₀ φ' := isProperExt_iff.mpr
    ⟨fun e₁ e₂ z γ h₁ h₂ hc₁ hc₂ ↦ by
      have hnotOff₁ : e₁ ∉ U_off := fun h ↦ by simp [φ', h] at hc₁
      have hnotOff₂ : e₂ ∉ U_off := fun h ↦ by simp [φ', h] at hc₂
      have hnotMix {f₁ f₂ : E(Gstar)} (hf₁ : f₁ ∈ U_on) (hf₂_on : f₂ ∉ U_on)
          (hf₂_off : f₂ ∉ U_off) (hz₁ : Gstar.Inc f₁.1 z) (hz₂ : Gstar.Inc f₂.1 z)
          (hcf₂ : φ f₂ = some α) : False := by
        rcases (hOn_cov z).mp ⟨f₁, hf₁, hz₁⟩ with rfl | rfl | hzV
        · exact isFree_iff.mp hx_free f₂ hz₂ hcf₂
        · exact isFree_iff.mp hy_free f₂ hz₂ hcf₂
        · obtain ⟨e_off, he_off, hz_off⟩ := (hOff_cov z).mpr hzV
          have heq := (isProperExt_iff.mp hφ_prop).1 f₂ e_off z α hz₂ hz_off hcf₂
            (hOff_col e_off he_off)
          exact hf₂_off (heq ▸ he_off)
      by_cases hon₁ : e₁ ∈ U_on <;> by_cases hon₂ : e₂ ∈ U_on
      · exact hOn_match e₁ hon₁ e₂ hon₂ z h₁ h₂
      · simp only [φ', hnotOff₁, hon₁, hnotOff₂, hon₂, ↓reduceIte, Option.some.injEq] at hc₁ hc₂
        exact False.elim (hnotMix hon₁ hon₂ hnotOff₂ h₁ h₂ (hc₁ ▸ hc₂))
      · simp only [φ', hnotOff₁, hon₁, hnotOff₂, hon₂, ↓reduceIte, Option.some.injEq] at hc₁ hc₂
        exact False.elim (hnotMix hon₂ hon₁ hnotOff₁ h₂ h₁ (hc₂ ▸ hc₁))
      · simp only [φ', hnotOff₁, hon₁, hnotOff₂, hon₂, ↓reduceIte] at hc₁ hc₂
        exact (isProperExt_iff.mp hφ_prop).1 e₁ e₂ z γ h₁ h₂ hc₁ hc₂,
    fun e ↦ by
      have h1 : e.1 ∉ U_off := fun h ↦ (Finset.mem_sdiff.mp (hOff_sub h)).2 e.2
      have h2 : e.1 ∉ U_on := fun h ↦ (Finset.mem_sdiff.mp (hOn_sub h)).2 e.2
      simp only [φ', h1, h2, ↓reduceIte]
      exact (isProperExt_iff.mp hφ_prop).2 e⟩
  have hfree_ne (γ : C₂) (hγ : γ ≠ α) (z : V) : IsFree Gstar φ' z γ ↔ IsFree Gstar φ z γ := by
    simp only [isFree_iff]
    refine ⟨fun h e he hc ↦ ?_, fun h e he hc ↦ ?_⟩
    · have hno : e ∉ U_off := fun ho ↦ by
        rw [hOff_col e ho] at hc; exact hγ (Option.some.inj hc).symm
      have hnn : e ∉ U_on := fun ho ↦ by rw [hOn_col e ho] at hc; simp at hc
      exact h e he (by simp [φ', hno, hnn, hc])
    · by_cases ho : e ∈ U_off
      · simp [φ', ho] at hc
      · by_cases hn : e ∈ U_on
        · simp only [φ', ho, hn, ↓reduceIte, Option.some.injEq] at hc; exact hγ hc.symm
        · simp only [φ', ho, hn, ↓reduceIte] at hc; exact h e he hc
  have hmiss_ne (γ : C₂) (hγ : γ ≠ α) :
      partialMissingCount Gstar φ' γ = partialMissingCount Gstar φ γ := by
    simp only [partialMissingCount_def]; congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfree_ne γ hγ z
  have hfree_α (z : V) : IsFree Gstar φ' z α ↔ IsFree Gstar φ z α ∧ z ≠ x ∧ z ≠ y := by
    refine ⟨fun h' ↦ ?_, fun ⟨hz_free, hzx, hzy⟩ ↦ isFree_iff.mpr fun e he hc ↦ ?_⟩
    · have hnotOn : ¬ ∃ e ∈ U_on, Gstar.Inc e.1 z := fun ⟨e, heOn, hez⟩ ↦ by
        have hno : e ∉ U_off := Finset.disjoint_right.mp hOff_On_disj heOn
        exact isFree_iff.mp h' e hez (by simp [φ', hno, heOn])
      rw [hOn_cov z] at hnotOn; push Not at hnotOn
      obtain ⟨hzx, hzy, hzV⟩ := hnotOn
      refine ⟨isFree_iff.mpr fun e he hc ↦ ?_, hzx, hzy⟩
      have hno : e ∉ U_off := fun ho ↦ hzV ((hOff_cov z).mp ⟨e, ho, he⟩)
      have hnn : e ∉ U_on := fun hn ↦ by rw [hOn_col e hn] at hc; simp at hc
      exact isFree_iff.mp h' e he (by simp [φ', hno, hnn, hc])
    · have hzV : z ∉ V_int := fun hzV ↦ by
        obtain ⟨e_off, he_off, hz_off⟩ := (hOff_cov z).mpr hzV
        exact isFree_iff.mp hz_free e_off hz_off (hOff_col e_off he_off)
      have hnn : e ∉ U_on := fun hn ↦ by
        rcases (hOn_cov z).mp ⟨e, hn, he⟩ with rfl | rfl | hV
        exacts [hzx rfl, hzy rfl, hzV hV]
      by_cases ho : e ∈ U_off
      · simp [φ', ho] at hc
      · simp only [φ', ho, hnn, ↓reduceIte] at hc
        exact isFree_iff.mp hz_free e he hc
  have hmiss_α : partialMissingCount Gstar φ' α + 2 = partialMissingCount Gstar φ α := by
    let F_old := Finset.univ.filter fun z : V ↦ IsFree Gstar φ z α
    let F_new := Finset.univ.filter fun z : V ↦ IsFree Gstar φ' z α
    have hFeq : F_new = (F_old.erase y).erase x := by
      ext z
      simp only [F_new, F_old, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      rw [hfree_α z]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
    have hx_mem : x ∈ F_old.erase y :=
      Finset.mem_erase.mpr ⟨hxy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_free⟩⟩
    have hy_mem : y ∈ F_old := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_free⟩
    rw [partialMissingCount_def, partialMissingCount_def]
    change F_new.card + 2 = F_old.card
    rw [hFeq, ← Finset.card_erase_add_one hy_mem, ← Finset.card_erase_add_one hx_mem]
  have hsum_dec : (∑ β : C₂, partialMissingCount Gstar φ' β) + 2 =
      ∑ β : C₂, partialMissingCount Gstar φ β := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α),
      ← Finset.add_sum_erase _ (fun β ↦ partialMissingCount Gstar φ β) (Finset.mem_univ α)]
    have hrest : ∑ β ∈ Finset.univ.erase α, partialMissingCount Gstar φ' β =
        ∑ β ∈ Finset.univ.erase α, partialMissingCount Gstar φ β :=
      Finset.sum_congr rfl fun β hβ ↦ hmiss_ne β (Finset.ne_of_mem_erase hβ)
    rw [hrest]; omega
  have huncol_side {S : Finset V} (hS_H : Disjoint (internalEdges Gstar S) (crossEdges Gstar A B)) :
      uncoloredInternal Gstar S φ' =
        uncoloredInternal Gstar S φ ∪ (U_off ∩ internalEdges Gstar S) ∧
      Disjoint (uncoloredInternal Gstar S φ) (U_off ∩ internalEdges Gstar S) := by
    refine ⟨?_, Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      have h1 := (mem_uncoloredInternal.mp he1).2
      have h2 := hOff_col e (Finset.mem_inter.mp he2).1
      rw [h1] at h2; simp at h2⟩
    ext e
    simp only [mem_uncoloredInternal, Finset.mem_union, Finset.mem_inter]
    refine ⟨fun ⟨heS, hnone⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases ho : e ∈ U_off
      · exact Or.inr ⟨ho, heS⟩
      · have hn : e ∉ U_on := fun hn ↦
          Finset.disjoint_left.mp hS_H heS (Finset.mem_sdiff.mp (hOn_sub hn)).1
        simp only [φ', ho, hn, ↓reduceIte] at hnone
        exact Or.inl ⟨heS, hnone⟩
    · rcases h with ⟨heS, hnone⟩ | ⟨ho, heS⟩
      · have ho : e ∉ U_off := fun ho ↦ by rw [hOff_col e ho] at hnone; simp at hnone
        have hn : e ∉ U_on := fun hn ↦
          Finset.disjoint_left.mp hS_H heS (Finset.mem_sdiff.mp (hOn_sub hn)).1
        exact ⟨heS, by simp [φ', ho, hn, hnone]⟩
      · exact ⟨heS, by simp [φ', ho]⟩
  obtain ⟨hRA_eq, hRA_dj⟩ := huncol_side hAH_disj
  obtain ⟨hRB_eq, hRB_dj⟩ := huncol_side hBH_disj
  have hRA_card : (uncoloredInternal Gstar A φ').card ≤
      (uncoloredInternal Gstar A φ).card + 2 := by
    rw [hRA_eq, Finset.card_union_of_disjoint hRA_dj]; omega
  have hRB_card : (uncoloredInternal Gstar B φ').card ≤
      (uncoloredInternal Gstar B φ).card + 2 := by
    rw [hRB_eq, Finset.card_union_of_disjoint hRB_dj]; omega
  have hrDeg_side {S : Finset V} (hRS_eq : uncoloredInternal Gstar S φ' =
      uncoloredInternal Gstar S φ ∪ (U_off ∩ internalEdges Gstar S))
      (hRS_dj : Disjoint (uncoloredInternal Gstar S φ) (U_off ∩ internalEdges Gstar S))
      (hrS : ∀ z : V, (rDeg Gstar S φ z : ℝ) < (mRoot m) ^ 5)
      (hGoodS : ∀ e ∈ U_off ∩ internalEdges Gstar S, ∀ z : V, Gstar.Inc e.1 z →
        (rDeg Gstar S φ z : ℝ) + 1 < (mRoot m) ^ 5) (z : V) :
      (rDeg Gstar S φ' z : ℝ) < (mRoot m) ^ 5 := by
    rw [rDeg_def, hRS_eq, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hRS_dj), ← rDeg_def]
    let newZ := (U_off ∩ internalEdges Gstar S).filter fun e ↦ Gstar.Inc e.1 z
    rcases newZ.eq_empty_or_nonempty with hemp | ⟨e, he⟩
    · change ((rDeg Gstar S φ z + newZ.card : ℕ) : ℝ) < _
      rw [hemp, Finset.card_empty, add_zero]; exact hrS z
    · have hle1 : newZ.card ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦
        hOff_match e₁ (Finset.mem_inter.mp (Finset.mem_filter.mp he₁).1).1
          e₂ (Finset.mem_inter.mp (Finset.mem_filter.mp he₂).1).1 z
          (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
      have hc1 : newZ.card = 1 := by
        have := Finset.card_pos.mpr ⟨e, he⟩; omega
      change ((rDeg Gstar S φ z + newZ.card : ℕ) : ℝ) < _
      rw [hc1, Nat.cast_add, Nat.cast_one]
      exact hGoodS e (Finset.mem_filter.mp he).1 z (Finset.mem_filter.mp he).2
  refine ⟨φ', ⟨hφ'_prop, by omega, by omega,
    fun z ↦ ⟨hrDeg_side hRA_eq hRA_dj (fun w ↦ (hrDeg_lt w).1) hGood_A z,
      hrDeg_side hRB_eq hRB_dj (fun w ↦ (hrDeg_lt w).2) hGood_B z⟩,
    fun γ ↦ ?_, fun γ ↦ ?_⟩, hsum_dec⟩
  · by_cases hγ : γ = α
    · subst hγ; have := hmiss_le γ; omega
    · rw [hmiss_ne γ hγ]; exact hmiss_le γ
  · by_cases hγ : γ = α
    · subst hγ
      have hsub : ((crossEdges Gstar A B \ E_Q).filter fun e ↦ φ' e = some γ) ⊆
          ((crossEdges Gstar A B \ E_Q).filter fun e ↦ φ e = some γ) ∪ U_on := fun e he ↦ by
        obtain ⟨heH, hc⟩ := Finset.mem_filter.mp he
        by_cases hn : e ∈ U_on
        · exact Finset.mem_union_right _ hn
        · have ho : e ∉ U_off := fun ho ↦ by simp [φ', ho] at hc
          simp only [φ', ho, hn, ↓reduceIte] at hc
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, hc⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hprev := hH_cnt γ
      have hm_le := hmiss_le γ
      omega
    · have heq : ((crossEdges Gstar A B \ E_Q).filter fun e ↦ φ' e = some γ) =
          ((crossEdges Gstar A B \ E_Q).filter fun e ↦ φ e = some γ) := by
        ext e
        simp only [Finset.mem_filter]
        refine and_congr_right fun heH ↦ ?_
        have ho : e ∉ U_off := fun ho ↦ by
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (hOff_sub ho)).1 with heA | heB
          exacts [Finset.disjoint_left.mp hAH_disj heA (Finset.mem_sdiff.mp heH).1,
            Finset.disjoint_left.mp hBH_disj heB (Finset.mem_sdiff.mp heH).1]
        by_cases hn : e ∈ U_on
        · simp [φ', ho, hn, Ne.symm hγ, hOn_col e hn]
        · simp [φ', ho, hn]
      rw [heq, hmiss_ne γ hγ]
      exact hH_cnt γ

/-! ### 3. Usable Internal Edges, Partner Involution & Neighborhood Bounds -/

private noncomputable def usableEdges {V β : Type*} (m : ℕ) (Gstar : Graph V β) [Fintype E(Gstar)]
    (T : Finset V) (E_Q : Finset E(Gstar)) {C₂ : Finset ℕ}
    (φ : E(Gstar) → Option C₂) (α : C₂) : Finset E(Gstar) := by
  classical exact (internalEdges Gstar T).filter fun e ↦
    e ∉ E_Q ∧ φ e = some α ∧ ∀ z : V, Gstar.Inc e.1 z → (rDeg Gstar T φ z : ℝ) + 1 < (mRoot m) ^ 5

private noncomputable def goodVerts {V β : Type*} (m : ℕ) (Gstar : Graph V β) [Fintype E(Gstar)]
    (T : Finset V) (E_Q : Finset E(Gstar)) {C₂ : Finset ℕ}
    (φ : E(Gstar) → Option C₂) (α : C₂) : Finset V := by
  classical exact T.filter fun w ↦ ∃ e ∈ usableEdges m Gstar T E_Q φ α, Gstar.Inc e.1 w

private lemma mem_goodVerts_iff {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Fintype E(Gstar)]
    {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {φ : E(Gstar) → Option C₂} {α : C₂} {w : V} :
    w ∈ goodVerts m Gstar T E_Q φ α ↔
      w ∈ T ∧ ∃ e ∈ usableEdges m Gstar T E_Q φ α, Gstar.Inc e.1 w := by
  classical simp [goodVerts]

private noncomputable def usableEdgeOf {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Fintype E(Gstar)]
    {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {φ : E(Gstar) → Option C₂} {α : C₂} {w : V}
    (hw : w ∈ goodVerts m Gstar T E_Q φ α) : E(Gstar) :=
  (mem_goodVerts_iff.mp hw).2.choose

private lemma usableEdgeOf_mem {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Fintype E(Gstar)]
    {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {φ : E(Gstar) → Option C₂} {α : C₂} {w : V}
    (hw : w ∈ goodVerts m Gstar T E_Q φ α) :
    usableEdgeOf hw ∈ usableEdges m Gstar T E_Q φ α :=
  (mem_goodVerts_iff.mp hw).2.choose_spec.1

private lemma usableEdgeOf_inc {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Fintype E(Gstar)]
    {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {φ : E(Gstar) → Option C₂} {α : C₂} {w : V}
    (hw : w ∈ goodVerts m Gstar T E_Q φ α) : Gstar.Inc (usableEdgeOf hw).1 w :=
  (mem_goodVerts_iff.mp hw).2.choose_spec.2

private lemma mem_usableEdges_iff {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Fintype E(Gstar)]
    {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {φ : E(Gstar) → Option C₂} {α : C₂} {e : E(Gstar)} :
    e ∈ usableEdges m Gstar T E_Q φ α ↔ e ∈ internalEdges Gstar T ∧
      e ∉ E_Q ∧ φ e = some α ∧
      ∀ z : V, Gstar.Inc e.1 z → (rDeg Gstar T φ z : ℝ) + 1 < (mRoot m) ^ 5 := by
  classical simp [usableEdges]

private noncomputable def alphaPartner {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Fintype E(Gstar)]
    {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {φ : E(Gstar) → Option C₂} {α : C₂} {w : V}
    (hw : w ∈ goodVerts m Gstar T E_Q φ α) : V :=
  (usableEdgeOf_inc hw).other

private lemma usableEdgeOf_isLink {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Fintype E(Gstar)]
    {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {φ : E(Gstar) → Option C₂} {α : C₂} {w : V}
    (hw : w ∈ goodVerts m Gstar T E_Q φ α) :
    Gstar.IsLink (usableEdgeOf hw).1 w (alphaPartner hw) :=
  (usableEdgeOf_inc hw).isLink_other

private lemma alphaPartner_ne {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Gstar.Loopless]
    [Fintype E(Gstar)] {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {φ : E(Gstar) → Option C₂} {α : C₂} {w : V}
    (hw : w ∈ goodVerts m Gstar T E_Q φ α) : alphaPartner hw ≠ w := fun h ↦ by
  have hl := usableEdgeOf_isLink hw; rw [h] at hl
  exact Gstar.not_isLoopAt (usableEdgeOf hw).1 w hl

private lemma alphaPartner_mem_goodVerts {V β : Type*} {m : ℕ} {Gstar : Graph V β}
    [Fintype E(Gstar)] {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {φ : E(Gstar) → Option C₂} {α : C₂} {w : V}
    (hw : w ∈ goodVerts m Gstar T E_Q φ α) :
    alphaPartner hw ∈ goodVerts m Gstar T E_Q φ α := by
  obtain ⟨x, hxT, y, hyT, hxy⟩ :=
    mem_internalEdges.mp (mem_usableEdges_iff.mp (usableEdgeOf_mem hw)).1
  have hpT : alphaPartner hw ∈ T := by
    rcases (usableEdgeOf_isLink hw).inc_right.eq_or_eq_of_isLink hxy with hp | hp
    exacts [hp ▸ hxT, hp ▸ hyT]
  exact mem_goodVerts_iff.mpr ⟨hpT, usableEdgeOf hw, usableEdgeOf_mem hw,
    (usableEdgeOf_isLink hw).inc_right⟩

private lemma usableEdgeOf_partner {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Fintype E(Gstar)]
    {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ} {c₀ : E_Q → C₂}
    {φ : E(Gstar) → Option C₂} (hφ : IsProperExt Gstar E_Q c₀ φ) {α : C₂} {w : V}
    (hw : w ∈ goodVerts m Gstar T E_Q φ α) :
    usableEdgeOf (alphaPartner_mem_goodVerts hw) = usableEdgeOf hw :=
  (isProperExt_iff.mp hφ).1 _ _ (alphaPartner hw) α
    (usableEdgeOf_inc (alphaPartner_mem_goodVerts hw)) (usableEdgeOf_isLink hw).inc_right
    (mem_usableEdges_iff.mp (usableEdgeOf_mem (alphaPartner_mem_goodVerts hw))).2.2.1
    (mem_usableEdges_iff.mp (usableEdgeOf_mem hw)).2.2.1

private lemma alphaPartner_involutive {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Fintype E(Gstar)]
    {T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ} {c₀ : E_Q → C₂}
    {φ : E(Gstar) → Option C₂} (hφ : IsProperExt Gstar E_Q c₀ φ) {α : C₂} {w : V}
    (hw : w ∈ goodVerts m Gstar T E_Q φ α) :
    alphaPartner (alphaPartner_mem_goodVerts hw) = w := by
  have hl2 := usableEdgeOf_isLink (alphaPartner_mem_goodVerts hw)
  rw [usableEdgeOf_partner hφ hw] at hl2
  exact hl2.right_unique (usableEdgeOf_isLink hw).symm

private noncomputable def step3N1 {V β : Type*} (m : ℕ) (Gstar : Graph V β) [Fintype E(Gstar)]
    (S T : Finset V) (E_Q : Finset E(Gstar)) {C₂ : Finset ℕ}
    (φ : E(Gstar) → Option C₂) (α : C₂) (v : V) : Finset V := by
  classical exact (goodVerts m Gstar T E_Q φ α).filter fun w ↦
    ∃ e ∈ crossEdges Gstar S T, φ e = none ∧ Gstar.IsLink e.1 v w

private lemma mem_step3N1_iff {V β : Type*} {m : ℕ} {Gstar : Graph V β} [Fintype E(Gstar)]
    {S T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {φ : E(Gstar) → Option C₂} {α : C₂} {v w : V} :
    w ∈ step3N1 m Gstar S T E_Q φ α v ↔ w ∈ goodVerts m Gstar T E_Q φ α ∧
      ∃ e ∈ crossEdges Gstar S T, φ e = none ∧ Gstar.IsLink e.1 v w := by
  classical simp [step3N1]

private noncomputable def step3N2 {V β : Type*} [DecidableEq V] (m : ℕ) (Gstar : Graph V β)
    [Fintype E(Gstar)] (S T : Finset V) (E_Q : Finset E(Gstar)) {C₂ : Finset ℕ}
    (φ : E(Gstar) → Option C₂) (α : C₂) (v : V) : Finset V :=
  (step3N1 m Gstar S T E_Q φ α v).attach.image fun w ↦ alphaPartner (mem_step3N1_iff.mp w.2).1

private lemma card_step3N2_eq {V β : Type*} [DecidableEq V] {m : ℕ} {Gstar : Graph V β}
    [Fintype E(Gstar)] {S T : Finset V} {E_Q : Finset E(Gstar)} {C₂ : Finset ℕ}
    {c₀ : E_Q → C₂} {φ : E(Gstar) → Option C₂} (hφ : IsProperExt Gstar E_Q c₀ φ)
    (α : C₂) (v : V) :
    (step3N2 m Gstar S T E_Q φ α v).card = (step3N1 m Gstar S T E_Q φ α v).card := by
  rw [step3N2, Finset.card_image_of_injOn, Finset.card_attach]
  intro w₁ _ w₂ _ heq
  have h1 := alphaPartner_involutive hφ (mem_step3N1_iff.mp w₁.2).1
  have h2 := alphaPartner_involutive hφ (mem_step3N1_iff.mp w₂.2).1
  have hcongr : alphaPartner (alphaPartner_mem_goodVerts (mem_step3N1_iff.mp w₁.2).1) =
      alphaPartner (alphaPartner_mem_goodVerts (mem_step3N1_iff.mp w₂.2).1) := by congr 1
  exact Subtype.ext (h1.symm.trans (hcongr.trans h2))

/-- Lower bound `|N_1(v)| > m / 2 + ε * m / 3` for every `v ∈ S`. -/
private lemma step3N1_card_gt {ε : ℝ} (hε0 : 0 < ε) {m dstar : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    {V β : Type*} [Fintype V] [DecidableEq V]
    (Gstar : Graph V β) [Gstar.Loopless] [Fintype E(Gstar)] [DecidableEq E(Gstar)]
    {S T : Finset V} (hdisj : Disjoint S T) (hunion : S ∪ T = Finset.univ)
    (hdegS : ∀ u ∈ S, ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤
      (crossDegreeCount Gstar u S : ℝ))
    (hdegST : ∀ u ∈ S, ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤
      (crossDegreeCount Gstar u T : ℝ))
    {E_Q : Finset E(Gstar)}
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    {C₂ : Finset ℕ} (hC₂_card : C₂.card = step2ColorCount m dstar)
    {c₀ : E_Q → C₂} (hc₀_mult : ∀ α : C₂, (Finset.univ.filter fun e : E_Q ↦ c₀ e = α).card ≤ 4)
    {φ₂ φ : E(Gstar) → Option C₂}
    (hφ₂_eq9 : ∀ α : C₂, (partialMissingCount Gstar φ₂ α : ℝ) < 5 * (m : ℝ) ^ ((2 : ℝ) / 3))
    (hφ₂_sum : ((∑ α : C₂, partialMissingCount Gstar φ₂ α : ℕ) : ℝ) <
      3 * (m : ℝ) ^ ((5 : ℝ) / 3))
    (hInv : Step3Inv m Gstar S T E_Q c₀ φ₂ φ) (α : C₂) {v : V} (hvS : v ∈ S) :
    (m : ℝ) / 2 + ε * (m : ℝ) / 3 < ((step3N1 m Gstar S T E_Q φ α v).card : ℝ) := by
  classical
  obtain ⟨hφ, _, hRT_sum, hrDeg, hmiss_le, hH_cnt⟩ := hInv
  have hr : 1000 ≤ mRoot m := one_thousand_le_mRoot hm
  have hεr : 1000 ≤ ε * mRoot m := one_thousand_le_mul_mRoot hε0 hm
  have hr0 : 0 ≤ mRoot m := mRoot_nonneg m
  have hm6 : (mRoot m) ^ 6 = (m : ℝ) := mRoot_pow_six m
  have hm4 : (mRoot m) ^ 4 = (m : ℝ) ^ ((2 : ℝ) / 3) := mRoot_pow_four m
  have hm10 : (mRoot m) ^ 10 = (m : ℝ) ^ ((5 : ℝ) / 3) := mRoot_pow_ten m
  have hr2 : 1000 ^ 2 ≤ (mRoot m) ^ 2 := by nlinarith
  have hr4_ge : 1000 ^ 4 ≤ (mRoot m) ^ 4 := by nlinarith
  have hr5_ge : 1000 * (mRoot m) ^ 4 ≤ (mRoot m) ^ 5 := by
    have : (mRoot m) ^ 5 = mRoot m * (mRoot m) ^ 4 := by ring
    nlinarith
  have hr6_ge : 1000 * (mRoot m) ^ 5 ≤ (mRoot m) ^ 6 := by
    have : (mRoot m) ^ 6 = mRoot m * (mRoot m) ^ 5 := by ring
    nlinarith
  -- Bound the 4 classes of bad vertices in T \ goodVerts
  let B_free := T.filter fun w ↦ IsFree Gstar φ w α
  have hB_free : (B_free.card : ℝ) < 5 * (mRoot m) ^ 4 := by
    have hle : B_free.card ≤ partialMissingCount Gstar φ₂ α :=
      ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))).trans
        (by rw [partialMissingCount_def])).trans (hmiss_le α)
    exact (Nat.cast_le.mpr hle).trans_lt (hm4 ▸ hφ₂_eq9 α)
  let V_α := Finset.univ.filter fun z : V ↦ ∃ e : E_Q, Gstar.Inc e.1.1 z ∧ c₀ e = α
  have hV_α_card : V_α.card ≤ 8 := by
    let Q_α := Finset.univ.filter fun e : E_Q ↦ c₀ e = α
    let ep (p : E_Q × Bool) : V :=
      let h := Gstar.exists_isLink_of_mem_edgeSet p.1.1.2
      if p.2 then h.choose else h.choose_spec.choose
    have hsub : V_α ⊆ (Q_α ×ˢ (Finset.univ : Finset Bool)).image ep := fun z hz ↦ by
      obtain ⟨e, hez, hce⟩ := (Finset.mem_filter.mp hz).2
      let h := Gstar.exists_isLink_of_mem_edgeSet e.1.2
      rcases hez.eq_or_eq_of_isLink h.choose_spec.choose_spec with h1 | h2
      · exact Finset.mem_image.mpr ⟨(e, true),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩,
            Finset.mem_univ _⟩, by simp [ep, h1]⟩
      · exact Finset.mem_image.mpr ⟨(e, false),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩,
            Finset.mem_univ _⟩, by simp [ep, h2]⟩
    calc V_α.card ≤ ((Q_α ×ˢ (Finset.univ : Finset Bool)).image ep).card := Finset.card_le_card hsub
      _ ≤ (Q_α ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
      _ = Q_α.card * 2 := by simp
      _ ≤ 4 * 2 := Nat.mul_le_mul_right 2 (hc₀_mult α)
  let B_cross := T.filter fun w ↦
    ∃ e ∈ crossEdges Gstar S T \ E_Q, φ e = some α ∧ Gstar.Inc e.1 w
  have hB_cross : (B_cross.card : ℝ) < 10 * (mRoot m) ^ 4 := by
    let E_cα := (crossEdges Gstar S T \ E_Q).filter fun e ↦ φ e = some α
    have hle : B_cross.card ≤ E_cα.card := by
      have hsub : B_cross ⊆ E_cα.attach.image fun e ↦
          (mem_crossEdges.mp
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).1).choose_spec.2.choose := by
        intro w hw
        obtain ⟨hwT, e, heH, hce, hew⟩ := Finset.mem_filter.mp hw
        have he_mem : e ∈ E_cα := Finset.mem_filter.mpr ⟨heH, hce⟩
        let hex := mem_crossEdges.mp (Finset.mem_sdiff.mp heH).1
        have hlink : Gstar.IsLink e.1 hex.choose hex.choose_spec.2.choose :=
          hex.choose_spec.2.choose_spec.2
        have haS : hex.choose ∈ S := hex.choose_spec.1
        have hweq : w = hex.choose_spec.2.choose := by
          rcases hew.eq_or_eq_of_isLink hlink with rfl | h2
          · exact False.elim (Finset.disjoint_left.mp hdisj haS hwT)
          · exact h2
        exact Finset.mem_image.mpr ⟨⟨e, he_mem⟩, Finset.mem_attach _ _, hweq.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_attach)
    have hcnt : E_cα.card ≤ 2 * partialMissingCount Gstar φ₂ α := (hH_cnt α).trans (by omega)
    have hR : (B_cross.card : ℝ) ≤ 2 * (partialMissingCount Gstar φ₂ α : ℝ) := by
      exact_mod_cast hle.trans hcnt
    have h9 := hm4 ▸ hφ₂_eq9 α
    linarith
  let Heavy := T.filter fun z ↦ (mRoot m) ^ 5 ≤ (rDeg Gstar T φ z : ℝ) + 1
  have hHeavy : (Heavy.card : ℝ) < 7 * (mRoot m) ^ 5 := by
    have hmarkov : (Heavy.card : ℝ) * ((mRoot m) ^ 5 - 1) ≤ ∑ z ∈ T, (rDeg Gstar T φ z : ℝ) := by
      calc (Heavy.card : ℝ) * ((mRoot m) ^ 5 - 1)
          = ∑ _z ∈ Heavy, ((mRoot m) ^ 5 - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ Heavy, (rDeg Gstar T φ z : ℝ) := Finset.sum_le_sum fun z hz ↦ by
            have := (Finset.mem_filter.mp hz).2; linarith
        _ ≤ ∑ z ∈ T, (rDeg Gstar T φ z : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ T)
              fun _ _ _ ↦ Nat.cast_nonneg _
    have hhand : ∑ z ∈ T, rDeg Gstar T φ z = 2 * (uncoloredInternal Gstar T φ).card := by
      simp_rw [rDeg_def]
      exact sum_card_filter_inc_of_subset_internalEdges Gstar (uncoloredInternal_subset Gstar T φ)
    have hhandR : (∑ z ∈ T, (rDeg Gstar T φ z : ℝ)) =
        2 * ((uncoloredInternal Gstar T φ).card : ℝ) := by exact_mod_cast hhand
    have hRT_lt : ((uncoloredInternal Gstar T φ).card : ℝ) < 3 * (mRoot m) ^ 10 := by
      have hleR : ((uncoloredInternal Gstar T φ).card : ℝ) ≤
          ((∑ β : C₂, partialMissingCount Gstar φ₂ β : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ _) hRT_sum
      exact hleR.trans_lt (hm10 ▸ hφ₂_sum)
    have hr10 : (mRoot m) ^ 5 * (mRoot m) ^ 5 = (mRoot m) ^ 10 := by ring
    nlinarith
  let B_heavy := T.filter fun w ↦ ∃ e ∈ internalEdges Gstar T,
    φ e = some α ∧ Gstar.Inc e.1 w ∧ ∃ z ∈ Heavy, Gstar.Inc e.1 z
  have hB_heavy : (B_heavy.card : ℝ) < 14 * (mRoot m) ^ 5 := by
    have hdiff_le : (B_heavy \ Heavy).card ≤ Heavy.card := by
      have hch_mem {w : V} (hw : w ∈ B_heavy \ Heavy) :
          ∃ z ∈ Heavy, ∃ e ∈ internalEdges Gstar T, φ e = some α ∧ Gstar.IsLink e.1 w z := by
        obtain ⟨hwB, hwNotH⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨_, e, heT, hce, hew, z, hzH, hez⟩ := Finset.mem_filter.mp hwB
        obtain ⟨x, _, y, _, hxy⟩ := mem_internalEdges.mp heT
        have hwz : w ≠ z := fun h ↦ hwNotH (h ▸ hzH)
        rcases hew.eq_or_eq_of_isLink hxy with rfl | rfl <;>
          rcases hez.eq_or_eq_of_isLink hxy with rfl | rfl
        · exact False.elim (hwz rfl)
        · exact ⟨z, hzH, e, heT, hce, hxy⟩
        · exact ⟨z, hzH, e, heT, hce, hxy.symm⟩
        · exact False.elim (hwz rfl)
      let fH : ↥(B_heavy \ Heavy) → V := fun w ↦ (hch_mem w.2).choose
      have hinj : Set.InjOn fH ↑(B_heavy \ Heavy).attach := fun w₁ _ w₂ _ heq ↦ by
        obtain ⟨_, e₁, _, hc₁, hl₁⟩ := (hch_mem w₁.2).choose_spec
        obtain ⟨_, e₂, _, hc₂, hl₂⟩ := (hch_mem w₂.2).choose_spec
        have hl₁' : Gstar.IsLink e₁.1 w₁.1 (fH w₁) := hl₁
        have hl₂' : Gstar.IsLink e₂.1 w₂.1 (fH w₂) := hl₂
        change fH w₁ = fH w₂ at heq
        have he_eq : e₁ = e₂ := (isProperExt_iff.mp hφ).1 e₁ e₂ (fH w₁) α
          hl₁'.inc_right (heq ▸ hl₂'.inc_right) hc₁ hc₂
        rw [he_eq, heq] at hl₁'
        exact Subtype.ext (hl₁'.symm.right_unique hl₂'.symm)
      rw [← Finset.card_attach, ← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card fun z hz ↦ by
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
        exact (hch_mem w.2).choose_spec.1
    have htot : B_heavy.card ≤ 2 * Heavy.card := by
      have hint : (B_heavy ∩ Heavy).card ≤ Heavy.card :=
        Finset.card_le_card Finset.inter_subset_right
      have hu : B_heavy.card ≤ (B_heavy \ Heavy).card + (B_heavy ∩ Heavy).card := by
        calc B_heavy.card
            = (B_heavy \ Heavy ∪ B_heavy ∩ Heavy).card := by rw [Finset.sdiff_union_inter]
          _ ≤ (B_heavy \ Heavy).card + (B_heavy ∩ Heavy).card := Finset.card_union_le _ _
      omega
    have htotR : (B_heavy.card : ℝ) ≤ 2 * (Heavy.card : ℝ) := by exact_mod_cast htot
    linarith
  have hbad_sub : T \ goodVerts m Gstar T E_Q φ α ⊆ B_free ∪ (T ∩ V_α) ∪ B_cross ∪ B_heavy := by
    intro w hw
    obtain ⟨hwT, hnotG⟩ := Finset.mem_sdiff.mp hw
    by_contra hnotBad
    simp only [Finset.mem_union] at hnotBad; push Not at hnotBad
    obtain ⟨⟨⟨hnFree, hnVQ⟩, hnCross⟩, hnHeavy⟩ := hnotBad
    have hnot_free : ¬ IsFree Gstar φ w α := fun hf ↦ hnFree (Finset.mem_filter.mpr ⟨hwT, hf⟩)
    rw [isFree_iff] at hnot_free; push Not at hnot_free
    obtain ⟨e, hew, hce⟩ := hnot_free
    have he_notQ : e ∉ E_Q := fun heQ ↦ hnVQ <| Finset.mem_inter.mpr ⟨hwT,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, heQ⟩, hew,
        Option.some.inj (((isProperExt_iff.mp hφ).2 ⟨e, heQ⟩).symm.trans hce)⟩⟩
    obtain ⟨_, _, _, hpartE⟩ := internal_and_cross_partition Gstar hdisj hunion
    have heU : e ∈ internalEdges Gstar S ∪ internalEdges Gstar T ∪ crossEdges Gstar S T :=
      hpartE ▸ Finset.mem_univ e
    have he_notS : e ∉ internalEdges Gstar S := fun heS ↦ by
      have hemp := filter_inc_internalEdges_other_eq_empty Gstar hdisj.symm hwT
      exact Finset.notMem_empty e (hemp ▸ Finset.mem_filter.mpr ⟨heS, hew⟩)
    have he_notH : e ∉ crossEdges Gstar S T := fun heH ↦
      hnCross (Finset.mem_filter.mpr ⟨hwT, e, Finset.mem_sdiff.mpr ⟨heH, he_notQ⟩, hce, hew⟩)
    have heT : e ∈ internalEdges Gstar T := by
      rcases Finset.mem_union.mp heU with heST | heH
      · rcases Finset.mem_union.mp heST with heS | heT
        exacts [False.elim (he_notS heS), heT]
      · exact False.elim (he_notH heH)
    refine hnotG (mem_goodVerts_iff.mpr ⟨hwT, e, mem_usableEdges_iff.mpr
      ⟨heT, he_notQ, hce, fun z hez ↦ ?_⟩, hew⟩)
    by_contra hge
    have hzT : z ∈ T := by
      obtain ⟨x, hxT, y, hyT, hxy⟩ := mem_internalEdges.mp heT
      rcases hez.eq_or_eq_of_isLink hxy with rfl | rfl
      exacts [hxT, hyT]
    exact hnHeavy (Finset.mem_filter.mpr ⟨hwT, e, heT, hce, hew, z,
      Finset.mem_filter.mpr ⟨hzT, le_of_not_gt hge⟩, hez⟩)
  have hbad_lt : ((T \ goodVerts m Gstar T E_Q φ α).card : ℝ) < 15 * (mRoot m) ^ 5 := by
    have hle_nat : (T \ goodVerts m Gstar T E_Q φ α).card ≤
        B_free.card + V_α.card + B_cross.card + B_heavy.card := by
      calc (T \ goodVerts m Gstar T E_Q φ α).card
          ≤ (B_free ∪ (T ∩ V_α) ∪ B_cross ∪ B_heavy).card := Finset.card_le_card hbad_sub
        _ ≤ (B_free ∪ (T ∩ V_α) ∪ B_cross).card + B_heavy.card := Finset.card_union_le _ _
        _ ≤ (B_free ∪ (T ∩ V_α)).card + B_cross.card + B_heavy.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ B_free.card + (T ∩ V_α).card + B_cross.card + B_heavy.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ B_free.card + V_α.card + B_cross.card + B_heavy.card := by
            have : (T ∩ V_α).card ≤ V_α.card := Finset.card_le_card Finset.inter_subset_right
            omega
    have hleR : ((T \ goodVerts m Gstar T E_Q φ α).card : ℝ) ≤
        (B_free.card : ℝ) + (V_α.card : ℝ) + (B_cross.card : ℝ) + (B_heavy.card : ℝ) := by
      exact_mod_cast hle_nat
    have hV8 : (V_α.card : ℝ) ≤ 8 := by exact_mod_cast hV_α_card
    linarith
  -- Count uncolored cross-neighbors of v in T
  let E_H_v := (crossEdges Gstar S T).filter fun e ↦ Gstar.Inc e.1 v
  let E_uncol := E_H_v.filter fun e ↦ ¬ (φ e).isSome
  let E_col := (crossEdges Gstar S T).filter fun e ↦ Gstar.Inc e.1 v ∧ (φ e).isSome
  have hpart_Hv : E_col.card + E_uncol.card = crossDegreeCount Gstar v T := by
    have h := Finset.card_filter_add_card_filter_not (s := E_H_v) (p := fun e ↦ (φ e).isSome)
    have heq_col : (E_H_v.filter fun e ↦ (φ e).isSome) = E_col := by
      ext e; simp [E_H_v, E_col, and_assoc]
    rw [heq_col, card_filter_inc_crossEdges_eq_crossDegreeCount Gstar hdisj hvS] at h
    exact h
  have hC3_v : (E_col.card : ℝ) < 2 * (mRoot m) ^ 5 :=
    card_colored_crossEdges_lt hε0 hm hdstar Gstar hdisj hdegS hC₂_card hφ
      (fun u _ ↦ (hrDeg u).1) hvS
  let U_v := T.filter fun w ↦ ∃ e ∈ crossEdges Gstar S T, φ e = none ∧ Gstar.IsLink e.1 v w
  have hUv_ge : E_uncol.card ≤ U_v.card := by
    have hlink_ex {e : E(Gstar)} (he : e ∈ E_uncol) :
        ∃ w ∈ T, φ e = none ∧ Gstar.IsLink e.1 v w := by
      obtain ⟨heHv, hnotSome⟩ := Finset.mem_filter.mp he
      have hnone : φ e = none := Option.not_isSome_iff_eq_none.mp hnotSome
      obtain ⟨heH, hev⟩ := Finset.mem_filter.mp heHv
      obtain ⟨a, haS, b, hbT, hab⟩ := mem_crossEdges.mp heH
      rcases hev.eq_or_eq_of_isLink hab with rfl | rfl
      · exact ⟨b, hbT, hnone, hab⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hvS hbT)
    let fU : ↥E_uncol → V := fun e ↦ (hlink_ex e.2).choose
    have hinj : Set.InjOn fU ↑E_uncol.attach := fun e₁ _ e₂ _ heq ↦ by
      obtain ⟨_, hn₁, hl₁⟩ := (hlink_ex e₁.2).choose_spec
      obtain ⟨_, hn₂, hl₂⟩ := (hlink_ex e₂.2).choose_spec
      have ho₁ : e₁.1 ∉ E_Q := fun hQ ↦ by
        have := (isProperExt_iff.mp hφ).2 ⟨e₁.1, hQ⟩; rw [hn₁] at this; simp at this
      have ho₂ : e₂.1 ∉ E_Q := fun hQ ↦ by
        have := (isProperExt_iff.mp hφ).2 ⟨e₂.1, hQ⟩; rw [hn₂] at this; simp at this
      change fU e₁ = fU e₂ at heq
      exact Subtype.ext (hSimpleOut e₁.1 e₂.1 ho₁ ho₂ v (fU e₁) hl₁ (heq ▸ hl₂))
    rw [← Finset.card_attach, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card fun w hw ↦ by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hwT, hn, hl⟩ := (hlink_ex e.2).choose_spec
      exact Finset.mem_filter.mpr ⟨hwT, e.1, (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).1).1,
        hn, hl⟩
  have hUv_sub : U_v ⊆ step3N1 m Gstar S T E_Q φ α v ∪ (T \ goodVerts m Gstar T E_Q φ α) := by
    intro w hw
    obtain ⟨hwT, hex⟩ := Finset.mem_filter.mp hw
    by_cases hwG : w ∈ goodVerts m Gstar T E_Q φ α
    · exact Finset.mem_union_left _ (mem_step3N1_iff.mpr ⟨hwG, hex⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwT, hwG⟩)
  have hN1_nat : E_uncol.card ≤
      (step3N1 m Gstar S T E_Q φ α v).card + (T \ goodVerts m Gstar T E_Q φ α).card :=
    hUv_ge.trans ((Finset.card_le_card hUv_sub).trans (Finset.card_union_le _ _))
  have hN1_R : (E_uncol.card : ℝ) ≤
      ((step3N1 m Gstar S T E_Q φ α v).card : ℝ) +
      ((T \ goodVerts m Gstar T E_Q φ α).card : ℝ) := by exact_mod_cast hN1_nat
  have hpart_R : (E_col.card : ℝ) + (E_uncol.card : ℝ) = (crossDegreeCount Gstar v T : ℝ) := by
    exact_mod_cast hpart_Hv
  have hdeg_vT : ((dstar : ℝ) - (mRoot m) ^ 4) / 2 ≤ (crossDegreeCount Gstar v T : ℝ) := by
    rw [hm4]; exact hdegST v hvS
  have hd_lb : (1 + ε) * (mRoot m) ^ 6 ≤ (dstar : ℝ) := by rwa [hm6]
  have hεr6 : 1000 * (mRoot m) ^ 5 ≤ ε * (mRoot m) ^ 6 := by
    have : ε * (mRoot m) ^ 6 = (ε * mRoot m) * (mRoot m) ^ 5 := by ring
    nlinarith
  rw [← hm6]
  linarith

private lemma five_le_card_inter {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} (hm : engineThreshold ε ≤ m)
    {V : Type*} [DecidableEq V] {T X Y : Finset V} (hT : T.card = m)
    (hXT : X ⊆ T) (hYT : Y ⊆ T)
    (hX : (m : ℝ) / 2 + ε * (m : ℝ) / 3 < (X.card : ℝ))
    (hY : (m : ℝ) / 2 + ε * (m : ℝ) / 3 < (Y.card : ℝ)) :
    5 ≤ (X ∩ Y).card := by
  have hr : 1000 ≤ mRoot m := one_thousand_le_mRoot hm
  have hεr : 1000 ≤ ε * mRoot m := one_thousand_le_mul_mRoot hε0 hm
  have hr0 : 0 ≤ mRoot m := mRoot_nonneg m
  have hm6 : (mRoot m) ^ 6 = (m : ℝ) := mRoot_pow_six m
  have hr2 : 1000 ^ 2 ≤ (mRoot m) ^ 2 := by nlinarith
  have hr4 : 1000 ^ 4 ≤ (mRoot m) ^ 4 := by nlinarith
  have hr5 : 1 ≤ (mRoot m) ^ 5 := by
    have : (mRoot m) ^ 5 = mRoot m * (mRoot m) ^ 4 := by ring
    nlinarith
  have hu : (X ∪ Y).card ≤ m := hT ▸ Finset.card_le_card (Finset.union_subset hXT hYT)
  have hiu := Finset.card_union_add_card_inter X Y
  have hiuR : ((X ∪ Y).card : ℝ) + ((X ∩ Y).card : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
    exact_mod_cast hiu
  have huR : ((X ∪ Y).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hu
  have hεm : 1000 ≤ ε * (m : ℝ) := by
    rw [← hm6]
    have : ε * (mRoot m) ^ 6 = (ε * mRoot m) * (mRoot m) ^ 5 := by ring
    nlinarith
  have hgt : (4 : ℝ) < ((X ∩ Y).card : ℝ) := by linarith
  have hgt_nat : 4 < (X ∩ Y).card := by exact_mod_cast hgt
  omega

/-! ### 4. 5-Edge and 7-Edge Switches & Step 3 Completion -/

private lemma step3_case_a {ε : ℝ} (hε0 : 0 < ε) {m dstar : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    {V β : Type*} [Fintype V] [DecidableEq V]
    (Gstar : Graph V β) [Gstar.Loopless] [Fintype E(Gstar)] [DecidableEq E(Gstar)]
    {A B : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) (hBcard : B.card = m)
    (hdegAB : ∀ v : V,
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v A : ℝ) ∧
      (crossDegreeCount Gstar v A : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ∧
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v B : ℝ) ∧
      (crossDegreeCount Gstar v B : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2)
    {E_Q : Finset E(Gstar)}
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    {C₂ : Finset ℕ} (hC₂_card : C₂.card = step2ColorCount m dstar)
    {c₀ : E_Q → C₂} (hc₀_mult : ∀ α : C₂, (Finset.univ.filter fun e : E_Q ↦ c₀ e = α).card ≤ 4)
    {φ₂ φ : E(Gstar) → Option C₂}
    (hφ₂_eq9 : ∀ α : C₂, (partialMissingCount Gstar φ₂ α : ℝ) < 5 * (m : ℝ) ^ ((2 : ℝ) / 3))
    (hφ₂_sum : ((∑ α : C₂, partialMissingCount Gstar φ₂ α : ℕ) : ℝ) <
      3 * (m : ℝ) ^ ((5 : ℝ) / 3))
    (hInv : Step3Inv m Gstar A B E_Q c₀ φ₂ φ) (α : C₂)
    {a b : V} (haA : a ∈ A) (hbB : b ∈ B)
    (ha_free : IsFree Gstar φ a α) (hb_free : IsFree Gstar φ b α) :
    ∃ φ' : E(Gstar) → Option C₂, Step3Inv m Gstar A B E_Q c₀ φ₂ φ' ∧
      (∑ β : C₂, partialMissingCount Gstar φ' β) + 2 =
        ∑ β : C₂, partialMissingCount Gstar φ β := by
  classical
  have hφ := hInv.1
  have hInvBA := step3Inv_symm hInv
  have hN1_b := step3N1_card_gt hε0 hm hdstar Gstar hdisj.symm
    (by rw [Finset.union_comm]; exact hunion) (fun u _ ↦ (hdegAB u).2.2.1)
    (fun u _ ↦ (hdegAB u).1) hSimpleOut hC₂_card hc₀_mult hφ₂_eq9 hφ₂_sum hInvBA α hbB
  obtain ⟨a₁, ha₁_N1⟩ := Finset.card_pos.mp
    (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ _) hN1_b))
  obtain ⟨ha₁_good, e_ba1, he_ba1_H, he_ba1_none, hl_ba1⟩ := mem_step3N1_iff.mp ha₁_N1
  let a₂ : V := alphaPartner ha₁_good
  let e_A : E(Gstar) := usableEdgeOf ha₁_good
  have ha₂_A : a₂ ∈ A := (mem_goodVerts_iff.mp (alphaPartner_mem_goodVerts ha₁_good)).1
  have ha₁_A : a₁ ∈ A := (mem_goodVerts_iff.mp ha₁_good).1
  have hl_eA : Gstar.IsLink e_A.1 a₁ a₂ := usableEdgeOf_isLink ha₁_good
  have hN1_a2 := step3N1_card_gt hε0 hm hdstar Gstar hdisj hunion
    (fun u _ ↦ (hdegAB u).1) (fun u _ ↦ (hdegAB u).2.2.1)
    hSimpleOut hC₂_card hc₀_mult hφ₂_eq9 hφ₂_sum hInv α ha₂_A
  have hN1_a := step3N1_card_gt hε0 hm hdstar Gstar hdisj hunion
    (fun u _ ↦ (hdegAB u).1) (fun u _ ↦ (hdegAB u).2.2.1)
    hSimpleOut hC₂_card hc₀_mult hφ₂_eq9 hφ₂_sum hInv α haA
  have hN2_a : (m : ℝ) / 2 + ε * (m : ℝ) / 3 < ((step3N2 m Gstar A B E_Q φ α a).card : ℝ) := by
    rwa [card_step3N2_eq hφ α a]
  have hsubN1 (z : V) : step3N1 m Gstar A B E_Q φ α z ⊆ B :=
    fun w hw ↦ (mem_goodVerts_iff.mp (mem_step3N1_iff.mp hw).1).1
  have hsubN2 (z : V) : step3N2 m Gstar A B E_Q φ α z ⊆ B := fun w hw ↦ by
    obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp hw
    exact (mem_goodVerts_iff.mp (alphaPartner_mem_goodVerts (mem_step3N1_iff.mp w'.2).1)).1
  have hint5 := five_le_card_inter hε0 hm hBcard (hsubN1 a₂) (hsubN2 a) hN1_a2 hN2_a
  obtain ⟨b₂, hb₂_int⟩ := Finset.card_pos.mp (by omega : 0 < (step3N1 m Gstar A B E_Q φ α a₂ ∩
    step3N2 m Gstar A B E_Q φ α a).card)
  obtain ⟨hb₂_N1_a2, hb₂_N2_a⟩ := Finset.mem_inter.mp hb₂_int
  obtain ⟨⟨b₁, hb₁_N1_a⟩, _, hb₂_eq⟩ := Finset.mem_image.mp hb₂_N2_a
  obtain ⟨hb₁_good, e_ab1, he_ab1_H, he_ab1_none, hl_ab1⟩ := mem_step3N1_iff.mp hb₁_N1_a
  obtain ⟨_, e_a2b2, he_a2b2_H, he_a2b2_none, hl_a2b2⟩ := mem_step3N1_iff.mp hb₂_N1_a2
  let e_B : E(Gstar) := usableEdgeOf hb₁_good
  have hl_eB : Gstar.IsLink e_B.1 b₁ b₂ := hb₂_eq ▸ usableEdgeOf_isLink hb₁_good
  have hb₁_B : b₁ ∈ B := (mem_goodVerts_iff.mp hb₁_good).1
  have hb₂_B : b₂ ∈ B := (mem_goodVerts_iff.mp (mem_step3N1_iff.mp hb₂_N1_a2).1).1
  -- Distinctness of all 6 vertices [a, b₁, a₂, b₂, b, a₁]
  have heA_u := mem_usableEdges_iff.mp (usableEdgeOf_mem ha₁_good)
  have heB_u := mem_usableEdges_iff.mp (usableEdgeOf_mem hb₁_good)
  have ha₁_ne_a₂ : a₁ ≠ a₂ := (alphaPartner_ne ha₁_good).symm
  have hb₁_ne_b₂ : b₁ ≠ b₂ := fun h ↦ alphaPartner_ne hb₁_good (hb₂_eq.trans h.symm)
  have ha_ne_a₁ : a ≠ a₁ := fun h ↦ isFree_iff.mp ha_free e_A (h ▸ hl_eA.inc_left) heA_u.2.2.1
  have ha_ne_a₂ : a ≠ a₂ := fun h ↦ isFree_iff.mp ha_free e_A (h ▸ hl_eA.inc_right) heA_u.2.2.1
  have hb_ne_b₁ : b ≠ b₁ := fun h ↦ isFree_iff.mp hb_free e_B (h ▸ hl_eB.inc_left) heB_u.2.2.1
  have hb_ne_b₂ : b ≠ b₂ := fun h ↦ isFree_iff.mp hb_free e_B (h ▸ hl_eB.inc_right) heB_u.2.2.1
  have hnotAB {x y : V} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
    fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  let L_off : List (E(Gstar) × V × V) := [(e_A, a₁, a₂), (e_B, b₁, b₂)]
  let L_on : List (E(Gstar) × V × V) := [(e_ab1, a, b₁), (e_a2b2, a₂, b₂), (e_ba1, b, a₁)]
  have hnodup_on : (L_on.flatMap fun t ↦ [t.2.1, t.2.2]).Nodup := by
    simp only [L_on, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨hnotAB haA hb₁_B, ha_ne_a₂, hnotAB haA hb₂_B, hnotAB haA hbB, ha_ne_a₁⟩,
      ⟨(hnotAB ha₂_A hb₁_B).symm, hb₁_ne_b₂, hb_ne_b₁.symm, (hnotAB ha₁_A hb₁_B).symm⟩,
      ⟨hnotAB ha₂_A hb₂_B, hnotAB ha₂_A hbB, ha₁_ne_a₂.symm⟩,
      ⟨hb_ne_b₂.symm, (hnotAB ha₁_A hb₂_B).symm⟩,
      (hnotAB ha₁_A hbB).symm, ⟨not_false, List.nodup_nil⟩⟩
  have hnodup_off : (L_off.flatMap fun t ↦ [t.2.1, t.2.2]).Nodup := by
    simp only [L_off, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨ha₁_ne_a₂, hnotAB ha₁_A hb₁_B, hnotAB ha₁_A hb₂_B⟩,
      ⟨hnotAB ha₂_A hb₁_B, hnotAB ha₂_A hb₂_B⟩, hb₁_ne_b₂, ⟨not_false, List.nodup_nil⟩⟩
  obtain ⟨hOff_m, hOff_c, _⟩ := matching_of_nodup_links Gstar L_off
    (by simp [L_off, hl_eA, hl_eB]) hnodup_off
  obtain ⟨hOn_m, hOn_c, hOn_len⟩ := matching_of_nodup_links Gstar L_on
    (by simp [L_on, hl_ab1, hl_a2b2, hl_ba1]) hnodup_on
  let U_off := (L_off.map Prod.fst).toFinset
  let U_on := (L_on.map Prod.fst).toFinset
  let V_int := (L_off.flatMap fun t ↦ [t.2.1, t.2.2]).toFinset
  have he_notQ {e : E(Gstar)} (hn : φ e = none) : e ∉ E_Q := fun hQ ↦ by
    have := (isProperExt_iff.mp hφ).2 ⟨e, hQ⟩; rw [hn] at this; simp at this
  have hOff_A_sub : U_off ∩ internalEdges Gstar A ⊆ {e_A} := fun e he ↦ by
    obtain ⟨heU, heIA⟩ := Finset.mem_inter.mp he
    simp only [U_off, L_off, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.insert_empty, Finset.mem_insert, Finset.mem_singleton] at heU ⊢
    rcases heU with rfl | rfl
    · rfl
    · exact False.elim (Finset.disjoint_left.mp (internal_and_cross_partition Gstar hdisj hunion).1
        heIA heB_u.1)
  have hOff_B_sub : U_off ∩ internalEdges Gstar B ⊆ {e_B} := fun e he ↦ by
    obtain ⟨heU, heIB⟩ := Finset.mem_inter.mp he
    simp only [U_off, L_off, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.insert_empty, Finset.mem_insert, Finset.mem_singleton] at heU ⊢
    rcases heU with rfl | rfl
    · exact False.elim (Finset.disjoint_left.mp (internal_and_cross_partition Gstar hdisj hunion).1
        heA_u.1 heIB)
    · rfl
  refine apply_alternating_switch hdisj hunion hInv α U_off U_on V_int a b
    (hnotAB haA hbB)
    (by simp [V_int, L_off, ha_ne_a₁, ha_ne_a₂, hnotAB haA hb₁_B, hnotAB haA hb₂_B])
    (by simp [V_int, L_off, (hnotAB ha₁_A hbB).symm, (hnotAB ha₂_A hbB).symm, hb_ne_b₁, hb_ne_b₂])
    (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_)
    hOff_m hOff_c hOn_m (fun z ↦ ?_) ha_free hb_free
    ((Finset.card_le_card hOff_A_sub).trans (by simp))
    ((Finset.card_le_card hOff_B_sub).trans (by simp))
    (hOn_len.trans (by simp [L_on]))
    (fun e he z hz ↦ by rw [Finset.mem_singleton.mp (hOff_A_sub he)] at hz; exact heA_u.2.2.2 z hz)
    (fun e he z hz ↦ by rw [Finset.mem_singleton.mp (hOff_B_sub he)] at hz; exact heB_u.2.2.2 z hz)
  · simp only [U_off, L_off, List.map, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ heA_u.1, heA_u.2.1⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ heB_u.1, heB_u.2.1⟩
  · simp only [U_on, L_on, List.map, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨he_ab1_H, he_notQ he_ab1_none⟩
    · exact Finset.mem_sdiff.mpr ⟨he_a2b2_H, he_notQ he_a2b2_none⟩
    · exact Finset.mem_sdiff.mpr ⟨crossEdges_comm Gstar B A ▸ he_ba1_H, he_notQ he_ba1_none⟩
  · simp only [U_off, L_off, List.map, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl
    exacts [heA_u.2.2.1, heB_u.2.2.1]
  · simp only [U_on, L_on, List.map, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl
    exacts [he_ab1_none, he_a2b2_none, he_ba1_none]
  · rw [hOn_c z]
    simp only [V_int, L_off, L_on, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]

/-- Symmetric 7-edge alternating path switch connecting distinct `a, a^* ∈ S`. -/
private lemma step3_case_b {ε : ℝ} (hε0 : 0 < ε) {m dstar : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    {V β : Type*} [Fintype V] [DecidableEq V]
    (Gstar : Graph V β) [Gstar.Loopless] [Fintype E(Gstar)] [DecidableEq E(Gstar)]
    {S T : Finset V} (hdisj : Disjoint S T) (hunion : S ∪ T = Finset.univ) (hTcard : T.card = m)
    (hdegST : ∀ v : V,
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v S : ℝ) ∧
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v T : ℝ))
    {E_Q : Finset E(Gstar)}
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    {C₂ : Finset ℕ} (hC₂_card : C₂.card = step2ColorCount m dstar)
    {c₀ : E_Q → C₂} (hc₀_mult : ∀ α : C₂, (Finset.univ.filter fun e : E_Q ↦ c₀ e = α).card ≤ 4)
    {φ₂ φ : E(Gstar) → Option C₂}
    (hφ₂_eq9 : ∀ α : C₂, (partialMissingCount Gstar φ₂ α : ℝ) < 5 * (m : ℝ) ^ ((2 : ℝ) / 3))
    (hφ₂_sum : ((∑ α : C₂, partialMissingCount Gstar φ₂ α : ℕ) : ℝ) <
      3 * (m : ℝ) ^ ((5 : ℝ) / 3))
    (hInv : Step3Inv m Gstar S T E_Q c₀ φ₂ φ) (α : C₂)
    {a a_star : V} (haS : a ∈ S) (hasS : a_star ∈ S) (hne_aa : a ≠ a_star)
    (ha_free : IsFree Gstar φ a α) (has_free : IsFree Gstar φ a_star α) :
    ∃ φ' : E(Gstar) → Option C₂, Step3Inv m Gstar S T E_Q c₀ φ₂ φ' ∧
      (∑ β : C₂, partialMissingCount Gstar φ' β) + 2 =
        ∑ β : C₂, partialMissingCount Gstar φ β := by
  classical
  have hφ := hInv.1
  have hInvTS := step3Inv_symm hInv
  have hN1_as := step3N1_card_gt hε0 hm hdstar Gstar hdisj hunion
    (fun u _ ↦ (hdegST u).1) (fun u _ ↦ (hdegST u).2)
    hSimpleOut hC₂_card hc₀_mult hφ₂_eq9 hφ₂_sum hInv α hasS
  obtain ⟨b₁_star, hb₁s_N1⟩ := Finset.card_pos.mp
    (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ _) hN1_as))
  obtain ⟨hb₁s_good, e_as_b1s, he_as_b1s_H, he_as_b1s_none, hl_as_b1s⟩ :=
    mem_step3N1_iff.mp hb₁s_N1
  let b₂_star : V := alphaPartner hb₁s_good
  let e_Bs : E(Gstar) := usableEdgeOf hb₁s_good
  have hb₁s_T : b₁_star ∈ T := (mem_goodVerts_iff.mp hb₁s_good).1
  have hb₂s_good : b₂_star ∈ goodVerts m Gstar T E_Q φ α := alphaPartner_mem_goodVerts hb₁s_good
  have hb₂s_T : b₂_star ∈ T := (mem_goodVerts_iff.mp hb₂s_good).1
  have hl_eBs : Gstar.IsLink e_Bs.1 b₁_star b₂_star := usableEdgeOf_isLink hb₁s_good
  -- Step from b₂_star ∈ T to a₂_star ∈ S and partner a₂ ∈ S
  have hN1_b2s := step3N1_card_gt hε0 hm hdstar Gstar hdisj.symm
    (by rw [Finset.union_comm]; exact hunion) (fun u _ ↦ (hdegST u).2) (fun u _ ↦ (hdegST u).1)
    hSimpleOut hC₂_card hc₀_mult hφ₂_eq9 hφ₂_sum hInvTS α hb₂s_T
  obtain ⟨a₂_star, ha₂s_N1⟩ := Finset.card_pos.mp
    (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ _) hN1_b2s))
  obtain ⟨ha₂s_good, e_b2s_a2s, he_b2s_a2s_H, he_b2s_a2s_none, hl_b2s_a2s⟩ :=
    mem_step3N1_iff.mp ha₂s_N1
  let a₂ : V := alphaPartner ha₂s_good
  let e_S2 : E(Gstar) := usableEdgeOf ha₂s_good
  have ha₂s_S : a₂_star ∈ S := (mem_goodVerts_iff.mp ha₂s_good).1
  have ha₂_S : a₂ ∈ S := (mem_goodVerts_iff.mp (alphaPartner_mem_goodVerts ha₂s_good)).1
  have hl_eS2 : Gstar.IsLink e_S2.1 a₂_star a₂ := usableEdgeOf_isLink ha₂s_good
  -- Intersect N₁(a₂) and N₂(a) inside T, avoiding {b₁_star, b₂_star}
  have hN1_a2 := step3N1_card_gt hε0 hm hdstar Gstar hdisj hunion
    (fun u _ ↦ (hdegST u).1) (fun u _ ↦ (hdegST u).2)
    hSimpleOut hC₂_card hc₀_mult hφ₂_eq9 hφ₂_sum hInv α ha₂_S
  have hN1_a := step3N1_card_gt hε0 hm hdstar Gstar hdisj hunion
    (fun u _ ↦ (hdegST u).1) (fun u _ ↦ (hdegST u).2)
    hSimpleOut hC₂_card hc₀_mult hφ₂_eq9 hφ₂_sum hInv α haS
  have hN2_a : (m : ℝ) / 2 + ε * (m : ℝ) / 3 < ((step3N2 m Gstar S T E_Q φ α a).card : ℝ) := by
    rwa [card_step3N2_eq hφ α a]
  have hsubN1 (z : V) : step3N1 m Gstar S T E_Q φ α z ⊆ T :=
    fun w hw ↦ (mem_goodVerts_iff.mp (mem_step3N1_iff.mp hw).1).1
  have hsubN2 (z : V) : step3N2 m Gstar S T E_Q φ α z ⊆ T := fun w hw ↦ by
    obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp hw
    exact (mem_goodVerts_iff.mp (alphaPartner_mem_goodVerts (mem_step3N1_iff.mp w'.2).1)).1
  have hint5 := five_le_card_inter hε0 hm hTcard (hsubN1 a₂) (hsubN2 a) hN1_a2 hN2_a
  let Inter := step3N1 m Gstar S T E_Q φ α a₂ ∩ step3N2 m Gstar S T E_Q φ α a
  have hint5' : 5 ≤ Inter.card := hint5
  have hsdiff_pos : 0 < (Inter \ ({b₁_star, b₂_star} : Finset V)).card := by
    have hle2 : ({b₁_star, b₂_star} : Finset V).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have hs := Finset.le_card_sdiff ({b₁_star, b₂_star} : Finset V) Inter
    change Inter.card - _ ≤ _ at hs; omega
  obtain ⟨b₂, hb₂_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
  obtain ⟨hb₂_int, hb₂_avoid⟩ := Finset.mem_sdiff.mp hb₂_sdiff
  obtain ⟨hb₂_N1_a2, hb₂_N2_a⟩ := Finset.mem_inter.mp hb₂_int
  obtain ⟨⟨b₁, hb₁_N1_a⟩, _, hb₂_eq⟩ := Finset.mem_image.mp hb₂_N2_a
  obtain ⟨hb₁_good, e_ab1, he_ab1_H, he_ab1_none, hl_ab1⟩ := mem_step3N1_iff.mp hb₁_N1_a
  obtain ⟨_, e_a2b2, he_a2b2_H, he_a2b2_none, hl_a2b2⟩ := mem_step3N1_iff.mp hb₂_N1_a2
  let e_T12 : E(Gstar) := usableEdgeOf hb₁_good
  have hl_eT12 : Gstar.IsLink e_T12.1 b₁ b₂ := hb₂_eq ▸ usableEdgeOf_isLink hb₁_good
  have hb₁_T : b₁ ∈ T := (mem_goodVerts_iff.mp hb₁_good).1
  have hb₂_T : b₂ ∈ T := (mem_goodVerts_iff.mp (mem_step3N1_iff.mp hb₂_N1_a2).1).1
  -- Pairwise distinctness of all 8 vertices
  have heBs_u := mem_usableEdges_iff.mp (usableEdgeOf_mem hb₁s_good)
  have heS2_u := mem_usableEdges_iff.mp (usableEdgeOf_mem ha₂s_good)
  have heT12_u := mem_usableEdges_iff.mp (usableEdgeOf_mem hb₁_good)
  have ha₂s_ne_a₂ : a₂_star ≠ a₂ := (alphaPartner_ne ha₂s_good).symm
  have hb₁s_ne_b₂s : b₁_star ≠ b₂_star := (alphaPartner_ne hb₁s_good).symm
  have hb₁_ne_b₂ : b₁ ≠ b₂ := fun h ↦ alphaPartner_ne hb₁_good (hb₂_eq.trans h.symm)
  have hb₂_ne_b₁s : b₂ ≠ b₁_star := fun h ↦ hb₂_avoid (by simp [h])
  have hb₂_ne_b₂s : b₂ ≠ b₂_star := fun h ↦ hb₂_avoid (by simp [h])
  have hb₁_ne_b₁s : b₁ ≠ b₁_star := fun h ↦ by
    have hcongr : alphaPartner hb₁_good = alphaPartner hb₁s_good := by subst h; rfl
    exact hb₂_ne_b₂s (hb₂_eq.symm.trans hcongr)
  have hb₁_ne_b₂s : b₁ ≠ b₂_star := fun h ↦ by
    have hcongr : alphaPartner hb₁_good = alphaPartner hb₂s_good := by subst h; rfl
    exact hb₂_ne_b₁s (hb₂_eq.symm.trans (hcongr.trans (alphaPartner_involutive hφ hb₁s_good)))
  have ha_ne_a₂s : a ≠ a₂_star :=
    fun h ↦ isFree_iff.mp ha_free e_S2 (h ▸ hl_eS2.inc_left) heS2_u.2.2.1
  have ha_ne_a₂ : a ≠ a₂ := fun h ↦ isFree_iff.mp ha_free e_S2 (h ▸ hl_eS2.inc_right) heS2_u.2.2.1
  have has_ne_a₂s : a_star ≠ a₂_star :=
    fun h ↦ isFree_iff.mp has_free e_S2 (h ▸ hl_eS2.inc_left) heS2_u.2.2.1
  have has_ne_a₂ : a_star ≠ a₂ :=
    fun h ↦ isFree_iff.mp has_free e_S2 (h ▸ hl_eS2.inc_right) heS2_u.2.2.1
  have hnotST {x y : V} (hx : x ∈ S) (hy : y ∈ T) : x ≠ y :=
    fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  let L_off : List (E(Gstar) × V × V) :=
    [(e_T12, b₁, b₂), (e_Bs, b₁_star, b₂_star), (e_S2, a₂_star, a₂)]
  let L_on : List (E(Gstar) × V × V) :=
    [(e_ab1, a, b₁), (e_a2b2, a₂, b₂), (e_b2s_a2s, a₂_star, b₂_star), (e_as_b1s, a_star, b₁_star)]
  have hnodup_off : (L_off.flatMap fun t ↦ [t.2.1, t.2.2]).Nodup := by
    simp only [L_off, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨hb₁_ne_b₂, hb₁_ne_b₁s, hb₁_ne_b₂s, (hnotST ha₂s_S hb₁_T).symm,
        (hnotST ha₂_S hb₁_T).symm⟩,
      ⟨hb₂_ne_b₁s, hb₂_ne_b₂s, (hnotST ha₂s_S hb₂_T).symm, (hnotST ha₂_S hb₂_T).symm⟩,
      ⟨hb₁s_ne_b₂s, (hnotST ha₂s_S hb₁s_T).symm, (hnotST ha₂_S hb₁s_T).symm⟩,
      ⟨(hnotST ha₂s_S hb₂s_T).symm, (hnotST ha₂_S hb₂s_T).symm⟩,
      ha₂s_ne_a₂, ⟨not_false, List.nodup_nil⟩⟩
  have hnodup_on : (L_on.flatMap fun t ↦ [t.2.1, t.2.2]).Nodup := by
    simp only [L_on, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨hnotST haS hb₁_T, ha_ne_a₂, hnotST haS hb₂_T, ha_ne_a₂s, hnotST haS hb₂s_T, hne_aa,
        hnotST haS hb₁s_T⟩,
      ⟨(hnotST ha₂_S hb₁_T).symm, hb₁_ne_b₂, (hnotST ha₂s_S hb₁_T).symm, hb₁_ne_b₂s,
        (hnotST hasS hb₁_T).symm, hb₁_ne_b₁s⟩,
      ⟨hnotST ha₂_S hb₂_T, ha₂s_ne_a₂.symm, hnotST ha₂_S hb₂s_T, has_ne_a₂.symm,
        hnotST ha₂_S hb₁s_T⟩,
      ⟨(hnotST ha₂s_S hb₂_T).symm, hb₂_ne_b₂s, (hnotST hasS hb₂_T).symm, hb₂_ne_b₁s⟩,
      ⟨hnotST ha₂s_S hb₂s_T, has_ne_a₂s.symm, hnotST ha₂s_S hb₁s_T⟩,
      ⟨(hnotST hasS hb₂s_T).symm, hb₁s_ne_b₂s.symm⟩,
      hnotST hasS hb₁s_T, ⟨not_false, List.nodup_nil⟩⟩
  obtain ⟨hOff_m, hOff_c, _⟩ := matching_of_nodup_links Gstar L_off
    (by simp [L_off, hl_eT12, hl_eBs, hl_eS2]) hnodup_off
  obtain ⟨hOn_m, hOn_c, hOn_len⟩ := matching_of_nodup_links Gstar L_on
    (by simp [L_on, hl_ab1, hl_a2b2, hl_b2s_a2s.symm, hl_as_b1s]) hnodup_on
  let U_off := (L_off.map Prod.fst).toFinset
  let U_on := (L_on.map Prod.fst).toFinset
  let V_int := (L_off.flatMap fun t ↦ [t.2.1, t.2.2]).toFinset
  have he_notQ {e : E(Gstar)} (hn : φ e = none) : e ∉ E_Q := fun hQ ↦ by
    have := (isProperExt_iff.mp hφ).2 ⟨e, hQ⟩; rw [hn] at this; simp at this
  have hST_disj := (internal_and_cross_partition Gstar hdisj hunion).1
  have hOff_S_sub : U_off ∩ internalEdges Gstar S ⊆ {e_S2} := fun e he ↦ by
    obtain ⟨heU, heIS⟩ := Finset.mem_inter.mp he
    simp only [U_off, L_off, List.map, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at heU
    rcases heU with rfl | rfl | rfl
    · exact False.elim (Finset.disjoint_left.mp hST_disj heIS heT12_u.1)
    · exact False.elim (Finset.disjoint_left.mp hST_disj heIS heBs_u.1)
    · exact Finset.mem_singleton_self _
  have hOff_T_sub : U_off ∩ internalEdges Gstar T ⊆ {e_T12, e_Bs} := fun e he ↦ by
    obtain ⟨heU, heIT⟩ := Finset.mem_inter.mp he
    simp only [U_off, L_off, List.map, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at heU
    rcases heU with rfl | rfl | rfl
    · simp
    · simp
    · exact False.elim (Finset.disjoint_left.mp hST_disj heS2_u.1 heIT)
  refine apply_alternating_switch hdisj hunion hInv α U_off U_on V_int a a_star
    hne_aa
    (by simp [V_int, L_off, hnotST haS hb₁_T, hnotST haS hb₂_T, hnotST haS hb₁s_T,
      hnotST haS hb₂s_T, ha_ne_a₂s, ha_ne_a₂])
    (by simp [V_int, L_off, hnotST hasS hb₁_T, hnotST hasS hb₂_T, hnotST hasS hb₁s_T,
      hnotST hasS hb₂s_T, has_ne_a₂s, has_ne_a₂])
    (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_)
    hOff_m hOff_c hOn_m (fun z ↦ ?_) ha_free has_free
    ((Finset.card_le_card hOff_S_sub).trans (by simp))
    ((Finset.card_le_card hOff_T_sub).trans ((Finset.card_insert_le _ _).trans (by simp)))
    (hOn_len.trans (by simp [L_on]))
    (fun e he z hz ↦ by rw [Finset.mem_singleton.mp (hOff_S_sub he)] at hz; exact heS2_u.2.2.2 z hz)
    (fun e he z hz ↦ by
      rcases Finset.mem_insert.mp (hOff_T_sub he) with rfl | heBs
      · exact heT12_u.2.2.2 z hz
      · rw [Finset.mem_singleton.mp heBs] at hz; exact heBs_u.2.2.2 z hz)
  · simp only [U_off, L_off, List.map, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ heT12_u.1, heT12_u.2.1⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ heBs_u.1, heBs_u.2.1⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ heS2_u.1, heS2_u.2.1⟩
  · simp only [U_on, L_on, List.map, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨he_ab1_H, he_notQ he_ab1_none⟩
    · exact Finset.mem_sdiff.mpr ⟨he_a2b2_H, he_notQ he_a2b2_none⟩
    · exact Finset.mem_sdiff.mpr ⟨crossEdges_comm Gstar T S ▸ he_b2s_a2s_H,
        he_notQ he_b2s_a2s_none⟩
    · exact Finset.mem_sdiff.mpr ⟨he_as_b1s_H, he_notQ he_as_b1s_none⟩
  · simp only [U_off, L_off, List.map, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl
    exacts [heT12_u.2.2.1, heBs_u.2.2.1, heS2_u.2.2.1]
  · simp only [U_on, L_on, List.map, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    exacts [he_ab1_none, he_a2b2_none, he_b2s_a2s_none, he_as_b1s_none]
  · rw [hOn_c z]
    simp only [V_int, L_off, L_on, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]

/-- Given an equitable bipartition `V(G*) = A ∪ B` into parts of size `m` with equal internal
edge counts, a precolored edge set `E_Q` outside which `G*` has no parallel edges, and a proper
partial `C₂`-coloring `φ₂` of `G*_A ∪ G*_B ∪ E_Q` with bounded per-color and total missing-vertex
counts, there exists a proper partial `C₂`-extension `φ₃` of `c₀` on `G*` in which every color in
`C₂` is a perfect matching of `G*`, the uncolored internal subgraphs on `A` and `B` have equal
size `< 4 * m ^ (5 / 3)` and maximum degree `< m ^ (5 / 6)`, and every vertex is incident to fewer
than `2 * m ^ (5 / 6)` `φ₃`-colored cross-edges between `A` and `B`. -/
theorem exists_step3_perfect_matchings {ε : ℝ} (hε0 : 0 < ε) {m dstar : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    {V β : Type*} [Fintype V] [DecidableEq V] (hcardV : Fintype.card V = 2 * m)
    (Gstar : Graph V β) [Gstar.Loopless] [Fintype E(Gstar)] [DecidableEq E(Gstar)]
    (hV : V(Gstar) = Set.univ) {A B : Finset V}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hAcard : A.card = m) (hBcard : B.card = m)
    (hdegAB : ∀ v : V,
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v A : ℝ) ∧
      (crossDegreeCount Gstar v A : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ∧
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v B : ℝ) ∧
      (crossDegreeCount Gstar v B : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2)
    (hEA_eq_EB : (internalEdges Gstar A).card = (internalEdges Gstar B).card)
    (E_Q : Finset E(Gstar))
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    {C₂ : Finset ℕ} (hC₂_card : C₂.card = step2ColorCount m dstar)
    (c₀ : E_Q → C₂)
    (hc₀_mult : ∀ α : C₂, (Finset.univ.filter fun e : E_Q ↦ c₀ e = α).card ≤ 4)
    (φ₂ : E(Gstar) → Option C₂) (hφ₂_prop : IsProperExt Gstar E_Q c₀ φ₂)
    (hφ₂_some : ∀ e : E(Gstar),
      (φ₂ e).isSome ↔ e ∈ internalEdges Gstar A ∪ internalEdges Gstar B ∪ E_Q)
    (hφ₂_eq9 : ∀ α : C₂, (partialMissingCount Gstar φ₂ α : ℝ) < 5 * (m : ℝ) ^ ((2 : ℝ) / 3))
    (hφ₂_sum : ((∑ α : C₂, partialMissingCount Gstar φ₂ α : ℕ) : ℝ) <
      3 * (m : ℝ) ^ ((5 : ℝ) / 3)) :
    ∃ φ₃ : E(Gstar) → Option C₂,
      IsProperExt Gstar E_Q c₀ φ₃ ∧
      (∀ α : C₂, ∀ v : V, ∃! e : E(Gstar), Gstar.Inc e.1 v ∧ φ₃ e = some α) ∧
      (uncoloredInternal Gstar A φ₃).card = (uncoloredInternal Gstar B φ₃).card ∧
      ((uncoloredInternal Gstar A φ₃).card : ℝ) < 4 * (m : ℝ) ^ ((5 : ℝ) / 3) ∧
      (∀ v : V, (rDeg Gstar A φ₃ v : ℝ) < (m : ℝ) ^ ((5 : ℝ) / 6) ∧
        (rDeg Gstar B φ₃ v : ℝ) < (m : ℝ) ^ ((5 : ℝ) / 6)) ∧
      ∀ v : V, (coloredCrossDeg Gstar A B φ₃ v : ℝ) < 2 * (m : ℝ) ^ ((5 : ℝ) / 6) := by
  classical
  have hr : 1000 ≤ mRoot m := one_thousand_le_mRoot hm
  have hr5_pos : 0 < (mRoot m) ^ 5 := by positivity
  obtain ⟨_, hAH_dj, hBH_dj, _⟩ := internal_and_cross_partition Gstar hdisj hunion
  have huncol_init (S : Finset V) (hsub : internalEdges Gstar S ⊆
      internalEdges Gstar A ∪ internalEdges Gstar B ∪ E_Q) :
      uncoloredInternal Gstar S φ₂ = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      obtain ⟨heS, hnone⟩ := mem_uncoloredInternal.mp he
      have hsome := (hφ₂_some e).mpr (hsub heS)
      rw [hnone] at hsome; simp at hsome
  have hRA0 := huncol_init A (Finset.subset_union_left.trans Finset.subset_union_left)
  have hRB0 := huncol_init B (Finset.subset_union_right.trans Finset.subset_union_left)
  have hInv_init : Step3Inv m Gstar A B E_Q c₀ φ₂ φ₂ := by
    refine ⟨hφ₂_prop, by simp [hRA0], by simp [hRB0], fun v ↦ ?_, fun _ ↦ le_rfl, fun α ↦ ?_⟩
    · simp only [rDeg_def, hRA0, hRB0, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      exact ⟨hr5_pos, hr5_pos⟩
    · have hemp : ((crossEdges Gstar A B \ E_Q).filter fun e ↦ φ₂ e = some α) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro e heH hc
        obtain ⟨heC, he_notQ⟩ := Finset.mem_sdiff.mp heH
        rcases Finset.mem_union.mp ((hφ₂_some e).mp (by simp [hc])) with heI | heQ
        · rcases Finset.mem_union.mp heI with heA | heB
          exacts [Finset.disjoint_left.mp hAH_dj heA heC, Finset.disjoint_left.mp hBH_dj heB heC]
        · exact he_notQ heQ
      simp [hemp]
  -- Strong induction on total missing count down to 0
  have hind : ∀ (N : ℕ) (φ : E(Gstar) → Option C₂),
      Step3Inv m Gstar A B E_Q c₀ φ₂ φ →
      ∑ α : C₂, partialMissingCount Gstar φ α = N →
      ∃ φ₃ : E(Gstar) → Option C₂, Step3Inv m Gstar A B E_Q c₀ φ₂ φ₃ ∧
        ∑ α : C₂, partialMissingCount Gstar φ₃ α = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro φ hInv hsumN
      by_cases h0 : N = 0
      · exact ⟨φ, hInv, hsumN.trans h0⟩
      have hpos_sum : 0 < ∑ α : C₂, partialMissingCount Gstar φ α := by omega
      obtain ⟨α, _, hα_pos⟩ := Finset.sum_pos_iff.mp hpos_sum
      have heven : partialMissingCount Gstar φ α % 2 = 0 := by
        rw [partialMissingCount_mod_two Gstar hV hInv.1 α, hcardV]; omega
      have hge2 : 1 < partialMissingCount Gstar φ α := by omega
      rw [partialMissingCount_def] at hge2
      obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hge2
      have hu_free : IsFree Gstar φ u α := (Finset.mem_filter.mp hu).2
      have hw_free : IsFree Gstar φ w α := (Finset.mem_filter.mp hw).2
      have hstep : ∃ φ' : E(Gstar) → Option C₂, Step3Inv m Gstar A B E_Q c₀ φ₂ φ' ∧
          (∑ β : C₂, partialMissingCount Gstar φ' β) + 2 =
            ∑ β : C₂, partialMissingCount Gstar φ β := by
        rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ u) with huA | huB <;>
          rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ w) with hwA | hwB
        · exact step3_case_b hε0 hm hdstar Gstar hdisj hunion hBcard
            (fun v ↦ ⟨(hdegAB v).1, (hdegAB v).2.2.1⟩) hSimpleOut hC₂_card hc₀_mult
            hφ₂_eq9 hφ₂_sum hInv α huA hwA huw hu_free hw_free
        · exact step3_case_a hε0 hm hdstar Gstar hdisj hunion hBcard hdegAB
            hSimpleOut hC₂_card hc₀_mult hφ₂_eq9 hφ₂_sum hInv α huA hwB hu_free hw_free
        · exact step3_case_a hε0 hm hdstar Gstar hdisj hunion hBcard hdegAB
            hSimpleOut hC₂_card hc₀_mult hφ₂_eq9 hφ₂_sum hInv α hwA huB hw_free hu_free
        · obtain ⟨φ', hInvBA', hdec⟩ := step3_case_b hε0 hm hdstar Gstar hdisj.symm
            (by rw [Finset.union_comm]; exact hunion) hAcard
            (fun v ↦ ⟨(hdegAB v).2.2.1, (hdegAB v).1⟩) hSimpleOut hC₂_card hc₀_mult
            hφ₂_eq9 hφ₂_sum (step3Inv_symm hInv) α huB hwB huw hu_free hw_free
          exact ⟨φ', step3Inv_symm hInvBA', hdec⟩
      obtain ⟨φ', hInv', hdec⟩ := hstep
      exact ih (∑ β : C₂, partialMissingCount Gstar φ' β) (by omega) φ' hInv' rfl
  obtain ⟨φ₃, hInv₃, hsum0⟩ := hind _ φ₂ hInv_init rfl
  obtain ⟨hφ₃_prop, hRA₃_le, _, hrDeg₃, _, _⟩ := hInv₃
  have hmiss0 (α : C₂) : partialMissingCount Gstar φ₃ α = 0 :=
    (Finset.sum_eq_zero_iff.mp hsum0) α (Finset.mem_univ α)
  have hPM (α : C₂) (v : V) : ∃! e : E(Gstar), Gstar.Inc e.1 v ∧ φ₃ e = some α := by
    have hnot_free : ¬ IsFree Gstar φ₃ v α := fun hf ↦ by
      have hpos : 0 < partialMissingCount Gstar φ₃ α := by
        rw [partialMissingCount_def]
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf⟩⟩
      have := hmiss0 α; omega
    rw [isFree_iff] at hnot_free; push Not at hnot_free
    obtain ⟨e, hev, hce⟩ := hnot_free
    exact ⟨e, ⟨hev, hce⟩, fun e' ⟨he'v, hce'⟩ ↦
      (isProperExt_iff.mp hφ₃_prop).1 e' e v α he'v hev hce' hce⟩
  -- Prove |E(R_A)| = |E(R_B)| via handshaking on colored edges in E_A and E_B
  have hcol_AB_eq : ((internalEdges Gstar A).filter fun e ↦ (φ₃ e).isSome).card =
      ((internalEdges Gstar B).filter fun e ↦ (φ₃ e).isSome).card := by
    have hcard_C2 : (Finset.univ : Finset C₂).card = step2ColorCount m dstar := by
      rw [Finset.card_univ, Fintype.card_coe, hC₂_card]
    have hdeg_some (v : V) :
        (Finset.univ.filter fun e : E(Gstar) ↦ Gstar.Inc e.1 v ∧ (φ₃ e).isSome).card =
          step2ColorCount m dstar := by
      rw [← hcard_C2]
      refine Finset.card_bij (fun e he ↦ (φ₃ e).get (Finset.mem_filter.mp he).2.2)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ heq ↦ (isProperExt_iff.mp hφ₃_prop).1 e₁ e₂ v _
          (Finset.mem_filter.mp he₁).2.1 (Finset.mem_filter.mp he₂).2.1
          (Option.some_get (Finset.mem_filter.mp he₁).2.2).symm
          (heq ▸ (Option.some_get (Finset.mem_filter.mp he₂).2.2).symm))
        fun α _ ↦ by
          obtain ⟨e, ⟨hev, hce⟩, _⟩ := hPM α v
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hev, by simp [hce]⟩, by simp [hce]⟩
    obtain ⟨_, hAH_d, hBH_d, hpart_all⟩ := internal_and_cross_partition Gstar hdisj hunion
    have hside_sum {S T : Finset V} (hd : Disjoint S T) (hSc : S.card = m)
        (hpart_ST : internalEdges Gstar S ∪ internalEdges Gstar T ∪ crossEdges Gstar S T =
          Finset.univ)
        (hSH_d : Disjoint (internalEdges Gstar S) (crossEdges Gstar S T)) :
        2 * ((internalEdges Gstar S).filter fun e ↦ (φ₃ e).isSome).card +
          ((crossEdges Gstar S T).filter fun e ↦ (φ₃ e).isSome).card =
          m * step2ColorCount m dstar := by
      have h1 := sum_card_filter_inc_of_subset_internalEdges Gstar
        (Finset.filter_subset (fun e ↦ (φ₃ e).isSome) (internalEdges Gstar S))
      have h2 := sum_card_filter_inc_of_subset_crossEdges Gstar hd
        (Finset.filter_subset (fun e ↦ (φ₃ e).isSome) (crossEdges Gstar S T))
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      calc ∑ v ∈ S, ((((internalEdges Gstar S).filter fun e ↦ (φ₃ e).isSome).filter
              fun e ↦ Gstar.Inc e.1 v).card +
            (((crossEdges Gstar S T).filter fun e ↦ (φ₃ e).isSome).filter
              fun e ↦ Gstar.Inc e.1 v).card)
          = ∑ v ∈ S, step2ColorCount m dstar := Finset.sum_congr rfl fun v hvS ↦ by
              rw [← hdeg_some v, ← hpart_ST, Finset.filter_union, Finset.filter_union]
              have hempT : ((internalEdges Gstar T).filter fun e ↦
                  Gstar.Inc e.1 v ∧ (φ₃ e).isSome) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun e heT ⟨hev, _⟩ ↦ Finset.notMem_empty e
                  (filter_inc_internalEdges_other_eq_empty Gstar hd hvS ▸
                    Finset.mem_filter.mpr ⟨heT, hev⟩)
              rw [hempT, Finset.union_empty,
                Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hSH_d)]
              congr 2 <;>
                (ext e; simp only [Finset.mem_filter]
                 exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩)
        _ = m * step2ColorCount m dstar := by simp [hSc]
    have hA_eq := hside_sum hdisj hAcard hpart_all hAH_d
    have hpart_BA : internalEdges Gstar B ∪ internalEdges Gstar A ∪ crossEdges Gstar B A =
        Finset.univ := by
      rw [Finset.union_comm (internalEdges Gstar B), crossEdges_comm]; exact hpart_all
    have hB_eq := hside_sum hdisj.symm hBcard hpart_BA (by rw [crossEdges_comm]; exact hBH_d)
    rw [crossEdges_comm Gstar B A] at hB_eq; omega
  have hRA_eq_RB : (uncoloredInternal Gstar A φ₃).card = (uncoloredInternal Gstar B φ₃).card := by
    have hA := Finset.card_filter_add_card_filter_not (s := internalEdges Gstar A)
      (p := fun e ↦ (φ₃ e).isSome)
    have hB := Finset.card_filter_add_card_filter_not (s := internalEdges Gstar B)
      (p := fun e ↦ (φ₃ e).isSome)
    have hn (S : Finset V) : ((internalEdges Gstar S).filter fun e ↦ ¬ (φ₃ e).isSome) =
        uncoloredInternal Gstar S φ₃ := by ext e; simp
    rw [hn A] at hA; rw [hn B] at hB; omega
  have hRA_lt4 : ((uncoloredInternal Gstar A φ₃).card : ℝ) < 4 * (m : ℝ) ^ ((5 : ℝ) / 3) := by
    rw [hsum0, add_zero] at hRA₃_le
    have hleR : ((uncoloredInternal Gstar A φ₃).card : ℝ) ≤
        ((∑ α : C₂, partialMissingCount Gstar φ₂ α : ℕ) : ℝ) := by exact_mod_cast hRA₃_le
    have hm53 : 0 ≤ (m : ℝ) ^ ((5 : ℝ) / 3) := by positivity
    linarith
  refine ⟨φ₃, hφ₃_prop, hPM, hRA_eq_RB, hRA_lt4, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [← mRoot_pow_five m]; exact hrDeg₃ v
  · rw [← mRoot_pow_five m]
    rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ v) with hvA | hvB
    · exact card_colored_crossEdges_lt hε0 hm hdstar Gstar hdisj (fun u _ ↦ (hdegAB u).1)
        hC₂_card hφ₃_prop (fun u _ ↦ (hrDeg₃ u).1) hvA
    · rw [coloredCrossDeg_comm Gstar A B]
      exact card_colored_crossEdges_lt hε0 hm hdstar Gstar hdisj.symm (fun u _ ↦ (hdegAB u).2.2.1)
        hC₂_card hφ₃_prop (fun u _ ↦ (hrDeg₃ u).2) hvB

end Papers.arxiv_2412_05352
