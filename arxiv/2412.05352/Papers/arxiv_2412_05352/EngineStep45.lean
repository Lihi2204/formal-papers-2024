module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v2, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Papers.arxiv_2412_05352.EngineStep12

/-!
# Regular Precoloring Completion Engine: Steps 4 and 5

This module formalizes Steps 4 and 5 of Section 3 of Gao, Shan, and Wang (`arXiv:2412.05352v2`)
under standard Lean axioms:

- **Step 4 (`exists_step4_extend_new_colors`)**: selects `C₃ ⊆ P \ C₂` of size
  `ℓ = step4ColorCount m = ⌈m^{5/6}⌉ + 1`, colors `R_A` and `R_B` equitably with matched class sizes
  `s_α < 4 * m^{5/6} + 1` via Vizing's and McDiarmid's theorems, and iteratively extends all `ℓ`
  color classes in `C₃` into perfect matchings of `G*` using uncolored cross-edges.
- **Step 5 (`exists_step4_and_step5_completion`)**: colors the remaining
  `(d* - k - ℓ)`-regular bipartite simple graph of uncolored cross-edges with `P \ (C₂ ∪ C₃)` via
  König's theorem (`exists_isEdgeKColoring_of_isBipartite`).

## Main declarations

- `Papers.«arxiv-2412.05352».exists_step4_extend_new_colors`
- `Papers.«arxiv-2412.05352».exists_step4_and_step5_completion`

## Source correspondence

- `arxiv.tex`, Section 3, Steps 4–5 (lines 993–1038).
-/

public section

namespace Papers.arxiv_2412_05352

open Finset Set SimpleGraph
open scoped Graph

private lemma ncard_sep_mem_finset {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : Set.ncard {x : α | x ∈ s ∧ p x} = (s.filter p).card := by
  rw [← Set.ncard_coe_finset (s.filter p)]; congr 1; ext x; simp

/-! ### 1. Simple Graph Induced by a Multiplicity-One Edge Finset -/

section EdgeFinsetSimpleGraph

variable {V β : Type*}

private def edgeFinsetSimpleGraph (G : Graph V β) [G.Loopless] (F : Finset E(G)) :
    SimpleGraph V where
  Adj u v := ∃ e ∈ F, G.IsLink e.1 u v
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
  loopless := ⟨fun v ⟨e, _, h⟩ ↦ G.not_isLoopAt e.1 v h⟩

private noncomputable def linkSym2 (G : Graph V β) (e : E(G)) : Sym2 V :=
  let h := G.exists_isLink_of_mem_edgeSet e.2; s(h.choose, h.choose_spec.choose)

private lemma isLink_out_of_linkSym2 (G : Graph V β) (e : E(G)) :
    ∃ x y : V, linkSym2 G e = s(x, y) ∧ G.IsLink e.1 x y :=
  let h := G.exists_isLink_of_mem_edgeSet e.2
  ⟨h.choose, h.choose_spec.choose, rfl, h.choose_spec.choose_spec⟩

private lemma linkSym2_eq_mk_iff {G : Graph V β} {e : E(G)} {x y : V} :
    linkSym2 G e = s(x, y) ↔ G.IsLink e.1 x y := by
  obtain ⟨u, v, heq, huv⟩ := isLink_out_of_linkSym2 G e
  rw [heq, Sym2.eq_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ huv) (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ huv.symm),
    fun hxy ↦ ?_⟩
  rcases huv.inc_left.eq_or_eq_of_isLink hxy with rfl | rfl
  exacts [Or.inl ⟨rfl, huv.right_unique hxy⟩, Or.inr ⟨rfl, huv.right_unique hxy.symm⟩]

private lemma mem_linkSym2_iff {G : Graph V β} {e : E(G)} {v : V} :
    v ∈ linkSym2 G e ↔ G.Inc e.1 v := by
  obtain ⟨x, y, heq, hxy⟩ := isLink_out_of_linkSym2 G e
  rw [heq, Sym2.mem_iff]
  exact ⟨fun h ↦ h.elim (· ▸ hxy.inc_left) (· ▸ hxy.inc_right), fun hv ↦ hv.eq_or_eq_of_isLink hxy⟩

section LooplessFinset

variable {G : Graph V β} [G.Loopless] {F : Finset E(G)}

private lemma linkSym2_mem_edgeSet {e : E(G)} (he : e ∈ F) :
    linkSym2 G e ∈ (edgeFinsetSimpleGraph G F).edgeSet := by
  obtain ⟨x, y, heq, hxy⟩ := isLink_out_of_linkSym2 G e
  rw [heq, SimpleGraph.mem_edgeSet]; exact ⟨e, he, hxy⟩

private noncomputable def edgeFinsetEquiv
    (hSimple : ∀ e₁ ∈ F, ∀ e₂ ∈ F, ∀ x y : V, G.IsLink e₁.1 x y → G.IsLink e₂.1 x y → e₁ = e₂) :
    F ≃ (edgeFinsetSimpleGraph G F).edgeSet :=
  Equiv.ofBijective (fun e ↦ ⟨linkSym2 G e.1, linkSym2_mem_edgeSet e.2⟩)
    ⟨fun e₁ e₂ h ↦ by
      obtain ⟨x, y, heq, hxy₁⟩ := isLink_out_of_linkSym2 G e₁.1
      have hxy₂ := linkSym2_eq_mk_iff.mp ((congrArg Subtype.val h).symm.trans heq)
      exact Subtype.ext (hSimple e₁.1 e₁.2 e₂.1 e₂.2 x y hxy₁ hxy₂),
     fun ⟨p, hp⟩ ↦ by
      induction p using Sym2.ind with
      | _ x y =>
        obtain ⟨e, heF, hxy⟩ : ∃ e ∈ F, G.IsLink e.1 x y := hp
        exact ⟨⟨e, heF⟩, Subtype.ext (linkSym2_eq_mk_iff.mpr hxy)⟩⟩

private lemma edgeSet_ncard_edgeFinsetSimpleGraph
    (hSimple : ∀ e₁ ∈ F, ∀ e₂ ∈ F, ∀ x y : V, G.IsLink e₁.1 x y → G.IsLink e₂.1 x y → e₁ = e₂) :
    (edgeFinsetSimpleGraph G F).edgeSet.ncard = F.card := by
  classical
  let eqv := edgeFinsetEquiv hSimple
  let _ : Fintype (edgeFinsetSimpleGraph G F).edgeSet := Fintype.ofEquiv F eqv
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_congr eqv.symm,
    Fintype.card_coe]

private lemma degree_edgeFinsetSimpleGraph [Fintype V]
    (hSimple : ∀ e₁ ∈ F, ∀ e₂ ∈ F, ∀ x y : V, G.IsLink e₁.1 x y → G.IsLink e₂.1 x y → e₁ = e₂)
    [DecidableRel (edgeFinsetSimpleGraph G F).Adj] (v : V) :
    (edgeFinsetSimpleGraph G F).degree v = Set.ncard {e : E(G) | e ∈ F ∧ G.Inc e.1 v} := by
  classical
  rw [ncard_sep_mem_finset, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u hu ↦ ((SimpleGraph.mem_neighborFinset _ v u).mp hu).choose)
    (fun u hu ↦ Finset.mem_filter.mpr
      ⟨((SimpleGraph.mem_neighborFinset _ v u).mp hu).choose_spec.1,
        ((SimpleGraph.mem_neighborFinset _ v u).mp hu).choose_spec.2.inc_left⟩)
    (fun u₁ hu₁ u₂ hu₂ heq ↦
      (heq ▸ ((SimpleGraph.mem_neighborFinset _ v u₁).mp hu₁).choose_spec.2).right_unique
        ((SimpleGraph.mem_neighborFinset _ v u₂).mp hu₂).choose_spec.2)
    fun e he ↦ by
      obtain ⟨heF, u, hvu⟩ := Finset.mem_filter.mp he
      have hu := (SimpleGraph.mem_neighborFinset (edgeFinsetSimpleGraph G F) v u).mpr ⟨e, heF, hvu⟩
      have hch := ((SimpleGraph.mem_neighborFinset _ v u).mp hu).choose_spec
      exact ⟨u, hu, hSimple _ hch.1 e heF v u hch.2 hvu⟩

private lemma exists_pullback_edgeKColoring
    (hSimple : ∀ e₁ ∈ F, ∀ e₂ ∈ F, ∀ x y : V, G.IsLink e₁.1 x y → G.IsLink e₂.1 x y → e₁ = e₂)
    {k : ℕ} {ψ : (edgeFinsetSimpleGraph G F).EdgeLabeling ℕ}
    (hψ : (edgeFinsetSimpleGraph G F).IsEdgeKColoring k ψ) {C : Finset ℕ} (eC : Fin k ≃ C) :
    ∃ col : F → C,
      (∀ e₁ e₂ : F, ∀ v : V, e₁ ≠ e₂ → G.Inc e₁.1.1 v → G.Inc e₂.1.1 v → col e₁ ≠ col e₂) ∧
      ∀ j : Fin k, Set.ncard {e : E(G) | ∃ h : e ∈ F, col ⟨e, h⟩ = eC j} =
        (ψ ⁻¹' {j.1 + 1}).ncard := by
  classical
  let col : F → C := fun e ↦ eC ⟨ψ (edgeFinsetEquiv hSimple e) - 1, by
    have := hψ.one_le (edgeFinsetEquiv hSimple e); have := hψ.le (edgeFinsetEquiv hSimple e); omega⟩
  refine ⟨col, fun e₁ e₂ v hne hinc₁ hinc₂ hcol ↦ ?_, fun j ↦ ?_⟩
  · have hadj : (edgeFinsetSimpleGraph G F).lineGraph.Adj
        (edgeFinsetEquiv hSimple e₁) (edgeFinsetEquiv hSimple e₂) :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hne ((edgeFinsetEquiv hSimple).injective h),
        v, mem_linkSym2_iff.mpr hinc₁, mem_linkSym2_iff.mpr hinc₂⟩
    have hj := congrArg Fin.val (eC.injective hcol)
    have := hψ.one_le (edgeFinsetEquiv hSimple e₁); have := hψ.one_le (edgeFinsetEquiv hSimple e₂)
    exact hψ.isProperEdgeColoring hadj (by dsimp [col] at hj; omega)
  · refine Set.ncard_congr (fun e (he : ∃ h : e ∈ F, col ⟨e, h⟩ = eC j) ↦
        edgeFinsetEquiv hSimple ⟨e, he.choose⟩)
      (fun e ⟨heF, hce⟩ ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val ((edgeFinsetEquiv hSimple).injective h)) fun p hp ↦ ?_
    · have hj := congrArg Fin.val (eC.injective hce)
      have := hψ.one_le (edgeFinsetEquiv hSimple ⟨e, heF⟩)
      change ψ (edgeFinsetEquiv hSimple ⟨e, heF⟩) = j.1 + 1; dsimp [col] at hj; omega
    · let e : F := (edgeFinsetEquiv hSimple).symm p
      have hp_eq : edgeFinsetEquiv hSimple e = p := (edgeFinsetEquiv hSimple).apply_symm_apply p
      have hψp : ψ p = j.1 + 1 := hp
      refine ⟨e.1, ⟨e.2, congrArg eC (Fin.ext ?_)⟩, hp_eq⟩
      change ψ (edgeFinsetEquiv hSimple e) - 1 = j.1; rw [hp_eq, hψp]; omega

end LooplessFinset
end EdgeFinsetSimpleGraph

/-! ### 2. Threshold Arithmetic for Step 4 -/

private lemma equitable_class_lt_four_m56_add_one {ε : ℝ} {m a : ℕ} (hm : engineThreshold ε ≤ m)
    (ha : (a : ℝ) < 4 * (m : ℝ) ^ ((5 : ℝ) / 3)) {s : ℕ}
    (hs : s = a / step4ColorCount m ∨ s = (a + step4ColorCount m - 1) / step4ColorCount m) :
    (s : ℝ) < 4 * (m : ℝ) ^ ((5 : ℝ) / 6) + 1 := by
  have hm5 := mRoot_pow_five m; have hm10 := mRoot_pow_ten m
  have hr5_pos : 0 < (mRoot m) ^ 5 := by
    have := one_thousand_le_mRoot hm; have := mRoot_nonneg m; positivity
  let ℓ : ℕ := step4ColorCount m
  have hℓ_pos : 1 ≤ ℓ := by rw [show ℓ = step4ColorCount m from rfl, step4ColorCount_def]; omega
  have hℓ_gt : (mRoot m) ^ 5 < (ℓ : ℝ) := by
    rw [show ℓ = step4ColorCount m from rfl, step4ColorCount_def, hm5, Nat.cast_add, Nat.cast_one]
    have := Nat.le_ceil ((m : ℝ) ^ ((5 : ℝ) / 6)); linarith
  have hs_le : s ≤ (a + ℓ - 1) / ℓ :=
    hs.elim (fun h ↦ h ▸ Nat.div_le_div_right (by omega)) le_of_eq
  by_cases hs0 : s = 0
  · rw [hs0, Nat.cast_zero, ← hm5]; linarith
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hmulR : (s : ℝ) * (ℓ : ℝ) ≤ (a : ℝ) + (ℓ : ℝ) - 1 := by
      have hcast : ((s * ℓ : ℕ) : ℝ) ≤ ((a + ℓ - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right ℓ hs_le).trans (Nat.div_mul_le_self _ _)
      rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a + ℓ), Nat.cast_add, Nat.cast_one] at hcast
    have hs1_nn : 0 ≤ (s : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hs1)
    have hprod_lt : ((s : ℝ) - 1) * (mRoot m) ^ 5 < (4 * (mRoot m) ^ 5) * (mRoot m) ^ 5 := by
      have h1 := mul_le_mul_of_nonneg_left hℓ_gt.le hs1_nn
      have h2 : (a : ℝ) < 4 * (mRoot m) ^ 10 := hm10.symm ▸ ha
      have h3 : (4 * (mRoot m) ^ 5) * (mRoot m) ^ 5 = 4 * (mRoot m) ^ 10 := by ring
      linarith
    have hlt5 := lt_of_mul_lt_mul_right hprod_lt hr5_pos.le
    rw [← hm5]; linarith

private lemma step4_half_degree_bound {ε : ℝ} (hε0 : 0 < ε)
    {m dstar degCross c₃ newCol bγCard degH : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    (hcross : ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (degCross : ℝ))
    (hc₃ : (c₃ : ℝ) < 2 * (m : ℝ) ^ ((5 : ℝ) / 6)) (hnew : newCol ≤ step4ColorCount m)
    (hbγ : (bγCard : ℝ) < 2 * (4 * (m : ℝ) ^ ((5 : ℝ) / 6) + 1))
    (hcov : degCross ≤ degH + c₃ + newCol + bγCard) : m ≤ 2 * degH := by
  have hr : 1000 ≤ mRoot m := one_thousand_le_mRoot hm
  have hεr : 1000 ≤ ε * mRoot m := one_thousand_le_mul_mRoot hε0 hm
  have hm4 := mRoot_pow_four m; have hm5 := mRoot_pow_five m; have hm6 := mRoot_pow_six m
  have hℓ_ub : (step4ColorCount m : ℝ) < (mRoot m) ^ 5 + 2 := by
    rw [step4ColorCount_def, hm5, Nat.cast_add, Nat.cast_one]
    have := Nat.ceil_lt_add_one (show 0 ≤ (m : ℝ) ^ ((5 : ℝ) / 6) by positivity); linarith
  have hnewR : (newCol : ℝ) < (mRoot m) ^ 5 + 2 :=
    (show (newCol : ℝ) ≤ (step4ColorCount m : ℝ) by exact_mod_cast hnew).trans_lt hℓ_ub
  have hc₃R : (c₃ : ℝ) < 2 * (mRoot m) ^ 5 := hm5.symm ▸ hc₃
  have hbγR : (bγCard : ℝ) < 8 * (mRoot m) ^ 5 + 2 := by rw [← hm5] at hbγ; linarith
  have hcovR : (degCross : ℝ) ≤ (degH : ℝ) + (c₃ : ℝ) + (newCol : ℝ) + (bγCard : ℝ) := by
    exact_mod_cast hcov
  have hd_lb : (mRoot m) ^ 6 + ε * (mRoot m) ^ 6 ≤ (dstar : ℝ) := by
    have := hm6 ▸ hdstar; linarith
  have hcrossR : ((dstar : ℝ) - (mRoot m) ^ 4) / 2 ≤ (degCross : ℝ) := hm4.symm ▸ hcross
  have hr5_ge_r4 : 1000 * (mRoot m) ^ 4 ≤ (mRoot m) ^ 5 := by
    rw [show (mRoot m) ^ 5 = mRoot m * (mRoot m) ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right hr (by have := mRoot_nonneg m; positivity)
  have hεr6_ge : 1000 * (mRoot m) ^ 5 ≤ ε * (mRoot m) ^ 6 := by
    rw [show ε * (mRoot m) ^ 6 = (ε * mRoot m) * (mRoot m) ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right hεr (by have := mRoot_nonneg m; positivity)
  have hr5_ge_1000 : 1000 ≤ (mRoot m) ^ 5 := (by norm_num : (1000 : ℝ) ≤ 1000 ^ 5).trans
    (pow_le_pow_left₀ (by have := mRoot_nonneg m; positivity) hr 5)
  exact_mod_cast (show (m : ℝ) < 2 * (degH : ℝ) by rw [← hm6]; linarith).le

/-! ### 3. Step 4 Single-Color Extension Helpers -/

section Step4Helpers

variable {ε : ℝ} {m dstar : ℕ} {V β : Type*}

private lemma saturated_side_card_eq_two_mul {κ : Type*} (Gstar : Graph V β) [Gstar.Loopless]
    [Fintype E(Gstar)] [DecidableEq E(Gstar)] {E_Q : Finset E(Gstar)} {c₀ : E_Q → κ}
    {φ : E(Gstar) → Option κ} (hφ : IsProperExt Gstar E_Q c₀ φ) {S T : Finset V}
    (hdisj : Disjoint S T) {R_S R_T : Finset E(Gstar)} (hRS_sub : R_S ⊆ internalEdges Gstar S)
    (hRT_sub : R_T ⊆ internalEdges Gstar T) (γ : κ)
    (hγ_supp : ∀ e : E(Gstar), φ e = some γ → e ∈ R_S ∪ R_T) :
    Set.ncard {v : V | v ∈ S ∧ ¬ IsFree Gstar φ v γ} =
      2 * Set.ncard {e : E(Gstar) | e ∈ R_S ∧ φ e = some γ} := by
  classical
  rw [ncard_sep_mem_finset, ncard_sep_mem_finset]
  let M_S : Finset E(Gstar) := R_S.filter fun e ↦ φ e = some γ
  have hMS_sub : M_S ⊆ internalEdges Gstar S := (Finset.filter_subset _ R_S).trans hRS_sub
  rw [← sum_card_filter_inc_of_subset_internalEdges Gstar hMS_sub, Finset.card_filter]
  refine Finset.sum_congr rfl fun v hvS ↦ ?_
  by_cases hfree : IsFree Gstar φ v γ
  · simp only [hfree, not_true_eq_false, ↓reduceIte]; symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun e heM hinc ↦ isFree_iff.mp hfree e hinc (Finset.mem_filter.mp heM).2
  · simp only [hfree, not_false_eq_true, ↓reduceIte]
    rw [isFree_iff] at hfree; push Not at hfree; obtain ⟨e₀, he₀_inc, he₀_col⟩ := hfree
    have he₀_MS : e₀ ∈ M_S := (Finset.mem_union.mp (hγ_supp e₀ he₀_col)).elim
      (fun heS ↦ Finset.mem_filter.mpr ⟨heS, he₀_col⟩) fun heT ↦ False.elim <| Finset.notMem_empty
        e₀ (filter_inc_internalEdges_other_eq_empty Gstar hdisj hvS ▸
          Finset.mem_filter.mpr ⟨hRT_sub heT, he₀_inc⟩)
    have heq : (M_S.filter fun e ↦ Gstar.Inc e.1 v) = {e₀} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨heM, hinc⟩ ↦ (isProperExt_iff.mp hφ).1 e e₀ v γ hinc he₀_inc
        (Finset.mem_filter.mp heM).2 he₀_col, fun h ↦ h ▸ ⟨he₀_MS, he₀_inc⟩⟩
    rw [heq, Finset.card_singleton]

private lemma degree_residual_cross_ge (hε0 : 0 < ε) (hm : engineThreshold ε ≤ m)
    (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ)) [DecidableEq V]
    (Gstar : Graph V β) [Fintype E(Gstar)]
    {S T S' T' T_γ : Finset V} (hdisj : Disjoint S T) (hS'_sub : S' ⊆ S)
    (hT_part : T = T' ∪ T_γ) (hTγ_lt : (T_γ.card : ℝ) < 2 * (4 * (m : ℝ) ^ ((5 : ℝ) / 6) + 1))
    (E_Q : Finset E(Gstar))
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    {C₂ C₃ : Finset ℕ} (hC₃_card : C₃.card = step4ColorCount m) (c₀₂₃ : E_Q → ↥(C₂ ∪ C₃))
    (φ₃ : E(Gstar) → Option C₂) (φ : E(Gstar) → Option ↥(C₂ ∪ C₃))
    (hφ_prop : IsProperExt Gstar E_Q c₀₂₃ φ)
    (hnew_C₃ : ∀ e ∈ crossEdges Gstar S T, φ₃ e = none → ∀ γ : ↥(C₂ ∪ C₃),
      φ e = some γ → γ.1 ∈ C₃)
    {v : V} (hvS' : v ∈ S')
    (hcross_lb : ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v T : ℝ))
    (hcolCross_v : (Set.ncard {e : E(Gstar) |
      e ∈ crossEdges Gstar S T ∧ Gstar.Inc e.1 v ∧ (φ₃ e).isSome} : ℝ) <
        2 * (m : ℝ) ^ ((5 : ℝ) / 6)) :
    m ≤ 2 * Set.ncard {e : E(Gstar) |
      e ∈ crossEdges Gstar S' T' ∧ φ e = none ∧ Gstar.Inc e.1 v} := by
  classical
  have hvS : v ∈ S := hS'_sub hvS'
  have hnone_notQ {e : E(Gstar)} (hnone : φ e = none) : e ∉ E_Q := fun heQ ↦ by
    have hsome := (isProperExt_iff.mp hφ_prop).2 ⟨e, heQ⟩; rw [hnone] at hsome; simp at hsome
  let allC := (crossEdges Gstar S T).filter fun e ↦ Gstar.Inc e.1 v
  let goodE := (crossEdges Gstar S' T').filter fun e ↦ φ e = none ∧ Gstar.Inc e.1 v
  let col₃E := (crossEdges Gstar S T).filter fun e ↦ Gstar.Inc e.1 v ∧ (φ₃ e).isSome
  let newE := allC.filter fun e ↦ φ₃ e = none ∧ (φ e).isSome
  let toTγE := allC.filter fun e ↦ φ e = none ∧ ∃ w ∈ T_γ, Gstar.IsLink e.1 v w
  rw [ncard_sep_mem_finset]
  have hnew_le : newE.card ≤ step4ColorCount m := by
    let f : E(Gstar) → ℕ := fun e ↦ if h : (φ e).isSome then ((φ e).get h).1 else 0
    have hinj : Set.InjOn f newE := fun e₁ he₁ e₂ he₂ heq ↦ by
      obtain ⟨ha₁, _, hs₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
      obtain ⟨ha₂, _, hs₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
      simp only [f, hs₁, hs₂, ↓reduceDIte] at heq
      exact (isProperExt_iff.mp hφ_prop).1 e₁ e₂ v ((φ e₁).get hs₁)
        (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
        (Option.some_get hs₁).symm (Subtype.ext heq ▸ (Option.some_get hs₂).symm)
    have hsub : newE.image f ⊆ C₃ := fun c hc ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨ha, hn₃, hs⟩ := Finset.mem_filter.mp he; simp only [f, hs, ↓reduceDIte]
      exact hnew_C₃ e (Finset.mem_filter.mp ha).1 hn₃ ((φ e).get hs) (Option.some_get hs).symm
    rw [← hC₃_card, ← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  have htoTγ_le : toTγE.card ≤ T_γ.card := by
    let g : E(Gstar) → V := fun e ↦ if h : ∃ w ∈ T_γ, Gstar.IsLink e.1 v w then h.choose else v
    have hinj : Set.InjOn g toTγE := fun e₁ he₁ e₂ he₂ heq ↦ by
      obtain ⟨_, hn₁, hx₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
      obtain ⟨_, hn₂, hx₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
      simp only [g, hx₁, hx₂, ↓reduceDIte] at heq
      exact hSimpleOut e₁ e₂ (hnone_notQ hn₁) (hnone_notQ hn₂) v hx₁.choose hx₁.choose_spec.2
        (heq ▸ hx₂.choose_spec.2)
    have hsub : toTγE.image g ⊆ T_γ := fun w hw ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨_, _, hx⟩ := Finset.mem_filter.mp he; simp only [g, hx, ↓reduceDIte]
      exact hx.choose_spec.1
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  have hcov_set : allC ⊆ goodE ∪ col₃E ∪ newE ∪ toTγE := fun e he ↦ by
    obtain ⟨heST, hinc⟩ := Finset.mem_filter.mp he
    obtain ⟨a, _, b, hbT, hab⟩ := mem_crossEdges.mp heST
    have hvb : Gstar.IsLink e.1 v b := (hinc.eq_or_eq_of_isLink hab).elim (· ▸ hab)
      fun h ↦ False.elim (Finset.disjoint_left.mp hdisj hvS (h ▸ hbT))
    by_cases h₃ : (φ₃ e).isSome
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨heST, hinc, h₃⟩)))
    · have hn₃ : φ₃ e = none := Option.not_isSome_iff_eq_none.mp h₃
      by_cases hφs : (φ e).isSome
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨he, hn₃, hφs⟩))
      · have hnφ : φ e = none := Option.not_isSome_iff_eq_none.mp hφs
        rcases Finset.mem_union.mp (hT_part ▸ hbT) with hbT' | hbTγ
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨mem_crossEdges.mpr ⟨v, hvS', b, hbT', hvb⟩, hnφ, hinc⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hnφ, b, hbTγ, hvb⟩)
  have hallC : allC.card = crossDegreeCount Gstar v T :=
    card_filter_inc_crossEdges_eq_crossDegreeCount Gstar hdisj hvS
  have hcov : crossDegreeCount Gstar v T ≤ goodE.card + col₃E.card + newE.card + T_γ.card := by
    have := Finset.card_le_card hcov_set
    have := Finset.card_union_le (goodE ∪ col₃E ∪ newE) toTγE
    have := Finset.card_union_le (goodE ∪ col₃E) newE
    have := Finset.card_union_le goodE col₃E; omega
  rw [ncard_sep_mem_finset] at hcolCross_v
  exact step4_half_degree_bound hε0 hm hdstar hcross_lb hcolCross_v hnew_le hTγ_lt hcov

private lemma extend_single_c3_color [Fintype V] [DecidableEq V]
    (Gstar : Graph V β) [Gstar.Loopless] [Fintype E(Gstar)] [DecidableEq E(Gstar)]
    (hε0 : 0 < ε) (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    {A B : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hAcard : A.card = m) (hBcard : B.card = m)
    (hdegAB : ∀ v : V,
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v A : ℝ) ∧
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v B : ℝ))
    (E_Q : Finset E(Gstar))
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    {C₂ C₃ : Finset ℕ} (hC₃_card : C₃.card = step4ColorCount m) (c₀₂₃ : E_Q → ↥(C₂ ∪ C₃))
    (φ₃ : E(Gstar) → Option C₂)
    (hcolCross : ∀ v : V, (Set.ncard {e : E(Gstar) |
      e ∈ crossEdges Gstar A B ∧ Gstar.Inc e.1 v ∧ (φ₃ e).isSome} : ℝ) <
        2 * (m : ℝ) ^ ((5 : ℝ) / 6))
    {R_A R_B : Finset E(Gstar)} (hRA_sub : R_A ⊆ internalEdges Gstar A)
    (hRB_sub : R_B ⊆ internalEdges Gstar B) (φ : E(Gstar) → Option ↥(C₂ ∪ C₃))
    (hφ_prop : IsProperExt Gstar E_Q c₀₂₃ φ)
    (hnew_C₃ : ∀ e ∈ crossEdges Gstar A B, φ₃ e = none → ∀ δ : ↥(C₂ ∪ C₃),
      φ e = some δ → δ.1 ∈ C₃)
    (γ : ↥(C₂ ∪ C₃)) (hγ_supp : ∀ e : E(Gstar), φ e = some γ → e ∈ R_A ∪ R_B)
    {s : ℕ} (hsA : Set.ncard {e : E(Gstar) | e ∈ R_A ∧ φ e = some γ} = s)
    (hsB : Set.ncard {e : E(Gstar) | e ∈ R_B ∧ φ e = some γ} = s)
    (hs_lt : (s : ℝ) < 4 * (m : ℝ) ^ ((5 : ℝ) / 6) + 1) :
    ∃ φ' : E(Gstar) → Option ↥(C₂ ∪ C₃),
      IsProperExt Gstar E_Q c₀₂₃ φ' ∧ (∀ e : E(Gstar), φ e ≠ none → φ' e = φ e) ∧
      (∀ e : E(Gstar), φ e = none → φ' e = none ∨ (e ∈ crossEdges Gstar A B ∧ φ' e = some γ)) ∧
      (∀ v : V, ∃! e : E(Gstar), Gstar.Inc e.1 v ∧ φ' e = some γ) := by
  classical
  let A_γ : Finset V := A.filter fun v ↦ ¬ IsFree Gstar φ v γ
  let B_γ : Finset V := B.filter fun v ↦ ¬ IsFree Gstar φ v γ
  let A' : Finset V := A \ A_γ; let B' : Finset V := B \ B_γ
  have hAγ_card : A_γ.card = 2 * s := by
    rw [← ncard_sep_mem_finset,
      saturated_side_card_eq_two_mul Gstar hφ_prop hdisj hRA_sub hRB_sub γ hγ_supp, hsA]
  have hBγ_card : B_γ.card = 2 * s := by
    rw [← ncard_sep_mem_finset, saturated_side_card_eq_two_mul Gstar hφ_prop hdisj.symm hRB_sub
      hRA_sub γ (fun e he ↦ Finset.union_comm R_A R_B ▸ hγ_supp e he), hsB]
  have hA'_card : A'.card = m - 2 * s := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ A), hAcard, hAγ_card]
  have hB'_card : B'.card = m - 2 * s := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ B), hBcard, hBγ_card]
  have hdisj' : Disjoint A' B' := hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  let W : Finset V := A' ∪ B'
  let F_γ : Finset E(Gstar) := (crossEdges Gstar A' B').filter fun e ↦ φ e = none
  have hnone_notQ {e : E(Gstar)} (hnone : φ e = none) : e ∉ E_Q := fun heQ ↦ by
    have hsome := (isProperExt_iff.mp hφ_prop).2 ⟨e, heQ⟩; rw [hnone] at hsome; simp at hsome
  have hSimpleF : ∀ e₁ ∈ F_γ, ∀ e₂ ∈ F_γ, ∀ x y : V,
      Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂ :=
    fun e₁ he₁ e₂ he₂ ↦ hSimpleOut e₁ e₂ (hnone_notQ (Finset.mem_filter.mp he₁).2)
      (hnone_notQ (Finset.mem_filter.mp he₂).2)
  let H_γ : SimpleGraph ↥W := (edgeFinsetSimpleGraph Gstar F_γ).comap Subtype.val
  let X : Set ↥W := {u : ↥W | u.1 ∈ A'}; let Y : Set ↥W := {u : ↥W | u.1 ∈ B'}
  have hbip : H_γ.IsBipartiteWith X Y := by
    refine ⟨Set.disjoint_left.mpr fun u huX huY ↦ Finset.disjoint_left.mp hdisj' huX huY,
      fun {u w} ⟨e, heF, huw⟩ ↦ ?_⟩
    obtain ⟨a, haA', b, hbB', hab⟩ := mem_crossEdges.mp (Finset.mem_filter.mp heF).1
    rcases huw.inc_left.eq_or_eq_of_isLink hab with hua | hub
    · refine Or.inl ?_; change u.1 ∈ A' ∧ w.1 ∈ B'
      exact ⟨hua ▸ haA', (hua ▸ huw).right_unique hab ▸ hbB'⟩
    · refine Or.inr ?_; change u.1 ∈ B' ∧ w.1 ∈ A'
      exact ⟨hub ▸ hbB', (hub ▸ huw).right_unique hab.symm ▸ haA'⟩
  have hcov : X ∪ Y = Set.univ := by ext u; simpa [X, Y] using Finset.mem_union.mp u.2
  have hsub_ncard {S : Finset V} (hSW : S ⊆ W) : {u : ↥W | u.1 ∈ S}.ncard = S.card := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_congr (fun u _ ↦ u.1) (fun _ hu ↦ hu) (fun _ _ _ _ h ↦ Subtype.ext h)
      fun z hz ↦ ⟨⟨z, hSW hz⟩, hz, rfl⟩
  have hX_ncard : X.ncard = A'.card := hsub_ncard Finset.subset_union_left
  have hXY_card : X.ncard = Y.ncard := by
    rw [hX_ncard, hsub_ncard Finset.subset_union_right, hA'_card, hB'_card]
  have hdegW (u : ↥W) : H_γ.degree u = Set.ncard {e : E(Gstar) | e ∈ F_γ ∧ Gstar.Inc e.1 u.1} := by
    rw [← degree_edgeFinsetSimpleGraph hSimpleF u.1, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ (SimpleGraph.mem_neighborFinset _ u.1 w.1).mpr
        ((SimpleGraph.mem_neighborFinset H_γ u w).mp hw))
      (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦ ?_
    obtain ⟨e, heF, huz⟩ := (SimpleGraph.mem_neighborFinset _ u.1 z).mp hz
    obtain ⟨a, haA', b, hbB', hab⟩ := mem_crossEdges.mp (Finset.mem_filter.mp heF).1
    have hzW : z ∈ W := (huz.inc_right.eq_or_eq_of_isLink hab).elim
      (· ▸ Finset.mem_union_left _ haA') (· ▸ Finset.mem_union_right _ hbB')
    exact ⟨⟨z, hzW⟩, (SimpleGraph.mem_neighborFinset H_γ u _).mpr ⟨e, heF, huz⟩, rfl⟩
  have hdegX : ∀ u ∈ X, X.ncard ≤ 2 * H_γ.degree u := fun u huX ↦ by
    rw [hX_ncard, hdegW u, show {e : E(Gstar) | e ∈ F_γ ∧ Gstar.Inc e.1 u.1} =
      {e : E(Gstar) | e ∈ crossEdges Gstar A' B' ∧ φ e = none ∧ Gstar.Inc e.1 u.1} by
        ext e; simp [F_γ, and_assoc]]
    exact (show A'.card ≤ m by rw [hA'_card]; omega).trans <|
      degree_residual_cross_ge hε0 hm hdstar Gstar hdisj Finset.sdiff_subset
        (Finset.sdiff_union_of_subset (Finset.filter_subset _ B)).symm
        (by rw [hBγ_card]; push_cast; linarith) E_Q hSimpleOut hC₃_card c₀₂₃ φ₃ φ hφ_prop hnew_C₃
        huX (hdegAB u.1).2 (hcolCross u.1)
  have hdegY : ∀ w ∈ Y, X.ncard ≤ 2 * H_γ.degree w := fun w hwY ↦ by
    rw [hX_ncard, hdegW w, show {e : E(Gstar) | e ∈ F_γ ∧ Gstar.Inc e.1 w.1} =
      {e : E(Gstar) | e ∈ crossEdges Gstar B' A' ∧ φ e = none ∧ Gstar.Inc e.1 w.1} by
        ext e; simp [F_γ, crossEdges_comm Gstar A' B', and_assoc]]
    exact (show A'.card ≤ m by rw [hA'_card]; omega).trans <|
      degree_residual_cross_ge hε0 hm hdstar Gstar hdisj.symm Finset.sdiff_subset
        (Finset.sdiff_union_of_subset (Finset.filter_subset _ A)).symm
        (by rw [hAγ_card]; push_cast; linarith) E_Q hSimpleOut hC₃_card c₀₂₃ φ₃ φ hφ_prop
        (fun e he ↦ hnew_C₃ e (crossEdges_comm Gstar B A ▸ he)) hwY (hdegAB w.1).1
        (by simpa only [crossEdges_comm Gstar B A] using hcolCross w.1)
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_two_mul_degree_ge hbip hcov hXY_card hdegX hdegY
  have hM_uniq := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let M_edges : Finset E(Gstar) := F_γ.filter fun e ↦
    ∃ u w : ↥W, M.Adj u w ∧ Gstar.IsLink e.1 u.1 w.1
  let φ' : E(Gstar) → Option ↥(C₂ ∪ C₃) := fun e ↦ if e ∈ M_edges then some γ else φ e
  have hM_sub_cross : M_edges ⊆ crossEdges Gstar A B := fun e he ↦ by
    obtain ⟨a, haA', b, hbB', hab⟩ :=
      mem_crossEdges.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    exact mem_crossEdges.mpr ⟨a, Finset.sdiff_subset haA', b, Finset.sdiff_subset hbB', hab⟩
  have hkeep {e : E(Gstar)} (hne : φ e ≠ none) : φ' e = φ e := by
    have : e ∉ M_edges := fun hm ↦ hne (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    simp [φ', this]
  have hγ_uniq : ∀ v : V, ∃! e : E(Gstar), Gstar.Inc e.1 v ∧ φ' e = some γ := fun v ↦ by
    by_cases hvW : v ∈ W
    · have hv_free : IsFree Gstar φ v γ := (Finset.mem_union.mp hvW).elim
        (fun hvA' ↦ Classical.not_not.mp fun hn ↦ (Finset.mem_sdiff.mp hvA').2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvA').1, hn⟩))
        fun hvB' ↦ Classical.not_not.mp fun hn ↦ (Finset.mem_sdiff.mp hvB').2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvB').1, hn⟩)
      let vW : ↥W := ⟨v, hvW⟩; obtain ⟨wW, hvwM, hw_uniq⟩ := hM_uniq vW
      obtain ⟨e₀, he₀F, he₀_link⟩ := M.adj_sub hvwM
      have he₀M : e₀ ∈ M_edges := Finset.mem_filter.mpr ⟨he₀F, vW, wW, hvwM, he₀_link⟩
      refine ⟨e₀, ⟨he₀_link.inc_left, by simp [φ', he₀M]⟩, fun e₁ ⟨he₁_inc, he₁_col⟩ ↦ ?_⟩
      by_cases he₁M : e₁ ∈ M_edges
      · obtain ⟨he₁F, u₁, u₂, huM, hu_link⟩ := Finset.mem_filter.mp he₁M
        have he₁_link : Gstar.IsLink e₁.1 v wW.1 :=
          (he₁_inc.eq_or_eq_of_isLink hu_link).elim
            (fun h₁ ↦ h₁ ▸ hw_uniq u₂ ((Subtype.ext h₁.symm : u₁ = vW) ▸ huM) ▸ hu_link)
            fun h₂ ↦ h₂ ▸ hw_uniq u₁ ((Subtype.ext h₂.symm : u₂ = vW) ▸ M.adj_symm huM) ▸
              hu_link.symm
        exact hSimpleF e₁ he₁F e₀ he₀F v wW.1 he₁_link he₀_link
      · simp only [φ', he₁M, ↓reduceIte] at he₁_col
        exact False.elim (isFree_iff.mp hv_free e₁ he₁_inc he₁_col)
    · have hv_not_free : ¬ IsFree Gstar φ v γ := fun hf ↦
        (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).elim
          (fun hvA ↦ hvW (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨hvA, fun hm ↦ (Finset.mem_filter.mp hm).2 hf⟩)))
          fun hvB ↦ hvW (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨hvB, fun hm ↦ (Finset.mem_filter.mp hm).2 hf⟩))
      have hnoM : ∀ e ∈ M_edges, ¬ Gstar.Inc e.1 v := fun e he hinc ↦ by
        obtain ⟨a, haA', b, hbB', hab⟩ :=
          mem_crossEdges.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
        rcases hinc.eq_or_eq_of_isLink hab with rfl | rfl
        exacts [hvW (Finset.mem_union_left _ haA'), hvW (Finset.mem_union_right _ hbB')]
      rw [isFree_iff] at hv_not_free; push Not at hv_not_free
      obtain ⟨e₀, he₀_inc, he₀_col⟩ := hv_not_free
      have he₀_notM : e₀ ∉ M_edges := fun hm ↦ hnoM e₀ hm he₀_inc
      refine ⟨e₀, ⟨he₀_inc, by simp [φ', he₀_notM, he₀_col]⟩, fun e₁ ⟨he₁_inc, he₁_col⟩ ↦ ?_⟩
      have he₁_notM : e₁ ∉ M_edges := fun hm ↦ hnoM e₁ hm he₁_inc
      simp only [φ', he₁_notM, ↓reduceIte] at he₁_col
      exact (isProperExt_iff.mp hφ_prop).1 e₁ e₀ v γ he₁_inc he₀_inc he₁_col he₀_col
  have hφ'_prop : IsProperExt Gstar E_Q c₀₂₃ φ' := by
    refine isProperExt_iff.mpr ⟨fun e₁ e₂ v δ hinc₁ hinc₂ hc₁ hc₂ ↦ ?_, fun e ↦ ?_⟩
    · by_cases hδ : δ = γ
      · subst hδ; obtain ⟨_, _, huniq⟩ := hγ_uniq v
        exact (huniq e₁ ⟨hinc₁, hc₁⟩).trans (huniq e₂ ⟨hinc₂, hc₂⟩).symm
      · have hn₁ : e₁ ∉ M_edges := fun hm ↦ by simp [φ', hm] at hc₁; exact hδ hc₁.symm
        have hn₂ : e₂ ∉ M_edges := fun hm ↦ by simp [φ', hm] at hc₂; exact hδ hc₂.symm
        simp only [φ', hn₁, hn₂, ↓reduceIte] at hc₁ hc₂
        exact (isProperExt_iff.mp hφ_prop).1 e₁ e₂ v δ hinc₁ hinc₂ hc₁ hc₂
    · have hsome : φ e.1 ≠ none := by rw [(isProperExt_iff.mp hφ_prop).2 e]; simp
      rw [hkeep hsome, (isProperExt_iff.mp hφ_prop).2 e]
  refine ⟨φ', hφ'_prop, fun _ ↦ hkeep, fun e hnone ↦ ?_, hγ_uniq⟩
  by_cases hm : e ∈ M_edges
  exacts [Or.inr ⟨hM_sub_cross hm, by simp [φ', hm]⟩, Or.inl (by simp [φ', hm, hnone])]

end Step4Helpers

/-! ### 4. Step 4 and Step 5 Main Theorems -/

/-- Given a `dstar`-element palette `P`, a `step2ColorCount m dstar`-color subset `C₂ ⊆ P`, and a
proper partial `C₂`-extension `φ₃` of `c₀` on `E_Q` in which every color in `C₂` saturates `V`, the
uncolored internal edge sets `R_A` and `R_B` have equal cardinality `< 4 * m ^ (5 / 3)` and maximum
degree `< m ^ (5 / 6)`, and each vertex is incident to `< 2 * m ^ (5 / 6)` colored cross-edges,
there exist `C₃ ⊆ P \ C₂` of cardinality `step4ColorCount m` and a proper partial
`(C₂ ∪ C₃)`-extension `φ₄` coloring all internal edges in `A` and `B` such that every color in
`C₂ ∪ C₃` forms a perfect matching of `Gstar`. -/
theorem exists_step4_extend_new_colors {ε : ℝ} (hε0 : 0 < ε) {m dstar : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    {V β : Type*} [Fintype V] [DecidableEq V]
    (Gstar : Graph V β) [Gstar.Loopless] [Fintype E(Gstar)] [DecidableEq E(Gstar)]
    {A B : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hAcard : A.card = m) (hBcard : B.card = m)
    (hdegAB : ∀ v : V,
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v A : ℝ) ∧
      (crossDegreeCount Gstar v A : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ∧
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v B : ℝ) ∧
      (crossDegreeCount Gstar v B : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2)
    (E_Q : Finset E(Gstar))
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    (P : Finset ℕ) (hcardP : P.card = dstar)
    {C₂ : Finset ℕ} (hC₂_sub : C₂ ⊆ P) (hC₂_card : C₂.card = step2ColorCount m dstar)
    (c₀ : E_Q → C₂) (φ₃ : E(Gstar) → Option C₂) (hφ₃_prop : IsProperExt Gstar E_Q c₀ φ₃)
    (hφ₃_pm : ∀ α : C₂, ∀ v : V, ∃! e : E(Gstar), Gstar.Inc e.1 v ∧ φ₃ e = some α)
    {R_A R_B : Finset E(Gstar)}
    (hRA : ∀ e : E(Gstar), e ∈ R_A ↔ e ∈ internalEdges Gstar A ∧ φ₃ e = none)
    (hRB : ∀ e : E(Gstar), e ∈ R_B ↔ e ∈ internalEdges Gstar B ∧ φ₃ e = none)
    (hR_card_eq : R_A.card = R_B.card) (hRA_lt : (R_A.card : ℝ) < 4 * (m : ℝ) ^ ((5 : ℝ) / 3))
    (hdegRA : ∀ v : V, (Set.ncard {e : E(Gstar) | e ∈ R_A ∧ Gstar.Inc e.1 v} : ℝ) <
      (m : ℝ) ^ ((5 : ℝ) / 6))
    (hdegRB : ∀ v : V, (Set.ncard {e : E(Gstar) | e ∈ R_B ∧ Gstar.Inc e.1 v} : ℝ) <
      (m : ℝ) ^ ((5 : ℝ) / 6))
    (hcolCross : ∀ v : V, (Set.ncard {e : E(Gstar) |
      e ∈ crossEdges Gstar A B ∧ Gstar.Inc e.1 v ∧ (φ₃ e).isSome} : ℝ) <
        2 * (m : ℝ) ^ ((5 : ℝ) / 6)) :
    ∃ C₃ : Finset ℕ, C₃ ⊆ P \ C₂ ∧ C₃.card = step4ColorCount m ∧
      ∃ φ₄ : E(Gstar) → Option ↥(C₂ ∪ C₃),
        IsProperExt Gstar E_Q (fun e ↦ ⟨(c₀ e).1, Finset.mem_union_left _ (c₀ e).2⟩) φ₄ ∧
        (∀ γ : ↥(C₂ ∪ C₃), ∀ v : V, ∃! e : E(Gstar), Gstar.Inc e.1 v ∧ φ₄ e = some γ) ∧
        ∀ e : E(Gstar), e ∈ internalEdges Gstar A ∪ internalEdges Gstar B → (φ₄ e).isSome := by
  classical
  let ℓ : ℕ := step4ColorCount m
  have hkl_le_d : step2ColorCount m dstar + ℓ ≤ dstar :=
    (step2ColorCount_bounds hε0 hm hdstar).2.1
  have hℓ_le_rem : ℓ ≤ (P \ C₂).card := by
    rw [Finset.card_sdiff_of_subset hC₂_sub, hcardP, hC₂_card]; omega
  obtain ⟨C₃, hC₃_sub, hC₃_card⟩ := Finset.exists_subset_card_eq hℓ_le_rem
  have hC₂_C₃_disj : Disjoint C₂ C₃ :=
    Finset.disjoint_left.mpr fun x hx₂ hx₃ ↦ (Finset.mem_sdiff.mp (hC₃_sub hx₃)).2 hx₂
  let eC₃ : Fin ℓ ≃ C₃ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC₃_card])).symm
  let embed₂ : C₂ → ↥(C₂ ∪ C₃) := fun α ↦ ⟨α.1, Finset.mem_union_left _ α.2⟩
  let embed₃ : C₃ → ↥(C₂ ∪ C₃) := fun α ↦ ⟨α.1, Finset.mem_union_right _ α.2⟩
  have hembed₂_inj : Function.Injective embed₂ :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(C₂ ∪ C₃) → ℕ) h)
  have hembed₃_inj : Function.Injective embed₃ :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(C₂ ∪ C₃) → ℕ) h)
  have hembed_ne : ∀ (a : C₂) (b : C₃), embed₂ a ≠ embed₃ b := fun a b h ↦
    Finset.disjoint_left.mp hC₂_C₃_disj a.2 (congrArg Subtype.val h ▸ b.2)
  have hnone_notQ {e : E(Gstar)} (hnone : φ₃ e = none) : e ∉ E_Q := fun heQ ↦ by
    have hsome := (isProperExt_iff.mp hφ₃_prop).2 ⟨e, heQ⟩; rw [hnone] at hsome; simp at hsome
  have hRA_sub : R_A ⊆ internalEdges Gstar A := fun e he ↦ ((hRA e).mp he).1
  have hRB_sub : R_B ⊆ internalEdges Gstar B := fun e he ↦ ((hRB e).mp he).1
  have hRA_RB_disj : Disjoint R_A R_B :=
    (internal_and_cross_partition Gstar hdisj hunion).1.mono hRA_sub hRB_sub
  have hSimpleRA : ∀ e₁ ∈ R_A, ∀ e₂ ∈ R_A, ∀ x y : V,
      Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂ :=
    fun e₁ he₁ e₂ he₂ ↦ hSimpleOut e₁ e₂ (hnone_notQ ((hRA e₁).mp he₁).2)
      (hnone_notQ ((hRA e₂).mp he₂).2)
  have hSimpleRB : ∀ e₁ ∈ R_B, ∀ e₂ ∈ R_B, ∀ x y : V,
      Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂ :=
    fun e₁ he₁ e₂ he₂ ↦ hSimpleOut e₁ e₂ (hnone_notQ ((hRB e₁).mp he₁).2)
      (hnone_notQ ((hRB e₂).mp he₂).2)
  let G_RA := edgeFinsetSimpleGraph Gstar R_A; let G_RB := edgeFinsetSimpleGraph Gstar R_B
  have hχ_RA : G_RA.lineGraph.chromaticNumber ≤ (ℓ : ℕ∞) := by
    rw [show ℓ = Nat.ceil ((m : ℝ) ^ ((5 : ℝ) / 6)) + 1 from step4ColorCount_def m]
    refine G_RA.chromaticNumber_lineGraph_le_add_one_of_forall_degree_le fun v ↦ ?_
    rw [degree_edgeFinsetSimpleGraph hSimpleRA]; exact_mod_cast (hdegRA v).le.trans (Nat.le_ceil _)
  have hχ_RB : G_RB.lineGraph.chromaticNumber ≤ (ℓ : ℕ∞) := by
    rw [show ℓ = Nat.ceil ((m : ℝ) ^ ((5 : ℝ) / 6)) + 1 from step4ColorCount_def m]
    refine G_RB.chromaticNumber_lineGraph_le_add_one_of_forall_degree_le fun v ↦ ?_
    rw [degree_edgeFinsetSimpleGraph hSimpleRB]; exact_mod_cast (hdegRB v).le.trans (Nat.le_ceil _)
  have hncard_RA_RB : G_RA.edgeSet.ncard = G_RB.edgeSet.ncard := by
    rw [edgeSet_ncard_edgeFinsetSimpleGraph hSimpleRA,
      edgeSet_ncard_edgeFinsetSimpleGraph hSimpleRB, hR_card_eq]
  obtain ⟨ψ_A, ψ_B, hψA_eq, hψB_eq, hψ_same⟩ :=
    exists_isEquitableEdgeKColoring_ncard_eq hncard_RA_RB hχ_RA hχ_RB
  obtain ⟨colRA, hcolRA_prop, hcolRA_card⟩ :=
    exists_pullback_edgeKColoring hSimpleRA (isEquitableEdgeKColoring_iff.mp hψA_eq).1 eC₃
  obtain ⟨colRB, hcolRB_prop, hcolRB_card⟩ :=
    exists_pullback_edgeKColoring hSimpleRB (isEquitableEdgeKColoring_iff.mp hψB_eq).1 eC₃
  let φ_init : E(Gstar) → Option ↥(C₂ ∪ C₃) := fun e ↦
    if hA : e ∈ R_A then some (embed₃ (colRA ⟨e, hA⟩))
    else if hB : e ∈ R_B then some (embed₃ (colRB ⟨e, hB⟩)) else (φ₃ e).map embed₂
  have hφ_embed₂_iff (α : C₂) (e : E(Gstar)) : φ_init e = some (embed₂ α) ↔ φ₃ e = some α := by
    by_cases hA : e ∈ R_A
    · simp only [φ_init, hA, ↓reduceDIte, ((hRA e).mp hA).2, Option.some.injEq, reduceCtorEq]
      exact ⟨fun h ↦ False.elim (hembed_ne α _ h.symm), False.elim⟩
    · by_cases hB : e ∈ R_B
      · simp only [φ_init, hA, hB, ↓reduceDIte, ((hRB e).mp hB).2, Option.some.injEq, reduceCtorEq]
        exact ⟨fun h ↦ False.elim (hembed_ne α _ h.symm), False.elim⟩
      · simp only [φ_init, hA, hB, ↓reduceDIte, Option.map_eq_some_iff]
        exact ⟨fun ⟨_, hφ, heq⟩ ↦ hembed₂_inj heq ▸ hφ, fun hφ ↦ ⟨α, hφ, rfl⟩⟩
  have hφ_embed₃_iff (c : C₃) (e : E(Gstar)) :
      φ_init e = some (embed₃ c) ↔
        (∃ hA : e ∈ R_A, colRA ⟨e, hA⟩ = c) ∨ (∃ hB : e ∈ R_B, colRB ⟨e, hB⟩ = c) := by
    by_cases hA : e ∈ R_A
    · have hnB : e ∉ R_B := Finset.disjoint_left.mp hRA_RB_disj hA
      simp [φ_init, hA, hnB, hembed₃_inj.eq_iff]
    · by_cases hB : e ∈ R_B
      · simp [φ_init, hA, hB, hembed₃_inj.eq_iff]
      · simp only [φ_init, hA, hB, ↓reduceDIte, Option.map_eq_some_iff]
        exact ⟨fun ⟨α, _, h⟩ ↦ False.elim (hembed_ne α c h),
          fun h ↦ h.elim (fun ⟨hA', _⟩ ↦ False.elim hA') fun ⟨hB', _⟩ ↦ False.elim hB'⟩
  have hinit_prop : IsProperExt Gstar E_Q (fun e ↦ embed₂ (c₀ e)) φ_init := by
    refine isProperExt_iff.mpr ⟨fun e₁ e₂ v γ hinc₁ hinc₂ hc₁ hc₂ ↦ ?_,
      fun e ↦ (hφ_embed₂_iff (c₀ e) e.1).mpr ((isProperExt_iff.mp hφ₃_prop).2 e)⟩
    rcases Finset.mem_union.mp γ.2 with hγ₂ | hγ₃
    · rw [show γ = embed₂ ⟨γ.1, hγ₂⟩ from Subtype.ext rfl, hφ_embed₂_iff] at hc₁ hc₂
      exact (isProperExt_iff.mp hφ₃_prop).1 e₁ e₂ v ⟨γ.1, hγ₂⟩ hinc₁ hinc₂ hc₁ hc₂
    · rw [show γ = embed₃ ⟨γ.1, hγ₃⟩ from Subtype.ext rfl, hφ_embed₃_iff] at hc₁ hc₂
      have hnotAB {f₁ f₂ : E(Gstar)} (hf₁ : f₁ ∈ R_A) (hf₂ : f₂ ∈ R_B)
          (hi₁ : Gstar.Inc f₁.1 v) (hi₂ : Gstar.Inc f₂.1 v) : False :=
        (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).elim
          (fun hvA ↦ Finset.notMem_empty f₂ (filter_inc_internalEdges_other_eq_empty Gstar hdisj hvA
            ▸ Finset.mem_filter.mpr ⟨hRB_sub hf₂, hi₂⟩))
          fun hvB ↦ Finset.notMem_empty f₁ (filter_inc_internalEdges_other_eq_empty Gstar hdisj.symm
            hvB ▸ Finset.mem_filter.mpr ⟨hRA_sub hf₁, hi₁⟩)
      rcases hc₁ with ⟨hA₁, hcol₁⟩ | ⟨hB₁, hcol₁⟩ <;> rcases hc₂ with ⟨hA₂, hcol₂⟩ | ⟨hB₂, hcol₂⟩
      · by_contra hne
        exact hcolRA_prop ⟨e₁, hA₁⟩ ⟨e₂, hA₂⟩ v (fun h ↦ hne (congrArg Subtype.val h)) hinc₁ hinc₂
          (hcol₁.trans hcol₂.symm)
      · exact False.elim (hnotAB hA₁ hB₂ hinc₁ hinc₂)
      · exact False.elim (hnotAB hA₂ hB₁ hinc₂ hinc₁)
      · by_contra hne
        exact hcolRB_prop ⟨e₁, hB₁⟩ ⟨e₂, hB₂⟩ v (fun h ↦ hne (congrArg Subtype.val h)) hinc₁ hinc₂
          (hcol₁.trans hcol₂.symm)
  have hinit_int : ∀ e ∈ internalEdges Gstar A ∪ internalEdges Gstar B, (φ_init e).isSome := by
    intro e he
    by_cases hA : e ∈ R_A
    · simp [φ_init, hA]
    · by_cases hB : e ∈ R_B
      · simp [φ_init, hA, hB]
      · have hs : (φ₃ e).isSome := Option.ne_none_iff_isSome.mp fun hn ↦
          (Finset.mem_union.mp he).elim (fun heA ↦ hA ((hRA e).mpr ⟨heA, hn⟩))
            fun heB ↦ hB ((hRB e).mpr ⟨heB, hn⟩)
        simp [φ_init, hA, hB, hs]
  have hind : ∀ t : ℕ, t ≤ ℓ →
      ∃ φ : E(Gstar) → Option ↥(C₂ ∪ C₃),
        IsProperExt Gstar E_Q (fun e ↦ embed₂ (c₀ e)) φ ∧
        (∀ e : E(Gstar), φ_init e ≠ none → φ e = φ_init e) ∧
        (∀ e ∈ crossEdges Gstar A B, φ₃ e = none → ∀ δ : ↥(C₂ ∪ C₃), φ e = some δ → δ.1 ∈ C₃) ∧
        (∀ α : C₂, ∀ v : V, ∃! e : E(Gstar), Gstar.Inc e.1 v ∧ φ e = some (embed₂ α)) ∧
        (∀ (r : ℕ) (hr : r < ℓ), r < t →
          ∀ v : V, ∃! e : E(Gstar), Gstar.Inc e.1 v ∧ φ e = some (embed₃ (eC₃ ⟨r, hr⟩))) ∧
        (∀ (r : ℕ) (hr : r < ℓ), t ≤ r → ∀ e : E(Gstar),
          φ e = some (embed₃ (eC₃ ⟨r, hr⟩)) ↔ φ_init e = some (embed₃ (eC₃ ⟨r, hr⟩))) := by
    intro t; induction t with
    | zero =>
      refine fun _ ↦ ⟨φ_init, hinit_prop, fun _ _ ↦ rfl, fun e heC hn δ hcol ↦ ?_,
        fun α v ↦ by simp_rw [hφ_embed₂_iff]; exact hφ₃_pm α v,
        fun _ _ h ↦ False.elim (Nat.not_lt_zero _ h), fun _ _ _ _ ↦ Iff.rfl⟩
      obtain ⟨_, hAH_dj, hBH_dj, _⟩ := internal_and_cross_partition Gstar hdisj hunion
      have hnA : e ∉ R_A := fun hm ↦ Finset.disjoint_left.mp hAH_dj (hRA_sub hm) heC
      have hnB : e ∉ R_B := fun hm ↦ Finset.disjoint_left.mp hBH_dj (hRB_sub hm) heC
      simp [φ_init, hnA, hnB, hn] at hcol
    | succ t ih =>
      intro ht_succ
      obtain ⟨φ, hφ_prop, hφ_keep, hφ_new, hφ_C₂, hφ_done, hφ_rem⟩ := ih (by omega)
      have ht_lt : t < ℓ := by omega
      let j : Fin ℓ := ⟨t, ht_lt⟩; let γ : ↥(C₂ ∪ C₃) := embed₃ (eC₃ j)
      have hγ_iff : ∀ e : E(Gstar), φ e = some γ ↔ φ_init e = some γ := hφ_rem t ht_lt le_rfl
      have hhi : j.1 + 1 ∈ Set.Icc 1 ℓ := ⟨by omega, by omega⟩
      let s : ℕ := (ψ_A ⁻¹' {j.1 + 1}).ncard
      have hs_lt : (s : ℝ) < 4 * (m : ℝ) ^ ((5 : ℝ) / 6) + 1 := by
        have hdiv := hψA_eq.ncard_preimage_eq_div_or hhi
        rw [edgeSet_ncard_edgeFinsetSimpleGraph hSimpleRA] at hdiv
        exact equitable_class_lt_four_m56_add_one hm hRA_lt hdiv
      have hsA : Set.ncard {e : E(Gstar) | e ∈ R_A ∧ φ e = some γ} = s := by
        rw [show s = _ from (hcolRA_card j).symm]; congr 1; ext e
        simp only [Set.mem_ofPred_eq, hγ_iff, γ, hφ_embed₃_iff]
        exact ⟨fun ⟨heA, h⟩ ↦ h.elim id fun ⟨heB, _⟩ ↦
            False.elim (Finset.disjoint_left.mp hRA_RB_disj heA heB),
          fun ⟨heA, hc⟩ ↦ ⟨heA, Or.inl ⟨heA, hc⟩⟩⟩
      have hsB : Set.ncard {e : E(Gstar) | e ∈ R_B ∧ φ e = some γ} = s := by
        rw [show s = (ψ_B ⁻¹' {j.1 + 1}).ncard from hψ_same (j.1 + 1) hhi, ← hcolRB_card j]
        congr 1; ext e; simp only [Set.mem_ofPred_eq, hγ_iff, γ, hφ_embed₃_iff]
        exact ⟨fun ⟨heB, h⟩ ↦ h.elim (fun ⟨heA, _⟩ ↦
            False.elim (Finset.disjoint_left.mp hRA_RB_disj heA heB)) id,
          fun ⟨heB, hc⟩ ↦ ⟨heB, Or.inr ⟨heB, hc⟩⟩⟩
      have hsupp : ∀ e : E(Gstar), φ e = some γ → e ∈ R_A ∪ R_B := fun e he ↦ by
        rcases (hφ_embed₃_iff (eC₃ j) e).mp ((hγ_iff e).mp he) with ⟨hA, _⟩ | ⟨hB, _⟩
        exacts [Finset.mem_union_left _ hA, Finset.mem_union_right _ hB]
      obtain ⟨φ', hφ'_prop, hφ'_keep, hφ'_none, hφ'_γ⟩ :=
        extend_single_c3_color Gstar hε0 hm hdstar hdisj hunion hAcard hBcard
          (fun v ↦ ⟨(hdegAB v).1, (hdegAB v).2.2.1⟩) E_Q hSimpleOut hC₃_card
          (fun e ↦ embed₂ (c₀ e)) φ₃ hcolCross hRA_sub hRB_sub φ hφ_prop hφ_new γ hsupp hsA hsB
          hs_lt
      have hne_γ_iff {δ : ↥(C₂ ∪ C₃)} (hδ : δ ≠ γ) (e : E(Gstar)) :
          φ' e = some δ ↔ φ e = some δ := by
        by_cases hφn : φ e = none
        · simp only [hφn, reduceCtorEq, iff_false]
          rcases hφ'_none e hφn with hnone' | ⟨_, hγ'⟩
          · simp [hnone']
          · rw [hγ']; exact fun h ↦ hδ (Option.some.inj h).symm
        · rw [hφ'_keep e hφn]
      refine ⟨φ', hφ'_prop,
        fun e hn ↦ (hφ'_keep e (by rw [hφ_keep e hn]; exact hn)).trans (hφ_keep e hn),
        fun e heC hn₃ δ hcol' ↦ ?_,
        fun α v ↦ ?_, fun r hr hrt v ↦ ?_, fun r hr htr e ↦ ?_⟩
      · by_cases hφn : φ e = none
        · rcases hφ'_none e hφn with hnone' | ⟨_, hγ'⟩
          · rw [hnone'] at hcol'; simp at hcol'
          · rw [hγ'] at hcol'; exact Option.some.inj hcol' ▸ (eC₃ j).2
        · rw [hφ'_keep e hφn] at hcol'; exact hφ_new e heC hn₃ δ hcol'
      · simp_rw [hne_γ_iff (hembed_ne α (eC₃ j))]; exact hφ_C₂ α v
      · by_cases hrt_eq : r = t
        · subst hrt_eq; exact hφ'_γ v
        · have hne : embed₃ (eC₃ ⟨r, hr⟩) ≠ γ := fun h ↦
            hrt_eq (congrArg Fin.val (eC₃.injective (hembed₃_inj h)))
          simp_rw [hne_γ_iff hne]; exact hφ_done r hr (by omega) v
      · have hne : embed₃ (eC₃ ⟨r, hr⟩) ≠ γ := fun h ↦ by
          have heq := congrArg Fin.val (eC₃.injective (hembed₃_inj h)); dsimp [j] at heq; omega
        exact (hne_γ_iff hne e).trans (hφ_rem r hr (by omega) e)
  obtain ⟨φ₄, hφ₄_prop, hφ₄_keep, _, hφ₄_C₂, hφ₄_C₃, _⟩ := hind ℓ le_rfl
  refine ⟨C₃, hC₃_sub, hC₃_card, φ₄, hφ₄_prop, fun γ v ↦ ?_, fun e he ↦ ?_⟩
  · rcases Finset.mem_union.mp γ.2 with hγ₂ | hγ₃
    · rw [show γ = embed₂ ⟨γ.1, hγ₂⟩ from Subtype.ext rfl]; exact hφ₄_C₂ ⟨γ.1, hγ₂⟩ v
    · let j : Fin ℓ := eC₃.symm ⟨γ.1, hγ₃⟩
      have hγ_eq : γ = embed₃ (eC₃ j) := Subtype.ext <| by
        change γ.1 = (eC₃ (eC₃.symm ⟨γ.1, hγ₃⟩)).1; rw [eC₃.apply_symm_apply]
      rw [hγ_eq]; exact hφ₄_C₃ j.1 j.2 j.2 v
  · have hinit_some : φ_init e ≠ none := Option.isSome_iff_ne_none.mp (hinit_int e he)
    rw [hφ₄_keep e hinit_some]; exact hinit_int e he

/-- Given a `dstar`-regular loopless multigraph `Gstar` with balanced `(m, m)`-bipartition `(A, B)`,
simple outside `E_Q`, a `dstar`-element palette `P`, and a partial `C₂`-extension `φ₃` of `φ₀` on
`E_Q` in which every color in `C₂` saturates `V`, the uncolored internal edge sets `R_A` and `R_B`
have equal cardinality `< 4 * m ^ (5 / 3)` and maximum degree `< m ^ (5 / 6)`, and each vertex is
incident to `< 2 * m ^ (5 / 6)` colored cross-edges, there exists a proper edge coloring
`φ : Gstar.EdgeColoring ℕ` valued in `P` and agreeing with `φ₀` on `E_Q`. -/
theorem exists_step4_and_step5_completion {ε : ℝ} (hε0 : 0 < ε) {m dstar : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    {V β : Type*} [Fintype V] [DecidableEq V]
    (Gstar : Graph V β) [Gstar.Loopless] [Fintype E(Gstar)]
    (hreg : ∀ v : V, Gstar.incidenceCount v = dstar)
    {A B : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hAcard : A.card = m) (hBcard : B.card = m)
    (hdegAB : ∀ v : V,
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v A : ℝ) ∧
      (crossDegreeCount Gstar v A : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ∧
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v B : ℝ) ∧
      (crossDegreeCount Gstar v B : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2)
    (E_Q : Finset E(Gstar))
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    (P : Finset ℕ) (hcardP : P.card = dstar) (φ₀ : E_Q → ℕ)
    {C₂ : Finset ℕ} (hC₂_sub : C₂ ⊆ P) (hC₂_card : C₂.card = step2ColorCount m dstar)
    (c₀ : E_Q → C₂) (hc₀_val : ∀ e : E_Q, (c₀ e).1 = φ₀ e)
    (φ₃ : E(Gstar) → Option C₂) (hφ₃_prop : IsProperExt Gstar E_Q c₀ φ₃)
    (hφ₃_pm : ∀ α : C₂, ∀ v : V, ∃! e : E(Gstar), Gstar.Inc e.1 v ∧ φ₃ e = some α)
    {R_A R_B : Finset E(Gstar)}
    (hRA : ∀ e : E(Gstar), e ∈ R_A ↔ e ∈ internalEdges Gstar A ∧ φ₃ e = none)
    (hRB : ∀ e : E(Gstar), e ∈ R_B ↔ e ∈ internalEdges Gstar B ∧ φ₃ e = none)
    (hR_card_eq : R_A.card = R_B.card) (hRA_lt : (R_A.card : ℝ) < 4 * (m : ℝ) ^ ((5 : ℝ) / 3))
    (hdegRA : ∀ v : V, (Set.ncard {e : E(Gstar) | e ∈ R_A ∧ Gstar.Inc e.1 v} : ℝ) <
      (m : ℝ) ^ ((5 : ℝ) / 6))
    (hdegRB : ∀ v : V, (Set.ncard {e : E(Gstar) | e ∈ R_B ∧ Gstar.Inc e.1 v} : ℝ) <
      (m : ℝ) ^ ((5 : ℝ) / 6))
    (hcolCross : ∀ v : V, (Set.ncard {e : E(Gstar) |
      e ∈ crossEdges Gstar A B ∧ Gstar.Inc e.1 v ∧ (φ₃ e).isSome} : ℝ) <
        2 * (m : ℝ) ^ ((5 : ℝ) / 6)) :
    ∃ φ : Gstar.EdgeColoring ℕ,
      (∀ e : E(Gstar), φ e ∈ P) ∧ (∀ e : E_Q, φ e.1 = φ₀ e) := by
  classical
  obtain ⟨C₃, hC₃_sub, _, φ₄, hφ₄_prop, hφ₄_pm, hφ₄_int⟩ :=
    exists_step4_extend_new_colors hε0 hm hdstar Gstar hdisj hunion hAcard hBcard hdegAB E_Q
      hSimpleOut P hcardP hC₂_sub hC₂_card c₀ φ₃ hφ₃_prop hφ₃_pm hRA hRB hR_card_eq hRA_lt
      hdegRA hdegRB hcolCross
  let C₂₃ : Finset ℕ := C₂ ∪ C₃
  have hC₂₃_sub : C₂₃ ⊆ P := Finset.union_subset hC₂_sub (hC₃_sub.trans Finset.sdiff_subset)
  let F_rem : Finset E(Gstar) := Finset.univ.filter fun e ↦ φ₄ e = none
  let C₄ : Finset ℕ := P \ C₂₃; let d_rem : ℕ := C₄.card
  have hd_rem_eq : d_rem = dstar - C₂₃.card := by
    dsimp [d_rem, C₄]; rw [Finset.card_sdiff_of_subset hC₂₃_sub, hcardP]
  have hSimpleRem : ∀ e₁ ∈ F_rem, ∀ e₂ ∈ F_rem, ∀ x y : V,
      Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂
    have outQ {e : E(Gstar)} (he : e ∈ F_rem) : e ∉ E_Q := fun heQ ↦ by
      have hsome := (isProperExt_iff.mp hφ₄_prop).2 ⟨e, heQ⟩
      rw [(Finset.mem_filter.mp he).2] at hsome; simp at hsome
    exact hSimpleOut e₁ e₂ (outQ he₁) (outQ he₂)
  have hF_sub_cross : F_rem ⊆ crossEdges Gstar A B := fun e he ↦ by
    have hnone := (Finset.mem_filter.mp he).2
    obtain ⟨_, _, _, hpart⟩ := internal_and_cross_partition Gstar hdisj hunion
    rcases Finset.mem_union.mp (hpart ▸ Finset.mem_univ e) with heAB | heCross
    · have hsome := hφ₄_int e heAB; rw [hnone] at hsome; simp at hsome
    · exact heCross
  let R_graph := edgeFinsetSimpleGraph Gstar F_rem
  have hbip : R_graph.IsBipartiteWith (A : Set V) (B : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj, fun {u w} ⟨e, heF, huw⟩ ↦ ?_⟩
    obtain ⟨a, haA, b, hbB, hab⟩ := mem_crossEdges.mp (hF_sub_cross heF)
    rcases huw.inc_left.eq_or_eq_of_isLink hab with rfl | rfl
    exacts [Or.inl ⟨haA, huw.right_unique hab ▸ hbB⟩, Or.inr ⟨hbB, huw.right_unique hab.symm ▸ haA⟩]
  have hdeg_rem : ∀ v : V, R_graph.degree v = d_rem := fun v ↦ by
    rw [degree_edgeFinsetSimpleGraph hSimpleRem v, ncard_sep_mem_finset, hd_rem_eq]
    let incAll := Finset.univ.filter fun e : E(Gstar) ↦ Gstar.Inc e.1 v
    have hinc_card : incAll.card = dstar := by
      rw [Gstar.card_filter_inc_eq_incidenceCount v, hreg v]
    have hcol_card : (incAll.filter fun e ↦ (φ₄ e).isSome).card = C₂₃.card :=
      Finset.card_bij (s := incAll.filter fun e ↦ (φ₄ e).isSome) (t := C₂₃)
        (fun e he ↦ ((φ₄ e).get (Finset.mem_filter.mp he).2).1)
        (fun e he ↦ ((φ₄ e).get (Finset.mem_filter.mp he).2).2)
        (fun e₁ he₁ e₂ he₂ heq ↦ by
          obtain ⟨ha₁, hs₁⟩ := Finset.mem_filter.mp he₁
          obtain ⟨ha₂, hs₂⟩ := Finset.mem_filter.mp he₂
          exact (isProperExt_iff.mp hφ₄_prop).1 e₁ e₂ v ((φ₄ e₁).get hs₁)
            (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
            (Option.some_get hs₁).symm (Subtype.ext heq ▸ (Option.some_get hs₂).symm))
        fun c hc ↦ by
          obtain ⟨e, ⟨hev, hce⟩, _⟩ := hφ₄_pm ⟨c, hc⟩ v
          have hs : (φ₄ e).isSome := by simp [hce]
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, hev⟩, hs⟩,
            congrArg Subtype.val (show (φ₄ e).get hs = ⟨c, hc⟩ by simp [hce])⟩
    have huncol_eq : (F_rem.filter fun e ↦ Gstar.Inc e.1 v) =
        incAll.filter fun e ↦ ¬ (φ₄ e).isSome := by ext e; simp [F_rem, incAll, and_comm]
    have := Finset.card_filter_add_card_filter_not (s := incAll) (p := fun e ↦ (φ₄ e).isSome)
    rw [huncol_eq]; omega
  have hmax_le : R_graph.maxDegree ≤ d_rem := by
    cases isEmpty_or_nonempty V with
    | inl => simp
    | inr => obtain ⟨v, hv⟩ := R_graph.exists_maximal_degree_vertex; rw [hv, hdeg_rem v]
  obtain ⟨ψ_R, hψ_R⟩ := exists_isEdgeKColoring_of_isBipartite hbip.isBipartite hmax_le
  let eC₄ : Fin d_rem ≃ C₄ := (Fintype.equivFinOfCardEq (Fintype.card_coe C₄)).symm
  obtain ⟨colRem, hcolRem_prop, _⟩ := exists_pullback_edgeKColoring hSimpleRem hψ_R eC₄
  let colFun : E(Gstar) → ℕ := fun e ↦
    if hs : (φ₄ e).isSome then ((φ₄ e).get hs).1
    else (colRem ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e,
      Option.not_isSome_iff_eq_none.mp hs⟩⟩).1
  have hvalid : ∀ ⦃e₁ e₂ : E(Gstar)⦄ ⦃v : V⦄,
      e₁ ≠ e₂ → Gstar.Inc e₁.1 v → Gstar.Inc e₂.1 v → colFun e₁ ≠ colFun e₂ := by
    intro e₁ e₂ v hne hinc₁ hinc₂ heq
    by_cases hs₁ : (φ₄ e₁).isSome <;> by_cases hs₂ : (φ₄ e₂).isSome
    · simp only [colFun, hs₁, hs₂, ↓reduceDIte] at heq
      exact hne ((isProperExt_iff.mp hφ₄_prop).1 e₁ e₂ v ((φ₄ e₁).get hs₁) hinc₁ hinc₂
        (Option.some_get hs₁).symm (Subtype.ext heq ▸ (Option.some_get hs₂).symm))
    · simp only [colFun, hs₁, hs₂, ↓reduceDIte] at heq
      exact (Finset.mem_sdiff.mp (colRem _).2).2 (heq ▸ ((φ₄ e₁).get hs₁).2)
    · simp only [colFun, hs₁, hs₂, ↓reduceDIte] at heq
      exact (Finset.mem_sdiff.mp (colRem _).2).2 (heq.symm ▸ ((φ₄ e₂).get hs₂).2)
    · simp only [colFun, hs₁, hs₂] at heq
      exact hcolRem_prop ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ e₁,
          Option.not_isSome_iff_eq_none.mp hs₁⟩⟩
        ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ e₂, Option.not_isSome_iff_eq_none.mp hs₂⟩⟩
        v (fun h ↦ hne (congrArg Subtype.val h)) hinc₁ hinc₂ (Subtype.ext heq)
  refine ⟨Graph.EdgeColoring.mk colFun hvalid, fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [Graph.EdgeColoring.coe_mk]
    by_cases hs : (φ₄ e).isSome
    · simp only [colFun, hs, ↓reduceDIte]; exact hC₂₃_sub ((φ₄ e).get hs).2
    · simp only [colFun, hs]; exact Finset.sdiff_subset (colRem _).2
  · rw [Graph.EdgeColoring.coe_mk]
    have hce := (isProperExt_iff.mp hφ₄_prop).2 e
    simp only [colFun, hce, Option.isSome_some, ↓reduceDIte, Option.get_some]; exact hc₀_val e

end Papers.arxiv_2412_05352
