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

public import Papers.arxiv_2412_05352.BipartiteParity

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Kempe-Chain Missing-Color Balancing Preserving Bounded Precolorings

This module formalizes under standard Lean axioms Lemma 2.5 (`\label{PartialEC}`) of Gao, Shan, and
Wang (`arXiv:2412.05352v2`): given an edge-`k`-coloring `φ₀` of a finite loopless multigraph `G`
(or simple graph) and a subset `E₀` of edges in which every color appears at most `m` times, one
can obtain a proper edge coloring `φ` agreeing with `φ₀` on `E₀` such that the missing-color counts
of any two colors differ by at most `max (4 * m) 2` (which equals `4 * m` whenever `m ≥ 1`, hence
`≤ 4 * m + 1`), together with a compiling counterexample on `P_3` showing that the unamended
`≤ 4 * m + 1` bound in `\label{PartialEC}` fails at `m = 0`.

## Main declarations

- `Papers.«arxiv-2412.05352».exists_kempeMissingBalanced_edgeColoring`,
  `Papers.«arxiv-2412.05352».exists_kempeMissingBalanced_edgeColoring_of_pos`: multigraph forms of
  `\label{PartialEC}` for all `m ≥ 0` and for `m ≥ 1`.
- `Papers.«arxiv-2412.05352».exists_kempeMissingBalanced_edgeKColoring`,
  `Papers.«arxiv-2412.05352».exists_kempeMissingBalanced_edgeKColoring_of_pos`: simple-graph forms
  of `\label{PartialEC}` for all `m ≥ 0` and for `m ≥ 1`.
- `Papers.«arxiv-2412.05352».partialEC_unamended_false_at_zero`: compiling counterexample on `P_3`
  disproving the unamended `4 * m + 1` bound at `m = 0`.

## Source correspondence

- `arxiv.tex`, Section 2, `\label{PartialEC}` (Lemma 2).

## Formalization notes

- At `m = 0`, the unamended bound `≤ 4 * m + 1 = 1` in Lemma 2 is false on `G = P_3`
  with `k = 3` and `E₀ = ∅` (`partialEC_unamended_false_at_zero`). The sharp bound valid for all
  `m ≥ 0` is `max (4 * m) 2`, and `4 * m` (hence `≤ 4 * m + 1`) holds for all `1 ≤ m` (in
  particular `m = 4` as used in Section 3, Step 2).
-/

public section

namespace Papers.arxiv_2412_05352

open Finset Set SimpleGraph
open scoped Graph

/-! ### 1. Multigraph Kempe Missing-Color Balancing (`\label{PartialEC}`) -/

section MultigraphPartialEC

private lemma kempe_twoColor_degree_le_two {α β ι : Type*} {G : Graph α β}
    (c : G.EdgeColoring ι) {i j : ι} (hij : i ≠ j) {S : Finset E(G)}
    (hS : ∀ e : E(G), e ∈ S ↔ c e = i ∨ c e = j) (v : S)
    [DecidableRel (G.lineGraph.induce (S : Set E(G))).Adj] :
    (G.lineGraph.induce (S : Set E(G))).degree v ≤ 2 := by
  classical
  let H : SimpleGraph S := G.lineGraph.induce (S : Set E(G))
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet v.1.2
  let opp : ι := if c v.1 = i then j else i
  have h_opp : ∀ w : S, H.Adj v w → c w.1 = opp := fun w hvw ↦ by
    have hne := c.valid hvw
    rcases (hS v.1).mp v.2 with hvi | hvj
    · simp only [opp, hvi, ↓reduceIte]; exact ((hS w.1).mp w.2).resolve_left (hvi ▸ hne.symm)
    · simp only [opp, hvj, hij.symm, ↓reduceIte]
      exact ((hS w.1).mp w.2).resolve_right (hvj ▸ hne.symm)
  have hinc_le : ∀ z : α, ((H.neighborFinset v).filter fun w ↦ G.Inc w.1.1 z).card ≤ 1 :=
    fun z ↦ Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
      have hc1 :=
        h_opp w₁ ((SimpleGraph.mem_neighborFinset H v w₁).mp (Finset.mem_filter.mp hw₁).1)
      have hc2 :=
        h_opp w₂ ((SimpleGraph.mem_neighborFinset H v w₂).mp (Finset.mem_filter.mp hw₂).1)
      by_contra hne
      exact c.ne_of_inc (fun h ↦ hne (Subtype.ext h)) (Finset.mem_filter.mp hw₁).2
        (Finset.mem_filter.mp hw₂).2 (hc1.trans hc2.symm)
  have hsub : H.neighborFinset v ⊆
      ((H.neighborFinset v).filter fun w ↦ G.Inc w.1.1 x) ∪
      ((H.neighborFinset v).filter fun w ↦ G.Inc w.1.1 y) := fun w hw ↦ by
    obtain ⟨_, z, hvz, hwz⟩ :=
      Graph.lineGraph_adj.mp ((SimpleGraph.mem_neighborFinset H v w).mp hw)
    rcases hvz.eq_or_eq_of_isLink hxy with rfl | rfl
    exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwz⟩),
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hwz⟩)]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hinc_le x) (hinc_le y)))

private lemma kempe_component_balance {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent] (p : W → Bool)
    (hbip : ∀ u v : W, H.Adj u v → p u ≠ p v) (hdeg : ∀ v : W, H.degree v ≤ 2)
    (K : H.ConnectedComponent) :
    (Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K ∧ p v = true).card ≤
      (Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K ∧ p v = false).card + 1 := by
  classical
  let C : Finset W := Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K
  let CA : Finset W := Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K ∧ p v = true
  let CB : Finset W := Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K ∧ p v = false
  have hdisj : Disjoint CA CB := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have h := (Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2
    cases h
  have hunion : CA ∪ CB = C := by
    ext v; simp only [CA, CB, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases p v <;> simp
  have hCA_CB : CA.card + CB.card = C.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let HC : SimpleGraph C := H.induce (C : Set W)
  have hreachC : ∀ {a b : W}, H.Reachable a b → ∀ (ha : a ∈ C) (hb : b ∈ C),
      HC.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ⟨w⟩ ha hb
    induction w with
    | @nil x => exact SimpleGraph.Reachable.refl (⟨x, ha⟩ : C)
    | @cons x y z hxy _ ihq =>
      have hy : y ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        (SimpleGraph.ConnectedComponent.sound hxy.reachable.symm).trans
          (Finset.mem_filter.mp ha).2⟩
      exact (SimpleGraph.Adj.reachable (G := HC) (u := ⟨x, ha⟩) (v := ⟨y, hy⟩) hxy).trans
        (ihq hy hb)
  obtain ⟨v₀, hv₀⟩ := K.exists_rep
  let x₀ : C := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  have hHC_conn : HC.Connected :=
    @SimpleGraph.Connected.mk _ HC (fun x y ↦ hreachC (SimpleGraph.ConnectedComponent.exact
      ((Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp y.2).2.symm)) x.2 y.2) ⟨x₀⟩
  have hV_le_E : C.card ≤ HC.edgeFinset.card + 1 := by
    have h1 := hHC_conn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card] at h1
  have hdeg_eq : ∀ v : C, HC.degree v = H.degree v.1 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ (SimpleGraph.mem_neighborFinset H v.1 w.1).mpr
        ((SimpleGraph.mem_neighborFinset HC v w).mp hw))
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ by
        have hadj := (SimpleGraph.mem_neighborFinset H v.1 w).mp hw
        have hwC : w ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          (SimpleGraph.ConnectedComponent.sound hadj.reachable.symm).trans
            (Finset.mem_filter.mp v.2).2⟩
        exact ⟨⟨w, hwC⟩, (SimpleGraph.mem_neighborFinset HC v ⟨w, hwC⟩).mpr hadj, rfl⟩
  have hflip : ∀ (b : Bool) (u v : W), H.Adj u v → H.connectedComponentMk u = K → p u = b →
      H.connectedComponentMk v = K ∧ p v = !b := fun b u v huv huK hup ↦
    ⟨(SimpleGraph.ConnectedComponent.sound huv.reachable.symm).trans huK, by
      have hne := hbip u v huv; rw [hup] at hne; cases b <;> cases hp : p v <;> simp_all⟩
  have hsum_A_eq_B : ∑ v ∈ CA, H.degree v = ∑ v ∈ CB, H.degree v := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_sigma]
    refine Finset.card_bij (fun q _ ↦ ⟨q.2, q.1⟩) (fun ⟨v, w⟩ h ↦ ?_)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) (fun ⟨w, v⟩ h ↦ ?_)
    · rcases Finset.mem_sigma.mp h with ⟨hv, hw⟩
      have hadj := (SimpleGraph.mem_neighborFinset H v w).mp hw
      have ⟨hvK, hvp⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        hflip true v w hadj hvK hvp⟩, (SimpleGraph.mem_neighborFinset H w v).mpr hadj.symm⟩
    · rcases Finset.mem_sigma.mp h with ⟨hw, hv⟩
      have hadj := (SimpleGraph.mem_neighborFinset H w v).mp hv
      have ⟨hwK, hwp⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨⟨v, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        hflip false w v hadj hwK hwp⟩, (SimpleGraph.mem_neighborFinset H v w).mpr hadj.symm⟩, rfl⟩
  have hsum_split : ∑ v ∈ CA, H.degree v + ∑ v ∈ CB, H.degree v = 2 * HC.edgeFinset.card := by
    rw [← Finset.sum_union hdisj, hunion, ← Finset.sum_coe_sort C (fun v ↦ H.degree v)]
    simpa only [hdeg_eq] using HC.sum_degrees_eq_twice_card_edges
  have hCB_le : ∑ v ∈ CB, H.degree v ≤ 2 * CB.card :=
    (Finset.sum_le_sum fun v _ ↦ hdeg v).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  change CA.card ≤ CB.card + 1
  omega

private lemma sum_sq_swap_lt {a b a' b' : ℕ} (ha : a' + 2 = a) (hb : b' = b + 2)
    (hgap : b + 4 ≤ a) : a' ^ 2 + b' ^ 2 < a ^ 2 + b ^ 2 := by
  have hi2 : a' = a - 2 := by omega
  rw [hi2, hb]
  zify [show 2 ≤ a by omega]
  nlinarith

private theorem kempe_missing_step {α β ι : Type*} {G : Graph α β} [G.Loopless]
    [Finite V(G)] [Finite E(G)] [Fintype ι] [DecidableEq ι]
    (c : G.EdgeColoring ι) (E₀ : Finset E(G)) (m : ℕ)
    (hE : ∀ a : ι, (E₀.filter fun e ↦ c e = a).card ≤ m)
    {i j : ι} (hgap : graphMissingCount G c j + max (4 * m) 2 < graphMissingCount G c i) :
    ∃ c' : G.EdgeColoring ι,
      (∀ e ∈ E₀, c' e = c e) ∧
      ∑ k : ι, (graphMissingCount G c' k) ^ 2 < ∑ k : ι, (graphMissingCount G c k) ^ 2 := by
  classical
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hmiss_i := graphMissingCount_add_two_mul_ncard_eq_natCard G c i
  have hmiss_j := graphMissingCount_add_two_mul_ncard_eq_natCard G c j
  have hgap4 : graphMissingCount G c j + 4 ≤ graphMissingCount G c i := by omega
  have hdiff_edges : (c ⁻¹' {i}).ncard + (2 * m + 1) ≤ (c ⁻¹' {j}).ncard := by
    by_cases hm0 : m = 0
    · subst hm0; simp at hgap; omega
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hmax : max (4 * m) 2 = 4 * m := max_eq_left (by omega)
      rw [hmax] at hgap; omega
  let S : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ c e = j ∨ c e = i
  have hS : ∀ e : E(G), e ∈ S ↔ c e = j ∨ c e = i := fun e ↦ by simp [S]
  let H : SimpleGraph S := G.lineGraph.induce (S : Set E(G))
  let p : S → Bool := fun e ↦ decide (c e.1 = j)
  have hbip : ∀ u v : S, H.Adj u v → p u ≠ p v := fun u v huv ↦ by
    have hne := c.valid huv
    rcases (hS u.1).mp u.2 with huj | hui <;> rcases (hS v.1).mp v.2 with hvj | hvi
    exacts [absurd (huj.trans hvj.symm) hne, by simp [p, huj, hvi, hij],
      by simp [p, hui, hvj, hij], absurd (hui.trans hvi.symm) hne]
  let CA (K : H.ConnectedComponent) :=
    Finset.univ.filter fun v : S ↦ H.connectedComponentMk v = K ∧ p v = true
  let CB (K : H.ConnectedComponent) :=
    Finset.univ.filter fun v : S ↦ H.connectedComponentMk v = K ∧ p v = false
  have hsum_ncard : ∀ (b : Bool) (col0 : ι), (col0 = j ∨ col0 = i) →
      (∀ v : S, p v = b ↔ c v.1 = col0) →
      ∑ K : H.ConnectedComponent,
        (Finset.univ.filter fun v : S ↦ H.connectedComponentMk v = K ∧ p v = b).card =
        (c ⁻¹' {col0}).ncard := fun b col0 hcol0 hiff ↦ by
    have hnc : (c ⁻¹' {col0}).ncard = (Finset.univ.filter fun e : E(G) ↦ c e = col0).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    rw [hnc, show ∑ K : H.ConnectedComponent,
        (Finset.univ.filter fun v : S ↦ H.connectedComponentMk v = K ∧ p v = b).card =
        (Finset.univ.filter fun v : S ↦ p v = b).card by
      rw [Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun K _ ↦ by congr 1; ext v; simp [and_comm]]
    refine Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hiff v).mp (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
    have hce := (Finset.mem_filter.mp he).2
    have heS : e ∈ S := (hS e).mpr (hcol0.imp (hce.trans ·) (hce.trans ·))
    exact ⟨⟨e, heS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff ⟨e, heS⟩).mpr hce⟩, rfl⟩
  have hsumA : ∑ K : H.ConnectedComponent, (CA K).card = (c ⁻¹' {j}).ncard :=
    hsum_ncard true j (Or.inl rfl) fun v ↦ by simp [p]
  have hsumB : ∑ K : H.ConnectedComponent, (CB K).card = (c ⁻¹' {i}).ncard :=
    hsum_ncard false i (Or.inr rfl) fun v ↦ by
      simp only [p, decide_eq_false_iff_not]
      exact ⟨fun h ↦ ((hS v.1).mp v.2).resolve_left h, fun h hcj ↦ hij.symm (hcj.symm.trans h)⟩
  let D : Finset H.ConnectedComponent := Finset.univ.filter fun K ↦ (CA K).card = (CB K).card + 1
  have hD_card : 2 * m + 1 ≤ D.card := by
    have hsum_le : ∑ K : H.ConnectedComponent, (CA K).card ≤
        ∑ K : H.ConnectedComponent, ((CB K).card + if K ∈ D then 1 else 0) :=
      Finset.sum_le_sum fun K _ ↦ by
        have hK : (CA K).card ≤ (CB K).card + 1 := kempe_component_balance H p hbip
          (fun v ↦ kempe_twoColor_degree_le_two c hij.symm hS v) K
        by_cases hKD : K ∈ D
        · simp only [hKD, ↓reduceIte]; exact hK
        · have hne : (CA K).card ≠ (CB K).card + 1 :=
            fun h ↦ hKD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp only [hKD, ↓reduceIte, add_zero]; omega
    rw [Finset.sum_add_distrib, Finset.sum_boole, hsumA, hsumB] at hsum_le
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id] at hsum_le
    omega
  let E₀S : Finset S := Finset.univ.filter fun v : S ↦ v.1 ∈ E₀
  have hE₀S_card : E₀S.card ≤ 2 * m := by
    let E₀j := E₀.filter fun e ↦ c e = j
    let E₀i := E₀.filter fun e ↦ c e = i
    have hbij : E₀S.card ≤ (E₀j ∪ E₀i).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      have hv1 : v.1 ∈ E₀ := (Finset.mem_filter.mp hv).2
      rcases (hS v.1).mp v.2 with hcj | hci
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv1, hcj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv1, hci⟩)
    have hEj : E₀j.card ≤ m := hE j
    have hEi : E₀i.card ≤ m := hE i
    exact hbij.trans ((Finset.card_union_le E₀j E₀i).trans (by omega))
  let Bad : Finset H.ConnectedComponent := E₀S.image H.connectedComponentMk
  have hBad_card : Bad.card ≤ 2 * m := Finset.card_image_le.trans hE₀S_card
  have hgood_ne : (D \ Bad).Nonempty := Finset.card_pos.mp (by
    have hsub := Finset.card_sdiff_add_card_inter D Bad
    have hinter : (D ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
    omega)
  obtain ⟨K₀, hK₀⟩ := hgood_ne
  obtain ⟨hK₀D, hK₀Bad⟩ := Finset.mem_sdiff.mp hK₀
  have hK₀_bal : (CA K₀).card = (CB K₀).card + 1 := (Finset.mem_filter.mp hK₀D).2
  let P : E(G) → Bool := fun e ↦
    if he : e ∈ S then decide (H.connectedComponentMk ⟨e, he⟩ = K₀) else false
  have hP : ∀ e₁ e₂ : E(G), G.lineGraph.Adj e₁ e₂ →
      (c e₁ = j ∨ c e₁ = i) → (c e₂ = j ∨ c e₂ = i) → P e₁ = P e₂ := fun e₁ e₂ hadj h1 h2 ↦ by
    have h1S := (hS e₁).mpr h1; have h2S := (hS e₂).mpr h2
    have hcomp : H.connectedComponentMk ⟨e₁, h1S⟩ = H.connectedComponentMk ⟨e₂, h2S⟩ :=
      SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
    simp only [P, h1S, h2S, ↓reduceDIte, hcomp]
  let swapFun : E(G) → ι := fun e ↦
    if (c e = j ∨ c e = i) ∧ P e = true then (if c e = j then i else j) else c e
  have hvalid : ∀ ⦃e₁ e₂ : E(G)⦄ ⦃x : α⦄, e₁ ≠ e₂ → G.Inc e₁ x → G.Inc e₂ x →
      swapFun e₁ ≠ swapFun e₂ := by
    intro e₁ e₂ x hne he₁ he₂
    have hadj : G.lineGraph.Adj e₁ e₂ := Graph.lineGraph_adj.mpr ⟨hne, x, he₁, he₂⟩
    have hcne := c.valid hadj
    by_cases h1 : c e₁ = j ∨ c e₁ = i <;> by_cases h2 : c e₂ = j ∨ c e₂ = i
    · have hPeq := hP e₁ e₂ hadj h1 h2
      by_cases hP1 : P e₁ = true
      · have hP2 : P e₂ = true := hPeq ▸ hP1
        simp only [swapFun, h1, h2, hP1, hP2, and_self, ↓reduceIte]
        by_cases h1j : c e₁ = j
        · have h2i : c e₂ = i := h2.resolve_left (h1j ▸ hcne.symm)
          simp only [h1j, h2i, hij, ↓reduceIte]; exact hij
        · have h1i : c e₁ = i := h1.resolve_left h1j
          have h2j : c e₂ = j := h2.resolve_right (h1i ▸ hcne.symm)
          simp only [h1j, h2j, ↓reduceIte]; exact hij.symm
      · have hP2 : P e₂ ≠ true := hPeq ▸ hP1; simp [swapFun, hP1, hP2, hcne]
    · simp only [swapFun, h2, false_and, ↓reduceIte]; rw [not_or] at h2
      split_ifs; exacts [Ne.symm h2.2, Ne.symm h2.1, hcne]
    · simp only [swapFun, h1, false_and, ↓reduceIte]; rw [not_or] at h1
      split_ifs; exacts [h1.2, h1.1, hcne]
    · simp only [swapFun, h1, h2, false_and, ↓reduceIte]; exact hcne
  let c' : G.EdgeColoring ι := Graph.EdgeColoring.mk swapFun hvalid
  have hc'_def : ∀ e : E(G), c' e = swapFun e := fun e ↦
    congrFun (Graph.EdgeColoring.coe_mk swapFun hvalid) e
  have hkeep : ∀ e ∈ E₀, c' e = c e := fun e heE₀ ↦ by
    rw [hc'_def]; dsimp only [swapFun]
    by_cases hS_e : e ∈ S
    · have heE₀S : ⟨e, hS_e⟩ ∈ E₀S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heE₀⟩
      have hneK : H.connectedComponentMk ⟨e, hS_e⟩ ≠ K₀ := fun h ↦
        hK₀Bad (Finset.mem_image.mpr ⟨⟨e, hS_e⟩, heE₀S, h⟩)
      simp [P, hS_e, hneK]
    · have h1 : ¬ (c e = j ∨ c e = i) := fun h ↦ hS_e ((hS e).mpr h)
      simp [h1]
  have hnc_eq (col : G.EdgeColoring ι) (k : ι) :
      (col ⁻¹' {k}).ncard = (Finset.univ.filter fun e : E(G) ↦ col e = k).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  have hc'_mem : ∀ e : E(G), (c' e = j ∨ c' e = i) ↔ e ∈ S := fun e ↦ by
    simp only [hc'_def, swapFun, hS]; by_cases h : c e = j ∨ c e = i
    · simp only [h, true_and, iff_true]; split_ifs <;> simp [h]
    · simp only [h, false_and, ↓reduceIte]
  have hcard_j : (c' ⁻¹' {j}).ncard + 1 = (c ⁻¹' {j}).ncard := by
    rw [hnc_eq c' j,
      Finset.card_bij (fun e he ↦ ⟨e, (hc'_mem e).mp (Or.inl (Finset.mem_filter.mp he).2)⟩)
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun v hv ↦
          ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩),
      Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ K : H.ConnectedComponent,
        ((Finset.univ.filter fun v : S ↦ c' v.1 = j).filter
          fun v ↦ H.connectedComponentMk v = K).card =
        if K = K₀ then (CB K).card else (CA K).card := fun K ↦ by
      by_cases hKK₀ : K = K₀ <;> (simp only [hKK₀, ↓reduceIte]; congr 1; ext v)
      · simp only [CB, Finset.mem_filter, Finset.mem_univ, true_and, p, decide_eq_false_iff_not,
          hc'_def, swapFun, P, v.2, (hS v.1).mp v.2, true_and, ↓reduceDIte]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun hcj ↦ hij (by simpa [h2, hcj] using h1)⟩,
          fun ⟨h2, hne⟩ ↦ ⟨by simp [h2, hne], h2⟩⟩
      · simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and, p, decide_eq_true_eq,
          hc'_def, swapFun, P, v.2, (hS v.1).mp v.2, true_and, ↓reduceDIte]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by simpa [h2, hKK₀] using h1⟩,
          fun ⟨h2, hcj⟩ ↦ ⟨by simp [h2, hKK₀, hcj], h2⟩⟩
    simp_rw [hfib]
    have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun K _ ↦ (by
      by_cases hKK₀ : K = K₀
      · subst hKK₀; simp [hK₀_bal]
      · simp [hKK₀] :
      (if K = K₀ then (CB K).card else (CA K).card) + (if K = K₀ then 1 else 0) = (CA K).card)
    rw [Finset.sum_add_distrib, hsumA] at htot
    have hsing : ∑ K : H.ConnectedComponent, (if K = K₀ then (1 : ℕ) else 0) = 1 := by simp
    rw [hsing] at htot; exact htot
  have hsum_ji :
      (c' ⁻¹' {j}).ncard + (c' ⁻¹' {i}).ncard = (c ⁻¹' {j}).ncard + (c ⁻¹' {i}).ncard := by
    have hpart : ∀ col : G.EdgeColoring ι, (∀ e, (col e = j ∨ col e = i) ↔ e ∈ S) →
        (col ⁻¹' {j}).ncard + (col ⁻¹' {i}).ncard = S.card := fun col hS' ↦ by
      rw [hnc_eq col j, hnc_eq col i, ← Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun e h1 h2 ↦
          hij.symm ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext e; simp [hS']
    rw [hpart c' hc'_mem, hpart c (fun e ↦ (hS e).symm)]
  have hcard_other : ∀ k : ι, k ≠ i → k ≠ j → (c' ⁻¹' {k}).ncard = (c ⁻¹' {k}).ncard :=
    fun k hki hkj ↦ by
      congr 1; ext e; simp only [Set.mem_preimage, Set.mem_singleton_iff, hc'_def, swapFun]
      split_ifs with h1 h2
      · exact ⟨fun h ↦ absurd h.symm hki, fun h ↦ absurd (h.symm.trans h2) hkj⟩
      · exact ⟨fun h ↦ absurd h.symm hkj, fun h ↦ h1.1.elim
          (fun h' ↦ absurd (h.symm.trans h') hkj) (fun h' ↦ absurd (h.symm.trans h') hki)⟩
      · rfl
  have hmiss'_i := graphMissingCount_add_two_mul_ncard_eq_natCard G c' i
  have hmiss'_j := graphMissingCount_add_two_mul_ncard_eq_natCard G c' j
  have hmi : graphMissingCount G c' i + 2 = graphMissingCount G c i := by omega
  have hmj : graphMissingCount G c' j = graphMissingCount G c j + 2 := by omega
  have hmk : ∀ k : ι, k ≠ i → k ≠ j → graphMissingCount G c' k = graphMissingCount G c k :=
    fun k hki hkj ↦ by
      have h1 := graphMissingCount_add_two_mul_ncard_eq_natCard G c' k
      have h2 := graphMissingCount_add_two_mul_ncard_eq_natCard G c k
      have h3 := hcard_other k hki hkj; omega
  refine ⟨c', hkeep, ?_⟩
  have hsplit (f : ι → ℕ) :
      ∑ k : ι, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem, add_assoc]
  rw [hsplit (fun k ↦ (graphMissingCount G c' k) ^ 2),
    hsplit (fun k ↦ (graphMissingCount G c k) ^ 2)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (graphMissingCount G c' k) ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, (graphMissingCount G c k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne_j := (Finset.mem_erase.mp hk).1
    have hne_i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [hmk k hne_i hne_j]
  rw [hrest]
  exact Nat.add_lt_add_right (sum_sq_swap_lt hmi hmj hgap4) _

/-- Multigraph Kempe missing-color balancing for all `m ≥ 0`: given an edge coloring
`c₀ : G.EdgeColoring ι` of a finite loopless multigraph and a subset `E₀` of edges in which every
color appears at most `m` times, there exists `c : G.EdgeColoring ι` agreeing with `c₀` on `E₀`
such that `graphMissingCount G c i ≤ graphMissingCount G c j + max (4 * m) 2` for all `i, j : ι`.
-/
theorem exists_kempeMissingBalanced_edgeColoring {α β ι : Type*} {G : Graph α β} [G.Loopless]
    [Finite V(G)] [Finite E(G)] [Finite ι] [DecidableEq ι]
    (c₀ : G.EdgeColoring ι) (E₀ : Finset E(G)) (m : ℕ)
    (hE₀ : ∀ i : ι, (E₀.filter fun e ↦ c₀ e = i).card ≤ m) :
    ∃ c : G.EdgeColoring ι,
      (∀ e ∈ E₀, c e = c₀ e) ∧
      ∀ i j : ι, graphMissingCount G c i ≤ graphMissingCount G c j + max (4 * m) 2 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let Φ (c : G.EdgeColoring ι) : ℕ := ∑ k : ι, (graphMissingCount G c k) ^ 2
  suffices h : ∀ (d : ℕ) (c : G.EdgeColoring ι), Φ c ≤ d → (∀ e ∈ E₀, c e = c₀ e) →
      ∃ c' : G.EdgeColoring ι,
        (∀ e ∈ E₀, c' e = c₀ e) ∧
        ∀ i j : ι, graphMissingCount G c' i ≤ graphMissingCount G c' j + max (4 * m) 2 from
    h (Φ c₀) c₀ le_rfl (fun _ _ ↦ rfl)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro c hΦ hkeep
    by_cases hdone : ∀ i j : ι, graphMissingCount G c i ≤ graphMissingCount G c j + max (4 * m) 2
    · exact ⟨c, hkeep, hdone⟩
    push Not at hdone
    obtain ⟨i, j, hij⟩ := hdone
    have hEc : ∀ a : ι, (E₀.filter fun e ↦ c e = a).card ≤ m := fun a ↦ by
      have heq : E₀.filter (fun e ↦ c e = a) = E₀.filter (fun e ↦ c₀ e = a) := by
        ext e; simp only [Finset.mem_filter]; exact and_congr_right fun he ↦ by rw [hkeep e he]
      rw [heq]; exact hE₀ a
    obtain ⟨c', hc'_keep, hlt⟩ := kempe_missing_step c E₀ m hEc hij
    exact ih (Φ c') (lt_of_lt_of_le hlt hΦ) c' le_rfl fun e he ↦
      (hc'_keep e he).trans (hkeep e he)

/-- Multigraph Kempe missing-color balancing for `1 ≤ m`: given `c₀ : G.EdgeColoring ι` on a finite
loopless multigraph and `E₀ ⊆ E(G)` in which every color appears at most `m` times, there exists
`c : G.EdgeColoring ι` agreeing with `c₀` on `E₀` whose missing-color counts differ by at most
`4 * m + 1`. -/
theorem exists_kempeMissingBalanced_edgeColoring_of_pos {α β ι : Type*} {G : Graph α β}
    [G.Loopless] [Finite V(G)] [Finite E(G)] [Finite ι] [DecidableEq ι]
    (c₀ : G.EdgeColoring ι) (E₀ : Finset E(G)) {m : ℕ} (hm : 1 ≤ m)
    (hE₀ : ∀ i : ι, (E₀.filter fun e ↦ c₀ e = i).card ≤ m) :
    ∃ c : G.EdgeColoring ι,
      (∀ e ∈ E₀, c e = c₀ e) ∧
      ∀ i j : ι, graphMissingCount G c i ≤ graphMissingCount G c j + (4 * m + 1) := by
  classical
  obtain ⟨c, hkeep, hbal⟩ := exists_kempeMissingBalanced_edgeColoring c₀ E₀ m hE₀
  refine ⟨c, hkeep, fun i j ↦ (hbal i j).trans (Nat.add_le_add_left ?_ _)⟩
  rw [max_eq_left (by omega)]; omega

end MultigraphPartialEC

/-! ### 2. Simple-Graph Specialization and Counterexample at `m = 0` -/

section SimplePartialEC

/-- Simple-graph Kempe missing-color balancing for all `m ≥ 0`: given a proper edge-`k`-coloring
`φ₀` of a finite simple graph `G` and an edge finset `E₀` in which each color in `Set.Icc 1 k`
appears at most `m` times, there exists a proper edge-`k`-coloring `φ` agreeing with `φ₀` on `E₀`
such that `missingCount G φ i ≤ missingCount G φ j + max (4 * m) 2` for all `i, j ∈ Set.Icc 1 k`. -/
theorem exists_kempeMissingBalanced_edgeKColoring {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} {φ₀ : G.EdgeLabeling ℕ}
    (hφ₀ : G.IsEdgeKColoring k φ₀) (E₀ : Finset G.edgeSet) (m : ℕ)
    (hE₀ : ∀ i ∈ Set.Icc 1 k, ((E₀ : Set G.edgeSet) ∩ φ₀ ⁻¹' {i}).ncard ≤ m) :
    ∃ φ : G.EdgeLabeling ℕ, G.IsEdgeKColoring k φ ∧
      (∀ e ∈ E₀, φ e = φ₀ e) ∧
      ∀ i ∈ Set.Icc 1 k, ∀ j ∈ Set.Icc 1 k,
        missingCount G φ i ≤ missingCount G φ j + max (4 * m) 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Finite V(Graph.ofSimpleGraph G) :=
    Set.finite_coe_iff.mpr (by rw [Graph.vertexSet_ofSimpleGraph G]; exact Set.finite_univ)
  have _ : Finite E(Graph.ofSimpleGraph G) := by
    rw [Graph.edgeSet_ofSimpleGraph G]; exact Set.Finite.to_subtype (Set.toFinite G.edgeSet)
  let eqv := Graph.ofSimpleGraphEdgeSetEquiv G
  let c₀Fun : E(Graph.ofSimpleGraph G) → Fin k := fun e ↦ ⟨φ₀ (eqv e) - 1, by
    have h1 := hφ₀.one_le (eqv e); have h2 := hφ₀.le (eqv e); omega⟩
  let c₀ : (Graph.ofSimpleGraph G).EdgeColoring (Fin k) :=
    Graph.EdgeColoring.mk c₀Fun fun {e f} {x} hef hex hfx hcol ↦ by
      rw [Graph.inc_ofSimpleGraph G] at hex hfx
      have hx_e : x ∈ ((eqv e : Sym2 V)) := by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]; exact hex.2
      have hx_f : x ∈ ((eqv f : Sym2 V)) := by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]; exact hfx.2
      have hadj : G.lineGraph.Adj (eqv e) (eqv f) :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨fun h ↦ hef (eqv.injective h), x, hx_e, hx_f⟩
      have h1 := hφ₀.one_le (eqv e); have h2 := hφ₀.one_le (eqv f)
      exact hφ₀.isProperEdgeColoring hadj
        (by have := congrArg Fin.val hcol; dsimp [c₀Fun] at this; omega)
  let E₀' : Finset E(Graph.ofSimpleGraph G) := E₀.map eqv.symm.toEmbedding
  have hE₀' : ∀ a : Fin k, (E₀'.filter fun e ↦ c₀ e = a).card ≤ m := fun a ↦ by
    have hfin := hE₀ (a.1 + 1) ⟨by omega, by omega⟩
    rw [← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard_of_injOn eqv (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ eqv.injective h) ((E₀.finite_toSet).inter_of_left _)) hfin
    obtain ⟨heE₀', hcol⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp heE₀'
    have hc₀_val : (c₀ (eqv.symm e₀)).1 = φ₀ (eqv (eqv.symm e₀)) - 1 :=
      congrArg Fin.val (congrFun (Graph.EdgeColoring.coe_mk c₀Fun _) _)
    have hcol' : φ₀ e₀ - 1 = a.1 := by
      simpa [eqv] using hc₀_val.symm.trans (congrArg Fin.val hcol)
    have h1 := hφ₀.one_le e₀
    have hcomp : φ₀ e₀ = a.1 + 1 := by omega
    exact ⟨by simpa [eqv] using he₀, Set.mem_preimage.mpr
      (Set.mem_singleton_iff.mpr (by simpa [eqv] using hcomp))⟩
  obtain ⟨c, hc_keep, hc_bal⟩ := exists_kempeMissingBalanced_edgeColoring c₀ E₀' m hE₀'
  let φ : G.EdgeLabeling ℕ := edgeLabelingOfMultigraphColoring c
  have hφ_col : G.IsEdgeKColoring k φ := isEdgeKColoring_edgeLabelingOfMultigraphColoring c
  refine ⟨φ, hφ_col, fun e he ↦ ?_, fun i hi j hj ↦ ?_⟩
  · have he' : eqv.symm e ∈ E₀' := Finset.mem_map.mpr ⟨e, he, rfl⟩
    have hkeq := congrArg Fin.val (hc_keep _ he')
    have h1 : φ e = (c (eqv.symm e)).1 + 1 := edgeLabelingOfMultigraphColoring_apply c e
    have h2 : (c₀ (eqv.symm e)).1 = φ₀ e - 1 := by
      rw [congrFun (Graph.EdgeColoring.coe_mk c₀Fun _) _]
      dsimp [c₀Fun]; rw [Equiv.apply_symm_apply]
    have h4 := hφ₀.one_le e; omega
  · let a : Fin k := ⟨i - 1, by obtain ⟨_, _⟩ := hi; omega⟩
    let b : Fin k := ⟨j - 1, by obtain ⟨_, _⟩ := hj; omega⟩
    have hmissing_eq (t : Fin k) :
        missingCount G φ (t.1 + 1) = graphMissingCount (Graph.ofSimpleGraph G) c t := by
      rw [← graphMissingCount_ofSimpleGraph_eq hφ_col.isProperEdgeColoring (t.1 + 1),
        graphMissingCount_def, graphMissingCount_def]
      refine Set.ncard_congr (fun v _ ↦ v)
        (fun v hv ↦ mem_graphMissingVertices.mpr fun e he hce ↦
          mem_graphMissingVertices.mp hv e he ?_)
        (fun _ _ _ _ h ↦ h)
        fun v hv ↦ ⟨v, mem_graphMissingVertices.mpr fun e he hfe ↦
          mem_graphMissingVertices.mp hv e he (Fin.ext ?_), rfl⟩
      · rw [toMultigraphEdgeColoring_apply]
        dsimp only [φ]
        rw [edgeLabelingOfMultigraphColoring_apply, eqv.symm_apply_apply, hce]
      · rw [toMultigraphEdgeColoring_apply] at hfe
        dsimp only [φ] at hfe
        rw [edgeLabelingOfMultigraphColoring_apply, eqv.symm_apply_apply] at hfe
        omega
    have ha_eq : a.1 + 1 = i := by obtain ⟨_, _⟩ := hi; dsimp [a]; omega
    have hb_eq : b.1 + 1 = j := by obtain ⟨_, _⟩ := hj; dsimp [b]; omega
    rw [← ha_eq, ← hb_eq, hmissing_eq a, hmissing_eq b]
    exact hc_bal a b

/-- Simple-graph Kempe missing-color balancing for `1 ≤ m`: given a proper edge-`k`-coloring `φ₀`
of a finite simple graph `G` and an edge finset `E₀` in which each color in `Set.Icc 1 k` appears
at most `m` times (`1 ≤ m`), there exists a proper edge-`k`-coloring `φ` agreeing with `φ₀` on `E₀`
such that `missingCount G φ i ≤ missingCount G φ j + (4 * m + 1)` for all `i, j ∈ Set.Icc 1 k`. -/
theorem exists_kempeMissingBalanced_edgeKColoring_of_pos {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} {φ₀ : G.EdgeLabeling ℕ}
    (hφ₀ : G.IsEdgeKColoring k φ₀) (E₀ : Finset G.edgeSet) {m : ℕ} (hm : 1 ≤ m)
    (hE₀ : ∀ i ∈ Set.Icc 1 k, ((E₀ : Set G.edgeSet) ∩ φ₀ ⁻¹' {i}).ncard ≤ m) :
    ∃ φ : G.EdgeLabeling ℕ, G.IsEdgeKColoring k φ ∧
      (∀ e ∈ E₀, φ e = φ₀ e) ∧
      ∀ i ∈ Set.Icc 1 k, ∀ j ∈ Set.Icc 1 k,
        missingCount G φ i ≤ missingCount G φ j + (4 * m + 1) := by
  obtain ⟨φ, hcol, hkeep, hbal⟩ := exists_kempeMissingBalanced_edgeKColoring hφ₀ E₀ m hE₀
  refine ⟨φ, hcol, hkeep, fun i hi j hj ↦ (hbal i hi j hj).trans (Nat.add_le_add_left ?_ _)⟩
  rw [max_eq_left (by omega)]; omega

private def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by rintro u v (h | h | h | h) <;> simp [h]⟩
  loopless := ⟨by rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega⟩

/-- Disproof of the unamended `4 * m + 1` missing-color gap bound at `m = 0` on the `3`-vertex path
`P_3` (`Fin 3`) with `k = 3` and `E₀ = ∅`: every proper edge-`3`-coloring `φ` of `P_3` uses two
colors `{a, b} ⊆ {1, 2, 3}` on its two edges and omits a third color `c`, so `c` is missing at all
`3` vertices while `a` is missing only at vertex `2` (`|3 - 1| = 2 > 1 = 4 * 0 + 1`). -/
theorem partialEC_unamended_false_at_zero :
    ∃ (G : SimpleGraph (Fin 3)) (k : ℕ) (φ₀ : G.EdgeLabeling ℕ) (E₀ : Finset G.edgeSet),
      G.IsEdgeKColoring k φ₀ ∧
      (∀ i ∈ Set.Icc 1 k, ((E₀ : Set G.edgeSet) ∩ φ₀ ⁻¹' {i}).ncard ≤ 0) ∧
      ¬ ∃ φ : G.EdgeLabeling ℕ, G.IsEdgeKColoring k φ ∧
          (∀ e ∈ E₀, φ e = φ₀ e) ∧
          ∀ i ∈ Set.Icc 1 k, ∀ j ∈ Set.Icc 1 k,
            missingCount G φ i ≤ missingCount G φ j + (4 * 0 + 1) := by
  classical
  have hadj01 : pathThreeGraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hadj12 : pathThreeGraph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let φ₀ : pathThreeGraph.EdgeLabeling ℕ := EdgeLabeling.mk
    (fun u v _ ↦ if (u : ℕ) + v = 1 then 1 else 2)
    fun {u v} _ ↦ by rw [Nat.add_comm]
  have hφ₀_apply (u v : Fin 3) (h : pathThreeGraph.Adj u v) :
      φ₀ ⟨s(u, v), h⟩ = if (u : ℕ) + v = 1 then 1 else 2 :=
    EdgeLabeling.get_mk _ _ u v h
  have hφ₀_prop : pathThreeGraph.IsProperEdgeColoring φ₀ := by
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> simp [pathThreeGraph] at h₁ h₂ ⊢
    all_goals rw [hφ₀_apply, hφ₀_apply] at hcol; simp at hcol
  have hφ₀ : pathThreeGraph.IsEdgeKColoring 3 φ₀ := by
    rw [isEdgeKColoring_iff]; refine ⟨hφ₀_prop, fun e ↦ ?_⟩
    induction e with | mk p hp =>
    induction p using Sym2.ind with | _ u v =>
    change (if (u : ℕ) + v = 1 then 1 else 2) ∈ Set.Icc 1 3
    split_ifs <;> simp
  refine ⟨pathThreeGraph, 3, φ₀, ∅, hφ₀, fun _ _ ↦ by simp, ?_⟩
  rintro ⟨φ, hφ, -, hbal⟩
  let a : ℕ := φ.get 0 1 hadj01
  let b : ℕ := φ.get 1 2 hadj12
  have ha_mem : a ∈ Set.Icc 1 3 := hφ.mem_Icc ⟨s(0, 1), hadj01⟩
  have hb_mem : b ∈ Set.Icc 1 3 := hφ.mem_Icc ⟨s(1, 2), hadj12⟩
  have hab : a ≠ b := by
    intro heq
    have h01 : pathThreeGraph.Adj 1 0 := hadj01.symm
    have heq' : φ.get 1 0 h01 = φ.get 1 2 hadj12 := by
      rw [EdgeLabeling.get_comm 0 1 h01]; exact heq
    have h0eq2 := hφ.isProperEdgeColoring.eq_of_get_eq h01 hadj12 heq'
    omega
  let c : ℕ := if 1 ≠ a ∧ 1 ≠ b then 1 else if 2 ≠ a ∧ 2 ≠ b then 2 else 3
  have hc_mem : c ∈ Set.Icc 1 3 := by dsimp [c]; split_ifs <;> decide
  have hc_ne_a : c ≠ a := by
    obtain ⟨_, _⟩ := ha_mem; obtain ⟨_, _⟩ := hb_mem; dsimp [c]; split_ifs <;> omega
  have hc_ne_b : c ≠ b := by
    obtain ⟨_, _⟩ := ha_mem; obtain ⟨_, _⟩ := hb_mem; dsimp [c]; split_ifs <;> omega
  have hmiss_c : missingVertices pathThreeGraph φ c = Set.univ := by
    ext v
    simp only [mem_missingVertices, EdgeLabeling.mem_incidentColorSet_iff, Set.mem_univ, iff_true]
    rintro ⟨w, hadj, hcol⟩
    fin_cases v <;> fin_cases w
    · exact absurd hadj (by simp [pathThreeGraph])
    · exact hc_ne_a (hcol.symm.trans rfl)
    · exact absurd hadj (by simp [pathThreeGraph])
    · exact hc_ne_a (hcol.symm.trans (φ.get_comm 0 1 hadj))
    · exact absurd hadj (by simp [pathThreeGraph])
    · exact hc_ne_b (hcol.symm.trans rfl)
    · exact absurd hadj (by simp [pathThreeGraph])
    · exact hc_ne_b (hcol.symm.trans (φ.get_comm 1 2 hadj))
    · exact absurd hadj (by simp [pathThreeGraph])
  have hmiss_a : missingVertices pathThreeGraph φ a = {(2 : Fin 3)} := by
    ext v
    simp only [mem_missingVertices, EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
    fin_cases v
    · refine ⟨fun h ↦ False.elim (h ⟨1, hadj01, rfl⟩), fun h ↦ by cases h⟩
    · refine ⟨fun h ↦ False.elim (h ⟨0, hadj01.symm, φ.get_comm 0 1 hadj01.symm⟩),
        fun h ↦ by cases h⟩
    · refine ⟨fun _ ↦ rfl, fun _ ⟨w, hadj, hcol⟩ ↦ ?_⟩
      fin_cases w
      · exact absurd hadj (by simp [pathThreeGraph])
      · exact hab (hcol.symm.trans (φ.get_comm 1 2 hadj))
      · exact absurd hadj (by simp [pathThreeGraph])
  have hcnt_c : missingCount pathThreeGraph φ c = 3 := by
    rw [missingCount_def, hmiss_c, Set.ncard_univ, Nat.card_fin]
  have hcnt_a : missingCount pathThreeGraph φ a = 1 := by
    rw [missingCount_def, hmiss_a, Set.ncard_singleton]
  have := hbal c hc_mem a ha_mem
  omega

end SimplePartialEC

end Papers.arxiv_2412_05352
