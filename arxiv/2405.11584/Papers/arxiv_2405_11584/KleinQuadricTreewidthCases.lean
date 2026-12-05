module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11584.KleinQuadricHelpers
public import Papers.arxiv_2405_11584.SecantPlanePair

import Mathlib.FieldTheory.Finiteness
import Papers.arxiv_2405_11584.KleinQuadric
import Papers.arxiv_2405_11584.TreeProperties

/-!
# Case Analysis for the Treewidth of `kleinQuadricGraph`

Formalizes the three geometric cases (Case 1, Case 2.1, and Case 2.2) eliminating small balanced
separators in `kleinQuadricGraph F` from Klaus Metsch, "On the treewidth of generalized $q$-Kneser
graphs" (`arXiv:2405.11584v1`), Section 4, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.11584».case_one_aux`
* `Papers.«arxiv-2405.11584».case_two_one_aux`
* `Papers.«arxiv-2405.11584».case_two_two_aux`
-/

public section

namespace Papers.arxiv_2405_11584

open scoped LinearAlgebra.Projectivization

private lemma case_two_two_one_aux {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {T : SimpleGraph (Fin n)}
    {B : Fin n → Set (Projectivization.projectiveQuadric (kleinSixForm F))}
    {t₀ : Fin n} (hq2 : Fintype.card F = 2)
    (hTD : (kleinQuadricGraph F).IsTreeDecomposition T B)
    (hmin : ∀ ⦃x y : Fin n⦄, T.Adj x y → ¬ B x ⊆ B y)
    {π L₁ L₂ : Submodule F (Fin 6 → F)}
    {z : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hpair : IsSecantPlanePair F π L₁ L₂ z)
    (hother : B t₀ ∩ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ kleinSixPerp F π} = ∅)
    (hthis : (B t₀ ∩ ({p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ π} \ {z})).ncard ≤ 1) :
    False := by
  obtain ⟨u, v, w, huπ, hvπ, hwπ, huv, huw, hvw, huB, hvB, hwB, hnot1, hnot2, hadjuv, hadjvw⟩ :=
    exists_path_three_avoiding_bag hq2 hpair hthis
  have hpropE := (hpair.span_three_and_property_E huπ hvπ hwπ huv huw hvw hnot1 hnot2).2
  have hguv : graphBranchSet T B t₀ u = graphBranchSet T B t₀ v :=
    graphBranchSet_eq_of_adj hTD huB hvB hadjuv
  have hgvw : graphBranchSet T B t₀ v = graphBranchSet T B t₀ w :=
    graphBranchSet_eq_of_adj hTD hvB hwB hadjvw
  have hsub : B t₀ ⊆ graphBranchSet T B t₀ u := by
    intro e heB
    have he_not_perp : ¬ e.1.submodule ≤ kleinSixPerp F π := by
      intro he_perp
      have hmem : e ∈ B t₀ ∩ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
          p.1.submodule ≤ kleinSixPerp F π} := ⟨heB, he_perp⟩
      rw [hother] at hmem
      exact hmem
    have hadj_or : (kleinQuadricGraph F).Adj e u ∨ (kleinQuadricGraph F).Adj e v ∨
        (kleinQuadricGraph F).Adj e w := by
      by_contra hnone
      push Not at hnone
      exact he_not_perp ((hpropE e).mp hnone)
    rcases hadj_or with heu | hev | hew
    · exact adj_mem_graphBranchSet hTD huB heu.symm
    · rw [hguv]
      exact adj_mem_graphBranchSet hTD hvB hev.symm
    · rw [hguv, hgvw]
      exact adj_mem_graphBranchSet hTD hwB hew.symm
  obtain ⟨t, hadjt₀t, _, hBt₀t⟩ :=
    exists_adj_subset_bag_of_subset_graphBranchSet hTD huB Set.Subset.rfl hsub
  exact hmin hadjt₀t hBt₀t

private lemma case_two_two_two_aux {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {T : SimpleGraph (Fin n)}
    {B : Fin n → Set (Projectivization.projectiveQuadric (kleinSixForm F))}
    {t : Fin n} (hq2 : Fintype.card F = 2)
    (hTD : (kleinQuadricGraph F).IsTreeDecomposition T B)
    (hmin : ∀ ⦃x y : Fin n⦄, T.Adj x y → ¬ B x ⊆ B y)
    {π L₁ L₂ : Submodule F (Fin 6 → F)}
    {z : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hpair : IsSecantPlanePair F π L₁ L₂ z)
    {E : Set (Projectivization.projectiveQuadric (kleinSixForm F))}
    (hE_disj : ∀ p ∈ E, ¬ p.1.submodule ≤ π ∧ ¬ p.1.submodule ≤ kleinSixPerp F π)
    (hcard_le : ∀ x : Fin n, (B x).ncard ≤ E.ncard + 1)
    {r : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hr_mem : r ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ π} \ {z})
    (hBt_eq : B t = insert r E) :
    False := by
  obtain ⟨a₁, a₂, b₁, b₂, ha12, hb12, _, _, _, _, ha1b1, ha1b2, ha2b1, ha2b2,
    _, _, _, _, hb1_n1, hb2_n1, ha1_n2, ha2_n2, hdiff, h12, h23, h34, h41⟩ :=
    exists_fourCycle_of_isSecantPlanePair hq2 hpair
  have ha1π : a₁.1.submodule ≤ π := by
    have hm : a₁ ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
        p.1.submodule ≤ π} \ {z} := by rw [hdiff]; simp
    exact hm.1
  have ha2π : a₂.1.submodule ≤ π := by
    have hm : a₂ ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
        p.1.submodule ≤ π} \ {z} := by rw [hdiff]; simp
    exact hm.1
  have hb1π : b₁.1.submodule ≤ π := by
    have hm : b₁ ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
        p.1.submodule ≤ π} \ {z} := by rw [hdiff]; simp
    exact hm.1
  have hb2π : b₂.1.submodule ≤ π := by
    have hm : b₂ ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
        p.1.submodule ≤ π} \ {z} := by rw [hdiff]; simp
    exact hm.1
  have hcycle : ∃ v w x : Projectivization.projectiveQuadric (kleinSixForm F),
      v.1.submodule ≤ π ∧ w.1.submodule ≤ π ∧ x.1.submodule ≤ π ∧
      v ≠ r ∧ w ≠ r ∧ x ≠ r ∧ v ≠ w ∧ v ≠ x ∧ w ≠ x ∧
      ¬ (v.1.submodule ≤ L₁ ∧ w.1.submodule ≤ L₁ ∧ x.1.submodule ≤ L₁) ∧
      ¬ (v.1.submodule ≤ L₂ ∧ w.1.submodule ≤ L₂ ∧ x.1.submodule ≤ L₂) ∧
      (kleinQuadricGraph F).Adj r v ∧ (kleinQuadricGraph F).Adj v w ∧
      (kleinQuadricGraph F).Adj w x ∧ (kleinQuadricGraph F).Adj r x := by
    rw [hdiff] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl
    · exact ⟨b₁, a₂, b₂, hb1π, ha2π, hb2π, ha1b1.symm, ha12.symm, ha1b2.symm,
        ha2b1.symm, hb12, ha2b2, fun ⟨h1, _, _⟩ ↦ hb1_n1 h1, fun ⟨_, h2, _⟩ ↦ ha2_n2 h2,
        h12, h23, h34, h41.symm⟩
    · exact ⟨a₂, b₂, a₁, ha2π, hb2π, ha1π, ha2b1, hb12.symm, ha1b1,
        ha2b2, ha12.symm, ha1b2.symm, fun ⟨_, h2, _⟩ ↦ hb2_n1 h2, fun ⟨h1, _, _⟩ ↦ ha2_n2 h1,
        h23, h34, h41, h12.symm⟩
    · exact ⟨b₂, a₁, b₁, hb2π, ha1π, hb1π, ha2b2.symm, ha12, ha2b1.symm,
        ha1b2.symm, hb12.symm, ha1b1, fun ⟨h1, _, _⟩ ↦ hb2_n1 h1, fun ⟨_, h2, _⟩ ↦ ha1_n2 h2,
        h34, h41, h12, h23.symm⟩
    · exact ⟨a₁, b₁, a₂, ha1π, hb1π, ha2π, ha1b2, hb12, ha2b2,
        ha1b1, ha12, ha2b1.symm, fun ⟨_, h2, _⟩ ↦ hb1_n1 h2, fun ⟨h1, _, _⟩ ↦ ha1_n2 h1,
        h41, h12, h23, h34.symm⟩
  obtain ⟨v, w, x, hvπ, hwπ, hxπ, hvr, hwr, hxr, hvw, hvx, hwx,
    hnot1, hnot2, hrv, hvw_adj, hwx_adj, hrx⟩ := hcycle
  have hvE : v ∉ E := fun h ↦ (hE_disj v h).1 hvπ
  have hwE : w ∉ E := fun h ↦ (hE_disj w h).1 hwπ
  have hxE : x ∉ E := fun h ↦ (hE_disj x h).1 hxπ
  have hvBt : v ∉ B t := by rw [hBt_eq]; simp [hvr, hvE]
  have hwBt : w ∉ B t := by rw [hBt_eq]; simp [hwr, hwE]
  have hxBt : x ∉ B t := by rw [hBt_eq]; simp [hxr, hxE]
  have hpropE := (hpair.span_three_and_property_E hvπ hwπ hxπ hvw hvx hwx hnot1 hnot2).2
  have htvw : treeBranchSet T B t v = treeBranchSet T B t w :=
    treeBranchSet_eq_of_adj hTD hvBt hwBt hvw_adj
  have htwx : treeBranchSet T B t w = treeBranchSet T B t x :=
    treeBranchSet_eq_of_adj hTD hwBt hxBt hwx_adj
  have hgvw : graphBranchSet T B t v = graphBranchSet T B t w :=
    graphBranchSet_eq_of_adj hTD hvBt hwBt hvw_adj
  have hgwx : graphBranchSet T B t w = graphBranchSet T B t x :=
    graphBranchSet_eq_of_adj hTD hwBt hxBt hwx_adj
  have hE_branch : E ⊆ graphBranchSet T B t w := by
    intro e heE
    have hadj_or : (kleinQuadricGraph F).Adj e v ∨ (kleinQuadricGraph F).Adj e w ∨
        (kleinQuadricGraph F).Adj e x := by
      by_contra hnone
      push Not at hnone
      exact (hE_disj e heE).2 ((hpropE e).mp hnone)
    rcases hadj_or with hev | hew | hex
    · rw [← hgvw]
      exact adj_mem_graphBranchSet hTD hvBt hev.symm
    · exact adj_mem_graphBranchSet hTD hwBt hew.symm
    · rw [hgwx]
      exact adj_mem_graphBranchSet hTD hxBt hex.symm
  have hEBt : E ⊆ B t := by
    rw [hBt_eq]
    exact Set.subset_insert r E
  obtain ⟨s, hadj_ts, hs_w, hEs⟩ :=
    exists_adj_subset_bag_of_subset_graphBranchSet hTD hwBt hEBt hE_branch
  have hrBs : r ∉ B s := by
    intro hr_mem_s
    apply hmin hadj_ts
    rw [hBt_eq]
    exact Set.insert_subset_iff.mpr ⟨hr_mem_s, hEs⟩
  have hv_or_x : v ∉ B s ∨ x ∉ B s := by
    by_contra hboth
    push Not at hboth
    have hsub_s : insert v (insert x E) ⊆ B s :=
      Set.insert_subset_iff.mpr ⟨hboth.1, Set.insert_subset_iff.mpr ⟨hboth.2, hEs⟩⟩
    have hcard_s := Set.ncard_le_ncard hsub_s (Set.toFinite _)
    have hv_not_ins : v ∉ insert x E := by simp [hvx, hvE]
    rw [Set.ncard_insert_of_notMem hv_not_ins (Set.toFinite _),
      Set.ncard_insert_of_notMem hxE (Set.toFinite _)] at hcard_s
    have hle_s := hcard_le s
    omega
  have hrBt : r ∈ B t := by rw [hBt_eq]; exact Set.mem_insert r E
  rcases hv_or_x with hvBs | hxBs
  · obtain ⟨i, hri, hvi⟩ := hTD.exists_bag_of_adj hrv
    have hs_v : s ∈ treeBranchSet T B t v := htvw ▸ hs_w
    have hu_in := (mem_treeBranchSet_of_mem_bag_of_notMem_adj
      hTD hadj_ts hvBt hs_v hvBs hvi).2 r hrBt hri
    exact hrBs hu_in
  · obtain ⟨i, hri, hxi⟩ := hTD.exists_bag_of_adj hrx
    have hs_x : s ∈ treeBranchSet T B t x := htwx ▸ hs_w
    have hu_in := (mem_treeBranchSet_of_mem_bag_of_notMem_adj
      hTD hadj_ts hxBt hs_x hxBs hxi).2 r hrBt hri
    exact hrBs hu_in

/-- Case 1 elimination: a balanced separator complement $Y$ of size at least $q^2 + q + 2$
cannot contain a triangle in `kleinQuadricGraph F`. -/
theorem case_one_aux {F : Type*} [Field F] [Fintype F]
    {Y : Set (Projectivization.projectiveQuadric (kleinSixForm F))}
    (hY_ge : Fintype.card F ^ 2 + Fintype.card F + 2 ≤ Y.ncard)
    (hPbal : ∀ C : ((kleinQuadricGraph F).induce Y).ConnectedComponent,
      2 * Nat.card ↥C ≤ Y.ncard)
    {u₁ u₂ u₃ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hu₁Y : u₁ ∈ Y) (hu₂Y : u₂ ∈ Y) (hu₃Y : u₃ ∈ Y)
    (h12 : (kleinQuadricGraph F).Adj u₁ u₂) (h13 : (kleinQuadricGraph F).Adj u₁ u₃)
    (h23 : (kleinQuadricGraph F).Adj u₂ u₃) : False := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  let C₁ : ((kleinQuadricGraph F).induce Y).ConnectedComponent :=
    ((kleinQuadricGraph F).induce Y).connectedComponentMk ⟨u₁, hu₁Y⟩
  set X₁ : Set (Projectivization.projectiveQuadric (kleinSixForm F)) := Subtype.val '' C₁.supp
  have hX₁_sub : X₁ ⊆ Y := by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩
    exact hx
  have hu₁X : u₁ ∈ X₁ := ⟨⟨u₁, hu₁Y⟩, rfl, rfl⟩
  have hu₂X : u₂ ∈ X₁ := by
    have hadj_ind : ((kleinQuadricGraph F).induce Y).Adj ⟨u₁, hu₁Y⟩ ⟨u₂, hu₂Y⟩ := h12
    exact ⟨⟨u₂, hu₂Y⟩, SimpleGraph.ConnectedComponent.eq.mpr hadj_ind.reachable.symm, rfl⟩
  have hu₃X : u₃ ∈ X₁ := by
    have hadj_ind : ((kleinQuadricGraph F).induce Y).Adj ⟨u₁, hu₁Y⟩ ⟨u₃, hu₃Y⟩ := h13
    exact ⟨⟨u₃, hu₃Y⟩, SimpleGraph.ConnectedComponent.eq.mpr hadj_ind.reachable.symm, rfl⟩
  have hsub_perp : Y \ X₁ ⊆ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ kleinSixPerp F (u₁.1.submodule ⊔ u₂.1.submodule ⊔ u₃.1.submodule)} := by
    rintro y ⟨hyY, hyX₁⟩
    have hnot_adj : ∀ u ∈ X₁, ¬ (kleinQuadricGraph F).Adj u y := by
      rintro u ⟨⟨u', hu'Y⟩, hu'C, rfl⟩ hadj_uy
      apply hyX₁
      refine ⟨⟨y, hyY⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu'C ⊢
      have hadj_ind : ((kleinQuadricGraph F).induce Y).Adj ⟨u', hu'Y⟩ ⟨y, hyY⟩ := hadj_uy
      rw [← hu'C, SimpleGraph.ConnectedComponent.eq]
      exact hadj_ind.reachable.symm
    have hp1 : y.1.submodule ≤ kleinSixPerp F u₁.1.submodule :=
      (arePolarOrthogonal_kleinSixForm_iff_le_kleinSixPerp u₁.1 y.1).mp
        (by simpa [kleinQuadricGraph_adj] using hnot_adj u₁ hu₁X)
    have hp2 : y.1.submodule ≤ kleinSixPerp F u₂.1.submodule :=
      (arePolarOrthogonal_kleinSixForm_iff_le_kleinSixPerp u₂.1 y.1).mp
        (by simpa [kleinQuadricGraph_adj] using hnot_adj u₂ hu₂X)
    have hp3 : y.1.submodule ≤ kleinSixPerp F u₃.1.submodule :=
      (arePolarOrthogonal_kleinSixForm_iff_le_kleinSixPerp u₃.1 y.1).mp
        (by simpa [kleinQuadricGraph_adj] using hnot_adj u₃ hu₃X)
    rw [kleinSixPerp_sup, kleinSixPerp_sup]
    exact le_inf (le_inf hp1 hp2) hp3
  have hcard_le := (Set.ncard_le_ncard hsub_perp (Set.toFinite _)).trans
    (ncard_common_perp_le_of_three_pairwise_adj h12 h13 h23)
  have hX₁_card : 2 * X₁.ncard ≤ Y.ncard := by
    have hc := hPbal C₁
    rw [← C₁.ncard_supp, ← Set.ncard_image_of_injective C₁.supp Subtype.coe_injective] at hc
    exact hc
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hX₁_sub (Set.toFinite _)
  have hgt_mul := two_mul_add_one_lt_sq_add_add_two hq1
  omega

/-- Case 2.1 elimination: if $Y \setminus X$ spans the full $4$-space perpendicular to a secant
line and is triangle-free, then the $Q^+(3, q)$ ruling-pair rigidity contradicts balance. -/
theorem case_two_one_aux {F : Type*} [Field F] [Fintype F]
    {Y X : Set (Projectivization.projectiveQuadric (kleinSixForm F))}
    {v₁ v₂ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hadj₁₂ : (kleinQuadricGraph F).Adj v₁ v₂)
    (hY_ge : Fintype.card F ^ 2 + Fintype.card F + 2 ≤ Y.ncard)
    (hX_sub : X ⊆ Y) (hX_pair : X ⊆ {v₁, v₂})
    (hX_bal : 2 * X.ncard ≤ Y.ncard)
    (hPbal : ∀ C : ((kleinQuadricGraph F).induce Y).ConnectedComponent,
      2 * Nat.card ↥C ≤ Y.ncard)
    (hYX_W : ∀ y ∈ Y \ X,
      y.1.submodule ≤ kleinSixPerp F (v₁.1.submodule ⊔ v₂.1.submodule))
    (hno3_YX : ∀ u ∈ Y \ X, ∀ v ∈ Y \ X, ∀ w ∈ Y \ X,
      ¬ ((kleinQuadricGraph F).Adj u v ∧ (kleinQuadricGraph F).Adj u w ∧
        (kleinQuadricGraph F).Adj v w)) :
    False := by
  let q : ℕ := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hX_card_le : X.ncard ≤ 2 :=
    (Set.ncard_le_ncard hX_pair (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have hYX_le : (Y \ X).ncard ≤ 2 * (q + 1) :=
    ncard_secantPerp_le_of_no_three_pairwise_adj hadj₁₂ hYX_W hno3_YX
  have hX_add_YX := Set.ncard_sdiff_add_ncard_of_subset hX_sub (Set.toFinite _)
  change q ^ 2 + q + 2 ≤ Y.ncard at hY_ge
  have hq2 : q = 2 := eq_two_of_sq_add_two_le_two_mul_add_four hq1 (by omega)
  have hY_eq8 : Y.ncard = 8 := by
    rw [hq2] at hY_ge hYX_le
    omega
  have hYX_eq6 : (Y \ X).ncard = 6 := by
    have h1 : (Y \ X).ncard ≤ 2 * (2 + 1) := hq2 ▸ hYX_le
    omega
  let W := kleinSixPerp F (v₁.1.submodule ⊔ v₂.1.submodule)
  let e := secantPerpSegreEquiv hadj₁₂
  let Ysub : Set {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ W} :=
    {p | p.1 ∈ Y \ X}
  have hcard_Ysub : (Y \ X).ncard = Ysub.ncard :=
    Set.ncard_congr (fun p hp ↦ ⟨p, hYX_W p hp⟩) (fun _ hp ↦ hp)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun r hr ↦ ⟨r.1, hr, Subtype.ext rfl⟩)
  let S3 : Set (Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric F)) :=
    (QuadraticForm.kleinSegreEquiv F) '' (e.symm '' Ysub)
  have hcard_S3 : Ysub.ncard = S3.ncard := by
    rw [← Set.ncard_image_of_injective Ysub e.symm.injective,
      ← Set.ncard_image_of_injective (e.symm '' Ysub)
        (QuadraticForm.kleinSegreEquiv F).injective]
  have hno3_S3 : ∀ p₁ ∈ S3, ∀ p₂ ∈ S3, ∀ p₃ ∈ S3,
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₁.1 p₂.1 ∨
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₁.1 p₃.1 ∨
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₂.1 p₃.1 := by
    rintro p₁ ⟨x₁, ⟨px₁, hpx₁, rfl⟩, rfl⟩ p₂ ⟨x₂, ⟨px₂, hpx₂, rfl⟩, rfl⟩
      p₃ ⟨x₃, ⟨px₃, hpx₃, rfl⟩, rfl⟩
    have h := hno3_YX px₁.1 hpx₁ px₂.1 hpx₂ px₃.1 hpx₃
    have h1' : e (e.symm px₁) = px₁ := e.apply_symm_apply px₁
    have h2' : e (e.symm px₂) = px₂ := e.apply_symm_apply px₂
    have h3' : e (e.symm px₃) = px₃ := e.apply_symm_apply px₃
    rw [← h1', ← h2', ← h3'] at h
    dsimp only [e] at h
    simp only [secantPerpSegreEquiv_adj_iff] at h
    rw [← QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm _,
      ← QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm _,
      ← QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm _,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← Prod.eta (e.symm px₁), ← Prod.eta (e.symm px₂), ← Prod.eta (e.symm px₃),
      QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff,
      QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff,
      QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff]
    tauto
  have hS3_card : S3.ncard = 2 * (q + 1) := by rw [← hcard_S3, ← hcard_Ysub, hYX_eq6, hq2]
  let L := ℙ F (Fin 2 → F)
  have hL_card : 3 ≤ Nat.card L := by
    rw [natCard_proj_eq_add_one F (Fin 2 → F) (Module.finrank_fin_fun F)]
    omega
  let G_prod : SimpleGraph (L × L) := (kleinQuadricGraph F).comap (fun x ↦ (e x).1)
  have hadj_prod : ∀ x y : L × L, G_prod.Adj x y ↔ x.1 ≠ y.1 ∧ x.2 ≠ y.2 := fun x y ↦
    secantPerpSegreEquiv_adj_iff hadj₁₂ x y
  let S_prod : Set (L × L) := e.symm '' Ysub
  have hS_prod_mem : ∀ x : L × L,
      x ∈ S_prod ↔ (QuadraticForm.kleinSegreEquiv F) x ∈ S3 := fun x ↦ by
    simp only [S3, S_prod, Set.mem_image, (QuadraticForm.kleinSegreEquiv F).injective.eq_iff,
      exists_eq_right]
  have hconn_prod : (G_prod.induce S_prod).Connected := by
    have hS3_card' : S3.ncard = 2 * (Nat.card F + 1) := by
      rw [Nat.card_eq_fintype_card]
      exact hS3_card
    rcases (ncard_kleinQuadric_three_eq_iff_of_no_three_pairwise_adj hno3_S3).mp hS3_card' with
        ⟨a₁, a₂, ha12, hiff⟩ | ⟨b₁, b₂, hb12, hiff⟩
    · refine connected_ruling_pair_left hL_card hadj_prod ha12 fun x ↦ ?_
      rw [hS_prod_mem, hiff, Equiv.symm_apply_apply]
    · refine connected_ruling_pair_right hL_card hadj_prod hb12 fun x ↦ ?_
      rw [hS_prod_mem, hiff, Equiv.symm_apply_apply]
  let iso_ind : (G_prod.induce S_prod) ≃g ((kleinQuadricGraph F).induce (Y \ X)) :=
    { toFun := fun x ↦ ⟨(e x.1).1, by
        rcases x.2 with ⟨px, hpx, hx⟩
        rw [← hx, e.apply_symm_apply]
        exact hpx⟩
      invFun := fun y ↦ ⟨e.symm ⟨y.1, hYX_W y.1 y.2⟩,
        Set.mem_image_of_mem e.symm (show ⟨y.1, hYX_W y.1 y.2⟩ ∈ Ysub from y.2)⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp)
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hconn_YX : ((kleinQuadricGraph F).induce (Y \ X)).Connected :=
    iso_ind.connected_iff.mp hconn_prod
  obtain ⟨y₀⟩ := hconn_YX.nonempty
  let C' : ((kleinQuadricGraph F).induce Y).ConnectedComponent :=
    ((kleinQuadricGraph F).induce Y).connectedComponentMk ⟨y₀.1, y₀.2.1⟩
  have hYX_sub_C' : Y \ X ⊆ Subtype.val '' C'.supp := by
    intro y hy
    refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    obtain ⟨w⟩ := hconn_YX.preconnected ⟨y, hy⟩ y₀
    let f_hom : ((kleinQuadricGraph F).induce (Y \ X)) →g ((kleinQuadricGraph F).induce Y) :=
      { toFun := fun u ↦ ⟨u.1, u.2.1⟩, map_rel' := fun h ↦ h }
    exact ⟨w.map f_hom⟩
  have hC'_le : 2 * Nat.card ↥C' ≤ Y.ncard := hPbal C'
  have hle6 : (Y \ X).ncard ≤ Nat.card ↥C' :=
    (Set.ncard_le_ncard hYX_sub_C' (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_image_of_injective _ Subtype.coe_injective, C'.ncard_supp])
  omega

/-- Case 2.2 elimination: if $Y$ is covered by a dual pair of secant plane pairs $\pi$ and
$\pi^\perp$, then minimal tree-decomposition branch propagation yields a contradiction. -/
theorem case_two_two_aux {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {T : SimpleGraph (Fin n)}
    {B : Fin n → Set (Projectivization.projectiveQuadric (kleinSixForm F))}
    {t₀ : Fin n}
    {Y : Set (Projectivization.projectiveQuadric (kleinSixForm F))}
    (hTD : (kleinQuadricGraph F).IsTreeDecomposition T B)
    (hcard_le : ∀ x : Fin n, (B x).ncard ≤ (kleinQuadricGraph F).treewidth + 1)
    (hmin : ∀ ⦃x y : Fin n⦄, T.Adj x y → ¬ B x ⊆ B y)
    (hBc_sub_Y : (B t₀)ᶜ ⊆ Y)
    (htw_bound : (kleinQuadricGraph F).treewidth + 1 +
      (Fintype.card F ^ 2 + Fintype.card F + 2) ≤
      (Projectivization.projectiveQuadric (kleinSixForm F)).ncard)
    (hY_ge : Fintype.card F ^ 2 + Fintype.card F + 2 ≤ Y.ncard)
    {π L₁ L₂ M₁ M₂ : Submodule F (Fin 6 → F)}
    {z : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hinter : π ⊓ kleinSixPerp F π = z.1.submodule)
    (hpair_π : IsSecantPlanePair F π L₁ L₂ z)
    (hpair_perp : IsSecantPlanePair F (kleinSixPerp F π) M₁ M₂ z)
    (hY_sub : Y ⊆ {p | p.1.submodule ≤ π} ∪ {p | p.1.submodule ≤ kleinSixPerp F π}) :
    False := by
  let q : ℕ := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  let Qπ : Set (Projectivization.projectiveQuadric (kleinSixForm F)) :=
    {p | p.1.submodule ≤ π}
  let Qπp : Set (Projectivization.projectiveQuadric (kleinSixForm F)) :=
    {p | p.1.submodule ≤ kleinSixPerp F π}
  let Ybar : Set (Projectivization.projectiveQuadric (kleinSixForm F)) := Qπ ∪ Qπp
  have hinter_Q : Qπ ∩ Qπp = {z} := by
    ext p
    simp only [Qπ, Qπp, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      ← le_inf_iff, hinter]
    exact ⟨fun h ↦ Subtype.ext (eq_of_submodule_le h), fun h ↦ h ▸ le_rfl⟩
  have hQπ_card : Qπ.ncard = 2 * q + 1 := hpair_π.ncard_eq
  have hQπp_card : Qπp.ncard = 2 * q + 1 := hpair_perp.ncard_eq
  have hYbar_card : Ybar.ncard = 4 * q + 1 := by
    have h := Set.ncard_union_add_ncard_inter Qπ Qπp (Set.toFinite _) (Set.toFinite _)
    rw [hinter_Q, Set.ncard_singleton, hQπ_card, hQπp_card] at h
    change Ybar.ncard + 1 = 2 * q + 1 + (2 * q + 1) at h
    omega
  have hY_le_Ybar : Y.ncard ≤ Ybar.ncard := Set.ncard_le_ncard hY_sub (Set.toFinite _)
  change q ^ 2 + q + 2 ≤ Y.ncard at hY_ge
  have hq2 : q = 2 := eq_two_of_sq_add_two_le_four_mul_add_one hq1 (by omega)
  have hYbar_9 : Ybar.ncard = 9 := by rw [hYbar_card, hq2]
  have hBc_sub_Ybar : (B t₀)ᶜ ⊆ Ybar := hBc_sub_Y.trans hY_sub
  have hBt₀_card : (B t₀).ncard + (B t₀)ᶜ.ncard =
      (Projectivization.projectiveQuadric (kleinSixForm F)).ncard := by
    rw [← Nat.card_coe_set_eq (Projectivization.projectiveQuadric (kleinSixForm F))]
    exact Set.ncard_add_ncard_compl (B t₀)
  have htw8 : (kleinQuadricGraph F).treewidth + 1 + 8 ≤
      (Projectivization.projectiveQuadric (kleinSixForm F)).ncard := by
    change (kleinQuadricGraph F).treewidth + 1 + (q ^ 2 + q + 2) ≤ _ at htw_bound
    rw [hq2] at htw_bound
    exact htw_bound
  have hBc_ge8 : 8 ≤ (B t₀)ᶜ.ncard := by
    have h := hcard_le t₀
    omega
  have hBt₀_inter_Ybar : (B t₀ ∩ Ybar).ncard ≤ 1 := by
    have hdiff_eq : Ybar \ (B t₀)ᶜ = B t₀ ∩ Ybar := by
      ext v
      simp only [Set.mem_sdiff, Set.mem_compl_iff, not_not, Set.mem_inter_iff, and_comm]
    have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hBc_sub_Ybar (Set.toFinite _)
    rw [hdiff_eq, hYbar_9] at hsdiff
    omega
  by_cases hz_mem : z ∈ B t₀
  · have hBc_sub_z : (B t₀)ᶜ ⊆ Ybar \ {z} := fun v hv ↦
      ⟨hBc_sub_Ybar hv, fun h ↦ hv (h ▸ hz_mem)⟩
    have hz_Ybar : z ∈ Ybar := by
      have hz_inter : z ∈ Qπ ∩ Qπp := by rw [hinter_Q]; rfl
      exact Or.inl hz_inter.1
    have hYbar_z_card : (Ybar \ {z}).ncard = 8 := by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hz_Ybar)
        (Set.toFinite Ybar)
      rw [Set.ncard_singleton, hYbar_9] at hadd
      omega
    have hBc_eq : (B t₀)ᶜ = Ybar \ {z} :=
      Set.eq_of_subset_of_ncard_le hBc_sub_z (by omega) (Set.toFinite _)
    let E : Set (Projectivization.projectiveQuadric (kleinSixForm F)) := B t₀ \ {z}
    have hE_eq_compl : E = Ybarᶜ := by
      ext v
      have hvBc : v ∉ B t₀ ↔ v ∈ Ybar ∧ v ≠ z := by
        rw [← Set.mem_compl_iff, hBc_eq]
        rfl
      simp only [E, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff]
      refine ⟨fun ⟨hvB, hvz⟩ hvY ↦ hvBc.mpr ⟨hvY, hvz⟩ hvB, fun hvY ↦ ?_⟩
      refine ⟨?_, fun hvz ↦ hvY (hvz ▸ hz_Ybar)⟩
      by_contra hvB
      exact hvY (hvBc.mp hvB).1
    have hBt₀_eq : B t₀ = insert z E := by
      ext v
      simp only [E, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hvz : v = z
      · subst hvz; simp [hz_mem]
      · simp [hvz]
    have hz_not_E : z ∉ E := fun h ↦ h.2 rfl
    have hBt₀_ncard : (B t₀).ncard = E.ncard + 1 := by
      rw [hBt₀_eq, Set.ncard_insert_of_notMem hz_not_E (Set.toFinite _)]
    have hBc_card8 : (B t₀)ᶜ.ncard = 8 := by rw [hBc_eq, hYbar_z_card]
    have hcard_le' : ∀ x : Fin n, (B x).ncard ≤ E.ncard + 1 := fun x ↦ by
      have h := hcard_le x
      omega
    have hE_disj : ∀ p ∈ E, ¬ p.1.submodule ≤ π ∧ ¬ p.1.submodule ≤ kleinSixPerp F π := by
      intro p hp
      rw [hE_eq_compl] at hp
      exact ⟨fun h1 ↦ hp (Or.inl h1), fun h2 ↦ hp (Or.inr h2)⟩
    obtain ⟨a₁', a₂', b₁', b₂', ha12', _, _, _, _, _, ha1b1', _, ha2b1', _,
      _, _, _, _, hb1_n1', _, ha1_n2', _, hdiff', h12', h23', _, _⟩ :=
      exists_fourCycle_of_isSecantPlanePair hq2 hpair_π
    have ha1'_π : a₁'.1.submodule ≤ π := (hdiff' ▸ Set.mem_insert a₁' _ : a₁' ∈ Qπ \ {z}).1
    have ha2'_π : a₂'.1.submodule ≤ π := (hdiff' ▸ by simp : a₂' ∈ Qπ \ {z}).1
    have hb1'_π : b₁'.1.submodule ≤ π := (hdiff' ▸ by simp : b₁' ∈ Qπ \ {z}).1
    have h_not_Bt₀ : ∀ p ∈ Qπ \ {z}, p ∉ B t₀ := fun p hp hpB ↦ by
      have hpc : p ∈ (B t₀)ᶜ := by rw [hBc_eq]; exact ⟨Or.inl hp.1, hp.2⟩
      exact hpc hpB
    have ha1'Bt₀ := h_not_Bt₀ a₁' (hdiff' ▸ Set.mem_insert a₁' _)
    have hb1'Bt₀ := h_not_Bt₀ b₁' (hdiff' ▸ by simp)
    have ha2'Bt₀ := h_not_Bt₀ a₂' (hdiff' ▸ by simp)
    have hpropE_π :=
      (hpair_π.span_three_and_property_E ha1'_π hb1'_π ha2'_π ha1b1' ha12' ha2b1'.symm
        (fun ⟨_, h2, _⟩ ↦ hb1_n1' h2) (fun ⟨h1, _, _⟩ ↦ ha1_n2' h1)).2
    have hg12 : graphBranchSet T B t₀ a₁' = graphBranchSet T B t₀ b₁' :=
      graphBranchSet_eq_of_adj hTD ha1'Bt₀ hb1'Bt₀ h12'
    have hg23 : graphBranchSet T B t₀ b₁' = graphBranchSet T B t₀ a₂' :=
      graphBranchSet_eq_of_adj hTD hb1'Bt₀ ha2'Bt₀ h23'
    have hE_branch0 : E ⊆ graphBranchSet T B t₀ a₁' := by
      intro e heE
      have hadj_or : (kleinQuadricGraph F).Adj e a₁' ∨ (kleinQuadricGraph F).Adj e b₁' ∨
          (kleinQuadricGraph F).Adj e a₂' := by
        by_contra hnone
        push Not at hnone
        exact (hE_disj e heE).2 ((hpropE_π e).mp hnone)
      rcases hadj_or with h1 | h2 | h3
      · exact adj_mem_graphBranchSet hTD ha1'Bt₀ h1.symm
      · rw [hg12]; exact adj_mem_graphBranchSet hTD hb1'Bt₀ h2.symm
      · rw [hg12, hg23]; exact adj_mem_graphBranchSet hTD ha2'Bt₀ h3.symm
    have hEt₀ : E ⊆ B t₀ := Set.sdiff_subset
    obtain ⟨t, hadjt₀t, _, hEt⟩ :=
      exists_adj_subset_bag_of_subset_graphBranchSet hTD ha1'Bt₀ hEt₀ hE_branch0
    have hz_not_Bt : z ∉ B t := fun hzBt ↦ hmin hadjt₀t <| by
      rw [hBt₀_eq]
      exact Set.insert_subset_iff.mpr ⟨hzBt, hEt⟩
    have hBt_ne_E : B t ≠ E := fun h ↦ hmin hadjt₀t.symm (h ▸ hEt₀)
    have hex_r : ∃ r ∈ B t, r ∉ E := by
      by_contra hnone
      push Not at hnone
      exact hBt_ne_E (Set.Subset.antisymm hnone hEt)
    obtain ⟨r, hrBt, hrE⟩ := hex_r
    have hBt_eq : B t = insert r E := by
      refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset_iff.mpr ⟨hrBt, hEt⟩) ?_
        (Set.toFinite _)).symm
      rw [Set.ncard_insert_of_notMem hrE (Set.toFinite _)]
      exact hcard_le' t
    have hr_Ybar : r ∈ Ybar \ {z} := by
      rw [hE_eq_compl, Set.mem_compl_iff, not_not] at hrE
      exact ⟨hrE, fun h ↦ hz_not_Bt (h ▸ hrBt)⟩
    rcases hr_Ybar.1 with hr_π | hr_πp
    · exact case_two_two_two_aux hq2 hTD hmin hpair_π hE_disj hcard_le'
        ⟨hr_π, hr_Ybar.2⟩ hBt_eq
    · have hE_disj' : ∀ p ∈ E,
          ¬ p.1.submodule ≤ kleinSixPerp F π ∧
          ¬ p.1.submodule ≤ kleinSixPerp F (kleinSixPerp F π) := fun p hp ↦ by
        rw [kleinSixPerp_kleinSixPerp]
        exact ⟨(hE_disj p hp).2, (hE_disj p hp).1⟩
      exact case_two_two_two_aux hq2 hTD hmin hpair_perp hE_disj' hcard_le'
        ⟨hr_πp, hr_Ybar.2⟩ hBt_eq
  · by_cases hC2_empty : B t₀ ∩ (Qπp \ {z}) = ∅
    · have hother : B t₀ ∩ Qπp = ∅ := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hpB hpQ
        have hpz : p ≠ z := fun h ↦ hz_mem (h ▸ hpB)
        have hmem : p ∈ B t₀ ∩ (Qπp \ {z}) := ⟨hpB, hpQ, hpz⟩
        rw [hC2_empty] at hmem
        exact hmem
      have hthis : (B t₀ ∩ (Qπ \ {z})).ncard ≤ 1 :=
        (Set.ncard_le_ncard (Set.inter_subset_inter_right _
          (Set.sdiff_subset.trans Set.subset_union_left)) (Set.toFinite _)).trans
          hBt₀_inter_Ybar
      exact case_two_two_one_aux hq2 hTD hmin hpair_π hother hthis
    · obtain ⟨b₂, hb₂B, hb₂Q, hb₂z⟩ := Set.nonempty_iff_ne_empty.mpr hC2_empty
      have hC1_empty : B t₀ ∩ (Qπ \ {z}) = ∅ := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro hpB ⟨hpQ, hpz⟩
        have hne_pb₂ : p ≠ b₂ := fun h ↦ by
          have hmem : b₂ ∈ Qπ ∩ Qπp := ⟨h ▸ hpQ, hb₂Q⟩
          rw [hinter_Q, Set.mem_singleton_iff] at hmem
          exact hb₂z hmem
        have hsub2 : ({p, b₂} : Set (Projectivization.projectiveQuadric (kleinSixForm F))) ⊆
            B t₀ ∩ Ybar := by
          intro r hr
          rcases hr with rfl | rfl
          · exact ⟨hpB, Or.inl hpQ⟩
          · exact ⟨hb₂B, Or.inr hb₂Q⟩
        have hcard := Set.ncard_le_ncard hsub2 (Set.toFinite _)
        rw [Set.ncard_pair hne_pb₂] at hcard
        omega
      have hother : B t₀ ∩ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
          p.1.submodule ≤ kleinSixPerp F (kleinSixPerp F π)} = ∅ := by
        rw [kleinSixPerp_kleinSixPerp]
        ext p
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hpB hpQ
        have hpz : p ≠ z := fun h ↦ hz_mem (h ▸ hpB)
        have hmem : p ∈ B t₀ ∩ (Qπ \ {z}) := ⟨hpB, hpQ, hpz⟩
        rw [hC1_empty] at hmem
        exact hmem
      have hthis : (B t₀ ∩ (Qπp \ {z})).ncard ≤ 1 :=
        (Set.ncard_le_ncard (Set.inter_subset_inter_right _
          (Set.sdiff_subset.trans Set.subset_union_right)) (Set.toFinite _)).trans
          hBt₀_inter_Ybar
      exact case_two_two_one_aux hq2 hTD hmin hpair_perp hother hthis

end Papers.arxiv_2405_11584
