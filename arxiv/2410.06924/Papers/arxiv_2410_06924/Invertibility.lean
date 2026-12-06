module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfie Davies, Vishal Yadav, "Invertibility
   in the Misère Multiverse", arXiv:2410.06924v1, https://arxiv.org/abs/2410.06924, DOI:
   https://doi.org/10.37236/13504. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06924.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Invertibility, Conjugate Property, and Universe Characterizations (`arXiv:2410.06924`)

Preliminaries and Section 3 of Davies & Yadav, *"Invertibility in the Misère Multiverse"*
(`arXiv:2410.06924`, DOI `10.37236/13504`), under standard Lean axioms:
- `prop:comp-implies`, `prop:maint+strong-implies`: `prop_comp_implies`,
  `prop_maint_strong_implies`.
- `lem:tech`, `thm:conjugate-property`: `lem_tech`, `lem_tech_right`,
  `isConjInvertible_hat_of_invertible`, `thm_conjugate_property`.
- Integer monoid $\mathcal{S} / {\equiv_{\mathcal{S}}} \cong \mathbb{Z}$: `intGame`, `intMonoid`,
  `isGameMonoid_intMonoid`, `monoidQuotIntMonoidEquiv`, `hasConjugateProperty_intMonoid`,
  `not_isDicoticClosedSet_intMonoid`.
- `thm:invertibility-characterisation` and $\mathcal{D}^\times$:
  `thm_invertibility_characterisation`, `thm_dicot_invertible` (for $\mathcal{E}^\times$, see
  `Papers/arxiv-2410.06924/DeadEnding.lean`).
-/

public section

namespace Papers.arxiv_2410_06924

open SetTheory SetTheory.AugGame

/-! ### 1. Preliminaries Propositions and Private Helpers -/

private theorem outcome_le_iff {G H : AugGame} : G.outcome ≤ H.outcome ↔
    (G.winsLeft → H.winsLeft) ∧ (H.winsRight → G.winsRight) := by
  rw [outcome_le_outcome_iff, outcomeL_le_outcomeL_iff, outcomeR_le_outcomeR_iff]
private theorem isLeftEndLike_iff {G : AugGame} :
    G.IsLeftEndLike ↔ G.leftOpts = ∅ ∨ G.hasLeftTomb = true := isLeftEndLike_iff_empty_or_tomb G
private theorem isRightEndLike_iff {G : AugGame} : G.IsRightEndLike ↔
    G.rightOpts = ∅ ∨ G.hasRightTomb = true := isRightEndLike_iff_empty_or_tomb G
private theorem outcome_wins_iff {G : AugGame} :
    (G.outcome = .L ↔ G.winsLeft ∧ ¬ G.winsRight) ∧
    (G.outcome = .R ↔ ¬ G.winsLeft ∧ G.winsRight) ∧
    (G.outcome = .N ↔ G.winsLeft ∧ G.winsRight) ∧
    (G.outcome = .P ↔ ¬ G.winsLeft ∧ ¬ G.winsRight) := by
  have h1 := @outcome_le_iff 0 G; have h2 := @outcome_le_iff G 0; rw [outcome_zero] at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases h : G.outcome <;>
    simp [h, winsLeft_zero, winsRight_zero] at h1 h2 ⊢ <;> tauto
private theorem mem_leftOpts_add_left {G H x : AugGame} (hx : x ∈ G.leftOpts) :
    x + H ∈ (G + H).leftOpts :=
  leftOpts_add G H ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
private theorem mem_leftOpts_add_right {G H x : AugGame} (hx : x ∈ H.leftOpts) :
    G + x ∈ (G + H).leftOpts :=
  leftOpts_add G H ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
private theorem mem_rightOpts_add_left {G H y : AugGame} (hy : y ∈ G.rightOpts) :
    y + H ∈ (G + H).rightOpts :=
  rightOpts_add G H ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
private theorem mem_rightOpts_add_right {G H y : AugGame} (hy : y ∈ H.rightOpts) :
    G + y ∈ (G + H).rightOpts :=
  rightOpts_add G H ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
private theorem mem_leftOpts_add {G H u : AugGame} : u ∈ (G + H).leftOpts ↔
    (∃ a ∈ G.leftOpts, u = a + H) ∨ (∃ b ∈ H.leftOpts, u = G + b) := by
  simp only [leftOpts_add, Finset.mem_union, Finset.mem_image, eq_comm]
private theorem mem_rightOpts_add {G H u : AugGame} : u ∈ (G + H).rightOpts ↔
    (∃ a ∈ G.rightOpts, u = a + H) ∨ (∃ b ∈ H.rightOpts, u = G + b) := by
  simp only [rightOpts_add, Finset.mem_union, Finset.mem_image, eq_comm]
private theorem winsLeft_of_opt {G x : AugGame} (hx : x ∈ G.leftOpts) (hn : ¬ x.winsRight) :
    G.winsLeft := winsLeft_iff.mpr (Or.inr ⟨x, hx, hn⟩)
private theorem winsRight_of_opt {G y : AugGame} (hy : y ∈ G.rightOpts) (hn : ¬ y.winsLeft) :
    G.winsRight := winsRight_iff.mpr (Or.inr ⟨y, hy, hn⟩)
private theorem not_winsLeft_iff {G : AugGame} : ¬ G.winsLeft ↔
    ¬ G.IsLeftEndLike ∧ ∀ x ∈ G.leftOpts, x.winsRight := by rw [winsLeft_iff]; push Not; rfl
private theorem not_winsRight_iff {G : AugGame} : ¬ G.winsRight ↔
    ¬ G.IsRightEndLike ∧ ∀ y ∈ G.rightOpts, y.winsLeft := by rw [winsRight_iff]; push Not; rfl
private theorem not_isLeftEndLike_of_plain {G : AugGame} (hP : G.IsPlain) :
    ¬ G.IsLeftEndLike ↔ G.leftOpts.Nonempty := by
  rw [isLeftEndLike_iff, (isPlain_iff.mp hP).1, Finset.nonempty_iff_ne_empty]; simp
private theorem not_isRightEndLike_of_plain {G : AugGame} (hP : G.IsPlain) :
    ¬ G.IsRightEndLike ↔ G.rightOpts.Nonempty := by
  rw [isRightEndLike_iff, (isPlain_iff.mp hP).2.1, Finset.nonempty_iff_ne_empty]; simp
private theorem conj_nsmul (G : AugGame) : ∀ n : ℕ, conj (n • G) = n • conj G
  | 0 => by simp | n + 1 => by simp [succ_nsmul, conj_add, conj_nsmul G n]
private theorem eq_zero_of_plain_opts {G : AugGame} (hP : G.IsPlain) (hL : G.leftOpts = ∅)
    (hR : G.rightOpts = ∅) : G = 0 := AugGame.ext (hL.trans leftOpts_zero.symm)
  (hR.trans rightOpts_zero.symm) ((isPlain_iff.mp hP).1.trans hasLeftTomb_zero.symm)
  ((isPlain_iff.mp hP).2.1.trans hasRightTomb_zero.symm)
private theorem conj_add_conj_self (G : AugGame) : conj (G + conj G) = G + conj G := by
  rw [conj_add, conj_conj, add_comm]
theorem misereEquiv_of_symm_le {A : Set AugGame} (hConj : IsConjClosedSet A)
    {G : AugGame} (hc : conj G = G) (h : MisereLE A G 0) : MisereEquiv A G 0 :=
  ⟨h, by have h1 := (misereLE_conj_iff hConj).mpr h; rwa [conj_zero, hc] at h1⟩
theorem add_conj_congr_equiv {U : MisereUniverse} {G H : AugGame} (hG : HasExpansion U G)
    (hH : HasExpansion U H) (hEq : MisereEquiv U G H) :
    MisereEquiv U (G + conj G) (H + conj H) := by
  have h1 := hasExpansion_add_congr hG hH hG.conj hEq
  have h2 :=
    hasExpansion_add_congr hG.conj hH.conj hH ((misereEquiv_conj_iff U.conjClosed).mpr hEq)
  rw [add_comm (conj G) H, add_comm (conj H) H] at h2; exact misereEquiv_trans h1 h2

/-- **Comparison Theorem Proviso (`prop:comp-implies`)**. -/
theorem prop_comp_implies (A : Set AugGame) {G H : AugGame} (h : MisereLE A G H) :
    (H.IsLeftEndLike → IsLeftStrong A G) ∧ (G.IsRightEndLike → IsRightStrong A H) :=
  ⟨fun hHL ↦ isLeftStrong_of_misereLE h hHL, fun hGR ↦ isRightStrong_of_misereLE h hGR⟩

/-- **Maintenance + Strength Comparison (`prop:maint+strong-implies`)**. -/
theorem prop_maint_strong_implies {A : Set AugGame} (hHer : IsHereditarySet A)
    {G H : AugGame} (hML : IsLeftMaintained A G H) (hMR : IsRightMaintained A G H)
    (hSL : H.IsLeftEndLike → IsLeftStrong A G) (hSR : G.IsRightEndLike → IsRightStrong A H) :
    MisereLE A G H := misereLE_of_maintained_and_strong hHer hML hMR hSL hSR

/-! ### 2. Ettinger's Lemma and Conjugate Property (`lem:tech`, `thm:conjugate-property`) -/

private theorem exists_right_opt_sum_le {U : MisereUniverse} {G H : AugGame}
    (hG : HasExpansion U G) (hH : HasExpansion U H) (hGS : IsSimplestForm U G)
    (hGH : MisereEquiv U (G + H) 0) {x : AugGame} (hx : x ∈ G.leftOpts) :
    ∃ y ∈ H.rightOpts, MisereLE U 0 (x + y) := by
  rcases (misereLE_iff.mp hGH.2).2.1 (x + H) (mem_leftOpts_add_left hx) with
    ⟨z, hz, _⟩ | ⟨r, hr, hleR⟩; · simp at hz
  rcases mem_rightOpts_add.mp hr with ⟨xR, hxR, rfl⟩ | ⟨y, hy, rfl⟩
  · exfalso; have hxRE := hasExpansion_of_mem_right (hasExpansion_of_mem_left hG hx) hxR
    have h1 := hasExpansion_add_le_add (hasExpansion_zero U) (hxRE.add hH) hG hleR
    have h2 := hasExpansion_add_le_add (hG.add hH) (hasExpansion_zero U) hxRE hGH.1
    rw [zero_add, add_comm (xR + H) G, show G + (xR + H) = xR + (G + H) by ac_rfl] at h1
    rw [zero_add, add_comm (G + H) xR] at h2
    exact hGS.not_leftReversible hx ⟨hx, xR, hxR, misereLE_trans h1 h2⟩
  · exact ⟨y, hy, hleR⟩

private theorem le_hat_of_add_right_le {U : MisereUniverse} {a b c : AugGame}
    (ha : HasExpansion U a) (hb : HasExpansion U b) (hc : HasExpansion U c)
    (hle : MisereLE U 0 (a + c)) (hge : MisereLE U (b + c) 0) : MisereLE U b a := by
  have h1 := hasExpansion_add_le_add (hb.add hc) (hasExpansion_zero U) ha hge
  have h2 := hasExpansion_add_le_add (hasExpansion_zero U) (ha.add hc) hb hle
  rw [add_comm (b + c) a, add_comm 0 a, add_zero] at h1
  rw [add_comm 0 b, add_comm (a + c) b, add_zero, show b + (a + c) = a + (b + c) by ac_rfl] at h2
  exact misereLE_trans h2 h1

/-- **Ettinger's Technical Lemma (`lem:tech`)**. -/
theorem lem_tech {U : MisereUniverse} {G H : AugGame} (hG : HasExpansion U G)
    (hH : HasExpansion U H) (hGS : IsSimplestForm U G) (hHS : IsSimplestForm U H)
    (hGH : MisereEquiv U (G + H) 0) :
    ∀ x ∈ G.leftOpts, ∃ y ∈ H.rightOpts, MisereEquiv U (x + y) 0 := by
  have existsL : ∀ {y : AugGame}, y ∈ H.rightOpts →
      ∃ x ∈ G.leftOpts, MisereLE U (x + y) 0 := fun {y} hy ↦ by
    have hHG : MisereEquiv U (conj H + conj G) 0 := by
      rw [← conj_add, ← conj_zero, add_comm H G]; exact (misereEquiv_conj_iff U.conjClosed).mpr hGH
    obtain ⟨cx, hcx, hle⟩ := exists_right_opt_sum_le hH.conj hG.conj hHS.conj hHG
      (leftOpts_conj H ▸ Finset.mem_image_of_mem conj hy)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (rightOpts_conj G ▸ hcx)
    exact ⟨x, hx, by rwa [← misereLE_conj_iff U.conjClosed, conj_zero, conj_add, add_comm]⟩
  intro x₀ hx₀; obtain ⟨y₀, hy₀, hle₀⟩ := exists_right_opt_sum_le hG hH hGS hGH hx₀
  by_cases hge₀ : MisereLE U (x₀ + y₀) 0; · exact ⟨y₀, hy₀, ⟨hge₀, hle₀⟩⟩
  exfalso
  let stepL (x : {x // x ∈ G.leftOpts}) := exists_right_opt_sum_le hG hH hGS hGH x.2
  let stepR (y : {y // y ∈ H.rightOpts}) := existsL y.2
  let seq : ℕ → {x // x ∈ G.leftOpts} × {y // y ∈ H.rightOpts} := Nat.rec (⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩)
    fun _ p ↦ let x' : {x // x ∈ G.leftOpts} := ⟨(stepR p.2).choose, (stepR p.2).choose_spec.1⟩
      (x', ⟨(stepL x').choose, (stepL x').choose_spec.1⟩)
  let xSeq k := (seq k).1.1; let ySeq k := (seq k).2.1
  have hxMem k : xSeq k ∈ G.leftOpts := (seq k).1.2
  have hyMem k : ySeq k ∈ H.rightOpts := (seq k).2.2
  have hxExp k := hasExpansion_of_mem_left hG (hxMem k)
  have hyExp k := hasExpansion_of_mem_right hH (hyMem k)
  have hA : ∀ k, MisereLE U 0 (xSeq k + ySeq k) | 0 => hle₀ | k + 1 => (stepL _).choose_spec.2
  have hB k : MisereLE U (xSeq (k + 1) + ySeq k) 0 := (stepR (seq k).2).choose_spec.2
  have hStrict : ∀ k, ¬ MisereLE U 0 (xSeq (k + 1) + ySeq k) := fun k ↦ by
    induction k with
    | zero =>
      intro _; have hdom := le_hat_of_add_right_le (hxExp 0) (hxExp 1) (hyExp 0) (hA 0) (hB 0)
      by_cases hxeq : xSeq 1 = xSeq 0
      · have hB0 : MisereLE U (xSeq 1 + ySeq 0) 0 := hB 0; rw [hxeq] at hB0; exact hge₀ hB0
      · exact hGS.not_leftDominated (hxMem 0) ⟨hxMem 0, xSeq 1, hxMem 1, hxeq, hdom⟩
    | succ k ih =>
      intro _
      have hdomX := le_hat_of_add_right_le (hxExp (k + 1)) (hxExp (k + 2))
        (hyExp (k + 1)) (hA (k + 1)) (hB (k + 1))
      have hxeq : xSeq (k + 2) = xSeq (k + 1) := by_contra fun hne ↦ hGS.not_leftDominated
        (hxMem (k + 1)) ⟨hxMem (k + 1), xSeq (k + 2), hxMem (k + 2), hne, hdomX⟩
      have hdomY := le_hat_of_add_right_le (hyExp (k + 1)) (hyExp k) (hxExp (k + 1))
        (by rw [add_comm]; exact hA (k + 1)) (by rw [add_comm]; exact hB k)
      have hyeq : ySeq k = ySeq (k + 1) := by_contra fun hne ↦ hHS.not_rightDominated
        (hyMem k) ⟨hyMem k, ySeq (k + 1), hyMem (k + 1), Ne.symm hne, hdomY⟩
      exact ih (by rwa [← hxeq, hyeq])
  obtain ⟨a₀, _, b₀, _, hne, hxeq₀⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (G.leftOpts.card + 1)) (t := G.leftOpts) (f := xSeq)
    (by simp) (fun k _ ↦ hxMem k)
  obtain ⟨a, b, hab, hxeq⟩ : ∃ a b : ℕ, a < b ∧ xSeq a = xSeq b := by
    rcases lt_trichotomy a₀ b₀ with h | rfl | h
    exacts [⟨a₀, b₀, h, hxeq₀⟩, absurd rfl hne, ⟨b₀, a₀, h, hxeq₀.symm⟩]
  let _ : AddLeftMono (HatQuot U) := (thm_pomonoid U).2.2.2; let n := b - a
  let gX i : HatQuot U := toHatQuot (xSeq (a + i)) (hxExp (a + i))
  let gY i : HatQuot U := toHatQuot (ySeq (a + i)) (hyExp (a + i))
  have hf₁ : ∑ i ∈ Finset.range n, (gX i + gY i) ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
    simpa [gX, gY, ← toHatQuot_add] using
      (toHatQuot_le_iff ((hxExp (a + i)).add (hyExp (a + i))) (hasExpansion_zero U)).mpr
        (hA (a + i))
  have hsum_eq : ∑ i ∈ Finset.range n, (gX i + gY i) =
      ∑ i ∈ Finset.range n, (gX (i + 1) + gY i) := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hX' : gX 0 = gX (k + 1) := (toHatQuot_eq_iff _ _).mpr <| by
      rw [add_zero, ← hk, Nat.add_sub_cancel' hab.le, hxeq]; exact misereEquiv_refl _ _
    simp only [Finset.sum_add_distrib, hk]
    rw [Finset.sum_range_succ' gX k, Finset.sum_range_succ (fun i ↦ gX (i + 1)) k, hX']
  have hnonneg i : 0 ≤ gX (i + 1) + gY i := by
    simpa [gX, gY, ← toHatQuot_add] using (toHatQuot_le_iff (hasExpansion_zero U)
      ((hxExp (a + (i + 1))).add (hyExp (a + i)))).mpr (hB (a + i))
  have h0mem := Finset.mem_range.mpr (Nat.sub_pos_of_lt hab)
  have hle0 : gX 1 + gY 0 ≤ 0 := calc
    gX 1 + gY 0 ≤ (gX 1 + gY 0) + ∑ j ∈ (Finset.range n).erase 0, (gX (j + 1) + gY j) :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hnonneg j)
    _ = ∑ i ∈ Finset.range n, (gX (i + 1) + gY i) :=
      Finset.add_sum_erase _ (fun i ↦ gX (i + 1) + gY i) h0mem
    _ ≤ 0 := hsum_eq ▸ hf₁
  have hf₂_eq0 := le_antisymm hle0 (hnonneg 0)
  simp only [gX, gY, add_zero, ← toHatQuot_add, ← toHatQuot_zero U, toHatQuot_eq_iff] at hf₂_eq0
  exact hStrict a hf₂_eq0.2

/-- Dual of `lem_tech` for Right options of `G` and Left options of `H`. -/
theorem lem_tech_right {U : MisereUniverse} {G H : AugGame}
    (hG : HasExpansion U G) (hH : HasExpansion U H) (hGS : IsSimplestForm U G)
    (hHS : IsSimplestForm U H) (hGH : MisereEquiv U (G + H) 0) :
    ∀ y ∈ G.rightOpts, ∃ x ∈ H.leftOpts, MisereEquiv U (y + x) 0 := fun y hy ↦ by
  obtain ⟨cx, hcx, heq⟩ := lem_tech hG.conj hH.conj hGS.conj hHS.conj
    (conj_add G H ▸ conj_zero ▸ (misereEquiv_conj_iff U.conjClosed).mpr hGH) (conj y)
    (leftOpts_conj G ▸ Finset.mem_image_of_mem conj hy)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (rightOpts_conj H ▸ hcx)
  exact ⟨x, hx, by rwa [← misereEquiv_conj_iff U.conjClosed, conj_add, conj_conj, conj_conj,
    conj_zero] at heq⟩

private theorem misereLE_of_same_opts {U : MisereUniverse} {A B : AugGame}
    (hL : A.leftOpts = B.leftOpts) (hR : A.rightOpts = B.rightOpts)
    (htL : B.hasLeftTomb = true → A.hasLeftTomb = true)
    (htR : A.hasRightTomb = true → B.hasRightTomb = true) : MisereLE U A B :=
  misereLE_of_maintained_and_strong U.hereditary
    (fun gR hgR ↦ Or.inl ⟨gR, hR ▸ hgR, misereLE_refl _ _⟩)
    (fun hL' hhL ↦ Or.inl ⟨hL', hL ▸ hhL, misereLE_refl _ _⟩)
    (fun hEnd ↦ isLeftStrong_of_isLeftEndLike <| (isLeftEndLike_iff.mp hEnd).elim
      (fun h0 ↦ isLeftEndLike_iff.mpr (Or.inl (hL.trans h0)))
      (fun ht ↦ isLeftEndLike_iff.mpr (Or.inr (htL ht))))
    (fun gEnd ↦ isRightStrong_of_isRightEndLike <| (isRightEndLike_iff.mp gEnd).elim
      (fun h0 ↦ isRightEndLike_iff.mpr (Or.inl (hR.symm.trans h0)))
      (fun ht ↦ isRightEndLike_iff.mpr (Or.inr (htR ht))))

private theorem conj_inv_self_of_both_tomb {U : MisereUniverse} {G H : AugGame}
    (hG : HasExpansion U G) (hH : HasExpansion U H) (hGS : IsSimplestForm U G)
    (hHS : IsSimplestForm U H) (hGH : MisereEquiv U (G + H) 0)
    (hLOpts : (conj G).leftOpts = H.leftOpts) (hROpts : (conj G).rightOpts = H.rightOpts)
    (htL : G.hasLeftTomb = true) (htR : G.hasRightTomb = true) :
    MisereEquiv U (G + conj G) 0 := by
  refine misereEquiv_of_symm_le U.conjClosed (conj_add_conj_self G)
    (misereLE_of_maintained_and_strong U.hereditary ?_ (fun _ h ↦ by simp at h)
      (fun _ ↦ isLeftStrong_of_isLeftEndLike (isLeftEndLike_add.mpr
        ⟨isLeftEndLike_iff.mpr (Or.inr htL),
          isLeftEndLike_iff.mpr (Or.inr (by rw [hasLeftTomb_conj]; exact htR))⟩))
      (fun _ ↦ isRightStrong_of_isRightEndLike isRightEndLike_zero))
  intro u hu; rcases mem_rightOpts_add.mp hu with ⟨gR, hgR, rfl⟩ | ⟨cgL, hcgL, rfl⟩
  · obtain ⟨hL, hhL, heq⟩ := lem_tech_right hG hH hGS hHS hGH gR hgR
    exact Or.inr ⟨gR + hL, mem_leftOpts_add_right (hLOpts ▸ hhL), heq.1⟩
  · obtain ⟨gL, hgL, heq⟩ := lem_tech_right hH hG hHS hGS (by rwa [add_comm]) cgL (hROpts ▸ hcgL)
    exact Or.inr ⟨gL + cgL, mem_leftOpts_add_left hgL, by rw [add_comm] at heq; exact heq.1⟩

/-- **Conjugate Invertibility in $\hat{\mathcal{U}}$**. -/
theorem isConjInvertible_hat_of_invertible {U : MisereUniverse} {G H : AugGame}
    (hG : HasExpansion U G) (hH : HasExpansion U H) (hGH : MisereEquiv U (G + H) 0) :
    MisereEquiv U (G + conj G) 0 ∧ MisereEquiv U (conj G) H := by
  have aux : ∀ (N : ℕ) (G H : AugGame),
      (simplestForm U G).formalBirthday + (simplestForm U H).formalBirthday ≤ N →
      HasExpansion U G → HasExpansion U H → MisereEquiv U (G + H) 0 →
      MisereEquiv U (G + conj G) 0 ∧ MisereEquiv U (conj G) H := by
    intro N; induction N using Nat.strong_induction_on with | ind N ih =>
    intro G H hN hG hH hGH; set G₀ := simplestForm U G; set H₀ := simplestForm U H
    have hGS := simplestForm_isSimplestForm U G; have hHS := simplestForm_isSimplestForm U H
    have hG₀E := simplestForm_hasExpansion_of_hasExpansion hG
    have hH₀E := simplestForm_hasExpansion_of_hasExpansion hH
    have hG₀H₀ : MisereEquiv U (G₀ + H₀) 0 := by
      have h1 := hasExpansion_add_congr hG hG₀E hH (misereEquiv_simplestForm U G)
      have h2 := hasExpansion_add_congr hH hH₀E hG₀E (misereEquiv_simplestForm U H)
      rw [add_comm H G₀, add_comm H₀ G₀] at h2
      exact misereEquiv_trans (misereEquiv_symm h2) (misereEquiv_trans (misereEquiv_symm h1) hGH)
    have ihL x (hx : x ∈ G₀.leftOpts) y (hy : y ∈ H₀.rightOpts) (hxy : MisereEquiv U (x + y) 0) :
        MisereEquiv U (conj x) y := by
      have hbx := formalBirthday_lt_of_mem_left hx; have hby := formalBirthday_lt_of_mem_right hy
      rw [← simplestForm_eq_self (hGS.of_mem_left hx)] at hbx
      rw [← simplestForm_eq_self (hHS.of_mem_right hy)] at hby
      exact (ih _ (by omega) x y (le_refl _) (hasExpansion_of_mem_left hG₀E hx)
        (hasExpansion_of_mem_right hH₀E hy) hxy).2
    have ihR y (hy : y ∈ G₀.rightOpts) x (hx : x ∈ H₀.leftOpts) (hyx : MisereEquiv U (y + x) 0) :
        MisereEquiv U (conj y) x := by
      have hby := formalBirthday_lt_of_mem_right hy; have hbx := formalBirthday_lt_of_mem_left hx
      rw [← simplestForm_eq_self (hGS.of_mem_right hy)] at hby
      rw [← simplestForm_eq_self (hHS.of_mem_left hx)] at hbx
      exact (ih _ (by omega) y x (le_refl _) (hasExpansion_of_mem_right hG₀E hy)
        (hasExpansion_of_mem_left hH₀E hx) hyx).2
    have hOpts : (conj G₀).leftOpts = H₀.leftOpts ∧ (conj G₀).rightOpts = H₀.rightOpts := by
      have hHG : MisereEquiv U (H₀ + G₀) 0 := by rwa [add_comm]
      refine ⟨?_, ?_⟩ <;> ext z
      · rw [leftOpts_conj, Finset.mem_image]; refine ⟨fun ⟨gR, hgR, h⟩ ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨hL, hhL, heq⟩ := lem_tech_right hG₀E hH₀E hGS hHS hG₀H₀ gR hgR
          rwa [← h, ((hGS.of_mem_right hgR).conj).eq_of_misereEquiv (hHS.of_mem_left hhL)
            (ihR gR hgR hL hhL heq)]
        · obtain ⟨gR, hgR, heq⟩ := lem_tech hH₀E hG₀E hHS hGS hHG z hz
          exact ⟨gR, hgR, ((hGS.of_mem_right hgR).conj).eq_of_misereEquiv (hHS.of_mem_left hz)
            (ihR gR hgR z hz (by rwa [add_comm]))⟩
      · rw [rightOpts_conj, Finset.mem_image]; refine ⟨fun ⟨gL, hgL, h⟩ ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨hR, hhR, heq⟩ := lem_tech hG₀E hH₀E hGS hHS hG₀H₀ gL hgL
          rwa [← h, ((hGS.of_mem_left hgL).conj).eq_of_misereEquiv (hHS.of_mem_right hhR)
            (ihL gL hgL hR hhR heq)]
        · obtain ⟨gL, hgL, heq⟩ := lem_tech_right hH₀E hG₀E hHS hGS hHG z hz
          exact ⟨gL, hgL, ((hGS.of_mem_left hgL).conj).eq_of_misereEquiv (hHS.of_mem_right hz)
            (ihL gL hgL z hz (by rwa [add_comm]))⟩
    have hcG₀_self : MisereEquiv U (G₀ + conj G₀) 0 := by
      by_cases hA : (H₀.hasLeftTomb = true → G₀.hasRightTomb = true) ∧
          (G₀.hasLeftTomb = true → H₀.hasRightTomb = true)
      · have hadd := hasExpansion_add_le_add hG₀E.conj hH₀E hG₀E (misereLE_of_same_opts hOpts.1
          hOpts.2 (by rw [hasLeftTomb_conj]; exact hA.1) (by rw [hasRightTomb_conj]; exact hA.2))
        rw [add_comm (conj G₀) G₀, add_comm H₀ G₀] at hadd
        exact misereEquiv_of_symm_le U.conjClosed (conj_add_conj_self G₀)
          (misereLE_trans hadd hG₀H₀.1)
      · by_cases hB : (G₀.hasRightTomb = true → H₀.hasLeftTomb = true) ∧
            (H₀.hasRightTomb = true → G₀.hasLeftTomb = true)
        · have hadd := hasExpansion_add_le_add hH₀E hG₀E.conj hG₀E (misereLE_of_same_opts
            hOpts.1.symm hOpts.2.symm (by rw [hasLeftTomb_conj]; exact hB.1)
            (by rw [hasRightTomb_conj]; exact hB.2))
          rw [add_comm H₀ G₀, add_comm (conj G₀) G₀] at hadd
          exact misereEquiv_of_symm_le U.conjClosed (conj_add_conj_self G₀)
            ((misereLE_conj_iff U.conjClosed).mp (by
              simpa [conj_zero, conj_add_conj_self] using misereLE_trans hG₀H₀.2 hadd))
        · by_cases ht : G₀.hasLeftTomb = true ∧ G₀.hasRightTomb = true
          · exact conj_inv_self_of_both_tomb hG₀E hH₀E hGS hHS hG₀H₀ hOpts.1 hOpts.2 ht.1 ht.2
          · have htH : H₀.hasLeftTomb = true ∧ H₀.hasRightTomb = true := by
              cases ha : G₀.hasLeftTomb <;> cases hb : G₀.hasRightTomb <;>
                cases hc : H₀.hasLeftTomb <;> cases hd : H₀.hasRightTomb <;> simp_all
            have hImg : ∀ S : Finset AugGame, (S.image conj).image conj = S := fun S ↦ by
              ext z; simp [conj_conj]
            have hcH₀ := conj_inv_self_of_both_tomb hH₀E hG₀E hHS hGS (by rwa [add_comm])
              (by simpa [rightOpts_conj, leftOpts_conj, hImg] using
                (congrArg (·.image conj) hOpts.2).symm)
              (by simpa [leftOpts_conj, rightOpts_conj, hImg] using
                (congrArg (·.image conj) hOpts.1).symm) htH.1 htH.2
            have h1 :=
              hasExpansion_add_congr (hG₀E.add hH₀E) (hasExpansion_zero U) hH₀E.conj hG₀H₀
            have h2 := hasExpansion_add_congr (hH₀E.add hH₀E.conj) (hasExpansion_zero U) hG₀E hcH₀
            rw [zero_add, add_assoc, add_comm G₀ (H₀ + conj H₀)] at h1; rw [zero_add] at h2
            have hcEq : MisereEquiv U (conj G₀) H₀ := by
              have := (misereEquiv_conj_iff U.conjClosed).mpr
                (misereEquiv_trans (misereEquiv_symm h2) h1); rwa [conj_conj] at this
            have hadd := hasExpansion_add_congr hG₀E.conj hH₀E hG₀E hcEq
            rw [add_comm (conj G₀) G₀, add_comm H₀ G₀] at hadd; exact misereEquiv_trans hadd hG₀H₀
    have hcG : MisereEquiv U (G + conj G) 0 := misereEquiv_trans
      (add_conj_congr_equiv hG hG₀E (misereEquiv_simplestForm U G)) hcG₀_self
    have h1 := hasExpansion_add_congr (hG.add hH) (hasExpansion_zero U) hG.conj hGH
    have h2 := hasExpansion_add_congr (hG.add hG.conj) (hasExpansion_zero U) hH hcG
    rw [zero_add] at h1 h2; rw [show G + H + conj G = G + conj G + H by ac_rfl] at h1
    exact ⟨hcG, misereEquiv_trans (misereEquiv_symm h1) h2⟩
  exact aux _ G H (le_refl _) hG hH hGH

/-- **Theorem (`thm:conjugate-property`)**: every misère universe `U` has the conjugate property.
-/
theorem thm_conjugate_property (U : MisereUniverse) : HasConjugateProperty (U : Set AugGame) := by
  rw [hasConjugateProperty_iff]; rintro G hGU hInv
  obtain ⟨H, hHU, hGH⟩ := isMisereInvertible_iff.mp hInv
  exact isConjInvertible_iff.mpr ⟨U.conj_mem hGU,
    (isConjInvertible_hat_of_invertible (hasExpansion_of_mem hGU)
      (hasExpansion_of_mem hHU) hGH).1⟩

/-! ### 3. The Integer Game Monoid $\mathcal{S} \cong \mathbb{Z}$ -/

/-- Canonical integer game form `n : AugGame`. -/
@[expose] noncomputable def intGame (z : ℤ) : AugGame :=
  if 0 ≤ z then natGame z.toNat else negNatGame (-z).toNat

theorem intGame_def (z : ℤ) :
    intGame z = if 0 ≤ z then natGame z.toNat else negNatGame (-z).toNat :=
  rfl

/-- The game monoid of integers $\mathcal{S} = \{m \cdot 1 + n \cdot \overline{1}\}$. -/
def intMonoid : Set AugGame := {G | ∃ m n : ℕ, G = m • one + n • minusOne}

theorem mem_intMonoid_iff {G : AugGame} :
    G ∈ intMonoid ↔ ∃ m n : ℕ, G = m • one + n • minusOne := Iff.rfl

theorem nsmul_one_eq_natGame : ∀ m : ℕ, m • one = natGame m
  | 0 => by simp
  | k + 1 => by
    rw [succ_nsmul, nsmul_one_eq_natGame k]; induction k with
    | zero => rw [natGame_zero, zero_add, natGame_one]
    | succ m ih =>
      rw [natGame_succ (m + 1), natGame_succ m, one_def]
      refine AugGame.ext ?_ (by simp [rightOpts_add]) (by simp [hasLeftTomb_add])
        (by simp [hasRightTomb_add])
      ext z; simp only [mem_leftOpts_add, leftOpts_mk, Finset.mem_singleton]
      exact ⟨by rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩); exacts [ih, by simp],
        fun h ↦ h ▸ Or.inr ⟨0, rfl, by simp⟩⟩

theorem conj_natGame : ∀ n : ℕ, conj (natGame n) = negNatGame n
  | 0 => by simp | n + 1 => by simp [natGame_succ, negNatGame_succ, conj_mk, conj_natGame n]
theorem nsmul_minusOne_eq_negNatGame (n : ℕ) : n • minusOne = negNatGame n := by
  rw [← conj_one, ← conj_nsmul, nsmul_one_eq_natGame, conj_natGame]
private theorem intGame_eq_nsmul (z : ℤ) :
    (0 ≤ z → intGame z = z.toNat • one + (0 : ℕ) • minusOne) ∧
    (¬ 0 ≤ z → intGame z = (0 : ℕ) • one + (-z).toNat • minusOne) :=
  ⟨fun hz ↦ by simp [intGame, hz, nsmul_one_eq_natGame],
   fun hz ↦ by simp [intGame, hz, nsmul_minusOne_eq_negNatGame]⟩

theorem intGame_mem_intMonoid (z : ℤ) : intGame z ∈ intMonoid := by
  by_cases hz : 0 ≤ z
  exacts [⟨z.toNat, 0, (intGame_eq_nsmul z).1 hz⟩, ⟨0, (-z).toNat, (intGame_eq_nsmul z).2 hz⟩]

private theorem add_nsmul_one_minusOne (m₁ n₁ m₂ n₂ : ℕ) :
    (m₁ • one + n₁ • minusOne) + (m₂ • one + n₂ • minusOne) =
      (m₁ + m₂) • one + (n₁ + n₂) • minusOne := by simp only [add_nsmul]; ac_rfl
private theorem isPlain_one_local : one.IsPlain := by rw [one_def, isPlain_mk_iff]; simp
private theorem isPlain_minusOne_local : minusOne.IsPlain := conj_one ▸ isPlain_one_local.conj
theorem rightOpts_nsmul_one_empty : ∀ m : ℕ, (m • one).rightOpts = ∅
  | 0 => by simp | k + 1 => by simp [succ_nsmul, rightOpts_add, rightOpts_nsmul_one_empty k]
private theorem leftOpts_nsmul_minusOne_empty : ∀ n : ℕ, (n • minusOne).leftOpts = ∅
  | 0 => by simp | k + 1 => by simp [succ_nsmul, leftOpts_add, leftOpts_nsmul_minusOne_empty k]
private theorem conj_nsmul_one_minusOne (m n : ℕ) :
    conj (m • one + n • minusOne) = n • one + m • minusOne := by
  rw [conj_add, conj_nsmul, conj_nsmul, conj_one, conj_minusOne, add_comm]

theorem isGameMonoid_intMonoid : IsGameMonoid intMonoid := by
  have hPn : ∀ {X : AugGame}, X.IsPlain → ∀ k : ℕ, (k • X).IsPlain := fun hX k ↦ by
    induction k with | zero => simp [isPlain_zero] | succ k ih => rw [succ_nsmul]; exact ih.add hX
  exact isGameMonoid_of_zero_mem
    (fun _ ⟨m, n, h⟩ ↦ h ▸ (hPn isPlain_one_local m).add (hPn isPlain_minusOne_local n))
    ⟨0, 0, by simp⟩ (fun _ ⟨m₁, n₁, h₁⟩ _ ⟨m₂, n₂, h₂⟩ ↦
      ⟨m₁ + m₂, n₁ + n₂, h₁ ▸ h₂ ▸ add_nsmul_one_minusOne m₁ n₁ m₂ n₂⟩)

private theorem winsLeft_nsmul_one_add_minusOne :
    ∀ s m n : ℕ, m + n ≤ s → ((m • one + n • minusOne).winsLeft ↔ m ≤ n) := by
  intro s; induction s with
  | zero => intro m n hmn; obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := ⟨by omega, by omega⟩; simp
  | succ s ih =>
    intro m n hmn
    have hP := (isGameMonoid_intMonoid.isPlain ⟨m, n, rfl⟩ : (m • one + n • minusOne).IsPlain)
    rw [winsLeft_iff, isLeftEndLike_iff, (isPlain_iff.mp hP).1, Bool.false_eq_true, or_false,
      leftOpts_add, leftOpts_nsmul_minusOne_empty, Finset.image_empty, Finset.union_empty]
    cases m with | zero => simp | succ m' =>
      have hl : (m' • one + one).leftOpts = {m' • one} := by
        rw [← succ_nsmul, nsmul_one_eq_natGame (m' + 1), natGame_succ, leftOpts_mk,
          nsmul_one_eq_natGame m']
      have hc a b (h : a + b ≤ s) : (a • one + b • minusOne).winsRight ↔ b ≤ a := by
        rw [← winsLeft_conj_iff, conj_nsmul_one_minusOne]; exact ih b a (by omega)
      simp only [succ_nsmul, hl, Finset.singleton_ne_empty, false_or, Finset.image_singleton,
        Finset.mem_singleton, exists_eq_left, hc m' n (by omega)]; omega

private theorem outcome_nsmul_one_add_minusOne (m n : ℕ) : (m • one + n • minusOne).outcome =
    if m = n then MisereOutcome.N else if m < n then MisereOutcome.L else MisereOutcome.R := by
  have h1 := winsLeft_nsmul_one_add_minusOne (m + n) m n (le_refl _)
  have h2 : (m • one + n • minusOne).winsRight ↔ n ≤ m := by
    rw [← winsLeft_conj_iff, conj_nsmul_one_minusOne]
    exact winsLeft_nsmul_one_add_minusOne (n + m) n m (le_refl _)
  split_ifs with ha hb
  · subst ha; rw [outcome_wins_iff.2.2.1]; exact ⟨h1.mpr (le_refl _), h2.mpr (le_refl _)⟩
  · rw [outcome_wins_iff.1]; exact ⟨h1.mpr (by omega), fun hr ↦ by rw [h2] at hr; omega⟩
  · rw [outcome_wins_iff.2.1]; exact ⟨fun hl ↦ by rw [h1] at hl; omega, h2.mpr (by omega)⟩

/-- Modulo-`intMonoid` equivalence on generators `m • one + n • minusOne`. -/
theorem intMonoid_equiv_iff (m₁ n₁ m₂ n₂ : ℕ) :
    MisereEquiv intMonoid (m₁ • one + n₁ • minusOne) (m₂ • one + n₂ • minusOne) ↔
      (m₁ : ℤ) - (n₁ : ℤ) = (m₂ : ℤ) - (n₂ : ℤ) := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun hdiff ↦ ?_⟩
  · have hL := heq.1 (n₁ • one + m₁ • minusOne) ⟨n₁, m₁, rfl⟩
    have hR := heq.2 (n₁ • one + m₁ • minusOne) ⟨n₁, m₁, rfl⟩
    rw [add_nsmul_one_minusOne, add_nsmul_one_minusOne, outcome_nsmul_one_add_minusOne,
      outcome_nsmul_one_add_minusOne] at hL hR
    simp only [show m₁ + n₁ = n₁ + m₁ by omega, ↓reduceIte] at hL hR
    split_ifs at hL hR with hEq2 hLt
    exacts [by omega, absurd hL (by decide), absurd hR (by decide)]
  · have hLE (a b c d : ℕ) (hab : (a : ℤ) - b = (c : ℤ) - d) :
        MisereLE intMonoid (a • one + b • minusOne) (c • one + d • minusOne) := by
      rintro X ⟨p, q, rfl⟩
      rw [add_nsmul_one_minusOne, add_nsmul_one_minusOne, outcome_nsmul_one_add_minusOne,
        outcome_nsmul_one_add_minusOne]
      simp [show a + p = b + q ↔ c + p = d + q by omega,
        show a + p < b + q ↔ c + p < d + q by omega]
    exact ⟨hLE m₁ n₁ m₂ n₂ hdiff, hLE m₂ n₂ m₁ n₁ hdiff.symm⟩

private noncomputable def intMonoidWeight (G : AugGame) (hG : G ∈ intMonoid) : ℤ :=
  (hG.choose : ℤ) - (hG.choose_spec.choose : ℤ)
private theorem intMonoidWeight_eq {m n : ℕ} {G : AugGame} (hG : G ∈ intMonoid)
    (hEq : G = m • one + n • minusOne) : intMonoidWeight G hG = (m : ℤ) - (n : ℤ) :=
  (intMonoid_equiv_iff _ _ _ _).mp (hG.choose_spec.choose_spec ▸ hEq ▸ misereEquiv_refl _ _)

/-- Commutative monoid instance on `MonoidQuot intMonoid`. -/
@[instance_reducible]
noncomputable instance instCommMonoidMonoidQuotIntMonoid : CommMonoid (MonoidQuot intMonoid) where
  one := toMonoidQuot 0 (mem_intMonoid_iff.mpr ⟨0, 0, by simp⟩)
  mul := Quotient.lift₂ (fun (x y : {G // G ∈ intMonoid}) ↦
      toMonoidQuot (x.1 + y.1) (isGameMonoid_intMonoid.additive x.1 x.2 y.1 y.2))
    (fun _ y₁ x₂ _ hx hy ↦ Quotient.sound <| misereEquiv_trans
      (misereEquiv_add_right isGameMonoid_intMonoid.additive y₁.2 hx)
      (misereEquiv_add_left isGameMonoid_intMonoid.additive x₂.2 hy))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound <| by
    change MisereEquiv intMonoid (x.1 + y.1 + z.1) (x.1 + (y.1 + z.1))
    rw [add_assoc]; exact misereEquiv_refl _ _
  one_mul a := Quotient.inductionOn a fun x ↦ Quotient.sound <| by
    change MisereEquiv intMonoid (0 + x.1) x.1; rw [zero_add]; exact misereEquiv_refl _ _
  mul_one a := Quotient.inductionOn a fun x ↦ Quotient.sound <| by
    change MisereEquiv intMonoid (x.1 + 0) x.1; rw [add_zero]; exact misereEquiv_refl _ _
  mul_comm a b := Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <| by
    change MisereEquiv intMonoid (x.1 + y.1) (y.1 + x.1)
    rw [add_comm]; exact misereEquiv_refl _ _

/-- Explicit group isomorphism `MonoidQuot intMonoid ≃* Multiplicative ℤ`. -/
noncomputable def monoidQuotIntMonoidEquiv : MonoidQuot intMonoid ≃* Multiplicative ℤ where
  toFun := Quotient.lift (fun (x : {G // G ∈ intMonoid}) ↦
      Multiplicative.ofAdd (intMonoidWeight x.1 x.2))
    (fun x y (hxy : MisereEquiv intMonoid x.1 y.1) ↦ by
      have hx := x.2.choose_spec.choose_spec; have hy := y.2.choose_spec.choose_spec
      rw [intMonoidWeight_eq x.2 hx, intMonoidWeight_eq y.2 hy]
      exact congrArg Multiplicative.ofAdd ((intMonoid_equiv_iff _ _ _ _).mp (hx ▸ hy ▸ hxy)))
  invFun z := toMonoidQuot (intGame (Multiplicative.toAdd z)) (intGame_mem_intMonoid _)
  left_inv a := Quotient.inductionOn a fun x ↦ Quotient.sound <| by
    obtain ⟨m, n, hx⟩ := x.2; change MisereEquiv intMonoid (intGame (intMonoidWeight x.1 x.2)) x.1
    rw [intMonoidWeight_eq x.2 hx, hx]
    by_cases hk : 0 ≤ (m : ℤ) - n
    · rw [(intGame_eq_nsmul _).1 hk, intMonoid_equiv_iff]; omega
    · rw [(intGame_eq_nsmul _).2 hk, intMonoid_equiv_iff]; omega
  right_inv z := by
    change Multiplicative.ofAdd (intMonoidWeight (intGame _) _) = z
    by_cases hk : 0 ≤ Multiplicative.toAdd z
    · rw [intMonoidWeight_eq _ ((intGame_eq_nsmul _).1 hk), Int.toNat_of_nonneg hk]; simp
    · rw [intMonoidWeight_eq _ ((intGame_eq_nsmul _).2 hk), Int.toNat_of_nonneg (by omega)]; simp
  map_mul' a b := Quotient.inductionOn₂ a b fun x y ↦ by
    have hx := x.2.choose_spec.choose_spec; have hy := y.2.choose_spec.choose_spec
    have hsum : x.1 + y.1 = (x.2.choose + y.2.choose) • one +
        (x.2.choose_spec.choose + y.2.choose_spec.choose) • minusOne := by
      rw [← add_nsmul_one_minusOne, ← hx, ← hy]
    change Multiplicative.ofAdd (intMonoidWeight (x.1 + y.1) _) =
      Multiplicative.ofAdd (intMonoidWeight x.1 x.2) *
        Multiplicative.ofAdd (intMonoidWeight y.1 y.2)
    rw [intMonoidWeight_eq _ hsum, intMonoidWeight_eq x.2 hx,
      intMonoidWeight_eq y.2 hy, ← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (by omega)

/-- `intMonoid` has the conjugate property. -/
theorem hasConjugateProperty_intMonoid : HasConjugateProperty intMonoid := by
  rw [hasConjugateProperty_iff]; rintro G ⟨m, n, rfl⟩ _
  refine isConjInvertible_iff.mpr ⟨⟨n, m, conj_nsmul_one_minusOne m n⟩, ?_⟩
  rw [conj_nsmul_one_minusOne, add_nsmul_one_minusOne,
    show (0 : AugGame) = (0 : ℕ) • one + (0 : ℕ) • minusOne by simp, intMonoid_equiv_iff]; omega

/-- `intMonoid` is not dicotically closed (`star = {0 | 0} ∉ intMonoid`). -/
theorem not_isDicoticClosedSet_intMonoid : ¬ IsDicoticClosedSet intMonoid := by
  intro hDic
  obtain ⟨m, n, hEq⟩ := hDic {0} {0} ⟨0, Finset.mem_singleton_self 0⟩
    ⟨0, Finset.mem_singleton_self 0⟩ (fun x hx ↦ ⟨0, 0, by simp [Finset.mem_singleton.mp hx]⟩)
    (fun y hy ↦ ⟨0, 0, by simp [Finset.mem_singleton.mp hy]⟩)
  have h0L : (0 : AugGame) ∈ (m • one + n • minusOne).leftOpts := hEq ▸ by simp
  rw [leftOpts_add, leftOpts_nsmul_minusOne_empty, Finset.image_empty, Finset.union_empty,
    Finset.mem_image] at h0L
  obtain ⟨x, _, hx0⟩ := h0L
  have hxR : (x + n • minusOne).rightOpts = ∅ := hx0 ▸ rightOpts_zero
  rw [rightOpts_add, Finset.union_eq_empty, Finset.image_eq_empty] at hxR
  have hn0 : n = 0 := by_contra fun hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact Finset.eq_empty_iff_forall_notMem.mp (Finset.image_eq_empty.mp hxR.2) (negNatGame k)
      (by rw [nsmul_minusOne_eq_negNatGame, negNatGame_succ, rightOpts_mk]; simp)
  have h0R : (0 : AugGame) ∈ (m • one + 0 • minusOne).rightOpts := hn0 ▸ hEq ▸ by simp
  rw [zero_nsmul, add_zero, rightOpts_nsmul_one_empty] at h0R; simp at h0R

/-! ### 4. Invertibility Characterizations (`thm:invertibility-characterisation`,
$\mathcal{D}^\times$, $\mathcal{E}^\times$) -/

private theorem isMisereInvertible_of_hat_inv {U : MisereUniverse} {G : AugGame}
    (hG : HasExpansion U G) (hInv : MisereEquiv U (G + conj G) 0) : IsMisereInvertible U G := by
  obtain ⟨H, hHU, hHeq⟩ := equiv_mem_of_hasExpansion hG.conj
  have hc := hasExpansion_add_congr (hasExpansion_of_mem hHU) hG.conj hG (misereEquiv_symm hHeq)
  rw [add_comm H G, add_comm (conj G) G] at hc
  exact isMisereInvertible_iff.mpr ⟨H, hHU, misereEquiv_trans hc hInv⟩

theorem isLeftStrong_congr {U : MisereUniverse} {A B : AugGame}
    (heq : MisereEquiv U A B) : IsLeftStrong U A ↔ IsLeftStrong U B :=
  ⟨fun h X hX hXL ↦ (outcome_le_iff.mp (heq.2 X hX)).1 (h X hX hXL),
   fun h X hX hXL ↦ (outcome_le_iff.mp (heq.1 X hX)).1 (h X hX hXL)⟩

/-- **Invertibility Characterization (`thm:invertibility-characterisation`)**. -/
theorem thm_invertibility_characterisation (U : MisereUniverse) {G : AugGame}
    (hG : HasExpansion U G) :
    IsMisereInvertible U G ↔
      IsLeftStrong U (G + conj G) ∧
      (∀ x ∈ (simplestForm U G).leftOpts, IsMisereInvertible U x) ∧
      (∀ y ∈ (simplestForm U G).rightOpts, IsMisereInvertible U y) := by
  set S := simplestForm U G; have hSExp := simplestForm_hasExpansion_of_hasExpansion hG
  have hSum := add_conj_congr_equiv hG hSExp (misereEquiv_simplestForm U G)
  constructor
  · intro hInv; obtain ⟨H, hHU, hGH⟩ := isMisereInvertible_iff.mp hInv
    have hGconj := (isConjInvertible_hat_of_invertible hG (hasExpansion_of_mem hHU) hGH).1
    have hSconj := misereEquiv_trans (misereEquiv_symm hSum) hGconj
    have hSS := simplestForm_isSimplestForm U G
    refine ⟨isLeftStrong_of_misereLE hGconj.1 isLeftEndLike_zero, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨cy, hcy, heq⟩ := lem_tech hSExp hSExp.conj hSS hSS.conj hSconj x hx
      obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp (rightOpts_conj S ▸ hcy)
      exact isMisereInvertible_of_hat_inv (hasExpansion_of_mem_left hSExp hx)
        (isConjInvertible_hat_of_invertible (hasExpansion_of_mem_left hSExp hx)
          (hasExpansion_of_mem_left hSExp ‹_›).conj heq).1
    · obtain ⟨cx, hcx, heq⟩ := lem_tech_right hSExp hSExp.conj hSS hSS.conj hSconj y hy
      obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp (leftOpts_conj S ▸ hcx)
      exact isMisereInvertible_of_hat_inv (hasExpansion_of_mem_right hSExp hy)
        (isConjInvertible_hat_of_invertible (hasExpansion_of_mem_right hSExp hy)
          (hasExpansion_of_mem_right hSExp ‹_›).conj heq).1
  · rintro ⟨hStrongG, hL, hR⟩
    have hS_inv : MisereEquiv U (S + conj S) 0 := by
      refine misereEquiv_of_symm_le U.conjClosed (conj_add_conj_self S)
        (misereLE_of_maintained_and_strong U.hereditary ?_ (fun _ h ↦ by simp at h)
          (fun _ ↦ (isLeftStrong_congr hSum).mp hStrongG)
          (fun _ ↦ isRightStrong_of_isRightEndLike isRightEndLike_zero))
      intro u hu; rcases mem_rightOpts_add.mp hu with ⟨gR, hgR, rfl⟩ | ⟨cgL, hcgL, rfl⟩
      · obtain ⟨H, hHU, hEq⟩ := isMisereInvertible_iff.mp (hR gR hgR)
        exact Or.inr ⟨gR + conj gR, mem_leftOpts_add_right
          (leftOpts_conj S ▸ Finset.mem_image_of_mem conj hgR),
          (isConjInvertible_hat_of_invertible (hasExpansion_of_mem_right hSExp hgR)
            (hasExpansion_of_mem hHU) hEq).1.1⟩
      · obtain ⟨gL, hgL, rfl⟩ := Finset.mem_image.mp (rightOpts_conj S ▸ hcgL)
        obtain ⟨H, hHU, hEq⟩ := isMisereInvertible_iff.mp (hL gL hgL)
        exact Or.inr ⟨gL + conj gL, mem_leftOpts_add_left hgL,
          (isConjInvertible_hat_of_invertible (hasExpansion_of_mem_left hSExp hgL)
            (hasExpansion_of_mem hHU) hEq).1.1⟩
    exact isMisereInvertible_of_hat_inv hG (misereEquiv_trans hSum hS_inv)

theorem inv_simplestForm_equiv_of_misereEquiv (U : MisereUniverse) {G S : AugGame}
    (hG : HasExpansion U G) (hS : HasExpansion U S) (hGS : MisereEquiv U G S) :
    IsMisereInvertible U G ↔ IsMisereInvertible U S := by
  constructor <;> intro h <;> obtain ⟨H, hHU, hEq⟩ := isMisereInvertible_iff.mp h <;>
    rw [isMisereInvertible_iff]
  · exact ⟨H, hHU, misereEquiv_trans (hasExpansion_add_congr hS hG (hasExpansion_of_mem hHU)
      (misereEquiv_symm hGS)) hEq⟩
  · exact ⟨H, hHU, misereEquiv_trans (hasExpansion_add_congr hG hS (hasExpansion_of_mem hHU) hGS)
      hEq⟩

/-- **Dicot Invertibility Characterization (Fisher–Nowakowski–Santos)**. -/
theorem thm_dicot_invertible {G : AugGame} (hG : G ∈ MisereUniverse.dicot) :
    IsMisereInvertible MisereUniverse.dicot G ↔
      ∀ G', IsSubposition G' (simplestForm MisereUniverse.dicot G) →
        (G' + conj G').outcome = MisereOutcome.N := by
  have hDicS : ∀ {A : AugGame}, IsLeftStrong MisereUniverse.dicot A ↔ A.winsLeft := fun {A} ↦ by
    refine ⟨fun h ↦ by simpa using h 0 MisereUniverse.dicot.zero_mem isLeftEndLike_zero,
      fun hw X hX hXL ↦ ?_⟩
    have h0 := leftOpts_eq_empty_of_mem_and_isLeftEndLike hX hXL
    rcases (MisereUniverse.isDicotic_iff.mp (MisereUniverse.mem_dicot_iff.mp hX)).2.1 with
      rfl | ⟨hne, _⟩
    exacts [by simpa using hw, absurd h0 hne.ne_empty]
  have aux : ∀ S, HasExpansion MisereUniverse.dicot S → IsSimplestForm MisereUniverse.dicot S →
      (IsMisereInvertible MisereUniverse.dicot S ↔
        ∀ G', IsSubposition G' S → (G' + conj G').outcome = MisereOutcome.N) := by
    intro S hExp hS; induction S using AugGame.inductionOn with | h S ihL ihR =>
    rw [thm_invertibility_characterisation MisereUniverse.dicot hExp,
      simplestForm_eq_self hS, hDicS]
    refine ⟨fun ⟨hw, hL, hR⟩ G' hsub ↦ ?_, fun h ↦ ?_⟩
    · rcases isSubposition_iff.mp hsub with rfl | ⟨x, hx, h'⟩ | ⟨y, hy, h'⟩
      · exact outcome_wins_iff.2.2.1.mpr ⟨hw, by rwa [← winsLeft_conj_iff, conj_add_conj_self]⟩
      · exact (ihL x hx (hasExpansion_of_mem_left hExp hx) (hS.of_mem_left hx)).mp (hL x hx) G' h'
      · exact (ihR y hy (hasExpansion_of_mem_right hExp hy) (hS.of_mem_right hy)).mp
          (hR y hy) G' h'
    · exact ⟨(outcome_wins_iff.2.2.1.mp (h S (isSubposition_refl S))).1,
        fun x hx ↦ (ihL x hx (hasExpansion_of_mem_left hExp hx) (hS.of_mem_left hx)).mpr
          fun G' h' ↦ h G' (IsSubposition.of_mem_left hx h'),
        fun y hy ↦ (ihR y hy (hasExpansion_of_mem_right hExp hy) (hS.of_mem_right hy)).mpr
          fun G' h' ↦ h G' (IsSubposition.of_mem_right hy h')⟩
  exact (inv_simplestForm_equiv_of_misereEquiv MisereUniverse.dicot (hasExpansion_of_mem hG)
    (simplestForm_hasExpansion hG) (misereEquiv_simplestForm MisereUniverse.dicot G)).trans
    (aux _ (simplestForm_hasExpansion hG) (simplestForm_isSimplestForm MisereUniverse.dicot G))

end Papers.arxiv_2410_06924
