module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.DoubleWedgeRedDP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bowtie Double-Wedge Classification with Red Outliers (Section 7.1, Theorem 7.2)

This module proves **Theorem 7.2 (`thm_bowtie_red_outliers`, `main.tex:940-942`)** of *Robust
Bichromatic Classification using Two Lines* (`arXiv:2401.02897`): looping over all `|B|` antipodal
outer-face pairs of `A(B*)` inside `A(B* ∪ R*)` and invoking Lemma 7.1 (`antipodalOptimalSegmentM`),
`bowtieRedOutliersM` computes a bowtie double wedge containing all of `B` (`kB = 0`) and minimizing
red outliers `kR` in `O(n²)` time.

## Main definitions

- `bowtieOfDualPairSafe`: safe bowtie construction from a dual endpoint pair.
- `bowtieRedOutliersM`: full `O(n²)` bowtie red-outlier algorithm.

## Main results

- `thm_bowtie_red_outliers`: **Theorem 7.2 (`main.tex:940-942`)**.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

private lemma sign_mul_neg_of_pos_neg {a b c : ℝ}
    (h1 : (0 : ℝ) < a * b) (h2 : b * c < (0 : ℝ)) : a * c < (0 : ℝ) := by
  have hnz : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  rcases lt_or_gt_of_ne hnz with hb | hb
  · exact mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
  · exact mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith)

/-! ### Section 3: Shrinking Any Competitor Segment Onto `P_j × Q_j` -/

/-- Nudges any point `p₁ = segLerp a b s` (`0 ≤ s ≤ 1`) along an edge whose endpoints avoid `Rstar`
to a nearby point `segLerp a b s'` (`0 ≤ s' ≤ 1`) avoiding all `r ∈ Rstar` while preserving every
nonzero `lineSign r p₁`. -/
private lemma nudge_on_edge_off_lines {Rstar : List (ℝ × ℝ)} {a b : ℝ × ℝ} {s : ℝ}
    (hs0 : (0 : ℝ) ≤ s) (hs1 : s ≤ 1)
    (ha_av : ∀ r ∈ Rstar, lineSign r a ≠ 0) (hb_av : ∀ r ∈ Rstar, lineSign r b ≠ 0) :
    ∃ s' : ℝ, (0 : ℝ) ≤ s' ∧ s' ≤ 1 ∧
      ∀ r ∈ Rstar,
        lineSign r (segLerp a b s') ≠ 0 ∧
        (lineSign r (segLerp a b s) ≠ 0 →
          (0 : ℝ) < lineSign r (segLerp a b s) * lineSign r (segLerp a b s')) := by
  classical
  by_cases hs_end : s = 0 ∨ s = 1
  · refine ⟨s, hs0, hs1, fun r hr ↦ ?_⟩
    have hnz : lineSign r (segLerp a b s) ≠ 0 := by
      rcases hs_end with rfl | rfl
      · simpa [segLerp_eq_mk] using ha_av r hr
      · simpa [segLerp_eq_mk] using hb_av r hr
    exact ⟨hnz, fun _ ↦ mul_self_pos.mpr hnz⟩
  · push Not at hs_end
    have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_end.2
    let p₁ := segLerp a b s
    let cands : Finset ℝ := insert ((1 - s) / 2)
      ((Rstar.toFinset.filter (fun r ↦ lineSign r p₁ ≠ 0)).image
        (fun r ↦ |lineSign r p₁| / (2 * (|lineSign r b - lineSign r a| + 1))))
    let ε := cands.min' (Finset.insert_nonempty _ _)
    have hε_pos : (0 : ℝ) < ε := by
      dsimp only [ε, cands]
      rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | him
      · linarith
      · obtain ⟨r, hrf, rfl⟩ := Finset.mem_image.mp him
        have hnz := (Finset.mem_filter.mp hrf).2
        exact div_pos (abs_pos.mpr hnz) (by linarith [abs_nonneg (lineSign r b - lineSign r a)])
    have hε_le : ε ≤ (1 - s) / 2 := Finset.min'_le cands _ (Finset.mem_insert_self _ _)
    refine ⟨s + ε, by linarith, by linarith, fun r hr ↦ ?_⟩
    have hdiff_eq : lineSign r (segLerp a b (s + ε)) =
        lineSign r p₁ + ε * (lineSign r b - lineSign r a) := by
      dsimp only [p₁]; rw [lineSign_segLerp_eq, lineSign_segLerp_eq]; ring
    by_cases h0 : lineSign r p₁ = 0
    · have hd_ne : lineSign r b - lineSign r a ≠ 0 := by
        intro hd
        have h1 : lineSign r p₁ = lineSign r a := by
          dsimp only [p₁]; rw [lineSign_segLerp_eq, hd, mul_zero, add_zero]
        exact ha_av r hr (h1.symm.trans h0)
      rw [hdiff_eq, h0, zero_add]
      exact ⟨mul_ne_zero (ne_of_gt hε_pos) hd_ne, fun h ↦ absurd rfl h⟩
    · have hmem_c : |lineSign r p₁| / (2 * (|lineSign r b - lineSign r a| + 1)) ∈ cands :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr, h0⟩, rfl⟩)
      have hε_r : ε ≤ |lineSign r p₁| / (2 * (|lineSign r b - lineSign r a| + 1)) :=
        Finset.min'_le cands _ hmem_c
      have hden_pos : (0 : ℝ) < 2 * (|lineSign r b - lineSign r a| + 1) := by
        linarith [abs_nonneg (lineSign r b - lineSign r a)]
      have hmul_le : ε * (2 * (|lineSign r b - lineSign r a| + 1)) ≤ |lineSign r p₁| :=
        (le_div_iff₀ hden_pos).mp hε_r
      have hstep_lt : |ε * (lineSign r b - lineSign r a)| < |lineSign r p₁| := by
        rw [abs_mul, abs_of_pos hε_pos]
        have h1 : ε * |lineSign r b - lineSign r a| < ε * (2 * (|lineSign r b - lineSign r a| +
          1)) := by
          nlinarith [abs_nonneg (lineSign r b - lineSign r a)]
        linarith
      have hsame : (0 : ℝ) < lineSign r p₁ * lineSign r (segLerp a b (s + ε)) := by
        rw [hdiff_eq]
        have habs := abs_lt.mp hstep_lt
        rcases lt_or_gt_of_ne h0 with hp | hp
        · rw [abs_of_neg hp] at habs
          exact mul_pos_of_neg_of_neg hp (by linarith)
        · rw [abs_of_pos hp] at habs
          exact mul_pos hp (by linarith)
      exact ⟨fun hz ↦ by rw [hz, mul_zero] at hsame; exact lt_irrefl _ hsame, fun _ ↦ hsame⟩

/-- Shrinks any open-box antipodal competitor pair `(q₁, q₂)` onto `R*`-avoiding points on the
inner chains `P_j × Q_j` without increasing `redCrossCount`. -/
private lemma shrink_pair_to_inner_chains {Bstar Rstar : List (ℝ × ℝ)} {box : BoundingBox}
    {arrB arrBR : Arrangement} {σB : ℕ → (Fin Bstar.length → Bool)}
    (hinv : ArrInvWith Bstar box arrB σB) (hbox : box.Valid (Bstar ++ Rstar))
    (hm_pos : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1)
    (href : MultiRefines Bstar Rstar arrB arrBR)
    {j : ℕ} (hj : j < Bstar.length) {q₁ q₂ : ℝ × ℝ}
    (hb₁ : openBox box q₁) (hb₂ : openBox box q₂)
    (hc₁ : InCell Bstar (sigmaLeft Bstar.length j) q₁)
    (hc₂ : InCell Bstar (sigmaRight Bstar.length j) q₂)
    (hq₁_av : ∀ r ∈ Rstar, lineSign r q₁ ≠ 0) (hq₂_av : ∀ r ∈ Rstar, lineSign r q₂ ≠ 0) :
    let eL := arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega)
    let eR := arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega)
    ∃ e₁ ∈ (extractInnerChainM arrB eL).ret, ∃ u₁ : ℝ, (0 : ℝ) ≤ u₁ ∧ u₁ ≤ 1 ∧
      ∃ e₂ ∈ (extractInnerChainM arrB eR).ret, ∃ u₂ : ℝ, (0 : ℝ) ≤ u₂ ∧ u₂ ≤ 1 ∧
        let p₁ := segLerp (getEdge arrB e₁).pStart (getEdge arrB e₁).pEnd u₁
        let p₂ := segLerp (getEdge arrB e₂).pStart (getEdge arrB e₂).pEnd u₂
        (∀ r ∈ Rstar, lineSign r p₁ ≠ 0) ∧ (∀ r ∈ Rstar, lineSign r p₂ ≠ 0) ∧
        redCrossCount Rstar p₁ p₂ ≤ redCrossCount Rstar q₁ q₂ := by
  dsimp only
  have hboxB : box.Valid Bstar := BoundingBox.Valid.of_append_left hbox
  set eL := arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega)
  set eR := arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega)
  have hch := extractInnerChainM_antipodal_spec hinv hboxB hm_pos hsort hj
  dsimp only at hch
  obtain ⟨hfL, hfR, hσL, hσR, hcP, _, hcQ, _⟩ := hch
  have hgetL : arrB.faces.getD (getEdge arrB eL).face ⟨[]⟩ =
      arrB.faces[(getEdge arrB eL).face]'hfL := by
    unfold Array.getD
    split_ifs with h
    · rfl
    · exact absurd hfL h
  have hgetR : arrB.faces.getD (getEdge arrB eR).face ⟨[]⟩ =
      arrB.faces[(getEdge arrB eR).face]'hfR := by
    unfold Array.getD
    split_ifs with h
    · rfl
    · exact absurd hfR h
  -- `q₁ ≠ q₂` because they lie on strictly opposite sides of `Bstar[0]`.
  have hq_ne : q₁ ≠ q₂ := by
    intro heq; subst heq
    have h1 := hc₁ ⟨0, hm_pos⟩; have h2 := hc₂ ⟨0, hm_pos⟩
    rw [sigmaRight_eq_not_sigmaLeft] at h2
    cases hs : sigmaLeft Bstar.length j ⟨0, hm_pos⟩ <;>
      simp only [hs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
      linarith
  have hd1 : (q₂.1 - q₁.1, q₂.2 - q₁.2) ≠ (0, 0) := fun h ↦ hq_ne (Prod.ext
    (by have := congrArg Prod.fst h; dsimp only at this; linarith)
    (by have := congrArg Prod.snd h; dsimp only at this; linarith))
  have hd2 : (q₁.1 - q₂.1, q₁.2 - q₂.2) ≠ (0, 0) := fun h ↦ hq_ne (Prod.ext
    (by have := congrArg Prod.fst h; dsimp only at this; linarith)
    (by have := congrArg Prod.snd h; dsimp only at this; linarith))
  -- Shoot ray `q₁ → q₂` inside `fL`, and ray `q₂ → q₁` inside `fR`.
  have hhit1 := ray_hit_face_boundary hinv hboxB hfL hb₁ (hσL.symm ▸ hc₁) hd1
  have hhit2 := ray_hit_face_boundary hinv hboxB hfR hb₂ (hσR.symm ▸ hc₂) hd2
  obtain ⟨t₁, ht₁_pos, e₁, he₁_f, s₁, hs₁0, hs₁1, hp₁_eq, _, hp₁_cell⟩ := hhit1
  obtain ⟨t₂, ht₂_pos, e₂, he₂_f, s₂, hs₂0, hs₂1, hp₂_eq, _, hp₂_cell⟩ := hhit2
  rw [hσL] at hp₁_cell; rw [hσR] at hp₂_cell
  -- Both hit parameters satisfy `t₁ < 1` and `t₂ < 1` (cannot pass through opposite cell).
  have ht₁_lt1 : t₁ < 1 := by
    by_contra hge; push Not at hge
    have h1 := hc₁ ⟨0, hm_pos⟩; have h2 := hc₂ ⟨0, hm_pos⟩; have hp := hp₁_cell ⟨0, hm_pos⟩
    rw [sigmaRight_eq_not_sigmaLeft] at h2
    cases hs : sigmaLeft Bstar.length j ⟨0, hm_pos⟩ <;>
      simp only [hs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        affEval_eq_mul_add]
        at h1 h2 hp <;> nlinarith
  have ht₂_lt1 : t₂ < 1 := by
    by_contra hge; push Not at hge
    have h1 := hc₁ ⟨0, hm_pos⟩; have h2 := hc₂ ⟨0, hm_pos⟩; have hp := hp₂_cell ⟨0, hm_pos⟩
    rw [sigmaRight_eq_not_sigmaLeft] at h2 hp
    cases hs : sigmaLeft Bstar.length j ⟨0, hm_pos⟩ <;>
      simp only [hs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        affEval_eq_mul_add]
        at h1 h2 hp <;> nlinarith
  -- Because `0 < t₁, t₂ < 1`, both hits lie in `openBox box`, so neither edge can be a box wall!
  have hit_not_wall : ∀ {f e : ℕ} (hf : f < arrB.faces.size) (he : e ∈ arrB.faces[f].edges)
      {s : ℝ} (hs0 : (0 : ℝ) ≤ s) (hs1 : s ≤ 1),
      openBox box (segLerp (getEdge arrB e).pStart (getEdge arrB e).pEnd s) →
      ∀ w : Wall, (getEdge arrB e).tag ≠ .wall w := by
    intro f e hf he s hs0 hs1 hob w htag
    have hlt := hinv.face_edges_lt f hf e he
    have hdir := (hinv.edge_geom e hlt).dir
    rw [getEdge_eq arrB hlt] at htag
    rw [getEdge_eq arrB hlt] at hob
    simp only [openBox_iff, segLerp_eq_mk] at hob
    cases w with
    | bot => rw [edgeDirOK_of_wall_bot htag] at hdir; nlinarith
    | right => rw [edgeDirOK_of_wall_right htag] at hdir; nlinarith
    | top => rw [edgeDirOK_of_wall_top htag] at hdir; nlinarith
    | left => rw [edgeDirOK_of_wall_left htag] at hdir; nlinarith
  have hob1 : openBox box (segLerp (getEdge arrB e₁).pStart (getEdge arrB e₁).pEnd s₁) := by
    rw [← hp₁_eq]
    exact openBox_of_onOpenSeg hb₁ hb₂ ⟨t₁, ht₁_pos, ht₁_lt1, rfl⟩
  have hob2 : openBox box (segLerp (getEdge arrB e₂).pStart (getEdge arrB e₂).pEnd s₂) := by
    rw [← hp₂_eq]
    exact openBox_of_onOpenSeg hb₂ hb₁ ⟨t₂, ht₂_pos, ht₂_lt1, rfl⟩
  have he₁_chain : e₁ ∈ (extractInnerChainM arrB eL).ret := by
    by_contra hnot
    have hmem_f : e₁ ∈ (arrB.faces.getD (getEdge arrB eL).face ⟨[]⟩).edges.filter
        (fun e ↦ decide (e ∉ (extractInnerChainM arrB eL).ret)) := by
      rw [List.mem_filter, hgetL]; exact ⟨he₁_f, by simp [hnot]⟩
    have hmem_w := hcP.walls_perm.mem_iff.mp hmem_f
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem_w
      rcases hmem_w with rfl | rfl | rfl
      · obtain ⟨hlt, htag⟩ := hinv.leftWall_ok.mem_ok _ (List.getElem_mem _)
        exact hit_not_wall hfL he₁_f hs₁0 hs₁1 hob1 .left (by rw [getEdge_eq arrB hlt]; exact htag)
      · obtain ⟨hlt, htag⟩ := hinv.rightWall_ok.mem_ok _ (List.getElem_mem _)
        exact hit_not_wall hfL he₁_f hs₁0 hs₁1 hob1 .right (by rw [getEdge_eq arrB hlt]; exact htag)
      · obtain ⟨hlt, htag, _, _⟩ := hinv.topWall_ok
        exact hit_not_wall hfL he₁_f hs₁0 hs₁1 hob1 .top (by rw [getEdge_eq arrB hlt]; exact htag)
    · simp only [hj0, ↓reduceIte, List.mem_singleton] at hmem_w
      subst hmem_w
      obtain ⟨hlt, htag⟩ := hinv.leftWall_ok.mem_ok _ (List.getElem_mem _)
      exact hit_not_wall hfL he₁_f hs₁0 hs₁1 hob1 .left (by rw [getEdge_eq arrB hlt]; exact htag)
  have he₂_chain : e₂ ∈ (extractInnerChainM arrB eR).ret := by
    by_contra hnot
    have hmem_f : e₂ ∈ (arrB.faces.getD (getEdge arrB eR).face ⟨[]⟩).edges.filter
        (fun e ↦ decide (e ∉ (extractInnerChainM arrB eR).ret)) := by
      rw [List.mem_filter, hgetR]; exact ⟨he₂_f, by simp [hnot]⟩
    have hmem_w := hcQ.walls_perm.mem_iff.mp hmem_f
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem_w
      rcases hmem_w with rfl | rfl | rfl
      · obtain ⟨hlt, htag⟩ := hinv.rightWall_ok.mem_ok _ (List.getElem_mem _)
        exact hit_not_wall hfR he₂_f hs₂0 hs₂1 hob2 .right (by rw [getEdge_eq arrB hlt]; exact htag)
      · obtain ⟨hlt, htag⟩ := hinv.leftWall_ok.mem_ok _ (List.getElem_mem _)
        exact hit_not_wall hfR he₂_f hs₂0 hs₂1 hob2 .left (by rw [getEdge_eq arrB hlt]; exact htag)
      · obtain ⟨hlt, htag, _, _⟩ := hinv.botWall_ok
        exact hit_not_wall hfR he₂_f hs₂0 hs₂1 hob2 .bot (by rw [getEdge_eq arrB hlt]; exact htag)
    · simp only [hj0, ↓reduceIte, List.mem_singleton] at hmem_w
      subst hmem_w
      obtain ⟨hlt, htag⟩ := hinv.rightWall_ok.mem_ok _ (List.getElem_mem _)
      exact hit_not_wall hfR he₂_f hs₂0 hs₂1 hob2 .right (by rw [getEdge_eq arrB hlt]; exact htag)
  -- Nudge `s₁, s₂` slightly along `e₁, e₂` to avoid all `r ∈ Rstar`.
  have he₁_av : ∀ r ∈ Rstar,
      lineSign r (getEdge arrB e₁).pStart ≠ 0 ∧ lineSign r (getEdge arrB e₁).pEnd ≠ 0 := by
    intro r hr; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have hw := walkSubChainM_spec href (hinv.face_edges_lt _ hfL e₁ he₁_f)
    exact ⟨(hw.2.2.2.2 ⟨k, hk⟩).1, (hw.2.2.2.2 ⟨k, hk⟩).2.1⟩
  have he₂_av : ∀ r ∈ Rstar,
      lineSign r (getEdge arrB e₂).pStart ≠ 0 ∧ lineSign r (getEdge arrB e₂).pEnd ≠ 0 := by
    intro r hr; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have hw := walkSubChainM_spec href (hinv.face_edges_lt _ hfR e₂ he₂_f)
    exact ⟨(hw.2.2.2.2 ⟨k, hk⟩).1, (hw.2.2.2.2 ⟨k, hk⟩).2.1⟩
  obtain ⟨u₁, hu₁0, hu₁1, hu₁_ok⟩ := nudge_on_edge_off_lines hs₁0 hs₁1
    (fun r hr ↦ (he₁_av r hr).1) (fun r hr ↦ (he₁_av r hr).2)
  obtain ⟨u₂, hu₂0, hu₂1, hu₂_ok⟩ := nudge_on_edge_off_lines hs₂0 hs₂1
    (fun r hr ↦ (he₂_av r hr).1) (fun r hr ↦ (he₂_av r hr).2)
  refine ⟨e₁, he₁_chain, u₁, hu₁0, hu₁1, e₂, he₂_chain, u₂, hu₂0, hu₂1,
    fun r hr ↦ (hu₁_ok r hr).1, fun r hr ↦ (hu₂_ok r hr).1, ?_⟩
  -- Every red line strictly crossed by `p₁' -- p₂'` is strictly crossed by `q₁ -- q₂`!
  simp only [redCrossCount_eq_filter_length]
  have hsub : ((List.range Rstar.length).filter (fun k ↦
      let r := Rstar.getD k (0, 0)
      decProp (lineSign r (segLerp (getEdge arrB e₁).pStart (getEdge arrB e₁).pEnd u₁) *
        lineSign r (segLerp (getEdge arrB e₂).pStart (getEdge arrB e₂).pEnd u₂) < 0))).toFinset ⊆
      ((List.range Rstar.length).filter (fun k ↦
        let r := Rstar.getD k (0, 0)
        decProp (lineSign r q₁ * lineSign r q₂ < 0))).toFinset := by
    intro k hk
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, decProp_eq_true] at hk ⊢
    obtain ⟨hk_lt, hcr⟩ := hk
    refine ⟨hk_lt, ?_⟩
    rw [list_getD_eq Rstar k (0, 0) hk_lt] at hcr ⊢
    set r := Rstar[k]
    have hr_mem : r ∈ Rstar := List.getElem_mem hk_lt
    -- Note `p₁ = segLerp q₁ q₂ t₁` and `p₂ = segLerp q₁ q₂ (1 - t₂)`.
    have hp₁_lerp : segLerp (getEdge arrB e₁).pStart (getEdge arrB e₁).pEnd s₁ =
        segLerp q₁ q₂ t₁ := by rw [← hp₁_eq]; rfl
    have hp₂_lerp : segLerp (getEdge arrB e₂).pStart (getEdge arrB e₂).pEnd s₂ =
        segLerp q₁ q₂ (1 - t₂) := by
      rw [← hp₂_eq]; ext <;> simp only [segLerp_eq_mk] <;> ring
    by_cases hz1 : lineSign r (segLerp (getEdge arrB e₁).pStart (getEdge arrB e₁).pEnd s₁) = 0
    · rw [hp₁_lerp, lineSign_segLerp_eq] at hz1
      have hconv : lineSign r q₁ + t₁ * (lineSign r q₂ - lineSign r q₁) =
          (1 - t₁) * lineSign r q₁ + t₁ * lineSign r q₂ := by ring
      rw [hconv] at hz1
      rcases lt_or_gt_of_ne (hq₁_av r hr_mem) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (hq₂_av r hr_mem) with h2 | h2
      · exfalso; nlinarith
      · exact mul_neg_of_neg_of_pos h1 h2
      · exact mul_neg_of_pos_of_neg h1 h2
      · exfalso; nlinarith
    · by_cases hz2 : lineSign r (segLerp (getEdge arrB e₂).pStart (getEdge arrB e₂).pEnd s₂) = 0
      · rw [hp₂_lerp, lineSign_segLerp_eq] at hz2
        have hconv : lineSign r q₁ + (1 - t₂) * (lineSign r q₂ - lineSign r q₁) =
            t₂ * lineSign r q₁ + (1 - t₂) * lineSign r q₂ := by ring
        rw [hconv] at hz2
        rcases lt_or_gt_of_ne (hq₁_av r hr_mem) with h1 | h1 <;>
          rcases lt_or_gt_of_ne (hq₂_av r hr_mem) with h2 | h2
        · exfalso; nlinarith
        · exact mul_neg_of_neg_of_pos h1 h2
        · exact mul_neg_of_pos_of_neg h1 h2
        · exfalso; nlinarith
      · have hs1_same := (hu₁_ok r hr_mem).2 hz1
        have hs2_same := (hu₂_ok r hr_mem).2 hz2
        have hcr_raw : lineSign r (segLerp q₁ q₂ t₁) * lineSign r (segLerp q₁ q₂ (1 - t₂)) < 0 := by
          rw [← hp₁_lerp, ← hp₂_lerp]
          exact sign_mul_neg_of_pos_neg hs1_same
            (by
              rw [mul_comm]
              exact sign_mul_neg_of_pos_neg hs2_same (by simpa [mul_comm] using hcr))
        exact lineSign_strict_of_subseg (le_of_lt ht₁_pos) (le_of_lt ht₁_lt1)
          (by linarith) (by linarith) hcr_raw
  have hcard := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hcard

/-! ### Section 4: Theorem 7.2 (`bowtieRedOutliersM`, `O(n²)`) -/

/-- Totalized bowtie constructor from a dual pair `(p, q)`. -/
noncomputable def bowtieOfDualPairSafe (p q : ℝ × ℝ) : DoubleWedge :=
  if h : p.1 ≠ q.1 then bowtieOfDualPair p q h
  else bowtieOfDualPair (0, 0) (1, 0) (by norm_num)

/-- Computes `max_{p ∈ xs} (|p.1| + |p.2| + 1)` in `|xs|` ticks (for the `B = []` fast path). -/
private noncomputable def maxAbsSumM : List (ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], acc => pure acc
  | p :: rest, acc => do
    tick1
    maxAbsSumM rest (max acc (|p.1| + |p.2| + 1))

private lemma maxAbsSumM_spec (xs : List (ℝ × ℝ)) (acc : ℝ) :
    let res := maxAbsSumM xs acc
    acc ≤ res.ret ∧ (∀ p ∈ xs, |p.1| + |p.2| < res.ret) ∧ res.time = xs.length := by
  induction xs generalizing acc with
  | nil => simp [maxAbsSumM]
  | cons p rest ih =>
    simp only [maxAbsSumM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      List.length_cons]
    have hih := ih (max acc (|p.1| + |p.2| + 1))
    refine ⟨le_trans (le_max_left _ _) hih.1, ?_, by omega⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hih.1
    · exact hih.2.1 q hmem

/-- Maps primal points `p` to dual lines `(p.1, -p.2)` in `|xs|` ticks. -/
private def dualizePointsM : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ))
  | [] => pure []
  | p :: rest => do
    tick1
    let tl ← dualizePointsM rest
    pure ((p.1, -p.2) :: tl)

private lemma dualizePointsM_spec (xs : List (ℝ × ℝ)) :
    (dualizePointsM xs).ret = xs.map (fun p ↦ (p.1, -p.2)) ∧
    (dualizePointsM xs).time = xs.length := by
  induction xs with
  | nil => simp [dualizePointsM]
  | cons p rest ih =>
    simp only [dualizePointsM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      TimeM.ret_pure, TimeM.time_pure, add_zero, List.map_cons, List.length_cons, ih.1, ih.2]
    exact ⟨trivial, by omega⟩

/-- Loops `antipodalOptimalSegmentM` over `j = j0, ..., j0 + rem - 1`, tracking the best pair. -/
private noncomputable def loopAntipodalM (Bstar Rstar : List (ℝ × ℝ)) (Rarr : Array (ℝ × ℝ))
    (arrB arrBR : Arrangement) :
    ℕ → ℕ → (((ℝ × ℝ) × (ℝ × ℝ)) × ℕ) → TimeM ℕ (((ℝ × ℝ) × (ℝ × ℝ)) × ℕ)
  | 0, _, best => pure best
  | rem + 1, j, best => do
    let cand ← antipodalOptimalSegmentM Bstar Rstar Rarr arrB arrBR j
    let best' := if cand.2 < best.2 then cand else best
    loopAntipodalM Bstar Rstar Rarr arrB arrBR rem (j + 1) best'

private lemma loopAntipodalM_spec (Bstar Rstar : List (ℝ × ℝ)) (Rarr : Array (ℝ × ℝ))
    (arrB arrBR : Arrangement) (rem j0 : ℕ) (best : ((ℝ × ℝ) × (ℝ × ℝ)) × ℕ) :
    let res := loopAntipodalM Bstar Rstar Rarr arrB arrBR rem j0 best
    res.time = ((List.range rem).map (fun k ↦
      (antipodalOptimalSegmentM Bstar Rstar Rarr arrB arrBR (j0 + k)).time)).sum ∧
    res.ret.2 ≤ best.2 ∧
    (res.ret = best ∨ ∃ k < rem,
      res.ret = (antipodalOptimalSegmentM Bstar Rstar Rarr arrB arrBR (j0 + k)).ret) ∧
    (∀ k < rem, res.ret.2 ≤
      (antipodalOptimalSegmentM Bstar Rstar Rarr arrB arrBR (j0 + k)).ret.2) := by
  induction rem generalizing j0 best with
  | zero => simp [loopAntipodalM]
  | succ rem ih =>
    dsimp only
    unfold loopAntipodalM
    simp only [TimeM.ret_bind, TimeM.time_bind]
    set cand := (antipodalOptimalSegmentM Bstar Rstar Rarr arrB arrBR j0).ret
    set best' := if cand.2 < best.2 then cand else best
    obtain ⟨ht, hle, hmem, hmin⟩ := ih (j0 + 1) best'
    have hbest'_le : best'.2 ≤ best.2 ∧ best'.2 ≤ cand.2 := by
      dsimp only [best']; split_ifs <;> omega
    have hrange : List.range (rem + 1) = 0 :: (List.range rem).map (· + 1) :=
      List.range_succ_eq_map
    refine ⟨?_, le_trans hle hbest'_le.1, ?_, ?_⟩
    · rw [hrange, List.map_cons, List.sum_cons, List.map_map, ht, add_zero]
      congr 2; apply List.map_congr_left
      intro k _; dsimp only [Function.comp_apply]
      have hidx : j0 + (k + 1) = j0 + 1 + k := by omega
      rw [hidx]
    · rcases hmem with hEq | ⟨k, hk, hEq⟩
      · rw [hEq]
        dsimp only [best']; split_ifs
        · right; exact ⟨0, by omega, by simp [cand]⟩
        · left; rfl
      · right; refine ⟨k + 1, by omega, ?_⟩
        have hidx : j0 + (k + 1) = j0 + 1 + k := by omega
        rwa [hidx]
    · intro k hk
      cases k with
      | zero => simpa [cand] using le_trans hle hbest'_le.2
      | succ k' =>
        have hidx : j0 + (k' + 1) = j0 + 1 + k' := by omega
        rw [hidx]; exact hmin k' (by omega)

/-- **Theorem 7.2 Algorithm (`main.tex:940-942`)**: constructs a bowtie double wedge containing all
points of `B` (`kB = 0`) and minimizing red outliers `kR` in `O(n²)` time. -/
noncomputable def bowtieRedOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ DoubleWedge :=
  match B with
  | [] => do
    let M ← maxAbsSumM R 1
    pure (bowtieOfDualPair (0, M) (1, M) (by norm_num))
  | _ :: _ => do
    let Bsorted ← sortByKeyM Prod.fst B
    let Bstar ← dualizePointsM Bsorted
    let Rstar ← dualizePointsM R
    let Rarr ← listToArrayM Rstar
    let (_, arrB, arrBR) ← buildTwoLayerArrangementM Bstar Rstar
    let init : ((ℝ × ℝ) × (ℝ × ℝ)) × ℕ := (((0, 0), (1, 0)), Rstar.length + 1)
    let ((pStar, qStar), _) ← loopAntipodalM Bstar Rstar Rarr arrB arrBR Bstar.length 0 init
    pure (bowtieOfDualPairSafe pStar qStar)

/-- Helper: `kR R.toFinset (bowtieOfDualPair p q hne).region = redCrossCount Rstar p q` when
`R.Nodup` and `Rstar = R.map (fun r ↦ (r.1, -r.2))`. -/
private lemma kR_bowtie_eq_redCrossCount {R : List (ℝ × ℝ)} (hRnd : R.Nodup)
    {p q : ℝ × ℝ} (hne : p.1 ≠ q.1) :
    kR R.toFinset (bowtieOfDualPair p q hne).region =
      redCrossCount (R.map (fun r ↦ (r.1, -r.2))) p q := by
  classical
  rw [kR_eq_card]
  simp only [redCrossCount_eq_filter_length]
  have hmap_len : (R.map (fun r ↦ (r.1, -r.2))).length = R.length := by simp
  have h1 : (redOutliers R.toFinset (bowtieOfDualPair p q hne).region).card =
      (R.filter (fun r ↦ decProp (lineSign (r.1, -r.2) p * lineSign (r.1,
        -r.2) q < 0))).length := by
    rw [← List.toFinset_card_of_nodup (hRnd.filter _)]
    congr 1; ext r
    simp only [mem_redOutliers, List.mem_toFinset, List.mem_filter, decProp_eq_true,
      mem_interior_bowtieOfDualPair_iff hne r]
  rw [h1]
  have hR_eq : R = (List.range R.length).map (fun k ↦ R.getD k (0, 0)) := by
    apply List.ext_getElem
    · simp
    · intro k hk _; simp only [List.getElem_map, List.getElem_range]
      exact (list_getD_eq R k (0, 0) hk).symm
  conv_lhs => rw [hR_eq, List.filter_map, List.length_map]
  rw [hmap_len]
  congr 1; apply List.filter_congr
  intro k hk
  have hk_lt : k < R.length := List.mem_range.mp hk
  dsimp only [Function.comp_apply]
  rw [list_getD_eq R k (0, 0) hk_lt,
    list_getD_eq (R.map (fun r ↦ (r.1, -r.2))) k (0, 0) (by simp [hk_lt]), List.getElem_map]

/-- **Theorem 7.2 (`main.tex:940-942`)**: Given two point sets `B, R ⊂ ℝ²` of size at most `n` in
general position, `bowtieRedOutliersM B R` constructs a bowtie double wedge containing all points
of `B` (`kB = 0`) and minimizing the number of red outliers `kR` in `O(n²)` time. -/
theorem thm_bowtie_red_outliers :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := bowtieRedOutliersM B R
      res.ret.kind = .bowtie ∧
      kB B.toFinset res.ret.region = 0 ∧
      (∀ W : DoubleWedge, W.kind = .bowtie →
        kB B.toFinset W.region = 0 →
        kR R.toFinset res.ret.region ≤ kR R.toFinset W.region) ∧
      res.time ≤ C * (n + 1) ^ 2 := by
  refine ⟨450, fun n B R hBnd hRnd hBn hRn hgp ↦ ?_⟩
  cases hB_eq : B with
  | nil =>
    dsimp only
    unfold bowtieRedOutliersM
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
    have hM := maxAbsSumM_spec R 1
    dsimp only at hM
    set M := (maxAbsSumM R 1).ret
    have hkR0 : kR R.toFinset (bowtieOfDualPair (0, M) (1, M) (by norm_num)).region = 0 := by
      rw [kR_bowtie_eq_redCrossCount hRnd (by norm_num)]
      simp only [redCrossCount_eq_filter_length]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro k hk hcr
      have hk_lt : k < (R.map (fun r ↦ (r.1, -r.2))).length := List.mem_range.mp hk
      have hkR : k < R.length := by simpa using hk_lt
      rw [list_getD_eq _ k (0, 0) hk_lt, List.getElem_map, decProp_eq_true] at hcr
      have hlt := hM.2.1 R[k] (List.getElem_mem hkR)
      simp only [lineSign_eq_sub, affEval_eq_mul_add] at hcr
      have h1 : (0 : ℝ) < M - (R[k].1 * 0 + -R[k].2) := by
        linarith [neg_abs_le R[k].2, abs_nonneg R[k].1]
      have h2 : (0 : ℝ) < M - (R[k].1 * 1 + -R[k].2) := by
        linarith [le_abs_self R[k].1, neg_abs_le R[k].2]
      nlinarith
    refine ⟨bowtieOfDualPair_kind _ _ _, by simp [kB_empty],
      fun W _ _ ↦ by rw [hkR0]; exact Nat.zero_le _, ?_⟩
    rw [hM.2.2]; nlinarith
  | cons b₀ bRest =>
    subst hB_eq
    dsimp only
    unfold bowtieRedOutliersM
    dsimp only
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
    set B' := b₀ :: bRest
    have hm_pos : 0 < B'.length := by simp [B']
    set Bsorted := (sortByKeyM Prod.fst B').ret
    have hBperm : Bsorted.Perm B' := sortByKeyM_perm Prod.fst B'
    have hBsort_pw : Bsorted.Pairwise (fun a b ↦ a.1 ≤ b.1) := sortByKeyM_sorted Prod.fst B'
    have hBsorted_nd : Bsorted.Nodup := (hBperm.nodup_iff).mpr hBnd
    have hBsorted_fin : Bsorted.toFinset = B'.toFinset := by ext x; simp [hBperm.mem_iff]
    have hBsorted_len : Bsorted.length = B'.length := hBperm.length_eq
    have hdualB := dualizePointsM_spec Bsorted
    have hdualR := dualizePointsM_spec R
    set Bstar := (dualizePointsM Bsorted).ret
    set Rstar := (dualizePointsM R).ret
    have hBstar_eq : Bstar = Bsorted.map (fun p ↦ (p.1, -p.2)) := hdualB.1
    have hRstar_eq : Rstar = R.map (fun p ↦ (p.1, -p.2)) := hdualR.1
    have hBstar_len : Bstar.length = B'.length := by rw [hBstar_eq, List.length_map, hBsorted_len]
    have hRstar_len : Rstar.length = R.length := by rw [hRstar_eq, List.length_map]
    -- Strictly increasing slopes on `Bstar` from `GeneralPosition.distinctX`.
    have hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1 := by
      intro a b hab
      have ha' : a.1 < Bsorted.length := by omega
      have hb' : b.1 < Bsorted.length := by omega
      have hle : Bsorted[a.1].1 ≤ Bsorted[b.1].1 :=
        (List.pairwise_iff_getElem.mp hBsort_pw) a.1 b.1 ha' hb' hab
      have hne_pt : Bsorted[a.1] ≠ Bsorted[b.1] := fun heq ↦ by
        have := (List.Nodup.getElem_inj_iff hBsorted_nd).mp heq; omega
      have hne_x : Bsorted[a.1].1 ≠ Bsorted[b.1].1 :=
        hgp.distinctX _
          (Finset.mem_union_left _ (hBsorted_fin ▸ List.mem_toFinset.mpr (List.getElem_mem ha'))) _
          (Finset.mem_union_left _ (hBsorted_fin ▸ List.mem_toFinset.mpr (List.getElem_mem hb')))
          hne_pt
      simp only [Fin.getElem_fin, hBstar_eq, List.getElem_map]
      exact lt_of_le_of_ne hle hne_x
    -- `LinesGP (Bstar ++ Rstar)` via `dualLines_linesGP`.
    have hgp_lines : LinesGP (Bstar ++ Rstar) := by
      have hdisj : ∀ b ∈ Bsorted, ∀ r ∈ R, b ≠ r := fun b hb r hr heq ↦ by
        subst heq
        exact Finset.disjoint_left.mp hgp.disjoint
          (hBsorted_fin ▸ List.mem_toFinset.mpr hb) (List.mem_toFinset.mpr hr)
      have hnd_all : (Bsorted ++ R).Nodup := List.nodup_append.mpr ⟨hBsorted_nd, hRnd, hdisj⟩
      have hsub_all : ∀ p ∈ Bsorted ++ R, p ∈ B'.toFinset ∪ R.toFinset := fun p hp ↦ by
        rcases List.mem_append.mp hp with hb | hr
        · exact Finset.mem_union_left _ (hBsorted_fin ▸ List.mem_toFinset.mpr hb)
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hr)
      have h := dualLines_linesGP hgp hnd_all hsub_all
      simpa only [List.map_append, ← hBstar_eq, ← hRstar_eq] using h
    -- Two-layer arrangement specification.
    have htwo := buildTwoLayerArrangementM_spec hgp_lines
    dsimp only at htwo
    obtain ⟨hbox, ⟨σB, hinvB⟩, _, href, _, harrB_e, _, _, htwo_t⟩ := htwo
    set box := (buildTwoLayerArrangementM Bstar Rstar).ret.1
    set arrB := (buildTwoLayerArrangementM Bstar Rstar).ret.2.1
    set arrBR := (buildTwoLayerArrangementM Bstar Rstar).ret.2.2
    -- Loop over `j = 0, ..., Bstar.length - 1`.
    set init : ((ℝ × ℝ) × (ℝ × ℝ)) × ℕ := (((0, 0), (1, 0)), Rstar.length + 1)
    have hloop := loopAntipodalM_spec Bstar Rstar Rstar.toArray arrB arrBR Bstar.length 0 init
    dsimp only at hloop
    obtain ⟨hloop_t, _, hloop_mem, hloop_min⟩ := hloop
    have hlem : ∀ (j : ℕ) (hj : j < Bstar.length),
        let res := antipodalOptimalSegmentM Bstar Rstar Rstar.toArray arrB arrBR j
        res.ret.1.1.1 ≠ res.ret.1.2.1 ∧
        closedBox box res.ret.1.1 ∧ InClosedCell Bstar (sigmaLeft Bstar.length j) res.ret.1.1 ∧
        closedBox box res.ret.1.2 ∧ InClosedCell Bstar (sigmaRight Bstar.length j) res.ret.1.2 ∧
        res.ret.2 = redCrossCount Rstar res.ret.1.1 res.ret.1.2 ∧
        (∀ e₁ ∈ (extractInnerChainM arrB
            (arrB.leftWall[j]'(by rw [hinvB.leftWall_len]; omega))).ret,
          ∀ u₁ : ℝ, (0 : ℝ) ≤ u₁ → u₁ ≤ 1 →
          ∀ e₂ ∈ (extractInnerChainM arrB
            (arrB.rightWall[j]'(by rw [hinvB.rightWall_len]; omega))).ret,
          ∀ u₂ : ℝ, (0 : ℝ) ≤ u₂ → u₂ ≤ 1 →
          let p := segLerp (getEdge arrB e₁).pStart (getEdge arrB e₁).pEnd u₁
          let q := segLerp (getEdge arrB e₂).pStart (getEdge arrB e₂).pEnd u₂
          (∀ r ∈ Rstar, lineSign r p ≠ 0) → (∀ r ∈ Rstar, lineSign r q ≠ 0) →
          redCrossCount Rstar res.ret.1.1 res.ret.1.2 ≤ redCrossCount Rstar p q) ∧
        res.time ≤
          3 * (Rstar.filter (isSplitLine Bstar j)).length *
              (Rstar.filter (isSplitLine Bstar j)).length +
          15 * ((arrB.faces.getD (getEdge arrB (arrB.leftWall.getD j 0)).face ⟨[]⟩).edges.length +
                (arrB.faces.getD (getEdge arrB (arrB.rightWall.getD j 0)).face ⟨[]⟩).edges.length) +
          25 * Rstar.length + 12 := by
      intro j hj
      have h := lem_antipodal_optimal_segment hinvB hbox hgp_lines (by omega) hsort href hj
      dsimp only at h
      rw [list_getD_eq arrB.leftWall j 0 (by rw [hinvB.leftWall_len]; omega),
        list_getD_eq arrB.rightWall j 0 (by rw [hinvB.rightWall_len]; omega)]
      exact h
    -- Winning pair comes from some `jStar < Bstar.length`.
    have hlistToArr := listToArrayM_spec Rstar
    simp only [hlistToArr.1]
    set loopRes := (loopAntipodalM Bstar Rstar Rstar.toArray arrB arrBR Bstar.length 0 init).ret
    have hjStar_ex : ∃ jStar < Bstar.length,
        loopRes = (antipodalOptimalSegmentM Bstar Rstar Rstar.toArray arrB arrBR jStar).ret := by
      rcases hloop_mem with hEq | ⟨k, hk, hEq⟩
      · exfalso
        have h0 := hloop_min 0 (by omega)
        have h0_lem := hlem 0 (by omega)
        dsimp only at h0_lem
        have hrc_le : redCrossCount Rstar
            (antipodalOptimalSegmentM Bstar Rstar Rstar.toArray arrB arrBR 0).ret.1.1
            (antipodalOptimalSegmentM Bstar Rstar Rstar.toArray arrB arrBR 0).ret.1.2 ≤
            Rstar.length := by
          simp only [redCrossCount_eq_filter_length]; exact le_trans (List.length_filter_le _ _)
            (by simp)
        have h0_eq := h0_lem.2.2.2.2.2.1
        have h1 : loopRes.2 = Rstar.length + 1 := congrArg Prod.snd hEq
        simp only [zero_add] at h0
        omega
      · exact ⟨k, hk, by simpa only [zero_add] using hEq⟩
    obtain ⟨jStar, hjStar_lt, hloop_eq⟩ := hjStar_ex
    have hwin := hlem jStar hjStar_lt
    dsimp only at hwin
    have hne_star : loopRes.1.1.1 ≠ loopRes.1.2.1 := by rw [hloop_eq]; exact hwin.1
    have hsafe : bowtieOfDualPairSafe loopRes.1.1 loopRes.1.2 =
        bowtieOfDualPair loopRes.1.1 loopRes.1.2 hne_star := by
      unfold bowtieOfDualPairSafe; split_ifs; rfl
    rw [hsafe]
    refine ⟨bowtieOfDualPair_kind _ _ _, ?_, ?_, ?_⟩
    · -- `kB B'.toFinset W*.region = 0`.
      rw [kB_eq_zero_iff_of_isClosed (bowtieOfDualPair _ _ _).isClosed_region]
      intro b hb
      rw [mem_bowtieOfDualPair_iff hne_star b]
      have hb_s : b ∈ Bsorted := List.mem_toFinset.mp (hBsorted_fin.symm ▸ hb)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb_s
      have hi' : i < Bstar.length := by omega
      have hBi : Bstar[i]'hi' = (Bsorted[i].1, -Bsorted[i].2) := by
        simp only [hBstar_eq, List.getElem_map]
      rw [← hBi]
      have hp_c := hwin.2.2.1 ⟨i, hi'⟩
      have hq_c := hwin.2.2.2.2.1 ⟨i, hi'⟩
      rw [← hloop_eq] at hp_c hq_c
      rw [sigmaRight_eq_not_sigmaLeft] at hq_c
      cases hs : sigmaLeft Bstar.length jStar ⟨i, hi'⟩ <;>
        simp only [hs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Fin.getElem_fin] at hp_c hq_c <;>
        (simp only [lineSign_eq_sub]; nlinarith)
    · -- Optimality over ALL `W : DoubleWedge` with `W.kind = .bowtie ∧ kB = 0`.
      intro W hWkind hWkB
      obtain ⟨W', hW'kind, hnv1, hnv2, hW'kR, hW'kB⟩ :=
        exists_nonVert_doubleWedge_same_outliers hgp W
      rw [hWkind] at hW'kind
      cases hℓ₁ : W'.line1 with
      | vert _ => simp [hℓ₁] at hnv1
      | nonVert a₁ b₁ =>
        cases hℓ₂ : W'.line2 with
        | vert _ => simp [hℓ₂] at hnv2
        | nonVert a₂ b₂ =>
          have ha_lt : a₁ < a₂ := by
            have := W'.slope_lt; rw [hℓ₁, hℓ₂] at this
            simpa [] using this
          have hW'_reg :
              W'.region = (bowtieOfDualPair (a₁, -b₁) (a₂, -b₂) (ne_of_lt ha_lt)).region := by
            ext p
            rw [mem_bowtieOfDualPair_iff (ne_of_lt ha_lt) p]
            have hmem := mem_bowtie_iff_dual_crosses (q₁ := (a₁, -b₁)) (q₂ := (a₂, -b₂)) ha_lt p
            have hWeq : W' = ⟨primalLine (a₁, -b₁), primalLine (a₂, -b₂),
                WithBot.coe_lt_coe.mpr ha_lt, .bowtie⟩ := by
              ext <;> simp [hℓ₁, hℓ₂, hW'kind, primalLine_eq_nonVert]
            rw [hWeq]
            simpa [lineSign_eq_sub, affEval_eq_mul_add, dualEval_eq_mul_sub,
              sub_eq_add_neg] using hmem
          -- Every `b* ∈ Bstar` is crossed or touched by `(a₁, -b₁) -- (a₂, -b₂)`.
          have hB_le : ∀ i : Fin Bstar.length,
              lineSign Bstar[i] (a₁, -b₁) * lineSign Bstar[i] (a₂, -b₂) ≤ 0 := by
            intro i
            have hi' : i.1 < Bsorted.length := by omega
            have hb_mem : Bsorted[i.1] ∈ B'.toFinset :=
              hBsorted_fin ▸ List.mem_toFinset.mpr (List.getElem_mem hi')
            have hb_in : Bsorted[i.1] ∈ W'.region := by
              by_contra hnot
              have hmem_out : Bsorted[i.1] ∈ blueOutliers B'.toFinset W'.region :=
                (mem_blueOutliers_of_isClosed W'.isClosed_region).mpr ⟨hb_mem, hnot⟩
              have hpos : 0 < kB B'.toFinset W'.region := by
                rw [kB_eq_card]; exact Finset.card_pos.mpr ⟨_, hmem_out⟩
              omega
            rw [hW'_reg, mem_bowtieOfDualPair_iff (ne_of_lt ha_lt)] at hb_in
            simpa only [Fin.getElem_fin, hBstar_eq, List.getElem_map] using hb_in
          -- Perturb `(a₁, -b₁), (a₂, -b₂)` into `openBox box` strictly off `Bstar ++ Rstar`.
          obtain ⟨q₁', q₂', hq₁'_box, hq₂'_box, hq'_B, hq'_R⟩ :=
            perturb_pair_for_red_outliers hgp_lines hbox hB_le
          -- Classify the opposite cells of `(q₁', q₂')` in `A(B*)`.
          let σ₁ : Fin Bstar.length → Bool := fun i ↦ decProp ((0 : ℝ) < lineSign Bstar[i] q₁')
          let σ₂ : Fin Bstar.length → Bool := fun i ↦ decProp ((0 : ℝ) < lineSign Bstar[i] q₂')
          have hq₁'_cell : InCell Bstar σ₁ q₁' := fun i ↦ by
            have hcr := hq'_B i
            have hnz : lineSign Bstar[i] q₁' ≠ 0 :=
              fun h ↦ by rw [h, zero_mul] at hcr; exact lt_irrefl _ hcr
            dsimp only [σ₁]
            rcases lt_or_gt_of_ne hnz with h | h
            · simp only [(decProp_eq_false _).mpr (not_lt.mpr (le_of_lt h)), Bool.false_eq_true,
                ↓reduceIte]
              simp only [lineSign_eq_sub] at h; linarith
            · simp only [(decProp_eq_true _).mpr h, ↓reduceIte]
              simp only [lineSign_eq_sub] at h; linarith
          have hq₂'_cell : InCell Bstar σ₂ q₂' := fun i ↦ by
            have hcr := hq'_B i
            have hnz : lineSign Bstar[i] q₂' ≠ 0 :=
              fun h ↦ by rw [h, mul_zero] at hcr; exact lt_irrefl _ hcr
            dsimp only [σ₂]
            rcases lt_or_gt_of_ne hnz with h | h
            · simp only [(decProp_eq_false _).mpr (not_lt.mpr (le_of_lt h)), Bool.false_eq_true,
                ↓reduceIte]
              simp only [lineSign_eq_sub] at h; linarith
            · simp only [(decProp_eq_true _).mpr h, ↓reduceIte]
              simp only [lineSign_eq_sub] at h; linarith
          have hopp : ∀ i : Fin Bstar.length, σ₂ i = !σ₁ i := fun i ↦ by
            have hcr := hq'_B i
            have hnz : lineSign Bstar[i] q₁' ≠ 0 :=
              fun h ↦ by rw [h, zero_mul] at hcr; exact lt_irrefl _ hcr
            dsimp only [σ₁, σ₂]
            rcases lt_or_gt_of_ne hnz with h1 | h1
            · have h2 : (0 : ℝ) < lineSign Bstar[i] q₂' := by nlinarith
              rw [(decProp_eq_false _).mpr (not_lt.mpr (le_of_lt h1)), (decProp_eq_true _).mpr h2]
              rfl
            · have h2 : lineSign Bstar[i] q₂' < 0 := by nlinarith
              rw [(decProp_eq_true _).mpr h1, (decProp_eq_false _).mpr (not_lt.mpr (le_of_lt h2))]
              rfl
          obtain ⟨j, hj, hcls⟩ :=
            antipodal_sign_classification (by omega) hsort hq₁'_cell hq₂'_cell hopp
          -- Orient `(u, v)` so `u ∈ sigmaLeft m j` and `v ∈ sigmaRight m j`.
          have hpair : ∃ u v : ℝ × ℝ,
              openBox box u ∧ openBox box v ∧
              InCell Bstar (sigmaLeft Bstar.length j) u ∧
              InCell Bstar (sigmaRight Bstar.length j) v ∧
              (∀ r ∈ Rstar, lineSign r u ≠ 0) ∧ (∀ r ∈ Rstar, lineSign r v ≠ 0) ∧
              redCrossCount Rstar u v ≤ kR R.toFinset W'.region := by
            have hrc_q' : redCrossCount Rstar q₁' q₂' ≤ kR R.toFinset W'.region := by
              rw [hW'_reg, kR_bowtie_eq_redCrossCount hRnd (ne_of_lt ha_lt), ← hRstar_eq]
              simp only [redCrossCount_eq_filter_length]
              have hsub : ((List.range Rstar.length).filter (fun k ↦
                  decProp (lineSign (Rstar.getD k (0, 0)) q₁' *
                    lineSign (Rstar.getD k (0, 0)) q₂' < 0))).toFinset ⊆
                ((List.range Rstar.length).filter (fun k ↦
                  decProp (lineSign (Rstar.getD k (0, 0)) (a₁, -b₁) *
                    lineSign (Rstar.getD k (0, 0)) (a₂, -b₂) < 0))).toFinset := by
                intro k hk
                rw [List.mem_toFinset, List.mem_filter, List.mem_range, decProp_eq_true] at hk ⊢
                refine ⟨hk.1, ?_⟩
                rw [list_getD_eq Rstar k (0, 0) hk.1] at hk ⊢
                exact (hq'_R ⟨k, hk.1⟩).2.2 hk.2
              have hc := Finset.card_le_card hsub
              rwa [List.toFinset_card_of_nodup (List.nodup_range.filter _),
                List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hc
            have hrc_symm : redCrossCount Rstar q₂' q₁' = redCrossCount Rstar q₁' q₂' := by
              simp only [redCrossCount_eq_filter_length]; congr 1
              apply List.filter_congr; intro k _; simp [mul_comm]
            have hav1 : ∀ r ∈ Rstar, lineSign r q₁' ≠ 0 := fun r hr ↦ by
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr; exact (hq'_R ⟨k, hk⟩).1
            have hav2 : ∀ r ∈ Rstar, lineSign r q₂' ≠ 0 := fun r hr ↦ by
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr; exact (hq'_R ⟨k, hk⟩).2.1
            rcases hcls with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨q₁', q₂', hq₁'_box, hq₂'_box, h1 ▸ hq₁'_cell, h2 ▸ hq₂'_cell,
                hav1, hav2, hrc_q'⟩
            · exact ⟨q₂', q₁', hq₂'_box, hq₁'_box, h2 ▸ hq₂'_cell, h1 ▸ hq₁'_cell,
                hav2, hav1, hrc_symm ▸ hrc_q'⟩
          obtain ⟨u, v, hu_b, hv_b, hu_c, hv_c, hu_av, hv_av, huv_le⟩ := hpair
          obtain ⟨e₁, he₁, u₁, hu₁0, hu₁1, e₂, he₂, u₂, hu₂0, hu₂1, hp₁_av, hp₂_av, hsh_le⟩ :=
            shrink_pair_to_inner_chains hinvB hbox (by omega) hsort href hj hu_b hv_b hu_c hv_c
              hu_av hv_av
          have hlj := hlem j hj
          have hopt_j := hlj.2.2.2.2.2.2.1 e₁ he₁ u₁ hu₁0 hu₁1 e₂ he₂ u₂ hu₂0 hu₂1 hp₁_av hp₂_av
          have hmin_j := hloop_min j hj
          simp only [zero_add] at hmin_j
          rw [kR_bowtie_eq_redCrossCount hRnd hne_star, ← hRstar_eq, ← hW'kR]
          have hwin_c : redCrossCount Rstar loopRes.1.1 loopRes.1.2 = loopRes.2 := by
            rw [hloop_eq]; exact hwin.2.2.2.2.2.1.symm
          rw [hwin_c]
          have hlj_c : (antipodalOptimalSegmentM Bstar Rstar Rstar.toArray arrB arrBR j).ret.2 =
              redCrossCount Rstar _ _ := hlj.2.2.2.2.2.1
          omega
    · -- Total time bound `≤ 450 * (n + 1)²`.
      have hboxB : box.Valid Bstar := BoundingBox.Valid.of_append_left hbox
      have hne_slopes : ∀ r ∈ Rstar, ∀ i : Fin Bstar.length, r.1 ≠ Bstar[i].1 := by
        intro r hr i
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
        have h := hgp_lines.distinctSlopes
          ⟨Bstar.length + idx, by rw [List.length_append]; omega⟩
          ⟨i.1, by rw [List.length_append]; omega⟩
          (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
        simp only [Fin.getElem_fin, List.getElem_append_left i.2] at h
        rw [List.getElem_append_right (Nat.le_add_right _ _)] at h
        simpa using h
      have hsq_le := (sum_splitCount_sq_le (by omega) hsort hne_slopes).2
      have hface_le := (antipodal_faces_nodup hinvB hboxB (by omega) hsort).2
      -- Bound the sum of `loopAntipodalM` over `j ∈ List.range Bstar.length`.
      have hsum_le : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ l, f x ≤ g x) →
          (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hfg x (by simp)
          have h2 := ih (fun y hy ↦ hfg y (List.mem_cons_of_mem _ hy))
          omega
      have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
          (l.map (fun x ↦ f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
      have hsum_mul : ∀ (c : ℕ) (l : List ℕ) (f : ℕ → ℕ),
          (l.map (fun x ↦ c * f x)).sum = c * (l.map f).sum := by
        intro c l f; induction l with | nil => simp | cons _ _ ih => simp [ih]; ring
      have hsum_const : ∀ (c : ℕ) (l : List ℕ), (l.map (fun _ ↦ c)).sum = l.length * c := by
        intro c l
        induction l with
        | nil => simp
        | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
      have hloop_bound :
          (loopAntipodalM Bstar Rstar Rstar.toArray arrB arrBR Bstar.length 0 init).time ≤
          3 * Rstar.length * Rstar.length + 15 * arrB.edges.size +
          Bstar.length * (25 * Rstar.length + 12) := by
        rw [hloop_t]
        have h1 := hsum_le (List.range Bstar.length)
          (fun k ↦ (antipodalOptimalSegmentM Bstar Rstar Rstar.toArray arrB arrBR (0 + k)).time)
          (fun k ↦ 3 * ((Rstar.filter (isSplitLine Bstar k)).length *
              (Rstar.filter (isSplitLine Bstar k)).length) +
            15 * ((arrB.faces.getD (getEdge arrB (arrB.leftWall.getD k 0)).face ⟨[]⟩).edges.length +
                  (arrB.faces.getD (getEdge arrB (arrB.rightWall.getD k 0)).face
                    ⟨[]⟩).edges.length) +
            (25 * Rstar.length + 12))
          (fun k hk ↦ by
            have hk_lt : k < Bstar.length := List.mem_range.mp hk
            have hl := (hlem k hk_lt).2.2.2.2.2.2.2
            simp only [zero_add]
            have hassoc :
                3 * (Rstar.filter (isSplitLine Bstar k)).length *
                  (Rstar.filter (isSplitLine Bstar k)).length =
                3 * ((Rstar.filter (isSplitLine Bstar k)).length *
                  (Rstar.filter (isSplitLine Bstar k)).length) := by ring
            omega)
        rw [hsum_add, hsum_add, hsum_mul, hsum_mul, hsum_const, List.length_range] at h1
        have hsq' : ((List.range Bstar.length).map (fun k ↦
            (Rstar.filter (isSplitLine Bstar k)).length *
            (Rstar.filter (isSplitLine Bstar k)).length)).sum ≤ Rstar.length * Rstar.length :=
              hsq_le
        have hfc' : ((List.range Bstar.length).map (fun k ↦
            (arrB.faces.getD (getEdge arrB (arrB.leftWall.getD k 0)).face ⟨[]⟩).edges.length +
            (arrB.faces.getD (getEdge arrB (arrB.rightWall.getD k 0)).face
              ⟨[]⟩).edges.length)).sum ≤
            arrB.edges.size := hface_le
        have h3 : 3 * ((List.range Bstar.length).map (fun k ↦
            (Rstar.filter (isSplitLine Bstar k)).length *
            (Rstar.filter (isSplitLine Bstar k)).length)).sum ≤
            3 * (Rstar.length * Rstar.length) := Nat.mul_le_mul_left 3 hsq'
        have h15 : 15 * ((List.range Bstar.length).map (fun k ↦
            (arrB.faces.getD (getEdge arrB (arrB.leftWall.getD k 0)).face ⟨[]⟩).edges.length +
            (arrB.faces.getD (getEdge arrB (arrB.rightWall.getD k 0)).face
              ⟨[]⟩).edges.length)).sum ≤
            15 * arrB.edges.size := Nat.mul_le_mul_left 15 hfc'
        have hmul_a : 3 * (Rstar.length * Rstar.length) = 3 * Rstar.length * Rstar.length := by ring
        omega
      -- Bound `sortByKeyM` time `≤ 12 * (n + 1)²`.
      have hsort_t := sortByKeyM_time_le Prod.fst B'
      have hclog_le : Nat.clog 2 B'.length ≤ B'.length :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
      have hsort_sq : (sortByKeyM Prod.fst B').time ≤ 12 * (n + 1) ^ 2 := by
        have h0 : B'.length * Nat.clog 2 B'.length ≤ B'.length * (Nat.clog 2 B'.length + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h1 : B'.length * (Nat.clog 2 B'.length + 1) ≤ (n + 1) * (n + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (n + 1) * (n + 1) = (n + 1) ^ 2 := by ring
        have hsq_exp : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      have hN_le : Bstar.length + Rstar.length ≤ 2 * n := by omega
      have htwo_sq : (buildTwoLayerArrangementM Bstar Rstar).time ≤ 140 * n ^ 2 + 110 * n := by
        have h1 : (Bstar.length + Rstar.length) * (Bstar.length + Rstar.length) ≤
            (2 * n) * (2 * n) := Nat.mul_le_mul hN_le hN_le
        have h2 : 35 * ((2 * n) * (2 * n)) + 55 * (2 * n) = 140 * n ^ 2 + 110 * n := by ring
        have h3 : 35 * ((Bstar.length + Rstar.length) * (Bstar.length + Rstar.length)) ≤
            35 * ((2 * n) * (2 * n)) := Nat.mul_le_mul_left 35 h1
        have h4 : 35 * (Bstar.length + Rstar.length) * (Bstar.length + Rstar.length) =
            35 * ((Bstar.length + Rstar.length) * (Bstar.length + Rstar.length)) := by ring
        omega
      have harrB_sq : arrB.edges.size ≤ 4 * n ^ 2 + 4 * n + 4 := by
        have h1 : Bstar.length * Bstar.length ≤ n * n :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : 4 * (n * n) + 4 * n + 4 = 4 * n ^ 2 + 4 * n + 4 := by ring
        have h3 : 4 * (Bstar.length * Bstar.length) ≤ 4 * (n * n) := Nat.mul_le_mul_left 4 h1
        have h4 : 4 * Bstar.length * Bstar.length = 4 * (Bstar.length * Bstar.length) := by ring
        omega
      have hloop_sq :
          (loopAntipodalM Bstar Rstar Rstar.toArray arrB arrBR Bstar.length 0 init).time ≤
          3 * n ^ 2 + 15 * (4 * n ^ 2 + 4 * n + 4) + n * (25 * n + 12) := by
        have hmul1 : Bstar.length * (25 * Rstar.length + 12) ≤ n * (25 * n + 12) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hmul2 : Rstar.length * Rstar.length ≤ n * n :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3 : 3 * Rstar.length * Rstar.length ≤ 3 * n ^ 2 := by
          have : 3 * Rstar.length * Rstar.length = 3 * (Rstar.length * Rstar.length) := by ring
          have : 3 * n ^ 2 = 3 * (n * n) := by ring
          have := Nat.mul_le_mul_left 3 hmul2
          omega
        omega
      rw [hdualB.2, hdualR.2, hlistToArr.2]
      have hfin : 12 * (n + 1) ^ 2 + (n + 1) + (n + 1) + (n + 1) +
          (140 * n ^ 2 + 110 * n) +
          (3 * n ^ 2 + 15 * (4 * n ^ 2 + 4 * n + 4) + n * (25 * n + 12)) ≤
          450 * (n + 1) ^ 2 := by
        have hexp1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        have hexp2 : n * (25 * n + 12) = 25 * n ^ 2 + 12 * n := by ring
        omega
      omega

end Papers.arxiv_2401_02897
