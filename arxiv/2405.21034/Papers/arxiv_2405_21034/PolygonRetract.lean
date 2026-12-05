module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.PolygonSplit

import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Path.Variation

/-!
# Isometric Embedding of Chord-Split Subpolygons

This module proves that when a planar region `R₁ ∪ R₂` is decomposed into two closed subsets
`R₁` and `R₂` meeting along a closed line segment `segment ℝ u v`, the intrinsic path metric
`TauCeti.intrinsicEDist` on `R₁` agrees with the restriction of `TauCeti.intrinsicEDist` on
`R₁ ∪ R₂`. The proof retracts any curve in `R₁ ∪ R₂` with endpoints in `R₁` by replacing each open
excursion into `R₂ \ R₁` with the straight chord segment along `R₁ ∩ R₂ = segment ℝ u v`, which
preserves continuity and does not increase total variation `eVariationOn`.

## Main results
* `edist_lineMap_add`: additivity of `edist` along a monotone triple on a line segment.
* `intrinsicEDist_eq_of_split`: isometric embedding of `R₁` into `R₁ ∪ R₂` across a chord split.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-- Additivity of `edist` for three ordered points along a line segment. -/
theorem edist_lineMap_add {u v : ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    edist ((1 - b) • u + b • v) ((1 - a) • u + a • v) +
      edist ((1 - c) • u + c • v) ((1 - b) • u + b • v) =
    edist ((1 - c) • u + c • v) ((1 - a) • u + a • v) := by
  have h1 : ∀ s t : ℝ, s ≤ t →
      edist ((1 - t) • u + t • v) ((1 - s) • u + s • v) =
        ENNReal.ofReal (t - s) * edist v u := by
    intro s t hst
    have hdiff : ((1 - t) • u + t • v) - ((1 - s) • u + s • v) = (t - s) • (v - u) := by
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
    rw [edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hst), ENNReal.ofReal_mul (sub_nonneg.mpr hst),
      ← dist_eq_norm, ← edist_dist]
  rw [h1 a b hab, h1 b c hbc, h1 a c (hab.trans hbc), ← add_mul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)]
  congr 2; ring

private lemma sum_edist_sub_le {X : Type*} [PseudoEMetricSpace X] (f : I → X)
    {S T : Finset I} (hST : S ⊆ T)
    (u : Fin S.card ↪o I) (v : Fin T.card ↪o I)
    (hu : ∀ i, u i ∈ S) (hTsurj : ∀ t ∈ T, ∃ j, v j = t) :
    (∑ i : Fin (S.card - 1), edist (f (u ⟨i.val + 1, by omega⟩)) (f (u ⟨i.val, by omega⟩))) ≤
    (∑ j : Fin (T.card - 1), edist (f (v ⟨j.val + 1, by omega⟩)) (f (v ⟨j.val, by omega⟩))) := by
  by_cases hS2 : S.card ≤ 1
  · have : S.card - 1 = 0 := by omega
    simp [this]
  · have hT2 : 2 ≤ T.card := by
      have := Finset.card_le_card hST; omega
    have hex : ∀ i : Fin S.card, ∃ j : Fin T.card, v j = u i :=
      fun i ↦ hTsurj (u i) (hST (hu i))
    choose idx hidx using hex
    have hidx_mono : StrictMono idx := by
      intro a b hab
      have huv : v (idx a) < v (idx b) := by rw [hidx a, hidx b]; exact u.strictMono hab
      exact v.strictMono.lt_iff_lt.mp huv
    have htri : ∀ p q : Fin T.card, p ≤ q →
        edist (f (v q)) (f (v p)) ≤
          ∑ j ∈ Finset.Ico p.val q.val,
            if h : j + 1 < T.card then
              edist (f (v ⟨j + 1, h⟩)) (f (v ⟨j, by omega⟩))
            else 0 := by
      intro p q hpq
      obtain ⟨d, hd⟩ : ∃ d, q.val = p.val + d := ⟨q.val - p.val, by omega⟩
      induction d generalizing q with
      | zero =>
        have hpqe : q = p := Fin.ext (by omega)
        subst hpqe; simp
      | succ d ih =>
        have hq_lt := q.isLt
        have hq'lt : p.val + d < T.card := by omega
        let q' : Fin T.card := ⟨p.val + d, hq'lt⟩
        have hico : Finset.Ico p.val q.val =
            insert (p.val + d) (Finset.Ico p.val (p.val + d)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp)]
        have hstep : edist (f (v q)) (f (v p)) ≤
            edist (f (v q)) (f (v q')) + edist (f (v q')) (f (v p)) :=
          edist_triangle _ _ _
        have hih := ih q' (by change p.val ≤ p.val + d; omega) rfl
        have hlast : (if h : p.val + d + 1 < T.card then
              edist (f (v ⟨p.val + d + 1, h⟩)) (f (v ⟨p.val + d, by omega⟩))
            else 0) = edist (f (v q)) (f (v q')) := by
          have hlt : p.val + d + 1 < T.card := by omega
          simp only [hlt, ↓reduceDIte]
          have hqeq : (⟨p.val + d + 1, hlt⟩ : Fin T.card) = q :=
            Fin.ext (by change p.val + d + 1 = q.val; omega)
          rw [hqeq]
        rw [hlast]
        exact hstep.trans (add_le_add le_rfl hih)
    let g : ℕ → ℝ≥0∞ := fun j ↦
      if h : j + 1 < T.card then edist (f (v ⟨j + 1, h⟩)) (f (v ⟨j, by omega⟩)) else 0
    have hstep1 : (∑ i : Fin (S.card - 1),
        edist (f (u ⟨i.val + 1, by omega⟩)) (f (u ⟨i.val, by omega⟩))) ≤
        ∑ i : Fin (S.card - 1),
          ∑ j ∈ Finset.Ico (idx ⟨i.val, by omega⟩).val (idx ⟨i.val + 1, by omega⟩).val, g j := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← hidx ⟨i.val + 1, by omega⟩, ← hidx ⟨i.val, by omega⟩]
      exact htri _ _ (hidx_mono (show (⟨i.val, by omega⟩ : Fin S.card) < ⟨i.val + 1, by omega⟩ by
        simp)).le
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (S.card - 1))) : Set _)
        (fun i : Fin (S.card - 1) ↦
          Finset.Ico (idx ⟨i.val, by omega⟩).val (idx ⟨i.val + 1, by omega⟩).val) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hja hjb
      simp only [Finset.mem_Ico] at hja hjb
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
      · have hle : idx ⟨a.val + 1, by omega⟩ ≤ idx ⟨b.val, by omega⟩ :=
          hidx_mono.monotone (show (⟨a.val + 1, by omega⟩ : Fin S.card) ≤ ⟨b.val, by omega⟩ by
            simp; omega)
        exact absurd (lt_of_lt_of_le hja.2 hle) (not_lt.mpr hjb.1)
      · have hle : idx ⟨b.val + 1, by omega⟩ ≤ idx ⟨a.val, by omega⟩ :=
          hidx_mono.monotone (show (⟨b.val + 1, by omega⟩ : Fin S.card) ≤ ⟨a.val, by omega⟩ by
            simp; omega)
        exact absurd (lt_of_lt_of_le hjb.2 hle) (not_lt.mpr hja.1)
    have hsub_u : Finset.biUnion Finset.univ
        (fun i : Fin (S.card - 1) ↦
          Finset.Ico (idx ⟨i.val, by omega⟩).val (idx ⟨i.val + 1, by omega⟩).val) ⊆
        Finset.range (T.card - 1) := by
      intro j hj
      rw [Finset.mem_biUnion] at hj
      obtain ⟨i, _, hji⟩ := hj
      simp only [Finset.mem_Ico, Finset.mem_range] at hji ⊢
      have := (idx ⟨i.val + 1, by omega⟩).isLt
      omega
    calc (∑ i : Fin (S.card - 1),
          edist (f (u ⟨i.val + 1, by omega⟩)) (f (u ⟨i.val, by omega⟩)))
        ≤ ∑ i : Fin (S.card - 1),
          ∑ j ∈ Finset.Ico (idx ⟨i.val, by omega⟩).val (idx ⟨i.val + 1, by omega⟩).val, g j :=
            hstep1
      _ = ∑ j ∈ Finset.biUnion Finset.univ
            (fun i : Fin (S.card - 1) ↦
              Finset.Ico (idx ⟨i.val, by omega⟩).val (idx ⟨i.val + 1, by omega⟩).val), g j :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ j ∈ Finset.range (T.card - 1), g j := Finset.sum_le_sum_of_subset hsub_u
      _ = ∑ j : Fin (T.card - 1),
            edist (f (v ⟨j.val + 1, by omega⟩)) (f (v ⟨j.val, by omega⟩)) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [g]
          have hlt : j.val + 1 < T.card := by omega
          simp only [hlt, ↓reduceDIte]

/-- Continuity of the excursion-retracted curve `g'`. -/
private lemma retract_continuous {R₁ : Set ℂ} [DecidablePred (· ∈ R₁)] {g : I → ℂ}
    (hg_cont : Continuous g)
    {aL bR : I → I}
    (haL_lt : ∀ t : I, g t ∉ R₁ → aL t < t)
    (hbR_gt : ∀ t : I, g t ∉ R₁ → t < bR t)
    (hexcursion_out : ∀ t s : I, g t ∉ R₁ → aL t < s → s < bR t → g s ∉ R₁)
    (haL_const : ∀ t s : I, g t ∉ R₁ → aL t < s → s < bR t → aL s = aL t)
    (hbR_const : ∀ t s : I, g t ∉ R₁ → aL t < s → s < bR t → bR s = bR t) :
    Continuous (fun t : I ↦
      if g t ∈ R₁ then g t else
        (1 - ((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))) • g (aL t) +
          (((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))) • g (bR t)) := by
  classical
  let lam : I → ℝ := fun t ↦ ((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))
  let g' : I → ℂ := fun t ↦
    if g t ∈ R₁ then g t else (1 - lam t) • g (aL t) + lam t • g (bR t)
  change Continuous g'
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : g t ∈ R₁
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := (isCompact_univ.image hg_cont).isBounded.subset_closedBall (0 : ℂ)
    have hM_nonneg : 0 ≤ M := by
      have := Metric.mem_closedBall.mp (hM (mem_image_of_mem g (mem_univ 0)))
      exact le_trans dist_nonneg this
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hg_cont.continuousAt (ε / 2) (half_pos hε)
    let δ' : ℝ := min (δ / 2) (ε * δ / (8 * (M + 1)))
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (by positivity)
    refine ⟨δ', hδ'_pos, fun s hs ↦ ?_⟩
    have hgt' : g' t = g t := by simp only [g', ht, ↓reduceIte]
    rw [hgt']
    by_cases hsR₁ : g s ∈ R₁
    · rw [show g' s = g s by simp only [g', hsR₁, ↓reduceIte]]
      have hsδ : dist s t < δ := lt_of_lt_of_le hs (le_trans (min_le_left _ _) (by linarith))
      exact (hδ hsδ).trans (half_lt_self hε)
    · rw [show g' s = (1 - lam s) • g (aL s) + lam s • g (bR s) by simp only [g', hsR₁, ↓reduceIte]]
      have ha_lt_s : (aL s : ℝ) < (s : ℝ) := haL_lt s hsR₁
      have hs_lt_b : (s : ℝ) < (bR s : ℝ) := hbR_gt s hsR₁
      have hden : 0 < (bR s : ℝ) - (aL s : ℝ) := by linarith
      have hlam0 : 0 ≤ lam s := div_nonneg (by linarith) hden.le
      have hlam1 : lam s ≤ 1 := (div_le_one hden).mpr (by linarith)
      have ht_not_in : ¬ ((aL s : ℝ) < (t : ℝ) ∧ (t : ℝ) < (bR s : ℝ)) :=
        fun h ↦ hexcursion_out s t hsR₁ (Subtype.mk_lt_mk.mpr h.1) (Subtype.mk_lt_mk.mpr h.2) ht
      have hdist_M : dist (g (bR s)) (g (aL s)) ≤ 2 * M := by
        have h1 := Metric.mem_closedBall.mp (hM (mem_image_of_mem g (mem_univ (bR s))))
        have h2 := Metric.mem_closedBall.mp (hM (mem_image_of_mem g (mem_univ (aL s))))
        calc dist (g (bR s)) (g (aL s)) ≤ dist (g (bR s)) 0 + dist 0 (g (aL s)) :=
              dist_triangle _ _ _
          _ = dist (g (bR s)) 0 + dist (g (aL s)) 0 := by rw [dist_comm 0]
          _ ≤ M + M := add_le_add h1 h2
          _ = 2 * M := by ring
      have hst_abs : |(s : ℝ) - (t : ℝ)| < δ' := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hs
      have hδ'_le1 : δ' ≤ δ / 2 := min_le_left _ _
      have hδ'_le2 : δ' ≤ ε * δ / (8 * (M + 1)) := min_le_right _ _
      by_cases hboth : dist (aL s) t < δ ∧ dist (bR s) t < δ
      · have haε : dist (g (aL s)) (g t) < ε / 2 := hδ hboth.1
        have hbε : dist (g (bR s)) (g t) < ε / 2 := hδ hboth.2
        have hcomb : (1 - lam s) • g (aL s) + lam s • g (bR s) - g t =
            (1 - lam s) • (g (aL s) - g t) + lam s • (g (bR s) - g t) := by
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
        rw [dist_eq_norm, hcomb]
        have h1 : ‖(1 - lam s) • (g (aL s) - g t)‖ = (1 - lam s) * dist (g (aL s)) (g t) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlam1), dist_eq_norm]
        have h2 : ‖lam s • (g (bR s) - g t)‖ = lam s * dist (g (bR s)) (g t) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0, dist_eq_norm]
        calc ‖(1 - lam s) • (g (aL s) - g t) + lam s • (g (bR s) - g t)‖
            ≤ ‖(1 - lam s) • (g (aL s) - g t)‖ + ‖lam s • (g (bR s) - g t)‖ := norm_add_le _ _
          _ = (1 - lam s) * dist (g (aL s)) (g t) + lam s * dist (g (bR s)) (g t) := by
              rw [h1, h2]
          _ ≤ (1 - lam s) * (ε / 2) + lam s * (ε / 2) := by
              have := sub_nonneg.mpr hlam1; gcongr
          _ = ε / 2 := by ring
          _ < ε := half_lt_self hε
      · rcases le_or_gt (t : ℝ) (aL s : ℝ) with hta | hat
        · have ha_near : dist (aL s) t < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
            have : (s : ℝ) - (t : ℝ) < δ' := (abs_lt.mp hst_abs).2
            linarith
          have hb_far : δ ≤ dist (bR s) t := by
            by_contra hlt; push Not at hlt; exact hboth ⟨ha_near, hlt⟩
          have hb_ge : (t : ℝ) + δ ≤ (bR s : ℝ) := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)] at hb_far
            linarith
          have hden_ge : δ / 2 ≤ (bR s : ℝ) - (aL s : ℝ) := by
            have : (s : ℝ) - (t : ℝ) < δ' := (abs_lt.mp hst_abs).2
            linarith
          have hnum_lt : (s : ℝ) - (aL s : ℝ) < δ' := by
            have : (s : ℝ) - (t : ℝ) < δ' := (abs_lt.mp hst_abs).2
            linarith
          have hlam_le : lam s ≤ δ' / (δ / 2) :=
            div_le_div₀ hδ'_pos.le hnum_lt.le (half_pos hδ_pos) hden_ge
          have hdiff : ((1 - lam s) • g (aL s) + lam s • g (bR s)) - g (aL s) =
              lam s • (g (bR s) - g (aL s)) := by
            apply Complex.ext <;>
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
          have hstep_a : dist ((1 - lam s) • g (aL s) + lam s • g (bR s)) (g (aL s)) < ε / 2 := by
            rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0,
              ← dist_eq_norm]
            calc lam s * dist (g (bR s)) (g (aL s))
                ≤ (δ' / (δ / 2)) * (2 * M) :=
                  mul_le_mul hlam_le hdist_M dist_nonneg (by positivity)
              _ ≤ ((ε * δ / (8 * (M + 1))) / (δ / 2)) * (2 * M) := by gcongr
              _ = ε * M / (2 * (M + 1)) := by field_simp; ring
              _ < ε / 2 := by
                  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
                  nlinarith
          calc dist ((1 - lam s) • g (aL s) + lam s • g (bR s)) (g t)
              ≤ dist ((1 - lam s) • g (aL s) + lam s • g (bR s)) (g (aL s)) +
                  dist (g (aL s)) (g t) := dist_triangle _ _ _
            _ < ε / 2 + ε / 2 := add_lt_add hstep_a (hδ ha_near)
            _ = ε := add_halves ε
        · have hbt : (bR s : ℝ) ≤ (t : ℝ) := by
            by_contra hlt; push Not at hlt; exact ht_not_in ⟨hat, hlt⟩
          have hb_near : dist (bR s) t < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
            have : -(δ') < (s : ℝ) - (t : ℝ) := (abs_lt.mp hst_abs).1
            linarith
          have ha_far : δ ≤ dist (aL s) t := by
            by_contra hlt; push Not at hlt; exact hboth ⟨hlt, hb_near⟩
          have ha_le : (aL s : ℝ) ≤ (t : ℝ) - δ := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)] at ha_far
            linarith
          have hden_ge : δ / 2 ≤ (bR s : ℝ) - (aL s : ℝ) := by
            have : -(δ') < (s : ℝ) - (t : ℝ) := (abs_lt.mp hst_abs).1
            linarith
          have hnum_lt : (bR s : ℝ) - (s : ℝ) < δ' := by
            have : -(δ') < (s : ℝ) - (t : ℝ) := (abs_lt.mp hst_abs).1
            linarith
          have h1mlam : 1 - lam s = ((bR s : ℝ) - (s : ℝ)) / ((bR s : ℝ) - (aL s : ℝ)) := by
            dsimp only [lam]; field_simp; ring
          have h1mlam_le : 1 - lam s ≤ δ' / (δ / 2) := by
            rw [h1mlam]
            exact div_le_div₀ hδ'_pos.le hnum_lt.le (half_pos hδ_pos) hden_ge
          have hdiff : ((1 - lam s) • g (aL s) + lam s • g (bR s)) - g (bR s) =
              (1 - lam s) • (g (aL s) - g (bR s)) := by
            apply Complex.ext <;>
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
          have hstep_b : dist ((1 - lam s) • g (aL s) + lam s • g (bR s)) (g (bR s)) < ε / 2 := by
            rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hlam1), ← dist_eq_norm, dist_comm]
            calc (1 - lam s) * dist (g (bR s)) (g (aL s))
                ≤ (δ' / (δ / 2)) * (2 * M) :=
                  mul_le_mul h1mlam_le hdist_M dist_nonneg (by positivity)
              _ ≤ ((ε * δ / (8 * (M + 1))) / (δ / 2)) * (2 * M) := by gcongr
              _ = ε * M / (2 * (M + 1)) := by field_simp; ring
              _ < ε / 2 := by
                  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
                  nlinarith
          calc dist ((1 - lam s) • g (aL s) + lam s • g (bR s)) (g t)
              ≤ dist ((1 - lam s) • g (aL s) + lam s • g (bR s)) (g (bR s)) +
                  dist (g (bR s)) (g t) := dist_triangle _ _ _
            _ < ε / 2 + ε / 2 := add_lt_add hstep_b (hδ hb_near)
            _ = ε := add_halves ε
  · let U : Set I := Ioo (aL t) (bR t)
    have hU_nhds : U ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨haL_lt t ht, hbR_gt t ht⟩
    let aff : I → ℂ := fun s ↦
      (1 - ((s : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))) • g (aL t) +
        (((s : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))) • g (bR t)
    have haff_cont : Continuous aff := by fun_prop
    have heq_on : g' =ᶠ[𝓝 t] aff := by
      filter_upwards [hU_nhds] with s hs
      have hs_out : g s ∉ R₁ := hexcursion_out t s ht hs.1 hs.2
      have ha_eq : aL s = aL t := haL_const t s ht hs.1 hs.2
      have hb_eq : bR s = bR t := hbR_const t s ht hs.1 hs.2
      simp [g', lam, aff, hs_out, ha_eq, hb_eq]
    exact haff_cont.continuousAt.congr heq_on.symm

/-- Total variation bound for the excursion-retracted curve `g'`. -/
private lemma retract_eVariationOn_le {R₁ : Set ℂ} [DecidablePred (· ∈ R₁)] {g : I → ℂ}
    {aL bR : I → I}
    (haL_mem : ∀ t : I, aL t ≤ t ∧ g (aL t) ∈ R₁)
    (hbR_mem : ∀ t : I, t ≤ bR t ∧ g (bR t) ∈ R₁)
    (haL_lt : ∀ t : I, g t ∉ R₁ → aL t < t)
    (hbR_gt : ∀ t : I, g t ∉ R₁ → t < bR t)
    (haL_ge : ∀ t s : I, s ≤ t → g s ∈ R₁ → s ≤ aL t)
    (hbR_le : ∀ t s : I, t ≤ s → g s ∈ R₁ → bR t ≤ s) :
    eVariationOn (fun t : I ↦
      if g t ∈ R₁ then g t else
        (1 - ((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))) • g (aL t) +
          (((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))) • g (bR t)) univ ≤
      eVariationOn g univ := by
  classical
  let lam : I → ℝ := fun t ↦ ((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))
  let g' : I → ℂ := fun t ↦
    if g t ∈ R₁ then g t else (1 - lam t) • g (aL t) + lam t • g (bR t)
  change eVariationOn g' univ ≤ eVariationOn g univ
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨m, u, hu_mono, _⟩ ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0; simp
  let S : Finset I := (Finset.Iic m).image u
  let T : Finset I := S ∪ S.image aL ∪ S.image bR
  let W : Finset I := T.filter (fun t ↦ g t ∈ R₁)
  have hST : S ⊆ T := Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hWT : W ⊆ T := Finset.filter_subset _ _
  have hu_inj : Set.InjOn u (Finset.Iic m : Set ℕ) := by
    simpa [Finset.coe_Iic] using hu_mono.injOn
  have hScard : S.card = m + 1 := by
    rw [Finset.card_image_of_injOn hu_inj, Nat.card_Iic]
  let eS : Fin S.card ↪o I := S.orderEmbOfFin rfl
  let eT : Fin T.card ↪o I := T.orderEmbOfFin rfl
  let eW : Fin W.card ↪o I := W.orderEmbOfFin rfl
  have heS_eq : ∀ i : Fin (m + 1), eS ⟨i.val, by omega⟩ = u i.val := by
    have h1 : StrictMono (fun i : Fin (m + 1) ↦ u i.val) :=
      fun a b hab ↦ hu_mono (by simp; omega) (by simp; omega) hab
    have h2 : StrictMono (fun i : Fin (m + 1) ↦ eS ⟨i.val, by omega⟩) :=
      fun a b hab ↦ eS.strictMono (by simpa using hab)
    have hrange : Set.range (fun i : Fin (m + 1) ↦ eS ⟨i.val, by omega⟩) =
        Set.range (fun i : Fin (m + 1) ↦ u i.val) := by
      ext t; simp only [Set.mem_range]; constructor
      · rintro ⟨i, rfl⟩
        have htS : eS ⟨i.val, by omega⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl _
        obtain ⟨k, hk, hku⟩ := Finset.mem_image.mp htS
        exact ⟨⟨k, Nat.lt_succ_of_le (Finset.mem_Iic.mp hk)⟩, hku⟩
      · rintro ⟨i, rfl⟩
        have htS : u i.val ∈ S := Finset.mem_image_of_mem u (Finset.mem_Iic.mpr (by omega))
        have hmem_range : u i.val ∈ Set.range eS := by rw [Finset.range_orderEmbOfFin]; exact htS
        obtain ⟨j, hj⟩ := hmem_range
        exact ⟨⟨j.val, by omega⟩, hj⟩
    exact fun i ↦ congrFun ((h2.range_inj_of_wellFoundedLT h1).mp hrange) i
  have hsum_u_eq : (∑ i ∈ Finset.range m, edist (g' (u (i + 1))) (g' (u i))) =
      ∑ i : Fin (S.card - 1),
        edist (g' (eS ⟨i.val + 1, by omega⟩)) (g' (eS ⟨i.val, by omega⟩)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun i _ ↦ ?_)
    rw [heS_eq ⟨i.val + 1, by omega⟩, heS_eq ⟨i.val, by omega⟩]
  have hS_le_T : (∑ i : Fin (S.card - 1),
        edist (g' (eS ⟨i.val + 1, by omega⟩)) (g' (eS ⟨i.val, by omega⟩))) ≤
      ∑ j : Fin (T.card - 1),
        edist (g' (eT ⟨j.val + 1, by omega⟩)) (g' (eT ⟨j.val, by omega⟩)) :=
    sum_edist_sub_le g' hST eS eT
      (fun i ↦ Finset.orderEmbOfFin_mem S rfl i)
      (fun t ht ↦ by
        have : t ∈ Set.range eT := by rw [Finset.range_orderEmbOfFin]; exact ht
        exact this)
  have hTne : T.Nonempty :=
    ⟨u 0, hST (Finset.mem_image_of_mem u (Finset.mem_Iic.mpr (Nat.zero_le _)))⟩
  have hTcard_pos : 0 < T.card := Finset.card_pos.mpr hTne
  have hmemS_of_out : ∀ t ∈ T, g t ∉ R₁ → t ∈ S := by
    intro t ht hnot
    rcases Finset.mem_union.mp ht with h1 | h2
    · rcases Finset.mem_union.mp h1 with hS | ha
      · exact hS
      · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp ha
        exact False.elim (hnot (hs ▸ (haL_mem s).2))
    · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h2
      exact False.elim (hnot (hs ▸ (hbR_mem s).2))
  have hfirst_R₁ : g (eT ⟨0, hTcard_pos⟩) ∈ R₁ := by
    by_contra hnot
    have hmemS := hmemS_of_out _ (Finset.orderEmbOfFin_mem T rfl _) hnot
    have ha_in_T : aL (eT ⟨0, hTcard_pos⟩) ∈ T :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem aL hmemS))
    obtain ⟨k, hk⟩ : ∃ k : Fin T.card, eT k = aL (eT ⟨0, hTcard_pos⟩) := by
      have : aL (eT ⟨0, hTcard_pos⟩) ∈ Set.range eT := by
        rw [Finset.range_orderEmbOfFin]; exact ha_in_T
      exact this
    have hle : eT ⟨0, hTcard_pos⟩ ≤ eT k := eT.monotone (show (0 : ℕ) ≤ k.val from Nat.zero_le _)
    rw [hk] at hle
    exact not_lt.mpr hle (haL_lt _ hnot)
  have hlast_R₁ : g (eT ⟨T.card - 1, by omega⟩) ∈ R₁ := by
    by_contra hnot
    have hmemS := hmemS_of_out _ (Finset.orderEmbOfFin_mem T rfl _) hnot
    have hb_in_T : bR (eT ⟨T.card - 1, by omega⟩) ∈ T :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem bR hmemS)
    obtain ⟨k, hk⟩ : ∃ k : Fin T.card, eT k = bR (eT ⟨T.card - 1, by omega⟩) := by
      have : bR (eT ⟨T.card - 1, by omega⟩) ∈ Set.range eT := by
        rw [Finset.range_orderEmbOfFin]; exact hb_in_T
      exact this
    have hle : eT k ≤ eT ⟨T.card - 1, by omega⟩ :=
      eT.monotone (show k.val ≤ T.card - 1 by have := k.isLt; omega)
    rw [hk] at hle
    exact not_lt.mpr hle (hbR_gt _ hnot)
  have hexW : ∀ r : Fin W.card, ∃ j : Fin T.card, eT j = eW r := fun r ↦ by
    have : eW r ∈ Set.range eT := by
      rw [Finset.range_orderEmbOfFin]; exact hWT (Finset.orderEmbOfFin_mem W rfl r)
    exact this
  choose widx hwidx using hexW
  have hwidx_mono : StrictMono widx := fun a b hab ↦
    eT.strictMono.lt_iff_lt.mp (by rw [hwidx a, hwidx b]; exact eW.strictMono hab)
  have hWpos : 0 < W.card := Finset.card_pos.mpr
    ⟨eT ⟨0, hTcard_pos⟩, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem T rfl _, hfirst_R₁⟩⟩
  have hwidx_zero : (widx ⟨0, hWpos⟩).val = 0 := by
    have h0W : eT ⟨0, hTcard_pos⟩ ∈ W :=
      Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem T rfl _, hfirst_R₁⟩
    obtain ⟨r, hr⟩ : ∃ r : Fin W.card, eW r = eT ⟨0, hTcard_pos⟩ := by
      have : eT ⟨0, hTcard_pos⟩ ∈ Set.range eW := by rw [Finset.range_orderEmbOfFin]; exact h0W
      exact this
    have hle : eT (widx ⟨0, hWpos⟩) ≤ eT ⟨0, hTcard_pos⟩ := by
      rw [hwidx, ← hr]; exact eW.monotone (show (0 : ℕ) ≤ r.val from Nat.zero_le _)
    exact Nat.le_zero.mp (eT.le_iff_le.mp hle)
  have hwidx_last : (widx ⟨W.card - 1, by omega⟩).val = T.card - 1 := by
    have hLW : eT ⟨T.card - 1, by omega⟩ ∈ W :=
      Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem T rfl _, hlast_R₁⟩
    obtain ⟨r, hr⟩ : ∃ r : Fin W.card, eW r = eT ⟨T.card - 1, by omega⟩ := by
      have : eT ⟨T.card - 1, by omega⟩ ∈ Set.range eW := by
        rw [Finset.range_orderEmbOfFin]; exact hLW
      exact this
    have hge : eT ⟨T.card - 1, by omega⟩ ≤ eT (widx ⟨W.card - 1, by omega⟩) := by
      rw [hwidx, ← hr]; exact eW.monotone (show r.val ≤ W.card - 1 by have := r.isLt; omega)
    have h1 : T.card - 1 ≤ (widx ⟨W.card - 1, by omega⟩).val := eT.le_iff_le.mp hge
    have h2 := (widx ⟨W.card - 1, by omega⟩).isLt
    omega
  have hblock : ∀ r : Fin (W.card - 1),
      (∑ j ∈ Finset.Ico (widx ⟨r.val, by omega⟩).val (widx ⟨r.val + 1, by omega⟩).val,
        if h : j + 1 < T.card then
          edist (g' (eT ⟨j + 1, h⟩)) (g' (eT ⟨j, by omega⟩))
        else 0) =
      edist (g (eW ⟨r.val + 1, by omega⟩)) (g (eW ⟨r.val, by omega⟩)) := by
    intro r
    let p := (widx ⟨r.val, by omega⟩).val
    let q := (widx ⟨r.val + 1, by omega⟩).val
    have hpq : p < q := hwidx_mono (show (⟨r.val, by omega⟩ : Fin W.card) < ⟨r.val + 1, by omega⟩
      by simp)
    have hq_lt : q < T.card := (widx ⟨r.val + 1, by omega⟩).isLt
    let tL : I := eW ⟨r.val, by omega⟩
    let tR : I := eW ⟨r.val + 1, by omega⟩
    have htL_R₁ : g tL ∈ R₁ := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem W rfl _)).2
    have htR_R₁ : g tR ∈ R₁ := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem W rfl _)).2
    have het_p : eT ⟨p, by omega⟩ = tL := hwidx ⟨r.val, by omega⟩
    have het_q : eT ⟨q, hq_lt⟩ = tR := hwidx ⟨r.val + 1, by omega⟩
    by_cases hstep1 : p + 1 = q
    · have hico : Finset.Ico p q = {p} := by ext k; simp; omega
      have hplt : p + 1 < T.card := by omega
      rw [hico, Finset.sum_singleton]
      simp only [hplt, ↓reduceDIte]
      have hqeq : (⟨p + 1, hplt⟩ : Fin T.card) = ⟨q, hq_lt⟩ := Fin.ext hstep1
      rw [hqeq, het_p, het_q]
      dsimp only [g']
      simp only [htL_R₁, htR_R₁, ↓reduceIte]
      rfl
    · have hinter_out : ∀ k : ℕ, (hk : k < T.card) → p < k → k < q → g (eT ⟨k, hk⟩) ∉ R₁ := by
        intro k hk hpk hkq hR1
        have hkW : eT ⟨k, hk⟩ ∈ W :=
          Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem T rfl _, hR1⟩
        obtain ⟨r', hr'⟩ : ∃ r' : Fin W.card, eW r' = eT ⟨k, hk⟩ := by
          have : eT ⟨k, hk⟩ ∈ Set.range eW := by rw [Finset.range_orderEmbOfFin]; exact hkW
          exact this
        have hlt1 : tL < eT ⟨k, hk⟩ := by rw [← het_p]; exact eT.strictMono hpk
        have hlt2 : eT ⟨k, hk⟩ < tR := by rw [← het_q]; exact eT.strictMono hkq
        have h1 : (⟨r.val, by omega⟩ : Fin W.card) < r' :=
          eW.strictMono.lt_iff_lt.mp (by rw [hr']; exact hlt1)
        have h2 : r' < (⟨r.val + 1, by omega⟩ : Fin W.card) :=
          eW.strictMono.lt_iff_lt.mp (by rw [hr']; exact hlt2)
        simp only [Fin.lt_def] at h1 h2; omega
      have haLbR_eq : ∀ k : ℕ, (hk : k < T.card) → p < k → k < q →
          aL (eT ⟨k, hk⟩) = tL ∧ bR (eT ⟨k, hk⟩) = tR := by
        intro k hk hpk hkq
        have hk_out := hinter_out k hk hpk hkq
        have hkS := hmemS_of_out _ (Finset.orderEmbOfFin_mem T rfl ⟨k, hk⟩) hk_out
        have haW : aL (eT ⟨k, hk⟩) ∈ W := Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem aL hkS)),
            (haL_mem _).2⟩
        have hbW : bR (eT ⟨k, hk⟩) ∈ W := Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem bR hkS), (hbR_mem _).2⟩
        have hlt1 : tL < eT ⟨k, hk⟩ := by rw [← het_p]; exact eT.strictMono hpk
        have hlt2 : eT ⟨k, hk⟩ < tR := by rw [← het_q]; exact eT.strictMono hkq
        have ha_ge' : tL ≤ aL (eT ⟨k, hk⟩) := haL_ge _ tL hlt1.le htL_R₁
        have hb_le' : bR (eT ⟨k, hk⟩) ≤ tR := hbR_le _ tR hlt2.le htR_R₁
        have ha_lt_tR : aL (eT ⟨k, hk⟩) < tR := lt_trans (haL_lt _ hk_out) hlt2
        have htL_lt_b : tL < bR (eT ⟨k, hk⟩) := lt_trans hlt1 (hbR_gt _ hk_out)
        have hnoW : ∀ z ∈ W, tL ≤ z → z < tR → z = tL := by
          intro z hzW h1 h2
          obtain ⟨r', hr'⟩ : ∃ r' : Fin W.card, eW r' = z := by
            have : z ∈ Set.range eW := by rw [Finset.range_orderEmbOfFin]; exact hzW
            exact this
          have hr1 : r.val ≤ r'.val := eW.le_iff_le.mp (hr'.symm ▸ h1)
          have hr2 : r'.val < r.val + 1 := eW.strictMono.lt_iff_lt.mp (hr'.symm ▸ h2)
          have hreq : r' = ⟨r.val, by omega⟩ := Fin.ext (by change r'.val = r.val; omega)
          rw [← hr', hreq]
        have hnoW' : ∀ z ∈ W, tL < z → z ≤ tR → z = tR := by
          intro z hzW h1 h2
          obtain ⟨r', hr'⟩ : ∃ r' : Fin W.card, eW r' = z := by
            have : z ∈ Set.range eW := by rw [Finset.range_orderEmbOfFin]; exact hzW
            exact this
          have hr1 : r.val < r'.val := eW.strictMono.lt_iff_lt.mp (hr'.symm ▸ h1)
          have hr2 : r'.val ≤ r.val + 1 := eW.le_iff_le.mp (hr'.symm ▸ h2)
          have hreq : r' = ⟨r.val + 1, by omega⟩ := Fin.ext (by change r'.val = r.val + 1; omega)
          rw [← hr', hreq]
        exact ⟨hnoW _ haW ha_ge' ha_lt_tR, hnoW' _ hbW htL_lt_b hb_le'⟩
      let μ : ℕ → ℝ := fun k ↦
        if hk : k < T.card then
          ((eT ⟨k, hk⟩ : ℝ) - (tL : ℝ)) / ((tR : ℝ) - (tL : ℝ))
        else 0
      have hden : 0 < (tR : ℝ) - (tL : ℝ) := sub_pos.mpr
        (eW.strictMono (by simp : (⟨r.val, by omega⟩ : Fin W.card) < ⟨r.val + 1, by omega⟩))
      have hg'_aff : ∀ k : ℕ, (hk : k < T.card) → p ≤ k → k ≤ q →
          g' (eT ⟨k, hk⟩) = (1 - μ k) • g tL + μ k • g tR := by
        intro k hk hpk hkq
        by_cases hkp : k = p
        · subst hkp
          have hμ0 : μ p = 0 := by
            dsimp only [μ]; simp only [hk, ↓reduceDIte, het_p, sub_self, zero_div]
          rw [hμ0, sub_zero, one_smul, zero_smul, add_zero, het_p]
          dsimp only [g']; simp only [htL_R₁, ↓reduceIte]
        · by_cases hkq' : k = q
          · subst hkq'
            have hμ1 : μ q = 1 := by
              dsimp only [μ]; simp only [hk, ↓reduceDIte, het_q, div_self hden.ne']
            rw [hμ1, sub_self, zero_smul, one_smul, zero_add, het_q]
            dsimp only [g']; simp only [htR_R₁, ↓reduceIte]
          · have hk_out := hinter_out k hk (by omega) (by omega)
            have ⟨ha, hb⟩ := haLbR_eq k hk (by omega) (by omega)
            dsimp only [g', lam, μ]
            simp only [hk_out, ↓reduceIte, hk, ↓reduceDIte, ha, hb]
      have hμ_mono : ∀ k₁ k₂ : ℕ, p ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ q → μ k₁ ≤ μ k₂ := by
        intro k₁ k₂ _ h12 h2q
        have hk1 : k₁ < T.card := by omega
        have hk2 : k₂ < T.card := by omega
        dsimp only [μ]; simp only [hk1, hk2, ↓reduceDIte]
        have hle : (eT ⟨k₁, hk1⟩ : ℝ) ≤ (eT ⟨k₂, hk2⟩ : ℝ) :=
          eT.monotone (show k₁ ≤ k₂ from h12)
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      have htel : ∀ d : ℕ, p + d ≤ q →
          (∑ j ∈ Finset.Ico p (p + d),
            if h : j + 1 < T.card then
              edist (g' (eT ⟨j + 1, h⟩)) (g' (eT ⟨j, by omega⟩))
            else 0) =
          edist ((1 - μ (p + d)) • g tL + μ (p + d) • g tR)
            ((1 - μ p) • g tL + μ p • g tR) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hico : Finset.Ico p (p + (d + 1)) = insert (p + d) (Finset.Ico p (p + d)) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hlt' : p + d + 1 < T.card := by omega
          rw [hico, Finset.sum_insert (by simp), ih (by omega)]
          simp only [hlt', ↓reduceDIte]
          rw [hg'_aff (p + d + 1) hlt' (by omega) (by omega),
            hg'_aff (p + d) (by omega) (by omega) (by omega), add_comm]
          exact edist_lineMap_add (hμ_mono p (p + d) le_rfl (by omega) (by omega))
            (hμ_mono (p + d) (p + d + 1) (by omega) (by omega) (by omega))
      have hres := htel (q - p) (by omega)
      have hpq_eq : p + (q - p) = q := by omega
      rw [hpq_eq] at hres
      rw [hres, ← hg'_aff q hq_lt hpq.le le_rfl, ← hg'_aff p (by omega) le_rfl hpq.le,
        het_p, het_q]
      dsimp only [g']; simp only [htL_R₁, htR_R₁, ↓reduceIte]; rfl
  have hT_eq_W : (∑ j : Fin (T.card - 1),
        edist (g' (eT ⟨j.val + 1, by omega⟩)) (g' (eT ⟨j.val, by omega⟩))) =
      ∑ r : Fin (W.card - 1),
        edist (g (eW ⟨r.val + 1, by omega⟩)) (g (eW ⟨r.val, by omega⟩)) := by
    let fg : ℕ → ℝ≥0∞ := fun j ↦
      if h : j + 1 < T.card then edist (g' (eT ⟨j + 1, h⟩)) (g' (eT ⟨j, by omega⟩)) else 0
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (W.card - 1))) : Set _)
        (fun r : Fin (W.card - 1) ↦
          Finset.Ico (widx ⟨r.val, by omega⟩).val (widx ⟨r.val + 1, by omega⟩).val) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hja hjb
      simp only [Finset.mem_Ico] at hja hjb
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
      · have hle : widx ⟨a.val + 1, by omega⟩ ≤ widx ⟨b.val, by omega⟩ :=
          hwidx_mono.monotone (show a.val + 1 ≤ b.val by omega)
        exact absurd (lt_of_lt_of_le hja.2 hle) (not_lt.mpr hjb.1)
      · have hle : widx ⟨b.val + 1, by omega⟩ ≤ widx ⟨a.val, by omega⟩ :=
          hwidx_mono.monotone (show b.val + 1 ≤ a.val by omega)
        exact absurd (lt_of_lt_of_le hjb.2 hle) (not_lt.mpr hja.1)
    have hunion_eq : Finset.biUnion Finset.univ
        (fun r : Fin (W.card - 1) ↦
          Finset.Ico (widx ⟨r.val, by omega⟩).val (widx ⟨r.val + 1, by omega⟩).val) =
        Finset.range (T.card - 1) := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨r, _, h2⟩
        have := (widx ⟨r.val + 1, by omega⟩).isLt; omega
      · intro hj
        let A := Finset.univ.filter (fun r : Fin W.card ↦ (widx r).val ≤ j)
        have hAne : A.Nonempty := ⟨⟨0, hWpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
        let r0 := A.max' hAne
        have hr0_le : (widx r0).val ≤ j := (Finset.mem_filter.mp (A.max'_mem hAne)).2
        have hr0_lt : r0.val < W.card - 1 := by
          by_contra hge
          have hreq : r0 = ⟨W.card - 1, by omega⟩ :=
            Fin.ext (by change r0.val = W.card - 1; have := r0.isLt; omega)
          rw [hreq, hwidx_last] at hr0_le; omega
        refine ⟨⟨r0.val, hr0_lt⟩, hr0_le, ?_⟩
        by_contra hnot; push Not at hnot
        have hmemA : (⟨r0.val + 1, by omega⟩ : Fin W.card) ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hle : (⟨r0.val + 1, by omega⟩ : Fin W.card) ≤ r0 := A.le_max' _ hmemA
        have hle' : r0.val + 1 ≤ r0.val := hle
        omega
    have h1 : (∑ j : Fin (T.card - 1),
          edist (g' (eT ⟨j.val + 1, by omega⟩)) (g' (eT ⟨j.val, by omega⟩))) =
        ∑ j ∈ Finset.range (T.card - 1), fg j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [fg]
      have hlt : j.val + 1 < T.card := by omega
      simp only [hlt, ↓reduceDIte]
    rw [h1, ← hunion_eq, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun r _ ↦ hblock r
  have hW_le : (∑ r : Fin (W.card - 1),
        edist (g (eW ⟨r.val + 1, by omega⟩)) (g (eW ⟨r.val, by omega⟩))) ≤
      eVariationOn g univ := by
    let w : ℕ → I := fun r ↦ if h : r < W.card then eW ⟨r, h⟩ else 1
    have hw_mono : Monotone w := by
      intro a b hab
      dsimp only [w]
      split_ifs with ha hb hb
      · exact eW.monotone (show a ≤ b from hab)
      · exact (eW ⟨a, ha⟩).2.2
      · omega
      · exact le_rfl
    have hsum_w : (∑ r : Fin (W.card - 1),
          edist (g (eW ⟨r.val + 1, by omega⟩)) (g (eW ⟨r.val, by omega⟩))) =
        ∑ r ∈ Finset.range (W.card - 1), edist (g (w (r + 1))) (g (w r)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [w]
      have h1 : r.val + 1 < W.card := by omega
      have h2 : r.val < W.card := by omega
      simp only [h1, h2, ↓reduceDIte]
    rw [hsum_w]
    exact eVariationOn.sum_le hw_mono (fun _ ↦ mem_univ _)
  exact le_trans (hsum_u_eq.le.trans (hS_le_T.trans hT_eq_W.le)) hW_le

/-- **Chord-Split Isometric Embedding**: when `R₁` and `R₂` are closed sets whose intersection
is a closed line segment `segment ℝ u v`, the intrinsic distance inside `R₁` equals the intrinsic
distance inside `R₁ ∪ R₂` for every pair of points in `R₁`. -/
theorem intrinsicEDist_eq_of_split {R₁ R₂ : Set ℂ} {u v : ℂ}
    (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hinter : R₁ ∩ R₂ = segment ℝ u v)
    {x y : ℂ} (hx : x ∈ R₁) (hy : y ∈ R₁) :
    TauCeti.intrinsicEDist (⟨x, hx⟩ : R₁) ⟨y, hy⟩ =
      TauCeti.intrinsicEDist (⟨x, Or.inl hx⟩ : ↑(R₁ ∪ R₂)) ⟨y, Or.inl hy⟩ := by
  classical
  apply le_antisymm
  · rw [TauCeti.le_intrinsicEDist_iff]
    intro γ
    let g : I → ℂ := fun t ↦ (γ t : ℂ)
    have hg_cont : Continuous g := continuous_subtype_val.comp γ.continuous
    have hg0_eq : g 0 = x := congrArg Subtype.val γ.source
    have hg1_eq : g 1 = y := congrArg Subtype.val γ.target
    have hg0 : g 0 ∈ R₁ := hg0_eq ▸ hx
    have hg1 : g 1 ∈ R₁ := hg1_eq ▸ hy
    let aL : I → I := fun t ↦ sSup { s : I | s ≤ t ∧ g s ∈ R₁ }
    let bR : I → I := fun t ↦ sInf { s : I | t ≤ s ∧ g s ∈ R₁ }
    have hAL_ne : ∀ t : I, ({ s : I | s ≤ t ∧ g s ∈ R₁ }).Nonempty := fun t ↦ ⟨0, t.2.1, hg0⟩
    have hAL_closed : ∀ t : I, IsClosed { s : I | s ≤ t ∧ g s ∈ R₁ } :=
      fun t ↦ isClosed_Iic.inter (hR₁.preimage hg_cont)
    have hBR_ne : ∀ t : I, ({ s : I | t ≤ s ∧ g s ∈ R₁ }).Nonempty := fun t ↦ ⟨1, t.2.2, hg1⟩
    have hBR_closed : ∀ t : I, IsClosed { s : I | t ≤ s ∧ g s ∈ R₁ } :=
      fun t ↦ isClosed_Ici.inter (hR₁.preimage hg_cont)
    have haL_mem : ∀ t : I, aL t ≤ t ∧ g (aL t) ∈ R₁ :=
      fun t ↦ (hAL_closed t).csSup_mem (hAL_ne t) (OrderTop.bddAbove _)
    have hbR_mem : ∀ t : I, t ≤ bR t ∧ g (bR t) ∈ R₁ :=
      fun t ↦ (hBR_closed t).csInf_mem (hBR_ne t) (OrderBot.bddBelow _)
    have haL_ge : ∀ t s : I, s ≤ t → g s ∈ R₁ → s ≤ aL t :=
      fun t s hst hs ↦ le_csSup (OrderTop.bddAbove _) ⟨hst, hs⟩
    have hbR_le : ∀ t s : I, t ≤ s → g s ∈ R₁ → bR t ≤ s :=
      fun t s hts hs ↦ csInf_le (OrderBot.bddBelow _) ⟨hts, hs⟩
    have haL_lt : ∀ t : I, g t ∉ R₁ → aL t < t := fun t ht ↦
      lt_of_le_of_ne (haL_mem t).1 (fun h ↦ ht (h ▸ (haL_mem t).2))
    have hbR_gt : ∀ t : I, g t ∉ R₁ → t < bR t := fun t ht ↦
      lt_of_le_of_ne (hbR_mem t).1 (fun h ↦ ht (h.symm ▸ (hbR_mem t).2))
    have hexcursion_out : ∀ t s : I, g t ∉ R₁ → aL t < s → s < bR t → g s ∉ R₁ := by
      intro t s ht ha hb hsR₁
      rcases le_total s t with hst | hts
      · exact not_le.mpr ha (haL_ge t s hst hsR₁)
      · exact not_le.mpr hb (hbR_le t s hts hsR₁)
    have haL_const : ∀ t s : I, g t ∉ R₁ → aL t < s → s < bR t → aL s = aL t := by
      intro t s ht ha hb
      apply le_antisymm
      · refine csSup_le (hAL_ne s) fun r ⟨hrs, hrR₁⟩ ↦ ?_
        by_contra hgt; push Not at hgt
        exact hexcursion_out t r ht hgt (lt_of_le_of_lt hrs hb) hrR₁
      · exact haL_ge s (aL t) ha.le (haL_mem t).2
    have hbR_const : ∀ t s : I, g t ∉ R₁ → aL t < s → s < bR t → bR s = bR t := by
      intro t s ht ha hb
      apply le_antisymm
      · exact hbR_le s (bR t) hb.le (hbR_mem t).2
      · refine le_csInf (hBR_ne s) fun r ⟨hsr, hrR₁⟩ ↦ ?_
        by_contra hlt; push Not at hlt
        exact hexcursion_out t r ht (lt_of_lt_of_le ha hsr) hlt hrR₁
    have haL_seg : ∀ t : I, g t ∉ R₁ → g (aL t) ∈ segment ℝ u v := by
      intro t ht
      rw [← hinter]
      refine ⟨(haL_mem t).2, ?_⟩
      have hlt : (aL t : ℝ) < (bR t : ℝ) := lt_trans (haL_lt t ht) (hbR_gt t ht)
      have hseq : ∀ n : ℕ, ∃ s : I, (s : ℝ) = (aL t : ℝ) + ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) ∧
          g s ∈ R₂ := by
        intro n
        have hpos : (0 : ℝ) < ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) :=
          div_pos (sub_pos.mpr hlt) (by positivity)
        have hle : ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) < (bR t : ℝ) - (aL t : ℝ) :=
          div_lt_self (sub_pos.mpr hlt) (by linarith)
        let s : I := ⟨(aL t : ℝ) + ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ),
          ⟨by linarith [(aL t).2.1], by linarith [(bR t).2.2]⟩⟩
        have hs_out : g s ∉ R₁ := hexcursion_out t s ht
          (Subtype.mk_lt_mk.mpr (show (aL t : ℝ) < (s : ℝ) by linarith))
          (Subtype.mk_lt_mk.mpr (show (s : ℝ) < (bR t : ℝ) by linarith))
        refine ⟨s, rfl, (γ s).2.resolve_left hs_out⟩
      choose s hs_val hs_R₂ using hseq
      have htend : Tendsto s atTop (𝓝 (aL t)) := by
        rw [tendsto_subtype_rng]
        have h1 : Tendsto (fun n : ℕ ↦ (aL t : ℝ) + ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ))
            atTop (𝓝 ((aL t : ℝ) + 0)) := by
          refine tendsto_const_nhds.add ?_
          exact tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [hs_val] using h1
      exact hR₂.mem_of_tendsto (hg_cont.continuousAt.tendsto.comp htend)
        (Eventually.of_forall hs_R₂)
    have hbR_seg : ∀ t : I, g t ∉ R₁ → g (bR t) ∈ segment ℝ u v := by
      intro t ht
      rw [← hinter]
      refine ⟨(hbR_mem t).2, ?_⟩
      have hlt : (aL t : ℝ) < (bR t : ℝ) := lt_trans (haL_lt t ht) (hbR_gt t ht)
      have hseq : ∀ n : ℕ, ∃ s : I, (s : ℝ) = (bR t : ℝ) - ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) ∧
          g s ∈ R₂ := by
        intro n
        have hpos : (0 : ℝ) < ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) :=
          div_pos (sub_pos.mpr hlt) (by positivity)
        have hle : ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) < (bR t : ℝ) - (aL t : ℝ) :=
          div_lt_self (sub_pos.mpr hlt) (by linarith)
        let s : I := ⟨(bR t : ℝ) - ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ),
          ⟨by linarith [(aL t).2.1], by linarith [(bR t).2.2]⟩⟩
        have hs_out : g s ∉ R₁ := hexcursion_out t s ht
          (Subtype.mk_lt_mk.mpr (show (aL t : ℝ) < (s : ℝ) by linarith))
          (Subtype.mk_lt_mk.mpr (show (s : ℝ) < (bR t : ℝ) by linarith))
        refine ⟨s, rfl, (γ s).2.resolve_left hs_out⟩
      choose s hs_val hs_R₂ using hseq
      have htend : Tendsto s atTop (𝓝 (bR t)) := by
        rw [tendsto_subtype_rng]
        have h1 : Tendsto (fun n : ℕ ↦ (bR t : ℝ) - ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ))
            atTop (𝓝 ((bR t : ℝ) - 0)) := by
          refine tendsto_const_nhds.sub ?_
          exact tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [hs_val] using h1
      exact hR₂.mem_of_tendsto (hg_cont.continuousAt.tendsto.comp htend)
        (Eventually.of_forall hs_R₂)
    let g' : I → ℂ := fun t ↦
      if g t ∈ R₁ then g t else
        (1 - ((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))) • g (aL t) +
          (((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))) • g (bR t)
    have hg'_mem : ∀ t : I, g' t ∈ R₁ := by
      intro t; dsimp only [g']; split_ifs with ht
      · exact ht
      · have hlt : (aL t : ℝ) < (t : ℝ) := haL_lt t ht
        have hgt : (t : ℝ) < (bR t : ℝ) := hbR_gt t ht
        have hden : 0 < (bR t : ℝ) - (aL t : ℝ) := by linarith
        have hlam0 : 0 ≤ ((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ)) :=
          div_nonneg (by linarith) hden.le
        have hlam1 : ((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ)) ≤ 1 :=
          (div_le_one hden).mpr (by linarith)
        have hseg := (convex_segment u v) (haL_seg t ht) (hbR_seg t ht)
          (sub_nonneg.mpr hlam1) hlam0 (by ring)
        rw [← hinter] at hseg; exact hseg.1
    have hg'_cont : Continuous g' :=
      retract_continuous hg_cont haL_lt hbR_gt hexcursion_out haL_const hbR_const
    let γ' : Path (⟨x, hx⟩ : R₁) ⟨y, hy⟩ :=
      { toFun := fun t ↦ ⟨g' t, hg'_mem t⟩
        continuous_toFun := hg'_cont.subtype_mk hg'_mem
        source' := by apply Subtype.ext; change g' 0 = x; simp only [g', hg0_eq, hx, ↓reduceIte]
        target' := by apply Subtype.ext; change g' 1 = y; simp only [g', hg1_eq, hy, ↓reduceIte] }
    refine le_trans (Path.intrinsicEDist_le_eVariationOn γ') ?_
    rw [TauCeti.eVariationOn_subtypeVal_comp, TauCeti.eVariationOn_subtypeVal_comp]
    exact retract_eVariationOn_le haL_mem hbR_mem haL_lt hbR_gt haL_ge hbR_le
  · rw [TauCeti.le_intrinsicEDist_iff]
    intro γ
    let γ_up : Path (⟨x, Or.inl hx⟩ : ↑(R₁ ∪ R₂)) ⟨y, Or.inl hy⟩ :=
      { toFun := fun t ↦ ⟨(γ t : ℂ), Or.inl (γ t).2⟩
        continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (Subtype.val : R₁ → ℂ) γ.source)
        target' := Subtype.ext (congrArg (Subtype.val : R₁ → ℂ) γ.target) }
    have hvar : eVariationOn γ_up univ = eVariationOn γ univ := by
      rw [TauCeti.eVariationOn_subtypeVal_comp, TauCeti.eVariationOn_subtypeVal_comp]; rfl
    rw [← hvar]
    exact Path.intrinsicEDist_le_eVariationOn γ_up

/-- **Path-Connectedness Inheritance Across a Chord Split**: if `D ⊆ R₁ ∪ R₂` is path-connected
and its intersection with the split chord `R₁ ∩ R₂ = segment ℝ u v` is convex, then `D ∩ R₁` is
path-connected whenever it is nonempty. -/
theorem isPathConnected_inter_of_split {R₁ R₂ D : Set ℂ} {u v : ℂ}
    (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hinter : R₁ ∩ R₂ = segment ℝ u v)
    (hDsub : D ⊆ R₁ ∪ R₂) (hDpc : IsPathConnected D)
    (hDseg : Convex ℝ (D ∩ segment ℝ u v)) (hne : (D ∩ R₁).Nonempty) :
    IsPathConnected (D ∩ R₁) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨x₀, hx₀, fun {y} hy ↦ ?_⟩
  obtain ⟨γ, hγD⟩ := hDpc.joinedIn x₀ hx₀.1 y hy.1
  let g : I → ℂ := fun t ↦ γ t
  have hg_cont : Continuous g := γ.continuous
  have hg0_eq : g 0 = x₀ := γ.source
  have hg1_eq : g 1 = y := γ.target
  have hg0 : g 0 ∈ R₁ := hg0_eq ▸ hx₀.2
  have hg1 : g 1 ∈ R₁ := hg1_eq ▸ hy.2
  let aL : I → I := fun t ↦ sSup { s : I | s ≤ t ∧ g s ∈ R₁ }
  let bR : I → I := fun t ↦ sInf { s : I | t ≤ s ∧ g s ∈ R₁ }
  have hAL_ne : ∀ t : I, ({ s : I | s ≤ t ∧ g s ∈ R₁ }).Nonempty := fun t ↦ ⟨0, t.2.1, hg0⟩
  have hAL_closed : ∀ t : I, IsClosed { s : I | s ≤ t ∧ g s ∈ R₁ } :=
    fun t ↦ isClosed_Iic.inter (hR₁.preimage hg_cont)
  have hBR_ne : ∀ t : I, ({ s : I | t ≤ s ∧ g s ∈ R₁ }).Nonempty := fun t ↦ ⟨1, t.2.2, hg1⟩
  have hBR_closed : ∀ t : I, IsClosed { s : I | t ≤ s ∧ g s ∈ R₁ } :=
    fun t ↦ isClosed_Ici.inter (hR₁.preimage hg_cont)
  have haL_mem : ∀ t : I, aL t ≤ t ∧ g (aL t) ∈ R₁ :=
    fun t ↦ (hAL_closed t).csSup_mem (hAL_ne t) (OrderTop.bddAbove _)
  have hbR_mem : ∀ t : I, t ≤ bR t ∧ g (bR t) ∈ R₁ :=
    fun t ↦ (hBR_closed t).csInf_mem (hBR_ne t) (OrderBot.bddBelow _)
  have haL_lt : ∀ t : I, g t ∉ R₁ → aL t < t := fun t ht ↦
    lt_of_le_of_ne (haL_mem t).1 (fun h ↦ ht (h ▸ (haL_mem t).2))
  have hbR_gt : ∀ t : I, g t ∉ R₁ → t < bR t := fun t ht ↦
    lt_of_le_of_ne (hbR_mem t).1 (fun h ↦ ht (h.symm ▸ (hbR_mem t).2))
  have hexcursion_out : ∀ t s : I, g t ∉ R₁ → aL t < s → s < bR t → g s ∉ R₁ := by
    intro t s ht ha hb hsR₁
    rcases le_total s t with hst | hts
    · exact not_le.mpr ha (le_csSup (OrderTop.bddAbove _) ⟨hst, hsR₁⟩)
    · exact not_le.mpr hb (csInf_le (OrderBot.bddBelow _) ⟨hts, hsR₁⟩)
  have haL_const : ∀ t s : I, g t ∉ R₁ → aL t < s → s < bR t → aL s = aL t := by
    intro t s ht ha hb
    apply le_antisymm
    · refine csSup_le (hAL_ne s) fun r ⟨hrs, hrR₁⟩ ↦ ?_
      by_contra hgt; push Not at hgt
      exact hexcursion_out t r ht hgt (lt_of_le_of_lt hrs hb) hrR₁
    · exact le_csSup (OrderTop.bddAbove _) ⟨ha.le, (haL_mem t).2⟩
  have hbR_const : ∀ t s : I, g t ∉ R₁ → aL t < s → s < bR t → bR s = bR t := by
    intro t s ht ha hb
    apply le_antisymm
    · exact csInf_le (OrderBot.bddBelow _) ⟨hb.le, (hbR_mem t).2⟩
    · refine le_csInf (hBR_ne s) fun r ⟨hsr, hrR₁⟩ ↦ ?_
      by_contra hlt; push Not at hlt
      exact hexcursion_out t r ht (lt_of_lt_of_le ha hsr) hlt hrR₁
  have haL_seg : ∀ t : I, g t ∉ R₁ → g (aL t) ∈ segment ℝ u v := by
    intro t ht; rw [← hinter]; refine ⟨(haL_mem t).2, ?_⟩
    have hlt : (aL t : ℝ) < (bR t : ℝ) := lt_trans (haL_lt t ht) (hbR_gt t ht)
    have hseq : ∀ n : ℕ, ∃ s : I, (s : ℝ) = (aL t : ℝ) + ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) ∧
        g s ∈ R₂ := by
      intro n
      have hpos : (0 : ℝ) < ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) :=
        div_pos (sub_pos.mpr hlt) (by positivity)
      have hle : ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) < (bR t : ℝ) - (aL t : ℝ) :=
        div_lt_self (sub_pos.mpr hlt) (by linarith)
      let s : I := ⟨(aL t : ℝ) + ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ),
        ⟨by linarith [(aL t).2.1], by linarith [(bR t).2.2]⟩⟩
      have hs_out : g s ∉ R₁ := hexcursion_out t s ht
        (Subtype.mk_lt_mk.mpr (show (aL t : ℝ) < (s : ℝ) by linarith))
        (Subtype.mk_lt_mk.mpr (show (s : ℝ) < (bR t : ℝ) by linarith))
      exact ⟨s, rfl, (hDsub (hγD s)).resolve_left hs_out⟩
    choose s hs_val hs_R₂ using hseq
    have htend : Tendsto s atTop (𝓝 (aL t)) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ ↦ (aL t : ℝ) + ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ))
          atTop (𝓝 ((aL t : ℝ) + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [hs_val] using h1
    exact hR₂.mem_of_tendsto (hg_cont.continuousAt.tendsto.comp htend) (Eventually.of_forall hs_R₂)
  have hbR_seg : ∀ t : I, g t ∉ R₁ → g (bR t) ∈ segment ℝ u v := by
    intro t ht; rw [← hinter]; refine ⟨(hbR_mem t).2, ?_⟩
    have hlt : (aL t : ℝ) < (bR t : ℝ) := lt_trans (haL_lt t ht) (hbR_gt t ht)
    have hseq : ∀ n : ℕ, ∃ s : I, (s : ℝ) = (bR t : ℝ) - ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) ∧
        g s ∈ R₂ := by
      intro n
      have hpos : (0 : ℝ) < ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) :=
        div_pos (sub_pos.mpr hlt) (by positivity)
      have hle : ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ) < (bR t : ℝ) - (aL t : ℝ) :=
        div_lt_self (sub_pos.mpr hlt) (by linarith)
      let s : I := ⟨(bR t : ℝ) - ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ),
        ⟨by linarith [(aL t).2.1], by linarith [(bR t).2.2]⟩⟩
      have hs_out : g s ∉ R₁ := hexcursion_out t s ht
        (Subtype.mk_lt_mk.mpr (show (aL t : ℝ) < (s : ℝ) by linarith))
        (Subtype.mk_lt_mk.mpr (show (s : ℝ) < (bR t : ℝ) by linarith))
      exact ⟨s, rfl, (hDsub (hγD s)).resolve_left hs_out⟩
    choose s hs_val hs_R₂ using hseq
    have htend : Tendsto s atTop (𝓝 (bR t)) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ ↦ (bR t : ℝ) - ((bR t : ℝ) - (aL t : ℝ)) / (n + 2 : ℝ))
          atTop (𝓝 ((bR t : ℝ) - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [hs_val] using h1
    exact hR₂.mem_of_tendsto (hg_cont.continuousAt.tendsto.comp htend) (Eventually.of_forall hs_R₂)
  let g' : I → ℂ := fun t ↦
    if g t ∈ R₁ then g t else
      (1 - ((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))) • g (aL t) +
        (((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ))) • g (bR t)
  have hg'_cont : Continuous g' :=
    retract_continuous hg_cont haL_lt hbR_gt hexcursion_out haL_const hbR_const
  refine ⟨⟨⟨g', hg'_cont⟩, by simp only [g', hg0_eq, hx₀.2, ↓reduceIte],
    by simp only [g', hg1_eq, hy.2, ↓reduceIte]⟩, fun t ↦ ?_⟩
  change g' t ∈ D ∩ R₁
  dsimp only [g']; split_ifs with ht
  · exact ⟨hγD t, ht⟩
  · have hlt : (aL t : ℝ) < (t : ℝ) := haL_lt t ht
    have hgt : (t : ℝ) < (bR t : ℝ) := hbR_gt t ht
    have hden : 0 < (bR t : ℝ) - (aL t : ℝ) := by linarith
    have hlam0 : 0 ≤ ((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ)) :=
      div_nonneg (by linarith) hden.le
    have hlam1 : ((t : ℝ) - (aL t : ℝ)) / ((bR t : ℝ) - (aL t : ℝ)) ≤ 1 :=
      (div_le_one hden).mpr (by linarith)
    have hcomb := hDseg ⟨hγD (aL t), haL_seg t ht⟩ ⟨hγD (bR t), hbR_seg t ht⟩
      (sub_nonneg.mpr hlam1) hlam0 (by ring)
    exact ⟨hcomb.1, (hinter ▸ hcomb.2).1⟩

end

end Papers.arxiv_2405_21034
