module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08479.MaxPartitionZigZag

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Picard's Theorem for Continuum Real Trees of Circle Maps

This module formalizes Theorem 3.1 from Section 3 of Gröger and
Troscheit (*On continuum real trees of circle maps and their graphs*, `arXiv:2401.08479`),
proving $\overline{\dim}_{\mathrm{B}} \mathcal{T}(f) = \max(1, I(f))$ (and $= I(f)$ when
$V^1(f) = \infty$) on top of `MaxPartitionZigZag`.

## Main declarations

- `Papers.arxiv_2401_08479.one_le_upperBoxDim_circleTree_univ`,
  `Papers.arxiv_2401_08479.picard_upperBoxDim_le_max_one_variationIndex`,
  `Papers.arxiv_2401_08479.picard_upperBoxDim_le_variationIndex`,
  `Papers.arxiv_2401_08479.picard_variationIndex_le_upperBoxDim`,
  `Papers.arxiv_2401_08479.picard_upperBoxDim_eq_max_one_variationIndex`,
  `Papers.arxiv_2401_08479.picard_upperBoxDim_eq_variationIndex`:
  Theorem 3.1.

## Source correspondence

- `ContinuumTreeDuals.tex` (`arXiv:2401.08479`, Section 3):
  - Theorem 3.1 (`\label{thm:picard}`, lines 658–698 and 811–853):
    `picard_upperBoxDim_le_variationIndex`, `picard_variationIndex_le_upperBoxDim`,
    `picard_upperBoxDim_eq_variationIndex`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 4. Theorem 3.1: Upper Box Dimension Equals Variation Index -/

/-- For every non-constant circle map $f \in C(\mathbb{S}^1)$, the real tree $\mathcal{T}(f)$
contains an isometric copy of a non-degenerate compact interval $[0, M]$ ($M > 0$), so
`1 ≤ Metric.upperBoxDim (univ : Set (CircleTree f))`. -/
theorem one_le_upperBoxDim_circleTree_univ {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    1 ≤ Metric.upperBoxDim (univ : Set (CircleTree f)) := by
  let g := circleExcursion f; have hg := isExcursion_circleExcursion f
  obtain ⟨s₀, hs₀, t₀, ht₀, hst⟩ := (nontrivial_circleExcursion_iff f).mp hf
  have hex_pos : ∃ t₁ ∈ Icc (0 : ℝ) 1, 0 < g t₁ := by
    by_cases hs : 0 < g s₀
    · exact ⟨s₀, hs₀, hs⟩
    · have ht_ne : g t₀ ≠ 0 := fun ht0 ↦ hst
        ((le_antisymm (not_lt.mp hs) (hg.nonneg hs₀)).trans ht0.symm)
      exact ⟨t₀, ht₀, lt_of_le_of_ne (hg.nonneg ht₀) ht_ne.symm⟩
  obtain ⟨t₁, ht₁, hgt₁⟩ := hex_pos
  let M := g t₁; let F : Icc (0 : ℝ) M → Set ℝ := fun h ↦ {t ∈ Icc (0 : ℝ) t₁ | g t ≤ h.1}
  have hF_ne : ∀ h, (F h).Nonempty := fun h ↦
    ⟨0, ⟨le_rfl, ht₁.1⟩, by simpa [g, hg.zero_eq] using h.2.1⟩
  have hF_comp : ∀ h, IsCompact (F h) := fun h ↦
    isCompact_Icc.inter_right (isClosed_le (continuous_circleExcursion f) continuous_const)
  let σ : Icc (0 : ℝ) M → ℝ := fun h ↦ sSup (F h)
  have hσ_mem : ∀ h, σ h ∈ F h := fun h ↦ (hF_comp h).sSup_mem (hF_ne h)
  have hσ_Icc : ∀ h, σ h ∈ Icc (0 : ℝ) 1 := fun h ↦ ⟨(hσ_mem h).1.1, (hσ_mem h).1.2.trans ht₁.2⟩
  have hσ_gt : ∀ h, ∀ z ∈ Ioc (σ h) t₁, h.1 < g z := fun h z hz ↦ by
    by_contra hle; exact hz.1.not_ge (le_csSup (hF_comp h).bddAbove
      ⟨⟨(hσ_mem h).1.1.trans hz.1.le, hz.2⟩, not_lt.mp hle⟩)
  have hσ_val : ∀ h, g (σ h) = h.1 := by
    intro h; refine le_antisymm (hσ_mem h).2 ?_; by_contra hlt; rw [not_le] at hlt
    have hσ_lt : σ h < t₁ := lt_of_le_of_ne (hσ_mem h).1.2 fun heq ↦
      hlt.not_ge (by rw [heq]; exact h.2.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp (continuous_circleExcursion f) (σ h)
      (h.1 - g (σ h)) (sub_pos.mpr hlt)
    let z := min t₁ (σ h + δ / 2)
    have hz_gt : σ h < z := lt_min hσ_lt (by linarith)
    have hz_dist : dist z (σ h) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]; linarith [min_le_right t₁ (σ h + δ / 2)]
    have hgz_lt : g z < h.1 := by
      have := hball z hz_dist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    exact (hσ_gt h z ⟨hz_gt, min_le_left _ _⟩).not_ge hgz_lt.le
  have hσ_mono : Monotone σ := fun h₁ h₂ h12 ↦
    csSup_le_csSup (hF_comp h₂).bddAbove (hF_ne h₁) fun _ ht ↦ ⟨ht.1, ht.2.trans h12⟩
  let γ : Icc (0 : ℝ) M → CircleTree f := fun h ↦ circleTreeProj f ⟨σ h, hσ_Icc h⟩
  have hγ_isom : Isometry γ := by
    refine Isometry.of_dist_eq fun h₁ h₂ ↦ ?_
    wlog h12 : h₁ ≤ h₂ generalizing h₁ h₂
    · rw [dist_comm, this h₂ h₁ (le_of_not_ge h12), dist_comm]
    have hσ12 : σ h₁ ≤ σ h₂ := hσ_mono h12
    have hinf : Metric.contourInf g (σ h₁) (σ h₂) = h₁.1 := by
      refine le_antisymm ?_ (Metric.le_contourInf fun z hz ↦ ?_)
      · simpa [g, hσ_val h₁] using Metric.contourInf_le_left hg.continuousOn
          (hσ_Icc h₁) (hσ_Icc h₂)
      · rw [min_eq_left hσ12, max_eq_right hσ12] at hz
        rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
        · rw [hσ_val h₁]
        · exact (hσ_gt h₁ z ⟨hz_gt, hz.2.trans (hσ_mem h₂).1.2⟩).le
    rw [dist_circleTreeProj, Metric.contourDist_def, Subtype.dist_eq, Real.dist_eq]
    dsimp only [g] at hσ_val hinf ⊢
    rw [hσ_val h₁, hσ_val h₂, hinf,
      abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr h12))]; ring
  let Mnn : ℝ≥0 := ⟨M, hgt₁.le⟩
  let φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) M := fun t ↦
    ⟨M * t.1, mul_nonneg hgt₁.le t.2.1, mul_le_of_le_one_right hgt₁.le t.2.2⟩
  have hφ_surj : φ '' univ = univ := by
    ext y; simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨⟨y.1 / M, div_nonneg y.2.1 hgt₁.le, (div_le_one hgt₁).mpr y.2.2⟩,
      Subtype.ext (mul_div_cancel₀ y.1 hgt₁.ne')⟩
  have hφ_bilip : BiLipschitzWith Mnn⁻¹ Mnn φ :=
    ⟨AntilipschitzWith.of_le_mul_dist fun t₁ t₂ ↦ by
      change |t₁.1 - t₂.1| ≤ (M⁻¹ : ℝ) * |M * t₁.1 - M * t₂.1|
      rw [← mul_sub, abs_mul, abs_of_pos hgt₁, inv_mul_cancel_left₀ hgt₁.ne'],
     LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      change |M * t₁.1 - M * t₂.1| ≤ M * |t₁.1 - t₂.1|
      rw [← mul_sub, abs_mul, abs_of_pos hgt₁]⟩
  have hdim_M : Metric.upperBoxDim (univ : Set (Icc (0 : ℝ) M)) =
      Metric.upperBoxDim (univ : Set (Icc (0 : ℝ) 1)) := by
    rw [← hφ_surj]; exact hφ_bilip.biLipschitzOnWith.upperBoxDim_image
  have hdim_01 : Metric.upperBoxDim (univ : Set (Icc (0 : ℝ) 1)) = 1 := by
    have hrange : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) '' univ = Icc (0 : ℝ) 1 := by ext t; simp
    calc Metric.upperBoxDim (univ : Set (Icc (0 : ℝ) 1))
        = Metric.upperBoxDim ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) '' univ) :=
          (isometry_subtype_coe : Isometry (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
            ).biLipschitzWith.biLipschitzOnWith.upperBoxDim_image.symm
      _ = 1 := by rw [hrange, Metric.upperBoxDim_Icc_zero_one]
  calc (1 : ℝ≥0∞) = Metric.upperBoxDim (γ '' univ) := by
        rw [hγ_isom.biLipschitzWith.biLipschitzOnWith.upperBoxDim_image, hdim_M, hdim_01]
    _ ≤ Metric.upperBoxDim (univ : Set (CircleTree f)) := Metric.upperBoxDim_mono (subset_univ _)

private lemma dist_gt_two_mul_of_disjoint_closedBall_circleTree {f : C(UnitAddCircle, ℝ)}
    {r : ℝ} (hr : 0 < r) {x y : CircleTree f}
    (hdisj : Disjoint (Metric.closedBall x r) (Metric.closedBall y r)) :
    2 * r < dist x y := by
  by_contra hle; rw [not_lt] at hle
  let g := circleExcursion f; have hg := isExcursion_circleExcursion f
  obtain ⟨s, rfl⟩ := Metric.surjective_contourTreeMk hg.continuousOn x
  obtain ⟨t, rfl⟩ := Metric.surjective_contourTreeMk hg.continuousOn y
  wlog hst : s.1 ≤ t.1 generalizing s t
  · exact this t s hdisj.symm (by rwa [dist_comm]) (le_of_not_ge hst)
  rw [Metric.dist_contourTreeMk, Metric.contourDist_def] at hle
  obtain ⟨z₀, hz₀_mem, hgz₀⟩ := Metric.exists_mem_Icc_eq_contourInf hg.continuousOn s.2 t.2
  rw [min_eq_left hst, max_eq_right hst] at hz₀_mem
  have hz₀_Icc : z₀ ∈ Icc (0 : ℝ) 1 := ⟨s.2.1.trans hz₀_mem.1, hz₀_mem.2.trans t.2.2⟩
  let m := g z₀
  have hm_min : ∀ w ∈ Icc s.1 t.1, m ≤ g w := fun w hw ↦ by
    change circleExcursion f z₀ ≤ circleExcursion f w; rw [hgz₀]
    exact Metric.contourInf_le_of_mem_Icc hg.continuousOn s.2 t.2
      (by rwa [min_eq_left hst, max_eq_right hst])
  have hmem_ball : ∀ {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1),
      z₀ ∈ Icc (min w u) (max w u) → (∀ v ∈ Icc (min w u) (max w u), m ≤ g v) →
      g w + g u - 2 * m ≤ r →
      Metric.contourTreeMk hg.continuousOn ⟨w, hw⟩ ∈
        Metric.closedBall (Metric.contourTreeMk hg.continuousOn ⟨u, hu⟩) r := by
    intro w hw u hu hz₀_in hm_wu hbound
    rw [Metric.mem_closedBall, Metric.dist_contourTreeMk, Metric.contourDist_def]
    have hinf : Metric.contourInf g w u = m := le_antisymm
      (by dsimp only [m]; exact Metric.contourInf_le_of_mem_Icc hg.continuousOn hw hu hz₀_in)
      (Metric.le_contourInf hm_wu)
    rw [hinf]; exact hbound
  by_cases hs_close : g s.1 - m ≤ r
  · by_cases ht_close : g t.1 - m ≤ r
    · have hs_in : z₀ ∈ Icc (min z₀ s.1) (max z₀ s.1) := by
        rw [min_eq_right hz₀_mem.1, max_eq_left hz₀_mem.1]; exact ⟨hz₀_mem.1, le_rfl⟩
      have ht_in : z₀ ∈ Icc (min z₀ t.1) (max z₀ t.1) := by
        rw [min_eq_left hz₀_mem.2, max_eq_right hz₀_mem.2]; exact ⟨le_rfl, hz₀_mem.2⟩
      exact Set.disjoint_left.mp hdisj
        (hmem_ball hz₀_Icc s.2 hs_in (fun w hw ↦ by
          rw [min_eq_right hz₀_mem.1, max_eq_left hz₀_mem.1] at hw
          exact hm_min w ⟨hw.1, hw.2.trans hz₀_mem.2⟩) (by dsimp [m] at *; linarith))
        (hmem_ball hz₀_Icc t.2 ht_in (fun w hw ↦ by
          rw [min_eq_left hz₀_mem.2, max_eq_right hz₀_mem.2] at hw
          exact hm_min w ⟨hz₀_mem.1.trans hw.1, hw.2⟩) (by dsimp [m] at *; linarith))
    · rw [not_le] at ht_close
      let St := {w ∈ Icc z₀ t.1 | g w = g t.1 - r}
      have hSt_ne : St.Nonempty := by
        obtain ⟨w, hw_mem, hgw⟩ := intermediate_value_Icc hz₀_mem.2
          (hg.continuousOn.mono (Icc_subset_Icc (s.2.1.trans hz₀_mem.1) t.2.2))
          (show g t.1 - r ∈ Icc (g z₀) (g t.1) from ⟨by dsimp [m] at *; linarith, by linarith⟩)
        exact ⟨w, hw_mem, hgw⟩
      have hSt_comp : IsCompact St :=
        isCompact_Icc.inter_right (isClosed_eq (continuous_circleExcursion f) continuous_const)
      let w := sSup St; have hw_mem : w ∈ St := hSt_comp.sSup_mem hSt_ne
      have hw_Icc : w ∈ Icc (0 : ℝ) 1 :=
        ⟨s.2.1.trans (hz₀_mem.1.trans hw_mem.1.1), hw_mem.1.2.trans t.2.2⟩
      have hsw : s.1 ≤ w := hz₀_mem.1.trans hw_mem.1.1
      have hw_ge_on : ∀ u ∈ Icc w t.1, g w ≤ g u := by
        intro u hu; by_contra hlt_u; rw [not_le] at hlt_u
        obtain ⟨v, hv_mem, hgv⟩ := intermediate_value_Icc hu.2
          (hg.continuousOn.mono (Icc_subset_Icc (hw_Icc.1.trans hu.1) t.2.2))
          (show g t.1 - r ∈ Icc (g u) (g t.1) from
            ⟨by linarith [hw_mem.2], by linarith [hr.le]⟩)
        have hv_le : v ≤ w := le_csSup hSt_comp.bddAbove
          ⟨⟨hw_mem.1.1.trans (hu.1.trans hv_mem.1), hv_mem.2⟩, hgv⟩
        have hne_wu : w ≠ u := fun h ↦ hlt_u.ne (by rw [h])
        linarith [(lt_of_le_of_ne hu.1 hne_wu).trans_le hv_mem.1]
      have hsw_in : z₀ ∈ Icc (min w s.1) (max w s.1) := by
        rw [min_eq_right hsw, max_eq_left hsw]; exact ⟨hz₀_mem.1, hw_mem.1.1⟩
      refine Set.disjoint_left.mp hdisj
        (hmem_ball hw_Icc s.2 hsw_in (fun u hu ↦ by
          rw [min_eq_right hsw, max_eq_left hsw] at hu
          exact hm_min u ⟨hu.1, hu.2.trans hw_mem.1.2⟩)
          (by have := hw_mem.2; dsimp [m] at *; linarith)) ?_
      rw [Metric.mem_closedBall, Metric.dist_contourTreeMk, Metric.contourDist_def]
      have hinf_wt : Metric.contourInf g w t.1 = g w := le_antisymm
        (by simpa [g] using Metric.contourInf_le_left hg.continuousOn hw_Icc t.2)
        (Metric.le_contourInf fun u hu ↦ by
          rw [min_eq_left hw_mem.1.2, max_eq_right hw_mem.1.2] at hu; exact hw_ge_on u hu)
      rw [hinf_wt]; have := hw_mem.2; dsimp [g] at *; linarith
  · rw [not_le] at hs_close
    let Ss := {w ∈ Icc s.1 z₀ | g w = g s.1 - r}
    have hSs_ne : Ss.Nonempty := by
      obtain ⟨w, hw_mem, hgw⟩ := intermediate_value_Icc' hz₀_mem.1
        (hg.continuousOn.mono (Icc_subset_Icc s.2.1 (hz₀_mem.2.trans t.2.2)))
        (show g s.1 - r ∈ Icc (g z₀) (g s.1) from ⟨by dsimp [m] at *; linarith, by linarith⟩)
      exact ⟨w, hw_mem, hgw⟩
    have hSs_comp : IsCompact Ss :=
      isCompact_Icc.inter_right (isClosed_eq (continuous_circleExcursion f) continuous_const)
    let w := sInf Ss; have hw_mem : w ∈ Ss := hSs_comp.sInf_mem hSs_ne
    have hw_Icc : w ∈ Icc (0 : ℝ) 1 :=
      ⟨s.2.1.trans hw_mem.1.1, hw_mem.1.2.trans (hz₀_mem.2.trans t.2.2)⟩
    have hwt : w ≤ t.1 := hw_mem.1.2.trans hz₀_mem.2
    have hw_ge_on : ∀ u ∈ Icc s.1 w, g w ≤ g u := by
      intro u hu; by_contra hlt_u; rw [not_le] at hlt_u
      obtain ⟨v, hv_mem, hgv⟩ := intermediate_value_Icc' hu.1
        (hg.continuousOn.mono (Icc_subset_Icc s.2.1 (hu.2.trans hw_Icc.2)))
        (show g s.1 - r ∈ Icc (g u) (g s.1) from
          ⟨by linarith [hw_mem.2], by linarith [hr.le]⟩)
      have hw_le : w ≤ v := csInf_le hSs_comp.bddBelow
        ⟨⟨hv_mem.1, hv_mem.2.trans (hu.2.trans hw_mem.1.2)⟩, hgv⟩
      have hne_uw : u ≠ w := fun h ↦ hlt_u.ne (by rw [← h])
      linarith [hv_mem.2.trans_lt (lt_of_le_of_ne hu.2 hne_uw)]
    have hwt_in : z₀ ∈ Icc (min w t.1) (max w t.1) := by
      rw [min_eq_left hwt, max_eq_right hwt]; exact ⟨hw_mem.1.2, hz₀_mem.2⟩
    refine Set.disjoint_left.mp hdisj ?_
      (hmem_ball hw_Icc t.2 hwt_in (fun u hu ↦ by
        rw [min_eq_left hwt, max_eq_right hwt] at hu
        exact hm_min u ⟨hw_mem.1.1.trans hu.1, hu.2⟩)
        (by have := hw_mem.2; dsimp [m] at *; linarith))
    rw [Metric.mem_closedBall, Metric.dist_contourTreeMk, Metric.contourDist_def]
    have hinf_ws : Metric.contourInf g w s.1 = g w := le_antisymm
      (by simpa [g] using Metric.contourInf_le_left hg.continuousOn hw_Icc s.2)
      (Metric.le_contourInf fun u hu ↦ by
        rw [min_eq_right hw_mem.1.1, max_eq_left hw_mem.1.1] at hu; exact hw_ge_on u hu)
    rw [hinf_ws]; have := hw_mem.2; dsimp [g] at *; linarith

private lemma ePVariationOn_Icc_ge_pred_mul_of_disjoint_closedBall_circleTree
    {f : C(UnitAddCircle, ℝ)} {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    {C : Finset (CircleTree f)} (hC_disj : IsDisjointClosedBallFamily r (C : Set (CircleTree f)))
    (hC_pos : 1 ≤ C.card) :
    ((C.card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (r ^ p) ≤
      ePVariationOn p (circleExcursion f) (Icc 0 1) := by
  classical
  let g := circleExcursion f
  have hg := isExcursion_circleExcursion f
  let xPt : CircleTree f → Icc (0 : ℝ) 1 := fun c ↦
    (Metric.surjective_contourTreeMk hg.continuousOn c).choose
  have hxPt_proj : ∀ c : CircleTree f, circleTreeProj f (xPt c) = c := fun c ↦ by
    rw [circleTreeProj_def]
    exact (Metric.surjective_contourTreeMk hg.continuousOn c).choose_spec
  have hxPt_inj : Set.InjOn (fun c ↦ (xPt c).1) (C : Set (CircleTree f)) := by
    intro c _ d _ hcd
    have hsub : xPt c = xPt d := Subtype.ext hcd
    rw [← hxPt_proj c, ← hxPt_proj d, hsub]
  let X : Finset ℝ := C.image (fun c ↦ (xPt c).1)
  have hX_card : X.card = C.card := Finset.card_image_of_injOn hxPt_inj
  let N := C.card
  let e : Fin N ↪o ℝ := X.orderEmbOfFin hX_card
  have he_mem : ∀ i : Fin N, e i ∈ X := fun i ↦ X.orderEmbOfFin_mem hX_card i
  have he_Icc : ∀ i : Fin N, e i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    obtain ⟨c, _, hc_eq⟩ := Finset.mem_image.mp (he_mem i)
    rw [← hc_eq]
    exact (xPt c).2
  have hc_of : ∀ i : Fin N, ∃ c ∈ C, (xPt c).1 = e i := fun i ↦
    Finset.mem_image.mp (he_mem i)
  let cPt : Fin N → CircleTree f := fun i ↦ (hc_of i).choose
  have hcPt_mem : ∀ i : Fin N, cPt i ∈ C := fun i ↦ (hc_of i).choose_spec.1
  have hcPt_val : ∀ i : Fin N, (xPt (cPt i)).1 = e i := fun i ↦ (hc_of i).choose_spec.2
  have hcPt_proj : ∀ i : Fin N, circleTreeProj f ⟨e i, he_Icc i⟩ = cPt i := fun i ↦ by
    have hsub : (⟨e i, he_Icc i⟩ : Icc (0 : ℝ) 1) = xPt (cPt i) :=
      Subtype.ext (hcPt_val i).symm
    rw [hsub, hxPt_proj]
  let m := N - 1
  have hm1 : m + 1 = N := Nat.sub_add_cancel hC_pos
  have hex_z : ∀ i : Fin m, ∃ z ∈ Icc (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩),
      g z = Metric.contourInf g (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩) := by
    intro i
    have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    obtain ⟨z, hz_mem, hgz⟩ := Metric.exists_mem_Icc_eq_contourInf hg.continuousOn
      (he_Icc ⟨i.1, by omega⟩) (he_Icc ⟨i.1 + 1, by omega⟩)
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at hz_mem
    exact ⟨z, hz_mem, hgz⟩
  let zPt : Fin m → ℝ := fun i ↦ (hex_z i).choose
  have hz_mem : ∀ i : Fin m, zPt i ∈ Icc (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩) :=
    fun i ↦ (hex_z i).choose_spec.1
  have hz_eq : ∀ i : Fin m, g (zPt i) =
      Metric.contourInf g (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩) :=
    fun i ↦ (hex_z i).choose_spec.2
  let u : ℕ → ℝ := fun k ↦
    if h : k ≤ 2 * m then
      if hev : k % 2 = 0 then e ⟨k / 2, by omega⟩
      else zPt ⟨k / 2, by omega⟩
    else 1
  have hu_step : ∀ k < 2 * m, u k ≤ u (k + 1) := by
    intro k hk
    by_cases hev : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp only [u, dite_eq_left hk.le, dite_eq_left (Nat.succ_le_of_lt hk),
        dite_eq_left hev, dite_eq_right hodd]
      have hmem := (hz_mem ⟨k / 2, by omega⟩).1
      simpa [hdiv] using hmem
    · have hev1 : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      simp only [u, dite_eq_left hk.le, dite_eq_left (Nat.succ_le_of_lt hk),
        dite_eq_right hev, dite_eq_left hev1]
      have hmem := (hz_mem ⟨k / 2, by omega⟩).2
      simpa [hdiv] using hmem
  have hu_mono : MonotoneOn u (Iic (2 * m)) := by
    intro a _ b hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have hb' : a + d ∈ Iic (2 * m) := le_trans (Nat.le_succ _) hb
      exact (ih hb').trans (hu_step (a + d) (Nat.lt_of_succ_le hb))
  have hu_Icc : ∀ k ≤ 2 * m, u k ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    by_cases hev : k % 2 = 0
    · simp only [u, dite_eq_left hk, dite_eq_left hev]
      exact he_Icc ⟨k / 2, by omega⟩
    · simp only [u, dite_eq_left hk, dite_eq_right hev]
      have hz := hz_mem ⟨k / 2, by omega⟩
      exact ⟨(he_Icc ⟨k / 2, by omega⟩).1.trans hz.1,
        hz.2.trans (he_Icc ⟨k / 2 + 1, by omega⟩).2⟩
  have hvar_sum :
      ∑ k ∈ Finset.range (2 * m), edist (g (u (k + 1))) (g (u k)) ^ p ≤
        ePVariationOn p g (Icc 0 1) :=
    ePVariationOn.sum_le_of_monotoneOn_Iic hu_mono hu_Icc
  have hpair_ge : ∀ i ∈ Finset.range m, ENNReal.ofReal (r ^ p) ≤
      edist (g (u (2 * i + 1))) (g (u (2 * i))) ^ p +
        edist (g (u (2 * i + 2))) (g (u (2 * i + 1))) ^ p := by
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    let i₀ : Fin N := ⟨i, by omega⟩
    let i₁ : Fin N := ⟨i + 1, by omega⟩
    have hne_e : e i₀ ≠ e i₁ := (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).ne
    have hne_c : cPt i₀ ≠ cPt i₁ := fun h ↦ hne_e (by
      rw [← hcPt_val i₀, ← hcPt_val i₁, show xPt (cPt i₀) = xPt (cPt i₁) by rw [h]])
    have hdist_gt : 2 * r < dist (cPt i₀) (cPt i₁) :=
      dist_gt_two_mul_of_disjoint_closedBall_circleTree hr
        (hC_disj _ (hcPt_mem i₀) _ (hcPt_mem i₁) hne_c)
    rw [← hcPt_proj i₀, ← hcPt_proj i₁, dist_circleTreeProj, Metric.contourDist_def] at hdist_gt
    have hz_i : g (zPt ⟨i, hi_lt⟩) = Metric.contourInf g (e i₀) (e i₁) := hz_eq ⟨i, hi_lt⟩
    have hu0 : u (2 * i) = e i₀ := by
      simp only [u, dite_eq_left (by omega : 2 * i ≤ 2 * m),
        dite_eq_left (by omega : (2 * i) % 2 = 0)]
      congr 1; ext; dsimp [i₀]; omega
    have hu1 : u (2 * i + 1) = zPt ⟨i, hi_lt⟩ := by
      simp only [u, dite_eq_left (by omega : 2 * i + 1 ≤ 2 * m),
        dite_eq_right (by omega : (2 * i + 1) % 2 ≠ 0)]
      congr 1; ext; dsimp; omega
    have hu2 : u (2 * i + 2) = e i₁ := by
      simp only [u, dite_eq_left (by omega : 2 * i + 2 ≤ 2 * m),
        dite_eq_left (by omega : (2 * i + 2) % 2 = 0)]
      congr 1; ext; dsimp [i₁]; omega
    have hsum_gt : 2 * r < |g (u (2 * i + 1)) - g (u (2 * i))| +
        |g (u (2 * i + 2)) - g (u (2 * i + 1))| := by
      rw [hu0, hu1, hu2]
      have h1 : g (e i₀) - g (zPt ⟨i, hi_lt⟩) ≤ |g (zPt ⟨i, hi_lt⟩) - g (e i₀)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have h2 : g (e i₁) - g (zPt ⟨i, hi_lt⟩) ≤ |g (e i₁) - g (zPt ⟨i, hi_lt⟩)| :=
        le_abs_self _
      dsimp [g] at h1 h2 hdist_gt hz_i ⊢
      linarith
    have hstep_rpow : ∀ x y : ℝ, r ≤ |x - y| →
        ENNReal.ofReal (r ^ p) ≤ edist x y ^ p := fun x y hxy ↦ by
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le hxy hp)
    rcases le_or_gt r |g (u (2 * i + 1)) - g (u (2 * i))| with h1 | h1
    · exact (hstep_rpow _ _ h1).trans le_self_add
    · have h2 : r ≤ |g (u (2 * i + 2)) - g (u (2 * i + 1))| := by linarith
      exact (hstep_rpow _ _ h2).trans le_add_self
  have hsum_pair :
      ∑ i ∈ Finset.range m,
        (edist (g (u (2 * i + 1))) (g (u (2 * i))) ^ p +
          edist (g (u (2 * i + 2))) (g (u (2 * i + 1))) ^ p) =
        ∑ k ∈ Finset.range (2 * m), edist (g (u (k + 1))) (g (u k)) ^ p := by
    let w : ℕ → ℝ≥0∞ := fun k ↦ edist (g (u (k + 1))) (g (u k)) ^ p
    change ∑ i ∈ Finset.range m, (w (2 * i) + w (2 * i + 1)) = ∑ k ∈ Finset.range (2 * m), w k
    clear hvar_sum hpair_ge
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  calc ((C.card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (r ^ p)
      = ∑ _i ∈ Finset.range m, ENNReal.ofReal (r ^ p) := by simp [m, N]
    _ ≤ ∑ i ∈ Finset.range m,
          (edist (g (u (2 * i + 1))) (g (u (2 * i))) ^ p +
            edist (g (u (2 * i + 2))) (g (u (2 * i + 1))) ^ p) :=
          Finset.sum_le_sum hpair_ge
    _ = ∑ k ∈ Finset.range (2 * m), edist (g (u (k + 1))) (g (u k)) ^ p := hsum_pair
    _ ≤ ePVariationOn p g (Icc 0 1) := hvar_sum

/-- **Theorem 3.1 (`\label{thm:picard}`, upper bound)**: for every non-constant continuous
circle map $f \in C(\mathbb{S}^1)$,
$\overline{\dim}_{\mathrm{B}} \mathcal{T}(f) \le \max(1, I(f))$. -/
theorem picard_upperBoxDim_le_max_one_variationIndex {f : C(UnitAddCircle, ℝ)}
    (_hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    Metric.upperBoxDim (univ : Set (CircleTree f)) ≤ max 1 (variationIndex f) := by
  by_contra! hlt
  obtain ⟨p, hpb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hp_gt := hpb.2.1; have hp_lt := hpb.2.2
  obtain ⟨s, hsb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp_lt
  have hs_gt := hsb.2.1; have hs_lt := hsb.2.2
  have hp1 : 1 < p := by
    rw [← ENNReal.ofReal_one] at *
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp
      (lt_of_le_of_lt (le_max_left _ _) hp_gt)
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hps : p < s := (ENNReal.ofReal_lt_ofReal_iff
    (ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hp_pos).trans hs_gt))).mp hs_gt
  have hs_pos : 0 < s := hp_pos.trans hps
  have hp_top : circlePVariation p f = ⊤ := by
    by_contra hfin; classical
    let g := circleExcursion f; have hg := isExcursion_circleExcursion f; let T := CircleTree f
    have hT_tb : TotallyBounded (univ : Set T) :=
      (Metric.compactSpace_contourTree (hf := hg.continuousOn)).isCompact_univ.totallyBounded
    rw [upperBoxDim_eq_limsup_disjointClosedBallNumber hT_tb] at hs_lt
    have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hs_lt
    let B₀ : ℝ := (circlePVariation p f).toReal
    have htend : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ (p - s)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun r : ℝ ↦ r ^ (p - s)) (𝓝[>] 0) atTop := by
        refine ((tendsto_rpow_atTop (sub_pos.mpr hps)).comp tendsto_inv_nhdsGT_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        dsimp only [Function.comp_apply]; rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_sub]
      exact Filter.Tendsto.const_mul_atTop (by norm_num) h1
    have hev_big := (Filter.tendsto_atTop.mp htend) (max B₀ 2 + 1)
    have hev_small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min 1 ((1 / 4 : ℝ) ^ (1 / s)) :=
      Filter.mem_of_superset
        (Ioo_mem_nhdsGT (lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)))
        fun _ h ↦ h.2
    obtain ⟨r, hr_freq, (hr_pos : 0 < r), hr_big, hr_small⟩ :=
      (hfreq.and_eventually ((Filter.eventually_iff.mpr self_mem_nhdsWithin).and
        (hev_big.and hev_small))).exists
    have hr1 : r < 1 := hr_small.trans_le (min_le_left _ _)
    have hnlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr1)
    have hs_lt_log :
        s < Real.log (disjointClosedBallNumber r (univ : Set T) : ℝ) / (-Real.log r) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs_pos.le).mp hr_freq
    have hr_s_lt : r ^ (-s) < (disjointClosedBallNumber r (univ : Set T) : ℝ) := by
      have h1 : s * (-Real.log r) < Real.log (disjointClosedBallNumber r (univ : Set T) : ℝ) :=
        (lt_div_iff₀ hnlog).mp hs_lt_log
      have hN_pos : (0 : ℝ) < (disjointClosedBallNumber r (univ : Set T) : ℝ) := by
        by_contra hle; rw [not_lt] at hle
        have hN0 : (disjointClosedBallNumber r (univ : Set T) : ℝ) = 0 :=
          le_antisymm hle (Nat.cast_nonneg _)
        rw [hN0, Real.log_zero] at h1; linarith [mul_pos hs_pos hnlog]
      have hexp := Real.exp_lt_exp.mpr (by linarith : Real.log r * (-s) <
        Real.log (disjointClosedBallNumber r (univ : Set T) : ℝ))
      rwa [← Real.rpow_def_of_pos hr_pos, Real.exp_log hN_pos] at hexp
    have h4_lt : (4 : ℝ) < r ^ (-s) := by
      have h1 : r ^ s < ((1 / 4 : ℝ) ^ (1 / s)) ^ s :=
        Real.rpow_lt_rpow hr_pos.le (hr_small.trans_le (min_le_right _ _)) hs_pos
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hs_pos.ne', Real.rpow_one] at h1
      have h2 : (4 : ℝ) < (r ^ s)⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hr_pos s)]; linarith
      rwa [← Real.rpow_neg hr_pos.le] at h2
    let N := disjointClosedBallNumber r (univ : Set T)
    have hN4 : 4 ≤ N := by have : (4 : ℝ) < (N : ℝ) := h4_lt.trans hr_s_lt; exact_mod_cast this.le
    let S_balls : Set ℕ := {n : ℕ | ∃ C : Finset T, (C : Set T) ⊆ univ ∧
      IsDisjointClosedBallFamily r (C : Set T) ∧ C.card = n}
    have hS_bdd : BddAbove S_balls := by
      by_contra hnot_bdd; have hN0 : N = 0 := Nat.sSup_of_not_bddAbove hnot_bdd; omega
    obtain ⟨C, _, hC_disj, hC_card⟩ :=
      Nat.sSup_mem (s := S_balls) ⟨0, ⟨∅, by simp, by simp, rfl⟩⟩ hS_bdd
    change C.card = N at hC_card
    have hC_pos : 1 ≤ C.card := by omega
    have hC_var :=
      ePVariationOn_Icc_ge_pred_mul_of_disjoint_closedBall_circleTree hp_pos.le hr_pos hC_disj
        hC_pos
    have hvar_toReal : (((C.card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (r ^ p)).toReal ≤ B₀ := by
      have h1 : ((C.card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (r ^ p) ≤ circlePVariation p f := by
        rw [circlePVariation_def]; exact hC_var
      exact ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr_pos.le p)] at hvar_toReal
    have hN_half : (1 / 2 : ℝ) * r ^ (-s) ≤ ((C.card - 1 : ℕ) : ℝ) := by
      have hC_cast : ((C.card - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [hC_card, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      linarith
    have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr_pos p
    have hprod_le : (1 / 2 : ℝ) * r ^ (p - s) ≤ B₀ := by
      calc (1 / 2 : ℝ) * r ^ (p - s)
          = ((1 / 2 : ℝ) * r ^ (-s)) * r ^ p := by
            rw [mul_assoc, ← Real.rpow_add hr_pos]; congr 2; ring
        _ ≤ ((C.card - 1 : ℕ) : ℝ) * r ^ p := mul_le_mul_of_nonneg_right hN_half hrp_pos.le
        _ ≤ B₀ := hvar_toReal
    linarith [le_max_left B₀ 2]
  rw [variationIndex_def] at hp_gt
  refine hp_gt.not_ge ((le_sSup ?_).trans (le_max_right _ _))
  exact ⟨ENNReal.one_le_ofReal.mpr hp1.le, ENNReal.ofReal_ne_top,
    by rwa [ENNReal.toReal_ofReal hp_pos.le]⟩

/-- **Theorem 3.1 (`\label{thm:picard}`, upper bound when $V^1(f) = \infty$)**: for every
non-constant continuous circle map $f \in C(\mathbb{S}^1)$ with infinite $1$-variation,
$\overline{\dim}_{\mathrm{B}} \mathcal{T}(f) \le I(f)$. -/
theorem picard_upperBoxDim_le_variationIndex {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) (h1 : circlePVariation 1 f = ⊤) :
    Metric.upperBoxDim (univ : Set (CircleTree f)) ≤ variationIndex f :=
  (picard_upperBoxDim_le_max_one_variationIndex hf).trans_eq
    (max_eq_right (one_le_variationIndex_of_circlePVariation_one_eq_top h1))

/-- **Theorem 3.1 (`\label{thm:picard}`, lower bound)**: for every non-constant continuous
circle map $f \in C(\mathbb{S}^1)$,
$I(f) \le \overline{\dim}_{\mathrm{B}} \mathcal{T}(f)$. -/
theorem picard_variationIndex_le_upperBoxDim {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    variationIndex f ≤ Metric.upperBoxDim (univ : Set (CircleTree f)) := by
  by_contra! hlt
  have h1_dim : (1 : ℝ≥0∞) ≤ Metric.upperBoxDim (univ : Set (CircleTree f)) :=
    one_le_upperBoxDim_circleTree_univ hf
  obtain ⟨s, hsb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hs_gt := hsb.2.1; have hs_lt := hsb.2.2
  obtain ⟨p, hpb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs_lt
  have hp_gt := hpb.2.1; have hp_lt := hpb.2.2
  have hs1 : 1 < s := by
    rw [← ENNReal.ofReal_one] at *
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp (lt_of_le_of_lt h1_dim hs_gt)
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hsp : s < p := (ENNReal.ofReal_lt_ofReal_iff
    (ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hs_pos).trans hp_gt))).mp hp_gt
  have hp1 : 1 ≤ p := (hs1.trans hsp).le; have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hp_inf : circlePVariation p f = ⊤ := circlePVariation_eq_top_of_lt_variationIndex hp1 hp_lt
  let g := circleExcursion f; have hg := isExcursion_circleExcursion f; let T := CircleTree f
  have hT_tb : TotallyBounded (univ : Set T) :=
    (Metric.compactSpace_contourTree (hf := hg.continuousOn)).isCompact_univ.totallyBounded
  obtain ⟨s₀, hs₀_lt, C₀, hC₀⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hs_gt
  have hs₀_le : (s₀ : ℝ) ≤ s :=
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg s₀.coe_nonneg).mp (by simpa using hs₀_lt)).le
  obtain ⟨B_sup, hB_sup⟩ := isCompact_Icc.bddAbove_image hg.continuousOn
  let M_osc := max B_sup 1
  have hM_osc_pos : 0 < M_osc := zero_lt_one.trans_le (le_max_right B_sup 1)
  have hg_le_osc : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ M_osc := fun t ht ↦
    (hB_sup (mem_image_of_mem _ ht)).trans (le_max_left B_sup 1)
  obtain ⟨k₀_nat, hk₀_nat⟩ := exists_nat_gt (Real.log M_osc / Real.log 2)
  let k₀ : ℤ := -(k₀_nat : ℤ)
  have hosc_lt_pow : M_osc < (2 : ℝ) ^ (-k₀) := by
    have h1 : Real.log M_osc < (k₀_nat : ℝ) * Real.log 2 :=
      (div_lt_iff₀ (Real.log_pos one_lt_two)).mp hk₀_nat
    have hexp := Real.exp_lt_exp.mpr (by linarith : Real.log M_osc < Real.log 2 * (k₀_nat : ℝ))
    rw [Real.exp_log hM_osc_pos, ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast] at hexp
    have hk₀_neg : -k₀ = (k₀_nat : ℤ) := by dsimp [k₀]; ring
    rw [hk₀_neg, zpow_natCast]; exact hexp
  have hcov_half_ne_top : Metric.coveringNumber (1 / 2 : ℝ≥0) (univ : Set T) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
        (by norm_num : (0 : ℝ≥0) < 1 / 2) hT_tb)
  let N_half : ℕ := (Metric.coveringNumber (1 / 2 : ℝ≥0) (univ : Set T)).toNat
  have hN_half_coe : ((Metric.coveringNumber (1 / 2 : ℝ≥0) (univ : Set T) : ℕ∞) : ℝ≥0∞) =
      (N_half : ℝ≥0∞) := by exact_mod_cast (ENat.natCast_toNat hcov_half_ne_top).symm
  let C_cov : ℝ :=
    max ((C₀ : ℝ) * (4 : ℝ) ^ s) ((N_half : ℝ) * (2 : ℝ) ^ (-s * (k₀ : ℝ))) + 1
  have hC_cov_pos : 0 < C_cov := by
    dsimp [C_cov]
    positivity [le_max_left ((C₀ : ℝ) * (4 : ℝ) ^ s) ((N_half : ℝ) * (2 : ℝ) ^ (-s * (k₀ : ℝ)))]
  have hsep_bound : ∀ (k : ℤ), k₀ ≤ k → ∀ (A : Finset T),
      IsStrictSeparated ((2 : ℝ) ^ (-(k + 1))) (A : Set T) →
      (A.card : ℝ) ≤ C_cov * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) := by
    intro k hk A hAsep
    let r_k : ℝ := (2 : ℝ) ^ (-(k + 2)); have hr_k_pos : 0 < r_k := zpow_pos zero_lt_two _
    let ε : ℝ≥0 := r_k.toNNReal; have hε_pos : 0 < ε := Real.toNNReal_pos.mpr hr_k_pos
    have hε_coe : (ε : ℝ) = r_k := Real.coe_toNNReal r_k hr_k_pos.le
    have h2ε : 2 * (ε : ℝ) = (2 : ℝ) ^ (-(k + 1)) := by
      rw [hε_coe]; dsimp [r_k]; rw [← zpow_one_add₀ two_ne_zero]; congr 1; ring
    have hA_sep' : Metric.IsSeparated (2 * ε) (A : Set T) := fun x hx y hy hne ↦ by
      have hlt : 2 * (ε : ℝ) < dist x y := h2ε ▸ hAsep x hx y hy hne
      have h2ε_pos : 0 < 2 * (ε : ℝ) := mul_pos two_pos hε_pos
      dsimp only; rw [edist_dist]
      have hcoe : (2 : ℝ≥0∞) * (ε : ℝ≥0∞) = ENNReal.ofReal (2 * (ε : ℝ)) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
      rw [hcoe]; exact (ENNReal.ofReal_lt_ofReal_iff (h2ε_pos.trans hlt)).mpr hlt
    have hA_le_cov : ((A.card : ℕ∞) : ℝ≥0∞) ≤ (Metric.coveringNumber ε (univ : Set T) : ℝ≥0∞) := by
      exact_mod_cast (Set.encard_coe_eq_coe_finsetCard A).symm.trans_le <|
        (hA_sep'.encard_le_packingNumber (subset_univ _)).trans <|
          (Metric.packingNumber_two_mul_le_externalCoveringNumber ε univ).trans
            (Metric.externalCoveringNumber_le_coveringNumber ε univ)
    rcases le_or_gt 0 k with hk0 | hk_neg
    · have hε_le1 : ε ≤ 1 := by
        rw [← NNReal.coe_le_coe, hε_coe, NNReal.coe_one]
        have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -(k + 2) ≤ 0 by omega)
        rw [zpow_zero] at hpow; exact hpow
      have hbox := hA_le_cov.trans ((Metric.hasBoxScaling_iff.mp hC₀).2 hε_pos hε_le1)
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv] at hbox
      have hcard_real : (A.card : ℝ) ≤ (C₀ : ℝ) * (ε : ℝ)⁻¹ ^ (s₀ : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using hbox)
      have hε_inv : (ε : ℝ)⁻¹ = (2 : ℝ) ^ ((k + 2 : ℤ) : ℝ) := by
        rw [hε_coe]; dsimp [r_k]; rw [← zpow_neg, neg_neg, Real.rpow_intCast]
      have hrpow_le : (ε : ℝ)⁻¹ ^ (s₀ : ℝ) ≤ (4 : ℝ) ^ s * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) := by
        calc (ε : ℝ)⁻¹ ^ (s₀ : ℝ) ≤ (ε : ℝ)⁻¹ ^ s := Real.rpow_le_rpow_of_exponent_le
              (hε_inv ▸ Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
                (Int.cast_nonneg (n := k + 2) (by omega))) hs₀_le
          _ = ((2 : ℝ) ^ ((k + 2 : ℤ) : ℝ)) ^ s := by rw [hε_inv]
          _ = (2 : ℝ) ^ s * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) := by
              rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
              congr 1; push_cast; ring
          _ ≤ (4 : ℝ) ^ s * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) := by gcongr; norm_num
      calc (A.card : ℝ) ≤ ((C₀ : ℝ) * (4 : ℝ) ^ s) * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) := by
            linarith [hcard_real.trans (mul_le_mul_of_nonneg_left hrpow_le C₀.coe_nonneg)]
        _ ≤ C_cov * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) := by
            gcongr; dsimp [C_cov]; linarith [le_max_left ((C₀ : ℝ) * (4 : ℝ) ^ s)
              ((N_half : ℝ) * (2 : ℝ) ^ (-s * (k₀ : ℝ)))]
    · have hhalf_le : (1 / 2 : ℝ≥0) ≤ ε := by
        rw [← NNReal.coe_le_coe, hε_coe]; dsimp only [r_k]; push_cast
        calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
          _ ≤ (2 : ℝ) ^ (-(k + 2)) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hcard_le_N : (A.card : ℝ) ≤ (N_half : ℝ) := by
        have h1 : ((A.card : ℕ∞) : ℝ≥0∞) ≤ (N_half : ℝ≥0∞) :=
          (hA_le_cov.trans (by exact_mod_cast Metric.coveringNumber_anti hhalf_le)).trans_eq
            hN_half_coe
        exact_mod_cast h1
      have h1_le_pow : 1 ≤ (2 : ℝ) ^ (-s * (k₀ : ℝ)) * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) := by
        have hk_le : (k₀ : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hk
        have hexp_nn : 0 ≤ -s * (k₀ : ℝ) + s * ((k + 1 : ℤ) : ℝ) := by push_cast; nlinarith
        calc (1 : ℝ) ≤ (2 : ℝ) ^ (-s * (k₀ : ℝ) + s * ((k + 1 : ℤ) : ℝ)) :=
              Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hexp_nn
          _ = (2 : ℝ) ^ (-s * (k₀ : ℝ)) * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) :=
              Real.rpow_add zero_lt_two _ _
      calc (A.card : ℝ) ≤ ((N_half : ℝ) * (2 : ℝ) ^ (-s * (k₀ : ℝ))) *
              (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) := by
            have := mul_le_mul_of_nonneg_left h1_le_pow (Nat.cast_nonneg N_half); linarith
        _ ≤ C_cov * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) := by
            gcongr; dsimp [C_cov]; linarith [le_max_right ((C₀ : ℝ) * (4 : ℝ) ^ s)
              ((N_half : ℝ) * (2 : ℝ) ^ (-s * (k₀ : ℝ)))]
  obtain ⟨M, x, _, hM2, hx_max, _, hM_tendsto, _, hx_strict, hx_alt, _⟩ :=
    exists_zigzag_maxPartition hf hp1 hp_inf
  let r_geom : ℝ := (2 : ℝ) ^ (s - p)
  have hr_geom_pos : 0 < r_geom := Real.rpow_pos_of_pos zero_lt_two _
  have hr_geom_lt_one : r_geom < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hsp)
  have hgeom_sum : ∀ N : ℕ, ∑ j ∈ Finset.range N, r_geom ^ j ≤ 1 / (1 - r_geom) := by
    intro N; rw [le_div_iff₀ (sub_pos.mpr hr_geom_lt_one)]
    have hid : (∑ j ∈ Finset.range N, r_geom ^ j) * (1 - r_geom) = 1 - r_geom ^ N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    rw [hid]
    exact sub_le_self 1 (pow_nonneg hr_geom_pos.le N)
  let B_bound : ℝ :=
    2 * (C_cov * (2 : ℝ) ^ (s * ((k₀ : ℝ) + 1) - p * (k₀ : ℝ)) / (1 - r_geom)) + 1
  have hB_bound_nn : 0 ≤ B_bound := by
    dsimp [B_bound]
    have hpow : 0 ≤ (2 : ℝ) ^ (s * ((k₀ : ℝ) + 1) - p * (k₀ : ℝ)) := by positivity
    have hterm : 0 ≤ C_cov * (2 : ℝ) ^ (s * ((k₀ : ℝ) + 1) - p * (k₀ : ℝ)) / (1 - r_geom) :=
      div_nonneg (mul_nonneg hC_cov_pos.le hpow) (sub_pos.mpr hr_geom_lt_one).le
    linarith
  have hM_bounded : ∀ n : ℕ, maxPartitionPVariation (M n) p f ≤ B_bound := by
    intro n; let m := M n; let y := x n; have hm2 : 2 ≤ m := hM2 n
    let d : Fin (m - 1) → ℝ := fun i ↦
      |g (y ⟨i.1, by omega⟩).1 - g (y ⟨i.1 + 1, by omega⟩).1|
    have hd_pos : ∀ i : Fin (m - 1), 0 < d i := by
      intro i; have := i.2; dsimp only [d]; rw [abs_pos, sub_ne_zero]
      rcases eq_or_lt_of_le hm2 with hm_eq2 | hm3
      · intro heq
        have hsum0 : partitionVariationSum m p f y = 0 := by
          rw [partitionVariationSum_def,
            show (Finset.univ : Finset (Fin (m - 1))) = {⟨0, by omega⟩} from by
              ext j; simp [Fin.ext_iff]; omega, Finset.sum_singleton]
          have hi0_val : i.1 = 0 := by omega
          have h0_eq : (⟨i.1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := by ext; exact hi0_val
          have h1_eq : (⟨i.1 + 1, by omega⟩ : Fin m) = ⟨0 + 1, by omega⟩ := by
            ext; dsimp only; omega
          dsimp only [g, y] at heq ⊢
          rw [← h0_eq, ← h1_eq, heq, sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
        linarith [maxPartitionPVariation_pos_of_nontrivial hf hp_pos hm2, (hx_max n).2]
      · rcases lt_or_eq_of_le (show i.1 ≤ m - 2 by omega) with hi_lt | hi_eq
        · rcases hx_alt n ⟨i.1, by omega⟩ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1.ne; exact h1.ne']
        · have hm3' : 3 ≤ m := hm3
          have h1_idx : (⟨m - 3 + 1, by omega⟩ : Fin m) = ⟨i.1, by omega⟩ := by
            ext; dsimp only; omega
          have h2_idx : (⟨m - 3 + 2, by omega⟩ : Fin m) = ⟨i.1 + 1, by omega⟩ := by
            ext; dsimp only; omega
          rcases hx_alt n ⟨m - 3, by omega⟩ with ⟨_, h2⟩ | ⟨_, h2⟩
          · dsimp only [g, y]; rw [h1_idx, h2_idx] at h2; exact h2.ne'
          · dsimp only [g, y]; rw [h1_idx, h2_idx] at h2; exact h2.ne
    have hd_lt_k₀ : ∀ i : Fin (m - 1), d i < (2 : ℝ) ^ (-k₀) := fun i ↦ by
      have hlo : -M_osc ≤ g (y ⟨i.1, by omega⟩).1 - g (y ⟨i.1 + 1, by omega⟩).1 := by
        linarith [hg.nonneg (y ⟨i.1, by omega⟩).2, hg_le_osc _ (y ⟨i.1 + 1, by omega⟩).2]
      have hhi : g (y ⟨i.1, by omega⟩).1 - g (y ⟨i.1 + 1, by omega⟩).1 ≤ M_osc := by
        linarith [hg_le_osc _ (y ⟨i.1, by omega⟩).2, hg.nonneg (y ⟨i.1 + 1, by omega⟩).2]
      exact (abs_le.mpr ⟨hlo, hhi⟩ : d i ≤ M_osc).trans_lt hosc_lt_pow
    have halt_parity : ∀ (t : ℕ) (ht : t < m - 1),
        (g (y ⟨t, by omega⟩).1 < g (y ⟨t + 1, by omega⟩).1) ↔
          (Even t ↔ g (y ⟨0, by omega⟩).1 < g (y ⟨1, by omega⟩).1) := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht; have hih := ih (by omega); simp only [Nat.even_add_one]
        rcases hx_alt n ⟨t, by omega⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : g (y ⟨t, by omega⟩).1 < g (y ⟨t + 1, by omega⟩).1 := h1
          have h2' : ¬ (g (y ⟨t + 1, by omega⟩).1 < g (y ⟨t + 1 + 1, by omega⟩).1) :=
            not_lt.mpr h2.le
          exact iff_of_false h2' (by have := hih.mp h1'; tauto)
        · have h1' : ¬ (g (y ⟨t, by omega⟩).1 < g (y ⟨t + 1, by omega⟩).1) := not_lt.mpr h1.le
          have h2' : g (y ⟨t + 1, by omega⟩).1 < g (y ⟨t + 1 + 1, by omega⟩).1 := h2
          exact iff_of_true h2' (not_iff.mp (mt hih.mpr h1'))
    have hparity_bound : ∀ (J : Finset (Fin (m - 1))),
        (∀ i ∈ J, ∀ j ∈ J, Even i.1 ↔ Even j.1) →
        ∑ i ∈ J, d i ^ p ≤
          C_cov * (2 : ℝ) ^ (s * ((k₀ : ℝ) + 1) - p * (k₀ : ℝ)) / (1 - r_geom) := by
      intro J hJ_par
      rcases J.eq_empty_or_nonempty with rfl | hJne
      · simp only [Finset.sum_empty]
        exact div_nonneg (mul_nonneg hC_cov_pos.le (Real.rpow_nonneg zero_le_two _))
          (sub_pos.mpr hr_geom_lt_one).le
      · let d_min := J.inf' hJne d
        have hd_min_pos : 0 < d_min := (Finset.lt_inf'_iff hJne).mpr fun i _ ↦ hd_pos i
        obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt (-Real.log d_min / Real.log 2)
        let K : ℤ := max k₀ (K_nat : ℤ)
        have hk₀K : k₀ ≤ K := le_max_left _ _
        have hpowK_lt : ∀ i ∈ J, (2 : ℝ) ^ (-K) < d i := by
          intro i hi
          have h1 : -Real.log d_min < (K_nat : ℝ) * Real.log 2 :=
            (div_lt_iff₀ (Real.log_pos one_lt_two)).mp hK_nat
          have hexp := Real.exp_lt_exp.mpr
            (by linarith : -(K_nat : ℝ) * Real.log 2 < Real.log d_min)
          rw [Real.exp_log hd_min_pos, mul_comm, ← Real.rpow_def_of_pos zero_lt_two] at hexp
          have hpow_le : (2 : ℝ) ^ (-K) ≤ (2 : ℝ) ^ (-(K_nat : ℝ)) := by
            rw [← Real.rpow_intCast (2 : ℝ) (-K)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hle : -(K : ℤ) ≤ -(K_nat : ℤ) := neg_le_neg (le_max_right k₀ (K_nat : ℤ))
            have hleR : ((-K : ℤ) : ℝ) ≤ (-(K_nat : ℤ) : ℝ) := by exact_mod_cast hle
            simpa using hleR
          exact hpow_le.trans_lt (hexp.trans_le (Finset.inf'_le d hi))
        let Δ : ℤ → Finset (Fin (m - 1)) := fun k ↦
          J.filter fun i ↦ (2 : ℝ) ^ (-(k + 1)) < d i ∧ d i ≤ (2 : ℝ) ^ (-k)
        have hΔ_disj : ∀ k₁ k₂ : ℤ, k₁ ≠ k₂ → Disjoint (Δ k₁) (Δ k₂) := by
          intro k₁ k₂ hne; refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne ?_
          have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
          have hlt₁ := (zpow_lt_zpow_iff_right₀ one_lt_two).mp (h1.1.trans_le h2.2)
          have hlt₂ := (zpow_lt_zpow_iff_right₀ one_lt_two).mp (h2.1.trans_le h1.2)
          omega
        have hJ_sub : J ⊆ (Finset.Icc k₀ K).biUnion Δ := by
          intro i hi
          let S_i := (Finset.Icc k₀ K).filter fun k ↦ (2 : ℝ) ^ (-(k + 1)) < d i
          have hS_ne : S_i.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.right_mem_Icc.mpr hk₀K,
            (zpow_lt_zpow_iff_right₀ one_lt_two).mpr (by omega) |>.trans (hpowK_lt i hi)⟩⟩
          let k := S_i.min' hS_ne
          have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S_i hS_ne)
          refine Finset.mem_biUnion.mpr ⟨k, hk_mem.1, Finset.mem_filter.mpr ⟨hi, hk_mem.2, ?_⟩⟩
          rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk_mem.1).1 with hk_eq | hk_gt
          · have hk_eq' : k = k₀ := hk_eq.symm; rw [hk_eq']; exact (hd_lt_k₀ i).le
          · by_contra hgt; rw [not_le] at hgt
            have hkm1_mem : k - 1 ∈ S_i := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hk_mem.1).2; omega⟩,
                by convert hgt using 2; ring⟩
            have hle_km1 : S_i.min' hS_ne ≤ k - 1 := Finset.min'_le S_i (k - 1) hkm1_mem
            change k ≤ k - 1 at hle_km1; omega
        have hΔ_card : ∀ k ∈ Finset.Icc k₀ K,
            ((Δ k).card : ℝ) ≤ C_cov * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) := by
          intro k hk; classical
          have hk_ge : k₀ ≤ k := (Finset.mem_Icc.mp hk).1
          obtain ⟨i₀, hi₀J⟩ := hJne
          let up0 := g (y ⟨i₀.1, by omega⟩).1 < g (y ⟨i₀.1 + 1, by omega⟩).1
          let φ : Fin (m - 1) → T := fun i ↦
            if up0 then circleTreeProj f (y ⟨i.1 + 1, by omega⟩)
            else circleTreeProj f (y ⟨i.1, by omega⟩)
          have hdist_φ : ∀ i ∈ Δ k, ∀ j ∈ Δ k, i ≠ j →
              (2 : ℝ) ^ (-(k + 1)) < dist (φ i) (φ j) := by
            intro i hi j hj hij_ne
            wlog hij_lt : i.1 < j.1 generalizing i j
            · rw [dist_comm]
              exact this j hj i hi hij_ne.symm (by have := Fin.val_ne_of_ne hij_ne; omega)
            have hi_mem := Finset.mem_filter.mp hi; have hj_mem := Finset.mem_filter.mp hj
            have hij_gap : i.1 + 1 < j.1 := by
              have hev_iff : Even i.1 ↔ Even j.1 := hJ_par i hi_mem.1 j hj_mem.1
              have hval_ne : i.1 + 1 ≠ j.1 := fun heq ↦ by
                rw [← heq, Nat.even_add_one] at hev_iff; tauto
              omega
            by_cases hdir : up0
            · have hφi : φ i = circleTreeProj f (y ⟨i.1 + 1, by omega⟩) :=
                ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdir))
              have hφj : φ j = circleTreeProj f (y ⟨j.1 + 1, by omega⟩) :=
                ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdir))
              have hj_up : g (y ⟨j.1, by omega⟩).1 < g (y ⟨j.1 + 1, by omega⟩).1 :=
                (halt_parity j.1 j.2).mpr
                  ((hJ_par i₀ hi₀J j hj_mem.1).symm.trans ((halt_parity i₀.1 i₀.2).mp hdir))
              let b := (y ⟨i.1 + 1, by omega⟩).1; let c := (y ⟨j.1, by omega⟩).1
              let e := (y ⟨j.1 + 1, by omega⟩).1
              have hbc : b < c := hx_strict n
                (show (⟨i.1 + 1, by omega⟩ : Fin m) < ⟨j.1, by omega⟩ by simp; omega)
              have hce : c < e := hx_strict n
                (show (⟨j.1, by omega⟩ : Fin m) < ⟨j.1 + 1, by omega⟩ by simp)
              have hbe : b < e := hbc.trans hce
              have hinf_gc : Metric.contourInf g b e ≤ g c :=
                Metric.contourInf_le_of_mem_Icc hg.continuousOn (y ⟨i.1 + 1, by omega⟩).2
                  (y ⟨j.1 + 1, by omega⟩).2
                  (by rw [min_eq_left hbe.le, max_eq_right hbe.le]; exact ⟨hbc.le, hce.le⟩)
              have hinf_gb : Metric.contourInf g b e ≤ g b :=
                Metric.contourInf_le_left hg.continuousOn (y ⟨i.1 + 1, by omega⟩).2
                  (y ⟨j.1 + 1, by omega⟩).2
              have hdist_eq : dist (φ i) (φ j) = g b + g e - 2 * Metric.contourInf g b e := by
                rw [hφi, hφj]; dsimp only [b, e]; rw [dist_circleTreeProj, Metric.contourDist_def]
              have hdj_eq : d j = g e - g c := by
                dsimp only [d, c, e]; rw [abs_of_neg (sub_neg.mpr hj_up), neg_sub]
              exact hj_mem.2.1.trans_le (by linarith)
            · have hφi : φ i = circleTreeProj f (y ⟨i.1, by omega⟩) :=
                ite_eq_right_iff.mpr (fun h ↦ False.elim (hdir h))
              have hφj : φ j = circleTreeProj f (y ⟨j.1, by omega⟩) :=
                ite_eq_right_iff.mpr (fun h ↦ False.elim (hdir h))
              have hi_not_up : ¬ (g (y ⟨i.1, by omega⟩).1 < g (y ⟨i.1 + 1, by omega⟩).1) :=
                fun hi_up ↦ hdir ((halt_parity i₀.1 i₀.2).mpr
                  ((hJ_par i hi_mem.1 i₀ hi₀J).symm.trans ((halt_parity i.1 i.2).mp hi_up)))
              have hi_down : g (y ⟨i.1 + 1, by omega⟩).1 < g (y ⟨i.1, by omega⟩).1 :=
                lt_of_le_of_ne (not_lt.mp hi_not_up) fun heq ↦
                  (hd_pos i).ne' (by dsimp [d]; rw [heq, sub_self, abs_zero])
              let a := (y ⟨i.1, by omega⟩).1; let b := (y ⟨i.1 + 1, by omega⟩).1
              let c := (y ⟨j.1, by omega⟩).1
              have hab : a < b := hx_strict n
                (show (⟨i.1, by omega⟩ : Fin m) < ⟨i.1 + 1, by omega⟩ by simp)
              have hbc : b < c := hx_strict n
                (show (⟨i.1 + 1, by omega⟩ : Fin m) < ⟨j.1, by omega⟩ by simp; omega)
              have hac : a < c := hab.trans hbc
              have hinf_gb : Metric.contourInf g a c ≤ g b :=
                Metric.contourInf_le_of_mem_Icc hg.continuousOn (y ⟨i.1, by omega⟩).2
                  (y ⟨j.1, by omega⟩).2
                  (by rw [min_eq_left hac.le, max_eq_right hac.le]; exact ⟨hab.le, hbc.le⟩)
              have hinf_gc : Metric.contourInf g a c ≤ g c :=
                Metric.contourInf_le_right hg.continuousOn (y ⟨i.1, by omega⟩).2
                  (y ⟨j.1, by omega⟩).2
              have hdist_eq : dist (φ i) (φ j) = g a + g c - 2 * Metric.contourInf g a c := by
                rw [hφi, hφj]; dsimp only [a, c]; rw [dist_circleTreeProj, Metric.contourDist_def]
              have hdi_eq : d i = g a - g b := by
                dsimp only [d, a, b]; rw [abs_of_pos (sub_pos.mpr hi_down)]
              exact hi_mem.2.1.trans_le (by linarith)
          have hinj_φ : Set.InjOn φ (Δ k : Set (Fin (m - 1))) := fun i hi j hj heq ↦ by
            by_contra hne; have hlt := hdist_φ i hi j hj hne
            rw [heq, dist_self] at hlt; exact hlt.not_ge (zpow_pos zero_lt_two _).le
          have hsep_φ : IsStrictSeparated ((2 : ℝ) ^ (-(k + 1)))
              (((Δ k).image φ : Finset T) : Set T) := by
            rw [Finset.coe_image]; rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne_φ
            exact hdist_φ i hi j hj fun h ↦ hne_φ (by rw [h])
          rw [← Finset.card_image_of_injOn hinj_φ]
          exact hsep_bound k hk_ge ((Δ k).image φ) hsep_φ
        let N_range : ℕ := (K - k₀).toNat + 1
        have hsum_Icc : ∑ k ∈ Finset.Icc k₀ K,
            (C_cov * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ))) * ((2 : ℝ) ^ (-k)) ^ p =
            (C_cov * (2 : ℝ) ^ (s * ((k₀ : ℝ) + 1) - p * (k₀ : ℝ))) *
              ∑ j ∈ Finset.range N_range, r_geom ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun (k : ℤ) _ ↦ (k - k₀).toNat) ?_ ?_ ?_ ?_
          · intro k hk; have := Finset.mem_Icc.mp hk; rw [Finset.mem_range]; dsimp [N_range]; omega
          · intro k₁ hk₁ k₂ hk₂ heq
            have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨k₀ + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by dsimp [N_range] at hj; omega⟩,
              by simp⟩
          · intro k hk; have hk_ge := (Finset.mem_Icc.mp hk).1
            have hk_eq : (k : ℝ) = (k₀ : ℝ) + ((k - k₀).toNat : ℝ) := by
              have h1 : k = k₀ + (((k - k₀).toNat : ℕ) : ℤ) := by omega
              exact_mod_cast h1
            have hpow_negk : ((2 : ℝ) ^ (-k)) ^ p = (2 : ℝ) ^ (-p * (k : ℝ)) := by
              rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
            calc (C_cov * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ))) * ((2 : ℝ) ^ (-k)) ^ p
                = C_cov * ((2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ)) * (2 : ℝ) ^ (-p * (k : ℝ))) := by
                  rw [hpow_negk, mul_assoc]
              _ = C_cov * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ) + -p * (k : ℝ)) := by
                  rw [← Real.rpow_add zero_lt_two]
              _ = C_cov * (2 : ℝ) ^ ((s * ((k₀ : ℝ) + 1) - p * (k₀ : ℝ)) +
                    (s - p) * ((k - k₀).toNat : ℝ)) := by
                  congr 2; push_cast; rw [hk_eq]; ring
              _ = (C_cov * (2 : ℝ) ^ (s * ((k₀ : ℝ) + 1) - p * (k₀ : ℝ))) *
                    r_geom ^ (k - k₀).toNat := by
                  rw [Real.rpow_add zero_lt_two, ← mul_assoc]
                  congr 1; dsimp only [r_geom]
                  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        calc ∑ i ∈ J, d i ^ p
            ≤ ∑ i ∈ (Finset.Icc k₀ K).biUnion Δ, d i ^ p :=
              Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦
                Real.rpow_nonneg (abs_nonneg _) p
          _ = ∑ k ∈ Finset.Icc k₀ K, ∑ i ∈ Δ k, d i ^ p :=
              Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ hΔ_disj k₁ k₂ hne
          _ ≤ ∑ k ∈ Finset.Icc k₀ K, ((Δ k).card : ℝ) * ((2 : ℝ) ^ (-k)) ^ p :=
              Finset.sum_le_sum fun k _ ↦
                (Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (abs_nonneg _)
                  (Finset.mem_filter.mp hi).2.2 hp_pos.le).trans_eq (by simp)
          _ ≤ ∑ k ∈ Finset.Icc k₀ K,
                (C_cov * (2 : ℝ) ^ (s * ((k + 1 : ℤ) : ℝ))) * ((2 : ℝ) ^ (-k)) ^ p :=
              Finset.sum_le_sum fun k hk ↦
                mul_le_mul_of_nonneg_right (hΔ_card k hk)
                  (Real.rpow_nonneg (zpow_nonneg zero_le_two _) p)
          _ = (C_cov * (2 : ℝ) ^ (s * ((k₀ : ℝ) + 1) - p * (k₀ : ℝ))) *
                ∑ j ∈ Finset.range N_range, r_geom ^ j := hsum_Icc
          _ ≤ (C_cov * (2 : ℝ) ^ (s * ((k₀ : ℝ) + 1) - p * (k₀ : ℝ))) * (1 / (1 - r_geom)) :=
              mul_le_mul_of_nonneg_left (hgeom_sum N_range)
                (mul_nonneg hC_cov_pos.le (Real.rpow_nonneg zero_le_two _))
          _ = C_cov * (2 : ℝ) ^ (s * ((k₀ : ℝ) + 1) - p * (k₀ : ℝ)) / (1 - r_geom) := by ring
    let J_even := Finset.univ.filter fun i : Fin (m - 1) ↦ Even i.1
    let J_odd := Finset.univ.filter fun i : Fin (m - 1) ↦ ¬ Even i.1
    have hsplit_par : (∑ i ∈ J_even, d i ^ p) + (∑ i ∈ J_odd, d i ^ p) =
        maxPartitionPVariation m p f := by
      rw [← (hx_max n).2, partitionVariationSum_def]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ _ _
    have heven_le := hparity_bound J_even fun i hi j hj ↦ by
      have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2; tauto
    have hodd_le := hparity_bound J_odd fun i hi j hj ↦ by
      have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2; tauto
    dsimp [B_bound]; linarith
  rw [hp_inf] at hM_tendsto
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    ((ENNReal.tendsto_nhds_top_iff_nnreal.mp hM_tendsto) (Real.toNNReal B_bound))
  have hlt_enn := hn₀ n₀ le_rfl
  have hcoe_eq : (Real.toNNReal B_bound : ℝ≥0∞) = ENNReal.ofReal B_bound :=
    ENNReal.ofReal_coe_nnreal.symm.trans (by congr 1; exact Real.coe_toNNReal B_bound hB_bound_nn)
  rw [hcoe_eq] at hlt_enn
  linarith [hM_bounded n₀, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hB_bound_nn).mp hlt_enn]

/-- **Theorem 3.1**: for every non-constant continuous circle map
$f \in C(\mathbb{S}^1)$,
$\overline{\dim}_{\mathrm{B}} \mathcal{T}(f) = \max(1, I(f))$. -/
theorem picard_upperBoxDim_eq_max_one_variationIndex {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    Metric.upperBoxDim (univ : Set (CircleTree f)) = max 1 (variationIndex f) :=
  le_antisymm (picard_upperBoxDim_le_max_one_variationIndex hf)
    (max_le (one_le_upperBoxDim_circleTree_univ hf) (picard_variationIndex_le_upperBoxDim hf))

/-- **Theorem 3.1**: for every non-constant continuous circle map
$f \in C(\mathbb{S}^1)$ with infinite $1$-variation ($V^1(f) = \infty$),
$\overline{\dim}_{\mathrm{B}} \mathcal{T}(f) = I(f)$. -/
theorem picard_upperBoxDim_eq_variationIndex {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) (h1 : circlePVariation 1 f = ⊤) :
    Metric.upperBoxDim (univ : Set (CircleTree f)) = variationIndex f :=
  le_antisymm (picard_upperBoxDim_le_variationIndex hf h1)
    (picard_variationIndex_le_upperBoxDim hf)

end Papers.arxiv_2401_08479
