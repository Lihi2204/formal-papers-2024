module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "The Dyn–Farkhi conjecture and
   the convex hull of a sumset in two dimensions", arXiv:2407.07033,
   https://arxiv.org/abs/2407.07033, DOI: https://doi.org/10.1090/proc/17313. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2407_07033.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# One-Dimensional Bounds and Fradelizi–Meyer Counterexample in $\mathbb{R}^3$

This module establishes the one-dimensional geometric lemmas, Meyer's optimal $m$-set bound in
$\mathbb{R}$, and the 3-dimensional $q$-subadditivity threshold from Mark Meyer's paper
*"The Dyn–Farkhi conjecture and the convex hull of a sumset in two dimensions"*
(`arXiv:2407.07033`):

- `exists_segment_mem_convexHull_of_affineDim_eq_one`: any point in the convex hull of a compact
  1-dimensional set $A$ lies on a segment between two points of $A$ of length at most $2 d(A)$.
- **Lemma 3.5** (`one_set_one_dimensional`): if $\dim(A) = 1$
  and $A, B$ are compact in a real inner product space, then $d^2(A + B) \le d^2(A) + d^2(B)$.
- **Meyer's 1D $m$-set bound** (`hullHausdorffDist_le_half_diam_real`,
  `hullHausdorffDist_add_le_max_real`, `hullHausdorffDist_sum_le_real`, and exact tightness
  `exists_eq_hullHausdorffDist_sum_real`, `main.tex:97–100`): for compact nonempty
  $A_1, \dots, A_m \subseteq \mathbb{R}$,
  $d(\sum_{i=1}^m A_i) \le \max_{1 \le j \le m} (d(A_j) - \sum_{i=j+1}^m d(A_i))$,
  and the bound is achieved for antitone nonnegative values $d_1 \ge \dots \ge d_m \ge 0$.
- **Theorem 1.3** (`fradelizi_rpow_subadditive_iff`, `main.tex:81–87`): for $q \ge 0$,
  $d^q(A + B) \le d^q(A) + d^q(B)$ holds for all compact $A, B \subseteq \mathbb{R}^3$ iff
  $q \le 1$.

## Source correspondence

- Section 1 (`main.tex:81–87`): `fradelizi_rpow_subadditive_iff` (Theorem 1.3, Fradelizi et al.).
- Section 1 (`main.tex:97–100`): `hullHausdorffDist_le_half_diam_real`,
  `hullHausdorffDist_add_le_max_real`, `hullHausdorffDist_sum_le_real`,
  `exists_eq_hullHausdorffDist_sum_real`.
- Section 3 (`main.tex:347–391`): `exists_segment_mem_convexHull_of_affineDim_eq_one`,
  `one_set_one_dimensional` (`\label{one_set_one_dimensional}`, Lemma 3.5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_07033

open Metric Set
open scoped Pointwise RealInnerProductSpace

/-! ### 1D Gap-Segment Lemma and One-Dimensional Sumset Bound -/

/-- Any point in the convex hull of a compact set `A` of affine dimension `1` lies on a segment
between two points `p₁, p₂ ∈ A` with `dist p₁ p₂ ≤ 2 * hullHausdorffDist A`. -/
theorem exists_segment_mem_convexHull_of_affineDim_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} (hA : IsCompact A) (hdim : Convex.affineDim A = 1) {a : E}
    (ha : a ∈ convexHull ℝ A) :
    ∃ p₁ ∈ A, ∃ p₂ ∈ A, a ∈ segment ℝ p₁ p₂ ∧ dist p₁ p₂ ≤ 2 * hullHausdorffDist A := by
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at ha
    exact ha
  have ⟨p₀, hp₀⟩ := hAne
  rw [Convex.affineDim_def, finrank_eq_one_iff'] at hdim
  obtain ⟨v, hv0, hv_span⟩ := hdim
  have hvE : (v : E) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hnv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr hvE
  let u : E := ‖(v : E)‖⁻¹ • (v : E)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnv_pos.ne']
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p₀ (p₀ + u)
  have hL_apply : ∀ t : ℝ, L t = p₀ + t • u := fun t ↦ by
    simp [L, AffineMap.lineMap_apply_module', add_comm]
  have hL_iso : Isometry L := Isometry.of_dist_eq fun s t ↦ by
    rw [hL_apply s, hL_apply t, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      hu, mul_one, Real.norm_eq_abs, Real.dist_eq]
  let S : Set ℝ := L ⁻¹' A
  have hL_img : L '' S = A := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hx
      have hx_span : x -ᵥ p₀ ∈ vectorSpan ℝ A := vsub_mem_vectorSpan ℝ hx hp₀
      obtain ⟨c, hc⟩ := hv_span ⟨x -ᵥ p₀, hx_span⟩
      have hcE : c • (v : E) = x - p₀ := congr_arg Subtype.val hc
      refine ⟨c * ‖(v : E)‖, ?_, ?_⟩
      · change L (c * ‖(v : E)‖) ∈ A
        rw [hL_apply, mul_smul, show ‖(v : E)‖ • u = (v : E) by
          simp [u, smul_smul, mul_inv_cancel₀ hnv_pos.ne'], hcE, add_sub_cancel]
        exact hx
      · rw [hL_apply, mul_smul, show ‖(v : E)‖ • u = (v : E) by
          simp [u, smul_smul, mul_inv_cancel₀ hnv_pos.ne'], hcE, add_sub_cancel]
  have hSne : S.Nonempty := ⟨0, by change L 0 ∈ A; simpa [hL_apply] using hp₀⟩
  have hS_comp : IsCompact S := by
    obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall p₀
    have hS_sub : S ⊆ Icc (-R) R := by
      intro t ht
      have hdist : |t| ≤ R := by
        have htA : L t ∈ A := ht
        have hmem := hR htA
        rw [Metric.mem_closedBall, show p₀ = L 0 by simp [hL_apply], hL_iso.dist_eq,
          Real.dist_eq, sub_zero] at hmem
        exact hmem
      exact abs_le.mp hdist
    have hS_closed : IsClosed S := hA.isClosed.preimage hL_iso.continuous
    exact isCompact_Icc.of_isClosed_subset hS_closed hS_sub
  have ha_img : a ∈ L '' convexHull ℝ S := by
    rw [L.image_convexHull S, hL_img]
    exact ha
  obtain ⟨t, ht_hull, rfl⟩ := ha_img
  have hS_icc : convexHull ℝ S ⊆ Icc (sInf S) (sSup S) :=
    convexHull_min (fun s hs ↦ ⟨csInf_le hS_comp.bddBelow hs, le_csSup hS_comp.bddAbove hs⟩)
      (convex_Icc _ _)
  have ht_icc := hS_icc ht_hull
  let S₁ : Set ℝ := S ∩ Iic t
  let S₂ : Set ℝ := S ∩ Ici t
  have hS₁_comp : IsCompact S₁ := hS_comp.inter_right isClosed_Iic
  have hS₂_comp : IsCompact S₂ := hS_comp.inter_right isClosed_Ici
  have hS₁_ne : S₁.Nonempty := ⟨sInf S, hS_comp.sInf_mem hSne, ht_icc.1⟩
  have hS₂_ne : S₂.Nonempty := ⟨sSup S, hS_comp.sSup_mem hSne, ht_icc.2⟩
  let t₁ : ℝ := sSup S₁
  let t₂ : ℝ := sInf S₂
  have ht₁_mem : t₁ ∈ S₁ := hS₁_comp.sSup_mem hS₁_ne
  have ht₂_mem : t₂ ∈ S₂ := hS₂_comp.sInf_mem hS₂_ne
  have ht₁_le_t : t₁ ≤ t := ht₁_mem.2
  have ht_le_t₂ : t ≤ t₂ := ht₂_mem.2
  have ht₁_le_t₂ : t₁ ≤ t₂ := ht₁_le_t.trans ht_le_t₂
  refine ⟨L t₁, ht₁_mem.1, L t₂, ht₂_mem.1, ?_, ?_⟩
  · have ht_seg : t ∈ segment ℝ t₁ t₂ := by
      rw [segment_eq_Icc ht₁_le_t₂]
      exact ⟨ht₁_le_t, ht_le_t₂⟩
    rw [segment_eq_image_lineMap] at ht_seg ⊢
    rcases ht_seg with ⟨s, hs, hst⟩
    refine ⟨s, hs, ?_⟩
    rw [← hst]
    simp [hL_apply, AffineMap.lineMap_apply_module']
    module
  · let m : ℝ := (t₁ + t₂) / 2
    have hm_seg : m ∈ segment ℝ t₁ t₂ := by
      rw [segment_eq_Icc ht₁_le_t₂]
      exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_hull : L m ∈ convexHull ℝ A := by
      rw [← hL_img, ← L.image_convexHull S]
      exact ⟨m, (convex_convexHull ℝ S).segment_subset
        (subset_convexHull ℝ S ht₁_mem.1) (subset_convexHull ℝ S ht₂_mem.1) hm_seg, rfl⟩
    have hm_inf : Metric.infDist (L m) A ≤ hullHausdorffDist A :=
      infDist_le_hullHausdorffDist hA.isBounded hm_hull
    have hgap : (t₂ - t₁) / 2 ≤ Metric.infDist (L m) A := by
      refine (Metric.le_infDist hAne).mpr fun y hy ↦ ?_
      have hy_img : y ∈ L '' S := hL_img ▸ hy
      obtain ⟨s, hs, rfl⟩ := hy_img
      rw [hL_iso.dist_eq, Real.dist_eq]
      have hdisj : s ≤ t₁ ∨ t₂ ≤ s := by
        rcases le_total s t with hst | hts
        · left
          exact le_csSup hS₁_comp.bddAbove ⟨hs, hst⟩
        · right
          exact csInf_le hS₂_comp.bddBelow ⟨hs, hts⟩
      rcases hdisj with hs1 | hs2
      · have : m - s = (t₁ - s) + (t₂ - t₁) / 2 := by dsimp [m]; ring
        exact (le_abs_self _).trans' (by linarith)
      · have : s - m = (s - t₂) + (t₂ - t₁) / 2 := by dsimp [m]; ring
        exact (neg_le_abs _).trans' (by linarith)
    rw [hL_iso.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht₁_le_t₂), neg_sub]
    linarith

/-- For compact sets $A, B \subseteq E$ in a real inner product space with $\dim(A) = 1$,
$d^2(A + B) \le d^2(A) + d^2(B)$. -/
theorem one_set_one_dimensional {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) (hdimA : Convex.affineDim A = 1) :
    hullHausdorffDist (A + B) ^ 2 ≤ hullHausdorffDist A ^ 2 + hullHausdorffDist B ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [sq_nonneg]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp [sq_nonneg]
  have hle_sqrt : hullHausdorffDist (A + B) ≤
      Real.sqrt (hullHausdorffDist A ^ 2 + hullHausdorffDist B ^ 2) := by
    rw [hullHausdorffDist_le_iff (hA.isBounded.add hB.isBounded) (hAne.add hBne)]
    intro z hz
    refine Real.le_sqrt_of_sq_le ?_
    rw [convexHull_add] at hz
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, ha_seg, hdistA⟩ :=
      exists_segment_mem_convexHull_of_affineDim_eq_one hA hdimA ha
    rw [segment_eq_image_lineMap] at ha_seg
    rcases ha_seg with ⟨t, ht, rfl⟩
    let x : E := p₂ - p₁
    have ha_eq : AffineMap.lineMap p₁ p₂ t = p₁ + t • x := by
      simp [x, AffineMap.lineMap_apply_module', add_comm]
    rw [ha_eq]
    have hx_norm : ‖x‖ ≤ 2 * hullHausdorffDist A := by
      simpa [x, dist_eq_norm, norm_sub_rev] using hdistA
    have hcont : ContinuousOn (fun y : E ↦ dist b y) B :=
      (continuous_const.dist continuous_id).continuousOn
    obtain ⟨γ, hγ, hγ_min⟩ := hB.exists_isMinOn hBne hcont
    have hγ_le : dist b γ ≤ Metric.infDist b B := by
      rw [Metric.infDist_eq_iInf]
      have : Nonempty B := hBne.coe_sort
      exact le_ciInf fun y ↦ hγ_min y.2
    have hγ_dist : dist b γ ≤ hullHausdorffDist B :=
      hγ_le.trans (infDist_le_hullHausdorffDist hB.isBounded hb)
    let v : E := γ - b
    have hv_norm : ‖v‖ ≤ hullHausdorffDist B := by
      simpa [v, dist_eq_norm, norm_sub_rev] using hγ_dist
    have hv_sq : ‖v‖ ^ 2 ≤ hullHausdorffDist B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
    have hx_sq : (t - t ^ 2) * ‖x‖ ^ 2 ≤ hullHausdorffDist A ^ 2 := by
      have ht_quad : t - t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
      have hx4 : ‖x‖ ^ 2 ≤ 4 * hullHausdorffDist A ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
        linarith
      calc (t - t ^ 2) * ‖x‖ ^ 2
          ≤ (1 / 4) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right ht_quad (sq_nonneg _)
        _ ≤ (1 / 4) * (4 * hullHausdorffDist A ^ 2) := by linarith
        _ = hullHausdorffDist A ^ 2 := by ring
    by_cases hcase : (2 * t - 1) * ‖x‖ ^ 2 ≤ 2 * inner ℝ v x
    · have hmem : p₁ + γ ∈ A + B := Set.add_mem_add hp₁ hγ
      have hinf_le : Metric.infDist (p₁ + t • x + b) (A + B) ^ 2 ≤
          dist (p₁ + t • x + b) (p₁ + γ) ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hmem) 2
      have hdiff : dist (p₁ + t • x + b) (p₁ + γ) ^ 2 = ‖v - t • x‖ ^ 2 := by
        rw [dist_eq_norm, norm_sub_rev]
        congr 1
        simp only [v]
        abel_nf
      have hmul : t * ((2 * t - 1) * ‖x‖ ^ 2) ≤ t * (2 * inner ℝ v x) :=
        mul_le_mul_of_nonneg_left hcase ht.1
      have hexp : ‖v - t • x‖ ^ 2 =
          ‖v‖ ^ 2 - t * (2 * inner ℝ v x) + t ^ 2 * ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1]
        ring
      linarith
    · push Not at hcase
      have hmem : p₂ + γ ∈ A + B := Set.add_mem_add hp₂ hγ
      have hinf_le : Metric.infDist (p₁ + t • x + b) (A + B) ^ 2 ≤
          dist (p₁ + t • x + b) (p₂ + γ) ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hmem) 2
      have hdiff : dist (p₁ + t • x + b) (p₂ + γ) ^ 2 = ‖v + (1 - t) • x‖ ^ 2 := by
        rw [dist_eq_norm, norm_sub_rev]
        congr 1
        simp only [v, x, sub_smul, one_smul]
        abel_nf
      have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hmul : (1 - t) * (2 * inner ℝ v x) ≤ (1 - t) * ((2 * t - 1) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcase.le h1mt
      have hexp : ‖v + (1 - t) • x‖ ^ 2 =
          ‖v‖ ^ 2 + (1 - t) * (2 * inner ℝ v x) + (1 - t) ^ 2 * ‖x‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg h1mt]
        ring
      have halg : (1 - t) * ((2 * t - 1) * ‖x‖ ^ 2) + (1 - t) ^ 2 * ‖x‖ ^ 2 =
          (t - t ^ 2) * ‖x‖ ^ 2 := by ring
      linarith
  have hsq := pow_le_pow_left₀ hullHausdorffDist_nonneg hle_sqrt 2
  rwa [Real.sq_sqrt (by positivity)] at hsq

/-! ### Meyer's 1D $m$-Set Optimal Bound -/

private lemma convexHull_eq_Icc_real {S : Set ℝ} (hS : IsCompact S) (hSne : S.Nonempty) :
    convexHull ℝ S = Icc (sInf S) (sSup S) := by
  refine Subset.antisymm ?_ ?_
  · exact convexHull_min (fun x hx ↦ ⟨csInf_le hS.bddBelow hx, le_csSup hS.bddAbove hx⟩)
      (convex_Icc _ _)
  · rw [← segment_eq_Icc (csInf_le hS.bddBelow (hS.sSup_mem hSne))]
    exact (convex_convexHull ℝ S).segment_subset
      (subset_convexHull ℝ S (hS.sInf_mem hSne))
      (subset_convexHull ℝ S (hS.sSup_mem hSne))

private lemma half_sub_le_hullHausdorffDist_of_gap_real {S : Set ℝ} (hS : Bornology.IsBounded S)
    (hSne : S.Nonempty) {p q : ℝ} (hp : p ∈ convexHull ℝ S) (hq : q ∈ convexHull ℝ S)
    (hpq : p ≤ q) (hgap : ∀ y ∈ S, ¬ (p < y ∧ y < q)) :
    (q - p) / 2 ≤ hullHausdorffDist S := by
  let m : ℝ := (p + q) / 2
  have hm_seg : m ∈ segment ℝ p q := by
    rw [segment_eq_Icc hpq]
    exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_hull : m ∈ convexHull ℝ S := (convex_convexHull ℝ S).segment_subset hp hq hm_seg
  have hinf : Metric.infDist m S ≤ hullHausdorffDist S :=
    infDist_le_hullHausdorffDist hS hm_hull
  have hle : (q - p) / 2 ≤ Metric.infDist m S := by
    refine (Metric.le_infDist hSne).mpr fun y hy ↦ ?_
    rw [Real.dist_eq]
    have hdisj : y ≤ p ∨ q ≤ y := by
      by_contra h
      push Not at h
      exact hgap y hy h
    rcases hdisj with hyp | hqy
    · have : m - y = (p - y) + (q - p) / 2 := by dsimp [m]; ring
      exact (le_abs_self _).trans' (by linarith)
    · have : y - m = (y - q) + (q - p) / 2 := by dsimp [m]; ring
      exact (neg_le_abs _).trans' (by linarith)
  exact hle.trans hinf

private lemma sSup_add_real {A B : Set ℝ} (hA : BddAbove A) (hAne : A.Nonempty)
    (hB : BddAbove B) (hBne : B.Nonempty) :
    sSup (A + B) = sSup A + sSup B := by
  have hbdd : BddAbove (A + B) := by
    refine ⟨sSup A + sSup B, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact add_le_add (le_csSup hA ha) (le_csSup hB hb)
  refine le_antisymm ?_ ?_
  · refine csSup_le (hAne.add hBne) ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact add_le_add (le_csSup hA ha) (le_csSup hB hb)
  · have hA_le : ∀ a ∈ A, a ≤ sSup (A + B) - sSup B := by
      intro a ha
      have hB_le : ∀ b ∈ B, b ≤ sSup (A + B) - a := fun b hb ↦ by
        have h := le_csSup hbdd (Set.add_mem_add ha hb)
        linarith
      have hsB := csSup_le hBne hB_le
      linarith
    have hsA := csSup_le hAne hA_le
    linarith

private lemma sInf_add_real {A B : Set ℝ} (hA : BddBelow A) (hAne : A.Nonempty)
    (hB : BddBelow B) (hBne : B.Nonempty) :
    sInf (A + B) = sInf A + sInf B := by
  have hbdd : BddBelow (A + B) := by
    refine ⟨sInf A + sInf B, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact add_le_add (csInf_le hA ha) (csInf_le hB hb)
  refine le_antisymm ?_ ?_
  · have hA_le : ∀ a ∈ A, sInf (A + B) - sInf B ≤ a := by
      intro a ha
      have hB_le : ∀ b ∈ B, sInf (A + B) - a ≤ b := fun b hb ↦ by
        have h := csInf_le hbdd (Set.add_mem_add ha hb)
        linarith
      have hsB := le_csInf hBne hB_le
      linarith
    have hsA := le_csInf hAne hA_le
    linarith
  · refine le_csInf (hAne.add hBne) ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact add_le_add (csInf_le hA ha) (csInf_le hB hb)

private lemma isCompact_finset_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] :
    ∀ {n : ℕ} {A : Fin n → Set E}, (∀ i, IsCompact (A i)) → IsCompact (∑ i, A i)
  | 0, _, _ => by simp
  | n + 1, A, hA => by
    rw [Fin.sum_univ_succ]
    exact (hA 0).add (isCompact_finset_sum fun i ↦ hA i.succ)

private lemma nonempty_finset_sum {E : Type*} [AddCommMonoid E] :
    ∀ {n : ℕ} {A : Fin n → Set E}, (∀ i, (A i).Nonempty) → (∑ i, A i).Nonempty
  | 0, _, _ => by simp
  | n + 1, A, hAne => by
    rw [Fin.sum_univ_succ]
    exact (hAne 0).add (nonempty_finset_sum fun i ↦ hAne i.succ)

private lemma sSup_fin_sum_real :
    ∀ {n : ℕ} {A : Fin n → Set ℝ}, (∀ i, IsCompact (A i)) → (∀ i, (A i).Nonempty) →
      sSup (∑ i, A i) = ∑ i, sSup (A i)
  | 0, _, _, _ => by simp [show (0 : Set ℝ) = {0} from rfl]
  | n + 1, A, hA, hAne => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hS := isCompact_finset_sum (fun i : Fin n ↦ hA i.succ)
    have hSne := nonempty_finset_sum (fun i : Fin n ↦ hAne i.succ)
    rw [sSup_add_real (hA 0).bddAbove (hAne 0) hS.bddAbove hSne,
      sSup_fin_sum_real (fun i ↦ hA i.succ) (fun i ↦ hAne i.succ)]

private lemma sInf_fin_sum_real :
    ∀ {n : ℕ} {A : Fin n → Set ℝ}, (∀ i, IsCompact (A i)) → (∀ i, (A i).Nonempty) →
      sInf (∑ i, A i) = ∑ i, sInf (A i)
  | 0, _, _, _ => by simp [show (0 : Set ℝ) = {0} from rfl]
  | n + 1, A, hA, hAne => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hS := isCompact_finset_sum (fun i : Fin n ↦ hA i.succ)
    have hSne := nonempty_finset_sum (fun i : Fin n ↦ hAne i.succ)
    rw [sInf_add_real (hA 0).bddBelow (hAne 0) hS.bddBelow hSne,
      sInf_fin_sum_real (fun i ↦ hA i.succ) (fun i ↦ hAne i.succ)]

/-- For every nonempty compact set `B : Set ℝ`, $2 \, d(B) \le \sup B - \inf B$. -/
theorem hullHausdorffDist_le_half_diam_real {B : Set ℝ} (hB : IsCompact B) (hBne : B.Nonempty) :
    2 * hullHausdorffDist B ≤ sSup B - sInf B := by
  have hle : hullHausdorffDist B ≤ (sSup B - sInf B) / 2 := by
    rw [hullHausdorffDist_le_iff hB.isBounded hBne]
    intro x hx
    rw [convexHull_eq_Icc_real hB hBne] at hx
    have hinf_mem : sInf B ∈ B := hB.sInf_mem hBne
    have hsup_mem : sSup B ∈ B := hB.sSup_mem hBne
    have h1 : Metric.infDist x B ≤ x - sInf B := by
      have h := Metric.infDist_le_dist_of_mem (x := x) hinf_mem
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
    have h2 : Metric.infDist x B ≤ sSup B - x := by
      have h := Metric.infDist_le_dist_of_mem (x := x) hsup_mem
      rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] at h
    linarith
  linarith

/-- For nonempty compact sets $A, B \subseteq \mathbb{R}$,
$d(A + B) \le \max\bigl(d(A) - (\sup B - \inf B) / 2,\, d(B)\bigr)$. -/
theorem hullHausdorffDist_add_le_max_real {A B : Set ℝ} (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) :
    hullHausdorffDist (A + B) ≤
      max (hullHausdorffDist A - (sSup B - sInf B) / 2) (hullHausdorffDist B) := by
  have hAB : IsCompact (A + B) := hA.add hB
  have hABne : (A + B).Nonempty := hAne.add hBne
  rw [hullHausdorffDist_le_iff hAB.isBounded hABne]
  intro x hx
  rw [convexHull_eq_Icc_real hAB hABne,
    sInf_add_real hA.bddBelow hAne hB.bddBelow hBne,
    sSup_add_real hA.bddAbove hAne hB.bddAbove hBne] at hx
  by_cases hinter : (Icc (x - sSup B) (x - sInf B) ∩ A).Nonempty
  · obtain ⟨a', ⟨ha'1, ha'2⟩, ha'A⟩ := hinter
    have hxb : x - a' ∈ convexHull ℝ B := by
      rw [convexHull_eq_Icc_real hB hBne]
      exact ⟨by linarith, by linarith⟩
    have hx_mem : x ∈ convexHull ℝ B + A := by
      refine ⟨x - a', hxb, a', ha'A, by ring⟩
    have hle := infDist_add_le_hullHausdorffDist hB.isBounded hx_mem
    rw [add_comm B A] at hle
    exact hle.trans (le_max_right _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hinter
    have hB_le : sInf B ≤ sSup B := csInf_le (hB.bddBelow) (hB.sSup_mem hBne)
    have hsInf_notin : sInf A ∉ Icc (x - sSup B) (x - sInf B) := fun h ↦ by
      have : sInf A ∈ (∅ : Set ℝ) := hinter ▸ ⟨h, hA.sInf_mem hAne⟩
      exact this
    have hsSup_notin : sSup A ∉ Icc (x - sSup B) (x - sInf B) := fun h ↦ by
      have : sSup A ∈ (∅ : Set ℝ) := hinter ▸ ⟨h, hA.sSup_mem hAne⟩
      exact this
    have hsInf_lt : sInf A < x - sSup B := by
      by_contra h
      push Not at h
      exact hsInf_notin ⟨h, by linarith [hx.1]⟩
    have hsSup_gt : x - sInf B < sSup A := by
      by_contra h
      push Not at h
      exact hsSup_notin ⟨by linarith [hx.2], h⟩
    let A₁ : Set ℝ := A ∩ Iic (x - sSup B)
    let A₂ : Set ℝ := A ∩ Ici (x - sInf B)
    have hA₁_comp : IsCompact A₁ := hA.inter_right isClosed_Iic
    have hA₂_comp : IsCompact A₂ := hA.inter_right isClosed_Ici
    have hA₁_ne : A₁.Nonempty := ⟨sInf A, hA.sInf_mem hAne, hsInf_lt.le⟩
    have hA₂_ne : A₂.Nonempty := ⟨sSup A, hA.sSup_mem hAne, hsSup_gt.le⟩
    let p : ℝ := sSup A₁
    let q : ℝ := sInf A₂
    have hp_mem : p ∈ A₁ := hA₁_comp.sSup_mem hA₁_ne
    have hq_mem : q ∈ A₂ := hA₂_comp.sInf_mem hA₂_ne
    have hp_le : p ≤ x - sSup B := hp_mem.2
    have hq_ge : x - sInf B ≤ q := hq_mem.2
    have hpq : p ≤ q := by linarith
    have hgap : ∀ y ∈ A, ¬ (p < y ∧ y < q) := by
      rintro y hy ⟨hpy, hyq⟩
      have h1 : ¬ y ≤ x - sSup B := fun h ↦
        not_le_of_gt hpy (le_csSup hA₁_comp.bddAbove ⟨hy, h⟩)
      have h2 : ¬ x - sInf B ≤ y := fun h ↦
        not_le_of_gt hyq (csInf_le hA₂_comp.bddBelow ⟨hy, h⟩)
      push Not at h1 h2
      have : y ∈ (∅ : Set ℝ) := hinter ▸ ⟨⟨h1.le, h2.le⟩, hy⟩
      exact this
    have hgap_bound : (q - p) / 2 ≤ hullHausdorffDist A :=
      half_sub_le_hullHausdorffDist_of_gap_real hA.isBounded hAne
        (subset_convexHull ℝ A hp_mem.1) (subset_convexHull ℝ A hq_mem.1) hpq hgap
    have hmem1 : p + sSup B ∈ A + B := Set.add_mem_add hp_mem.1 (hB.sSup_mem hBne)
    have hmem2 : q + sInf B ∈ A + B := Set.add_mem_add hq_mem.1 (hB.sInf_mem hBne)
    have h1 : Metric.infDist x (A + B) ≤ x - (p + sSup B) := by
      have h := Metric.infDist_le_dist_of_mem (x := x) hmem1
      rwa [Real.dist_eq, abs_of_nonneg (by linarith)] at h
    have h2 : Metric.infDist x (A + B) ≤ (q + sInf B) - x := by
      have h := Metric.infDist_le_dist_of_mem (x := x) hmem2
      rwa [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub] at h
    have hle_left : Metric.infDist x (A + B) ≤ hullHausdorffDist A - (sSup B - sInf B) / 2 := by
      linarith
    exact hle_left.trans (le_max_left _ _)

private lemma sum_filter_lt_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i ∈ Finset.univ.filter ((0 : Fin (n + 1)) < ·), f i = ∑ i : Fin n, f i.succ := by
  symm
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.succ) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos i⟩
  · intro a _ b _ h
    exact Fin.succ_inj.mp h
  · intro y hy
    rw [Finset.mem_filter] at hy
    rcases y with ⟨_ | k, hk⟩
    · exact False.elim (lt_irrefl _ hy.2)
    · exact ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, Finset.mem_univ _, rfl⟩
  · intro i _; rfl

private lemma sum_filter_lt_succ_of_succ {n : ℕ} (j : Fin n) (f : Fin (n + 1) → ℝ) :
    ∑ i ∈ Finset.univ.filter (j.succ < ·), f i =
      ∑ i ∈ Finset.univ.filter (j < ·), f i.succ := by
  symm
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.succ) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr hi.2⟩
  · intro a _ b _ h
    exact Fin.succ_inj.mp h
  · intro y hy
    rw [Finset.mem_filter] at hy
    rcases y with ⟨_ | k, hk⟩
    · exact False.elim (Fin.not_lt_zero _ hy.2)
    · refine ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Fin.succ_lt_succ_iff.mp hy.2
  · intro i _; rfl

private lemma hullHausdorffDist_sum_le_real_aux :
    ∀ (k : ℕ) (A : Fin (k + 1) → Set ℝ),
      (∀ i, IsCompact (A i)) → (∀ i, (A i).Nonempty) →
      hullHausdorffDist (∑ i, A i) ≤
        Finset.univ.sup' ⟨(0 : Fin (k + 1)), Finset.mem_univ _⟩
          (fun j : Fin (k + 1) ↦
            hullHausdorffDist (A j) - ∑ i ∈ Finset.univ.filter (j < ·), hullHausdorffDist (A i))
  | 0, A, _, _ => by
    rw [Fin.sum_univ_one]
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 1)))
    have hfilt : Finset.univ.filter ((0 : Fin 1) < ·) = ∅ := by
      ext x
      simp [Fin.eq_zero x]
    rw [hfilt, Finset.sum_empty, sub_zero]
  | k + 1, A, hA, hAne => by
    rw [Fin.sum_univ_succ]
    let A' : Fin (k + 1) → Set ℝ := fun i ↦ A i.succ
    have hA' : ∀ i, IsCompact (A' i) := fun i ↦ hA i.succ
    have hA'ne : ∀ i, (A' i).Nonempty := fun i ↦ hAne i.succ
    let S : Set ℝ := ∑ i : Fin (k + 1), A' i
    have hS : IsCompact S := isCompact_finset_sum hA'
    have hSne : S.Nonempty := nonempty_finset_sum hA'ne
    refine (hullHausdorffDist_add_le_max_real (hA 0) (hAne 0) hS hSne).trans ?_
    refine max_le ?_ ?_
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (k + 2))))
      have hdiam : 2 * ∑ i : Fin (k + 1), hullHausdorffDist (A' i) ≤ sSup S - sInf S := by
        rw [sSup_fin_sum_real hA' hA'ne, sInf_fin_sum_real hA' hA'ne, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hullHausdorffDist_le_half_diam_real (hA' i) (hA'ne i)
      rw [sum_filter_lt_succ (fun i ↦ hullHausdorffDist (A i))]
      linarith
    · refine (hullHausdorffDist_sum_le_real_aux k A' hA' hA'ne).trans ?_
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ j.succ))
      rw [sum_filter_lt_succ_of_succ j (fun i ↦ hullHausdorffDist (A i))]

/-- **Meyer's 1D $m$-set optimal bound (upper bound)**: for any $m > 0$ and nonempty compact sets
$A_0, \dots, A_{m-1} \subseteq \mathbb{R}$,
$$d\left(\sum_{i} A_i\right) \le \max_{j} \left(d(A_j) - \sum_{i > j} d(A_i)\right).$$ -/
theorem hullHausdorffDist_sum_le_real {m : ℕ} (hm : 0 < m) {A : Fin m → Set ℝ}
    (hA : ∀ i, IsCompact (A i)) (hAne : ∀ i, (A i).Nonempty) :
    hullHausdorffDist (∑ i, A i) ≤
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun j : Fin m ↦
          hullHausdorffDist (A j) - ∑ i ∈ Finset.univ.filter (j < ·), hullHausdorffDist (A i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact hullHausdorffDist_sum_le_real_aux k A hA hAne

private lemma mem_finset_sum_real {n : ℕ} {A : Fin n → Set ℝ} {s : ℝ} :
    s ∈ ∑ i, A i ↔ ∃ f : Fin n → ℝ, (∀ i, f i ∈ A i) ∧ ∑ i, f i = s := by
  induction n generalizing s with
  | zero =>
    simp only [Fin.sum_univ_zero, Set.mem_zero]
    exact ⟨fun hs ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hs.symm⟩,
      fun ⟨_, _, hf⟩ ↦ hf.symm⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (ih (A := fun i ↦ A i.succ)).mp ht
      refine ⟨Fin.cons a g, ?_, by simp [Fin.sum_univ_succ]⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · exact ha
      · intro j; exact hg j
    · rintro ⟨f, hf, rfl⟩
      rw [Fin.sum_univ_succ]
      refine Set.add_mem_add (hf 0) ?_
      exact (ih (A := fun i ↦ A i.succ)).mpr ⟨fun j ↦ f j.succ, fun j ↦ hf j.succ, rfl⟩

/-- **Meyer's 1D $m$-set optimal bound (exact tightness)**: for any $m > 0$ and antitone
nonnegative numbers $d_0 \ge \dots \ge d_{m-1} \ge 0$, the sets $A_i = \{0, 2 d_i\}$ are compact
nonempty with $d(A_i) = d_i$ and achieve exact equality in Meyer's bound. -/
theorem exists_eq_hullHausdorffDist_sum_real {m : ℕ} (hm : 0 < m) {d : Fin m → ℝ}
    (hd_anti : Antitone d) (hd_nonneg : ∀ i, 0 ≤ d i) :
    ∃ A : Fin m → Set ℝ, (∀ i, IsCompact (A i) ∧ (A i).Nonempty ∧ hullHausdorffDist (A i) = d i) ∧
      hullHausdorffDist (∑ i, A i) =
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j : Fin m ↦ d j - ∑ i ∈ Finset.univ.filter (j < ·), d i) := by
  let A : Fin m → Set ℝ := fun i ↦ ({0, 2 * d i} : Set ℝ)
  have hA : ∀ i, IsCompact (A i) := fun i ↦ isCompact_singleton.insert _
  have hAne : ∀ i, (A i).Nonempty := fun i ↦ ⟨0, by simp [A]⟩
  have hd_eq : ∀ i, hullHausdorffDist (A i) = d i := fun i ↦ by
    rw [hullHausdorffDist_pair, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (by linarith [hd_nonneg i])]
    ring
  refine ⟨A, fun i ↦ ⟨hA i, hAne i, hd_eq i⟩, le_antisymm ?_ ?_⟩
  · simpa [hd_eq] using hullHausdorffDist_sum_le_real hm hA hAne
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    let p : ℝ := 2 * ∑ i ∈ Finset.univ.filter (j < ·), d i
    let q : ℝ := 2 * d j
    by_cases hpq : p ≤ q
    · have hS : IsCompact (∑ i, A i) := isCompact_finset_sum hA
      have hSne : (∑ i, A i).Nonempty := nonempty_finset_sum hAne
      have h_sInf : sInf (∑ i, A i) = 0 := by
        rw [sInf_fin_sum_real hA hAne]
        have hi : ∀ i, sInf (A i) = 0 := fun i ↦ by
          refine le_antisymm ?_ (le_csInf (hAne i) ?_)
          · exact csInf_le (hA i).bddBelow (by simp [A])
          · rintro y (rfl | rfl)
            · rfl
            · linarith [hd_nonneg i]
        simp [hi]
      have h_sSup : sSup (∑ i, A i) = 2 * ∑ i, d i := by
        rw [sSup_fin_sum_real hA hAne]
        have hi : ∀ i, sSup (A i) = 2 * d i := fun i ↦ by
          refine le_antisymm (csSup_le (hAne i) ?_) ?_
          · rintro y (rfl | rfl)
            · linarith [hd_nonneg i]
            · rfl
          · exact le_csSup (hA i).bddAbove (by simp [A])
        simp [hi, ← Finset.mul_sum]
      have hp_nonneg : 0 ≤ p :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hd_nonneg i)
      have hp_le_sum : p ≤ 2 * ∑ i, d i := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ ↦ hd_nonneg i
      have hq_nonneg : 0 ≤ q := mul_nonneg (by norm_num) (hd_nonneg j)
      have hq_le_sum : q ≤ 2 * ∑ i, d i := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.single_le_sum (fun i _ ↦ hd_nonneg i) (Finset.mem_univ j)
      have hp_hull : p ∈ convexHull ℝ (∑ i, A i) := by
        rw [convexHull_eq_Icc_real hS hSne, h_sInf, h_sSup]
        exact ⟨hp_nonneg, hp_le_sum⟩
      have hq_hull : q ∈ convexHull ℝ (∑ i, A i) := by
        rw [convexHull_eq_Icc_real hS hSne, h_sInf, h_sSup]
        exact ⟨hq_nonneg, hq_le_sum⟩
      have hgap : ∀ s ∈ ∑ i, A i, ¬ (p < s ∧ s < q) := by
        rintro s hs ⟨hps, hsq⟩
        obtain ⟨f, hf, rfl⟩ := mem_finset_sum_real.mp hs
        have hf_or : ∀ i, f i = 0 ∨ f i = 2 * d i := fun i ↦ by
          simpa [A] using hf i
        have hf_nonneg : ∀ i, 0 ≤ f i := fun i ↦ by
          rcases hf_or i with h0 | h2 <;> linarith [hd_nonneg i]
        have hf_le : ∀ i, f i ≤ 2 * d i := fun i ↦ by
          rcases hf_or i with h0 | h2 <;> linarith [hd_nonneg i]
        have hf_zero : ∀ i, ¬ (j < i) → f i = 0 := fun i hi ↦ by
          have hij : i ≤ j := not_lt.mp hi
          rcases hf_or i with h0 | h2
          · exact h0
          · exfalso
            have hle_sum : f i ≤ ∑ k, f k :=
              Finset.single_le_sum (fun k _ ↦ hf_nonneg k) (Finset.mem_univ i)
            have hdj : d j ≤ d i := hd_anti hij
            dsimp [q] at hsq
            linarith
        have hsum_eq : ∑ i, f i = ∑ i ∈ Finset.univ.filter (j < ·), f i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (j < ·) f]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (j < i)), f i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ hf_zero i (Finset.mem_filter.mp hi).2
          rw [h0, add_zero]
        have hsum_le : ∑ i, f i ≤ p := by
          dsimp [p]
          rw [hsum_eq, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ hf_le i
        linarith
      have hbound := half_sub_le_hullHausdorffDist_of_gap_real hS.isBounded hSne hp_hull hq_hull
        hpq hgap
      dsimp [p, q] at hbound
      linarith
    · push Not at hpq
      have hneg : d j - ∑ i ∈ Finset.univ.filter (j < ·), d i ≤ 0 := by
        dsimp [p, q] at hpq
        linarith
      exact hneg.trans hullHausdorffDist_nonneg

/-! ### Fradelizi et al. $q$-Subadditivity Threshold in $\mathbb{R}^3$ -/

private noncomputable def pt3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp]
private lemma pt3_zero (x y z : ℝ) : pt3 x y z 0 = x := by simp [pt3]

@[simp]
private lemma pt3_one (x y z : ℝ) : pt3 x y z 1 = y := by simp [pt3]

@[simp]
private lemma pt3_two (x y z : ℝ) : pt3 x y z 2 = z := by simp [pt3]

private lemma norm_sq_pt3 (x y z : ℝ) : ‖pt3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [pt3_zero, pt3_one, pt3_two, Real.norm_eq_abs, sq_abs]

private lemma hullHausdorffDist_fradelizi_eq_one :
    let A : Set (EuclideanSpace ℝ (Fin 3)) :=
      {pt3 (-2) 0 0, pt3 2 0 0} ∪ (fun x ↦ pt3 x 1 0) '' Icc (-2) 2
    hullHausdorffDist A = 1 := by
  intro A
  have hA : IsCompact A :=
    (isCompact_singleton.insert _).union
      (isCompact_Icc.image (by
        have hcont : Continuous (fun x : ℝ ↦ (![x, 1, 0] : Fin 3 → ℝ)) := by
          refine continuous_pi fun i ↦ ?_
          fin_cases i
          · exact continuous_id
          · exact continuous_const
          · exact continuous_const
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hcont))
  have hAne : A.Nonempty := ⟨pt3 (-2) 0 0, Or.inl (by simp)⟩
  refine le_antisymm ?_ ?_
  · rw [hullHausdorffDist_le_iff hA.isBounded hAne]
    intro w hw
    have hbox : A ⊆ {v : EuclideanSpace ℝ (Fin 3) | v 0 ∈ Icc (-2 : ℝ) 2 ∧ v 1 ∈ Icc (0 : ℝ) 1 ∧
        v 2 = 0} := by
      rintro v ((rfl | rfl) | ⟨x, hx, rfl⟩)
      · simp
      · simp
      · exact ⟨hx, by norm_num, rfl⟩
    have hconv_box : Convex ℝ {v : EuclideanSpace ℝ (Fin 3) |
        v 0 ∈ Icc (-2 : ℝ) 2 ∧ v 1 ∈ Icc (0 : ℝ) 1 ∧ v 2 = 0} := by
      intro u hu v hv a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
      exact ⟨(convex_Icc (-2 : ℝ) 2) hu.1 hv.1 ha hb hab,
        (convex_Icc (0 : ℝ) 1) hu.2.1 hv.2.1 ha hb hab,
        by rw [hu.2.2, hv.2.2, mul_zero, mul_zero, add_zero]⟩
    have hw_box := convexHull_min hbox hconv_box hw
    have hp_mem : pt3 (w 0) 1 0 ∈ A := Or.inr ⟨w 0, hw_box.1, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hp_mem).trans ?_
    have hsq : dist w (pt3 (w 0) 1 0) ^ 2 ≤ 1 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, pt3_zero, pt3_one, pt3_two, Real.norm_eq_abs, sq_abs]
      have h2 : w 2 = 0 := hw_box.2.2
      have h1 : w 1 - 1 ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hw_box.2.1.1], by linarith [hw_box.2.1.2]⟩
      rw [h2]
      nlinarith [h1.1, h1.2]
    nlinarith [dist_nonneg (x := w) (y := pt3 (w 0) 1 0)]
  · have h0A : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ A := by
      have hmid : (0 : EuclideanSpace ℝ (Fin 3)) =
          midpoint ℝ (pt3 (-2) 0 0) (pt3 2 0 0) := by
        ext i
        rcases i with ⟨_ | _ | _ | k, hk⟩
        · simp [midpoint_eq_smul_add]
        · simp [midpoint_eq_smul_add]
        · simp [midpoint_eq_smul_add]
        · omega
      rw [hmid]
      exact (convex_convexHull ℝ A).midpoint_mem
        (subset_convexHull ℝ A (Or.inl (Or.inl rfl)))
        (subset_convexHull ℝ A (Or.inl (Or.inr rfl)))
    have h1_le_inf : 1 ≤ Metric.infDist (0 : EuclideanSpace ℝ (Fin 3)) A := by
      refine (Metric.le_infDist hAne).mpr fun v hv ↦ ?_
      rw [dist_zero_left]
      have hsq1 : 1 ≤ ‖v‖ ^ 2 := by
        rcases hv with (rfl | rfl) | ⟨x, _, rfl⟩ <;>
          rw [norm_sq_pt3]
        · norm_num
        · norm_num
        · nlinarith [sq_nonneg x]
      nlinarith [norm_nonneg v]
    exact h1_le_inf.trans (infDist_le_hullHausdorffDist hA.isBounded h0A)

private noncomputable def swapXZLinear :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := pt3 (v 2) (v 1) (v 0)
  map_add' u v := by
    ext i
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · simp
    · simp
    · simp
    · omega
  map_smul' c v := by
    ext i
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · simp
    · simp
    · simp
    · omega

private noncomputable def swapXZIsometry :
    EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearMap := swapXZLinear
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖pt3 (v 2) (v 1) (v 0)‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_pt3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    ring

/-- For $q \ge 0$ (Fradelizi et al.), the inequality $d^q(A + B) \le d^q(A) + d^q(B)$ holds for
all compact sets $A, B \subseteq \mathbb{R}^3$ if and only if $q \le 1$. -/
theorem fradelizi_rpow_subadditive_iff {q : ℝ} (hq : 0 ≤ q) :
    (∀ A B : Set (EuclideanSpace ℝ (Fin 3)), IsCompact A → IsCompact B →
        hullHausdorffDist (A + B) ^ q ≤ hullHausdorffDist A ^ q + hullHausdorffDist B ^ q) ↔
      q ≤ 1 := by
  constructor
  · intro hsub
    by_contra hlt
    push Not at hlt
    let A : Set (EuclideanSpace ℝ (Fin 3)) :=
      {pt3 (-2) 0 0, pt3 2 0 0} ∪ (fun x ↦ pt3 x 1 0) '' Icc (-2) 2
    let B : Set (EuclideanSpace ℝ (Fin 3)) :=
      {pt3 0 0 (-2), pt3 0 0 2} ∪ (fun z ↦ pt3 0 1 z) '' Icc (-2) 2
    have hcontA : Continuous (fun x : ℝ ↦ pt3 x 1 0) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const]
    have hcontB : Continuous (fun z : ℝ ↦ pt3 0 1 z) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id]
    have hA_comp : IsCompact A := (isCompact_singleton.insert _).union (isCompact_Icc.image hcontA)
    have hB_comp : IsCompact B := (isCompact_singleton.insert _).union (isCompact_Icc.image hcontB)
    have hA_eq : hullHausdorffDist A = 1 := hullHausdorffDist_fradelizi_eq_one
    have hB_eq : hullHausdorffDist B = 1 := by
      have himg : swapXZIsometry '' A = B := by
        ext v
        simp only [mem_image, A, B, mem_union, mem_insert_iff, mem_singleton_iff]
        have hswap_pt3 : ∀ x y z : ℝ, swapXZIsometry (pt3 x y z) = pt3 z y x := fun x y z ↦ by
          ext i
          rcases i with ⟨_ | _ | _ | k, hk⟩
          · change pt3 (pt3 x y z 2) (pt3 x y z 1) (pt3 x y z 0) 0 = pt3 z y x 0; simp
          · change pt3 (pt3 x y z 2) (pt3 x y z 1) (pt3 x y z 0) 1 = pt3 z y x 1; simp
          · change pt3 (pt3 x y z 2) (pt3 x y z 1) (pt3 x y z 0) 2 = pt3 z y x 2; simp
          · omega
        constructor
        · rintro ⟨u, (rfl | rfl) | ⟨x, hx, rfl⟩, rfl⟩
          · left; left; exact hswap_pt3 (-2) 0 0
          · left; right; exact hswap_pt3 2 0 0
          · right; exact ⟨x, hx, hswap_pt3 x 1 0⟩
        · rintro ((rfl | rfl) | ⟨z, hz, rfl⟩)
          · exact ⟨pt3 (-2) 0 0, Or.inl (Or.inl rfl), hswap_pt3 (-2) 0 0⟩
          · exact ⟨pt3 2 0 0, Or.inl (Or.inr rfl), hswap_pt3 2 0 0⟩
          · exact ⟨pt3 z 1 0, Or.inr ⟨z, hz, rfl⟩, hswap_pt3 z 1 0⟩
      rw [← himg, hullHausdorffDist_image_linearIsometry swapXZIsometry]
      exact hA_eq
    have h0A : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ A := by
      have hmid : (0 : EuclideanSpace ℝ (Fin 3)) =
          midpoint ℝ (pt3 (-2) 0 0) (pt3 2 0 0) := by
        ext i
        rcases i with ⟨_ | _ | _ | k, hk⟩
        · simp [midpoint_eq_smul_add]
        · simp [midpoint_eq_smul_add]
        · simp [midpoint_eq_smul_add]
        · omega
      rw [hmid]
      exact (convex_convexHull ℝ A).midpoint_mem
        (subset_convexHull ℝ A (Or.inl (Or.inl rfl)))
        (subset_convexHull ℝ A (Or.inl (Or.inr rfl)))
    have h0B : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ B := by
      have hmid : (0 : EuclideanSpace ℝ (Fin 3)) =
          midpoint ℝ (pt3 0 0 (-2)) (pt3 0 0 2) := by
        ext i
        rcases i with ⟨_ | _ | _ | k, hk⟩
        · simp [midpoint_eq_smul_add]
        · simp [midpoint_eq_smul_add]
        · simp [midpoint_eq_smul_add]
        · omega
      rw [hmid]
      exact (convex_convexHull ℝ B).midpoint_mem
        (subset_convexHull ℝ B (Or.inl (Or.inl rfl)))
        (subset_convexHull ℝ B (Or.inl (Or.inr rfl)))
    have h0AB : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ (A + B) := by
      rw [convexHull_add]
      exact ⟨0, h0A, 0, h0B, zero_add 0⟩
    have hAB_ne : (A + B).Nonempty :=
      ⟨pt3 (-2) 0 0 + pt3 0 0 (-2), Set.add_mem_add (Or.inl (Or.inl rfl)) (Or.inl (Or.inl rfl))⟩
    have hnorm_ge : ∀ w ∈ A + B, 2 ≤ dist (0 : EuclideanSpace ℝ (Fin 3)) w := by
      rintro w ⟨a, ha, b, hb, rfl⟩
      rw [dist_zero_left]
      have hsq4 : 4 ≤ ‖a + b‖ ^ 2 := by
        have h0_nn : 0 ≤ (a 0 + b 0) ^ 2 := sq_nonneg _
        have h1_nn : 0 ≤ (a 1 + b 1) ^ 2 := sq_nonneg _
        have h2_nn : 0 ≤ (a 2 + b 2) ^ 2 := sq_nonneg _
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.add_apply, Real.norm_eq_abs, sq_abs]
        rcases ha with (rfl | rfl) | ⟨x, _, rfl⟩ <;>
          rcases hb with (rfl | rfl) | ⟨z, _, rfl⟩ <;>
          simp only [pt3_zero, pt3_one, pt3_two] at h0_nn h1_nn h2_nn ⊢ <;>
          nlinarith
      nlinarith [norm_nonneg (a + b)]
    have h2_le_d : 2 ≤ hullHausdorffDist (A + B) := by
      have hinf := (Metric.le_infDist hAB_ne).mpr hnorm_ge
      exact hinf.trans (infDist_le_hullHausdorffDist (hA_comp.isBounded.add hB_comp.isBounded) h0AB)
    have hineq := hsub A B hA_comp hB_comp
    rw [hA_eq, hB_eq, Real.one_rpow] at hineq
    have h2pow : (2 : ℝ) ^ q ≤ hullHausdorffDist (A + B) ^ q :=
      Real.rpow_le_rpow (by norm_num) h2_le_d hq
    have h2lt : (2 : ℝ) < (2 : ℝ) ^ q := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    linarith
  · intro hq1 A B hA hB
    have hsum : hullHausdorffDist (A + B) ≤ hullHausdorffDist A + hullHausdorffDist B :=
      hullHausdorffDist_add_le hA.isBounded hB.isBounded
    have hrpow1 : hullHausdorffDist (A + B) ^ q ≤
        (hullHausdorffDist A + hullHausdorffDist B) ^ q :=
      Real.rpow_le_rpow hullHausdorffDist_nonneg hsum hq
    have hrpow2 : (hullHausdorffDist A + hullHausdorffDist B) ^ q ≤
        hullHausdorffDist A ^ q + hullHausdorffDist B ^ q :=
      Real.rpow_add_le_add_rpow hullHausdorffDist_nonneg hullHausdorffDist_nonneg hq hq1
    exact hrpow1.trans hrpow2

end Papers.arxiv_2407_07033
