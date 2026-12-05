module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.CyclicGuardings

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Visibility perturbation under ray motion

This module proves the master visibility-perturbation theorem
`exists_reflex_on_openSegment_of_not_sees_ray`: if a non-vertex guard `g` sees a point `x` and
moves along a straight segment `[g, g + τ₀ • d] ⊆ polyRegion poly`, then visibility of `x` fails
arbitrarily close to `g` only when `cross (x - g) d ≠ 0` and a reflex vertex `r` lies on
`openSegment ℝ g x`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### Master visibility-perturbation theorem -/

private theorem not_collinear_of_not_sees_ray {n : ℕ} {poly : Polygon ℂ n}
    {g x d : ℂ} (hsees : Sees poly g x) (hgx : g ≠ x) (hd : d ≠ 0)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hray : ∀ τ ∈ Icc (0 : ℝ) τ₀, g + τ • d ∈ polyRegion poly)
    (hblk : ∀ ε > 0, ∃ τ ∈ Ioo (0 : ℝ) ε, ¬ Sees poly (g + τ • d) x) :
    cross (x - g) d ≠ 0 := by
  intro h0
  have hu_ne : x - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hgx)
  have hcol : ∃ lam : ℝ, d = lam • (x - g) := by
    by_cases hre : (x - g).re ≠ 0
    · refine ⟨d.re / (x - g).re, Complex.ext ?_ ?_⟩
      · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
      · simp only [Complex.smul_im, smul_eq_mul]
        simp only [cross_eq_re_im] at h0
        have : (x - g).re * d.im = (x - g).im * d.re := by linarith
        field_simp [hre]; linarith
    · push Not at hre
      have him : (x - g).im ≠ 0 := fun him => hu_ne (Complex.ext hre him)
      refine ⟨d.im / (x - g).im, Complex.ext ?_ ?_⟩
      · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
        simp only [cross_eq_re_im] at h0
        rw [hre, zero_mul, zero_sub, neg_eq_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left him
      · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
  obtain ⟨lam, rfl⟩ := hcol
  have hlam_ne : lam ≠ 0 := fun h0 => hd (by rw [h0, zero_smul])
  set ε := min τ₀ (1 / |lam|)
  have hε : 0 < ε := lt_min hτ₀ (div_pos one_pos (abs_pos.mpr hlam_ne))
  obtain ⟨τ, hτ, hnot⟩ := hblk ε hε
  have hτ_le : τ ≤ τ₀ := le_trans hτ.2.le (min_le_left _ _)
  have hτ_lam : τ * |lam| ≤ 1 := by
    have h1 : τ ≤ 1 / |lam| := le_trans hτ.2.le (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg lam)
    rwa [one_div_mul_cancel (abs_ne_zero.mpr hlam_ne)] at h2
  refine hnot (sees_iff.mpr fun z hz => ?_)
  rcases lt_or_gt_of_ne hlam_ne with hneg | hpos
  · -- `lam < 0`: `g ∈ segment ℝ (g + τ • (lam • (x - g))) x`, split into two visible subsegments.
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    dsimp only
    have hsub : g + τ • (lam • (x - g)) + t • (x - (g + τ • (lam • (x - g)))) =
        g + (t + (1 - t) * (τ * lam)) • (x - g) := by module
    rw [hsub]
    set s := t + (1 - t) * (τ * lam)
    rcases le_or_gt 0 s with hs0 | hs0
    · refine hsees.segment_subset ?_
      rw [segment_eq_image']
      refine ⟨s, ⟨hs0, ?_⟩, rfl⟩
      have : τ * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ.1.le hneg.le
      nlinarith [ht.1, ht.2]
    · have hτ' : s / lam ∈ Icc (0 : ℝ) τ₀ := by
        refine ⟨div_nonneg_of_nonpos hs0.le hneg.le, le_trans ?_ hτ_le⟩
        rw [div_le_iff_of_neg hneg]
        have hτl : τ * lam < 0 := mul_neg_of_pos_of_neg hτ.1 hneg
        have : τ * lam ≤ s := by dsimp only [s]; nlinarith [ht.1, ht.2, hτl]
        linarith
      have heq : g + s • (x - g) = g + (s / lam) • (lam • (x - g)) := by
        rw [smul_smul, div_mul_cancel₀ _ hlam_ne]
      rw [heq]; exact hray _ hτ'
  · -- `lam > 0`: `g + τ • (lam • (x - g)) ∈ segment ℝ g x`, so `segment ⊆ segment g x`.
    have hmem : g + τ • (lam • (x - g)) ∈ segment ℝ g x := by
      rw [segment_eq_image']
      refine ⟨τ * lam, ⟨mul_nonneg hτ.1.le hpos.le, ?_⟩, by rw [smul_smul]⟩
      rwa [abs_of_pos hpos] at hτ_lam
    exact ((convex_segment g x).segment_subset hmem (right_mem_segment ℝ g x)).trans
      hsees.segment_subset hz

/-- **One-sided master visibility-perturbation theorem**: let `poly` be a simple CCW polygon, `g` a
non-vertex point of `polyRegion poly`, `x ∈ polyRegion poly` (`g ≠ x`) with `Sees poly g x`, and
`d ≠ 0` a direction such that `g + τ • d ∈ polyRegion poly` for all `τ ∈ [0, τ₀]` (`τ₀ > 0`).
If `g + τ • d` fails to see `x` for arbitrarily small `τ > 0`, then `cross (x - g) d ≠ 0` and
there exists a reflex vertex `r : Fin n` with `poly r ∈ openSegment ℝ g x` blocking on the
`+d`-side of line `g ↔ x`, i.e. at least one edge incident to `r` lies strictly in the same open
halfplane of `x - g` as `d`. -/
theorem exists_blocking_reflex_on_openSegment_of_not_sees_ray {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g x d : ℂ} (hsees : Sees poly g x) (hgx : g ≠ x) (hd : d ≠ 0)
    (hg_nv : ∀ i : Fin n, g ≠ poly i)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hray : ∀ τ ∈ Icc (0 : ℝ) τ₀, g + τ • d ∈ polyRegion poly)
    (hblk : ∀ ε > 0, ∃ τ ∈ Ioo (0 : ℝ) ε, ¬ Sees poly (g + τ • d) x) :
    cross (x - g) d ≠ 0 ∧
      ∃ r : Fin n, IsReflexVertex poly r ∧ poly r ∈ openSegment ℝ g x ∧
        (0 < cross (x - g) d * cross (x - g) (poly (prevVertex r) - poly r) ∨
         0 < cross (x - g) d * cross (x - g) (poly (nextVertex r) - poly r)) := by
  have hcross_ne : cross (x - g) d ≠ 0 :=
    not_collinear_of_not_sees_ray hsees hgx hd hτ₀ hray hblk
  refine ⟨hcross_ne, ?_⟩
  by_contra hno_ref
  push Not at hno_ref
  -- For every edge `j : Fin n`, find `τ_j > 0` such that `interior (△ x g (g + τ • d))` misses
  -- `E_j`.
  have hmiss_edge : ∀ j : Fin n, ∃ τj > 0, ∀ τ ∈ Ioo (0 : ℝ) τj,
      Disjoint (interior (convexHull ℝ ({x, g, g + τ • d} : Set ℂ))) (poly.edgeSet ℝ j) := by
    intro j
    have horient_tri : ∀ τ : ℝ, orient x g (g + τ • d) = τ * cross (g - x) d := fun τ => by
      simp only [orient_eq_cross]
      have h1 : g + τ • d - x = (g - x) + τ • d := by abel
      rw [h1, cross_add_right, cross_self, zero_add, cross_smul_right]
    have hc_gx : cross (g - x) d ≠ 0 := by
      have : g - x = -(x - g) := by abel
      rw [this, cross_neg_left]; exact neg_ne_zero.mpr hcross_ne
    -- Subcase A: `E_j` lies on the line `x ↔ g`.
    by_cases hcol_j : orient x g (poly j) = 0 ∧ orient x g (poly (nextVertex j)) = 0
    · refine ⟨1, one_pos, fun τ hτ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
      have hdet : orient x g (g + τ • d) ≠ 0 := by
        rw [horient_tri]; exact mul_ne_zero hτ.1.ne' hc_gx
      obtain ⟨_, _, h3⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT
      rw [Polygon.edgeSet_eq_image_edgePath] at hzE
      obtain ⟨s, _, rfl⟩ := hzE
      have hl : poly.edgePath ℝ j s = (1 - s) • poly j + s • poly (nextVertex j) :=
        AffineMap.lineMap_apply_module _ _ _
      have h0 : orient x g (poly.edgePath ℝ j s) = 0 := by
        rw [hl]; simp only [orient_eq_cross, cross_eq_re_im] at hcol_j ⊢
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hcol_j ⊢
        linear_combination (1 - s) * hcol_j.1 + s * hcol_j.2
      rw [h0, zero_div] at h3; linarith
    -- Subcase B: `E_j` is disjoint from `segment ℝ g x`.
    by_cases hdisj_gx : Disjoint (poly.edgeSet ℝ j) (segment ℝ g x)
    · have hEj_comp : IsCompact (poly.edgeSet ℝ j) := by
        rw [Polygon.edgeSet_eq_image_edgePath]
        have hcont : Continuous (poly.edgePath ℝ j) := by
          have hlin : (poly.edgePath ℝ j : ℝ → ℂ) =
              fun s => (1 - s) • poly j + s • poly (nextVertex j) := by
            funext s; exact AffineMap.lineMap_apply_module _ _ _
          rw [hlin]; fun_prop
        exact isCompact_Icc.image hcont
      have hEj_ne : (poly.edgeSet ℝ j).Nonempty := ⟨poly j, poly.apply_mem_edgeSet_self ℝ j⟩
      have hseg_ne : (segment ℝ g x).Nonempty := ⟨g, left_mem_segment ℝ g x⟩
      have hseg_comp : IsCompact (segment ℝ g x) := by
        rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
      obtain ⟨⟨a, b⟩, ⟨haE, hbS⟩, hmin⟩ :=
        (hEj_comp.prod hseg_comp).exists_isMinOn (hEj_ne.prod hseg_ne)
          (continuous_fst.dist continuous_snd).continuousOn
      have hd_pos : 0 < dist a b := dist_pos.mpr fun heq =>
        Set.disjoint_left.mp hdisj_gx haE (heq ▸ hbS)
      set τj := dist a b / (2 * ‖d‖)
      have hτj : 0 < τj := div_pos hd_pos (mul_pos two_pos (norm_pos_iff.mpr hd))
      refine ⟨τj, hτj, fun τ hτ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
      have hdet : orient x g (g + τ • d) ≠ 0 := by
        rw [horient_tri]; exact mul_ne_zero hτ.1.ne' hc_gx
      obtain ⟨lx, lg, lτ, hlx, hlg, hlτ, hsum, hcomb⟩ :=
        exists_barycentric_of_mem_convexHull_triple hdet (interior_subset hzT)
      set w := (lg + lτ) • g + lx • x
      have hw_seg : w ∈ segment ℝ g x := ⟨lg + lτ, lx, add_nonneg hlg hlτ, hlx, by linarith, rfl⟩
      have hdist_le : dist z w ≤ τ * ‖d‖ := by
        rw [dist_eq_norm, ← hcomb]
        have hsub : lx • x + lg • g + lτ • (g + τ • d) - w = (lτ * τ) • d := by
          dsimp only [w]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlτ, abs_of_pos hτ.1]
        have h1 : lτ * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.1.le
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg d)
        linarith
      have hmin_zw : dist a b ≤ dist z w :=
        hmin (show (z, w) ∈ poly.edgeSet ℝ j ×ˢ segment ℝ g x from ⟨hzE, hw_seg⟩)
      have hτd : τ * ‖d‖ < dist a b / 2 := by
        have h1 := mul_lt_mul_of_pos_right hτ.2 (norm_pos_iff.mpr hd)
        have hmul : dist a b / (2 * ‖d‖) * ‖d‖ = dist a b / 2 := by
          field_simp [(norm_pos_iff.mpr hd).ne']
        linarith
      linarith
    -- Subcase C0: `E_j` meets `openSegment ℝ g x` at a reflex endpoint `j` or `nextVertex j`.
    by_cases hopen_ref : (IsReflexVertex poly j ∧ poly j ∈ openSegment ℝ g x) ∨
        (IsReflexVertex poly (nextVertex j) ∧ poly (nextVertex j) ∈ openSegment ℝ g x)
    · refine ⟨1, one_pos, fun τ hτ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
      have hdet : orient x g (g + τ • d) ≠ 0 := by
        rw [horient_tri]; exact mul_ne_zero hτ.1.ne' hc_gx
      obtain ⟨_, _, h3⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT
      have hmul_pos : 0 < orient x g z * orient x g (g + τ • d) := by
        have h := mul_pos h3 (sq_pos_of_ne_zero hdet)
        have hsimp : orient x g z / orient x g (g + τ • d) * orient x g (g + τ • d) ^ 2 =
            orient x g z * orient x g (g + τ • d) := by field_simp [hdet]
        linarith
      rw [Polygon.edgeSet_eq_image_edgePath] at hzE
      obtain ⟨s, hsI, rfl⟩ := hzE
      have hl : poly.edgePath ℝ j s = (1 - s) • poly j + s • poly (nextVertex j) :=
        AffineMap.lineMap_apply_module _ _ _
      rcases hopen_ref with ⟨hr, hmem⟩ | ⟨hr, hmem⟩
      · have hsign := (hno_ref j hr hmem).2
        have hor0 : orient x g (poly j) = 0 := by
          obtain ⟨α, β, _, _, hαβ, hcomb⟩ := hmem
          rw [← hcomb]; simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have hα1 : α = 1 - β := by linarith
          rw [hα1]; ring
        have hor_z : orient x g (poly.edgePath ℝ j s) =
            -s * cross (x - g) (poly (nextVertex j) - poly j) := by
          have hsub : poly.edgePath ℝ j s - x =
              (poly j - x) + s • (poly (nextVertex j) - poly j) := by
            rw [hl]; module
          simp only [orient_eq_cross] at hor0 ⊢
          rw [hsub, cross_add_right, hor0, zero_add, cross_smul_right,
            show g - x = -(x - g) by abel, cross_neg_left]; ring
        have hor_t : orient x g (g + τ • d) = -τ * cross (x - g) d := by
          rw [horient_tri, show g - x = -(x - g) by abel, cross_neg_left]; ring
        rw [hor_z, hor_t] at hmul_pos
        have hprod : (-s * cross (x - g) (poly (nextVertex j) - poly j)) *
            (-τ * cross (x - g) d) =
            (s * τ) * (cross (x - g) d * cross (x - g) (poly (nextVertex j) - poly j)) := by ring
        rw [hprod] at hmul_pos
        have hnonpos : (s * τ) *
            (cross (x - g) d * cross (x - g) (poly (nextVertex j) - poly j)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsI.1 hτ.1.le) hsign
        linarith
      · have hsign := (hno_ref (nextVertex j) hr hmem).1
        rw [prevVertex_nextVertex] at hsign
        have hor0 : orient x g (poly (nextVertex j)) = 0 := by
          obtain ⟨α, β, _, _, hαβ, hcomb⟩ := hmem
          rw [← hcomb]; simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have hα1 : α = 1 - β := by linarith
          rw [hα1]; ring
        have hor_z : orient x g (poly.edgePath ℝ j s) =
            -(1 - s) * cross (x - g) (poly j - poly (nextVertex j)) := by
          have hsub : poly.edgePath ℝ j s - x =
              (poly (nextVertex j) - x) + (1 - s) • (poly j - poly (nextVertex j)) := by
            rw [hl]; module
          simp only [orient_eq_cross] at hor0 ⊢
          rw [hsub, cross_add_right, hor0, zero_add, cross_smul_right,
            show g - x = -(x - g) by abel, cross_neg_left]; ring
        have hor_t : orient x g (g + τ • d) = -τ * cross (x - g) d := by
          rw [horient_tri, show g - x = -(x - g) by abel, cross_neg_left]; ring
        rw [hor_z, hor_t] at hmul_pos
        have hprod : (-(1 - s) * cross (x - g) (poly j - poly (nextVertex j))) *
            (-τ * cross (x - g) d) =
            ((1 - s) * τ) *
              (cross (x - g) d * cross (x - g) (poly j - poly (nextVertex j))) := by ring
        rw [hprod] at hmul_pos
        have hnonpos : ((1 - s) * τ) *
            (cross (x - g) d * cross (x - g) (poly j - poly (nextVertex j))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hsI.2) hτ.1.le) hsign
        linarith
    -- Subcase C: `E_j` meets `segment ℝ g x` and is not collinear with `x - g`.
    have hnot_open : ∀ w ∈ poly.edgeSet ℝ j, w ∉ openSegment ℝ g x := by
      intro w hwE hwO
      by_cases hwv : w = poly j ∨ w = poly (nextVertex j)
      · rcases hwv with rfl | rfl
        · have hnr : ¬ IsReflexVertex poly j := fun hr => hopen_ref (Or.inl ⟨hr, hwO⟩)
          have hcol := nonReflex_notMem_openSegment_sees_unless_collinear hs hccw hsees j hnr hwO
          have h0j : orient x g (poly j) = 0 := by
            obtain ⟨α, β, _, _, hαβ, hcomb⟩ := hwO
            rw [← hcomb]; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            have hα1 : α = 1 - β := by linarith
            rw [hα1]; ring
          have h0n : orient x g (poly (nextVertex j)) = 0 := by
            have := hcol.2
            simp only [orient_eq_cross, cross_eq_re_im] at this ⊢
            simp only [Complex.sub_re, Complex.sub_im] at this ⊢
            linarith [this]
          exact hcol_j ⟨h0j, h0n⟩
        · have hnr : ¬ IsReflexVertex poly (nextVertex j) := fun hr =>
            hopen_ref (Or.inr ⟨hr, hwO⟩)
          have hcol := nonReflex_notMem_openSegment_sees_unless_collinear hs hccw hsees
            (nextVertex j) hnr hwO
          rw [prevVertex_nextVertex] at hcol
          have h0n : orient x g (poly (nextVertex j)) = 0 := by
            obtain ⟨α, β, _, _, hαβ, hcomb⟩ := hwO
            rw [← hcomb]; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            have hα1 : α = 1 - β := by linarith
            rw [hα1]; ring
          have h0j : orient x g (poly j) = 0 := by
            have := hcol.1
            simp only [orient_eq_cross, cross_eq_re_im] at this ⊢
            simp only [Complex.sub_re, Complex.sub_im] at this ⊢
            linarith [this]
          exact hcol_j ⟨h0j, h0n⟩
      · push Not at hwv
        rw [Polygon.edgeSet_eq_image_edgePath] at hwE
        obtain ⟨sj, hsjI, rfl⟩ := hwE
        have hsj0 : 0 < sj := lt_of_le_of_ne hsjI.1 fun h0 =>
          hwv.1 (by rw [← h0]; simp [Polygon.edgePath])
        have hsj1 : sj < 1 := lt_of_le_of_ne hsjI.2 fun h1 =>
          hwv.2 (by rw [h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
        have htjIoo : (j.val : ℝ) + sj ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1) :=
          ⟨by linarith, by linarith⟩
        have hbpj : poly.boundaryParam ((j.val : ℝ) + sj) = poly.edgePath ℝ j sj :=
          poly.boundaryParam_natCast_add j hsjI
        have hgw : Sees poly g (poly.edgePath ℝ j sj) :=
          sees_iff.mpr (((convex_segment g x).segment_subset (left_mem_segment ℝ g x)
            (openSegment_subset_segment ℝ g x hwO)).trans hsees.segment_subset)
        have hxw : Sees poly x (poly.edgePath ℝ j sj) :=
          sees_iff.mpr (((convex_segment g x).segment_subset (right_mem_segment ℝ g x)
            (openSegment_subset_segment ℝ g x hwO)).trans hsees.segment_subset)
        have hcg := sees_edgeInterior_implies_cross_nonneg hs hccw j htjIoo (hbpj ▸ hgw)
        have hcx := sees_edgeInterior_implies_cross_nonneg hs hccw j htjIoo (hbpj ▸ hxw)
        obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hwO
        set dj := poly (nextVertex j) - poly j
        have hcw : cross dj (poly.edgePath ℝ j sj - poly j) = 0 := by
          have hl : poly.edgePath ℝ j sj = (1 - sj) • poly j + sj • poly (nextVertex j) :=
            AffineMap.lineMap_apply_module _ _ _
          rw [hl]
          have : (1 - sj) • poly j + sj • poly (nextVertex j) - poly j = sj • dj := by
            dsimp only [dj]; module
          rw [this, cross_smul_right, cross_self, mul_zero]
        have hlin : α * cross dj (g - poly j) + β * cross dj (x - poly j) = 0 := by
          have hsub : poly.edgePath ℝ j sj - poly j = α • (g - poly j) + β • (x - poly j) := by
            rw [← hcomb]
            have : α • g + β • x - poly j = α • g + β • x - (α + β) • poly j := by
              rw [hαβ, one_smul]
            rw [this]; module
          rw [hsub, cross_add_right, cross_smul_right, cross_smul_right] at hcw
          exact hcw
        have hcg0 : cross dj (g - poly j) = 0 := by nlinarith
        have hcx0 : cross dj (x - poly j) = 0 := by nlinarith
        have hdj_ne : dj ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges j).symm
        have hxg_par : ∀ p : ℂ, cross dj (p - poly j) = 0 → orient x g p = 0 := fun p hp => by
          simp only [orient_eq_cross]; simp only [cross_eq_re_im] at hp hcg0 hcx0 ⊢
          by_cases hre : dj.re ≠ 0
          · apply mul_left_cancel₀ hre
            simp only [Complex.sub_re, Complex.sub_im, mul_zero] at hp hcg0 hcx0 ⊢
            linear_combination (g.re - x.re) * (hp - hcx0) - (p.re - x.re) * (hcg0 - hcx0)
          · push Not at hre
            have him : dj.im ≠ 0 := fun him => hdj_ne (Complex.ext hre him)
            apply mul_left_cancel₀ him
            simp only [Complex.sub_re, Complex.sub_im, mul_zero] at hp hcg0 hcx0 ⊢
            linear_combination (g.im - x.im) * (hp - hcx0) - (p.im - x.im) * (hcg0 - hcx0)
        exact hcol_j ⟨hxg_par (poly j) (by simp), hxg_par (poly (nextVertex j)) (by simp [dj])⟩
    have hmeet_gx : x ∈ poly.edgeSet ℝ j ∨ g ∈ poly.edgeSet ℝ j := by
      rw [Set.not_disjoint_iff] at hdisj_gx
      obtain ⟨w, hwE, hwS⟩ := hdisj_gx
      rcases (show w ∈ openSegment ℝ g x ∨ w = g ∨ w = x by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hwS
        rcases eq_or_lt_of_le ha with rfl | ha'
        · right; right
          have hb1 : b = 1 := by linarith
          rw [hb1]; simp
        rcases eq_or_lt_of_le hb with rfl | hb'
        · right; left
          have ha1 : a = 1 := by linarith
          rw [ha1]; simp
        left; exact ⟨a, b, ha', hb', hab, rfl⟩) with hopen | rfl | rfl
      · exact False.elim (hnot_open w hwE hopen)
      · exact Or.inr hwE
      · exact Or.inl hwE
    set dj := poly (nextVertex j) - poly j
    rcases hmeet_gx with hxE | hgE
    · -- Subcase C1: `x ∈ E_j`, not collinear with `g - x`.
      have hcross_dj : cross (g - x) dj ≠ 0 := by
        intro h0
        apply hcol_j
        rw [Polygon.edgeSet_eq_image_edgePath] at hxE
        obtain ⟨sx, _, hsx⟩ := hxE
        have hl : poly.edgePath ℝ j sx = poly j + sx • dj := by
          have := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) sx
          change poly.edgePath ℝ j sx = _ at this ⊢; rw [this]; dsimp only [dj]; module
        have hx_eq : x = poly j + sx • dj := (hl.symm.trans hsx).symm
        constructor
        · simp only [orient_eq_cross]
          have : poly j - x = (-sx) • dj := by rw [hx_eq]; module
          rw [this, cross_smul_right, h0, mul_zero]
        · simp only [orient_eq_cross]
          have : poly (nextVertex j) - x = (1 - sx) • dj := by rw [hx_eq]; dsimp only [dj]; module
          rw [this, cross_smul_right, h0, mul_zero]
      set τj := |cross (g - x) dj| / (|cross dj d| + 1)
      have hτj : 0 < τj := div_pos (abs_pos.mpr hcross_dj) (by positivity)
      refine ⟨τj, hτj, fun τ hτ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
      have hdet : orient x g (g + τ • d) ≠ 0 := by
        rw [horient_tri]; exact mul_ne_zero hτ.1.ne' hc_gx
      obtain ⟨_, h2, h3⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT
      rw [Polygon.edgeSet_eq_image_edgePath] at hxE hzE
      obtain ⟨sx, _, hsx⟩ := hxE
      obtain ⟨sz, _, hsz⟩ := hzE
      have hl : ∀ s : ℝ, poly.edgePath ℝ j s = poly j + s • dj := fun s => by
        have := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) s
        change poly.edgePath ℝ j s = _ at this ⊢; rw [this]; dsimp only [dj]; module
      have hzx : z - x = (sz - sx) • dj := by
        rw [← hsz, ← hsx, hl sz, hl sx]; module
      have hdet_pos : 0 < cross (g - x) d * orient x g (g + τ • d) := by
        rw [horient_tri]; nlinarith [sq_pos_of_ne_zero hc_gx, hτ.1]
      have h3_pos : 0 < cross (g - x) d * orient x g z := by
        have hmul := mul_pos h3 (mul_pos hτ.1 (sq_pos_of_ne_zero hc_gx))
        have heq : orient x g z / orient x g (g + τ • d) * (τ * cross (g - x) d ^ 2) =
            cross (g - x) d * orient x g z := by
          rw [horient_tri]; field_simp [hτ.1.ne', hc_gx]
        linarith
      have h2_pos : 0 < cross (g - x) d * orient x z (g + τ • d) := by
        have hmul := mul_pos h2 (mul_pos hτ.1 (sq_pos_of_ne_zero hc_gx))
        have heq : orient x z (g + τ • d) / orient x g (g + τ • d) * (τ * cross (g - x) d ^ 2) =
            cross (g - x) d * orient x z (g + τ • d) := by
          rw [horient_tri]; field_simp [hτ.1.ne', hc_gx]
        linarith
      have h3_eval : cross (g - x) d * orient x g z =
          (sz - sx) * (cross (g - x) d * cross (g - x) dj) := by
        simp only [orient_eq_cross]; rw [hzx, cross_smul_right]; ring
      have h2_eval : cross (g - x) d * orient x z (g + τ • d) =
          (sz - sx) * (-(cross (g - x) d * cross (g - x) dj) +
            cross (g - x) d * (τ * cross dj d)) := by
        simp only [orient_eq_cross]
        have h1 : g + τ • d - x = (g - x) + τ • d := by abel
        rw [hzx, h1, cross_smul_left, cross_add_right, cross_smul_right,
          cross_antisymm dj (g - x)]
        ring
      rw [h3_eval] at h3_pos; rw [h2_eval] at h2_pos
      have hbound : |τ * cross dj d| < |cross (g - x) dj| := by
        rw [abs_mul, abs_of_pos hτ.1]
        have hlt := mul_lt_mul_of_pos_right hτ.2 (show 0 < |cross dj d| + 1 by positivity)
        have hmul : τj * (|cross dj d| + 1) = |cross (g - x) dj| := by
          dsimp only [τj]; field_simp [(show (|cross dj d| + 1 : ℝ) ≠ 0 by positivity)]
        nlinarith [abs_nonneg (cross dj d)]
      have hbound2 : |cross (g - x) d * (τ * cross dj d)| <
          |cross (g - x) d * cross (g - x) dj| := by
        rw [abs_mul (cross (g - x) d) (τ * cross dj d),
          abs_mul (cross (g - x) d) (cross (g - x) dj)]
        exact mul_lt_mul_of_pos_left hbound (abs_pos.mpr hc_gx)
      have hsz_ne : sz - sx ≠ 0 := fun h0 => by rw [h0, zero_mul] at h3_pos; linarith
      have h1a := le_abs_self (cross (g - x) d * (τ * cross dj d))
      have h1b := neg_abs_le (cross (g - x) d * (τ * cross dj d))
      rcases lt_or_gt_of_ne hsz_ne with hlt | hgt
      · have hc_neg : cross (g - x) d * cross (g - x) dj < 0 := by nlinarith
        have := abs_of_neg hc_neg
        nlinarith
      · have hc_pos : 0 < cross (g - x) d * cross (g - x) dj := by nlinarith
        have := abs_of_pos hc_pos
        nlinarith
    · -- Subcase C2: `g ∈ E_j` (open interior of `E_j` since `g` is not a vertex!).
      refine ⟨τ₀, hτ₀, fun τ hτ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
      have hdet : orient x g (g + τ • d) ≠ 0 := by
        rw [horient_tri]; exact mul_ne_zero hτ.1.ne' hc_gx
      rw [Polygon.edgeSet_eq_image_edgePath] at hgE
      obtain ⟨sg, hsgI, hsg⟩ := hgE
      have hsg0 : 0 < sg := lt_of_le_of_ne hsgI.1 fun h0 =>
        hg_nv j (by rw [← hsg, ← h0]; simp [Polygon.edgePath])
      have hsg1 : sg < 1 := lt_of_le_of_ne hsgI.2 fun h1 =>
        hg_nv (nextVertex j) (by rw [← hsg, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
      have htgIoo : (j.val : ℝ) + sg ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1) :=
        ⟨by linarith, by linarith⟩
      have hbpg : poly.boundaryParam ((j.val : ℝ) + sg) = g :=
        (poly.boundaryParam_natCast_add j hsgI).trans hsg
      have hcx_nn : 0 ≤ cross dj (x - poly j) :=
        sees_edgeInterior_implies_cross_nonneg hs hccw j htgIoo (hbpg ▸ hsees.symm)
      have hcd_nn : 0 ≤ cross dj (g + τ • d - poly j) := by
        have hsee_gd : Sees poly (g + τ • d) (poly.boundaryParam ((j.val : ℝ) + sg)) := by
          rw [hbpg]
          refine sees_iff.mpr fun w hw => ?_
          rw [segment_symm, segment_eq_image'] at hw
          obtain ⟨t, ht, rfl⟩ := hw
          dsimp only
          have : g + t • (g + τ • d - g) = g + (t * τ) • d := by module
          rw [this]
          exact hray (t * τ) ⟨mul_nonneg ht.1 hτ.1.le,
            le_trans (mul_le_of_le_one_left hτ.1.le ht.2) hτ.2.le⟩
        exact sees_edgeInterior_implies_cross_nonneg hs hccw j htgIoo hsee_gd
      have hgj_zero : cross dj (g - poly j) = 0 := by
        rw [← hsg]
        have hl : poly.edgePath ℝ j sg = (1 - sg) • poly j + sg • poly (nextVertex j) :=
          AffineMap.lineMap_apply_module _ _ _
        rw [hl]
        have : (1 - sg) • poly j + sg • poly (nextVertex j) - poly j = sg • dj := by
          dsimp only [dj]; module
        rw [this, cross_smul_right, cross_self, mul_zero]
      have hcx_pos : 0 < cross dj (x - g) := by
        have hsub : x - g = (x - poly j) - (g - poly j) := by abel
        rw [hsub, cross_sub_right, hgj_zero, sub_zero]
        refine lt_of_le_of_ne hcx_nn fun h0 => hcol_j ?_
        have hdj_ne : dj ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges j).symm
        have hxg_par : ∀ p : ℂ, cross dj (p - poly j) = 0 → orient x g p = 0 := fun p hp => by
          simp only [orient_eq_cross]; simp only [cross_eq_re_im] at hp hgj_zero h0 ⊢
          by_cases hre : dj.re ≠ 0
          · apply mul_left_cancel₀ hre
            simp only [Complex.sub_re, Complex.sub_im, mul_zero] at hp hgj_zero h0 ⊢
            linear_combination (g.re - x.re) * (hp + h0) - (p.re - x.re) * (hgj_zero + h0)
          · push Not at hre
            have him : dj.im ≠ 0 := fun him => hdj_ne (Complex.ext hre him)
            apply mul_left_cancel₀ him
            simp only [Complex.sub_re, Complex.sub_im, mul_zero] at hp hgj_zero h0 ⊢
            linear_combination (g.im - x.im) * (hp + h0) - (p.im - x.im) * (hgj_zero + h0)
        exact ⟨hxg_par (poly j) (by simp), hxg_par (poly (nextVertex j)) (by simp [dj])⟩
      have hcd_nn' : 0 ≤ cross dj (τ • d) := by
        have hsub : τ • d = (g + τ • d - poly j) - (g - poly j) := by abel
        rw [hsub, cross_sub_right, hgj_zero, sub_zero]; exact hcd_nn
      obtain ⟨hlx_pos, _, hlτ_pos⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT
      obtain ⟨_, _, _, hsum_e, hcomb_e⟩ :=
        barycentric_of_mem_convexHull_triple hdet (interior_subset hzT)
      set c1 := orient z g (g + τ • d) / orient x g (g + τ • d)
      set c2 := orient x z (g + τ • d) / orient x g (g + τ • d)
      set c3 := orient x g z / orient x g (g + τ • d)
      have hz_sub : z - g = c1 • (x - g) + c3 • (τ • d) := by
        rw [← hcomb_e]
        have : c1 • x + c2 • g + c3 • (g + τ • d) - g =
            c1 • x + c2 • g + c3 • (g + τ • d) - (c1 + c2 + c3) • g := by rw [hsum_e, one_smul]
        rw [this]; module
      have hcz_pos : 0 < cross dj (z - g) := by
        rw [hz_sub, cross_add_right, cross_smul_right, cross_smul_right]
        exact add_pos_of_pos_of_nonneg (mul_pos hlx_pos hcx_pos) (mul_nonneg hlτ_pos.le hcd_nn')
      rw [Polygon.edgeSet_eq_image_edgePath] at hzE
      obtain ⟨sz, _, rfl⟩ := hzE
      have hcz_zero : cross dj (poly.edgePath ℝ j sz - g) = 0 := by
        have hl : ∀ s : ℝ, poly.edgePath ℝ j s = poly j + s • dj := fun s => by
          have := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) s
          change poly.edgePath ℝ j s = _ at this ⊢; rw [this]; dsimp only [dj]; module
        rw [← hsg, hl sz, hl sg]
        have : poly j + sz • dj - (poly j + sg • dj) = (sz - sg) • dj := by module
        rw [this, cross_smul_right, cross_self, mul_zero]
      linarith
  -- Pick a small `τ ∈ (0, min τ₀ τmin)` with `¬ Sees poly (g + τ • d) x`.
  choose τfun hτfun_pos hτfun_disj using hmiss_edge
  let τmin := (Finset.univ : Finset (Fin n)).inf' Finset.univ_nonempty τfun
  have hτmin_pos : 0 < τmin := by
    rw [Finset.lt_inf'_iff]; exact fun j _ => hτfun_pos j
  obtain ⟨τ, hτ, hnot_sees⟩ := hblk (min τ₀ τmin) (lt_min hτ₀ hτmin_pos)
  have hτ_le₀ : τ ≤ τ₀ := le_trans hτ.2.le (min_le_left _ _)
  have hdet : orient x g (g + τ • d) ≠ 0 := by
    simp only [orient_eq_cross]
    have h1 : g + τ • d - x = (g - x) + τ • d := by abel
    rw [h1, cross_add_right, cross_self, zero_add, cross_smul_right]
    have : g - x = -(x - g) := by abel
    rw [this, cross_neg_left]
    exact mul_ne_zero hτ.1.ne' (neg_ne_zero.mpr hcross_ne)
  have hT_disj : Disjoint (interior (convexHull ℝ ({x, g, g +
    τ • d} : Set ℂ))) (poly.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro z hzT hzbd
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzbd
    have hτ_ltj : τ < τfun j :=
      lt_of_lt_of_le (lt_of_lt_of_le hτ.2 (min_le_right _ _))
        (Finset.inf'_le τfun (Finset.mem_univ j))
    exact Set.disjoint_left.mp (hτfun_disj j τ ⟨hτ.1, hτ_ltj⟩) hzT hj
  -- Exhibit a point `z₀ ∈ interior (△ x g (g + τ • d)) ∩ polyInterior poly`.
  set wdir := (1 / 2 : ℝ) • (x - g) + (1 / 2 : ℝ) • (τ • d)
  have hwdir_ne : wdir ≠ 0 := by
    intro h0
    have h1 : cross (x - g) wdir = 0 := by rw [h0, cross_zero_right]
    dsimp only [wdir] at h1
    rw [cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add, cross_smul_right,
      cross_smul_right] at h1
    have : (1 / 2 : ℝ) * (τ * cross (x - g) d) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero hτ.1.ne' hcross_ne)
    exact this h1
  have hz_int : ∀ s ∈ Ioo (0 : ℝ) 1,
      g + s • wdir ∈ interior (convexHull ℝ ({x, g, g + τ • d} : Set ℂ)) := fun s hsI => by
    rw [mem_interior_convexHull_triple_iff hdet]
    have hrew : g + s • wdir = (s / 2) • x + (1 - s) • g + (s / 2) • (g + τ • d) := by
      dsimp only [wdir]; module
    have ho1 : orient (g + s • wdir) g (g + τ • d) = (s / 2) * orient x g (g + τ • d) := by
      rw [hrew]; simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    have ho2 : orient x (g + s • wdir) (g + τ • d) = (1 - s) * orient x g (g + τ • d) := by
      rw [hrew]; simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    have ho3 : orient x g (g + s • wdir) = (s / 2) * orient x g (g + τ • d) := by
      rw [hrew]; simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [ho1, ho2, ho3, mul_div_cancel_right₀ _ hdet, mul_div_cancel_right₀ _ hdet]
    exact ⟨by linarith [hsI.1], by linarith [hsI.2], by linarith [hsI.1]⟩
  have hex_z₀ : ∃ z₀ ∈ interior (convexHull ℝ ({x, g, g +
    τ • d} : Set ℂ)), z₀ ∈ polyRegion poly := by
    by_cases hg_bd : g ∈ poly.boundary ℝ
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hg_bd
      rw [Polygon.edgeSet_eq_image_edgePath] at hj
      obtain ⟨sg, hsgI, hsg⟩ := hj
      have hsg0 : 0 < sg := lt_of_le_of_ne hsgI.1 fun h0 =>
        hg_nv j (by rw [← hsg, ← h0]; simp [Polygon.edgePath])
      have hsg1 : sg < 1 := lt_of_le_of_ne hsgI.2 fun h1 =>
        hg_nv (nextVertex j) (by rw [← hsg, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
      have htgIoo : (j.val : ℝ) + sg ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1) :=
        ⟨by linarith, by linarith⟩
      have hbpg : poly.boundaryParam ((j.val : ℝ) + sg) = g :=
        (poly.boundaryParam_natCast_add j hsgI).trans hsg
      obtain ⟨ρ, hρ, hleft, _⟩ := exists_ball_edge_halfdisks hs hccw j htgIoo
      rw [hbpg] at hleft
      set dj := poly (nextVertex j) - poly j
      have hgj_zero : cross dj (g - poly j) = 0 := by
        rw [← hsg]
        have hl : poly.edgePath ℝ j sg = (1 - sg) • poly j + sg • poly (nextVertex j) :=
          AffineMap.lineMap_apply_module _ _ _
        rw [hl]
        have : (1 - sg) • poly j + sg • poly (nextVertex j) - poly j = sg • dj := by
          dsimp only [dj]; module
        rw [this, cross_smul_right, cross_self, mul_zero]
      have hcx_nn : 0 ≤ cross dj (x - g) := by
        have h1 := sees_edgeInterior_implies_cross_nonneg hs hccw j htgIoo (hbpg ▸ hsees.symm)
        have hsub : x - g = (x - poly j) - (g - poly j) := by abel
        rw [hsub, cross_sub_right, hgj_zero, sub_zero]; exact h1
      have hcd_nn : 0 ≤ cross dj (τ • d) := by
        have h1 : Sees poly (g + τ • d) (poly.boundaryParam ((j.val : ℝ) + sg)) := by
          rw [hbpg]
          refine sees_iff.mpr fun w hw => ?_
          rw [segment_symm, segment_eq_image'] at hw
          obtain ⟨t, ht, rfl⟩ := hw
          dsimp only
          have : g + t • (g + τ • d - g) = g + (t * τ) • d := by module
          rw [this]
          exact hray (t * τ) ⟨mul_nonneg ht.1 hτ.1.le,
            le_trans (mul_le_of_le_one_left hτ.1.le ht.2) hτ_le₀⟩
        have h2 := sees_edgeInterior_implies_cross_nonneg hs hccw j htgIoo h1
        have hsub : τ • d = (g + τ • d - poly j) - (g - poly j) := by abel
        rw [hsub, cross_sub_right, hgj_zero, sub_zero]; exact h2
      have hwdir_pos : 0 < cross dj wdir := by
        dsimp only [wdir]; rw [cross_add_right, cross_smul_right, cross_smul_right]
        by_contra hle; push Not at hle
        have hx0 : cross dj (x - g) = 0 := by linarith
        have hd0 : cross dj (τ • d) = 0 := by linarith
        rw [cross_smul_right] at hd0
        have hd0' : cross dj d = 0 := (mul_eq_zero.mp hd0).resolve_left hτ.1.ne'
        have hdj_ne : dj ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges j).symm
        apply hcross_ne
        by_cases hre : dj.re ≠ 0
        · apply mul_left_cancel₀ hre
          simp only [cross_eq_re_im] at hx0 hd0' ⊢; rw [mul_zero]
          linear_combination (x - g).re * hd0' - d.re * hx0
        · push Not at hre
          have him : dj.im ≠ 0 := fun him => hdj_ne (Complex.ext hre him)
          apply mul_left_cancel₀ him
          simp only [cross_eq_re_im] at hx0 hd0' ⊢; rw [mul_zero]
          linear_combination (x - g).im * hd0' - d.im * hx0
      set s := min (1 / 2 : ℝ) (ρ / (2 * ‖wdir‖))
      have hsI : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_min (by norm_num) (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hwdir_ne))),
         lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
      refine ⟨g + s • wdir, hz_int s hsI, ?_⟩
      have hball : g + s • wdir ∈ Metric.ball g ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hsI.1]
        have h1 : s ≤ ρ / (2 * ‖wdir‖) := min_le_right _ _
        have hmul : ρ / (2 * ‖wdir‖) * ‖wdir‖ = ρ / 2 := by
          field_simp [(norm_pos_iff.mpr hwdir_ne).ne']
        have := (mul_le_mul_of_nonneg_right h1 (norm_nonneg wdir)).trans hmul.le
        linarith
      have hpos_dj : 0 < cross dj (g + s • wdir - poly j) := by
        have hsub : g + s • wdir - poly j = (g - poly j) + s • wdir := by abel
        rw [hsub, cross_add_right, hgj_zero, zero_add, cross_smul_right]
        exact mul_pos hsI.1 hwdir_pos
      have hint := hleft ⟨hball, hpos_dj⟩
      rw [polyInterior_eq] at hint; exact interior_subset hint
    · have hg_int : g ∈ polyInterior poly := by
        rw [polyInterior_eq_sdiff hs]; exact ⟨hsees.left_mem, hg_bd⟩
      rw [polyInterior_eq] at hg_int
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior g hg_int
      set s := min (1 / 2 : ℝ) (ρ / (2 * ‖wdir‖))
      have hsI : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_min (by norm_num) (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hwdir_ne))),
         lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
      refine ⟨g + s • wdir, hz_int s hsI, interior_subset (hball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hsI.1]
      have h1 : s ≤ ρ / (2 * ‖wdir‖) := min_le_right _ _
      have hmul : ρ / (2 * ‖wdir‖) * ‖wdir‖ = ρ / 2 := by
        field_simp [(norm_pos_iff.mpr hwdir_ne).ne']
      have := (mul_le_mul_of_nonneg_right h1 (norm_nonneg wdir)).trans hmul.le
      linarith
  obtain ⟨z₀, hz₀_int, hz₀_in⟩ := hex_z₀
  have hint_sub : interior (convexHull ℝ ({x, g, g + τ • d} : Set ℂ)) ⊆ polyRegion poly := by
    rw [polyRegion_eq]
    exact (convex_convexHull ℝ _).interior.isPreconnected.subset_filledHull hT_disj
      ⟨z₀, hz₀_int, by rwa [← polyRegion_eq]⟩
  have htri_sub : convexHull ℝ ({x, g, g + τ • d} : Set ℂ) ⊆ polyRegion poly :=
    (convexHull_triple_subset_closure_interior hdet).trans
      ((isClosed_polyRegion hs).closure_subset_iff.mpr hint_sub)
  refine hnot_sees (sees_iff.mpr (((convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))).trans htri_sub))

/-- **Master visibility-perturbation theorem**: corollary of
`exists_blocking_reflex_on_openSegment_of_not_sees_ray` omitting the halfplane sign. -/
theorem exists_reflex_on_openSegment_of_not_sees_ray {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g x d : ℂ} (hsees : Sees poly g x) (hgx : g ≠ x) (hd : d ≠ 0)
    (hg_nv : ∀ i : Fin n, g ≠ poly i)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hray : ∀ τ ∈ Icc (0 : ℝ) τ₀, g + τ • d ∈ polyRegion poly)
    (hblk : ∀ ε > 0, ∃ τ ∈ Ioo (0 : ℝ) ε, ¬ Sees poly (g + τ • d) x) :
    cross (x - g) d ≠ 0 ∧
      ∃ r : Fin n, IsReflexVertex poly r ∧ poly r ∈ openSegment ℝ g x := by
  obtain ⟨hc, r, hr, hmem, _⟩ :=
    exists_blocking_reflex_on_openSegment_of_not_sees_ray hs hccw hsees hgx hd hg_nv hτ₀ hray hblk
  exact ⟨hc, r, hr, hmem⟩

/-- Contrapositive of `exists_blocking_reflex_on_openSegment_of_not_sees_ray`: if no reflex vertex
on `openSegment ℝ g x` has an incident edge strictly on the `+d`-side of line `g ↔ x`, then
`g + τ • d` continues to see `x` for all sufficiently small `τ ∈ [0, τ₁]`. -/
theorem eventually_sees_ray_of_no_blocking_reflex {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g x d : ℂ} (hsees : Sees poly g x) (hg_nv : ∀ i : Fin n, g ≠ poly i)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hray : ∀ τ ∈ Icc (0 : ℝ) τ₀, g + τ • d ∈ polyRegion poly)
    (hno : g ≠ x → cross (x - g) d ≠ 0 → ∀ r : Fin n, IsReflexVertex poly r →
      poly r ∈ openSegment ℝ g x →
      cross (x - g) d * cross (x - g) (poly (prevVertex r) - poly r) ≤ 0 ∧
      cross (x - g) d * cross (x - g) (poly (nextVertex r) - poly r) ≤ 0) :
    ∃ τ₁ > 0, τ₁ ≤ τ₀ ∧ ∀ τ ∈ Icc (0 : ℝ) τ₁, Sees poly (g + τ • d) x := by
  by_cases hgx : g = x
  · subst hgx
    refine ⟨τ₀, hτ₀, le_rfl, fun τ hτ => sees_iff.mpr fun z hz => ?_⟩
    rw [segment_symm, segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz; dsimp only
    have hrew : g + t • (g + τ • d - g) = g + (t * τ) • d := by module
    rw [hrew]
    exact hray (t * τ) ⟨mul_nonneg ht.1 hτ.1, le_trans (mul_le_of_le_one_left hτ.1 ht.2) hτ.2⟩
  by_cases hd : d = 0
  · subst hd
    refine ⟨τ₀, hτ₀, le_rfl, fun τ _ => by simpa using hsees⟩
  by_contra hnot
  push Not at hnot
  have hblk : ∀ ε > 0, ∃ τ ∈ Ioo (0 : ℝ) ε, ¬ Sees poly (g + τ • d) x := fun ε hε => by
    obtain ⟨τ, hτI, hns⟩ := hnot (min (ε / 2) τ₀) (lt_min (half_pos hε) hτ₀) (min_le_right _ _)
    have hτpos : 0 < τ := lt_of_le_of_ne hτI.1 fun h0 => hns (by simpa [← h0] using hsees)
    exact ⟨τ, ⟨hτpos, lt_of_le_of_lt hτI.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))⟩,
      hns⟩
  obtain ⟨hc, r, hr, hmem, hpos⟩ :=
    exists_blocking_reflex_on_openSegment_of_not_sees_ray hs hccw hsees hgx hd hg_nv hτ₀ hray hblk
  have hle := hno hgx hc r hr hmem
  rcases hpos with h1 | h2 <;> linarith [hle.1, hle.2]

/-- Uniform ray-visibility preservation for a finite set of checkpoints `F : Finset ℂ`. -/
theorem eventually_sees_finset_ray_of_no_blocking_reflex {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g d : ℂ} (hg_nv : ∀ i : Fin n, g ≠ poly i)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hray : ∀ τ ∈ Icc (0 : ℝ) τ₀, g + τ • d ∈ polyRegion poly)
    (F : Finset ℂ) (hsees : ∀ x ∈ F, Sees poly g x)
    (hno : ∀ x ∈ F, g ≠ x → cross (x - g) d ≠ 0 → ∀ r : Fin n, IsReflexVertex poly r →
      poly r ∈ openSegment ℝ g x →
      cross (x - g) d * cross (x - g) (poly (prevVertex r) - poly r) ≤ 0 ∧
      cross (x - g) d * cross (x - g) (poly (nextVertex r) - poly r) ≤ 0) :
    ∃ τ₁ > 0, τ₁ ≤ τ₀ ∧ ∀ τ ∈ Icc (0 : ℝ) τ₁, ∀ x ∈ F, Sees poly (g + τ • d) x := by
  by_cases hF : F.Nonempty
  · have hex : ∀ x : F, ∃ τx > 0, τx ≤ τ₀ ∧ ∀ τ ∈ Icc (0 : ℝ) τx, Sees poly (g + τ • d) x.1 :=
      fun x => eventually_sees_ray_of_no_blocking_reflex hs hccw (hsees x.1 x.2) hg_nv hτ₀ hray
        (hno x.1 x.2)
    choose τfun hτpos hτle hτsees using hex
    have huniv : (Finset.univ : Finset F).Nonempty := by
      obtain ⟨x, hx⟩ := hF; exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    set τ₁ := (Finset.univ : Finset F).inf' huniv τfun
    have hτ₁_pos : 0 < τ₁ := by rw [Finset.lt_inf'_iff]; exact fun x _ => hτpos x
    have hτ₁_le : τ₁ ≤ τ₀ := by
      obtain ⟨x, _⟩ := huniv
      exact le_trans (Finset.inf'_le τfun (Finset.mem_univ x)) (hτle x)
    refine ⟨τ₁, hτ₁_pos, hτ₁_le, fun τ hτ x hx => ?_⟩
    exact hτsees ⟨x, hx⟩ τ ⟨hτ.1, le_trans hτ.2 (Finset.inf'_le τfun (Finset.mem_univ ⟨x, hx⟩))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF; exact ⟨τ₀, hτ₀, le_rfl, fun _ _ _ hx => absurd hx (Finset.notMem_empty _)⟩

end Papers.arxiv_2412_15053
