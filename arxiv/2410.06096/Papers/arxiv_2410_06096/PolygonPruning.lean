module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko,
   "Stability of reverse isoperimetric inequalities in the plane: Area, Cheeger, and inradius",
   arXiv:2410.06096, https://arxiv.org/abs/2410.06096, DOI: https://doi.org/10.1112/blms.70292.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06096.Defs
public import PaperLib.Geometry.Convex.InnerParallel.ConvexCap

/-!
# Disk Pruning of Planar $1$-Convex Polygons and Sharp Chord-Arc Hausdorff Excess

Removal of the touching-inball assumption in the planar reverse inradius stability argument via
non-touching disk pruning, the sharp Euclidean chord-arc Hausdorff--length inequality ($C = 0$)
together with a smooth $C^{1,1}$ stadium counterexample refuting any positive multiplicative factor
$C > 0$, and the global Hausdorff proximity bound between a $1$-convex polygon and its pruned
counterpart, verified under standard Lean axioms.

## Main declarations

- Touching-disk pruning and quotient monotonicity: `touching_pruned_polytope_of_centers`,
  `exists_touching_pruned_polytope`, `pruned_polytope_strict_witness`.
- Repaired planar chord-arc excess ($C = 0$) and smooth stadium counterexample:
  `burago_zalgaller_planar_arc_excess`, `planar_arc_hausdorffDist_le_pi_sqrt_two`,
  `planar_stadium_isosceles_counterexample`, `not_burago_zalgaller_pos_const_planar`.
- Global Hausdorff excess of nested planar convex bodies and pruned $1$-convex polygons:
  `hausdorffDist_subset_convex_le_of_perimeter_diff`,
  `pruned_polytope_perimeter_and_hausdorff_estimates`.

## Source correspondence

- `Stability_Lambda_convex_final.tex`: Section 4.3 (lines 905–978),
  including `\eqref{Eq:InitialConstruction}` (lines 908–919), `\eqref{Eq:Est}` and
  `\eqref{Eq:Starting}` (lines 920–935), `\eqref{Eq:Goal}` and `\eqref{Eq:Goal2}` (lines 936–953,
  969–977), and Lemma 4.4 (lines 957–968; see `README.md` under `## Formalization Notes` for the
  Euclidean $C = 0$ specialization and smooth stadium counterexample to $C > 0$).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2410_06096

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ### 1. Disk-Pruning Construction and Quotient Monotonicity -/

private lemma dist_le_sub_of_closedBall_subset {o z : E₂} {r R : ℝ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.closedBall o r ⊆ Metric.closedBall z R) : dist z o ≤ R - r := by
  by_cases hoz : o = z
  · subst hoz; rw [dist_self]; linarith
  · let u : E₂ := ‖o - z‖⁻¹ • (o - z)
    have hnorm_pos : 0 < ‖o - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hoz)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hy_R : dist (o + r • u) z ≤ R := mem_closedBall.mp (hsub (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr0.le, hu_norm, mul_one]))
    rw [dist_eq_norm, show o + r • u - z = (‖o - z‖ + r) • u by
      dsimp only [u]; rw [add_smul, smul_inv_smul₀ hnorm_pos.ne']; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one] at hy_R
    rw [dist_comm, dist_eq_norm]; linarith
private lemma bddAbove_inscribed_radii {K : Set E₂} (hKb : Bornology.IsBounded K) :
    BddAbove {s : ℝ | 0 ≤ s ∧ ∃ y : E₂, Metric.closedBall y s ⊆ K} := by
  let e₀ : E₂ := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨Metric.diam K, fun s ⟨hs0, y, hy⟩ ↦ ?_⟩
  have hd : dist (y + s • e₀) y = s := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0, he₀, mul_one]
  exact hd ▸ Metric.dist_le_diam_of_mem hKb
    (hy (by rw [mem_closedBall, hd])) (hy (Metric.mem_closedBall_self hs0))
private lemma le_inradius_of_closedBall_subset {K : Set E₂} (hKb : Bornology.IsBounded K)
    {x : E₂} {ρ : ℝ} (hρ : 0 ≤ ρ) (hsub : Metric.closedBall x ρ ⊆ K) :
    ρ ≤ SpaceForm.inradius K := by
  rw [SpaceForm.inradius_def]; exact le_csSup (bddAbove_inscribed_radii hKb) ⟨hρ, x, hsub⟩
private lemma exists_slack_of_nonTouching (Z_non : Finset E₂) {o : E₂} {r : ℝ} (hr_lt : r < 1)
    (hZ_lt : ∀ z ∈ Z_non, dist z o < 1 - r) :
    ∃ δ₀ > 0, ∀ z ∈ Z_non, dist z o ≤ 1 - r - 2 * δ₀ := by
  classical
  by_cases hne : Z_non.Nonempty
  · let gaps : Finset ℝ := Z_non.image (fun z ↦ (1 - r - dist z o) / 2)
    let δ₀ : ℝ := gaps.min' (hne.image _)
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_min'_iff _ _).mpr fun g hg ↦ by
      rcases Finset.mem_image.mp hg with ⟨z, hz, rfl⟩; linarith [hZ_lt z hz]
    exact ⟨δ₀, hδ₀_pos, fun z hz ↦ by
      linarith [Finset.min'_le gaps _ (Finset.mem_image_of_mem _ hz)]⟩
  · exact ⟨(1 - r) / 2, by linarith, fun z hz ↦ False.elim (hne ⟨z, hz⟩)⟩
private lemma closedBall_subset_nonTouching_of_slack {Z_non : Finset E₂} {o o' : E₂} {r r' δ₀ : ℝ}
    (hslack : ∀ z ∈ Z_non, dist z o ≤ 1 - r - 2 * δ₀) (hoo' : dist o' o ≤ δ₀)
    (hr' : r' ≤ r + δ₀) :
    ∀ z ∈ Z_non, Metric.closedBall o' r' ⊆ Metric.closedBall z 1 := fun z hz x hx ↦ by
  rw [mem_closedBall] at hx ⊢
  linarith [dist_triangle x o' z, dist_triangle o' o z, dist_comm o z, hslack z hz]
private lemma frontier_lt_of_subset_ne_convex {K K_tilde : Set E₂} (hKc : IsCompact K)
    (hK_conv : Convex ℝ K) (hKi : (interior K).Nonempty) (hKtc : IsCompact K_tilde)
    (hKt_conv : Convex ℝ K_tilde) (hsub : K ⊆ K_tilde) (hne : K ≠ K_tilde) :
    (μHE[1] (frontier K)).toReal < (μHE[1] (frontier K_tilde)).toReal := by
  have hKne : K.Nonempty := hKi.mono interior_subset
  let D : ConvexBody E₂ := ⟨K, hK_conv, hKc, hKne⟩
  let D_tilde : ConvexBody E₂ := ⟨K_tilde, hKt_conv, hKtc, hKne.mono hsub⟩
  obtain ⟨q, hqKt, hq_notK⟩ := Set.not_subset.mp fun hrev ↦ hne (Subset.antisymm hsub hrev)
  have hd_pos : 0 < Metric.infDist q K :=
    (Metric.infDist_pos_iff_notMem_closure hKne).mp (by rwa [hKc.isClosed.closure_eq])
  have hjoin_le := ConvexBody.planarCauchyPerimeter_mono (B := D_tilde)
    (ConvexBody.convexJoin_le (A := D) (B := ConvexBody.singleton q) hsub fun z hz ↦ by
      rw [ConvexBody.mem_singleton] at hz; exact hz ▸ hqKt)
  have hinc := D.planarCauchyPerimeter_convexHull_insert_sub_ge q
  have hPK_eq := D.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hKi
  have hPKt_eq :=
    D_tilde.planarCauchyPerimeter_eq_frontier_of_nonempty_interior (hKi.mono (interior_mono hsub))
  have h4d2_pos : 0 < 4 * Metric.infDist q K ^ 2 := mul_pos zero_lt_four (sq_pos_of_pos hd_pos)
  have hstrict : D.planarCauchyPerimeter / 2 <
      Real.sqrt ((D.planarCauchyPerimeter / 2) ^ 2 + 4 * Metric.infDist q K ^ 2) :=
    (Real.sqrt_sq (div_nonneg D.planarCauchyPerimeter_nonneg zero_le_two)).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
  change _ ≤ _ - D.planarCauchyPerimeter at hinc
  rw [ConvexBody.coe_mk] at hinc hPK_eq hPKt_eq
  linarith

/-- **Explicit Center-Level Disk Pruning of a Planar $1$-Convex Polygon.**
Retaining from `K = ⋂ z ∈ Z, closedBall z 1` (`inradius K < 1`) only the centers touching an
inscribed disk `closedBall o (inradius K) ⊆ K` produces a touching $1$-convex polygon `K_tilde`
with the same inradius, nondecreasing perimeter, and nonincreasing lens quotient (strictly when
`K ≠ K_tilde`). -/
theorem touching_pruned_polytope_of_centers {Z : Finset E₂} {K : Set E₂}
    (hK_body : Convex.IsLambdaConvexBody 1 K) (hK_inter : K = ⋂ z ∈ Z, Metric.closedBall z 1)
    (hr_lt : SpaceForm.inradius K < 1) {o : E₂}
    (hball : Metric.closedBall o (SpaceForm.inradius K) ⊆ K) :
    let K_tilde : Set E₂ :=
      ⋂ (z ∈ Z) (_ : dist z o = 1 - SpaceForm.inradius K), Metric.closedBall z 1
    (∃ U : Finset S₁, U.Nonempty ∧
      K_tilde = ⋂ u ∈ U, Metric.closedBall (o - (1 - SpaceForm.inradius K) • (u : E₂)) 1) ∧
      K ⊆ K_tilde ∧ Convex.IsLambdaPolytope 1 K_tilde ∧
      SpaceForm.inradius K_tilde = SpaceForm.inradius K ∧
      Metric.closedBall o (SpaceForm.inradius K) ⊆ K_tilde ∧
      (μHE[1] (frontier K)).toReal ≤ (μHE[1] (frontier K_tilde)).toReal ∧
      lensInradiusQuotient 1 K_tilde ≤ lensInradiusQuotient 1 K ∧
      (K ≠ K_tilde → (μHE[1] (frontier K)).toReal < (μHE[1] (frontier K_tilde)).toReal ∧
        lensInradiusQuotient 1 K_tilde < lensInradiusQuotient 1 K) := by
  classical
  intro K_tilde; set r : ℝ := SpaceForm.inradius K
  have hr_pos : 0 < r := Convex.inradius_pos_of_isLambdaConvexBody (by decide) hK_body
  have ho_mem : o ∈ K := hball (Metric.mem_closedBall_self hr_pos.le)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hdist_le : ∀ z ∈ Z, dist z o ≤ 1 - r := fun z hz ↦
    dist_le_sub_of_closedBall_subset hr_pos hr_lt.le
      (hball.trans fun x hx ↦ mem_iInter₂.mp (hK_inter ▸ hx) z hz)
  let Z_touch : Finset E₂ := Z.filter (fun z ↦ dist z o = 1 - r)
  let Z_non : Finset E₂ := Z.filter (fun z ↦ dist z o < 1 - r)
  have hZ_part : ∀ z ∈ Z, z ∈ Z_touch ∨ z ∈ Z_non := fun z hz ↦
    (hdist_le z hz).lt_or_eq.elim (fun hlt ↦ Or.inr (Finset.mem_filter.mpr ⟨hz, hlt⟩))
      (fun heq ↦ Or.inl (Finset.mem_filter.mpr ⟨hz, heq⟩))
  have hKt_eq_Zt : K_tilde = ⋂ z ∈ Z_touch, Metric.closedBall z 1 := by
    ext x; simp only [K_tilde, Z_touch, r, mem_iInter, Finset.mem_filter, and_imp]
  obtain ⟨δ₀, hδ₀_pos, hslack⟩ := exists_slack_of_nonTouching Z_non hr_lt
    (fun z hz ↦ (Finset.mem_filter.mp hz).2)
  have hZt_ne : Z_touch.Nonempty := by
    by_contra hZt_emp
    have hsub_all : Metric.closedBall o (r + δ₀) ⊆ K := hK_inter ▸ subset_iInter₂ fun z hz ↦
      (hZ_part z hz).elim (fun hzt ↦ False.elim (hZt_emp ⟨z, hzt⟩))
        (closedBall_subset_nonTouching_of_slack hslack (by rw [dist_self]; exact hδ₀_pos.le)
          le_rfl z)
    linarith [le_inradius_of_closedBall_subset hK_body.1.isBounded (by positivity) hsub_all]
  let uOf : {z // z ∈ Z_touch} → S₁ := fun z ↦ ⟨(1 - r)⁻¹ • (o - z.1), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1r_pos.le),
      norm_sub_rev, ← dist_eq_norm, (Finset.mem_filter.mp z.2).2, inv_mul_cancel₀ h1r_pos.ne']⟩
  have huOf_center : ∀ z : {z // z ∈ Z_touch}, o - (1 - r) • (uOf z : E₂) = z.1 := fun z ↦ by
    dsimp only [uOf]; rw [smul_smul, mul_inv_cancel₀ h1r_pos.ne', one_smul, sub_sub_cancel]
  let U : Finset S₁ := Z_touch.attach.image uOf
  have hKt_eq_U : K_tilde = ⋂ u ∈ U, Metric.closedBall (o - (1 - r) • (u : E₂)) 1 := by
    rw [hKt_eq_Zt]; ext x; simp only [mem_iInter]; constructor
    · intro h u hu
      rcases Finset.mem_image.mp hu with ⟨z, -, rfl⟩
      rw [huOf_center z]; exact h z.1 z.2
    · intro h z hz
      have h1 := h (uOf ⟨z, hz⟩) (Finset.mem_image_of_mem uOf (Finset.mem_attach _ ⟨z, hz⟩))
      rwa [huOf_center ⟨z, hz⟩] at h1
  have hK_sub_Kt : K ⊆ K_tilde := by
    rw [hK_inter, hKt_eq_Zt]
    exact fun x hx ↦ mem_iInter₂.mpr fun z hz ↦ mem_iInter₂.mp hx z (Finset.mem_filter.mp hz).1
  have hK_eq_inter : K = K_tilde ∩ (⋂ z ∈ Z_non, Metric.closedBall z 1) := by
    ext x; rw [hK_inter, hKt_eq_Zt, mem_inter_iff, mem_iInter₂, mem_iInter₂, mem_iInter₂]
    exact ⟨fun hx ↦ ⟨fun z hz ↦ hx z (Finset.mem_filter.mp hz).1,
        fun z hz ↦ hx z (Finset.mem_filter.mp hz).1⟩,
      fun ⟨h1, h2⟩ z hz ↦ (hZ_part z hz).elim (h1 z) (h2 z)⟩
  have hball_Kt : Metric.closedBall o r ⊆ K_tilde := hball.trans hK_sub_Kt
  have hKti : (interior K_tilde).Nonempty := hK_body.2.2.1.mono (interior_mono hK_sub_Kt)
  have hKt_poly : Convex.IsLambdaPolytope 1 K_tilde := by
    have h1 := Convex.isLambdaPolytope_biInter_closedBall zero_lt_one hZt_ne
      (by rw [one_div_one, ← hKt_eq_Zt]; exact hKti)
    rwa [one_div_one, ← hKt_eq_Zt] at h1
  have hKt_body : Convex.IsLambdaConvexBody 1 K_tilde := hKt_poly.isLambdaConvexBody
  have hinr_eq : SpaceForm.inradius K_tilde = r := by
    refine le_antisymm ?_
      (le_inradius_of_closedBall_subset hKt_body.1.isBounded hr_pos.le hball_Kt)
    by_contra hr_gt; push Not at hr_gt
    set r₁ : ℝ := SpaceForm.inradius K_tilde
    obtain ⟨_, o₁, -, hball₁⟩ :=
      Convex.exists_inscribed_ball_euclidean (by decide) hKt_body.1 hKt_body.2.2.1
    have hd_pos : 0 < dist o₁ o + 1 := by linarith [(dist_nonneg : 0 ≤ dist o₁ o)]
    have hrr_pos : 0 < r₁ - r := sub_pos.mpr hr_gt
    set t : ℝ := min 1 (min (δ₀ / (dist o₁ o + 1)) (δ₀ / (r₁ - r)))
    have ht_pos : 0 < t :=
      lt_min zero_lt_one (lt_min (div_pos hδ₀_pos hd_pos) (div_pos hδ₀_pos hrr_pos))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_dist : t * dist o₁ o ≤ δ₀ := by
      have h1 : t ≤ δ₀ / (dist o₁ o + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : t * (dist o₁ o + 1) ≤ δ₀ := (le_div_iff₀ hd_pos).mp h1
      nlinarith [(dist_nonneg : 0 ≤ dist o₁ o)]
    have ht_rad : t * (r₁ - r) ≤ δ₀ :=
      (le_div_iff₀ hrr_pos).mp ((min_le_right _ _).trans (min_le_right _ _))
    set o_t : E₂ := (1 - t) • o + t • o₁
    set r_t : ℝ := (1 - t) * r + t * r₁
    have hrt_gt : r < r_t := by dsimp only [r_t]; nlinarith
    have hrt_pos : 0 < r_t := hr_pos.trans hrt_gt
    have hsub_Kt : Metric.closedBall o_t r_t ⊆ K_tilde := fun x hx ↦ by
      let w : E₂ := r_t⁻¹ • (x - o_t)
      have hw_norm : ‖w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrt_pos.le), inv_mul_le_iff₀ hrt_pos,
          mul_one, ← dist_eq_norm]; exact mem_closedBall.mp hx
      have hw0 : o + r • w ∈ K_tilde := hball_Kt (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr_pos.le]
        exact mul_le_of_le_one_right hr_pos.le hw_norm)
      have hw1 : o₁ + r₁ • w ∈ K_tilde := hball₁ (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hr_pos.trans hr_gt).le]
        exact mul_le_of_le_one_right (hr_pos.trans hr_gt).le hw_norm)
      have hcomb : (1 - t) • (o + r • w) + t • (o₁ + r₁ • w) = x := by
        calc (1 - t) • (o + r • w) + t • (o₁ + r₁ • w) = o_t + r_t • w := by
              dsimp only [o_t, r_t]; module
          _ = x := by dsimp only [w]; rw [smul_inv_smul₀ hrt_pos.ne', add_sub_cancel]
      exact hcomb ▸ hKt_body.2.1 hw0 hw1 (by linarith) ht_pos.le (by ring)
    have hoo_t : dist o_t o ≤ δ₀ := by
      rw [dist_eq_norm, show o_t - o = t • (o₁ - o) by dsimp only [o_t]; module, norm_smul,
        Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]; exact ht_dist
    have hsub_K : Metric.closedBall o_t r_t ⊆ K := hK_eq_inter ▸ subset_inter hsub_Kt
      (subset_iInter₂ (closedBall_subset_nonTouching_of_slack hslack hoo_t
        (by dsimp only [r_t]; linarith)))
    linarith [le_inradius_of_closedBall_subset hK_body.1.isBounded hrt_pos.le hsub_K]
  have hPK_mem := planar_frontier_mem_Ioc_of_isLambdaConvexBody zero_lt_one hK_body
  have hPKt_mem := planar_frontier_mem_Ioc_of_isLambdaConvexBody zero_lt_one hKt_body
  have hGK_pos := lensInradiusProfile_pos_of_isLambdaConvexBody (by decide) zero_lt_one hK_body
  have hperim_le : (μHE[1] (frontier K)).toReal ≤ (μHE[1] (frontier K_tilde)).toReal := by
    let D : ConvexBody E₂ := ⟨K, hK_body.2.1, hK_body.1, ⟨o, ho_mem⟩⟩
    let D_tilde : ConvexBody E₂ := ⟨K_tilde, hKt_body.2.1, hKt_body.1, ⟨o, hK_sub_Kt ho_mem⟩⟩
    have hle := ConvexBody.planarCauchyPerimeter_mono (A := D) (B := D_tilde) hK_sub_Kt
    rwa [D.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hK_body.2.2.1,
      D_tilde.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hKti] at hle
  have hmono_G := (strictMonoOn_planar_lensInradiusProfile zero_lt_one).monotoneOn
    ⟨hPK_mem.1.le, hPK_mem.2⟩ ⟨hPKt_mem.1.le, hPKt_mem.2⟩ hperim_le
  have hquot_le : lensInradiusQuotient 1 K_tilde ≤ lensInradiusQuotient 1 K := by
    rw [lensInradiusQuotient_apply, lensInradiusQuotient_apply, hinr_eq]
    exact div_le_div_of_nonneg_left hr_pos.le hGK_pos hmono_G
  refine ⟨⟨U, hZt_ne.attach.image _, hKt_eq_U⟩, hK_sub_Kt, hKt_poly, hinr_eq, hball_Kt,
    hperim_le, hquot_le, fun hne ↦ ?_⟩
  have hperim_lt := frontier_lt_of_subset_ne_convex hK_body.1 hK_body.2.1 hK_body.2.2.1
    hKt_body.1 hKt_body.2.1 hK_sub_Kt hne
  have hG_lt := strictMonoOn_planar_lensInradiusProfile zero_lt_one
    ⟨hPK_mem.1.le, hPK_mem.2⟩ ⟨hPKt_mem.1.le, hPKt_mem.2⟩ hperim_lt
  exact ⟨hperim_lt, by
    rw [lensInradiusQuotient_apply, lensInradiusQuotient_apply, hinr_eq]
    exact div_lt_div_of_pos_left hr_pos hGK_pos hG_lt⟩

/-- **Touching-Disk Pruning of a Planar $1$-Convex Polygon.**
Given any $1$-convex polygon `K ⊆ ℝ²` with `inradius K < 1`, discarding from its defining
unit-disk intersection all unit disks that do not touch a chosen inscribed disk `closedBall o r`
produces a touching $1$-convex polygon `K_tilde` preserving `inradius K_tilde = inradius K`,
increasing `|\partial K| ≤ |\partial K_tilde|`, and decreasing
`lensInradiusQuotient 1 K_tilde ≤ lensInradiusQuotient 1 K` (strictly when `K ≠ K_tilde`). -/
theorem exists_touching_pruned_polytope {K : Set E₂} (hK : Convex.IsLambdaPolytope 1 K)
    (hr_lt : SpaceForm.inradius K < 1) :
    ∃ (o : E₂) (U : Finset S₁) (K_tilde : Set E₂),
      o ∈ K ∧ Metric.closedBall o (SpaceForm.inradius K) ⊆ K ∧ U.Nonempty ∧
      K_tilde = ⋂ u ∈ U, Metric.closedBall (o - (1 - SpaceForm.inradius K) • (u : E₂)) 1 ∧
      K ⊆ K_tilde ∧ Convex.IsLambdaPolytope 1 K_tilde ∧
      SpaceForm.inradius K_tilde = SpaceForm.inradius K ∧
      Metric.closedBall o (SpaceForm.inradius K) ⊆ K_tilde ∧
      (μHE[1] (frontier K)).toReal ≤ (μHE[1] (frontier K_tilde)).toReal ∧
      lensInradiusQuotient 1 K_tilde ≤ lensInradiusQuotient 1 K ∧
      (K ≠ K_tilde → (μHE[1] (frontier K)).toReal < (μHE[1] (frontier K_tilde)).toReal ∧
        lensInradiusQuotient 1 K_tilde < lensInradiusQuotient 1 K) := by
  obtain ⟨hK_body, Z, _, hK_inter⟩ := Convex.isLambdaPolytope_iff.mp hK
  rw [one_div_one] at hK_inter
  obtain ⟨_, o, ho_mem, hball⟩ :=
    Convex.exists_inscribed_ball_euclidean (by decide) hK_body.1 hK_body.2.2.1
  obtain ⟨⟨U, hU_ne, hKt_U⟩, hsub, hKt_poly, hinr, hball_Kt, hper_le, hquot_le, hstrict⟩ :=
    touching_pruned_polytope_of_centers hK_body hK_inter hr_lt hball
  exact ⟨o, U, _, ho_mem, hball, hU_ne, hKt_U, hsub, hKt_poly, hinr, hball_Kt, hper_le, hquot_le,
    hstrict⟩

/-! ### 2. Repaired Planar Chord-Arc Excess ($C = 0$) and Smooth Stadium Counterexample -/

private lemma segment_subset_frontier_of_halfplane_cap {x y ν : E₂} (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {C : Set E₂}
    (hseg : _root_.segment ℝ x y ⊆ C) (hH : C ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫}) :
    _root_.segment ℝ x y ⊆ frontier C := by
  have hν_norm : ‖ν‖ = 1 := norm_eq_of_mem_sphere ⟨ν, hν⟩
  intro z hz; refine ⟨subset_closure (hseg hz), fun hz_int ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
  obtain ⟨t, _, rfl⟩ := segment_eq_image' ℝ x y ▸ hz
  set p : E₂ := x + t • (y - x) - (ε / 2) • ν
  have hp_ball : p ∈ Metric.ball (x + t • (y - x)) ε := by
    rw [mem_ball, dist_eq_norm, show p - (x + t • (y - x)) = -((ε / 2) • ν) by simp [p],
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hν_norm, mul_one]; linarith
  have hp_H : 0 ≤ ⟪p - x, ν⟫ := hH (hball hp_ball)
  rw [show p - x = t • (y - x) - (ε / 2) • ν by simp [p]; abel, inner_sub_left,
    real_inner_smul_left, horth, mul_zero, zero_sub, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one] at hp_H; linarith
private lemma mem_endpoints_of_mem_segment_sdiff_openSegment {x y z : E₂}
    (hseg : z ∈ _root_.segment ℝ x y) (hnopen : z ∉ _root_.openSegment ℝ x y) :
    z = x ∨ z = y := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := segment_eq_image ℝ x y ▸ hseg
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · left; simp
  · rcases hθ1.eq_or_lt with rfl | hθ_lt
    · right; simp
    · exact False.elim (hnopen ((openSegment_eq_image ℝ x y).symm ▸ ⟨θ, ⟨hθ_pos, hθ_lt⟩, rfl⟩))
private lemma endpoints_mem_capArc_planar {x y ν : E₂} (hxy : x ≠ y) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {K : ConvexBody E₂} (hseg : _root_.segment ℝ x y ⊆ (K : Set E₂))
    (hH : (K : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫}) :
    x ∈ Convex.capArc x y (K : Set E₂) ∧ y ∈ Convex.capArc x y (K : Set E₂) ∧
      Convex.capArc x y (K : Set E₂) ∪ _root_.segment ℝ x y = frontier (K : Set E₂) := by
  have hfr_seg := segment_subset_frontier_of_halfplane_cap hν horth hseg hH
  have hx_nopen : x ∉ _root_.openSegment ℝ x y := fun hx ↦ by
    rcases (openSegment_eq_image' ℝ x y ▸ hx) with ⟨θ, ⟨hθ0, _⟩, hEq⟩
    exact (smul_eq_zero.mp (by simpa [add_eq_left] using hEq)).elim
      hθ0.ne' (sub_ne_zero.mpr hxy.symm)
  have hy_nopen : y ∉ _root_.openSegment ℝ x y := fun hy ↦ by
    rcases (openSegment_eq_image' ℝ x y ▸ hy) with ⟨θ, ⟨_, hθ1⟩, hEq⟩; dsimp only at hEq
    have h1 : (θ - 1) • (y - x) = 0 := by
      calc (θ - 1) • (y - x) = (x + θ • (y - x)) - y := by module
        _ = 0 := by rw [hEq, sub_self]
    exact (smul_eq_zero.mp h1).elim (sub_ne_zero.mpr hθ1.ne) (sub_ne_zero.mpr hxy.symm)
  by_cases hK : (K : Set E₂) = _root_.segment ℝ x y
  · rw [hK, Convex.capArc_segment, union_self]
    exact ⟨left_mem_segment ℝ x y, right_mem_segment ℝ x y,
      (Subset.antisymm (hK ▸ frontier_subset_iff_isClosed.mpr K.isCompact.isClosed)
        (hK ▸ hfr_seg)).symm⟩
  · rw [Convex.capArc_of_ne_segment hK]
    refine ⟨⟨hfr_seg (left_mem_segment ℝ x y), hx_nopen⟩,
      ⟨hfr_seg (right_mem_segment ℝ x y), hy_nopen⟩,
      Subset.antisymm (union_subset sdiff_subset hfr_seg) fun z hz ↦ ?_⟩
    by_cases hzo : z ∈ _root_.openSegment ℝ x y
    · exact Or.inr (openSegment_subset_segment ℝ x y hzo)
    · exact Or.inl ⟨hz, hzo⟩
private lemma not_mem_interior_of_mem_capArc {Ω K : ConvexBody E₂} {x y ν : E₂}
    (hx : x ∈ frontier (Ω : Set E₂)) (hy : y ∈ frontier (Ω : Set E₂)) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) (hsub : (Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} ⊆ (K : Set E₂))
    (hH : (K : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    (hchord : ∀ z ∈ (K : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) :
    Convex.capArc x y (K : Set E₂) ⊆ (interior (Ω : Set E₂))ᶜ := by
  by_cases hK_seg : (K : Set E₂) = _root_.segment ℝ x y
  · rw [hK_seg, Convex.capArc_segment]; intro z hz hz_int
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
    obtain ⟨t, _, rfl⟩ := segment_eq_image' ℝ x y ▸ hz
    have hν_norm : ‖ν‖ = 1 := norm_eq_of_mem_sphere ⟨ν, hν⟩
    set p : E₂ := x + t • (y - x) + (ε / 2) • ν
    have hp_ball : p ∈ Metric.ball (x + t • (y - x)) ε := by
      rw [mem_ball, dist_eq_norm, show p - (x + t • (y - x)) = (ε / 2) • ν by simp [p],
        norm_smul, Real.norm_of_nonneg (by positivity), hν_norm, mul_one]; linarith
    have hp_pos : 0 < ⟪p - x, ν⟫ := by
      rw [show p - x = t • (y - x) + (ε / 2) • ν by simp [p]; abel, inner_add_left,
        real_inner_smul_left, horth, mul_zero, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]; positivity
    obtain ⟨s, _, hs⟩ := segment_eq_image' ℝ x y ▸ (hK_seg ▸ hsub ⟨hball hp_ball, hp_pos.le⟩)
    rw [← hs, add_sub_cancel_left, real_inner_smul_left, horth, mul_zero] at hp_pos
    exact lt_irrefl 0 hp_pos
  · rw [Convex.capArc_of_ne_segment hK_seg]; intro z ⟨hz_frK, hz_nopen⟩ hz_intΩ
    have hzK : z ∈ (K : Set E₂) := frontier_subset_iff_isClosed.mpr K.isCompact.isClosed hz_frK
    have hz_nn : 0 ≤ ⟪z - x, ν⟫ := hH hzK
    rcases hz_nn.eq_or_lt with hz0 | hz_pos
    · rcases mem_endpoints_of_mem_segment_sdiff_openSegment
          (hchord z hzK hz0.symm) hz_nopen with rfl | rfl
      · exact hx.2 hz_intΩ
      · exact hy.2 hz_intΩ
    · have hH_open : IsOpen {w : E₂ | 0 < ⟪w - x, ν⟫} :=
        isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
      exact hz_frK.2 (interior_mono hsub ((isOpen_interior.inter hH_open).subset_interior_iff.mpr
        (inter_subset_inter interior_subset fun _ (hw : 0 < ⟪_ - x, ν⟫) ↦ hw.le)
        ⟨hz_intΩ, hz_pos⟩))

/-- **Repaired Planar Burago--Zalgaller Chord-Arc Hausdorff Excess ($C = 0$).**
Let `Ω` be a planar convex body, `x ≠ y` be boundary points of `Ω`, `ν ∈ S¹` be orthogonal to
`y - x`, `H⁺ = {z | 0 ≤ ⟪z - x, ν⟫}`, and `D'` be a planar convex body in `H⁺` containing
`Ω ∩ H⁺` and meeting `∂H⁺` along `[x, y]`. Then `γ = capArc x y (Ω ∩ H⁺) ⊆ ∂Ω` and
`γ' = capArc x y D' ⊆ (int Ω)ᶜ` satisfy `|\gamma|^2 + 4 d_H(\gamma', \gamma)^2 ≤ |\gamma'|^2` and
`d_H(\gamma', \gamma) ≤ (1 / 2) * √(|\gamma'|^2 - |\gamma|^2)`. -/
theorem burago_zalgaller_planar_arc_excess {Ω D' : ConvexBody E₂} {x y ν : E₂} (hxy : x ≠ y)
    (hx : x ∈ frontier (Ω : Set E₂)) (hy : y ∈ frontier (Ω : Set E₂)) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0)
    (hDD' : (Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} ⊆ (D' : Set E₂))
    (hH : (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    (hchord : ∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) :
    let γ : Set E₂ := Convex.capArc x y ((Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    let γ' : Set E₂ := Convex.capArc x y (D' : Set E₂)
    x ∈ γ ∧ y ∈ γ ∧ γ ⊆ frontier (Ω : Set E₂) ∧
      x ∈ γ' ∧ y ∈ γ' ∧ γ' ⊆ (interior (Ω : Set E₂))ᶜ ∧
      γ' ∪ _root_.segment ℝ x y = frontier (D' : Set E₂) ∧
      (μHE[1] γ).toReal ^ 2 + 4 * Metric.hausdorffDist γ' γ ^ 2 ≤ (μHE[1] γ').toReal ^ 2 ∧
      Metric.hausdorffDist γ' γ ≤
        (1 / 2 : ℝ) * Real.sqrt ((μHE[1] γ').toReal ^ 2 - (μHE[1] γ).toReal ^ 2) := by
  intro γ γ'; let Hpos : Set E₂ := {z : E₂ | 0 ≤ ⟪z - x, ν⟫}
  have hH_closed : IsClosed Hpos :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have hH_conv : Convex ℝ Hpos := fun a (ha : 0 ≤ _) b (hb : 0 ≤ _) α β hα hβ hab ↦ by
    change 0 ≤ ⟪α • a + β • b - x, ν⟫
    rw [show α • a + β • b - x = α • (a - x) + β • (b - x) by
      calc α • a + β • b - x = α • a + β • b - (α + β) • x := by rw [hab, one_smul]
        _ = α • (a - x) + β • (b - x) := by module,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonneg (mul_nonneg hα ha) (mul_nonneg hβ hb)
  have hxΩ : x ∈ (Ω : Set E₂) := frontier_subset_iff_isClosed.mpr Ω.isCompact.isClosed hx
  have hyΩ : y ∈ (Ω : Set E₂) := frontier_subset_iff_isClosed.mpr Ω.isCompact.isClosed hy
  have hseg_D : _root_.segment ℝ x y ⊆ (Ω : Set E₂) ∩ Hpos :=
    subset_inter (Ω.convex.segment_subset hxΩ hyΩ) fun z hz ↦ by
      obtain ⟨t, _, rfl⟩ := segment_eq_image' ℝ x y ▸ hz
      change 0 ≤ ⟪x + t • (y - x) - x, ν⟫
      rw [add_sub_cancel_left, real_inner_smul_left, horth, mul_zero]
  let D : ConvexBody E₂ := ⟨(Ω : Set E₂) ∩ Hpos, Ω.convex.inter hH_conv,
    Ω.isCompact.inter_right hH_closed, ⟨x, hseg_D (left_mem_segment ℝ x y)⟩⟩
  have hHD : (D : Set E₂) ⊆ Hpos := inter_subset_right
  have hDD'_coe : (D : Set E₂) ⊆ (D' : Set E₂) := hDD'
  have hchord_D : ∀ z ∈ (D : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y :=
    fun z hz ↦ hchord z (hDD'_coe hz)
  obtain ⟨hx_γ, hy_γ, _⟩ := endpoints_mem_capArc_planar hxy hν horth (K := D) hseg_D hHD
  obtain ⟨hx_γ', hy_γ', hunion'⟩ :=
    endpoints_mem_capArc_planar hxy hν horth (K := D') (hseg_D.trans hDD'_coe) hH
  have hγ_nint := not_mem_interior_of_mem_capArc (K := D) hx hy hν horth Subset.rfl hHD hchord_D
  have hγ_sub_frΩ : γ ⊆ frontier (Ω : Set E₂) := fun z hz ↦ by
    have hzD : z ∈ (D : Set E₂) := by
      by_cases hD_seg : (D : Set E₂) = _root_.segment ℝ x y
      · change z ∈ Convex.capArc x y (D : Set E₂) at hz
        rw [hD_seg, Convex.capArc_segment] at hz; exact hseg_D hz
      · change z ∈ Convex.capArc x y (D : Set E₂) at hz
        rw [Convex.capArc_of_ne_segment hD_seg] at hz
        exact frontier_subset_iff_isClosed.mpr D.isCompact.isClosed hz.1
    exact ⟨subset_closure hzD.1, hγ_nint hz⟩
  have hlen_D :=
    Convex.euclideanHausdorffMeasure_capArc_eq_capLength hxy hν horth (K := D) hseg_D hHD hchord_D
  have hlen_D' := Convex.euclideanHausdorffMeasure_capArc_eq_capLength hxy hν horth (K := D')
    (hseg_D.trans hDD'_coe) hH hchord
  obtain ⟨hex1, hex2⟩ :=
    Convex.nested_convex_cap_hausdorff_excess hxy hν horth hseg_D hDD'_coe hH hchord
  rw [← hlen_D, ← hlen_D'] at hex1 hex2
  exact ⟨hx_γ, hy_γ, hγ_sub_frΩ, hx_γ', hy_γ',
    not_mem_interior_of_mem_capArc hx hy hν horth hDD'_coe hH hchord, hunion', hex1, hex2⟩

/-- Curvilinear crescent Hausdorff estimate for bounded-length planar cap arcs: when
`|\gamma'| ≤ 2\pi` and `|\gamma'| - |\gamma| ≤ 2\pi \varepsilon`, the repaired chord-arc excess
yields `d_H(\gamma', \gamma) ≤ \pi \sqrt{2} \sqrt{\varepsilon}`. -/
theorem planar_arc_hausdorffDist_le_pi_sqrt_two {Ω D' : ConvexBody E₂} {x y ν : E₂} (hxy : x ≠ y)
    (hx : x ∈ frontier (Ω : Set E₂)) (hy : y ∈ frontier (Ω : Set E₂)) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0)
    (hDD' : (Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} ⊆ (D' : Set E₂))
    (hH : (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    (hchord : ∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) {ε : ℝ}
    (hε : 0 ≤ ε) (hlen_le : (μHE[1] (Convex.capArc x y (D' : Set E₂))).toReal ≤ 2 * Real.pi)
    (hdiff : (μHE[1] (Convex.capArc x y (D' : Set E₂))).toReal -
      (μHE[1] (Convex.capArc x y ((Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫}))).toReal ≤
        2 * Real.pi * ε) :
    Metric.hausdorffDist (Convex.capArc x y (D' : Set E₂))
      (Convex.capArc x y ((Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})) ≤
        Real.pi * Real.sqrt 2 * Real.sqrt ε := by
  obtain ⟨_, _, _, _, _, _, _, hex1, hex2⟩ :=
    burago_zalgaller_planar_arc_excess hxy hx hy hν horth hDD' hH hchord
  set L : ℝ := (μHE[1] (Convex.capArc x y ((Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫}))).toReal
  set L' : ℝ := (μHE[1] (Convex.capArc x y (D' : Set E₂))).toReal
  have hLL' : L ≤ L' := (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp (by
    linarith [sq_nonneg (Metric.hausdorffDist (Convex.capArc x y (D' : Set E₂))
      (Convex.capArc x y ((Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})))])
  have hsq_diff : L' ^ 2 - L ^ 2 ≤ (2 * Real.pi * Real.sqrt 2 * Real.sqrt ε) ^ 2 := by
    have hprod : (L' - L) * (L' + L) ≤ (2 * Real.pi * ε) * (4 * Real.pi) :=
      mul_le_mul hdiff (by linarith [ (ENNReal.toReal_nonneg : 0 ≤ L) ])
        (by positivity) (by positivity)
    have hrhs : (2 * Real.pi * Real.sqrt 2 * Real.sqrt ε) ^ 2 = 8 * Real.pi ^ 2 * ε := by
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hε]; ring
    linarith
  have hsqrt_le : Real.sqrt (L' ^ 2 - L ^ 2) ≤ 2 * Real.pi * Real.sqrt 2 * Real.sqrt ε :=
    (Real.sqrt_le_sqrt hsq_diff).trans_eq (Real.sqrt_sq (by positivity))
  exact hex2.trans (by linarith)

/-- **Smooth $C^{1,1}$ Stadium Counterexample Refuting $C > 0$ in Planar Chord-Arc Excess.**
Let `Ω = segment (0, -1/2) (1, -1/2) + closedBall 0 (1 / 2)` be the smooth planar stadium, whose
upper boundary between `x = (0, 0)` and `y = (1, 0)` is the flat zero-curvature line segment
`γ = [x, y]`, and let `D' = conv{x, y, (1/2, h)}` (`h ∈ (0, 1/2]`) have isosceles roof `γ'`. Then
all geometric hypotheses hold while
`|\gamma'|^2 = 1 + 4 h^2 = |\gamma|^2 + 4 d_H(\gamma', \gamma)^2`, refuting the existence of any
`C > 0`. -/
theorem planar_stadium_isosceles_counterexample {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let p₀ : E₂ := WithLp.toLp 2 ![0, -(1 / 2)]
    let p₁ : E₂ := WithLp.toLp 2 ![1, -(1 / 2)]
    let x : E₂ := WithLp.toLp 2 ![0, 0]
    let y : E₂ := WithLp.toLp 2 ![1, 0]
    let ν : E₂ := WithLp.toLp 2 ![0, 1]
    let a_h : E₂ := WithLp.toLp 2 ![1 / 2, h]
    let Ω : ConvexBody E₂ :=
      ConvexBody.segment p₀ p₁ + ConvexBody.closedBall (0 : E₂) (1 / 2) (by norm_num)
    let D' : ConvexBody E₂ := (ConvexBody.segment x y).convexJoin (ConvexBody.singleton a_h)
    let γ : Set E₂ := Convex.capArc x y ((Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    let γ' : Set E₂ := Convex.capArc x y (D' : Set E₂)
    (interior (Ω : Set E₂)).Nonempty ∧
      x ≠ y ∧ x ∈ frontier (Ω : Set E₂) ∧ y ∈ frontier (Ω : Set E₂) ∧ ν ∈ S₁ ∧ ⟪y - x, ν⟫ = 0 ∧
      (Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} = _root_.segment ℝ x y ∧
      (Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} ⊆ (D' : Set E₂) ∧
      (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} ∧
      (∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) ∧
      γ = _root_.segment ℝ x y ∧ γ ⊆ frontier (Ω : Set E₂) ∧ γ' ⊆ (interior (Ω : Set E₂))ᶜ ∧
      γ' ∩ frontier (Ω : Set E₂) = {x, y} ∧ γ' ∪ _root_.segment ℝ x y = frontier (D' : Set E₂) ∧
      (μHE[1] γ).toReal = 1 ∧ (μHE[1] γ').toReal = Real.sqrt (1 + 4 * h ^ 2) ∧
      (μHE[1] γ').toReal ≤ Real.sqrt 2 ∧ Metric.hausdorffDist γ' γ = h ∧
      ¬ ∃ C > 0, (μHE[1] γ).toReal ^ 2 * (1 + C * Metric.hausdorffDist γ' γ ^ 2) +
          4 * Metric.hausdorffDist γ' γ ^ 2 ≤ (μHE[1] γ').toReal ^ 2 := by
  intro p₀ p₁ x y ν a_h Ω D' γ γ'
  have hΩ_coe : (Ω : Set E₂) = _root_.segment ℝ p₀ p₁ + Metric.closedBall (0 : E₂) (1 / 2) := by
    dsimp only [Ω]; rw [ConvexBody.coe_add, ConvexBody.coe_segment, ConvexBody.coe_closedBall]
  have hΩi : (interior (Ω : Set E₂)).Nonempty :=
    ⟨p₀, isOpen_ball.subset_interior_iff.mpr (fun z hz ↦ hΩ_coe ▸
      ⟨p₀, left_mem_segment ℝ p₀ p₁, z - p₀,
        mem_closedBall_zero_iff.mpr (dist_eq_norm z p₀ ▸ (mem_ball.mp hz).le),
        add_sub_cancel p₀ z⟩) (Metric.mem_ball_self (by norm_num))⟩
  have hball_sq : ∀ b : E₂, b ∈ Metric.closedBall (0 : E₂) (1 / 2) →
      b 0 ^ 2 + b 1 ^ 2 ≤ (1 / 2) ^ 2 := fun b hb ↦ by
    have h2 := pow_le_pow_left₀ (norm_nonneg b) (mem_closedBall_zero_iff.mp hb) 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hΩ_le : ∀ z ∈ (Ω : Set E₂), z 1 ≤ 0 := fun z hz ↦ by
    rcases (hΩ_coe ▸ hz) with ⟨_, ha, b, hb, rfl⟩
    obtain ⟨t, _, rfl⟩ := segment_eq_image ℝ p₀ p₁ ▸ ha
    have ha1 : ((1 - t) • p₀ + t • p₁) 1 = -(1 / 2) := by simp [p₀, p₁]; ring
    change ((1 - t) • p₀ + t • p₁) 1 + b 1 ≤ 0
    nlinarith [hball_sq b hb, sq_nonneg (b 0), sq_nonneg (b 1 - 1 / 2)]
  have hinner_ν : ∀ z : E₂, ⟪z - x, ν⟫ = z 1 := fun z ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [x, ν]
  have hH_coord : ∀ z : E₂, (0 ≤ ⟪z - x, ν⟫) ↔ 0 ≤ z 1 := fun z ↦ by rw [hinner_ν]
  have hcap_eq : (Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} = _root_.segment ℝ x y := by
    refine Subset.antisymm ?_ ?_
    · intro z ⟨hzΩ, hzH⟩
      have hz1 : z 1 = 0 := le_antisymm (hΩ_le z hzΩ) ((hH_coord z).mp hzH)
      rcases (hΩ_coe ▸ hzΩ) with ⟨_, ha, b, hb, hzab⟩
      obtain ⟨t, ht, rfl⟩ := segment_eq_image ℝ p₀ p₁ ▸ ha
      have ha1 : ((1 - t) • p₀ + t • p₁) 1 = -(1 / 2) := by simp [p₀, p₁]; ring
      have hb1 : b 1 = 1 / 2 := by
        have h1 := congrArg (fun v : E₂ ↦ v 1) hzab
        change ((1 - t) • p₀ + t • p₁) 1 + b 1 = z 1 at h1; linarith
      have hb0 : b 0 = 0 := by nlinarith [hball_sq b hb, sq_nonneg (b 0)]
      rw [segment_eq_image ℝ x y]; refine ⟨t, ht, ?_⟩; ext i; fin_cases i
      · simpa [p₀, p₁, x, y, hb0] using congrArg (fun v : E₂ ↦ v 0) hzab
      · simp [x, y, hz1]
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := segment_eq_image ℝ x y ▸ hz
      refine ⟨hΩ_coe ▸ ⟨(1 - t) • p₀ + t • p₁,
        (segment_eq_image ℝ p₀ p₁).symm ▸ ⟨t, ht, rfl⟩, WithLp.toLp 2 ![0, 1 / 2], ?_, ?_⟩,
        (hH_coord _).mpr (by simp [x, y])⟩
      · rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      · ext i; fin_cases i <;> simp [p₀, p₁, x, y]; ring
  have hxy_dist : dist x y = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [x, y, Real.dist_eq]
  have hxy : x ≠ y := fun hEq ↦ by rw [hEq, dist_self] at hxy_dist; norm_num at hxy_dist
  have hν : ν ∈ S₁ := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [ν]
  have horth : ⟪y - x, ν⟫ = 0 := by rw [hinner_ν]; simp [y]
  have hseg_frΩ : _root_.segment ℝ x y ⊆ frontier (Ω : Set E₂) :=
    segment_subset_frontier_of_halfplane_cap (ν := -ν)
      (by rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_eq_of_mem_sphere ⟨ν, hν⟩)
      (by rw [inner_neg_right, horth, neg_zero]) (hcap_eq ▸ inter_subset_left)
      (fun z hz ↦ by change 0 ≤ ⟪z - x, -ν⟫; rw [inner_neg_right, hinner_ν]; linarith [hΩ_le z hz])
  have hx_frΩ : x ∈ frontier (Ω : Set E₂) := hseg_frΩ (left_mem_segment ℝ x y)
  have hy_frΩ : y ∈ frontier (Ω : Set E₂) := hseg_frΩ (right_mem_segment ℝ x y)
  obtain ⟨hD'_coe, hLD, hLD', hLD'_le, hdH_eq, _⟩ := Convex.nested_convex_cap_isosceles_sharpness hh
  have hseg_sub_D' : _root_.segment ℝ x y ⊆ (D' : Set E₂) := by
    rw [← ConvexBody.coe_segment x y]
    exact ConvexBody.le_convexJoin_left (ConvexBody.segment x y) (ConvexBody.singleton a_h)
  have hDD' : (Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} ⊆ (D' : Set E₂) := hcap_eq ▸ hseg_sub_D'
  have hH_D' : (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} := by
    rw [hD'_coe]; refine convexHull_min ?_ fun a ha b hb α β hα hβ _ ↦ by
      rw [mem_ofPred_eq, hH_coord] at ha hb ⊢; change 0 ≤ (α • a + β • b) 1; simp; nlinarith
    rintro z (rfl | rfl | rfl) <;>
      · rw [mem_ofPred_eq, hH_coord]; dsimp [x, y, a_h]; linarith [hh.1]
  have hchord_D' : ∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y := by
    intro z hzD' hz0; have hz1 : z 1 = 0 := by rwa [hinner_ν] at hz0
    have hz0_in : z 0 ∈ Set.Icc (0 : ℝ) 1 :=
      convexHull_min (s := {x, y, a_h}) (t := {w : E₂ | w 0 ∈ Set.Icc (0 : ℝ) 1})
        (by
          rintro w (rfl | rfl | rfl) <;>
            · rw [mem_ofPred_eq, Set.mem_Icc]; dsimp [x, y, a_h]; norm_num)
        (fun p ⟨hp0, hp1⟩ q ⟨hq0, hq1⟩ α β hα hβ hab ↦ ⟨by simp; nlinarith, by simp; nlinarith⟩)
        (hD'_coe ▸ hzD')
    rw [segment_eq_image ℝ x y]; refine ⟨z 0, hz0_in, ?_⟩; ext i; fin_cases i <;> simp [x, y, hz1]
  obtain ⟨_, _, hγ_fr, hx_γ', hy_γ', hγ'_compl, hunion', _, _⟩ :=
    burago_zalgaller_planar_arc_excess hxy hx_frΩ hy_frΩ hν horth hDD' hH_D' hchord_D'
  have hγ_eq : γ = _root_.segment ℝ x y := by dsimp only [γ]; rw [hcap_eq, Convex.capArc_segment]
  have hγ'_inter_frΩ : γ' ∩ frontier (Ω : Set E₂) = {x, y} := by
    refine Subset.antisymm ?_ (by rintro z (rfl | rfl); exacts [⟨hx_γ', hx_frΩ⟩, ⟨hy_γ', hy_frΩ⟩])
    intro z ⟨hz_γ', hz_fr⟩
    have hD'_ne : (D' : Set E₂) ≠ _root_.segment ℝ x y := fun hEq ↦ by
      have haD' : a_h ∈ (D' : Set E₂) :=
        ConvexBody.le_convexJoin_right (ConvexBody.segment x y) (ConvexBody.singleton a_h)
          (ConvexBody.mem_singleton.mpr rfl)
      obtain ⟨t, _, ht_eq⟩ := segment_eq_image ℝ x y ▸ (hEq ▸ haD')
      have h1 := congrArg (fun v : E₂ ↦ v 1) ht_eq; simp [x, y, a_h] at h1; linarith [hh.1]
    dsimp only [γ'] at hz_γ'; rw [Convex.capArc_of_ne_segment hD'_ne] at hz_γ'
    have hz_seg : z ∈ _root_.segment ℝ x y := hcap_eq ▸
      ⟨frontier_subset_iff_isClosed.mpr Ω.isCompact.isClosed hz_fr,
        hH_D' (frontier_subset_iff_isClosed.mpr D'.isCompact.isClosed hz_γ'.1)⟩
    rcases mem_endpoints_of_mem_segment_sdiff_openSegment hz_seg hz_γ'.2 with rfl | rfl <;> simp
  have hlen_γ : (μHE[1] γ).toReal = 1 := by
    have h1 := Convex.euclideanHausdorffMeasure_capArc_eq_capLength hxy hν horth
      (K := ConvexBody.segment x y) (by rw [ConvexBody.coe_segment])
      (by rw [ConvexBody.coe_segment, ← hcap_eq]; exact inter_subset_right)
      (by rw [ConvexBody.coe_segment]; exact fun z hz _ ↦ hz)
    rw [ConvexBody.coe_segment] at h1; rw [hγ_eq, ← Convex.capArc_segment x y, h1, hLD]
  have hlen_γ' : (μHE[1] γ').toReal = Real.sqrt (1 + 4 * h ^ 2) :=
    (Convex.euclideanHausdorffMeasure_capArc_eq_capLength hxy hν horth
      (K := D') hseg_sub_D' hH_D' hchord_D').trans hLD'
  have hdH : Metric.hausdorffDist γ' γ = h := by
    dsimp only [γ', γ]; rw [hcap_eq, ← ConvexBody.coe_segment x y]; exact hdH_eq
  have hnot_C : ¬ ∃ C > 0, (μHE[1] γ).toReal ^ 2 * (1 + C * Metric.hausdorffDist γ' γ ^ 2) +
      4 * Metric.hausdorffDist γ' γ ^ 2 ≤ (μHE[1] γ').toReal ^ 2 := by
    rintro ⟨C, hC, hineq⟩
    rw [hlen_γ, hlen_γ', hdH, Real.sq_sqrt (by positivity), one_pow, one_mul] at hineq
    linarith [mul_pos hC (sq_pos_of_pos hh.1)]
  exact ⟨hΩi, hxy, hx_frΩ, hy_frΩ, hν, horth, hcap_eq, hDD', hH_D', hchord_D', hγ_eq, hγ_fr,
    hγ'_compl, hγ'_inter_frΩ, hunion', hlen_γ, hlen_γ', hlen_γ'.trans_le (hLD' ▸ hLD'_le), hdH,
    hnot_C⟩

/-- **Non-Existence of a Positive Multiplicative Constant in Planar Chord-Arc Excess.**
There is no constant `C > 0` for which every planar convex body `Ω` with nonempty interior,
zero-curvature boundary segment `γ = [x, y] ⊆ ∂Ω`, and outer convex cap `D'` with roof `γ'`
meeting `∂Ω` only at `{x, y}` satisfies
`|\gamma'|^2 ≥ |\gamma|^2 (1 + C d_H(\gamma', \gamma)^2) + 4 d_H(\gamma', \gamma)^2`. -/
theorem not_burago_zalgaller_pos_const_planar :
    ¬ ∃ C > 0, ∀ (Ω D' : ConvexBody E₂) (x y ν : E₂),
      (interior (Ω : Set E₂)).Nonempty → x ≠ y →
      x ∈ frontier (Ω : Set E₂) → y ∈ frontier (Ω : Set E₂) → ν ∈ S₁ → ⟪y - x, ν⟫ = 0 →
      (Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} ⊆ (D' : Set E₂) →
      (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} →
      (∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) →
      Convex.capArc x y (D' : Set E₂) ∩ frontier (Ω : Set E₂) = {x, y} →
      let γ := Convex.capArc x y ((Ω : Set E₂) ∩ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
      let γ' := Convex.capArc x y (D' : Set E₂)
      (μHE[1] γ).toReal ^ 2 * (1 + C * Metric.hausdorffDist γ' γ ^ 2) +
        4 * Metric.hausdorffDist γ' γ ^ 2 ≤ (μHE[1] γ').toReal ^ 2 := by
  rintro ⟨C, hC, hall⟩
  have hce := planar_stadium_isosceles_counterexample (h := 1 / 2) ⟨by norm_num, le_rfl⟩
  dsimp only at hce
  rcases hce with ⟨hΩi, hxy, hx, hy, hν, horth, _, hDD', hH_D', hchord_D', _, _, _, hinter, _,
    _, _, _, _, hnot⟩
  exact hnot ⟨C, hC, hall _ _ _ _ _ hΩi hxy hx hy hν horth hDD' hH_D' hchord_D' hinter⟩

/-! ### 3. Global Pruned-Polygon Perimeter and Hausdorff Excess Bounds -/

/-- **Global Hausdorff Excess Bound for Nested Planar Convex Bodies.**
For any two compact convex subsets `K ⊆ K_tilde` of `ℝ²` with `(interior K).Nonempty`,
`|\partial K_tilde| ≤ 2\pi`, and
`|\partial K_tilde| - |\partial K| ≤ \varepsilon' |\partial K_tilde|` (`0 ≤ \varepsilon'`), one
has `d_H(K, K_tilde) ≤ \pi \sqrt{\varepsilon'} ≤ \pi \sqrt{2} \sqrt{\varepsilon'}`. -/
theorem hausdorffDist_subset_convex_le_of_perimeter_diff {K K_tilde : Set E₂} (hKc : IsCompact K)
    (hK_conv : Convex ℝ K) (hKi : (interior K).Nonempty) (hKtc : IsCompact K_tilde)
    (hKt_conv : Convex ℝ K_tilde) (hsub : K ⊆ K_tilde)
    (hperim_le : (μHE[1] (frontier K_tilde)).toReal ≤ 2 * Real.pi) {ε' : ℝ} (hε' : 0 ≤ ε')
    (hdiff : (μHE[1] (frontier K_tilde)).toReal - (μHE[1] (frontier K)).toReal ≤
      ε' * (μHE[1] (frontier K_tilde)).toReal) :
    Metric.hausdorffDist K K_tilde ≤ Real.pi * Real.sqrt ε' ∧
      Metric.hausdorffDist K K_tilde ≤ Real.pi * Real.sqrt 2 * Real.sqrt ε' := by
  have hKne : K.Nonempty := hKi.mono interior_subset
  let D : ConvexBody E₂ := ⟨K, hK_conv, hKc, hKne⟩
  let D_tilde : ConvexBody E₂ := ⟨K_tilde, hKt_conv, hKtc, hKne.mono hsub⟩
  have hP_eq := D.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hKi
  have hPt_eq :=
    D_tilde.planarCauchyPerimeter_eq_frontier_of_nonempty_interior (hKi.mono (interior_mono hsub))
  set P : ℝ := (μHE[1] (frontier K)).toReal
  set P_tilde : ℝ := (μHE[1] (frontier K_tilde)).toReal
  have hPt_nn : 0 ≤ P_tilde := ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ Real.pi * Real.sqrt ε' := by positivity
  have hdH : Metric.hausdorffDist K K_tilde ≤ Real.pi * Real.sqrt ε' := by
    refine Metric.hausdorffDist_le_of_infDist hB_nn
      (fun p hp ↦ by rw [Metric.infDist_zero_of_mem (hsub hp)]; exact hB_nn) fun q hq ↦ ?_
    set d : ℝ := Metric.infDist q K
    have hd_nn : 0 ≤ d := Metric.infDist_nonneg
    have hjoin_le := ConvexBody.planarCauchyPerimeter_mono (B := D_tilde)
      (ConvexBody.convexJoin_le (A := D) (B := ConvexBody.singleton q) hsub fun z hz ↦ by
        rw [ConvexBody.mem_singleton] at hz; exact hz ▸ hq)
    have hinc := D.planarCauchyPerimeter_convexHull_insert_sub_ge q
    change Real.sqrt ((D.planarCauchyPerimeter / 2) ^ 2 + 4 * d ^ 2) -
      D.planarCauchyPerimeter / 2 ≤ _ - D.planarCauchyPerimeter at hinc
    rw [ConvexBody.coe_mk] at hP_eq hPt_eq; rw [hP_eq] at hinc; rw [hPt_eq] at hjoin_le
    have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (show Real.sqrt ((P / 2) ^ 2 + 4 * d ^ 2) ≤ P_tilde - P / 2 by linarith) 2
    rw [Real.sq_sqrt (by positivity)] at hsq_le
    have hprod1 : P_tilde * (P_tilde - P) ≤ P_tilde * (ε' * P_tilde) :=
      mul_le_mul_of_nonneg_left hdiff hPt_nn
    have hprod2 : P_tilde * (ε' * P_tilde) ≤ (2 * Real.pi * Real.sqrt ε') ^ 2 := by
      have hpt2 : P_tilde ^ 2 ≤ (2 * Real.pi) ^ 2 := pow_le_pow_left₀ hPt_nn hperim_le 2
      rw [mul_pow, Real.sq_sqrt hε']; nlinarith
    linarith [(sq_le_sq₀ (by positivity : 0 ≤ 2 * d)
      (by positivity : 0 ≤ 2 * Real.pi * Real.sqrt ε')).mp (by nlinarith)]
  exact ⟨hdH, hdH.trans (by
    nlinarith [Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2),
      Real.sqrt_nonneg ε', Real.pi_pos])⟩

/-- **Pruned-Polytope Perimeter Ratios and Global Hausdorff Proximity.**
Given nested $1$-convex bodies `K ⊆ K_tilde` and a $1$-convex lens `L` sharing the same inradius
`r(L) = r(K_tilde) = r(K)` with `lensInradiusQuotient 1 K ≤ 1 + ε` (`0 ≤ ε`), the perimeter ratios
satisfy `1 - ε ≤ |\partial K| / |\partial L| ≤ |\partial K_tilde| / |\partial L| ≤ 1`, the
perimeter excess satisfies `|\partial K_tilde| - |\partial K| ≤ ε |\partial K_tilde|`, and
`d_H(K, K_tilde) ≤ \pi \sqrt{\varepsilon} ≤ \pi \sqrt{2} \sqrt{\varepsilon}`. -/
theorem pruned_polytope_perimeter_and_hausdorff_estimates {K K_tilde L : Set E₂} {ε : ℝ}
    (hε : 0 ≤ ε) (hK : Convex.IsLambdaConvexBody 1 K)
    (hKt : Convex.IsLambdaConvexBody 1 K_tilde) (hL : Convex.IsLambdaLens 1 L)
    (hsub : K ⊆ K_tilde) (hinr_Kt : SpaceForm.inradius K_tilde = SpaceForm.inradius K)
    (hinr_L : SpaceForm.inradius L = SpaceForm.inradius K)
    (hquot : lensInradiusQuotient 1 K ≤ 1 + ε) :
    1 - ε ≤ (μHE[1] (frontier K)).toReal / (μHE[1] (frontier L)).toReal ∧
      (μHE[1] (frontier K)).toReal / (μHE[1] (frontier L)).toReal ≤
        (μHE[1] (frontier K_tilde)).toReal / (μHE[1] (frontier L)).toReal ∧
      (μHE[1] (frontier K_tilde)).toReal / (μHE[1] (frontier L)).toReal ≤ 1 ∧
      (μHE[1] (frontier K_tilde)).toReal - (μHE[1] (frontier K)).toReal ≤
        ε * (μHE[1] (frontier K_tilde)).toReal ∧
      Metric.hausdorffDist K K_tilde ≤ Real.pi * Real.sqrt ε ∧
      Metric.hausdorffDist K K_tilde ≤ Real.pi * Real.sqrt 2 * Real.sqrt ε := by
  obtain ⟨L', hL', hpL'⟩ := Convex.exists_isLambdaLens_same_perimeter (by decide) zero_lt_one hK
  have hge1 := (reverse_inradius_quotient_ge_one (by decide) zero_lt_one hK).1
  rw [lensInradiusQuotient_eq_div_of_same_perimeter (by decide) zero_lt_one hL' hpL'.symm,
    ← hinr_L] at hge1 hquot
  obtain ⟨_, hratio_L⟩ := proximity_of_lenses_explicit zero_lt_one hε hL hL' hge1 hquot
  rw [hpL'] at hratio_L
  have hPK_pos := Convex.frontier_pos_of_isLambdaConvexBody (by decide) hK
  have hPKt_mem := planar_frontier_mem_Ioc_of_isLambdaConvexBody zero_lt_one hKt
  have hPL_pos := Convex.frontier_pos_of_isLambdaConvexBody (by decide) hL.isLambdaConvexBody
  set PK : ℝ := (μHE[1] (frontier K)).toReal
  set PKt : ℝ := (μHE[1] (frontier K_tilde)).toReal
  set PL : ℝ := (μHE[1] (frontier L)).toReal
  have hPK_le_PKt : PK ≤ PKt := by
    let D : ConvexBody E₂ := ⟨K, hK.2.1, hK.1, hK.2.2.1.mono interior_subset⟩
    let D_tilde : ConvexBody E₂ := ⟨K_tilde, hKt.2.1, hKt.1, hKt.2.2.1.mono interior_subset⟩
    have hle := ConvexBody.planarCauchyPerimeter_mono (A := D) (B := D_tilde) hsub
    rwa [D.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hK.2.2.1,
      D_tilde.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hKt.2.2.1] at hle
  have hPKt_le_PL : PKt ≤ PL :=
    (Convex.euclidean_reverse_inradius_area_le (by decide) zero_lt_one hKt hL
      (hinr_Kt.trans hinr_L.symm)).1
  have hPL_le_mul : PL ≤ (1 + ε) * PK := (div_le_iff₀ hPK_pos).mp hratio_L
  have h1_sub_le : 1 - ε ≤ PK / PL := (le_div_iff₀ hPL_pos).mpr (by nlinarith [sq_nonneg ε])
  have hPK_div_PKt : 1 - ε ≤ PK / PKt :=
    h1_sub_le.trans (div_le_div_of_nonneg_left hPK_pos.le hPKt_mem.1 hPKt_le_PL)
  have hdiff : PKt - PK ≤ ε * PKt := by linarith [(le_div_iff₀ hPKt_mem.1).mp hPK_div_PKt]
  obtain ⟨hd1, hd2⟩ := hausdorffDist_subset_convex_le_of_perimeter_diff hK.1 hK.2.1 hK.2.2.1
    hKt.1 hKt.2.1 hsub (by simpa using hPKt_mem.2) hε hdiff
  exact ⟨h1_sub_le, div_le_div_of_nonneg_right hPK_le_PKt hPL_pos.le,
    (div_le_one hPL_pos).mpr hPKt_le_PL, hdiff, hd1, hd2⟩

/-- Non-vacuity witness: an explicit three-disk $1$-convex polygon `K` of inradius `1 / 2 < 1`
for which disk pruning genuinely discards a non-touching unit disk, producing `K_tilde` with
`K ⊂ K_tilde` (`K ≠ K_tilde`), `inradius K_tilde = 1 / 2`, strict perimeter growth, and strict
lens-quotient decrease. -/
theorem pruned_polytope_strict_witness :
    ∃ K : Set E₂, Convex.IsLambdaPolytope 1 K ∧ SpaceForm.inradius K = 1 / 2 ∧
      ¬ Convex.IsLambdaLens 1 K ∧
      ∃ (o : E₂) (U : Finset S₁) (K_tilde : Set E₂),
        U.Nonempty ∧
        K_tilde = ⋂ u ∈ U, Metric.closedBall (o - (1 - SpaceForm.inradius K) • (u : E₂)) 1 ∧
        K ⊆ K_tilde ∧ K ≠ K_tilde ∧ Convex.IsLambdaPolytope 1 K_tilde ∧
        SpaceForm.inradius K_tilde = SpaceForm.inradius K ∧
        (μHE[1] (frontier K)).toReal < (μHE[1] (frontier K_tilde)).toReal ∧
        lensInradiusQuotient 1 K_tilde < lensInradiusQuotient 1 K := by
  classical
  let e₀ : S₁ := ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp⟩
  let z₁ : E₂ := (0 : E₂) + (1 / 1 - 1 / 2 : ℝ) • (e₀ : E₂)
  let z₂ : E₂ := (0 : E₂) - (1 / 1 - 1 / 2 : ℝ) • (e₀ : E₂)
  let z₃ : E₂ := WithLp.toLp 2 ![0, -(1 / 4)]
  let Z : Finset E₂ := {z₁, z₂, z₃}
  let K : Set E₂ := ⋂ z ∈ Z, Metric.closedBall z 1
  let L : Set E₂ := Convex.euclideanLens 1 0 e₀ (1 / 2)
  have hL_def : L = Metric.closedBall z₁ 1 ∩ Metric.closedBall z₂ 1 := by
    dsimp only [L, z₁, z₂]; rw [Convex.euclideanLens_def, one_div_one]
  have hL_lens : Convex.IsLambdaLens 1 L :=
    Convex.isLambdaLens_euclideanLens zero_lt_one (by norm_num) (by norm_num) 0 e₀
  have hL_inr : SpaceForm.inradius L = 1 / 2 :=
    Convex.inradius_euclideanLens (by decide) zero_lt_one (by norm_num) (by norm_num) 0 e₀
  have hK_sub_L : K ⊆ L := fun x hx ↦ hL_def ▸
    ⟨mem_iInter₂.mp hx z₁ (by simp [Z]), mem_iInter₂.mp hx z₂ (by simp [Z])⟩
  have hball_K : Metric.closedBall (0 : E₂) (1 / 2) ⊆ K := by
    have hball_L : Metric.closedBall (0 : E₂) (1 / 2) ⊆ L :=
      Convex.closedBall_subset_euclideanLens (lam := 1) (r := 1 / 2) (by norm_num) 0 e₀
    rw [hL_def] at hball_L; intro x hx; refine mem_iInter₂.mpr fun z hz ↦ ?_
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (hball_L hx).1
    · exact (hball_L hx).2
    · have hz₃_0 : dist (0 : E₂) z₃ = 1 / 4 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [z₃, Real.dist_eq]
      rw [mem_closedBall]; linarith [mem_closedBall.mp hx, dist_triangle x 0 z₃]
  have hKi : (interior K).Nonempty :=
    ⟨0, isOpen_ball.subset_interior_iff.mpr (Metric.ball_subset_closedBall.trans hball_K)
      (Metric.mem_ball_self (by norm_num))⟩
  have hK_poly : Convex.IsLambdaPolytope 1 K := by
    have h1 := Convex.isLambdaPolytope_biInter_closedBall zero_lt_one (S := Z) (by simp [Z])
      (by rw [one_div_one]; exact hKi)
    rwa [one_div_one] at h1
  have hK_inr : SpaceForm.inradius K = 1 / 2 :=
    le_antisymm ((SpaceForm.inradius_mono hK_sub_L
      (bddAbove_inscribed_radii hL_lens.isLambdaConvexBody.1.isBounded)).trans_eq hL_inr)
      (le_inradius_of_closedBall_subset hK_poly.isLambdaConvexBody.1.isBounded (by norm_num)
        hball_K)
  let v_top : E₂ := WithLp.toLp 2 ![0, Real.sqrt 3 / 2]
  have hv_ball : ∀ z : E₂, (z 0 = 1 / 2 ∨ z 0 = -(1 / 2)) → z 1 = 0 →
      v_top ∈ Metric.closedBall z 1 := fun z hz0 hz1 ↦ by
    rw [mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_one.mpr ?_
    have h0 : dist (v_top 0) (z 0) ^ 2 = 1 / 4 := by
      rcases hz0 with h0 | h0 <;> · rw [Real.dist_eq, h0]; dsimp [v_top]; norm_num
    have h1 : dist (v_top 1) (z 1) ^ 2 = 3 / 4 := by
      rw [Real.dist_eq, hz1, sub_zero, sq_abs]; dsimp [v_top]
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hv_L : v_top ∈ L := hL_def ▸ ⟨hv_ball z₁ (Or.inl (by dsimp [z₁, e₀]; norm_num))
      (by dsimp [z₁, e₀]; norm_num),
    hv_ball z₂ (Or.inr (by dsimp [z₂, e₀]; norm_num)) (by dsimp [z₂, e₀]; norm_num)⟩
  have hv_not_K : v_top ∉ K := fun hvK ↦ by
    have hsq := pow_le_pow_left₀ dist_nonneg
      (mem_closedBall.mp (mem_iInter₂.mp hvK z₃ (by simp [Z]))) 2
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at hsq
    simp [v_top, z₃, Real.dist_eq] at hsq
    have h3 : (3 / 2 : ℝ) < Real.sqrt 3 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)).symm ▸
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [le_abs_self (Real.sqrt 3 / 2 + 4⁻¹)]
  have hnot_lens : ¬ Convex.IsLambdaLens 1 K := fun hK_lens ↦ by
    have hper_eq := (Convex.frontier_and_volume_eq_of_isLambdaLens_eq_inradius (by decide)
      zero_lt_one hK_lens hL_lens (hK_inr.trans hL_inr.symm)).1
    have hper_lt := frontier_lt_of_subset_ne_convex hK_poly.isLambdaConvexBody.1
      hK_poly.isLambdaConvexBody.2.1 hKi hL_lens.isLambdaConvexBody.1
      hL_lens.isLambdaConvexBody.2.1 hK_sub_L fun hEq ↦ hv_not_K (hEq ▸ hv_L)
    linarith
  have hpruned := touching_pruned_polytope_of_centers hK_poly.isLambdaConvexBody rfl
    (by linarith [hK_inr]) (hK_inr ▸ hball_K)
  dsimp only at hpruned
  rcases hpruned with ⟨⟨U, hU_ne, hKt_U⟩, hK_sub_Kt, hKt_poly, hinr_Kt, _, _, _, hstrict⟩
  set K_tilde : Set E₂ :=
    ⋂ (z ∈ Z) (_ : dist z (0 : E₂) = 1 - SpaceForm.inradius K), Metric.closedBall z 1
  have hz₃_dist : dist z₃ (0 : E₂) ≠ 1 - SpaceForm.inradius K := by
    rw [hK_inr, EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [z₃]; norm_num
  have hv_Kt : v_top ∈ K_tilde := by
    refine mem_iInter₂.mpr fun z hz ↦ mem_iInter.mpr fun hdist ↦ ?_
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (hL_def ▸ hv_L).1
    · exact (hL_def ▸ hv_L).2
    · exact False.elim (hz₃_dist hdist)
  have hK_ne_Kt : K ≠ K_tilde := fun hEq ↦ hv_not_K (hEq ▸ hv_Kt)
  obtain ⟨hper_lt, hquot_lt⟩ := hstrict hK_ne_Kt
  exact ⟨K, hK_poly, hK_inr, hnot_lens, 0, U, K_tilde, hU_ne, hKt_U, hK_sub_Kt, hK_ne_Kt,
    hKt_poly, hinr_Kt, hper_lt, hquot_lt⟩

end Papers.arxiv_2410_06096
