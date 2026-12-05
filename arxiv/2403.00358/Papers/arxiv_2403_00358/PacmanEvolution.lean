module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.Defs
public import Papers.arxiv_2403_00358.PacmanGame

import Mathlib.Analysis.Convex.Basic
import Papers.arxiv_2403_00358.EvolutionUniqueness
import Papers.arxiv_2403_00358.GameInitialAndConvergence
import Papers.arxiv_2403_00358.SignedDistData

/-!
# General Upper Asymptotic Bound and Small Pac-Man Evolution

Upper asymptotic inclusion `lem_gote1011`, the exact interior hull
characterization `pacman_interior_nuHull_eq`, the literal formula counterexample
`pacman_formula_literal_counterexample`, and the full evolution theorem `prop_pacman` in Section
4.2 of Kuniyasu Misu, *"A game-theoretic approach to the
asymptotic behavior of solutions to an obstacle problem for the mean curvature flow equation"*
(`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `lem_gote1011`: upper asymptotic inclusion `limsupSets E ⊆ nuHull ν OMinus` under `(A1)`.
* `pacman_interior_nuHull_eq`: exact identity
  `interior (nuHull ν (pacmanObstacle R')) = Metric.ball 0 R' ∩ Metric.ball !₂[0, y_pac] ν⁻¹`.
* `pacman_formula_literal_counterexample`: counterexample refuting the literal formula at
  `0_main.tex:1095` for `ν = 1, R' = 1 / 2` and `x = (0, 9 / 20)`.
* `prop_pacman`: full Small Pac-Man asymptotic evolution sandwich.

## Source correspondence

* `0_main.tex`:
  - `1078–1092`: `\label{lem:gote1011}` (`lem_gote1011`).
  - `1093–1103`: Small Pac-Man `A^{int}` formula (`pacman_interior_nuHull_eq`,
    `pacman_formula_literal_counterexample`).
  - `1105–1134`: `\label{prop:pacman}` (`prop_pacman`).

## Formalization Notes

* At `0_main.tex:1095`, the Small Pac-Man formula writes
  `B_{R'}((0,0)) \setminus \{(p,q) \mid q \ge \sqrt{\nu^{-2}-p^2} + R' - \sqrt{\nu^{-2}-R'^2}\}`,
  omitting the factor `1 / √2` on `R'`; `pacman_formula_literal_counterexample` refutes the literal
  formula at `ν = 1, R' = 1 / 2`, while `pacman_interior_nuHull_eq` establishes the exact repaired
  identity `Metric.ball 0 R' ∩ Metric.ball !₂[0, R' / √2 - √((ν⁻¹)² - R'² / 2)] ν⁻¹`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Bornology Filter Metric Set Topology

/-! ### File-Local Euclidean Helpers -/

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_vec2_sub_vec2 (a b c d : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d]‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [norm_sq_fin2]; simp

private lemma ne_univ_of_bounded {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsBounded S) :
    S ≠ Set.univ := fun hu ↦ by
  obtain ⟨R, hR⟩ := hS.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  let w : EuclideanSpace ℝ (Fin 2) := !₂[0, max R 0 + 1]
  have hw : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR (hu ▸ mem_univ w)
  have hsq : ‖w‖ ^ 2 = (max R 0 + 1) ^ 2 := by rw [norm_sq_fin2]; simp [w]
  have hnorm : ‖w‖ = max R 0 + 1 := by nlinarith [norm_nonneg w, le_max_right R 0]
  linarith [le_max_left R 0]

/-! ### General Upper Asymptotic Bound (`lem:gote1011`) -/

/-- Upper asymptotic inclusion `limsupSets E ⊆ nuHull ν OMinus` under `(A1)` (`lem:gote1011`,
`0_main.tex:1078-1092`). -/
theorem lem_gote1011 {ν : ℝ} (hν : 0 < ν) {D0 OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    (hD0_open : IsOpen D0) (hOM_open : IsOpen OMinus) (hOM_sub : OMinus ⊆ D0)
    (hA1 : CondA1 ν D0) {E : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hE : IsClosedEvolution ν (closure D0) (closure OMinus) Set.univ E) :
    limsupSets E ⊆ nuHull ν OMinus := by
  intro x hx_ls; by_contra hx_not
  have ha : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨z_a1, R_a1, _, hD0_ball_z⟩ := (condA1_iff ν D0).mp hA1
  have hD0_bdd : IsBounded D0 := Metric.isBounded_ball.subset hD0_ball_z
  obtain ⟨R₁, hR₁⟩ := hD0_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  set R₀ := max R₁ 1; have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  have hD0_ball : D0 ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ :=
    hR₁.trans (Metric.ball_subset_ball (le_max_left _ _))
  set ψMinus := signedDistPlateau (-1) OMinus
  set ψPlus := canonicalUpperObs (-1) R₀ Set.univ
  set u0 := signedDistPlateau (-1) D0
  have hD0_u : D0 ≠ Set.univ := ne_univ_of_bounded hD0_bdd
  obtain ⟨_, R_om, hR_om, hom_ext⟩ :=
    initialPlateau_iff.mp (initialPlateau_signedDistPlateau ha (hD0_bdd.subset hOM_sub))
  have hcompat : ∀ y, ψMinus y ≤ u0 y ∧ u0 y ≤ ψPlus y := fun y ↦
    ⟨signedDistPlateau_mono ha hOM_sub hD0_u y,
      signedDistPlateau_le_canonicalUpperObs (by decide) ha hR₀ hD0_ball (subset_univ _) y⟩
  have hobs_ext : ∃ R_e > 0, ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_e →
      ψMinus y ≤ -1 ∧ -1 ≤ ψPlus y :=
    ⟨R_om, hR_om, fun y hy ↦ ⟨(hom_ext y hy).le, le_canonicalUpperObs ha R₀ Set.univ y⟩⟩
  obtain ⟨τ, hτ, c, hc, ε₀, hε₀, hgame⟩ :=
    carol_nuHull_compl_gameValue_bound hν ha hOM_sub hA1 ψPlus hx_not
  rw [limsupSets_def, mem_iInter₂] at hx_ls
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hx_ls τ hτ)
  exact notMem_closedEvolution_of_eventually_gameValue_le (d := 2) (by decide) ν
    ⟨2, lipschitzWith_signedDistPlateau (-1) OMinus⟩
    ⟨2, lipschitzWith_canonicalUpperObs (-1) R₀ Set.univ⟩
    (continuous_signedDistPlateau (-1) D0) (initialPlateau_signedDistPlateau ha hD0_bdd)
    hcompat hobs_ext (setOf_nonneg_signedDistPlateau ha hD0_open).symm
    (setOf_nonneg_signedDistPlateau ha hOM_open).symm
    (by rw [setOf_nonneg_canonicalUpperObs ha isOpen_univ, closure_univ])
    hE (hτ.trans ht).le (neg_lt_zero.mpr hc)
    (Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) (hgame t ht)) hxt

/-! ### Small Pac-Man Interior Characterization, Counterexample, and Evolution (`prop:pacman`) -/

private lemma pacman_interior_nuHull_subset {ν R' : ℝ} (hν : 0 < ν) (hR'0 : 0 < R')
    (hR'1 : R' < ν⁻¹) :
    let y_pac := R' / Real.sqrt 2 - Real.sqrt ((ν⁻¹) ^ 2 - R' ^ 2 / 2)
    interior (nuHull ν (pacmanObstacle R')) ⊆
      Metric.ball 0 R' ∩ Metric.ball !₂[0, y_pac] ν⁻¹ := by
  intro y_pac
  have hR_sq : R' ^ 2 < (ν⁻¹) ^ 2 := pow_lt_pow_left₀ hR'1 hR'0.le two_ne_zero
  have hdiff_pos : 0 < (ν⁻¹) ^ 2 - R' ^ 2 / 2 := by linarith [sq_nonneg R']
  have hsub_ball0 : nuHull ν (pacmanObstacle R') ⊆ Metric.closedBall 0 R' := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra! hgt
    have hu_pos : 0 < ‖u‖ := hR'0.trans hgt
    let e : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
    let z : EuclideanSpace ℝ (Fin 2) := (R' - ν⁻¹) • e
    have hz_in : pacmanObstacle R' ⊆ Metric.closedBall z ν⁻¹ := fun w hw ↦ by
      rw [pacmanObstacle_def] at hw
      have hw_lt : ‖w‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hw.1
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
        _ = ‖w‖ + (ν⁻¹ - R') := by
            rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
        _ ≤ ν⁻¹ := by linarith
    have hu_z := (mem_nuHull_iff.mp hu) z hz_in
    have hdiff : u - z = (‖u‖ + ν⁻¹ - R') • e := by
      dsimp only [z, e]
      rw [show u - (R' - ν⁻¹) • (‖u‖⁻¹ • u) = ‖u‖ • (‖u‖⁻¹ • u) - (R' - ν⁻¹) • (‖u‖⁻¹ • u) by
        congr 1; rw [smul_inv_smul₀ hu_pos.ne'], ← sub_smul]
      congr 1; ring
    rw [Metric.mem_closedBall, dist_eq_norm, hdiff, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by linarith)] at hu_z
    linarith
  have hsub_ypac : nuHull ν (pacmanObstacle R') ⊆ Metric.closedBall !₂[0, y_pac] ν⁻¹ :=
    fun u hu ↦ (mem_nuHull_iff.mp hu) !₂[0, y_pac] fun w hw ↦ by
      rw [pacmanObstacle_def] at hw
      rcases hw with ⟨hw_ball, hw_cone⟩
      have hw_sq : w 0 ^ 2 + w 1 ^ 2 < R' ^ 2 := by
        rw [← norm_sq_fin2]
        exact pow_lt_pow_left₀ (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball)
          (norm_nonneg w) two_ne_zero
      have hw1_lt : w 1 < R' / Real.sqrt 2 := by
        rcases le_or_gt (w 1) 0 with hle | hgt
        · exact hle.trans_lt (by positivity)
        · have h2 : w 1 ^ 2 < |w 0| ^ 2 := pow_lt_pow_left₀ (not_le.mp hw_cone) hgt.le two_ne_zero
          rw [sq_abs] at h2
          exact (sq_lt_sq₀ hgt.le (by positivity)).mp
            (by rw [div_pow, Real.sq_sqrt zero_le_two]; linarith)
      rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
        norm_sq_fin2]
      simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero, Matrix.cons_val_one]
      have hid : (R' / Real.sqrt 2 - y_pac) ^ 2 = (ν⁻¹) ^ 2 - R' ^ 2 / 2 := by
        dsimp only [y_pac]; rw [sub_sub_cancel, Real.sq_sqrt hdiff_pos.le]
      have h2 : (R' / Real.sqrt 2) ^ 2 = R' ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
      have hcalc : R' ^ 2 - 2 * y_pac * (R' / Real.sqrt 2) + y_pac ^ 2 = (ν⁻¹) ^ 2 := by
        linear_combination hid - h2
      have hy_neg : y_pac < 0 := by
        dsimp only [y_pac]
        have h1 : (R' / Real.sqrt 2) ^ 2 < (ν⁻¹) ^ 2 - R' ^ 2 / 2 := by
          rw [div_pow, Real.sq_sqrt zero_le_two]; linarith
        have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) h1
        rw [Real.sqrt_sq (by positivity)] at hlt; linarith
      nlinarith
  refine fun x hx ↦ ⟨?_, ?_⟩
  · have h1 := interior_mono hsub_ball0 hx
    rwa [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) hR'0.ne'] at h1
  · have h2 := interior_mono hsub_ypac hx
    rwa [interior_closedBall (!₂[0, y_pac] : EuclideanSpace ℝ (Fin 2)) (inv_pos.mpr hν).ne'] at h2

/-- Exact characterization of `interior (nuHull ν (pacmanObstacle R'))` (`0_main.tex:1095` repaired)
as the intersection `Metric.ball 0 R' ∩ Metric.ball !₂[0, y_pac] ν⁻¹` with
`y_pac = R' / √2 - √((ν⁻¹)² - R'² / 2)`. -/
theorem pacman_interior_nuHull_eq {ν R' : ℝ} (hν : 0 < ν) (hR'0 : 0 < R') (hR'1 : R' < ν⁻¹) :
    let y_pac := R' / Real.sqrt 2 - Real.sqrt ((ν⁻¹) ^ 2 - R' ^ 2 / 2)
    interior (nuHull ν (pacmanObstacle R')) = Metric.ball 0 R' ∩ Metric.ball !₂[0, y_pac] ν⁻¹ := by
  intro y_pac
  refine Subset.antisymm (pacman_interior_nuHull_subset hν hR'0 hR'1) ?_
  refine interior_maximal (fun x ⟨hx_ball, hx_ypac⟩ ↦ mem_nuHull_iff.mpr fun z hz_in ↦ ?_)
    (Metric.isOpen_ball.inter Metric.isOpen_ball)
  by_cases hxO : x ∈ pacmanObstacle R'
  · exact hz_in hxO
  · set c : ℝ := R' / Real.sqrt 2
    have hc_pos : 0 < c := by positivity
    have hR_sq : 2 * c ^ 2 = R' ^ 2 := by
      dsimp only [c]; rw [div_pow, Real.sq_sqrt zero_le_two]; ring
    have hdiff_pos : 0 < (ν⁻¹) ^ 2 - c ^ 2 := by
      have h1 : R' ^ 2 < (ν⁻¹) ^ 2 := pow_lt_pow_left₀ hR'1 hR'0.le two_ne_zero
      nlinarith [sq_nonneg R']
    set d : ℝ := Real.sqrt ((ν⁻¹) ^ 2 - c ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hdiff_pos
    have hyd : y_pac = c - d := by
      dsimp only [y_pac, c, d]
      rw [show R' ^ 2 / 2 = (R' / Real.sqrt 2) ^ 2 by rw [div_pow, Real.sq_sqrt zero_le_two]]
    have hnu_sq : c ^ 2 + d ^ 2 = (ν⁻¹) ^ 2 := by
      dsimp only [d]; rw [Real.sq_sqrt hdiff_pos.le]; ring
    have hcl_ball : closure (pacmanObstacle R') ⊆ Metric.closedBall z ν⁻¹ :=
      closure_minimal hz_in Metric.isClosed_closedBall
    have hzero_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (pacmanObstacle R') := by
      rw [Metric.mem_closure_iff]; intro η hη
      set t := min (η / 2) (R' / 2)
      have ht_pos : 0 < t := lt_min (half_pos hη) (half_pos hR'0)
      refine ⟨!₂[0, -t], ?_, ?_⟩
      · rw [pacmanObstacle_def]
        refine ⟨Metric.mem_ball.mpr ?_, by simp [ht_pos]⟩
        rw [dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hR'0.le, norm_sq_fin2]
        simp; nlinarith [min_le_right (η / 2) (R' / 2)]
      · rw [dist_zero_left, ← sq_lt_sq₀ (norm_nonneg _) hη.le, norm_sq_fin2]; simp
        nlinarith [min_le_left (η / 2) (R' / 2)]
    have hcorner_cl : ∀ σ : ℝ, σ ^ 2 = 1 →
        (!₂[σ * c, c] : EuclideanSpace ℝ (Fin 2)) ∈ closure (pacmanObstacle R') := fun σ hσ ↦ by
      rw [Metric.mem_closure_iff]; intro η hη
      set δ := min (c / 2) (η / 4)
      have hδ_pos : 0 < δ := lt_min (half_pos hc_pos) (by linarith)
      have hδ_c : δ ≤ c / 2 := min_le_left _ _
      have hδ_η : δ ≤ η / 4 := min_le_right _ _
      refine ⟨!₂[σ * (c - δ), c - 2 * δ], ?_, ?_⟩
      · rw [pacmanObstacle_def]
        refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
        · rw [dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hR'0.le, norm_sq_fin2]
          simp only [Fin.isValue, Matrix.cons_val_zero, mul_pow, hσ, one_mul, Matrix.cons_val_one]
          nlinarith [sq_pos_of_pos hδ_pos]
        · simp only [Set.mem_ofPred_eq, not_le, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, abs_mul, abs_of_pos (show 0 < c - δ by linarith),
            show |σ| = 1 by rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp, one_mul]
          linarith
      · rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hη.le, norm_sq_vec2_sub_vec2]
        have hsub0 : (σ * c - σ * (c - δ)) ^ 2 = δ ^ 2 := by
          rw [show σ * c - σ * (c - δ) = σ * δ by ring, mul_pow, hσ, one_mul]
        rw [hsub0]; nlinarith
    have h0_cb : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall z ν⁻¹ := hcl_ball hzero_cl
    have hp_cb : (!₂[c, c] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall z ν⁻¹ := by
      simpa using hcl_ball (hcorner_cl 1 (by norm_num))
    have hm_cb : (!₂[-c, c] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall z ν⁻¹ := by
      simpa using hcl_ball (hcorner_cl (-1) (by norm_num))
    have hx_cone : |x 0| ≤ x 1 := by
      by_contra hlt; apply hxO; rw [pacmanObstacle_def]; exact ⟨hx_ball, hlt⟩
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 < 2 * c ^ 2 := by
      have h1 := pow_lt_pow_left₀ (by simpa [Metric.mem_ball, dist_zero_right] using hx_ball)
        (norm_nonneg x) two_ne_zero
      rw [norm_sq_fin2] at h1; linarith
    have hx0_lt_c : |x 0| < c := by
      have h1 : 2 * x 0 ^ 2 < 2 * c ^ 2 := by
        nlinarith [sq_abs (x 0), pow_le_pow_left₀ (abs_nonneg (x 0)) hx_cone 2]
      rw [← sq_abs] at h1
      exact (sq_lt_sq₀ (abs_nonneg (x 0)) hc_pos.le).mp (by linarith)
    rcases le_or_gt (x 1) c with hx1_le | hx1_gt
    · set α₀ : ℝ := 1 - x 1 / c
      set α₁ : ℝ := (x 1 + x 0) / (2 * c)
      set α₂ : ℝ := (x 1 - x 0) / (2 * c)
      have hα₀ : 0 ≤ α₀ := sub_nonneg.mpr ((div_le_one hc_pos).mpr hx1_le)
      have hα₁ : 0 ≤ α₁ := div_nonneg (by linarith [abs_le.mp hx_cone]) (by positivity)
      have hα₂ : 0 ≤ α₂ := div_nonneg (by linarith [abs_le.mp hx_cone]) (by positivity)
      have hsum : α₀ + α₁ + α₂ = 1 := by dsimp only [α₀, α₁, α₂]; field_simp [hc_pos.ne']; ring
      have hcombo : α₀ • (0 : EuclideanSpace ℝ (Fin 2)) + α₁ • !₂[c, c] + α₂ • !₂[-c, c] = x := by
        ext i; fin_cases i <;> simp [α₀, α₁, α₂] <;> field_simp [hc_pos.ne'] <;> ring
      have hconv := (convex_closedBall z ν⁻¹)
      have h12 : (α₁ + α₂ = 0) ∨ 0 < α₁ + α₂ := (add_nonneg hα₁ hα₂).eq_or_lt'
      rcases h12 with hzero | hpos
      · have hx1_0 : x 1 = 0 := by
          have : α₁ + α₂ = x 1 / c := by dsimp only [α₁, α₂]; field_simp [hc_pos.ne']; ring
          rw [this, div_eq_zero_iff] at hzero; exact hzero.resolve_right hc_pos.ne'
        have hx0_0 : x 0 = 0 := abs_nonpos_iff.mp (by linarith)
        have hxeq : x = 0 := by ext i; fin_cases i <;> simp [hx0_0, hx1_0]
        rwa [hxeq]
      · have hp12 : (α₁ / (α₁ + α₂)) • (!₂[c, c] : EuclideanSpace ℝ (Fin 2)) +
            (α₂ / (α₁ + α₂)) • !₂[-c, c] ∈ Metric.closedBall z ν⁻¹ :=
          hconv hp_cb hm_cb (div_nonneg hα₁ hpos.le) (div_nonneg hα₂ hpos.le)
            (by field_simp [hpos.ne'])
        have hfull := hconv h0_cb hp12 hα₀ hpos.le (by linarith)
        rwa [show α₀ • (0 : EuclideanSpace ℝ (Fin 2)) + (α₁ + α₂) •
            ((α₁ / (α₁ + α₂)) • !₂[c, c] + (α₂ / (α₁ + α₂)) • !₂[-c, c]) = x by
          rw [← hcombo, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
            mul_div_cancel₀ _ hpos.ne', add_assoc]] at hfull
    · set a : ℝ := |z 0|
      have hcorners : (a + c) ^ 2 + (c - z 1) ^ 2 ≤ c ^ 2 + d ^ 2 := by
        rcases le_or_gt 0 (z 0) with hz0_nn | hz0_neg
        · have h1 := pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hm_cb) 2
          rw [norm_sq_fin2, ← hnu_sq] at h1; simp at h1
          have ha_eq : (-c - z 0) ^ 2 = (a + c) ^ 2 := by
            rw [show a = z 0 from abs_of_nonneg hz0_nn]; ring
          linarith
        · have h1 := pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hp_cb) 2
          rw [norm_sq_fin2, ← hnu_sq] at h1; simp at h1
          have ha_eq : (c - z 0) ^ 2 = (a + c) ^ 2 := by
            rw [show a = -z 0 from abs_of_neg hz0_neg]; ring
          linarith
      have hcz1 : c - z 1 ≤ d := by
        have hsq : (c - z 1) ^ 2 ≤ d ^ 2 := by
          nlinarith [sq_nonneg a, mul_nonneg (abs_nonneg (z 0)) hc_pos.le]
        exact (abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hd_pos.le).mp (by rwa [sq_abs]))).2
      set t : ℝ := z 1 - y_pac
      have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
      have ht_quad : 2 * a * c + a ^ 2 + t ^ 2 ≤ 2 * d * t := by
        rw [show c - z 1 = d - t by dsimp only [t]; linarith] at hcorners; linarith
      set v : ℝ := x 1 - y_pac
      have hv_ge : d < v := by dsimp only [v]; linarith
      have hx_yp_sq : x 0 ^ 2 + v ^ 2 ≤ (ν⁻¹) ^ 2 := by
        have h1 := pow_lt_pow_left₀ (by simpa [Metric.mem_ball, dist_eq_norm] using hx_ypac)
          (norm_nonneg _) two_ne_zero
        rw [norm_sq_fin2] at h1; simpa [v] using h1.le
      have hdiff_le : (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 ≤ x 0 ^ 2 + v ^ 2 := by
        have hcross : -(2 * x 0 * z 0) ≤ 2 * |x 0| * a := by
          have h1 : -(x 0 * z 0) ≤ |x 0| * |z 0| :=
            (neg_le_abs _).trans_eq (abs_mul (x 0) (z 0))
          dsimp only [a]; linarith
        have hza : z 0 ^ 2 = a ^ 2 := (sq_abs (z 0)).symm
        have h1 : (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 - (x 0 ^ 2 + v ^ 2) =
            a ^ 2 + t ^ 2 - 2 * x 0 * z 0 - 2 * v * t := by
          rw [← hza]; dsimp only [t, v]; ring
        have h2 : 2 * a * (|x 0| - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (by positivity) (by linarith)
        have h3 : 2 * t * (d - v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (by positivity) (by linarith)
        linarith
      rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (inv_pos.mpr hν).le,
        norm_sq_fin2]
      exact hdiff_le.trans hx_yp_sq

/-- Counterexample showing the literal Small Pac-Man formula at `0_main.tex:1095` fails at
`ν = 1, R' = 1 / 2` and `x = (0, 9 / 20)`. -/
theorem pacman_formula_literal_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 9 / 20]
    let litSet : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball 0 (1 / 2) \
        {y | Real.sqrt ((1 : ℝ)⁻¹ ^ 2 - y 0 ^ 2) + (1 / 2) -
          Real.sqrt ((1 : ℝ)⁻¹ ^ 2 - (1 / 2 : ℝ) ^ 2) ≤ y 1}
    x ∈ litSet ∧ x ∉ nuHull 1 (pacmanObstacle (1 / 2)) ∧
      interior (nuHull 1 (pacmanObstacle (1 / 2))) ≠ litSet := by
  intro x litSet
  have hx_ball : x ∈ Metric.ball 0 (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), norm_sq_fin2]
    simp [x]; norm_num
  have hx_lit : x ∈ litSet := by
    refine ⟨hx_ball, ?_⟩
    simp only [Set.mem_ofPred_eq, not_le, x, Fin.isValue, Matrix.cons_val_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one, one_pow,
      Real.sqrt_one, Matrix.cons_val_one]
    have hsqrt_lt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  set y_pac : ℝ := (1 / 2 : ℝ) / Real.sqrt 2 - Real.sqrt (((1 : ℝ)⁻¹) ^ 2 - (1 / 2 : ℝ) ^ 2 / 2)
  have hy_pac_neg : y_pac < 0 := by
    dsimp only [y_pac]
    have h1 : ((1 / 2 : ℝ) / Real.sqrt 2) ^ 2 < ((1 : ℝ)⁻¹) ^ 2 - (1 / 2 : ℝ) ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rw [Real.sqrt_sq (by positivity)] at hlt; linarith
  have hpac_sub : pacmanObstacle (1 / 2) ⊆ Metric.closedBall !₂[0, y_pac] 1 := by
    intro w hw
    rw [pacmanObstacle_def] at hw
    rcases hw with ⟨hw_ball, hw_cone⟩
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [← norm_sq_fin2]
      exact pow_lt_pow_left₀ (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball)
        (norm_nonneg w) two_ne_zero
    have hw1_lt : w 1 < (1 / 2 : ℝ) / Real.sqrt 2 := by
      rcases le_or_gt (w 1) 0 with hle | hgt
      · exact hle.trans_lt (by positivity)
      · have h2 : w 1 ^ 2 < |w 0| ^ 2 := pow_lt_pow_left₀ (not_le.mp hw_cone) hgt.le two_ne_zero
        rw [sq_abs] at h2
        exact (sq_lt_sq₀ hgt.le (by positivity)).mp
          (by rw [div_pow, Real.sq_sqrt zero_le_two]; linarith)
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin2]
    simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero, Matrix.cons_val_one]
    have hid : ((1 / 2 : ℝ) / Real.sqrt 2 - y_pac) ^ 2 = (1 : ℝ) - (1 / 2 : ℝ) ^ 2 / 2 := by
      dsimp only [y_pac]; rw [sub_sub_cancel, inv_one, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : ((1 / 2 : ℝ) / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
    have hcalc : (1 / 2 : ℝ) ^ 2 - 2 * y_pac * ((1 / 2 : ℝ) / Real.sqrt 2) + y_pac ^ 2 = 1 := by
      linear_combination hid - h2
    have hcross : (-2 * y_pac) * w 1 < (-2 * y_pac) * ((1 / 2 : ℝ) / Real.sqrt 2) :=
      mul_lt_mul_of_pos_left hw1_lt (by linarith)
    linarith
  have hx_not_nu : x ∉ nuHull 1 (pacmanObstacle (1 / 2)) := fun hmem ↦ by
    have hz := (mem_nuHull_iff.mp hmem) !₂[0, y_pac] (by simpa using hpac_sub)
    rw [Metric.mem_closedBall, dist_eq_norm, inv_one, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      norm_sq_fin2] at hz
    simp only [x, one_pow, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_self,
      zero_pow two_ne_zero, Matrix.cons_val_one, zero_add] at hz
    have hy_lt : 9 / 20 - y_pac ≤ 1 := by nlinarith
    have hsqrt_le : Real.sqrt (7 / 8 : ℝ) ≤ 11 / 20 + (1 / 2 : ℝ) / Real.sqrt 2 := by
      dsimp only [y_pac] at hy_lt; norm_num at hy_lt ⊢; linarith
    have hdiv_lt : (1 / 2 : ℝ) / Real.sqrt 2 < 3 / 8 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      have hsq : 1 / 2 < 3 / 8 * Real.sqrt 2 ↔ (1 / 2 : ℝ) ^ 2 < (3 / 8 * Real.sqrt 2) ^ 2 := by
        constructor <;> intro h
        · exact pow_lt_pow_left₀ h (by norm_num) two_ne_zero
        · exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp h
      rw [hsq, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hsq_lt : (11 / 20 + (1 / 2 : ℝ) / Real.sqrt 2) ^ 2 < (7 / 8 : ℝ) := by
      have h1 : 11 / 20 + (1 / 2 : ℝ) / Real.sqrt 2 < 37 / 40 := by linarith
      have h0 : (0 : ℝ) < 11 / 20 + (1 / 2 : ℝ) / Real.sqrt 2 := by positivity
      nlinarith
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 8),
      pow_le_pow_left₀ (Real.sqrt_nonneg (7 / 8)) hsqrt_le 2]
  exact ⟨hx_lit, hx_not_nu, fun heq ↦ hx_not_nu (interior_subset (heq ▸ hx_lit))⟩

/-- Full Small Pac-Man asymptotic evolution theorem (`prop:pacman`, `0_main.tex:1105-1134`):
assuming `(A1)`, both `D_t` and `E_t` satisfy `A^{int} ⊆ liminfSets · ⊆ limsupSets · ⊆ A`
for `A = nuHull ν (pacmanObstacle R')`. -/
theorem prop_pacman {ν R' : ℝ} (hν : 0 < ν) (hR'0 : 0 < R') (hR'1 : R' < ν⁻¹)
    {D0 : Set (EuclideanSpace ℝ (Fin 2))} (hD0_open : IsOpen D0)
    (hSub : pacmanObstacle R' ⊆ D0) (hA1 : CondA1 ν D0)
    {D E : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOpenEvolution ν D0 (pacmanObstacle R') Set.univ D)
    (hE : IsClosedEvolution ν (closure D0) (closure (pacmanObstacle R')) Set.univ E) :
    let A := nuHull ν (pacmanObstacle R')
    (interior A ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧ limsupSets D ⊆ A) ∧
      (interior A ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧ limsupSets E ⊆ A) := by
  intro A
  have ha : (-1 : ℝ) < 0 := by norm_num
  have hOM_open := isOpen_pacmanObstacle R'
  obtain ⟨_, _, _, hD0_ball_z⟩ := (condA1_iff ν D0).mp hA1
  have hD0_bdd : IsBounded D0 := Metric.isBounded_ball.subset hD0_ball_z
  obtain ⟨R₁, hR₁⟩ := hD0_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  set R₀ := max R₁ 1; have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  have hD0_ball : D0 ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ :=
    hR₁.trans (Metric.ball_subset_ball (le_max_left _ _))
  set ψMinus : EuclideanSpace ℝ (Fin 2) → ℝ := signedDistPlateau (-1) (pacmanObstacle R')
  set ψPlus : EuclideanSpace ℝ (Fin 2) → ℝ := canonicalUpperObs (-1) R₀ Set.univ
  set u0 : EuclideanSpace ℝ (Fin 2) → ℝ := signedDistPlateau (-1) D0
  have hψp_eq : ∀ y, ψPlus y = max (2 * R₀ + 2) 2 := fun y ↦ by
    dsimp only [ψPlus]; rw [canonicalUpperObs_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hD0_u : D0 ≠ Set.univ := ne_univ_of_bounded hD0_bdd
  obtain ⟨_, R_om, hR_om, hom_ext⟩ :=
    initialPlateau_iff.mp (initialPlateau_signedDistPlateau ha (hD0_bdd.subset hSub))
  have hcompat : ∀ y, ψMinus y ≤ u0 y ∧ u0 y ≤ ψPlus y := fun y ↦
    ⟨signedDistPlateau_mono ha hSub hD0_u y,
      signedDistPlateau_le_canonicalUpperObs (by decide) ha hR₀ hD0_ball (subset_univ _) y⟩
  have hobs_ext : ∃ R_e > 0, ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_e →
      ψMinus y ≤ -1 ∧ -1 ≤ ψPlus y :=
    ⟨R_om, hR_om, fun y hy ↦ ⟨(hom_ext y hy).le, le_canonicalUpperObs ha R₀ Set.univ y⟩⟩
  have hψp_c : Continuous ψPlus := (lipschitzWith_canonicalUpperObs (-1) R₀ Set.univ).continuous
  have hψp_pos : ∃ m_plus > 0, ∀ y, m_plus ≤ ψPlus y :=
    ⟨2, two_pos, fun y ↦ by rw [hψp_eq]; exact le_max_right _ _⟩
  have hD_lower : interior A ⊆ liminfSets D := fun x hx ↦ by
    obtain ⟨τ, hτ, c, hc, ε₀, hε₀, hgame⟩ := pacman_paul_gameValue_bound hν hR'0 hR'1 ha hSub
      hA1 hψp_c hψp_pos hx
    rw [liminfSets_def, mem_iUnion₂]
    refine ⟨τ, hτ, mem_iInter₂.mpr fun t ht ↦ mem_openEvolution_of_eventually_gameValue_ge
      (by decide) ν ⟨2, lipschitzWith_signedDistPlateau (-1) _⟩
      ⟨2, lipschitzWith_canonicalUpperObs (-1) R₀ Set.univ⟩ (continuous_signedDistPlateau (-1) D0)
      (initialPlateau_signedDistPlateau ha hD0_bdd) hcompat hobs_ext
      (setOf_pos_signedDistPlateau ha hD0_open).symm
      (setOf_pos_signedDistPlateau ha hOM_open).symm
      (setOf_pos_canonicalUpperObs ha isOpen_univ).symm hD (hτ.trans ht).le hc
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) (hgame t ht))⟩
  have hE_upper : limsupSets E ⊆ A := lem_gote1011 hν hD0_open hOM_open hSub hA1 hE
  have hDE : ∀ t > 0, D t ⊆ E t := fun t ht ↦
    isOpenEvolution_subset_isClosedEvolution hD hE subset_closure subset_closure Subset.rfl t ht.le
  exact ⟨⟨hD_lower, liminfSets_subset_limsupSets D, (limsupSets_mono hDE).trans hE_upper⟩,
    ⟨hD_lower.trans (liminfSets_mono hDE), liminfSets_subset_limsupSets E, hE_upper⟩⟩

end Papers.arxiv_2403_00358
