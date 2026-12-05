module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Francisco J.
   Cruz-Zamorano, Luis Rodríguez-Piazza, "Examples in Discrete Iteration of Arbitrary Intervals
   of Slopes", arXiv:2411.11975, https://arxiv.org/abs/2411.11975v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11975.Basic
public import Papers.arxiv_2411_11975.HerglotzRepresentation

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import PaperLib.Analysis.Complex.InnerFunction.Cowen
import PaperLib.Analysis.Complex.WolffDenjoy.ErgodicRates
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Shared Parabolic Criteria, Polar Estimates, and Singleton Slope Examples

This module provides:

1. **Shared parabolic and zero-hyperbolic-step criteria** on `ℍ`:
   `hasDenjoyWolffInfty_of_isUHPParabolic`, `isUHPParabolic_of_bounded_im_pos`,
   `isZeroHyperbolicStep_of_exists_step_eq_zero`, and
   `uhpHyperbolicStep_eq_zero_of_subseq_im_atTop`.
2. **Polar-form and argument helpers** for power-law perturbations on `ℍ`.
3. **Singleton slope cases** (`a = b ∈ [0, π]`):
   `exists_parabolic_zeroStep_slopeSet_singleton`, constructing explicit parabolic self-maps of
   zero hyperbolic step with `Slope[f, z] = {a}` for all `z ∈ ℍ`.

## Main declarations

* `Papers.arxiv_2411_11975.hasDenjoyWolffInfty_of_isUHPParabolic`
* `Papers.arxiv_2411_11975.isUHPParabolic_of_bounded_im_pos`
* `Papers.arxiv_2411_11975.isZeroHyperbolicStep_of_exists_step_eq_zero`
* `Papers.arxiv_2411_11975.uhpHyperbolicStep_eq_zero_of_subseq_im_atTop`
* `Papers.arxiv_2411_11975.exists_parabolic_zeroStep_slopeSet_singleton`

## Source correspondence

* Section 1 (`arXiv:2411.11975v1`): shared parabolic/step criteria and the degenerate singleton
  cases (`a = b`) of `\label{thm:arbitrary-slope}`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real UpperHalfPlane

namespace Papers.arxiv_2411_11975

/-! ### Part A: Shared Parabolic and Zero-Hyperbolic-Step Criteria -/

private lemma iterate_eq_cayleyToUHP_iterate_conj {f : ℂ → ℂ} (hf : IsUHPSelfMap f)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (n : ℕ) :
    f^[n] z = cayleyToUHP 1 ((fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w)))^[n]
      (cayleyFromUHP 1 z)) := by
  let g : ℂ → ℂ := fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w))
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
    cayleyFromUHP_mapsTo h1 (hf.mapsTo (cayleyToUHP_mapsTo h1 hw))
  have hit_f : ∀ m : ℕ, f^[m] z = (fun u ↦ cayleyToUHP 1 (g (cayleyFromUHP 1 u)))^[m] z := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        dsimp only [g]
        rw [cayleyToUHP_cayleyFromUHP h1 (hf.mapsTo.iterate m hz)]
        exact (cayleyToUHP_cayleyFromUHP h1 (hf.mapsTo (hf.mapsTo.iterate m hz))).symm
  rw [hit_f n, iterate_cayleyConj h1 hg_maps n hz]

/-- Every parabolic self-map of `ℍ` (with Cayley conjugate converging to `1`) has Denjoy–Wolff
point `∞`: its iterates diverge to `∞` uniformly on every compact subset of `ℍ`. -/
theorem hasDenjoyWolffInfty_of_isUHPParabolic {f : ℂ → ℂ} (hpar : IsUHPParabolic f) :
    HasDenjoyWolffInfty f := by
  rcases isUHPParabolic_iff.mp hpar with ⟨hf, _, hconv, _⟩
  refine hasDenjoyWolffInfty_iff.mpr ⟨hf, fun K hK hK_sub R ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w))
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
    cayleyFromUHP_mapsTo h1 (hf.mapsTo (cayleyToUHP_mapsTo h1 hw))
  let K' : Set ℂ := cayleyFromUHP 1 '' K
  have hK'_comp : IsCompact K' :=
    hK.image_of_continuousOn ((differentiableOn_cayleyFromUHP 1).continuousOn.mono hK_sub)
  have hK'_sub : K' ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact cayleyFromUHP_mapsTo h1 (hK_sub hz)
  have hunif : TendstoUniformlyOn (fun n w ↦ g^[n] w) (fun _ ↦ (1 : ℂ)) atTop K' :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hconv K' hK'_sub hK'_comp
  let ε : ℝ := 1 / (max R 0 + 2)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 2 := by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [le_max_right R 0])
  have hev := Metric.tendstoUniformlyOn_iff.mp hunif ε hε_pos
  filter_upwards [hev] with n hn z hzK
  have hzH : z ∈ UpperHalfPlane.upperHalfPlaneSet := hK_sub hzK
  have hwK' : cayleyFromUHP 1 z ∈ K' := ⟨z, hzK, rfl⟩
  have hdist : dist (1 : ℂ) (g^[n] (cayleyFromUHP 1 z)) < ε := hn _ hwK'
  set w := g^[n] (cayleyFromUHP 1 z)
  have hw_ball : w ∈ ball (0 : ℂ) 1 := hg_maps.iterate n (cayleyFromUHP_mapsTo h1 hzH)
  have h1w_pos : 0 < ‖(1 : ℂ) - w‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    rw [← heq, mem_ball_zero_iff, norm_one] at hw_ball
    exact lt_irrefl 1 hw_ball
  have h1w_lt : ‖(1 : ℂ) - w‖ < ε := by simpa [Complex.dist_eq] using hdist
  have h1pw_gt : 1 < ‖(1 : ℂ) + w‖ := by
    have htri := norm_sub_norm_le (2 : ℂ) ((1 : ℂ) - w)
    have heq : (2 : ℂ) - ((1 : ℂ) - w) = 1 + w := by ring
    rw [heq, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
    linarith
  rw [iterate_eq_cayleyToUHP_iterate_conj hf hzH n, cayleyToUHP_def, norm_div, norm_mul, norm_I,
    one_mul]
  have hgt_inv : 1 / ε < ‖(1 : ℂ) + w‖ / ‖(1 : ℂ) - w‖ := by
    rw [div_lt_div_iff₀ hε_pos h1w_pos]
    nlinarith
  have hR_lt : R < 1 / ε := by
    dsimp only [ε]
    rw [one_div_one_div]
    linarith [le_max_left R 0]
  exact hR_lt.trans hgt_inv

/-- If a holomorphic self-map `f : ℍ → ℍ` satisfies `Im(f z - z) > 0` and `‖f z - z‖ ≤ M` on `ℍ`,
then `f` is parabolic with Denjoy–Wolff point `∞`. -/
theorem isUHPParabolic_of_bounded_im_pos {f : ℂ → ℂ} (hf : IsUHPSelfMap f)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < (f z - z).im)
    (hbdd : ∃ M : ℝ, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖f z - z‖ ≤ M) :
    IsUHPParabolic f := by
  obtain ⟨⟨α, β, μ⟩, ⟨_, hμ, hrep⟩, _⟩ := existsUnique_herglotz_representation hf
  obtain ⟨M, hM⟩ := hbdd
  have hlim_α : Tendsto (fun y : ℝ ↦ (f ((y : ℂ) * I)).im / y) atTop (𝓝 α) := by
    have him_eq : ∀ᶠ y : ℝ in atTop,
        (f ((y : ℂ) * I)).im / y = α + ∫ t : ℝ, (1 + t ^ 2) / (t ^ 2 + y ^ 2) ∂μ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hz : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp [hy]
      have hint := TauCeti.integrable_nevanlinnaKernel hz μ
      have him_int : (∫ t : ℝ, TauCeti.nevanlinnaKernel ((y : ℂ) * I) t ∂μ).im =
          ∫ t : ℝ, (TauCeti.nevanlinnaKernel ((y : ℂ) * I) t).im ∂μ :=
        (Complex.imCLM.integral_comp_comm hint).symm
      rw [hrep _ hz, herglotzGeneralExpr_def, add_im, add_im, him_int]
      simp only [mul_im, ofReal_re, ofReal_im, zero_mul, I_im, mul_one, add_zero,
        TauCeti.nevanlinnaKernel_im, normSq_apply, sub_re, sub_im]
      rw [add_div, mul_div_cancel_right₀ _ hy.ne', ← integral_div]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      have hx0 : ((y : ℂ) * I).re = 0 := by simp
      simp only [hx0]
      have hsq : (t - 0) * (t - 0) + (0 - y) * (0 - y) = t ^ 2 + y ^ 2 := by ring
      rw [hsq]
      field_simp [hy.ne']
    have hdom : Tendsto (fun y : ℝ ↦ ∫ t : ℝ, (1 + t ^ 2) / (t ^ 2 + y ^ 2) ∂μ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
        ?_ ?_ (integrable_const (1 : ℝ)) (ae_of_all _ fun t ↦ ?_)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
        refine Continuous.aestronglyMeasurable ?_
        refine (continuous_const.add (continuous_pow 2)).div
          ((continuous_pow 2).add continuous_const) fun t ↦ ?_
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
        refine ae_of_all _ fun t ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
        have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      · have hden : Tendsto (fun y : ℝ ↦ t ^ 2 + y ^ 2) atTop atTop :=
          tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
        exact tendsto_const_nhds.div_atTop hden
    exact ((tendsto_const_nhds.add hdom).congr' (him_eq.mono fun _ h ↦ h.symm)).trans (by simp)
  have hlim_one : Tendsto (fun y : ℝ ↦ (f ((y : ℂ) * I)).im / y) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun y : ℝ ↦ (f ((y : ℂ) * I)).im / y - 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle : ∀ᶠ y : ℝ in atTop,
          ‖(f ((y : ℂ) * I)).im / y - 1‖ ≤ max M 0 / y := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hz : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp [hy]
        have hsub : (f ((y : ℂ) * I)).im / y - 1 = (f ((y : ℂ) * I) - (y : ℂ) * I).im / y := by
          rw [sub_im]; simp [sub_div, div_self hy.ne']
        rw [hsub, Real.norm_eq_abs, abs_div, abs_of_pos hy]
        exact div_le_div_of_nonneg_right
          ((abs_im_le_norm _).trans ((hM _ hz).trans (le_max_left M 0))) hy.le
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_id)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hle
    simpa using hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hα1 : α = 1 := tendsto_nhds_unique hlim_α hlim_one
  refine (isUHPParabolic_iff_exists_herglotz hf).mpr ⟨β, μ, ?_, ?_⟩
  · refine (isRepresentedByPair_def f β μ).mpr ⟨hμ, fun z hz ↦ ?_⟩
    simpa [hα1] using hrep z hz
  · by_contra hboth
    push Not at hboth
    rcases hboth with ⟨rfl, rfl⟩
    have hI : I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
    have hfI : f I = I := by
      rw [hrep I hI, hα1, herglotzGeneralExpr_def]; simp
    have hpos := him I hI
    rw [hfI, sub_self, zero_im] at hpos
    exact lt_irrefl 0 hpos

/-- For a parabolic self-map `f : ℍ → ℍ`, if the hyperbolic step vanishes at a single point
`z₀ ∈ ℍ`, then `f` has zero hyperbolic step everywhere on `ℍ`. -/
theorem isZeroHyperbolicStep_of_exists_step_eq_zero {f : ℂ → ℂ} (hpar : IsUHPParabolic f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) (hstep : uhpHyperbolicStep f z₀ = 0) :
    IsZeroHyperbolicStep f := by
  rcases isUHPParabolic_iff.mp hpar with ⟨hf, _, hconv, hang⟩
  let g : ℂ → ℂ := fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w))
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (differentiableOn_cayleyFromUHP 1).comp
      (hf.differentiableOn.comp (differentiableOn_cayleyToUHP h1) (cayleyToUHP_mapsTo h1))
      (fun w hw ↦ hf.mapsTo (cayleyToUHP_mapsTo h1 hw))
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
    cayleyFromUHP_mapsTo h1 (hf.mapsTo (cayleyToUHP_mapsTo h1 hw))
  have hcowen := Complex.hasCowenType_of_denjoyWolff_sphere hg_diff hg_maps
    (mem_sphere_zero_iff_norm.mpr h1) (fun w hw ↦ hconv.tendsto_at hw)
  have hdist_conj : ∀ {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (n : ℕ),
      uhpHyperbolicDist (f^[n + 1] z) (f^[n] z) =
        2 * TauCeti.hyperbolicDist (g^[n + 1] (cayleyFromUHP 1 z))
          (g^[n] (cayleyFromUHP 1 z)) := by
    intro z hz n
    rw [uhpHyperbolicDist_of_mem (hf.mapsTo.iterate (n + 1) hz) (hf.mapsTo.iterate n hz),
      Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
    congr 2
    · dsimp only [UpperHalfPlane.coe_mk]
      rw [iterate_eq_cayleyToUHP_iterate_conj hf hz (n + 1)]
      have h := cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate (n + 1) (cayleyFromUHP_mapsTo h1 hz))
      rw [cayleyFromUHP_def, one_mul] at h
      exact h
    · dsimp only [UpperHalfPlane.coe_mk]
      rw [iterate_eq_cayleyToUHP_iterate_conj hf hz n]
      have h := cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate n (cayleyFromUHP_mapsTo h1 hz))
      rw [cayleyFromUHP_def, one_mul] at h
      exact h
  have hdp : Complex.HasCowenType g .doublyParabolic := by
    rcases hcowen with hdp | hhyp | hsp
    · exact hdp
    · obtain ⟨p', _, hconv', δ, _, hδ1, hang'⟩ :=
        Complex.exists_hasAngularDerivAt_lt_one_of_hyperbolic hg_diff hg_maps hhyp
      have hp1 : p' = 1 := tendsto_nhds_unique (hconv'.tendsto_at (mem_ball_self one_pos))
        (hconv.tendsto_at (mem_ball_self one_pos))
      subst hp1
      have hdeq : (δ : ℂ) = (1 : ℂ) := hang'.unique_deriv hang
      have : δ = 1 := by exact_mod_cast hdeq
      linarith
    · rw [Complex.hasCowenType_simplyParabolic_iff] at hsp
      obtain ⟨s, hs, hmod⟩ := hsp
      rw [Complex.hasCowenModel_iff] at hmod
      obtain ⟨V, hmodV⟩ := hmod
      rw [Complex.hasCowenModelFor_iff] at hmodV
      obtain ⟨_, ψ, hψ_diff, hψ_maps, _, _, hsemi⟩ := hmodV
      exfalso
      let w₀ : ℂ := cayleyFromUHP 1 z₀
      have hw₀ : w₀ ∈ ball (0 : ℂ) 1 := cayleyFromUHP_mapsTo h1 hz₀
      have ht := tendsto_uhpHyperbolicStepSeq hf hz₀
      rw [hstep] at ht
      have hψ0 : ψ w₀ ∈ UpperHalfPlane.upperHalfPlaneSet := hψ_maps hw₀
      let u₀ : ℍ := ⟨ψ w₀, hψ0⟩
      have hψ_it : ∀ n : ℕ, ψ (g^[n] w₀) = ψ w₀ + (n : ℂ) * (s : ℂ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Function.iterate_succ_apply', hsemi _ (hg_maps.iterate n hw₀), ih]
            push_cast; ring
      have hlow : ∀ n : ℕ, 2 * Real.arsinh (1 / (2 * u₀.im)) ≤
          uhpHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀) := by
        intro n
        rw [hdist_conj hz₀ n]
        let Φ : ℂ → ℂ := fun z ↦ ψ (cayleyFromUHP 1 z)
        have hΦ_diff : DifferentiableOn ℂ Φ UpperHalfPlane.upperHalfPlaneSet :=
          hψ_diff.comp (differentiableOn_cayleyFromUHP 1) (cayleyFromUHP_mapsTo h1)
        have hΦ_maps : MapsTo Φ UpperHalfPlane.upperHalfPlaneSet
            UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦
          hψ_maps (cayleyFromUHP_mapsTo h1 hz)
        let w₁ : ℍ := ⟨cayleyToUHP 1 (g^[n + 1] w₀),
          cayleyToUHP_mapsTo h1 (hg_maps.iterate (n + 1) hw₀)⟩
        let w₂ : ℍ := ⟨cayleyToUHP 1 (g^[n] w₀),
          cayleyToUHP_mapsTo h1 (hg_maps.iterate n hw₀)⟩
        have hsp := Fuchsian.dist_map_le_of_differentiableOn_upperHalfPlane hΦ_diff hΦ_maps w₁ w₂
        have hΦw₁ : Φ w₁ = ψ (g^[n + 1] w₀) := by
          dsimp only [Φ, w₁, UpperHalfPlane.coe_mk]
          rw [cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate (n + 1) hw₀)]
        have hΦw₂ : Φ w₂ = ψ (g^[n] w₀) := by
          dsimp only [Φ, w₂, UpperHalfPlane.coe_mk]
          rw [cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate n hw₀)]
        have hw_dist : dist w₁ w₂ =
            2 * TauCeti.hyperbolicDist (g^[n + 1] w₀) (g^[n] w₀) := by
          rw [Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
          congr 2
          · dsimp only [w₁, UpperHalfPlane.coe_mk]
            have h := cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate (n + 1) hw₀)
            rw [cayleyFromUHP_def, one_mul] at h
            exact h
          · dsimp only [w₂, UpperHalfPlane.coe_mk]
            have h := cayleyFromUHP_cayleyToUHP h1 (hg_maps.iterate n hw₀)
            rw [cayleyFromUHP_def, one_mul] at h
            exact h
        have hconst_dist : dist (⟨ψ (g^[n + 1] w₀), hψ_maps (hg_maps.iterate (n + 1) hw₀)⟩ : ℍ)
            ⟨ψ (g^[n] w₀), hψ_maps (hg_maps.iterate n hw₀)⟩ =
            2 * Real.arsinh (1 / (2 * u₀.im)) := by
          rw [UpperHalfPlane.dist_eq]
          congr 2
          have him1 : (ψ (g^[n + 1] w₀)).im = u₀.im := by rw [hψ_it (n + 1)]; simp [u₀]
          have him0 : (ψ (g^[n] w₀)).im = u₀.im := by rw [hψ_it n]; simp [u₀]
          have hcd : dist (ψ (g^[n + 1] w₀)) (ψ (g^[n] w₀)) = 1 := by
            rw [Complex.dist_eq, hψ_it (n + 1), hψ_it n]
            have hsub : ψ w₀ + ((n + 1 : ℕ) : ℂ) * (s : ℂ) -
                (ψ w₀ + (n : ℂ) * (s : ℂ)) = (s : ℂ) := by push_cast; ring
            rw [hsub, Complex.norm_real]
            rcases hs with rfl | rfl <;> norm_num
          have hden : √((ψ (g^[n + 1] w₀)).im * (ψ (g^[n] w₀)).im) = u₀.im := by
            rw [him1, him0, ← sq, Real.sqrt_sq u₀.im_pos.le]
          change dist (ψ (g^[n + 1] w₀)) (ψ (g^[n] w₀)) /
            (2 * √((ψ (g^[n + 1] w₀)).im * (ψ (g^[n] w₀)).im)) = 1 / (2 * u₀.im)
          rw [hcd, hden]
        calc 2 * Real.arsinh (1 / (2 * u₀.im))
            = dist (⟨ψ (g^[n + 1] w₀), hψ_maps (hg_maps.iterate (n + 1) hw₀)⟩ : ℍ)
                ⟨ψ (g^[n] w₀), hψ_maps (hg_maps.iterate n hw₀)⟩ := hconst_dist.symm
          _ = dist (⟨Φ w₁, hΦ_maps w₁.2⟩ : ℍ) ⟨Φ w₂, hΦ_maps w₂.2⟩ := by
              congr 1 <;> exact UpperHalfPlane.ext (by simp [hΦw₁, hΦw₂])
          _ ≤ dist w₁ w₂ := hsp
          _ = 2 * TauCeti.hyperbolicDist (g^[n + 1] w₀) (g^[n] w₀) := hw_dist
      have hlim_ge := ge_of_tendsto' ht hlow
      have hpos : 0 < 2 * Real.arsinh (1 / (2 * u₀.im)) := by
        have : 0 < 1 / (2 * u₀.im) := div_pos one_pos (mul_pos two_pos u₀.im_pos)
        linarith [Real.arsinh_pos_iff.mpr this]
      linarith
  refine isZeroHyperbolicStep_iff.mpr ⟨hf, fun z hz ↦ ?_⟩
  have hw : cayleyFromUHP 1 z ∈ ball (0 : ℂ) 1 := cayleyFromUHP_mapsTo h1 hz
  have hdp_lim := Complex.hyperbolicDist_iterate_tendsto_zero_of_doublyParabolic hg_diff hg_maps
    hdp (hg_maps hw) hw
  have hlim0 : Tendsto (fun n ↦ uhpHyperbolicDist (f^[n + 1] z) (f^[n] z)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ 2 * TauCeti.hyperbolicDist (g^[n + 1] (cayleyFromUHP 1 z))
        (g^[n] (cayleyFromUHP 1 z))) atTop (𝓝 0) := by
      simpa [Function.iterate_succ_apply] using hdp_lim.const_mul 2
    exact h2.congr fun n ↦ (hdist_conj hz n).symm
  exact tendsto_nhds_unique (tendsto_uhpHyperbolicStepSeq hf hz) hlim0

/-- If `f : ℍ → ℍ` has uniformly bounded Euclidean step `‖f z - z‖ ≤ M` and an orbit subsequence
`f^[φ k] z₀` has imaginary part tending to `+∞`, then `uhpHyperbolicStep f z₀ = 0`. -/
theorem uhpHyperbolicStep_eq_zero_of_subseq_im_atTop {f : ℂ → ℂ} (hf : IsUHPSelfMap f)
    (hbdd : ∃ M : ℝ, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖f z - z‖ ≤ M)
    {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (him : Tendsto (fun k ↦ (f^[φ k] z₀).im) atTop atTop) :
    uhpHyperbolicStep f z₀ = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hM₀ : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖f z - z‖ ≤ M₀ := fun z hz ↦
    (hM z hz).trans (le_max_left M 0)
  have him_next : Tendsto (fun k ↦ (f^[φ k + 1] z₀).im) atTop atTop := by
    have hsub : Tendsto (fun k ↦ (f^[φ k] z₀).im - M₀) atTop atTop :=
      him.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun k ↦ ?_) hsub
    have hzk : f^[φ k] z₀ ∈ UpperHalfPlane.upperHalfPlaneSet := hf.mapsTo.iterate (φ k) hz₀
    have h1 := (neg_le_abs _).trans (abs_im_le_norm (f (f^[φ k] z₀) - f^[φ k] z₀))
    have h2 := hM₀ _ hzk
    rw [sub_im] at h1
    rw [Function.iterate_succ_apply']
    linarith
  have hprod : Tendsto (fun k ↦ (f^[φ k + 1] z₀).im * (f^[φ k] z₀).im) atTop atTop :=
    him_next.atTop_mul_atTop₀ him
  have hden : Tendsto (fun k ↦ 2 * √((f^[φ k + 1] z₀).im * (f^[φ k] z₀).im)) atTop atTop :=
    (tendsto_atTop_atTop_of_monotone Real.sqrt_monotone
      (fun b ↦ ⟨max b 0 ^ 2, by rw [Real.sqrt_sq (le_max_right b 0)]; exact le_max_left b 0⟩)).comp
      hprod |>.const_mul_atTop two_pos
  have hratio : Tendsto (fun k ↦ M₀ / (2 * √((f^[φ k + 1] z₀).im * (f^[φ k] z₀).im)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hupper : Tendsto (fun k ↦ 2 * Real.arsinh
      (M₀ / (2 * √((f^[φ k + 1] z₀).im * (f^[φ k] z₀).im)))) atTop (𝓝 0) := by
    simpa [Real.arsinh_zero] using (Real.continuous_arsinh.tendsto 0 |>.comp hratio).const_mul 2
  have hsub_lim0 : Tendsto (fun k ↦ uhpHyperbolicDist (f^[φ k + 1] z₀) (f^[φ k] z₀))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ uhpHyperbolicDist_nonneg _ _) (fun k ↦ ?_)
    have hz1 : f^[φ k + 1] z₀ ∈ UpperHalfPlane.upperHalfPlaneSet :=
      hf.mapsTo.iterate (φ k + 1) hz₀
    have hz2 : f^[φ k] z₀ ∈ UpperHalfPlane.upperHalfPlaneSet := hf.mapsTo.iterate (φ k) hz₀
    rw [uhpHyperbolicDist_of_mem hz1 hz2, UpperHalfPlane.dist_eq]
    have hle_num : dist (f^[φ k + 1] z₀) (f^[φ k] z₀) ≤ M₀ := by
      rw [Complex.dist_eq, Function.iterate_succ_apply']
      exact hM₀ _ hz2
    have hden_pos : 0 < 2 * √((f^[φ k + 1] z₀).im * (f^[φ k] z₀).im) := by
      have h1 : 0 < (f^[φ k + 1] z₀).im := hz1
      have h2 : 0 < (f^[φ k] z₀).im := hz2
      positivity
    have hdiv : dist (f^[φ k + 1] z₀) (f^[φ k] z₀) /
        (2 * √((f^[φ k + 1] z₀).im * (f^[φ k] z₀).im)) ≤
        M₀ / (2 * √((f^[φ k + 1] z₀).im * (f^[φ k] z₀).im)) :=
      div_le_div_of_nonneg_right hle_num hden_pos.le
    exact mul_le_mul_of_nonneg_left (Real.arsinh_strictMono.monotone hdiv) (by norm_num)
  have hsub_lim := (tendsto_uhpHyperbolicStepSeq hf hz₀).comp hφ
  exact tendsto_nhds_unique hsub_lim hsub_lim0

/-! ### Polar Form and Argument Helpers -/

/-- Polar form of `(a : ℂ) * exp (θ * I) / u ^ (r : ℂ)` for nonzero `u : ℂ`. -/
theorem polar_div_cpow_of_ne_zero {a θ r : ℝ} {u : ℂ} (hu : u ≠ 0) :
    (a : ℂ) * Complex.exp ((θ : ℂ) * I) / u ^ (r : ℂ) =
      ((a / ‖u‖ ^ r : ℝ) : ℂ) * Complex.exp (((θ - r * Complex.arg u : ℝ) : ℂ) * I) := by
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hrpow_ne : (‖u‖ ^ r : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnorm_pos r).ne'
  have hcpow : u ^ (r : ℂ) =
      ((‖u‖ ^ r : ℝ) : ℂ) * Complex.exp (((r * Complex.arg u : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hu, Complex.log]
    have harg_mul : ((Real.log ‖u‖ : ℂ) + (Complex.arg u : ℂ) * I) * (r : ℂ) =
        ((Real.log ‖u‖ * r : ℝ) : ℂ) + ((r * Complex.arg u : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [harg_mul, Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hnorm_pos]
  rw [hcpow]
  have hexp_ne : Complex.exp (((r * Complex.arg u : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hcoe_ne : ((‖u‖ ^ r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpow_ne
  rw [div_eq_iff (mul_ne_zero hcoe_ne hexp_ne)]
  have hexp_mul : Complex.exp (((θ - r * Complex.arg u : ℝ) : ℂ) * I) *
      Complex.exp (((r * Complex.arg u : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  calc (a : ℂ) * Complex.exp ((θ : ℂ) * I)
      = ((a / ‖u‖ ^ r : ℝ) : ℂ) * ((‖u‖ ^ r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) := by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hrpow_ne]
    _ = ((a / ‖u‖ ^ r : ℝ) : ℂ) * Complex.exp (((θ - r * Complex.arg u : ℝ) : ℂ) * I) *
          (((‖u‖ ^ r : ℝ) : ℂ) * Complex.exp (((r * Complex.arg u : ℝ) : ℂ) * I)) := by
        rw [← hexp_mul]; ring

/-- Real part of `(a : ℂ) * exp (θ * I) / u ^ (r : ℂ)` for nonzero `u : ℂ`. -/
theorem polar_div_cpow_re {a θ r : ℝ} {u : ℂ} (hu : u ≠ 0) :
    ((a : ℂ) * Complex.exp ((θ : ℂ) * I) / u ^ (r : ℂ)).re =
      (a / ‖u‖ ^ r) * Real.cos (θ - r * Complex.arg u) := by
  rw [polar_div_cpow_of_ne_zero hu, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `(a : ℂ) * exp (θ * I) / u ^ (r : ℂ)` for nonzero `u : ℂ`. -/
theorem polar_div_cpow_im {a θ r : ℝ} {u : ℂ} (hu : u ≠ 0) :
    ((a : ℂ) * Complex.exp ((θ : ℂ) * I) / u ^ (r : ℂ)).im =
      (a / ‖u‖ ^ r) * Real.sin (θ - r * Complex.arg u) := by
  rw [polar_div_cpow_of_ne_zero hu, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

/-- Norm of `(a : ℂ) * exp (θ * I) / u ^ (r : ℂ)` for `a ≥ 0` and nonzero `u : ℂ`. -/
theorem polar_div_cpow_norm {a θ r : ℝ} (ha : 0 ≤ a) {u : ℂ} (hu : u ≠ 0) :
    ‖(a : ℂ) * Complex.exp ((θ : ℂ) * I) / u ^ (r : ℂ)‖ = a / ‖u‖ ^ r := by
  rw [polar_div_cpow_of_ne_zero hu, norm_mul, Complex.norm_real,
    Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (div_nonneg ha (Real.rpow_nonneg (norm_nonneg u) r))]

/-- A complex number in the open upper half-plane has principal argument in `(0, π)`. -/
theorem arg_mem_Ioo_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    Complex.arg u ∈ Ioo (0 : ℝ) Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hu.le) fun h ↦
      hu.ne' (Complex.arg_eq_zero_iff.mp h.symm).2,
    Complex.arg_lt_pi_iff.mpr (Or.inr hu.ne')⟩

/-- Upper bound `arg z ≤ (π / 2) * (z.im / z.re)` in the open first quadrant. -/
theorem arg_le_pi_div_two_mul_im_div_re {z : ℂ} (hx : 0 < z.re) (hy : 0 < z.im) :
    Complex.arg z ≤ (Real.pi / 2) * (z.im / z.re) := by
  have harg_pos : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hy.le
  have harg_le : Complex.arg z ≤ Real.pi / 2 :=
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hx)).le
  have hsin := Real.mul_le_sin harg_pos harg_le
  rw [Complex.sin_arg] at hsin
  have hnorm_ge : z.re ≤ ‖z‖ := (le_abs_self _).trans (abs_re_le_norm z)
  have hdiv : z.im / ‖z‖ ≤ z.im / z.re := div_le_div_of_nonneg_left hy.le hx hnorm_ge
  have h1 : 2 / Real.pi * Complex.arg z ≤ z.im / z.re := hsin.trans hdiv
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi / 2)
  have hcancel : Real.pi / 2 * (2 / Real.pi * Complex.arg z) = Complex.arg z := by
    field_simp [Real.pi_pos.ne']
  rwa [hcancel] at h2

/-- Upper bound `π - arg z ≤ (π / 2) * (z.im / (-z.re))` in the open second quadrant. -/
theorem pi_sub_arg_le_pi_div_two_mul_im_div_neg_re {z : ℂ} (hx : z.re < 0) (hy : 0 < z.im) :
    Real.pi - Complex.arg z ≤ (Real.pi / 2) * (z.im / (-z.re)) := by
  have harg_mem := arg_mem_Ioo_of_im_pos hy
  have harg_ge : Real.pi / 2 ≤ Complex.arg z := by
    by_contra hlt
    push Not at hlt
    rcases Complex.arg_lt_pi_div_two_iff.mp hlt with hre | him
    · linarith
    · rcases him with him | rfl
      · linarith
      · simp at hy
  have hsub_nonneg : 0 ≤ Real.pi - Complex.arg z := by linarith [harg_mem.2]
  have hsub_le : Real.pi - Complex.arg z ≤ Real.pi / 2 := by linarith
  have hsin := Real.mul_le_sin hsub_nonneg hsub_le
  rw [Real.sin_pi_sub, Complex.sin_arg] at hsin
  have hnorm_ge : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (abs_re_le_norm z)
  have hdiv : z.im / ‖z‖ ≤ z.im / (-z.re) :=
    div_le_div_of_nonneg_left hy.le (by linarith) hnorm_ge
  have h1 : 2 / Real.pi * (Real.pi - Complex.arg z) ≤ z.im / (-z.re) := hsin.trans hdiv
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi / 2)
  have hcancel : Real.pi / 2 * (2 / Real.pi * (Real.pi - Complex.arg z)) =
      Real.pi - Complex.arg z := by field_simp [Real.pi_pos.ne']
  rwa [hcancel] at h2

private lemma slopeSet_eq_singleton_of_tendsto_arg {f : ℂ → ℂ} (hpar : IsUHPParabolic f)
    (h0 : IsZeroHyperbolicStep f) {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (hlim : Tendsto (fun n ↦ Complex.arg (f^[n] z₀)) atTop (𝓝 a)) :
    ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, slopeSet f z = {a} := by
  obtain ⟨u, v, _, _, _, hIcc⟩ := slopeSet_eq_Icc_of_isUHPParabolic_isZeroHyperbolicStep hpar h0
  have hS0 : slopeSet f z₀ = {a} := by
    ext s
    rw [mem_slopeSet_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, φ, hφ, hφlim⟩
      exact tendsto_nhds_unique hφlim (hlim.comp hφ.tendsto_atTop)
    · rintro rfl
      exact ⟨ha, id, strictMono_id, hlim⟩
  have hIcc_eq : Icc u v = {a} := (hIcc z₀ hz₀).symm.trans hS0
  intro z hz
  rw [hIcc z hz, hIcc_eq]

/-! ### Part B: Singleton Slope Cases (`a = b ∈ [0, π]`) -/

private def slopeZeroMap (z : ℂ) : ℂ :=
  z + 1 + Complex.I / (z + Complex.I) ^ ((1 / 2 : ℝ) : ℂ)

private lemma slopeZeroMap_diff :
    DifferentiableOn ℂ slopeZeroMap UpperHalfPlane.upperHalfPlaneSet := by
  refine ((differentiableOn_id.add (differentiableOn_const 1)).add ?_)
  refine (differentiableOn_const Complex.I).div ?_ ?_
  · intro z hz
    have hmem : z + Complex.I ∈ Complex.slitPlane :=
      Or.inr (by simp; linarith [show 0 < z.im from hz])
    exact ((differentiableAt_id.add (differentiableAt_const _)).cpow_const
      hmem).differentiableWithinAt
  · intro z hz
    have hne : z + Complex.I ≠ 0 := fun h0 ↦ by
      have := congrArg im h0; simp at this; linarith [show 0 < z.im from hz]
    rw [Complex.cpow_def_of_ne_zero hne]
    exact Complex.exp_ne_zero _

private lemma slopeZeroMap_step_eq (z : ℂ) :
    slopeZeroMap z - z =
      1 + ((1 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) /
        (z + Complex.I) ^ ((1 / 2 : ℝ) : ℂ) := by
  have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [slopeZeroMap, hexp, Complex.ofReal_one, one_mul]
  ring

private lemma slopeZeroMap_pert_bounds {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 < (slopeZeroMap z - z).im ∧ 1 < (slopeZeroMap z - z).re ∧ ‖slopeZeroMap z - z‖ ≤ 2 := by
  have him_u : 1 < (z + Complex.I).im := by
    simp only [add_im, I_im]
    linarith [show 0 < z.im from hz]
  have hu_pos : 0 < (z + Complex.I).im := by linarith
  have hu_ne : z + Complex.I ≠ 0 := fun h0 ↦ by simp [h0] at hu_pos
  have harg_u := arg_mem_Ioo_of_im_pos hu_pos
  have hphi_pos : 0 < Real.pi / 2 - (1 / 2 : ℝ) * Complex.arg (z + Complex.I) := by
    linarith [harg_u.2]
  have hphi_lt : Real.pi / 2 - (1 / 2 : ℝ) * Complex.arg (z + Complex.I) < Real.pi / 2 := by
    linarith [harg_u.1]
  have hnorm_u : 1 < ‖z + Complex.I‖ := him_u.trans_le ((le_abs_self _).trans (abs_im_le_norm _))
  have hrpow_pos : 0 < ‖z + Complex.I‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hrpow_ge1 : 1 ≤ ‖z + Complex.I‖ ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow hnorm_u.le (by norm_num)
  rw [slopeZeroMap_step_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_im, one_im, zero_add, polar_div_cpow_im (a := 1) hu_ne]
    exact mul_pos (div_pos one_pos hrpow_pos)
      (Real.sin_pos_of_pos_of_lt_pi hphi_pos (by linarith [Real.pi_pos]))
  · rw [add_re, one_re, polar_div_cpow_re (a := 1) hu_ne]
    have hcos : 0 < Real.cos (Real.pi / 2 - (1 / 2 : ℝ) * Complex.arg (z + Complex.I)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hphi_lt⟩
    linarith [mul_pos (div_pos one_pos hrpow_pos) hcos]
  · calc ‖(1 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) /
            (z + Complex.I) ^ ((1 / 2 : ℝ) : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖((1 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) /
            (z + Complex.I) ^ ((1 / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = 1 + 1 / ‖z + Complex.I‖ ^ (1 / 2 : ℝ) := by
          rw [norm_one, polar_div_cpow_norm (a := 1) zero_le_one hu_ne]
      _ ≤ 1 + 1 := by linarith [div_le_one_of_le₀ hrpow_ge1 hrpow_pos.le]
      _ = 2 := by norm_num

private lemma sqrt_four_eq_two : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma slopeZeroMap_props :
    HasDenjoyWolffInfty slopeZeroMap ∧ IsUHPParabolic slopeZeroMap ∧
      IsZeroHyperbolicStep slopeZeroMap ∧
      Tendsto (fun n ↦ (slopeZeroMap^[n] Complex.I).im) atTop atTop ∧
      Tendsto (fun n ↦ Complex.arg (slopeZeroMap^[n] Complex.I)) atTop (𝓝 0) := by
  have hself : IsUHPSelfMap slopeZeroMap :=
    isUHPSelfMap_iff.mpr ⟨slopeZeroMap_diff, fun z hz ↦ by
      have h := (slopeZeroMap_pert_bounds hz).1
      rw [sub_im] at h
      change 0 < (slopeZeroMap z).im
      linarith [show 0 < z.im from hz]⟩
  have hpar : IsUHPParabolic slopeZeroMap :=
    isUHPParabolic_of_bounded_im_pos hself (fun z hz ↦ (slopeZeroMap_pert_bounds hz).1)
      ⟨2, fun z hz ↦ (slopeZeroMap_pert_bounds hz).2.2⟩
  have hdw : HasDenjoyWolffInfty slopeZeroMap := hasDenjoyWolffInfty_of_isUHPParabolic hpar
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
  let zn : ℕ → ℂ := fun n ↦ slopeZeroMap^[n] Complex.I
  have hzn_mem : ∀ n, zn n ∈ UpperHalfPlane.upperHalfPlaneSet := fun n ↦ hself.mapsTo.iterate n hI
  have hzn_step : ∀ n, zn (n + 1) = slopeZeroMap (zn n) := fun n ↦
    Function.iterate_succ_apply' slopeZeroMap n Complex.I
  have hxn_ge : ∀ n : ℕ, (n : ℝ) ≤ (zn n).re := by
    intro n
    induction n with
    | zero => simp [zn]
    | succ n ih =>
        rw [hzn_step n]
        have h := (slopeZeroMap_pert_bounds (hzn_mem n)).2.1
        rw [sub_re] at h
        push_cast; linarith
  have hyn_ge1 : ∀ n : ℕ, 1 ≤ (zn n).im := by
    intro n
    induction n with
    | zero => simp [zn]
    | succ n ih =>
        rw [hzn_step n]
        have h := (slopeZeroMap_pert_bounds (hzn_mem n)).1
        rw [sub_im] at h
        linarith
  have hnorm_le : ∀ n : ℕ, ‖zn n‖ ≤ 1 + 2 * (n : ℝ) := by
    intro n
    induction n with
    | zero => simp [zn]
    | succ n ih =>
        rw [hzn_step n]
        have h := (slopeZeroMap_pert_bounds (hzn_mem n)).2.2
        have htri : ‖slopeZeroMap (zn n)‖ ≤ ‖zn n‖ + ‖slopeZeroMap (zn n) - zn n‖ := by
          simpa using norm_add_le (zn n) (slopeZeroMap (zn n) - zn n)
        push_cast; linarith
  have hyn_lower : ∀ n : ℕ, 1 + (1 / 2 : ℝ) * (√((n : ℝ) + 1) - 1) ≤ (zn n).im := by
    intro n
    induction n with
    | zero => simp [zn]
    | succ n ih =>
        rw [hzn_step n]
        have hu_im : 1 < (zn n + Complex.I).im := by simp; linarith [hyn_ge1 n]
        have hu_re : 0 ≤ (zn n + Complex.I).re := by
          simp; linarith [hxn_ge n, Nat.cast_nonneg (α := ℝ) n]
        have hu_ne : zn n + Complex.I ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hu_im; linarith
        have harg_le : Complex.arg (zn n + Complex.I) ≤ Real.pi / 2 :=
          Complex.arg_le_pi_div_two_iff.mpr (Or.inl hu_re)
        have harg_pos : 0 < Complex.arg (zn n + Complex.I) :=
          (arg_mem_Ioo_of_im_pos (by linarith)).1
        have hphi_ge : Real.pi / 4 ≤ Real.pi / 2 - (1 / 2 : ℝ) * Complex.arg (zn n + Complex.I) :=
          by linarith
        have hphi_le : Real.pi / 2 - (1 / 2 : ℝ) * Complex.arg (zn n + Complex.I) ≤ Real.pi / 2 :=
          by linarith
        have hsin_ge : 1 / 2 ≤
            Real.sin (Real.pi / 2 - (1 / 2 : ℝ) * Complex.arg (zn n + Complex.I)) := by
          have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) hphi_le hphi_ge
          rw [Real.sin_pi_div_four] at h1
          have hsq : (1 : ℝ) ≤ √2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          linarith
        have hnorm_u_le : ‖zn n + Complex.I‖ ≤ 4 * ((n : ℝ) + 1) := by
          have htri := norm_add_le (zn n) Complex.I
          rw [norm_I] at htri
          linarith [hnorm_le n, Nat.cast_nonneg (α := ℝ) n]
        have hrpow_le : ‖zn n + Complex.I‖ ^ (1 / 2 : ℝ) ≤ 2 * √((n : ℝ) + 1) := by
          rw [← Real.sqrt_eq_rpow]
          calc √‖zn n + Complex.I‖ ≤ √(4 * ((n : ℝ) + 1)) := Real.sqrt_le_sqrt hnorm_u_le
            _ = 2 * √((n : ℝ) + 1) := by rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
        have hstep_im : 1 / (4 * √((n : ℝ) + 1)) ≤ (slopeZeroMap (zn n) - zn n).im := by
          rw [slopeZeroMap_step_eq, add_im, one_im, zero_add, polar_div_cpow_im (a := 1) hu_ne]
          have hden_pos : 0 < ‖zn n + Complex.I‖ ^ (1 / 2 : ℝ) :=
            Real.rpow_pos_of_pos (norm_pos_iff.mpr hu_ne) _
          have h1 : 1 / (2 * √((n : ℝ) + 1)) ≤ 1 / ‖zn n + Complex.I‖ ^ (1 / 2 : ℝ) :=
            one_div_le_one_div_of_le hden_pos hrpow_le
          have h2 : (1 / (2 * √((n : ℝ) + 1))) * (1 / 2) ≤
              (1 / ‖zn n + Complex.I‖ ^ (1 / 2 : ℝ)) *
                Real.sin (Real.pi / 2 - (1 / 2 : ℝ) * Complex.arg (zn n + Complex.I)) :=
            mul_le_mul h1 hsin_ge (by norm_num) (by positivity)
          have hsimp : 1 / (2 * √((n : ℝ) + 1)) * (1 / 2) = 1 / (4 * √((n : ℝ) + 1)) := by ring
          rwa [hsimp] at h2
        have hsqrt_diff : (1 / 2 : ℝ) * (√((n : ℝ) + 2) - √((n : ℝ) + 1)) ≤
            1 / (4 * √((n : ℝ) + 1)) := by
          have hs1 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have hs2 : √((n : ℝ) + 1) ≤ √((n : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
          have hsum_pos : 0 < √((n : ℝ) + 2) + √((n : ℝ) + 1) := by linarith
          have heq : √((n : ℝ) + 2) - √((n : ℝ) + 1) =
              1 / (√((n : ℝ) + 2) + √((n : ℝ) + 1)) := by
            rw [eq_div_iff hsum_pos.ne']
            nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity),
              Real.mul_self_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
          rw [heq]
          have hle : 1 / (√((n : ℝ) + 2) + √((n : ℝ) + 1)) ≤ 1 / (2 * √((n : ℝ) + 1)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have hsimp : (1 / 2 : ℝ) * (1 / (2 * √((n : ℝ) + 1))) = 1 / (4 * √((n : ℝ) + 1)) := by
            ring
          rwa [hsimp] at hmul
        rw [sub_im] at hstep_im
        have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        linarith
  have him_top : Tendsto (fun n ↦ (zn n).im) atTop atTop := by
    have hsqrt : Tendsto (fun n : ℕ ↦ 1 + (1 / 2 : ℝ) * (√((n : ℝ) + 1) - 1)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ √((n : ℝ) + 1)) atTop atTop :=
        (tendsto_atTop_atTop_of_monotone Real.sqrt_monotone (fun b ↦
          ⟨max b 0 ^ 2, by rw [Real.sqrt_sq (le_max_right b 0)]; exact le_max_left b 0⟩)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.add_atTop
        ((h1.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
    exact tendsto_atTop_mono hyn_lower hsqrt
  have hstep0 : uhpHyperbolicStep slopeZeroMap Complex.I = 0 :=
    uhpHyperbolicStep_eq_zero_of_subseq_im_atTop hself
      ⟨2, fun z hz ↦ (slopeZeroMap_pert_bounds hz).2.2⟩ hI tendsto_id him_top
  have h0 : IsZeroHyperbolicStep slopeZeroMap :=
    isZeroHyperbolicStep_of_exists_step_eq_zero hpar hI hstep0
  have hyn_upper : ∀ n : ℕ, (zn n).im ≤ 1 + 3 * √(n : ℝ) := by
    intro n
    induction n with
    | zero => simp [zn]
    | succ n ih =>
        rw [hzn_step n]
        have hu_im : 1 < (zn n + Complex.I).im := by simp; linarith [hyn_ge1 n]
        have hu_ne : zn n + Complex.I ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hu_im; linarith
        have hstep_le : (slopeZeroMap (zn n) - zn n).im ≤ 1 / √‖zn n + Complex.I‖ := by
          rw [slopeZeroMap_step_eq, add_im, one_im, zero_add, polar_div_cpow_im (a := 1) hu_ne,
            ← Real.sqrt_eq_rpow]
          have hpos : 0 ≤ 1 / √‖zn n + Complex.I‖ := by positivity
          calc (1 / √‖zn n + Complex.I‖) *
                  Real.sin (Real.pi / 2 - (1 / 2 : ℝ) * Complex.arg (zn n + Complex.I))
              ≤ (1 / √‖zn n + Complex.I‖) * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) hpos
            _ = 1 / √‖zn n + Complex.I‖ := mul_one _
        rw [sub_im] at hstep_le
        rcases n with _ | m
        · have h1 : 1 ≤ √‖zn 0 + Complex.I‖ := by
            rw [Real.le_sqrt (by norm_num) (norm_nonneg _), one_pow]
            exact (le_of_lt hu_im).trans ((le_abs_self _).trans (abs_im_le_norm _))
          have h2 : 1 / √‖zn 0 + Complex.I‖ ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
          simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero] at ih
          rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, Real.sqrt_one, mul_one]
          linarith
        · have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
          have hnorm_ge : ((m + 1 : ℕ) : ℝ) ≤ ‖zn (m + 1) + Complex.I‖ := by
            have hre : (zn (m + 1) + Complex.I).re = (zn (m + 1)).re := by simp
            exact (hxn_ge (m + 1)).trans (hre ▸ (le_abs_self _).trans (abs_re_le_norm _))
          have hstep_m : 1 / √‖zn (m + 1) + Complex.I‖ ≤ 1 / √((m + 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_le_sqrt hnorm_ge)
          have hsq1 : √(((m + 1 : ℕ) : ℝ) + 1) ≤ 2 * √((m + 1 : ℕ) : ℝ) := by
            have hle : ((m + 1 : ℕ) : ℝ) + 1 ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
              have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
              linarith
            calc √(((m + 1 : ℕ) : ℝ) + 1) ≤ √(4 * ((m + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hle
              _ = 2 * √((m + 1 : ℕ) : ℝ) := by rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
          have hsum_pos : 0 < √(((m + 1 : ℕ) : ℝ) + 1) + √((m + 1 : ℕ) : ℝ) := by positivity
          have hdiff : √(((m + 1 : ℕ) : ℝ) + 1) - √((m + 1 : ℕ) : ℝ) =
              1 / (√(((m + 1 : ℕ) : ℝ) + 1) + √((m + 1 : ℕ) : ℝ)) := by
            rw [eq_div_iff hsum_pos.ne']
            nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 by positivity),
              Real.mul_self_sqrt hm_pos.le]
          have h3diff : 1 / √((m + 1 : ℕ) : ℝ) ≤
              3 * (√(((m + 1 : ℕ) : ℝ) + 1) - √((m + 1 : ℕ) : ℝ)) := by
            rw [hdiff]
            have hle3 : 1 / (3 * √((m + 1 : ℕ) : ℝ)) ≤
                1 / (√(((m + 1 : ℕ) : ℝ) + 1) + √((m + 1 : ℕ) : ℝ)) :=
              one_div_le_one_div_of_le hsum_pos (by linarith)
            have hmul3 := mul_le_mul_of_nonneg_left hle3 (by norm_num : (0 : ℝ) ≤ 3)
            have hsimp : 3 * (1 / (3 * √((m + 1 : ℕ) : ℝ))) = 1 / √((m + 1 : ℕ) : ℝ) := by
              field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
            rwa [hsimp] at hmul3
          have hcast : (((m + 1 + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
  have harg_lim : Tendsto (fun n ↦ Complex.arg (zn n)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ (Real.pi / 2) * ((1 + 3 * √(n : ℝ)) / (n : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ 3 / √(n : ℝ)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
          (tendsto_atTop_atTop_of_monotone Real.sqrt_monotone (fun b ↦
            ⟨max b 0 ^ 2, by rw [Real.sqrt_sq (le_max_right b 0)]; exact le_max_left b 0⟩)).comp
            tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hsq
      have hsum : Tendsto (fun n : ℕ ↦ (Real.pi / 2) * ((1 : ℝ) / (n : ℝ) + 3 / √(n : ℝ)))
          atTop (𝓝 0) := by
        simpa using (h1.add h2).const_mul (Real.pi / 2)
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsq_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      congr 1
      field_simp [hn_pos.ne', hsq_pos.ne']
      nlinarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n ↦ Complex.arg_nonneg_iff.mpr (hzn_mem n).le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hx_pos : 0 < (zn n).re := hn_pos.trans_le (hxn_ge n)
    have hy_pos : 0 < (zn n).im := hzn_mem n
    calc Complex.arg (zn n)
        ≤ (Real.pi / 2) * ((zn n).im / (zn n).re) := arg_le_pi_div_two_mul_im_div_re hx_pos hy_pos
      _ ≤ (Real.pi / 2) * ((1 + 3 * √(n : ℝ)) / (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div₀ (by positivity) (hyn_upper n) hn_pos (hxn_ge n)
  exact ⟨hdw, hpar, h0, him_top, harg_lim⟩

private def slopePiMap (z : ℂ) : ℂ :=
  z - 1 - 1 / (z + Complex.I) ^ ((1 / 2 : ℝ) : ℂ)

private lemma slopePiMap_diff :
    DifferentiableOn ℂ slopePiMap UpperHalfPlane.upperHalfPlaneSet := by
  refine ((differentiableOn_id.sub (differentiableOn_const 1)).sub ?_)
  refine (differentiableOn_const 1).div ?_ ?_
  · intro z hz
    have hmem : z + Complex.I ∈ Complex.slitPlane :=
      Or.inr (by simp; linarith [show 0 < z.im from hz])
    exact ((differentiableAt_id.add (differentiableAt_const _)).cpow_const
      hmem).differentiableWithinAt
  · intro z hz
    have hne : z + Complex.I ≠ 0 := fun h0 ↦ by
      have := congrArg im h0; simp at this; linarith [show 0 < z.im from hz]
    rw [Complex.cpow_def_of_ne_zero hne]
    exact Complex.exp_ne_zero _

private lemma arg_neg_conj_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.arg (-starRingEnd ℂ z) = Real.pi - Complex.arg z := by
  have h1 := arg_mem_Ioo_of_im_pos hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hcos_eq : ‖z‖ * Real.cos (Complex.arg z) = z.re := by
    have := Complex.cos_arg hz_ne
    field_simp [hnorm_pos.ne'] at this
    linarith
  have hsin_eq : ‖z‖ * Real.sin (Complex.arg z) = z.im := by
    have := Complex.sin_arg z
    field_simp [hnorm_pos.ne'] at this
    linarith
  have hpolar : -starRingEnd ℂ z =
      (‖z‖ : ℂ) * Complex.exp (((Real.pi - Complex.arg z : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · simp only [neg_re, conj_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]
      linarith
    · simp only [neg_im, conj_im, neg_neg, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]
      linarith
  rw [hpolar, Complex.arg_real_mul _ hnorm_pos, Complex.arg_exp_mul_I]
  exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
    ⟨by linarith [h1.2, Real.pi_pos], by linarith [h1.1]⟩

private lemma slopePiMap_eq_conj {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    slopePiMap z = -starRingEnd ℂ (slopeZeroMap (-starRingEnd ℂ z)) := by
  set w := -starRingEnd ℂ z
  have hzI_im : 0 < (z + Complex.I).im := by simp; linarith [show 0 < z.im from hz]
  have hwI_im : 0 < (w + Complex.I).im := by simp [w]; linarith [show 0 < z.im from hz]
  have hzI_ne : z + Complex.I ≠ 0 := fun h0 ↦ by simp [h0] at hzI_im
  have hwI_ne : w + Complex.I ≠ 0 := fun h0 ↦ by simp [h0] at hwI_im
  have hwI_eq : w + Complex.I = -starRingEnd ℂ (z + Complex.I) := by
    simp only [w, map_add, Complex.conj_I]; ring
  have hnorm_eq : ‖w + Complex.I‖ = ‖z + Complex.I‖ := by
    rw [hwI_eq, norm_neg, Complex.norm_conj]
  have harg_eq : Complex.arg (w + Complex.I) = Real.pi - Complex.arg (z + Complex.I) := by
    rw [hwI_eq]; exact arg_neg_conj_of_im_pos hzI_im
  have hpert_z : -(1 / (z + Complex.I) ^ ((1 / 2 : ℝ) : ℂ)) =
      ((1 : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * I) / (z + Complex.I) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.exp_pi_mul_I, Complex.ofReal_one]; ring
  have hpert_w : Complex.I / (w + Complex.I) ^ ((1 / 2 : ℝ) : ℂ) =
      ((1 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) /
        (w + Complex.I) ^ ((1 / 2 : ℝ) : ℂ) := by
    have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    rw [hexp, Complex.ofReal_one, one_mul]
  have hpert_rel : -(1 / (z + Complex.I) ^ ((1 / 2 : ℝ) : ℂ)) =
      -starRingEnd ℂ (Complex.I / (w + Complex.I) ^ ((1 / 2 : ℝ) : ℂ)) := by
    rw [hpert_z, hpert_w, polar_div_cpow_of_ne_zero (a := 1) hzI_ne,
      polar_div_cpow_of_ne_zero (a := 1) hwI_ne, hnorm_eq, harg_eq]
    apply Complex.ext
    · simp only [neg_re, conj_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      have hangle : Real.pi - 1 / 2 * Complex.arg (z + Complex.I) =
          Real.pi - (Real.pi / 2 - 1 / 2 * (Real.pi - Complex.arg (z + Complex.I))) := by ring
      rw [hangle, Real.cos_pi_sub]; ring
    · simp only [neg_im, conj_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, neg_neg]
      have hangle : Real.pi - 1 / 2 * Complex.arg (z + Complex.I) =
          Real.pi - (Real.pi / 2 - 1 / 2 * (Real.pi - Complex.arg (z + Complex.I))) := by ring
      rw [hangle, Real.sin_pi_sub]
  dsimp only [slopePiMap, slopeZeroMap]
  rw [show z - 1 - 1 / (z + Complex.I) ^ ((1 / 2 : ℝ) : ℂ) =
      z - 1 + -(1 / (z + Complex.I) ^ ((1 / 2 : ℝ) : ℂ)) by ring,
    hpert_rel]
  simp only [w, map_add, map_neg, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- For every singleton `a ∈ [0, π]`, there exists a parabolic self-map of `ℍ` of zero
hyperbolic step with Denjoy–Wolff point `∞` whose slope set is `{a}` at every `z ∈ ℍ`. -/
theorem exists_parabolic_zeroStep_slopeSet_singleton {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi) :
    ∃ f : ℂ → ℂ, HasDenjoyWolffInfty f ∧ IsUHPParabolic f ∧ IsZeroHyperbolicStep f ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, slopeSet f z = {a} := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · obtain ⟨hdw, hpar, h0, _, harg⟩ := slopeZeroMap_props
    exact ⟨slopeZeroMap, hdw, hpar, h0,
      slopeSet_eq_singleton_of_tendsto_arg hpar h0 (by simp) ha harg⟩
  rcases eq_or_lt_of_le ha.2 with rfl | hapi
  · obtain ⟨_, hpar0, _, him0, harg0⟩ := slopeZeroMap_props
    have hself0 : IsUHPSelfMap slopeZeroMap := (isUHPParabolic_iff.mp hpar0).1
    have hself : IsUHPSelfMap slopePiMap :=
      isUHPSelfMap_iff.mpr ⟨slopePiMap_diff, fun z hz ↦ by
        rw [slopePiMap_eq_conj hz]
        have hw : -starRingEnd ℂ z ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hz
        have hfw := hself0.mapsTo hw
        simpa using hfw⟩
    have him_pos : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < (slopePiMap z - z).im := by
      intro z hz
      rw [slopePiMap_eq_conj hz]
      have hw : -starRingEnd ℂ z ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hz
      have h := (slopeZeroMap_pert_bounds hw).1
      simpa using h
    have hbdd : ∃ M : ℝ, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖slopePiMap z - z‖ ≤ M := by
      refine ⟨2, fun z hz ↦ ?_⟩
      rw [slopePiMap_eq_conj hz]
      have hw : -starRingEnd ℂ z ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hz
      have h := (slopeZeroMap_pert_bounds hw).2.2
      have heq : -starRingEnd ℂ (slopeZeroMap (-starRingEnd ℂ z)) - z =
          -starRingEnd ℂ (slopeZeroMap (-starRingEnd ℂ z) - (-starRingEnd ℂ z)) := by
        simp only [map_sub, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
      rw [heq, norm_neg, Complex.norm_conj]
      exact h
    have hpar : IsUHPParabolic slopePiMap := isUHPParabolic_of_bounded_im_pos hself him_pos hbdd
    have hdw : HasDenjoyWolffInfty slopePiMap := hasDenjoyWolffInfty_of_isUHPParabolic hpar
    have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
    have hit : ∀ n : ℕ, slopePiMap^[n] Complex.I =
        -starRingEnd ℂ (slopeZeroMap^[n] Complex.I) := by
      intro n
      induction n with
      | zero => simp [Complex.conj_I]
      | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            slopePiMap_eq_conj (by simpa [← ih] using hself.mapsTo.iterate n hI)]
          simp
    have him_top : Tendsto (fun n ↦ (slopePiMap^[n] Complex.I).im) atTop atTop := by
      refine him0.congr fun n ↦ ?_
      rw [hit n]; simp
    have h0 : IsZeroHyperbolicStep slopePiMap :=
      isZeroHyperbolicStep_of_exists_step_eq_zero hpar hI
        (uhpHyperbolicStep_eq_zero_of_subseq_im_atTop hself hbdd hI tendsto_id him_top)
    have harg_lim : Tendsto (fun n ↦ Complex.arg (slopePiMap^[n] Complex.I))
        atTop (𝓝 Real.pi) := by
      have hsub : Tendsto (fun n ↦ Real.pi - Complex.arg (slopeZeroMap^[n] Complex.I))
          atTop (𝓝 Real.pi) := by
        simpa using tendsto_const_nhds.sub harg0
      refine hsub.congr fun n ↦ ?_
      rw [hit n, arg_neg_conj_of_im_pos (hself0.mapsTo.iterate n hI)]
    exact ⟨slopePiMap, hdw, hpar, h0,
      slopeSet_eq_singleton_of_tendsto_arg hpar h0 hI ha harg_lim⟩
  · let f : ℂ → ℂ := fun z ↦ z + Complex.exp ((a : ℂ) * I)
    have hsin : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 hapi
    have hself : IsUHPSelfMap f := isUHPSelfMap_iff.mpr
      ⟨differentiableOn_id.add (differentiableOn_const _), fun z hz ↦ by
        change 0 < (z + Complex.exp ((a : ℂ) * I)).im
        rw [add_im, Complex.exp_ofReal_mul_I_im]
        linarith [show 0 < z.im from hz]⟩
    have him_pos : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < (f z - z).im := fun z _ ↦ by
      simp [f, Complex.exp_ofReal_mul_I_im, hsin]
    have hbdd : ∃ M : ℝ, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖f z - z‖ ≤ M :=
      ⟨1, fun z _ ↦ by simp [f, Complex.norm_exp_ofReal_mul_I]⟩
    have hpar : IsUHPParabolic f := isUHPParabolic_of_bounded_im_pos hself him_pos hbdd
    have hdw : HasDenjoyWolffInfty f := hasDenjoyWolffInfty_of_isUHPParabolic hpar
    have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
    have hit : ∀ n : ℕ, f^[n] Complex.I = Complex.I + (n : ℂ) * Complex.exp ((a : ℂ) * I) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          dsimp only [f]; push_cast; ring
    have him_top : Tendsto (fun n ↦ (f^[n] Complex.I).im) atTop atTop := by
      have hlin : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) * Real.sin a) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hsin)
      refine hlin.congr fun n ↦ ?_
      rw [hit n, add_im, I_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    have h0 : IsZeroHyperbolicStep f :=
      isZeroHyperbolicStep_of_exists_step_eq_zero hpar hI
        (uhpHyperbolicStep_eq_zero_of_subseq_im_atTop hself hbdd hI tendsto_id him_top)
    have harg_lim : Tendsto (fun n ↦ Complex.arg (f^[n] Complex.I)) atTop (𝓝 a) := by
      have hdiv : Tendsto (fun n : ℕ ↦ Complex.exp ((a : ℂ) * I) + Complex.I / (n : ℂ))
          atTop (𝓝 (Complex.exp ((a : ℂ) * I))) := by
        have hI_div : Tendsto (fun n : ℕ ↦ Complex.I / (n : ℂ)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm : (fun n : ℕ ↦ ‖Complex.I / (n : ℂ)‖) = fun n : ℕ ↦ 1 / (n : ℝ) := by
            ext n; simp
          rw [hnorm]
          exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.add hI_div
      have hslit : Complex.exp ((a : ℂ) * I) ∈ Complex.slitPlane :=
        Or.inr (by rw [Complex.exp_ofReal_mul_I_im]; exact hsin.ne')
      have harg_exp : Complex.arg (Complex.exp ((a : ℂ) * I)) = a := by
        rw [Complex.arg_exp_mul_I]
        exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨by linarith [Real.pi_pos], ha.2⟩
      have hcomp : Tendsto (fun n : ℕ ↦ Complex.arg (Complex.exp ((a : ℂ) * I) +
          Complex.I / (n : ℂ))) atTop (𝓝 a) := by
        have h := (Complex.continuousAt_arg hslit).tendsto.comp hdiv
        rw [harg_exp] at h
        exact h
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have hfac : f^[n] Complex.I =
          ((n : ℝ) : ℂ) * (Complex.exp ((a : ℂ) * I) + Complex.I / (n : ℂ)) := by
        rw [hit n, Complex.ofReal_natCast, mul_add, mul_div_cancel₀ _ hn_ne]; ring
      rw [hfac, Complex.arg_real_mul _ hn_pos]
    exact ⟨f, hdw, hpar, h0, slopeSet_eq_singleton_of_tendsto_arg hpar h0 hI ha harg_lim⟩

end Papers.arxiv_2411_11975
