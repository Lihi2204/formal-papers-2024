module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Margarita Kostré,
   "Open reaction-diffusion systems: bridging probabilistic theory and simulations across
   scales", arXiv:2404.07119 (v1), https://arxiv.org/abs/2404.07119, DOI:
   https://doi.org/10.1088/1751-8121/adc520. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2404_07119.ReservoirBoundary
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-! # Smoluchowski Limit and 3D Boundary-Layer Convergence

Formalizes Sections 1–3 of the Section 4.3 (`sec:diffinflCDMElimit`) development for del Razo and
Kostré (`arXiv:2404.07119v1`) under standard Lean axioms:
1. 3D spherical radial Laplacian identities (`eq:difinfCDMElim_sph`).
2. Radial integration by parts, variational Robin BC at `r = σ` (`eq:smoleq`, `eq:smoleqBC`),
   repaired `r = R` reservoir pairing, and the Eq. (33) / Eqs. (36)–(37) counterexample
   (`eq:diffinflCDMErates`).
3. Closed-form `C¹` 3D spherical-shell boundary-layer steady-state profile and `ε → 0⁺`
   convergence to `smoluchowskiSteady`.

Smoluchowski BVP uniqueness, effective reaction rates (`diffInfluencedRate`, `doiDiffRate`), and
spherical jump-rate limits are formalized in `Papers.arxiv_2404_07119.SmoluchowskiRates`,
which imports this module.

## Formalization Notes
- `CDME_opensystems.tex`, Eq. (30) / Eq. (33) and Eqs. (36)–(37)
  (`eq:diffinflCDMErates0`, `eq:diffinflCDMErates`):
  putting `1 / (4 π r^2)` inside `∂_r(δ(r - R) / (4 π r^2))` yields pairing limit `D c'(R)`
  rather than `4 π R^2 D c'(R)` against `4 π r^2 dr` (`literalSphericalPairing_counterexample`).
-/

public section

namespace Papers.arxiv_2404_07119

open Filter MeasureTheory Set
open scoped Topology Interval

private theorem sinh_one_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
private theorem tendsto_gt0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds
private theorem hasDerivAt_const_div_id {a r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ a / s) (-a / r ^ 2) r :=
  ((hasDerivAt_const r a).fun_div (hasDerivAt_id r) hr).congr_deriv (by simp only [id_eq]; ring)
private theorem hasDerivAt_sub_div (R ε r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (R - t) / ε) (-1 / ε) r := by
  simpa [neg_div] using ((hasDerivAt_id r).const_sub R).div_const ε

private theorem hasDerivAt_ite_le {fL fR dL dR : ℝ → ℝ} {a r : ℝ} (hr : 0 < r)
    (hfL : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt fL (dL t) t)
    (hfR : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt fR (dR t) t) (hval : fL a = fR a) (hder : dL a = dR a) :
    HasDerivAt (fun t ↦ if t ≤ a then fL t else fR t) (if r ≤ a then dL r else dR r) r := by
  rcases lt_trichotomy r a with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]; exact (hfL r hr).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hr hlt) fun _ hs ↦ ite_eq_left hs.2.le)
  · rw [ite_eq_left le_rfl]
    have hL : HasDerivWithinAt (fun t ↦ if t ≤ r then fL t else fR t) (dL r) (Iic r) r :=
      (hfL r hr).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (Eventually.mono self_mem_nhdsWithin fun _ hs ↦ ite_eq_left hs) le_rfl
    have hR : HasDerivWithinAt (fun t ↦ if t ≤ r then fL t else fR t) (dL r) (Ici r) r :=
      hder ▸ (hfR r hr).hasDerivWithinAt.congr (fun s hs ↦ by
        rcases eq_or_lt_of_le hs with rfl | hlt <;>
          [rw [ite_eq_left le_rfl, hval]; exact ite_eq_right (not_le.mpr hlt)])
        (by rw [ite_eq_left le_rfl, hval])
    exact (hL.union hR).hasDerivAt ((Iic_union_Ici (a := r)) ▸ univ_mem)
  · rw [ite_eq_right (not_le.mpr hgt)]; exact (hfR r hr).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun _ hs ↦ ite_eq_right (not_le.mpr hs))

/-! ### 1. Spherical Radial Laplacian Identity -/

/-- Radial Laplacian in 3D from pointwise second-derivative data on `g` (`eq:difinfCDMElim_sph`). -/
theorem laplacian_radial_eq_of_hasDerivAt {g g' g'' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hg : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt g (g' r) r)
    (hg' : HasDerivAt g' (g'' ‖x‖) ‖x‖) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) x =
      g'' ‖x‖ + (2 / ‖x‖) * g' ‖x‖ := by
  have hnx := TauCeti.hasFDerivAt_norm_of_ne hx
  have hfst : fderiv ℝ (fun y ↦ g ‖y‖) =ᶠ[𝓝 x] fun y ↦ g' ‖y‖ • fderiv ℝ (fun z ↦ ‖z‖) y := by
    filter_upwards [continuous_norm.continuousAt.eventually hg, eventually_ne_nhds hx] with y hy h
    have hn := TauCeti.hasFDerivAt_norm_of_ne h
    exact (hy.comp_hasFDerivAt y hn).fderiv.trans (by rw [hn.fderiv])
  have hg'_y : HasFDerivAt (fun y ↦ g' ‖y‖) (g'' ‖x‖ • fderiv ℝ (fun z ↦ ‖z‖) x) x := by
    rw [hnx.fderiv]; exact hg'.comp_hasFDerivAt x hnx
  have hterm : ∀ v, iteratedFDeriv ℝ 2 (fun y ↦ g ‖y‖) x ![v, v] =
      g'' ‖x‖ * (fderiv ℝ (fun z ↦ ‖z‖) x v) ^ 2 +
        g' ‖x‖ * iteratedFDeriv ℝ 2 (fun z ↦ ‖z‖) x ![v, v] := fun v ↦ by
    rw [iteratedFDeriv_two_apply, hfst.fderiv_eq, fderiv_fun_smul hg'_y.differentiableAt
      (((contDiffAt_norm (n := 2) ℝ hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)), hg'_y.fderiv, iteratedFDeriv_two_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
  have hg1 : ∑ i, (fderiv ℝ (fun z ↦ ‖z‖) x (b i)) ^ 2 = 1 := by
    simp_rw [hnx.fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum, b.sum_sq_inner_left x]; field_simp [(norm_pos_iff.mpr hx).ne']
  have hΔ1 : ∑ i, iteratedFDeriv ℝ 2 (fun z ↦ ‖z‖) x ![b i, b i] = 2 / ‖x‖ := by
    have hr := TauCeti.laplacian_norm_rpow_of_ne (E := EuclideanSpace ℝ (Fin 3)) 1 hx
    simp only [Real.rpow_one, finrank_euclideanSpace_fin, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one] at hr
    rw [← congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (fun z ↦ ‖z‖) b) x, hr]; ring
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y ↦ g ‖y‖) b) x]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hg1, hΔ1]; ring

/-- Radial Laplacian written in conservative flux-divergence form `(1 / r^2) (r^2 g')'`. -/
theorem laplacian_radial_eq_div_deriv_of_hasDerivAt {g g' g'' : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hg : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt g (g' r) r) (hg' : HasDerivAt g' (g'' ‖x‖) ‖x‖) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) x =
      (1 / ‖x‖ ^ 2) * deriv (fun r ↦ r ^ 2 * g' r) ‖x‖ := by
  have hd : HasDerivAt (fun r ↦ r ^ 2 * g' r) (2 * ‖x‖ * g' ‖x‖ + ‖x‖ ^ 2 * g'' ‖x‖) ‖x‖ := by
    simpa [pow_one] using (hasDerivAt_pow 2 ‖x‖).fun_mul hg'
  rw [laplacian_radial_eq_of_hasDerivAt hx hg hg', hd.deriv]; field_simp [norm_ne_zero_iff.mpr hx]
  ring

/-- Radial Laplacian in 3D for a function `g` that is `C²` at `‖x‖` (`eq:difinfCDMElim_sph`). -/
theorem laplacian_radial_eq_of_contDiffAt {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hg : ContDiffAt ℝ 2 g ‖x‖) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) x =
      deriv (deriv g) ‖x‖ + (2 / ‖x‖) * deriv g ‖x‖ := by
  have h := hg.laplacian_comp_norm hx; rw [finrank_euclideanSpace_fin] at h; norm_num at h
  rw [h]; ring

/-- Radial Laplacian in 3D in conservative form for `g` `C²` on `(0, ∞)`. -/
theorem laplacian_radial_eq_div_deriv_of_contDiffOn {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioi 0))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) x =
      (1 / ‖x‖ ^ 2) * deriv (fun r ↦ r ^ 2 * deriv g r) ‖x‖ := by
  have hc := hg.contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hx))
  exact laplacian_radial_eq_div_deriv_of_hasDerivAt hx
    ((hc.eventually (by simp)).mono fun _ hr ↦ (hr.differentiableAt (by simp)).hasDerivAt)
    ((hc.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt

/-! ### 2. Weak Variational Characterization and Repaired Reservoir Pairing -/

private theorem integral_shift_mul (f φ : ℝ → ℝ) (R : ℝ) :
    (∫ x : ℝ, f x * φ (x + R)) = ∫ r : ℝ, f (r - R) * φ r :=
  (integral_congr_ae (ae_of_all _ fun _ ↦ by
    simp only [add_sub_cancel_right])).trans (integral_add_right_eq_self _ R)

private theorem tendsto_tentDelta_shift_mul {R δ : ℝ} (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (R - δ) (R + δ))) :
    Tendsto (fun ε ↦ ∫ r : ℝ, tentDelta ε (r - R) * φ r) (𝓝[>] 0) (𝓝 (φ R)) := by
  have h := tendsto_integral_tentDelta_mul_of_continuousOn hδ (hφ.comp
    (by fun_prop : Continuous (fun x : ℝ ↦ x + R)).continuousOn
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  simp only [Function.comp_apply, zero_add] at h; exact h.congr fun ε ↦ integral_shift_mul _ φ R

private theorem tendsto_tentDeltaDeriv_shift_mul {R δ : ℝ} (hδ : 0 < δ) {φ φ' : ℝ → ℝ}
    (hφ_c : ContinuousOn φ (Icc (R - δ) (R + δ)))
    (hφ_d : ∀ r ∈ Ioo (R - δ) (R + δ), HasDerivAt φ (φ' r) r)
    (hφ'_c : ContinuousOn φ' (Icc (R - δ) (R + δ))) :
    Tendsto (fun ε ↦ ∫ r : ℝ, tentDeltaDeriv ε (r - R) * φ r) (𝓝[>] 0) (𝓝 (-(φ' R))) := by
  have hsh : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (R - δ) (R + δ)) →
      ContinuousOn (fun x ↦ f (x + R)) (Icc (-δ) δ) := fun hf ↦
    hf.comp (by fun_prop : Continuous (fun x : ℝ ↦ x + R)).continuousOn
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hadd (x : ℝ) : HasDerivAt (fun t ↦ t + R) 1 x := by
    simpa using (hasDerivAt_id x).add_const R
  have h := tendsto_integral_tentDeltaDeriv_mul_of_continuousOn hδ (hsh hφ_c)
    (fun x hx ↦ by simpa only [Function.comp_def, mul_one] using
      (hφ_d (x + R) ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp x (hadd x)) (hsh hφ'_c)
  simp only [zero_add] at h; exact h.congr fun ε ↦ integral_shift_mul _ φ R

/-- Exact 3D spherical-shell integration by parts on `[σ, R]` (`0 < σ < R`). -/
theorem radial_ibp_on_Icc {σ R D : ℝ} (hσ : 0 < σ) (hσR : σ < R) {c' w φ φ' : ℝ → ℝ}
    (hw_cont : ContinuousOn (fun r ↦ r ^ 2 * c' r) (Icc σ R))
    (hw : ∀ r ∈ Ioo σ R, HasDerivAt (fun t ↦ t ^ 2 * c' t) (w r) r)
    (hw_int : IntervalIntegrable w volume σ R) (hφ_cont : ContinuousOn φ (Icc σ R))
    (hφ : ∀ r ∈ Ioo σ R, HasDerivAt φ (φ' r) r) (hφ_int : IntervalIntegrable φ' volume σ R) :
    (∫ r in σ..R, (D / r ^ 2 * w r) * (4 * Real.pi * r ^ 2 * φ r)) +
        ∫ r in σ..R, 4 * Real.pi * D * r ^ 2 * c' r * φ' r =
      4 * Real.pi * D * R ^ 2 * c' R * φ R - 4 * Real.pi * D * σ ^ 2 * c' σ * φ σ := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa [uIcc_of_le hσR.le] using hw_cont) (by simpa [uIcc_of_le hσR.le] using hφ_cont)
    (fun r hr ↦ hw r (by simpa [min_eq_left hσR.le, max_eq_right hσR.le] using hr))
    (fun r hr ↦ hφ r (by simpa [min_eq_left hσR.le, max_eq_right hσR.le] using hr))
    hw_int hφ_int
  have hc : EqOn (fun r ↦ (D / r ^ 2 * w r) * (4 * Real.pi * r ^ 2 * φ r))
      (fun r ↦ (4 * Real.pi * D) * (w r * φ r)) (uIcc σ R) := fun r hr ↦ by
    rw [uIcc_of_le hσR.le] at hr; field_simp [(hσ.trans_le hr.1).ne']
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul,
    show (fun r ↦ 4 * Real.pi * D * r ^ 2 * c' r * φ' r) =
      fun r ↦ (4 * Real.pi * D) * ((r ^ 2 * c' r) * φ' r) by ext; ring,
    intervalIntegral.integral_const_mul]
  linear_combination (4 * Real.pi * D) * hibp

/-- Variational equivalence for the Robin boundary condition at `r = σ` (`eq:smoleqBC`). -/
theorem weak_robin_bc_iff {σ R D κ : ℝ} (hσ : 0 < σ) (hσR : σ < R) {c c' w : ℝ → ℝ}
    (hw_cont : ContinuousOn (fun r ↦ r ^ 2 * c' r) (Icc σ R))
    (hw : ∀ r ∈ Ioo σ R, HasDerivAt (fun t ↦ t ^ 2 * c' t) (w r) r)
    (hw_int : IntervalIntegrable w volume σ R) :
    (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ R = 0 →
      (∫ r in σ..R, (D / r ^ 2 * w r) * (4 * Real.pi * r ^ 2 * φ r)) +
        (∫ r in σ..R, 4 * Real.pi * D * r ^ 2 * c' r * deriv φ r) + κ * c σ * φ σ = 0) ↔
      4 * Real.pi * σ ^ 2 * D * c' σ = κ * c σ := by
  refine ⟨fun hweak ↦ ?_, fun hbc φ hφ hφR ↦ ?_⟩
  · have hd : ∀ r, HasDerivAt (fun t : ℝ ↦ R - t) (-1) r :=
      fun r ↦ by simpa using (hasDerivAt_id r).const_sub R
    have hspec := hweak (fun r ↦ R - r) (by fun_prop) (sub_self R)
    simp_rw [fun r ↦ (hd r).deriv] at hspec
    have hibp := radial_ibp_on_Icc (D := D) hσ hσR hw_cont hw hw_int
      (by fun_prop : ContinuousOn (fun r ↦ R - r) (Icc σ R)) (fun r _ ↦ hd r)
      intervalIntegrable_const
    simp only [sub_self, mul_zero, zero_sub] at hibp
    rcases mul_eq_zero.mp (by linarith : (κ * c σ - 4 * Real.pi * σ ^ 2 * D * c' σ) * (R - σ) = 0)
      with h | h <;> linarith [sub_pos.mpr hσR]
  · have hibp := radial_ibp_on_Icc (D := D) hσ hσR hw_cont hw hw_int hφ.continuous.continuousOn
      (fun r _ ↦ (hφ.differentiable one_ne_zero r).hasDerivAt)
      ((hφ.continuous_deriv le_rfl).continuousOn.intervalIntegrable (a := σ) (b := R))
    rw [hφR, mul_zero, zero_sub,
      show 4 * Real.pi * D * σ ^ 2 * c' σ * φ σ = (4 * Real.pi * σ ^ 2 * D * c' σ) * φ σ by ring,
      hbc] at hibp; linarith

/-- Flux-minus-reaction limit across `[σ - ε, σ + ε]` (`eq:difinfCDMElim_sph`, `eq:smoleqBC`). -/
theorem tendsto_inner_boundary_flux_sub_reaction {σ D κ δ : ℝ} (hδ : 0 < δ) {c : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Icc (σ - δ) (σ + δ))) (hc'_cont : ContinuousAt (deriv c) σ) :
    Tendsto (fun ε ↦ 4 * Real.pi * D * ((σ + ε) ^ 2 * deriv c (σ + ε)) -
        ∫ r : ℝ, κ * tentDelta ε (r - σ) * c r)
      (𝓝[>] 0) (𝓝 (4 * Real.pi * σ ^ 2 * D * deriv c σ - κ * c σ)) := by
  have hs : Tendsto (fun ε : ℝ ↦ σ + ε) (𝓝[>] 0) (𝓝 σ) := by
    simpa using (tendsto_const_nhds (x := σ)).add tendsto_gt0
  refine (by simpa [mul_assoc, mul_left_comm, mul_comm] using
    (((continuous_pow 2).continuousAt.tendsto.comp hs).mul
      (hc'_cont.tendsto.comp hs)).const_mul (4 * Real.pi * D) :
    Tendsto (fun ε ↦ 4 * Real.pi * D * ((σ + ε) ^ 2 * deriv c (σ + ε))) (𝓝[>] 0) _).sub
    (((tendsto_tentDelta_shift_mul hδ hc_cont).const_mul κ).congr fun ε ↦ by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring))

/-- Repaired 3D radial reservoir pairing limit at `r = R` (`eq:diffinflCDMErates` corrected). -/
theorem tendsto_spherical_reservoir_pairing {R D cR δ : ℝ} (hδ : 0 < δ) {c c' : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Icc (R - δ) (R + δ)))
    (hc_deriv : ∀ r ∈ Ioo (R - δ) (R + δ), HasDerivAt c (c' r) r)
    (hc'_cont : ContinuousOn c' (Icc (R - δ) (R + δ))) :
    Tendsto (fun ε ↦ ∫ r : ℝ, D * tentDeltaDeriv ε (r - R) * (cR - c r) * (4 * Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 (4 * Real.pi * R ^ 2 * D * deriv c R - 8 * Real.pi * R * D * (cR - c R))) := by
  let φ : ℝ → ℝ := fun r ↦ D * (cR - c r) * (4 * Real.pi * r ^ 2)
  let φ' : ℝ → ℝ := fun r ↦ D * (-c' r * (4 * Real.pi * r ^ 2) + (cR - c r) * (8 * Real.pi * r))
  have hlim := tendsto_tentDeltaDeriv_shift_mul hδ (φ := φ) (φ' := φ')
    ((continuousOn_const.mul (continuousOn_const.sub hc_cont)).mul (by fun_prop))
    (fun r hr ↦ ((((hc_deriv r hr).const_sub cR).const_mul D).fun_mul
      ((hasDerivAt_pow 2 r).const_mul (4 * Real.pi))).congr_deriv
      (by simp only [φ', Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring))
    (continuousOn_const.mul ((hc'_cont.neg.mul (by fun_prop)).add
      ((continuousOn_const.sub hc_cont).mul (by fun_prop))))
  rw [show -φ' R = 4 * Real.pi * R ^ 2 * D * deriv c R - 8 * Real.pi * R * D * (cR - c R) by
    simp only [φ', (hc_deriv R ⟨by linarith, by linarith⟩).deriv]; ring] at hlim
  exact hlim.congr fun ε ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [φ]; ring)

/-- At `c R = cR`, the repaired `r = R` reservoir pairing reduces to `4 π R^2 D c'(R)`. -/
theorem tendsto_spherical_reservoir_pairing_at_cR {R D cR δ : ℝ} (hδ : 0 < δ) {c c' : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Icc (R - δ) (R + δ)))
    (hc_deriv : ∀ r ∈ Ioo (R - δ) (R + δ), HasDerivAt c (c' r) r)
    (hc'_cont : ContinuousOn c' (Icc (R - δ) (R + δ))) (hcR : c R = cR) :
    Tendsto (fun ε ↦ ∫ r : ℝ, D * tentDeltaDeriv ε (r - R) * (cR - c r) * (4 * Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 (4 * Real.pi * R ^ 2 * D * deriv c R)) := by
  simpa [hcR] using tendsto_spherical_reservoir_pairing (cR := cR) hδ hc_cont hc_deriv hc'_cont

/-- Literal regularized outgoing rate `D ∂_r (δ_ε(r - R) / (4 π r^2))` (`eq:diffinflCDMErates`). -/
noncomputable def literalSphericalOutRate (D R ε r : ℝ) : ℝ :=
  D * deriv (fun s ↦ tentDelta ε (s - R) / (4 * Real.pi * s ^ 2)) r
theorem literalSphericalOutRate_def (D R ε : ℝ) : literalSphericalOutRate D R ε =
    fun r ↦ D * deriv (fun s ↦ tentDelta ε (s - R) / (4 * Real.pi * s ^ 2)) r := by
  unfold literalSphericalOutRate; rfl
@[simp] theorem literalSphericalOutRate_apply (D R ε r : ℝ) : literalSphericalOutRate D R ε r =
    D * deriv (fun s ↦ tentDelta ε (s - R) / (4 * Real.pi * s ^ 2)) r := by
  unfold literalSphericalOutRate; rfl

/-- Literal regularized incoming rate `c_R D ∂_r (δ_ε(r - R)/(4 π r^2))`
(`eq:diffinflCDMErates`). -/
noncomputable def literalSphericalInRate (cR D R ε r : ℝ) : ℝ :=
  cR * literalSphericalOutRate D R ε r
theorem literalSphericalInRate_def (cR D R ε : ℝ) : literalSphericalInRate cR D R ε =
    fun r ↦ cR * literalSphericalOutRate D R ε r := by unfold literalSphericalInRate; rfl
@[simp] theorem literalSphericalInRate_apply (cR D R ε r : ℝ) :
    literalSphericalInRate cR D R ε r = cR * literalSphericalOutRate D R ε r := by
  unfold literalSphericalInRate; rfl

private theorem literalSphericalOutRate_ae_eq {D R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ∀ᵐ r ∂volume, literalSphericalOutRate D R ε r =
      D * (tentDeltaDeriv ε (r - R) / (4 * Real.pi * r ^ 2) -
        tentDelta ε (r - R) / (2 * Real.pi * r ^ 3)) := by
  have hbad : (({R - ε, R, R + ε} : Finset ℝ) : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact Set.Finite.measure_zero (Finset.finite_toSet _) volume
  filter_upwards [hbad] with r hr
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_compl_iff, mem_insert_iff,
    mem_singleton_iff, not_or] at hr
  rcases hr with ⟨hr1, hr2, hr3⟩; rw [literalSphericalOutRate_apply]
  have habs_ne : |r - R| ≠ ε := fun h ↦ by
    rcases abs_eq hε.le |>.mp h with h | h <;> [exact hr3 (by linarith); exact hr1 (by linarith)]
  rcases lt_or_gt_of_ne habs_ne with hlt | hgt
  · have hlt' := abs_lt.mp hlt; have hr_pos : 0 < r := by linarith
    have hden : HasDerivAt (fun s ↦ 4 * Real.pi * s ^ 2) (8 * Real.pi * r) r :=
      ((hasDerivAt_pow 2 r).const_mul (4 * Real.pi)).congr_deriv (by simp; ring)
    have htent (c a b : ℝ) (hrab : r ∈ Ioo a b)
        (hc : ∀ s ∈ Ioo a b, tentDelta ε (s - R) = (ε + c * (s - R)) / ε ^ 2) :
        HasDerivAt (fun s ↦ tentDelta ε (s - R)) (c / ε ^ 2) r :=
      ((((((hasDerivAt_id r).sub_const R).const_mul c).const_add ε).div_const
        (ε ^ 2)).congr_of_eventuallyEq
          (Eventually.mono (Ioo_mem_nhds hrab.1 hrab.2) fun s hs ↦ hc s hs)).congr_deriv
        (by simp)
    have hnum : HasDerivAt (fun s ↦ tentDelta ε (s - R)) (tentDeltaDeriv ε (r - R)) r := by
      rcases lt_or_gt_of_ne hr2 with hrL | hrR
      · rw [tentDeltaDeriv_eq_pos_of_mem_Ioo hε ⟨hlt'.1, sub_neg.mpr hrL⟩]
        exact htent 1 (R - ε) R ⟨by linarith, hrL⟩ fun s hs ↦ by
          rw [tentDelta_apply, ite_eq_left (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩),
            abs_of_neg (by linarith [hs.2])]; ring
      · rw [tentDeltaDeriv_eq_neg_of_mem_Ioo hε ⟨sub_pos.mpr hrR, hlt'.2⟩]
        exact (htent (-1) R (R + ε) ⟨hrR, by linarith⟩ fun s hs ↦ by
          rw [tentDelta_apply, ite_eq_left (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩),
            abs_of_pos (by linarith [hs.1])]; ring).congr_deriv (by ring)
    rw [(hnum.fun_div hden (mul_ne_zero (by positivity) (pow_ne_zero 2 hr_pos.ne'))).deriv]
    field_simp [hr_pos.ne', Real.pi_ne_zero]; ring
  · have hev : (fun s ↦ tentDelta ε (s - R) / (4 * Real.pi * s ^ 2)) =ᶠ[𝓝 r] fun _ ↦ 0 :=
      Eventually.mono ((isOpen_lt continuous_const
        (continuous_id.sub continuous_const).abs).mem_nhds hgt) fun _ hs ↦ by
        dsimp only; rw [tentDelta_eq_zero_of_abs_ge (le_of_lt (by simpa using hs)), zero_div]
    rw [hev.deriv_eq, deriv_const r (0 : ℝ), tentDeltaDeriv_eq_zero_of_abs_ge hgt.le,
      tentDelta_eq_zero_of_abs_ge hgt.le]; ring

private theorem integrable_of_support_Icc {R ε : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (R - ε) (R + ε))) (hz : ∀ r, ε ≤ |r - R| → f r = 0) :
    Integrable f :=
  hf.integrable_of_forall_notMem_eq_zero fun r hr ↦ hz r (not_lt.mp fun hlt ↦
    hr ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩)

private theorem integrable_tentDeltaDeriv_shift {R ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (R - ε) (R + ε))) :
    Integrable (fun r ↦ tentDeltaDeriv ε (r - R) * g r) := by
  have hside : ∀ {a b c : ℝ}, Icc a b ⊆ Icc (R - ε) (R + ε) →
      (∀ r ∈ Ioo a b, tentDeltaDeriv ε (r - R) = c) →
      IntegrableOn (fun r ↦ tentDeltaDeriv ε (r - R) * g r) (Icc a b) := fun hsub hc ↦
    ((continuousOn_const (c := _)).fun_mul (hg.mono hsub)).integrableOn_Icc.congr_fun_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne _),
        ae_restrict_of_ae (volume.ae_ne _)] with r hr ha hb
      rw [hc r ⟨lt_of_le_of_ne hr.1 ha.symm, lt_of_le_of_ne hr.2 hb⟩])
  refine integrable_of_support_Icc ?_ fun r hr ↦ by
    rw [tentDeltaDeriv_eq_zero_of_abs_ge hr, zero_mul]
  rw [← Icc_union_Icc_eq_Icc (by linarith : R - ε ≤ R) (by linarith : R ≤ R + ε)]
  exact (hside (Icc_subset_Icc le_rfl (by linarith : R ≤ R + ε)) fun r hr ↦
    tentDeltaDeriv_eq_pos_of_mem_Ioo hε ⟨by linarith [hr.1], by linarith [hr.2]⟩).union
    (hside (Icc_subset_Icc (by linarith : R - ε ≤ R) le_rfl) fun r hr ↦
      tentDeltaDeriv_eq_neg_of_mem_Ioo hε ⟨by linarith [hr.1], by linarith [hr.2]⟩)

/-- Errata theorem for `eq:diffinflCDMErates`: with `1 / (4 π r^2)` inside `∂_r`, the pairing
against `4 π r^2` converges to `D c'(R) - (2 D / R) (c_R - c(R))` instead of
`4 π R^2 D c'(R) - 8 π R D (c_R - c(R))`. -/
theorem tendsto_literalSphericalPairing {R D cR δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {c c' : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Icc (R - δ) (R + δ)))
    (hc_deriv : ∀ r ∈ Ioo (R - δ) (R + δ), HasDerivAt c (c' r) r)
    (hc'_cont : ContinuousOn c' (Icc (R - δ) (R + δ))) :
    Tendsto (fun ε ↦ ∫ r : ℝ, (literalSphericalInRate cR D R ε r -
        literalSphericalOutRate D R ε r * c r) * (4 * Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 (D * deriv c R - (2 * D / R) * (cR - c R))) := by
  let δ₁ := min δ (R / 2); have hδ₁ : 0 < δ₁ := lt_min hδ (half_pos hR)
  have hsub : Icc (R - δ₁) (R + δ₁) ⊆ Icc (R - δ) (R + δ) :=
    Icc_subset_Icc (by linarith [min_le_left δ (R / 2)]) (by linarith [min_le_left δ (R / 2)])
  have ht1 : Tendsto (fun ε ↦ ∫ r : ℝ, D * tentDeltaDeriv ε (r - R) * (cR - c r)) (𝓝[>] 0)
      (𝓝 (D * deriv c R)) := by
    have hlim := tendsto_tentDeltaDeriv_shift_mul hδ₁ (φ := fun r ↦ D * (cR - c r))
      (φ' := fun r ↦ -(D * c' r))
      (continuousOn_const.mul (continuousOn_const.sub (hc_cont.mono hsub)))
      (fun r hr ↦ (((hc_deriv r (Ioo_subset_Ioo (by linarith [min_le_left δ (R / 2)])
        (by linarith [min_le_left δ (R / 2)]) hr)).const_sub cR).const_mul D).congr_deriv
        (by ring)) ((continuousOn_const.mul (hc'_cont.mono hsub)).neg)
    rw [neg_neg, ← (hc_deriv R ⟨by linarith, by linarith⟩).deriv] at hlim
    exact hlim.congr fun ε ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have ht2 : Tendsto (fun ε ↦ ∫ r : ℝ, tentDelta ε (r - R) * (2 * D / r * (cR - c r))) (𝓝[>] 0)
      (𝓝 (2 * D / R * (cR - c R))) :=
    tendsto_tentDelta_shift_mul hδ₁ ((continuousOn_const.div continuousOn_id fun r hr ↦ by
      dsimp only [id_eq]; linarith [hr.1, min_le_right δ (R / 2)]).mul
        (continuousOn_const.sub (hc_cont.mono hsub)))
  refine (ht1.sub ht2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₁] with ε hε
  have hεR : ε < R := hε.2.trans_le ((min_le_right _ _).trans (by linarith))
  have hsubε : Icc (R - ε) (R + ε) ⊆ Icc (R - δ) (R + δ) :=
    (Icc_subset_Icc (by linarith [hε.2]) (by linarith [hε.2])).trans hsub
  have hae : (fun r ↦ (literalSphericalInRate cR D R ε r -
        literalSphericalOutRate D R ε r * c r) * (4 * Real.pi * r ^ 2)) =ᵐ[volume]
      fun r ↦ D * tentDeltaDeriv ε (r - R) * (cR - c r) -
        tentDelta ε (r - R) * (2 * D / r * (cR - c r)) := by
    filter_upwards [literalSphericalOutRate_ae_eq hε.1 hεR, volume.ae_ne 0] with r hr hr0
    rw [literalSphericalInRate_apply, hr]; field_simp [hr0, Real.pi_ne_zero]; ring
  have hint1 : Integrable (fun r ↦ D * tentDeltaDeriv ε (r - R) * (cR - c r)) :=
    (integrable_tentDeltaDeriv_shift hε.1 (g := fun r ↦ D * (cR - c r))
      (continuousOn_const.mul (continuousOn_const.sub (hc_cont.mono hsubε)))).congr
      (ae_of_all _ fun _ ↦ by ring)
  have hint2 : Integrable (fun r ↦ tentDelta ε (r - R) * (2 * D / r * (cR - c r))) :=
    integrable_of_support_Icc
      ((((continuous_tentDelta ε).comp (continuous_id.sub continuous_const)).continuousOn.fun_mul
        ((continuousOn_const.div continuousOn_id fun r hr ↦ by
          dsimp only [id_eq]; linarith [hr.1, hεR]).fun_mul
            (continuousOn_const.fun_sub (hc_cont.mono hsubε)))).integrableOn_Icc)
      fun r hr ↦ by rw [tentDelta_eq_zero_of_abs_ge hr, zero_mul]
  rw [integral_congr_ae hae, integral_sub hint1 hint2]

/-- At `c R = cR`, the literal `eq:diffinflCDMErates` pairing converges to `D c'(R)`. -/
theorem tendsto_literalSphericalPairing_at_cR {R D cR δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {c c' : ℝ → ℝ} (hc_cont : ContinuousOn c (Icc (R - δ) (R + δ)))
    (hc_deriv : ∀ r ∈ Ioo (R - δ) (R + δ), HasDerivAt c (c' r) r)
    (hc'_cont : ContinuousOn c' (Icc (R - δ) (R + δ))) (hcR : c R = cR) :
    Tendsto (fun ε ↦ ∫ r : ℝ, (literalSphericalInRate cR D R ε r -
        literalSphericalOutRate D R ε r * c r) * (4 * Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 (D * deriv c R)) := by
  simpa [hcR] using tendsto_literalSphericalPairing (cR := cR) hR hδ hc_cont hc_deriv hc'_cont

/-- Concrete counterexample (`R = 1, D = 1, c = id, cR = 1`): literal pairing yields `1 ≠ 4 π`. -/
theorem literalSphericalPairing_counterexample :
    Tendsto (fun ε ↦ ∫ r : ℝ, (literalSphericalInRate 1 1 1 ε r -
        literalSphericalOutRate 1 1 ε r * id r) * (4 * Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 1) ∧
      (4 * Real.pi * (1 : ℝ) ^ 2 * 1 * deriv id 1 = 4 * Real.pi) ∧ (1 : ℝ) ≠ 4 * Real.pi := by
  have ht := tendsto_literalSphericalPairing_at_cR (R := 1) (D := 1) (cR := 1) (δ := 1)
    one_pos one_pos (c := id) (c' := fun _ ↦ 1) continuousOn_id
    (fun r _ ↦ hasDerivAt_id r) continuousOn_const rfl
  rw [show deriv id (1 : ℝ) = 1 from (hasDerivAt_id 1).deriv, mul_one] at ht
  exact ⟨ht, by simp, by linarith [Real.pi_gt_three]⟩

/-! ### 3. 3D Spherical-Shell Boundary-Layer Steady-State Convergence -/

/-- Smoluchowski diffusion-controlled reaction rate `k_S = 4 π σ D` (`eqSmolsrates`). -/
noncomputable def smoluchowskiRate (σ D : ℝ) : ℝ := 4 * Real.pi * σ * D
theorem smoluchowskiRate_def (σ D : ℝ) : smoluchowskiRate σ D = 4 * Real.pi * σ * D := by
  unfold smoluchowskiRate; rfl

/-- Diffusion-influenced reaction rate `k̂_D(κ) = κ k_S / (κ + k_S)` (`eqSmolsrates`). -/
noncomputable def diffInfluencedRate (σ D κ : ℝ) : ℝ :=
  κ * smoluchowskiRate σ D / (κ + smoluchowskiRate σ D)
theorem diffInfluencedRate_def (σ D κ : ℝ) :
    diffInfluencedRate σ D κ = κ * smoluchowskiRate σ D / (κ + smoluchowskiRate σ D) := by
  unfold diffInfluencedRate; rfl

/-- Steady-state Smoluchowski concentration solving `(r^2 c')' = 0` on `[σ, R]` with
Robin BC `4 π σ^2 D c'(σ) = κ c(σ)` and Dirichlet BC `c(R) = c_R`. -/
noncomputable def smoluchowskiSteady (σ R D κ cR r : ℝ) : ℝ :=
  cR * (smoluchowskiRate σ D + κ * (1 - σ / r)) / (smoluchowskiRate σ D + κ * (1 - σ / R))
theorem smoluchowskiSteady_def (σ R D κ cR : ℝ) : smoluchowskiSteady σ R D κ cR = fun r ↦
    cR * (smoluchowskiRate σ D + κ * (1 - σ / r)) / (smoluchowskiRate σ D + κ * (1 - σ / R)) := by
  unfold smoluchowskiSteady; rfl
@[simp] theorem smoluchowskiSteady_apply (σ R D κ cR r : ℝ) : smoluchowskiSteady σ R D κ cR r =
    cR * (smoluchowskiRate σ D + κ * (1 - σ / r)) / (smoluchowskiRate σ D + κ * (1 - σ / R)) := by
  unfold smoluchowskiSteady; rfl

/-- Positivity of the denominator `k_S + κ (1 - σ / R)` in `smoluchowskiSteady`. -/
theorem smoluchowskiSteady_denom_pos {σ R D κ : ℝ}
    (hσ : 0 < σ) (hσR : σ ≤ R) (hD : 0 < D) (hκ : 0 ≤ κ) :
    0 < smoluchowskiRate σ D + κ * (1 - σ / R) := by
  have hkS : 0 < smoluchowskiRate σ D := by rw [smoluchowskiRate_def]; positivity
  exact add_pos_of_pos_of_nonneg hkS
    (mul_nonneg hκ (sub_nonneg.mpr ((div_le_one (hσ.trans_le hσR)).mpr hσR)))

/-- Scale numerator `(R - ε) sinh 1 + (ε^2 / R) (cosh 1 - sinh 1)`. -/
noncomputable def layerScale (R ε : ℝ) : ℝ :=
  (R - ε) * Real.sinh 1 + (ε ^ 2 / R) * (Real.cosh 1 - Real.sinh 1)

/-- Normalization denominator for the 3D spherical-shell boundary-layer profile. -/
noncomputable def layerDenom (σ R D κ ε : ℝ) : ℝ :=
  layerScale R ε * smoluchowskiRate σ D +
    κ * ((R - ε - σ) * (Real.sinh 1 - (ε / R) * Real.cosh 1) +
      ε * (Real.cosh 1 - (ε / R) * Real.sinh 1))

/-- Inner amplitude multiplying `k_S + κ (1 - σ / r)` on `[σ, R - ε]`. -/
noncomputable def smoluchowskiLayerInnerAmp (σ R D κ cR ε : ℝ) : ℝ :=
  cR * layerScale R ε / layerDenom σ R D κ ε

/-- Outer boundary-layer amplitude on `[R - ε, R]`. -/
noncomputable def smoluchowskiLayerOuterAmp (σ R D κ cR ε : ℝ) : ℝ :=
  -(ε * cR * κ * σ / layerDenom σ R D κ ε)

/-- Closed-form `C¹` 3D spherical-shell boundary-layer steady-state radial profile solving
`(r^2 c')' = 0` on `(σ, R - ε)`, `(r (c - c_R))'' = r (c - c_R) / ε^2` on `(R - ε, R)`,
Robin BC `4 π σ^2 D c'(σ) = κ c(σ)`, and Neumann BC `c'(R) = 0`. -/
noncomputable def smoluchowskiLayerProfile (σ R D κ cR ε r : ℝ) : ℝ :=
  if r ≤ R - ε then
    smoluchowskiLayerInnerAmp σ R D κ cR ε * (smoluchowskiRate σ D + κ * (1 - σ / r))
  else cR + (smoluchowskiLayerOuterAmp σ R D κ cR ε / r) *
      (Real.cosh ((R - r) / ε) - (ε / R) * Real.sinh ((R - r) / ε))
theorem smoluchowskiLayerProfile_def (σ R D κ cR ε : ℝ) :
    smoluchowskiLayerProfile σ R D κ cR ε = fun r ↦ if r ≤ R - ε then
      smoluchowskiLayerInnerAmp σ R D κ cR ε * (smoluchowskiRate σ D + κ * (1 - σ / r))
    else cR + (smoluchowskiLayerOuterAmp σ R D κ cR ε / r) *
        (Real.cosh ((R - r) / ε) - (ε / R) * Real.sinh ((R - r) / ε)) := by
  unfold smoluchowskiLayerProfile; rfl
@[simp] theorem smoluchowskiLayerProfile_apply (σ R D κ cR ε r : ℝ) :
    smoluchowskiLayerProfile σ R D κ cR ε r = if r ≤ R - ε then
      smoluchowskiLayerInnerAmp σ R D κ cR ε * (smoluchowskiRate σ D + κ * (1 - σ / r))
    else cR + (smoluchowskiLayerOuterAmp σ R D κ cR ε / r) *
        (Real.cosh ((R - r) / ε) - (ε / R) * Real.sinh ((R - r) / ε)) := by
  unfold smoluchowskiLayerProfile; rfl

/-- First radial derivative of `smoluchowskiLayerProfile` everywhere on `(0, ∞)`. -/
noncomputable def smoluchowskiLayerDeriv (σ R D κ cR ε r : ℝ) : ℝ :=
  if r ≤ R - ε then smoluchowskiLayerInnerAmp σ R D κ cR ε * (κ * σ / r ^ 2)
  else (smoluchowskiLayerOuterAmp σ R D κ cR ε / r ^ 2) *
      (-(r / ε) * (Real.sinh ((R - r) / ε) - (ε / R) * Real.cosh ((R - r) / ε)) -
        (Real.cosh ((R - r) / ε) - (ε / R) * Real.sinh ((R - r) / ε)))
theorem smoluchowskiLayerDeriv_def (σ R D κ cR ε : ℝ) :
    smoluchowskiLayerDeriv σ R D κ cR ε = fun r ↦
      if r ≤ R - ε then smoluchowskiLayerInnerAmp σ R D κ cR ε * (κ * σ / r ^ 2)
      else (smoluchowskiLayerOuterAmp σ R D κ cR ε / r ^ 2) *
          (-(r / ε) * (Real.sinh ((R - r) / ε) - (ε / R) * Real.cosh ((R - r) / ε)) -
            (Real.cosh ((R - r) / ε) - (ε / R) * Real.sinh ((R - r) / ε))) := by
  unfold smoluchowskiLayerDeriv; rfl
@[simp] theorem smoluchowskiLayerDeriv_apply (σ R D κ cR ε r : ℝ) :
    smoluchowskiLayerDeriv σ R D κ cR ε r =
      if r ≤ R - ε then smoluchowskiLayerInnerAmp σ R D κ cR ε * (κ * σ / r ^ 2)
      else (smoluchowskiLayerOuterAmp σ R D κ cR ε / r ^ 2) *
          (-(r / ε) * (Real.sinh ((R - r) / ε) - (ε / R) * Real.cosh ((R - r) / ε)) -
            (Real.cosh ((R - r) / ε) - (ε / R) * Real.sinh ((R - r) / ε))) := by
  unfold smoluchowskiLayerDeriv; rfl

private theorem layerScale_pos {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) : 0 < layerScale R ε :=
  add_pos (mul_pos (sub_pos.mpr hεR) sinh_one_pos)
    (mul_pos (div_pos (sq_pos_of_pos hε) (by linarith)) (sub_pos.mpr (Real.sinh_lt_cosh 1)))

private theorem layerDenom_pos {σ R D κ ε : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 ≤ κ)
    (hε : 0 < ε) (hεR : ε < R - σ) : 0 < layerDenom σ R D κ ε := by
  have hR : 0 < R := by linarith
  have hs := sinh_one_pos; have hcs := sub_pos.mpr (Real.sinh_lt_cosh 1)
  have hc := Real.cosh_pos 1; have hkS : 0 < smoluchowskiRate σ D := by
    unfold smoluchowskiRate; positivity
  have ht2 : 0 < (R - ε - σ) * (Real.sinh 1 - (ε / R) * Real.cosh 1) +
      ε * (Real.cosh 1 - (ε / R) * Real.sinh 1) := by
    rw [show (R - ε - σ) * (Real.sinh 1 - (ε / R) * Real.cosh 1) +
        ε * (Real.cosh 1 - (ε / R) * Real.sinh 1) = (R - ε - σ) * Real.sinh 1 +
          (ε ^ 2 / R) * (Real.cosh 1 - Real.sinh 1) + (ε * σ / R) * Real.cosh 1 by
      field_simp [hR.ne']; ring]
    have h1 : 0 < R - ε - σ := by linarith
    positivity
  exact add_pos_of_pos_of_nonneg (mul_pos (layerScale_pos hε (by linarith)) hkS)
    (mul_nonneg hκ ht2.le)

private theorem smoluchowskiLayerProfile_junction {σ R D κ cR ε : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 ≤ κ) (hε : 0 < ε) (hεR : ε < R - σ) :
    smoluchowskiLayerInnerAmp σ R D κ cR ε * (smoluchowskiRate σ D + κ * (1 - σ / (R - ε))) =
      cR + (smoluchowskiLayerOuterAmp σ R D κ cR ε / (R - ε)) *
        (Real.cosh ((R - (R - ε)) / ε) - (ε / R) * Real.sinh ((R - (R - ε)) / ε)) := by
  have hden := (layerDenom_pos hσ hD hκ hε hεR).ne'
  rw [show (R - (R - ε)) / ε = 1 by rw [sub_sub_cancel, div_self hε.ne'] ]
  unfold smoluchowskiLayerInnerAmp smoluchowskiLayerOuterAmp
  field_simp [(by linarith : R - ε ≠ 0), hden]
  unfold layerDenom layerScale; field_simp [(by linarith : R ≠ 0)]; ring

private theorem smoluchowskiLayerDeriv_junction {σ R D κ cR ε : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 ≤ κ) (hε : 0 < ε) (hεR : ε < R - σ) :
    smoluchowskiLayerInnerAmp σ R D κ cR ε * (κ * σ / (R - ε) ^ 2) =
      (smoluchowskiLayerOuterAmp σ R D κ cR ε / (R - ε) ^ 2) *
        (-((R - ε) / ε) *
            (Real.sinh ((R - (R - ε)) / ε) - (ε / R) * Real.cosh ((R - (R - ε)) / ε)) -
          (Real.cosh ((R - (R - ε)) / ε) - (ε / R) * Real.sinh ((R - (R - ε)) / ε))) := by
  have hden := (layerDenom_pos hσ hD hκ hε hεR).ne'
  rw [show (R - (R - ε)) / ε = 1 by rw [sub_sub_cancel, div_self hε.ne'] ]
  unfold smoluchowskiLayerInnerAmp smoluchowskiLayerOuterAmp layerScale
  field_simp [(by linarith : R ≠ 0), (by linarith : R - ε ≠ 0), hε.ne', hden]; ring

private theorem smoluchowskiLayerProfile_eq_right {σ R D κ cR ε r : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 ≤ κ) (hε : 0 < ε) (hεR : ε < R - σ) (hr : R - ε ≤ r) :
    smoluchowskiLayerProfile σ R D κ cR ε r = cR + (smoluchowskiLayerOuterAmp σ R D κ cR ε / r) *
      (Real.cosh ((R - r) / ε) - (ε / R) * Real.sinh ((R - r) / ε)) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · rw [smoluchowskiLayerProfile_apply, ite_eq_left le_rfl]
    exact smoluchowskiLayerProfile_junction hσ hD hκ hε hεR
  · rw [smoluchowskiLayerProfile_apply, ite_eq_right (not_le.mpr hlt)]

private theorem smoluchowskiLayer_right_hasDerivAt {σ R D κ cR ε r : ℝ} (hε : 0 < ε)
    (hr : r ≠ 0) : HasDerivAt (fun t ↦ cR + (smoluchowskiLayerOuterAmp σ R D κ cR ε / t) *
        (Real.cosh ((R - t) / ε) - (ε / R) * Real.sinh ((R - t) / ε)))
      ((smoluchowskiLayerOuterAmp σ R D κ cR ε / r ^ 2) *
        (-(r / ε) * (Real.sinh ((R - r) / ε) - (ε / R) * Real.cosh ((R - r) / ε)) -
          (Real.cosh ((R - r) / ε) - (ε / R) * Real.sinh ((R - r) / ε)))) r := by
  have ha := hasDerivAt_sub_div R ε r
  have hd := (((((Real.hasDerivAt_cosh _).comp r ha).fun_sub
    (((Real.hasDerivAt_sinh _).comp r ha).const_mul (ε / R))).const_mul
    (smoluchowskiLayerOuterAmp σ R D κ cR ε)).fun_div (hasDerivAt_id r) hr).const_add cR
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [Function.comp_apply, id_eq]; ring)).congr_deriv ?_
  simp only [Function.comp_apply, id_eq]; field_simp [hr, hε.ne']; ring

/-- Global differentiability and `C¹` gluing of `smoluchowskiLayerProfile` on `(0, ∞)`. -/
theorem smoluchowskiLayerProfile_hasDerivAt {σ R D κ cR ε r : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 ≤ κ) (hε : 0 < ε) (hεR : ε < R - σ) (hr : 0 < r) :
    HasDerivAt (smoluchowskiLayerProfile σ R D κ cR ε)
      (smoluchowskiLayerDeriv σ R D κ cR ε r) r := by
  have hdL : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ smoluchowskiLayerInnerAmp σ R D κ cR ε *
      (smoluchowskiRate σ D + κ * (1 - σ / s)))
      (smoluchowskiLayerInnerAmp σ R D κ cR ε * (κ * σ / t ^ 2)) t := fun t ht ↦
    ((((hasDerivAt_const_div_id ht.ne').const_sub 1).const_mul κ).const_add _).const_mul _
      |>.congr_deriv (by ring)
  simpa only [smoluchowskiLayerProfile_def, smoluchowskiLayerDeriv_def] using
    hasDerivAt_ite_le hr hdL (fun t ht ↦ smoluchowskiLayer_right_hasDerivAt hε ht.ne')
      (smoluchowskiLayerProfile_junction hσ hD hκ hε hεR)
      (smoluchowskiLayerDeriv_junction hσ hD hκ hε hεR)

/-- Robin reactive boundary condition at `r = σ` for the 3D boundary-layer profile. -/
theorem smoluchowskiLayerProfile_robin {σ R D κ cR ε : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 ≤ κ) (hε : 0 < ε) (hεR : ε < R - σ) :
    4 * Real.pi * σ ^ 2 * D * deriv (smoluchowskiLayerProfile σ R D κ cR ε) σ =
      κ * smoluchowskiLayerProfile σ R D κ cR ε σ := by
  have hle : σ ≤ R - ε := by linarith
  rw [(smoluchowskiLayerProfile_hasDerivAt hσ hD hκ hε hεR hσ).deriv,
    smoluchowskiLayerDeriv_apply, smoluchowskiLayerProfile_apply, ite_eq_left hle, ite_eq_left hle,
    smoluchowskiRate_def]; field_simp [hσ.ne']; ring

/-- Reflective Neumann boundary condition `c'(R) = 0` for the 3D boundary-layer profile. -/
theorem smoluchowskiLayerProfile_neumann {σ R D κ cR ε : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 ≤ κ) (hε : 0 < ε) (hεR : ε < R - σ) :
    deriv (smoluchowskiLayerProfile σ R D κ cR ε) R = 0 := by
  have hR : 0 < R := by linarith
  rw [(smoluchowskiLayerProfile_hasDerivAt hσ hD hκ hε hεR hR).deriv,
    smoluchowskiLayerDeriv_apply, ite_eq_right (by linarith)]
  simp only [sub_self, zero_div, Real.sinh_zero, Real.cosh_zero, mul_zero, sub_zero, zero_sub]
  field_simp [hR.ne', hε.ne']; ring

/-- Interior harmonic PDE `(r^2 c')' = 0` on `(σ, R - ε)` for `smoluchowskiLayerProfile`. -/
theorem smoluchowskiLayerProfile_ode_interior {σ R D κ cR ε r : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 ≤ κ) (hε : 0 < ε) (hεR : ε < R - σ)
    (hr : r ∈ Ioo σ (R - ε)) :
    HasDerivAt (fun t ↦ t ^ 2 * deriv (smoluchowskiLayerProfile σ R D κ cR ε) t) 0 r := by
  refine (hasDerivAt_const r
    (smoluchowskiLayerInnerAmp σ R D κ cR ε * (κ * σ))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  rw [(smoluchowskiLayerProfile_hasDerivAt hσ hD hκ hε hεR (hσ.trans ht.1)).deriv,
    smoluchowskiLayerDeriv_apply, ite_eq_left ht.2.le]; field_simp [(hσ.trans ht.1).ne']

/-- Boundary-layer radial PDE `(r (c - c_R))'' = r (c - c_R) / ε^2` and
`(r^2 c')' = r^2 (c - c_R) / ε^2` on `(R - ε, R)`. -/
theorem smoluchowskiLayerProfile_ode_layer {σ R D κ cR ε r : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 ≤ κ) (hε : 0 < ε) (hεR : ε < R - σ)
    (hr : r ∈ Ioo (R - ε) R) :
    HasDerivAt (deriv (fun t ↦ t * (smoluchowskiLayerProfile σ R D κ cR ε t - cR)))
        (r * (smoluchowskiLayerProfile σ R D κ cR ε r - cR) / ε ^ 2) r ∧
      HasDerivAt (fun t ↦ t ^ 2 * deriv (smoluchowskiLayerProfile σ R D κ cR ε) t)
        (r ^ 2 * (smoluchowskiLayerProfile σ R D κ cR ε r - cR) / ε ^ 2) r := by
  let P := smoluchowskiLayerOuterAmp σ R D κ cR ε
  let u : ℝ → ℝ := fun t ↦ P * (Real.cosh ((R - t) / ε) - (ε / R) * Real.sinh ((R - t) / ε))
  let u' : ℝ → ℝ :=
    fun t ↦ -(P / ε) * (Real.sinh ((R - t) / ε) - (ε / R) * Real.cosh ((R - t) / ε))
  have hu : ∀ t ∈ Ioo (R - ε) R,
      (fun s ↦ s * (smoluchowskiLayerProfile σ R D κ cR ε s - cR)) =ᶠ[𝓝 t] u := fun t ht ↦
    Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
      dsimp only; rw [smoluchowskiLayerProfile_eq_right hσ hD hκ hε hεR hs.1.le]
      dsimp only [u]; field_simp [(by linarith [hs.1] : 0 < s).ne']; ring
  have hdu : ∀ t, HasDerivAt u (u' t) t := fun t ↦
    ((((Real.hasDerivAt_cosh _).comp t (hasDerivAt_sub_div R ε t)).fun_sub
      (((Real.hasDerivAt_sinh _).comp t (hasDerivAt_sub_div R ε t)).const_mul
        (ε / R))).const_mul P).congr_deriv (by simp only [u']; ring)
  have hdu' : HasDerivAt u' (u r / ε ^ 2) r :=
    ((((Real.hasDerivAt_sinh _).comp r (hasDerivAt_sub_div R ε r)).fun_sub
      (((Real.hasDerivAt_cosh _).comp r (hasDerivAt_sub_div R ε r)).const_mul
        (ε / R))).const_mul (-(P / ε))).congr_deriv (by simp only [u]; field_simp [hε.ne']; ring)
  have h1 : HasDerivAt (deriv (fun t ↦ t * (smoluchowskiLayerProfile σ R D κ cR ε t - cR)))
      (r * (smoluchowskiLayerProfile σ R D κ cR ε r - cR) / ε ^ 2) r := by
    rw [(hu r hr).eq_of_nhds]
    exact hdu'.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun t ht ↦ by
      rw [(hu t ht).deriv_eq, (hdu t).deriv])
  have hf : (fun t ↦ t ^ 2 * deriv (smoluchowskiLayerProfile σ R D κ cR ε) t) =ᶠ[𝓝 r]
      fun t ↦ t * u' t - u t := Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun t ht ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    dsimp only; rw [(smoluchowskiLayerProfile_hasDerivAt hσ hD hκ hε hεR ht0).deriv,
      smoluchowskiLayerDeriv_apply, ite_eq_right (not_le.mpr ht.1)]
    dsimp only [P, u, u']; field_simp [ht0.ne', hε.ne']
  have hdf : HasDerivAt (fun t ↦ t * u' t - u t) (r * (u r / ε ^ 2)) r :=
    (((hasDerivAt_id r).fun_mul hdu').fun_sub (hdu r)).congr_deriv (by simp only [id_eq]; ring)
  exact ⟨h1, (hdf.congr_of_eventuallyEq hf).congr_deriv (by rw [← (hu r hr).eq_of_nhds]; ring)⟩

private theorem tendsto_layerScale {R : ℝ} :
    Tendsto (layerScale R) (𝓝[>] 0) (𝓝 (R * Real.sinh 1)) :=
  (((((tendsto_const_nhds (x := R)).sub tendsto_gt0).mul_const (Real.sinh 1)).add
    (((tendsto_gt0.pow 2).div_const R).mul_const (Real.cosh 1 - Real.sinh 1))).congr
    fun _ ↦ by unfold layerScale; rfl).trans_eq (congrArg 𝓝 (by ring))

private theorem tendsto_layerDenom {σ R D κ : ℝ} (hR : R ≠ 0) :
    Tendsto (layerDenom σ R D κ) (𝓝[>] 0)
      (𝓝 (R * Real.sinh 1 * (smoluchowskiRate σ D + κ * (1 - σ / R)))) := by
  have ha : Tendsto (fun ε ↦ Real.cosh 1 - (ε / R) * Real.sinh 1) (𝓝[>] 0) (𝓝 (Real.cosh 1)) := by
    simpa using (tendsto_const_nhds (x := Real.cosh 1)).sub ((tendsto_gt0.div_const R).mul_const _)
  have hb : Tendsto (fun ε ↦ Real.sinh 1 - (ε / R) * Real.cosh 1) (𝓝[>] 0) (𝓝 (Real.sinh 1)) := by
    simpa using (tendsto_const_nhds (x := Real.sinh 1)).sub ((tendsto_gt0.div_const R).mul_const _)
  refine ((((tendsto_layerScale (R := R)).mul_const (smoluchowskiRate σ D)).add
    (((((tendsto_const_nhds (x := R)).sub tendsto_gt0).sub_const σ |>.mul hb).add
      (tendsto_gt0.mul ha)).const_mul κ)).congr fun _ ↦ by unfold layerDenom; rfl).trans_eq ?_
  congr 1; field_simp [hR]; ring

/-- Pointwise convergence of `smoluchowskiLayerProfile` on `[σ, R]` to `smoluchowskiSteady`
as `ε → 0⁺`. -/
theorem tendsto_smoluchowskiLayerProfile {σ R D κ cR r : ℝ}
    (hσ : 0 < σ) (hσR : σ < R) (hD : 0 < D) (hκ : 0 ≤ κ) (hr : r ∈ Icc σ R) :
    Tendsto (fun ε ↦ smoluchowskiLayerProfile σ R D κ cR ε r) (𝓝[>] 0)
      (𝓝 (smoluchowskiSteady σ R D κ cR r)) := by
  have hR : 0 < R := hσ.trans hσR
  have hne := (smoluchowskiSteady_denom_pos hσ hσR.le hD hκ).ne'
  have hden_pos : 0 < R * Real.sinh 1 * (smoluchowskiRate σ D + κ * (1 - σ / R)) :=
    mul_pos (mul_pos hR sinh_one_pos) (smoluchowskiSteady_denom_pos hσ hσR.le hD hκ)
  have hden_lim := tendsto_layerDenom (σ := σ) (D := D) (κ := κ) hR.ne'
  rcases eq_or_lt_of_le hr.2 with rfl | hrR
  · have hP : Tendsto (smoluchowskiLayerOuterAmp σ r D κ cR) (𝓝[>] 0) (𝓝 0) :=
      ((((by simpa using ((tendsto_gt0.mul_const cR).mul_const κ).mul_const σ :
        Tendsto (fun ε ↦ ε * cR * κ * σ) (𝓝[>] 0) (𝓝 0)).div hden_lim hden_pos.ne').neg).congr
        fun _ ↦ by unfold smoluchowskiLayerOuterAmp; rfl).trans_eq (by simp)
    rw [show smoluchowskiSteady σ r D κ cR r = cR by
      rw [smoluchowskiSteady_apply, mul_div_cancel_right₀ _ hne] ]
    refine (by simpa using (tendsto_const_nhds (x := cR)).add (hP.div_const r) :
      Tendsto (fun ε ↦ cR + smoluchowskiLayerOuterAmp σ r D κ cR ε / r) (𝓝[>] 0) (𝓝 cR)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hσR)] with ε hε
    rw [smoluchowskiLayerProfile_eq_right hσ hD hκ hε.1 hε.2 (by linarith [hε.1]), sub_self,
      zero_div, Real.cosh_zero, Real.sinh_zero, mul_zero, sub_zero, mul_one]
  · have hA : Tendsto (smoluchowskiLayerInnerAmp σ R D κ cR) (𝓝[>] 0)
        (𝓝 (cR / (smoluchowskiRate σ D + κ * (1 - σ / R)))) := by
      have hdiv := ((tendsto_layerScale (R := R)).const_mul cR).div hden_lim hden_pos.ne'
      rw [show cR * (R * Real.sinh 1) / (R * Real.sinh 1 *
          (smoluchowskiRate σ D + κ * (1 - σ / R))) =
        cR / (smoluchowskiRate σ D + κ * (1 - σ / R)) by
          field_simp [(mul_pos hR sinh_one_pos).ne', hne] ] at hdiv
      exact hdiv.congr fun _ ↦ by unfold smoluchowskiLayerInnerAmp; rfl
    refine (by simpa [smoluchowskiSteady_apply, div_mul_eq_mul_div] using
      hA.mul_const (smoluchowskiRate σ D + κ * (1 - σ / r)) :
      Tendsto (fun ε ↦ smoluchowskiLayerInnerAmp σ R D κ cR ε *
        (smoluchowskiRate σ D + κ * (1 - σ / r))) (𝓝[>] 0) _).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hrR)] with ε hε
    rw [smoluchowskiLayerProfile_apply, ite_eq_left (by linarith [hε.2])]

/-- Pointwise convergence at the reservoir interface `r = R`: `c_ε(R) → c_R` as `ε → 0⁺`. -/
theorem tendsto_smoluchowskiLayerProfile_at_R {σ R D κ cR : ℝ}
    (hσ : 0 < σ) (hσR : σ < R) (hD : 0 < D) (hκ : 0 ≤ κ) :
    Tendsto (fun ε ↦ smoluchowskiLayerProfile σ R D κ cR ε R) (𝓝[>] 0) (𝓝 cR) := by
  simpa [smoluchowskiSteady_apply,
    mul_div_cancel_right₀ _ (smoluchowskiSteady_denom_pos hσ hσR.le hD hκ).ne'] using
    tendsto_smoluchowskiLayerProfile (cR := cR) hσ hσR hD hκ ⟨hσR.le, le_rfl⟩

end Papers.arxiv_2404_07119
