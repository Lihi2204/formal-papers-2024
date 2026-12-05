module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ales Wodecki, Jakub Marecek, Vyacheslav
   Kungurtsev, Pavel Eichler, Georgios Korpas, Philip Intallura, "Spectral Methods for Quantum
   Optimal Control: Artificial Boundary Conditions", arXiv:2403.14436 (v1),
   https://arxiv.org/abs/2403.14436v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichParam
public import Papers.arxiv_2403_14436.TransparentBC

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Bidirectional Interior Reduction via Transparent Boundary Conditions

Formalization of the second part of Section 2.3 (*Formulation of the Problem Using Artificial
Boundary Conditions*) of Wodecki et al., *Spectral Methods for Quantum Optimal Control: Artificial
Boundary Conditions* (`arXiv:2403.14436v1`) under standard Lean axioms:

1. **Complex Lerch uniqueness**: `eqOn_Ioi_of_oneSidedLaplace_eq`,
   `oneSidedLaplace_bromwichHalfPlane_eq`.
2. **Forward TBC reduction**: `coupledSchrodinger_implies_tbc_laplace`,
   `coupledSchrodinger_implies_reducedInteriorTBC`.
3. **Converse Bromwich modal synthesis & equivalence**: `hasHalfPlaneDecay_tbcBoundarySymbol`,
   `exteriorModalLaplace`, `exteriorBromwichField`, `reducedInteriorTBC_implies_coupledSchrodinger`,
   `coupledSchrodinger_iff_reducedInteriorTBC`.
4. **Non-degenerate witnesses**: `exists_coupledSchrodinger_tbc_witness`,
   `exteriorBromwich_radiation_ne_zero`, `exists_nonzero_exteriorBromwichField_radiation`.

## Source correspondence

- `main.tex` (`arXiv:2403.14436v1`, Section 2.3, L178–202):
  `\label{boundary_laplace}`, and the reduced interior TBC problem.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_14436

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Complex Lerch Uniqueness for One-Sided Laplace Transforms -/

private lemma cexp_neg_ofReal_mul_eq (s t : ℝ) :
    Complex.exp (-(s : ℂ) * (t : ℂ)) = ((Real.exp (-(s * t)) : ℝ) : ℂ) := by
  rw [show (-(s : ℂ) * (t : ℂ)) = ((-(s * t) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]

private lemma integrableOn_cexp_neg_of_le {h : ℝ → ℂ} {s₀ s : ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * h t) (Set.Ioi 0))
    (hs : s₀ ≤ s) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h t) (Set.Ioi 0) := by
  have hmeas := (by fun_prop : Continuous fun t : ℝ ↦
    Complex.exp (-((s - s₀ : ℝ) : ℂ) * (t : ℂ))).aestronglyMeasurable
      (μ := volume.restrict (Set.Ioi 0))
  rw [IntegrableOn] at hint ⊢
  rw [show (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h t) = fun t : ℝ ↦
    Complex.exp (-((s - s₀ : ℝ) : ℂ) * (t : ℂ)) * (Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * h t) by
      ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring]
  refine hint.norm.mono' (hmeas.mul hint.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, cexp_neg_ofReal_mul_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht]))

private lemma eqOn_proj_of_oneSidedLaplace_eq (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ (z : ℂ) (r : ℝ), L ((r : ℂ) * z) = r * L z) {f g : ℝ → ℂ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * f t) (Set.Ioi 0))
    (hg_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * g t) (Set.Ioi 0))
    (hlap : ∀ s : ℝ, s₀ ≤ s →
      PaleyWiener.oneSidedLaplace f (s : ℂ) = PaleyWiener.oneSidedLaplace g (s : ℂ)) :
    Set.EqOn (fun t ↦ L (f t)) (fun t ↦ L (g t)) (Set.Ioi 0) := by
  have h_eq : ∀ (h : ℝ → ℂ) (s t : ℝ),
      L (Complex.exp (-(s : ℂ) * (t : ℂ)) * h t) = Real.exp (-(s * t)) * L (h t) :=
    fun h s t ↦ by rw [cexp_neg_ofReal_mul_eq, hL]
  refine eq_of_laplace_eq_of_continuousOn (L.continuous.comp_continuousOn hf_cont)
    (L.continuous.comp_continuousOn hg_cont)
    (by simpa only [IntegrableOn, h_eq f s₀] using L.integrable_comp hf_int)
    (by simpa only [IntegrableOn, h_eq g s₀] using L.integrable_comp hg_int) fun s hs ↦ ?_
  have h1 := L.integral_comp_comm (integrableOn_cexp_neg_of_le hf_int hs)
  have h2 := L.integral_comp_comm (integrableOn_cexp_neg_of_le hg_int hs)
  simp only [h_eq, ← PaleyWiener.oneSidedLaplace_def] at h1 h2; rw [h1, h2, hlap s hs]

/-- Complex Lerch uniqueness on $(0, \infty)$ for unilateral Laplace transforms. -/
theorem eqOn_Ioi_of_oneSidedLaplace_eq {f g : ℝ → ℂ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * f t) (Set.Ioi 0))
    (hg_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * g t) (Set.Ioi 0))
    (hlap : ∀ s : ℝ, s₀ ≤ s →
      PaleyWiener.oneSidedLaplace f (s : ℂ) = PaleyWiener.oneSidedLaplace g (s : ℂ)) :
    Set.EqOn f g (Set.Ioi 0) := fun t ht ↦
  Complex.ext
    (eqOn_proj_of_oneSidedLaplace_eq Complex.reCLM (fun z r ↦ by simp)
      hf_cont hg_cont hf_int hg_int hlap ht)
    (eqOn_proj_of_oneSidedLaplace_eq Complex.imCLM (fun z r ↦ by simp)
      hf_cont hg_cont hf_int hg_int hlap ht)

/-- Unilateral Laplace transform of `bromwichHalfPlane σ F` recovers $F(z)$ on
$\{\sigma_0 < \mathrm{Re}(z)\}$ when `HasHalfPlaneDecay σ₀ 0 F` holds and $\sigma_0 < \sigma$. -/
theorem oneSidedLaplace_bromwichHalfPlane_eq {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) {z : ℂ} (hz : σ₀ < z.re) :
    PaleyWiener.oneSidedLaplace (bromwichHalfPlane σ F) z = F z := by
  rw [PaleyWiener.oneSidedLaplace_def]
  exact integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hF hσ hz

/-! ### 2. Forward Reduction: Coupled Schrödinger System to Reduced Interior TBC -/

private lemma aestronglyMeasurable_spatial_deriv_open {U : Set ℝ} (hU : IsOpen U) {w : ℝ → ℝ → ℂ}
    (hw_meas : ∀ x ∈ U, AEStronglyMeasurable (w x) (volume.restrict (Set.Ioi 0)))
    (hw_diff : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun y ↦ w y t) x)
    {x : ℝ} (hx : x ∈ U) :
    AEStronglyMeasurable (fun t ↦ deriv (fun y ↦ w y t) x) (volume.restrict (Set.Ioi 0)) := by
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU x hx
  let step : ℕ → ℝ := fun n ↦ (n : ℝ) + ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) + 1
  have hstep : Tendsto (fun n : ℕ ↦ (step n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop _ (tendsto_atTop_add_const_right atTop _
        (tendsto_natCast_atTop_atTop (R := ℝ)))),
      Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by dsimp [step]; positivity)⟩
  refine aestronglyMeasurable_of_tendsto_ae (f := fun (n : ℕ) (t : ℝ) ↦
      ((step n : ℝ) : ℂ) * (w (x + (step n)⁻¹) t - w x t)) atTop (fun n ↦ ?_) ?_
  · have hpos : 0 < (step n)⁻¹ := by dsimp [step]; positivity
    have hx_mem : x + (step n)⁻¹ ∈ U := hδU <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]
      have hge : 2 / δ ≤ step n := (Nat.le_ceil _).trans (by dsimp [step]; norm_cast; omega)
      exact (inv_anti₀ (by positivity) hge).trans_lt ((inv_div 2 δ).trans_lt (half_lt_self hδ_pos))
    exact ((hw_meas _ hx_mem).sub (hw_meas x hx)).const_mul (step n : ℂ)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine ((hw_diff x hx t ht).hasDerivAt.tendsto_slope_zero_right.comp hstep).congr fun n ↦ ?_
    rw [Function.comp_apply, inv_inv, Complex.real_smul]

private lemma tendsto_deriv_oneSidedLaplace_nhdsWithin {U S : Set ℝ} (hU : IsOpen U)
    (hUS : U ⊆ S) {x₀ M σ₀ : ℝ} {w : ℝ → ℝ → ℂ}
    (hreg : HasHalfPlaneSchrodingerBounds U w M σ₀)
    (hwx_cont : ∀ t ∈ Set.Ioi (0 : ℝ),
      ContinuousWithinAt (fun y ↦ deriv (fun z ↦ w z t) y) S x₀) {s : ℂ} (hs : σ₀ < s.re) :
    DifferentiableOn ℝ (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) U ∧
      Tendsto (fun x ↦ deriv (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) x) (𝓝[U] x₀)
        (𝓝 (PaleyWiener.oneSidedLaplace (fun t ↦ deriv (fun y ↦ w y t) x₀) s)) := by
  obtain ⟨ht_cont, _, _, hx_diff, _, hb, _, hbx, _⟩ := hasHalfPlaneSchrodingerBounds_iff.mp hreg
  have hw_meas : ∀ x ∈ U, AEStronglyMeasurable (w x) (volume.restrict (Set.Ioi 0)) :=
    fun x hx ↦ ((ht_cont x hx).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hhd : ∀ x ∈ U, HasDerivAt (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s)
      (PaleyWiener.oneSidedLaplace (fun t ↦ deriv (fun z ↦ w z t) x) s) x :=
    fun x hx ↦ PaleyWiener.hasDerivAt_oneSidedLaplace_param U hU
      w (fun y t ↦ deriv (fun z ↦ w z t) y) M σ₀ hw_meas
      (fun y hy t ht ↦ (hx_diff y hy t ht).hasDerivAt) hb hbx hs hx
  refine ⟨fun x hx ↦ (hhd x hx).differentiableAt.differentiableWithinAt, ?_⟩
  rw [tendsto_congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
    rw [(hhd x hx).deriv, PaleyWiener.oneSidedLaplace_def]), PaleyWiener.oneSidedLaplace_def]
  have hcexp_m := (by fun_prop : Continuous fun t : ℝ ↦
    Complex.exp (-s * (t : ℂ))).aestronglyMeasurable (μ := volume.restrict (Set.Ioi 0))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ ↦ M * Real.exp (-(s.re - σ₀) * t)) ?_ ?_
    ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hs)).const_mul M) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hcexp_m.mul (aestronglyMeasurable_spatial_deriv_open hU hw_meas hx_diff hx)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
    exact (mul_le_mul_of_nonneg_left (hbx x hx t ht) (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((hwx_cont t ht).mono hUS).tendsto.const_mul _

/-- Forward Laplace-domain TBC reduction on $\{x_l, x_r\}$. -/
theorem coupledSchrodinger_implies_tbc_laplace {x_l x_r V_l V_r M σ₀ : ℝ} (hxlr : x_l < x_r)
    {V : ℝ → ℝ → ℝ} {ψ_ini : ℝ → ℂ} {v w : ℝ → ℝ → ℂ}
    (hpair : IsCoupledSchrodingerPair x_l x_r V ψ_ini v w)
    (hV_l : ∀ x ∈ leftExteriorDomain x_l, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_l)
    (hV_r : ∀ x ∈ rightExteriorDomain x_r, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_r)
    (hreg_l : HasHalfPlaneSchrodingerBounds (leftExteriorDomain x_l) w M σ₀)
    (hreg_r : HasHalfPlaneSchrodingerBounds (rightExteriorDomain x_r) w M σ₀)
    (hwx_cont_l : ∀ t ∈ Set.Ioi (0 : ℝ),
      ContinuousWithinAt (fun y ↦ deriv (fun z ↦ w z t) y) (Set.Iic x_l) x_l)
    (hwx_cont_r : ∀ t ∈ Set.Ioi (0 : ℝ),
      ContinuousWithinAt (fun y ↦ deriv (fun z ↦ w z t) y) (Set.Ici x_r) x_r)
    {s : ℂ} (hs_pos : 0 < s.re) (hs_absc : σ₀ < s.re)
    (hw_cont_l : ContinuousOn (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) (Set.Iic x_l))
    (hw_c2_l : ContDiffOn ℝ 2 (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) (Set.Iio x_l))
    (hw_l2_l :
      MemLp (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) 2 (volume.restrict (Set.Iio x_l)))
    (hw_cont_r : ContinuousOn (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) (Set.Ici x_r))
    (hw_c2_r : ContDiffOn ℝ 2 (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) (Set.Ioi x_r))
    (hw_l2_r :
      MemLp (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) 2 (volume.restrict (Set.Ioi x_r)))
    {xb : ℝ} (hxb : xb ∈ ({x_l, x_r} : Set ℝ)) :
    PaleyWiener.oneSidedLaplace (fun t ↦ deriv (fun y ↦ v y t) xb) s =
      tbcBoundarySymbol x_l x_r V_l V_r (fun y z ↦ PaleyWiener.oneSidedLaplace (v y) z) xb s := by
  have hmatch_lap : PaleyWiener.oneSidedLaplace (fun t ↦ deriv (fun y ↦ v y t) xb) s =
      PaleyWiener.oneSidedLaplace (fun t ↦ deriv (fun y ↦ w y t) xb) s := by
    simp only [PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [((isCoupledSchrodingerPair_iff.mp hpair).2.2.1 xb hxb t ht).2]
  rw [hmatch_lap]
  rcases hxb with rfl | rfl
  · obtain ⟨hdiff, htend⟩ := tendsto_deriv_oneSidedLaplace_nhdsWithin isOpen_Iio
      Set.Iio_subset_Iic_self (leftExteriorDomain_def xb ▸ hreg_l) hwx_cont_l hs_absc
    rw [tbcBoundarySymbol_left hxlr.ne, ← (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
      ((hw_cont_l xb Set.self_mem_Iic).mono Set.Iio_subset_Iic_self) self_mem_nhdsWithin
      htend).derivWithin (uniqueDiffOn_Iic xb xb Set.self_mem_Iic)]
    exact (leftExterior_radiation_of_coupled hpair hV_l hreg_l hs_pos hs_absc
      hw_cont_l hw_c2_l hw_l2_l).2
  · obtain ⟨hdiff, htend⟩ := tendsto_deriv_oneSidedLaplace_nhdsWithin isOpen_Ioi
      Set.Ioi_subset_Ici_self (rightExteriorDomain_def xb ▸ hreg_r) hwx_cont_r hs_absc
    rw [tbcBoundarySymbol_right, ← (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
      ((hw_cont_r xb Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self) self_mem_nhdsWithin
      htend).derivWithin (uniqueDiffOn_Ici xb xb Set.self_mem_Ici)]
    exact (rightExterior_radiation_of_coupled hpair hV_r hreg_r hs_pos hs_absc
      hw_cont_r hw_c2_r hw_l2_r).2

/-- Forward time-domain TBC reduction from `IsCoupledSchrodingerPair` to `IsReducedInteriorTBC`. -/
theorem coupledSchrodinger_implies_reducedInteriorTBC {x_l x_r V_l V_r M σ₀ σ : ℝ}
    (hxlr : x_l < x_r) (hσ : max 0 σ₀ < σ) {V : ℝ → ℝ → ℝ} {ψ_ini : ℝ → ℂ} {v w : ℝ → ℝ → ℂ}
    (hpair : IsCoupledSchrodingerPair x_l x_r V ψ_ini v w)
    (hV_l : ∀ x ∈ leftExteriorDomain x_l, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_l)
    (hV_r : ∀ x ∈ rightExteriorDomain x_r, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_r)
    (hreg_l : HasHalfPlaneSchrodingerBounds (leftExteriorDomain x_l) w M σ₀)
    (hreg_r : HasHalfPlaneSchrodingerBounds (rightExteriorDomain x_r) w M σ₀)
    (hwx_cont_l : ∀ t ∈ Set.Ioi (0 : ℝ),
      ContinuousWithinAt (fun y ↦ deriv (fun z ↦ w z t) y) (Set.Iic x_l) x_l)
    (hwx_cont_r : ∀ t ∈ Set.Ioi (0 : ℝ),
      ContinuousWithinAt (fun y ↦ deriv (fun z ↦ w z t) y) (Set.Ici x_r) x_r)
    (hw_lap_l : ∀ s : ℝ, σ ≤ s →
      ContinuousOn (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) (Set.Iic x_l) ∧
      ContDiffOn ℝ 2 (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) (Set.Iio x_l) ∧
      MemLp (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) 2 (volume.restrict (Set.Iio x_l)))
    (hw_lap_r : ∀ s : ℝ, σ ≤ s →
      ContinuousOn (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) (Set.Ici x_r) ∧
      ContDiffOn ℝ 2 (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) (Set.Ioi x_r) ∧
      MemLp (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) 2 (volume.restrict (Set.Ioi x_r)))
    (hdecay_sym : ∀ xb ∈ ({x_l, x_r} : Set ℝ), HasHalfPlaneDecay σ₀ 0
      (tbcBoundarySymbol x_l x_r V_l V_r (fun y z ↦ PaleyWiener.oneSidedLaplace (v y) z) xb))
    (hvx_cont : ∀ xb ∈ ({x_l, x_r} : Set ℝ),
      ContinuousOn (fun t ↦ deriv (fun y ↦ v y t) xb) (Set.Ioi 0))
    (hvx_int : ∀ xb ∈ ({x_l, x_r} : Set ℝ), IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * (t : ℂ)) * deriv (fun y ↦ v y t) xb) (Set.Ioi 0)) :
    IsReducedInteriorTBC x_l x_r V_l V_r σ V ψ_ini v := by
  have hσ0 : 0 < σ := lt_of_le_of_lt (le_max_left 0 σ₀) hσ
  have hσ_gt : σ₀ < σ := lt_of_le_of_lt (le_max_right 0 σ₀) hσ
  have hp := isCoupledSchrodingerPair_iff.mp hpair
  refine isReducedInteriorTBC_iff.mpr ⟨hp.1, fun xb hxb t ht ↦ ?_, hp.2.2.2.1.1⟩
  have hF := hdecay_sym xb hxb
  refine eqOn_Ioi_of_oneSidedLaplace_eq (hvx_cont xb hxb)
    (continuous_bromwichHalfPlane hF hσ_gt).continuousOn (hvx_int xb hxb)
    ((integrableOn_cexp_neg_mul_bromwichHalfPlane hF hσ_gt (by simp [hσ_gt])).mono_set
      Set.Ioi_subset_Ici_self) (fun s hs ↦ ?_) ht
  obtain ⟨hcl, hc2l, hl2l⟩ := hw_lap_l s hs
  obtain ⟨hcr, hc2r, hl2r⟩ := hw_lap_r s hs
  rw [coupledSchrodinger_implies_tbc_laplace hxlr hpair hV_l hV_r hreg_l hreg_r
      hwx_cont_l hwx_cont_r (by simp; linarith) (by simp; linarith) hcl hc2l hl2l hcr hc2r hl2r hxb,
    oneSidedLaplace_bromwichHalfPlane_eq hF hσ_gt (by simp; linarith)]

/-! ### 3. Converse Bromwich Modal Synthesis and Bidirectional TBC Equivalence -/

private lemma differentiableOn_schrodingerDispersionRoot (V₀ : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ PDE.schrodingerDispersionRoot z V₀) {z : ℂ | 0 < z.re} := by
  intro z hz; rw [funext fun w ↦ PDE.schrodingerDispersionRoot_def w V₀]
  exact (((differentiableAt_id.const_mul (-Complex.I)).add_const (V₀ : ℂ)).cpow
    (differentiableAt_const ((2 : ℂ)⁻¹))
    (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith [Set.mem_ofPred.mp hz])))
      ).differentiableWithinAt

private lemma norm_schrodingerDispersionRoot_le (z : ℂ) (V₀ : ℝ) :
    ‖PDE.schrodingerDispersionRoot z V₀‖ ≤ (1 + |V₀|) * (1 + ‖z‖) := by
  have hsq : ‖PDE.schrodingerDispersionRoot z V₀‖ ^ 2 = ‖-Complex.I * z + (V₀ : ℂ)‖ := by
    rw [← norm_pow, PDE.schrodingerDispersionRoot_sq]
  have htri : ‖-Complex.I * z + (V₀ : ℂ)‖ ≤ ‖z‖ + |V₀| :=
    (norm_add_le _ _).trans (by simp [Complex.norm_real])
  nlinarith [sq_nonneg (‖PDE.schrodingerDispersionRoot z V₀‖ - 1 / 2), norm_nonneg z, abs_nonneg V₀]

private lemma hasHalfPlaneDecay_schrodingerDispersionRoot_mul {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀)
    {m : ℕ} (V₀ : ℝ) {G : ℂ → ℂ} (hG : HasHalfPlaneDecay σ₀ (m + 1) G) :
    HasHalfPlaneDecay σ₀ m (fun z : ℂ ↦ PDE.schrodingerDispersionRoot z V₀ * G z) := by
  refine hasHalfPlaneDecay_iff.mpr ⟨((differentiableOn_schrodingerDispersionRoot V₀).mono
    fun z hz ↦ lt_of_le_of_lt hσ₀ hz).mul hG.differentiableOn, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hG.bound hσ₁
  refine ⟨(1 + |V₀|) * C, by positivity, fun z hz ↦ ?_⟩
  have h1z : 0 < 1 + ‖z‖ := by positivity
  rw [norm_mul]
  exact (mul_le_mul (norm_schrodingerDispersionRoot_le z V₀) (hb z hz) (norm_nonneg _)
    (by positivity)).trans_eq (by
      rw [show (1 + ‖z‖) ^ (m + 1 + 2) = (1 + ‖z‖) * (1 + ‖z‖) ^ (m + 2) by ring]
      field_simp [h1z.ne'])

/-- Polynomial half-plane decay of order $m + 1$ for $\widehat{v}(x_b)$ ($\sigma_0 \ge 0$) implies
`HasHalfPlaneDecay σ₀ m` for `tbcBoundarySymbol` at $x_b$. -/
theorem hasHalfPlaneDecay_tbcBoundarySymbol {x_l x_r V_l V_r σ₀ : ℝ} (hxlr : x_l < x_r)
    (hσ₀ : 0 ≤ σ₀) {m : ℕ} {vHat : ℝ → ℂ → ℂ}
    (hdecay : ∀ xb ∈ ({x_l, x_r} : Set ℝ), HasHalfPlaneDecay σ₀ (m + 1) (vHat xb))
    {xb : ℝ} (hxb : xb ∈ ({x_l, x_r} : Set ℝ)) :
    HasHalfPlaneDecay σ₀ m (tbcBoundarySymbol x_l x_r V_l V_r vHat xb) := by
  rcases hxb with rfl | rfl
  · rw [funext fun s ↦ tbcBoundarySymbol_left hxlr.ne V_l V_r vHat s]
    exact hasHalfPlaneDecay_schrodingerDispersionRoot_mul hσ₀ V_l (hdecay xb (Or.inl rfl))
  · rw [show tbcBoundarySymbol x_l xb V_l V_r vHat xb =
      fun s ↦ -(PDE.schrodingerDispersionRoot s V_r * vHat xb s) from
        funext fun s ↦ by rw [tbcBoundarySymbol_right, neg_mul]]
    exact (hasHalfPlaneDecay_schrodingerDispersionRoot_mul hσ₀ V_r (hdecay xb (Or.inr rfl))).neg

/-- Exterior modal Laplace kernel extending `repairedRightExteriorLaplace` on $[x_r, \infty)$ and
`repairedLeftExteriorLaplace` on $(-\infty, x_l]$ across the interfaces by linear Taylor
extensions on $((x_l + x_r)/2, x_r)$ and $(x_l, (x_l + x_r)/2)$. -/
noncomputable def exteriorModalLaplace (x_l x_r V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ)
    (s : ℂ) (x : ℝ) : ℂ :=
  if x_r ≤ x then repairedRightExteriorLaplace (vHat x_r s) V_r s x_r x
  else if (x_l + x_r) / 2 < x then
    (1 - PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat x_r s
  else if x ≤ x_l then repairedLeftExteriorLaplace (vHat x_l s) V_l s x_l x
  else if x < (x_l + x_r) / 2 then
    (1 + PDE.schrodingerDispersionRoot s V_l * ((x - x_l : ℝ) : ℂ)) * vHat x_l s
  else 0

/-- Definitional unfolding of `exteriorModalLaplace`. -/
lemma exteriorModalLaplace_def (x_l x_r V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ) :
    exteriorModalLaplace x_l x_r V_l V_r vHat = fun s x ↦
      if x_r ≤ x then repairedRightExteriorLaplace (vHat x_r s) V_r s x_r x
      else if (x_l + x_r) / 2 < x then
        (1 - PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat x_r s
      else if x ≤ x_l then repairedLeftExteriorLaplace (vHat x_l s) V_l s x_l x
      else if x < (x_l + x_r) / 2 then
        (1 + PDE.schrodingerDispersionRoot s V_l * ((x - x_l : ℝ) : ℂ)) * vHat x_l s
      else 0 := by rfl

/-- Evaluation of `exteriorModalLaplace` on $[x_r, \infty)$. -/
@[simp, grind =]
lemma exteriorModalLaplace_of_le_right (x_l x_r V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ)
    (s : ℂ) {x : ℝ} (hx : x_r ≤ x) :
    exteriorModalLaplace x_l x_r V_l V_r vHat s x =
      repairedRightExteriorLaplace (vHat x_r s) V_r s x_r x := by
  rw [exteriorModalLaplace_def]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `exteriorModalLaplace` on $(-\infty, x_l]$ when $x_l < x_r$. -/
lemma exteriorModalLaplace_of_le_left {x_l x_r : ℝ} (hxlr : x_l < x_r) (V_l V_r : ℝ)
    (vHat : ℝ → ℂ → ℂ) (s : ℂ) {x : ℝ} (hx : x ≤ x_l) :
    exteriorModalLaplace x_l x_r V_l V_r vHat s x =
      repairedLeftExteriorLaplace (vHat x_l s) V_l s x_l x := by
  rw [exteriorModalLaplace_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Right interface trace of `exteriorModalLaplace` at $x = x_r$. -/
lemma exteriorModalLaplace_right_trace (x_l x_r V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ) (s : ℂ) :
    exteriorModalLaplace x_l x_r V_l V_r vHat s x_r = vHat x_r s := by
  rw [exteriorModalLaplace_of_le_right x_l x_r V_l V_r vHat s le_rfl,
    repairedRightExteriorLaplace_apply]; simp

/-- Left interface trace of `exteriorModalLaplace` at $x = x_l$ when $x_l < x_r$. -/
lemma exteriorModalLaplace_left_trace {x_l x_r : ℝ} (hxlr : x_l < x_r) (V_l V_r : ℝ)
    (vHat : ℝ → ℂ → ℂ) (s : ℂ) :
    exteriorModalLaplace x_l x_r V_l V_r vHat s x_l = vHat x_l s := by
  rw [exteriorModalLaplace_of_le_left hxlr V_l V_r vHat s le_rfl,
    repairedLeftExteriorLaplace_apply]; simp

/-- Synthesized time-domain exterior field via Bromwich inversion of `exteriorModalLaplace`. -/
noncomputable def exteriorBromwichField (x_l x_r V_l V_r σ : ℝ) (v : ℝ → ℝ → ℂ)
    (x t : ℝ) : ℂ :=
  bromwichHalfPlane σ (fun s ↦ exteriorModalLaplace x_l x_r V_l V_r
    (fun y z ↦ PaleyWiener.oneSidedLaplace (v y) z) s x) t

/-- Definitional unfolding of `exteriorBromwichField`. -/
lemma exteriorBromwichField_def (x_l x_r V_l V_r σ : ℝ) (v : ℝ → ℝ → ℂ) :
    exteriorBromwichField x_l x_r V_l V_r σ v = fun x t ↦
      bromwichHalfPlane σ (fun s ↦ exteriorModalLaplace x_l x_r V_l V_r
        (fun y z ↦ PaleyWiener.oneSidedLaplace (v y) z) s x) t := by rfl

/-- Pointwise evaluation of `exteriorBromwichField`. -/
@[simp, grind =]
lemma exteriorBromwichField_apply (x_l x_r V_l V_r σ : ℝ) (v : ℝ → ℝ → ℂ) (x t : ℝ) :
    exteriorBromwichField x_l x_r V_l V_r σ v x t =
      bromwichHalfPlane σ (fun s ↦ exteriorModalLaplace x_l x_r V_l V_r
        (fun y z ↦ PaleyWiener.oneSidedLaplace (v y) z) s x) t := by rfl

private noncomputable def modalRay (sgn V₀ x₀ : ℝ) (G : ℂ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * ((x - x₀ : ℝ) : ℂ)) * G z

private lemma modalRay_neg_one (V_r x_r : ℝ) (G : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    modalRay (-1) V_r x_r G z x = repairedRightExteriorLaplace (G z) V_r z x_r x := by
  simp [modalRay, repairedRightExteriorLaplace_apply]

private lemma modalRay_one (V_l x_l : ℝ) (G : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    modalRay 1 V_l x_l G z x = repairedLeftExteriorLaplace (G z) V_l z x_l x := by
  simp [modalRay, repairedLeftExteriorLaplace_apply]

private lemma contDiff_cexp_linear (r c : ℂ) (x₀ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun x : ℝ ↦ Complex.exp (r * ((x - x₀ : ℝ) : ℂ)) * c) :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_id.sub contDiff_const))).cexp).mul contDiff_const

private lemma norm_cexp_modalRay_le_one {z : ℂ} (hz : 0 < z.re) {sgn V₀ x₀ x : ℝ}
    (hx : sgn * (x - x₀) ≤ 0) :
    ‖Complex.exp ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * ((x - x₀ : ℝ) : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, show ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ *
    ((x - x₀ : ℝ) : ℂ)).re = (PDE.schrodingerDispersionRoot z V₀).re * (sgn * (x - x₀)) by
      simp; ring]
  exact Real.exp_le_one_iff.mpr (by nlinarith [PDE.re_schrodingerDispersionRoot_pos hz V₀])

private lemma hasHalfPlaneDecay_modalRay {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) {m : ℕ}
    (sgn V₀ x₀ x : ℝ) (hx : sgn * (x - x₀) ≤ 0) {G : ℂ → ℂ} (hG : HasHalfPlaneDecay σ₀ m G) :
    HasHalfPlaneDecay σ₀ m (fun z ↦ modalRay sgn V₀ x₀ G z x) := by
  refine hasHalfPlaneDecay_iff.mpr ⟨((((differentiableOn_schrodingerDispersionRoot V₀).mono
    fun z hz ↦ lt_of_le_of_lt hσ₀ hz).const_mul (sgn : ℂ)).mul_const _).cexp.mul
      hG.differentiableOn, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hG.bound hσ₁
  exact ⟨C, hC, fun z hz ↦ by
    dsimp only [modalRay]; rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (norm_cexp_modalRay_le_one (by linarith) hx)).trans (hb z hz)⟩

private lemma iteratedDeriv_cexp_linear (r c : ℂ) (x₀ : ℝ) :
    ∀ k : ℕ, ∀ u : ℝ,
      iteratedDeriv k (fun y : ℝ ↦ Complex.exp (r * ((y - x₀ : ℝ) : ℂ)) * c) u =
        r ^ k * Complex.exp (r * ((u - x₀ : ℝ) : ℂ)) * c
  | 0, _ => by simp
  | k + 1, u => by
    rw [iteratedDeriv_succ, funext (iteratedDeriv_cexp_linear r c x₀ k)]
    have hsub : HasDerivAt (fun y : ℝ ↦ ((y - x₀ : ℝ) : ℂ)) 1 u := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := u)).hasDerivAt.sub_const (x₀ : ℂ)
    refine ((((hsub.const_mul r).cexp.const_mul (r ^ k)).mul_const c).congr_deriv ?_).deriv
    rw [pow_succ]; ring

private lemma one_add_im_sq_le_sq (z : ℂ) : 1 + z.im ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
  have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  calc 1 + z.im ^ 2 = 1 + |z.im| ^ 2 := by rw [sq_abs]
    _ ≤ (1 + |z.im|) ^ 2 := by nlinarith [abs_nonneg z.im]
    _ ≤ (1 + ‖z‖) ^ 2 := by gcongr

private lemma hasParamVerticalDecay_modalRay {σ₀ σ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ < σ)
    (sgn V₀ x₀ : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) {U : Set ℝ} (hU : IsOpen U)
    (hU_le : ∀ x ∈ U, sgn * (x - x₀) ≤ 0) {G : ℂ → ℂ} (hG : HasHalfPlaneDecay σ₀ 3 G) :
    HasParamVerticalDecay σ U 2 (modalRay sgn V₀ x₀ G) := by
  have hsgn_norm : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  refine hasParamVerticalDecay_iff.mpr ⟨fun y ↦ (contDiff_cexp_linear _ _ x₀).contDiffOn,
    fun x hx ↦ ((hasHalfPlaneDecay_modalRay hσ₀ sgn V₀ x₀ x (hU_le x hx)
      hG).differentiableOn.continuousOn.comp_continuous (by fun_prop)
      fun y ↦ by simp [hσ]).aestronglyMeasurable,
    fun u₀ hu₀ ↦ ⟨U, hU.mem_nhds hu₀, Subset.rfl, fun j k hjk ↦ ?_⟩⟩
  obtain ⟨C, hC, hb⟩ := hG.bound hσ
  refine ⟨(1 + |V₀|) ^ k * C, by positivity, fun y u hu ↦ ?_⟩
  let z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = σ := by simp [z]
  have hz_pos : 0 < z.re := by linarith
  change ‖z ^ j * iteratedDeriv k (modalRay sgn V₀ x₀ G z) u‖ ≤ ((1 + |V₀|) ^ k * C) / (1 + y ^ 2)
  rw [show modalRay sgn V₀ x₀ G z = fun q : ℝ ↦
        Complex.exp ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * ((q - x₀ : ℝ) : ℂ)) * G z
      from rfl,
    iteratedDeriv_cexp_linear _ _ x₀ k u, norm_mul, norm_pow, norm_mul, norm_mul, norm_pow,
    norm_mul, hsgn_norm, one_mul]
  have hexp_le := norm_cexp_modalRay_le_one (V₀ := V₀) hz_pos (hU_le u hu)
  have hp1 : ‖z‖ ^ j * ‖PDE.schrodingerDispersionRoot z V₀‖ ^ k ≤
      (1 + |V₀|) ^ k * (1 + ‖z‖) ^ 3 := by
    have hz1 : ‖z‖ ≤ 1 + ‖z‖ := by linarith
    have hpow := mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz1 j)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_schrodingerDispersionRoot_le z V₀) k)
      (by positivity) (by positivity)
    refine hpow.trans ?_
    rw [mul_pow, ← mul_assoc, mul_right_comm, ← pow_add, mul_comm ((1 + ‖z‖) ^ (j + k))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)) (by positivity)
  have hne : 1 + ‖z‖ ≠ 0 := by positivity
  calc ‖z‖ ^ j * (‖PDE.schrodingerDispersionRoot z V₀‖ ^ k *
        ‖Complex.exp ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * ((u - x₀ : ℝ) : ℂ))‖ * ‖G z‖)
      ≤ ((1 + |V₀|) ^ k * (1 + ‖z‖) ^ 3) * (C / (1 + ‖z‖) ^ 5) := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) hexp_le) (norm_nonneg _))
          (by positivity)).trans ?_
        rw [← mul_assoc]; exact mul_le_mul hp1 (hb z hz_re.ge) (norm_nonneg _) (by positivity)
    _ = ((1 + |V₀|) ^ k * C) / (1 + ‖z‖) ^ 2 := by
        rw [show (1 + ‖z‖) ^ 5 = (1 + ‖z‖) ^ 3 * (1 + ‖z‖) ^ 2 by ring]; field_simp [hne]
    _ ≤ ((1 + |V₀|) ^ k * C) / (1 + y ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by simpa [z] using one_add_im_sq_le_sq z)

private lemma modalRay_bromwich_pde_and_bounds (σ₀ σ₁ σ : ℝ) (hσ₀ : 0 ≤ σ₀)
    (hσ₁ : σ₀ < σ₁) (hσ : σ₁ < σ) (sgn V₀ x₀ : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (U : Set ℝ) (hU : IsOpen U) (hU_le : ∀ x ∈ U, sgn * (x - x₀) ≤ 0)
    {G : ℂ → ℂ} (hG : HasHalfPlaneDecay σ₀ 3 G) {w : ℝ → ℝ → ℂ}
    (hw_eq : ∀ x ∈ U, ∀ t : ℝ, w x t = bromwichHalfPlane σ (fun z ↦ modalRay sgn V₀ x₀ G z x) t) :
    (∀ x ∈ U, ∀ t : ℝ,
      Complex.I * deriv (w x) t + deriv (fun y ↦ deriv (fun u ↦ w u t) y) x =
        (V₀ : ℂ) * w x t) ∧
    (∃ M : ℝ, HasHalfPlaneSchrodingerBounds U w M σ₁) := by
  have hσ₀_lt : σ₀ < σ := hσ₁.trans hσ
  have hsgn_sq : (sgn : ℂ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_norm : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  have hparam := hasParamVerticalDecay_modalRay hσ₀ hσ₀_lt sgn V₀ x₀ hsgn hU hU_le hG
  have hdR : ∀ x ∈ U, HasHalfPlaneDecay σ₀ 3 (fun z ↦ modalRay sgn V₀ x₀ G z x) :=
    fun x hx ↦ hasHalfPlaneDecay_modalRay hσ₀ sgn V₀ x₀ x (hU_le x hx) hG
  have hw_fun : ∀ x ∈ U, w x = bromwichHalfPlane σ (fun z ↦ modalRay sgn V₀ x₀ G z x) :=
    fun x hx ↦ funext (hw_eq x hx)
  have hdt : ∀ x ∈ U, ∀ t : ℝ,
      deriv (w x) t = bromwichHalfPlane σ (fun z ↦ z * modalRay sgn V₀ x₀ G z x) t :=
    fun x hx t ↦ hw_fun x hx ▸ (hasDerivAt_bromwichHalfPlane
      ((hdR x hx).mono_order (by decide : 1 ≤ 3)) hσ₀_lt t).deriv
  have hdx : ∀ x ∈ U, ∀ t : ℝ, deriv (fun y ↦ w y t) x = bromwichHalfPlane σ
      (fun z ↦ ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀) * modalRay sgn V₀ x₀ G z x) t := by
    intro x hx t
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hx) fun u hu ↦ hw_eq u hu t),
      ← iteratedDeriv_one, iteratedDeriv_bromwichHalfPlane_param hU hparam (by decide : 1 ≤ 2) hx]
    congr 1; ext z
    rw [show modalRay sgn V₀ x₀ G z = fun q : ℝ ↦
      Complex.exp ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * ((q - x₀ : ℝ) : ℂ)) * G z
      from rfl, iteratedDeriv_cexp_linear _ _ x₀ 1 x, pow_one]
    dsimp only [modalRay]; ring
  have hdxx : ∀ x ∈ U, ∀ t : ℝ, deriv (fun y ↦ deriv (fun u ↦ w u t) y) x =
      bromwichHalfPlane σ (fun z ↦ (-Complex.I * z + (V₀ : ℂ)) * modalRay sgn V₀ x₀ G z x) t := by
    intro x hx t
    have heq : deriv (fun y ↦ deriv (fun u ↦ w u t) y) x =
        iteratedDeriv 2 (fun u ↦ bromwichHalfPlane σ (fun z ↦ modalRay sgn V₀ x₀ G z u) t) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hx) fun y hy ↦
        Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hy) fun u hu ↦ hw_eq u hu t))
    rw [heq, iteratedDeriv_bromwichHalfPlane_param hU hparam le_rfl hx]
    congr 1; ext z
    rw [show modalRay sgn V₀ x₀ G z = fun q : ℝ ↦
      Complex.exp ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * ((q - x₀ : ℝ) : ℂ)) * G z
      from rfl, iteratedDeriv_cexp_linear _ _ x₀ 2 x, mul_pow, hsgn_sq, one_mul,
      PDE.schrodingerDispersionRoot_sq]
    dsimp only [modalRay]; ring
  have hd_pot : ∀ x ∈ U, HasHalfPlaneDecay σ₀ 0
      (fun z ↦ (-Complex.I * z + (V₀ : ℂ)) * modalRay sgn V₀ x₀ G z x) := fun x hx ↦ by
    have hsp : (fun z ↦ (-Complex.I * z + (V₀ : ℂ)) * modalRay sgn V₀ x₀ G z x) =
        fun z ↦ -(Complex.I * (z * modalRay sgn V₀ x₀ G z x)) +
          (V₀ : ℂ) * modalRay sgn V₀ x₀ G z x := by ext z; ring
    exact hsp ▸ ((((hdR x hx).mono_order (by decide : 1 ≤ 3)).mul_id).const_mul Complex.I).neg.add
      (((hdR x hx).mono_order (by decide : 0 ≤ 3)).const_mul (V₀ : ℂ))
  have hd_wx : ∀ x ∈ U, HasHalfPlaneDecay σ₀ 0
      (fun z ↦ ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀) * modalRay sgn V₀ x₀ G z x) :=
    fun x hx ↦ by
      have hd := ((hasHalfPlaneDecay_schrodingerDispersionRoot_mul hσ₀ V₀ (hdR x hx)).mono_order
        (by decide : 0 ≤ 2)).const_mul (sgn : ℂ)
      exact (show (fun z ↦ (sgn : ℂ) * (PDE.schrodingerDispersionRoot z V₀ *
        modalRay sgn V₀ x₀ G z x)) = fun z ↦ ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀) *
        modalRay sgn V₀ x₀ G z x by ext z; ring) ▸ hd
  refine ⟨fun x hx t ↦ ?_, ?_⟩
  · have hd1 := (((hdR x hx).mono_order (by decide : 1 ≤ 3)).mul_id).const_mul Complex.I
    rw [hdt x hx t, ← bromwichHalfPlane_const_mul, hdxx x hx t,
      ← bromwichHalfPlane_add t hd1 (hd_pot x hx) hσ₀_lt,
      show (fun z ↦ Complex.I * (z * modalRay sgn V₀ x₀ G z x) +
        (-Complex.I * z + (V₀ : ℂ)) * modalRay sgn V₀ x₀ G z x) =
        fun z ↦ (V₀ : ℂ) * modalRay sgn V₀ x₀ G z x by ext z; ring,
      bromwichHalfPlane_const_mul, hw_eq x hx t]
  · obtain ⟨C, hC, hb⟩ := hG.bound hσ₁
    have hMC : 0 ≤ (1 + |V₀|) * C := by positivity
    have hcd_x : ∀ t : ℝ, ∀ x ∈ U, ContDiffAt ℝ 2 (fun y ↦ w y t) x := fun t x hx ↦
      (((contDiffOn_bromwichHalfPlane_param hU hparam).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨Set.mem_univ t, hy⟩) x hx).contDiffAt
        (hU.mem_nhds hx)).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hw_eq y hy t)
    have hbd_mul : ∀ x ∈ U, ∀ (P : ℂ → ℂ),
        HasHalfPlaneDecay σ₀ 0 (fun z ↦ P z * modalRay sgn V₀ x₀ G z x) →
        (∀ z : ℂ, ‖P z‖ ≤ (1 + |V₀|) * (1 + ‖z‖)) → ∀ t : ℝ,
        ‖bromwichHalfPlane σ (fun z ↦ P z * modalRay sgn V₀ x₀ G z x) t‖ ≤
          ((1 + |V₀|) * C) * Real.exp (σ₁ * t) := fun x hx P hP hP_le t ↦ by
      refine (norm_bromwichHalfPlane_le hP hσ₀_lt hσ₁ hMC (fun z hz ↦ ?_) t).trans
        (mul_le_mul_of_nonneg_right (div_le_self hMC one_le_two) (Real.exp_pos _).le)
      have h1z : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      have hne : 1 + ‖z‖ ≠ 0 := by positivity
      have hray : ‖modalRay sgn V₀ x₀ G z x‖ ≤ C / (1 + ‖z‖) ^ 5 := by
        dsimp only [modalRay]; rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (norm_cexp_modalRay_le_one (by linarith) (hU_le x hx))).trans (hb z hz)
      rw [norm_mul]
      exact (mul_le_mul ((hP_le z).trans (mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ h1z (by decide : 1 ≤ 3)) (by positivity)))
        hray (norm_nonneg _) (by positivity)).trans_eq
        (by rw [show (1 + ‖z‖) ^ 5 = (1 + ‖z‖) ^ 3 * (1 + ‖z‖) ^ 2 by ring]; field_simp [hne])
    refine ⟨(1 + |V₀|) * C, hasHalfPlaneSchrodingerBounds_iff.mpr
      ⟨fun x hx ↦ hw_fun x hx ▸ (continuous_bromwichHalfPlane
          ((hdR x hx).mono_order (by decide : 0 ≤ 3)) hσ₀_lt).continuousOn,
        fun x hx t _ ↦ hw_fun x hx ▸ (hasDerivAt_bromwichHalfPlane
          ((hdR x hx).mono_order (by decide : 1 ≤ 3)) hσ₀_lt t).differentiableAt,
        fun x hx ↦ funext (hdt x hx) ▸ (continuous_bromwichHalfPlane
          (((hdR x hx).mono_order (by decide : 1 ≤ 3)).mul_id) hσ₀_lt).aestronglyMeasurable,
        fun x hx t _ ↦ (hcd_x t x hx).differentiableAt (by decide),
        fun x hx t _ ↦ (hcd_x t x hx).differentiableAt_deriv_two,
        fun x hx t _ ↦ by
          rw [hw_eq x hx t, show (fun z ↦ modalRay sgn V₀ x₀ G z x) =
            fun z ↦ (1 : ℂ) * modalRay sgn V₀ x₀ G z x by ext z; simp]
          exact hbd_mul x hx (fun _ ↦ 1) (by simpa using (hdR x hx).mono_order (by decide : 0 ≤ 3))
            (fun z ↦ by simp; nlinarith [norm_nonneg z, abs_nonneg V₀]) t,
        fun x hx t _ ↦ hdt x hx t ▸ hbd_mul x hx id
          (((hdR x hx).mono_order (by decide : 1 ≤ 3)).mul_id)
          (fun z ↦ by dsimp; nlinarith [norm_nonneg z, abs_nonneg V₀]) t,
        fun x hx t _ ↦ hdx x hx t ▸ hbd_mul x hx _ (hd_wx x hx)
          (fun z ↦ by
            rw [norm_mul, hsgn_norm, one_mul]; exact norm_schrodingerDispersionRoot_le z V₀)
          t,
        fun x hx t _ ↦ hdxx x hx t ▸ hbd_mul x hx _ (hd_pot x hx)
          (fun z ↦ (norm_add_le _ _).trans (by
            simp [Complex.norm_real]; nlinarith [norm_nonneg z, abs_nonneg V₀])) t⟩⟩

private noncomputable def halfLineC1Model (lam : ℂ) (u : ℝ) : ℂ :=
  if u ≤ 0 then Complex.exp (lam * (u : ℂ)) else 1 + lam * (u : ℂ)

private lemma hasDerivAt_halfLineC1Model (lam : ℂ) (u : ℝ) :
    HasDerivAt (halfLineC1Model lam)
      (if u ≤ 0 then lam * Complex.exp (lam * (u : ℂ)) else lam) u := by
  have hc : ∀ v : ℝ, HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 v :=
    fun v ↦ Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have he : ∀ v : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp (lam * (y : ℂ)))
      (lam * Complex.exp (lam * (v : ℂ))) v :=
    fun v ↦ (((hc v).const_mul lam).cexp).congr_deriv (by ring)
  have hl : ∀ v : ℝ, HasDerivAt (fun y : ℝ ↦ 1 + lam * (y : ℂ)) lam v :=
    fun v ↦ ((hasDerivAt_const v (1 : ℂ)).add ((hc v).const_mul lam)).congr_deriv (by ring)
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact (he u).congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hy).le h)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    refine (((he 0).hasDerivWithinAt.congr (fun y (hy : y ≤ 0) ↦ by
      dsimp only [halfLineC1Model]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h)
      (by simp [halfLineC1Model])).congr_deriv (by simp)).union
      ((hl 0).hasDerivWithinAt.congr (fun y (hy : 0 ≤ y) ↦ by
        dsimp only [halfLineC1Model]; split_ifs with h
        · rw [le_antisymm h hy]; simp
        · rfl) (by simp [halfLineC1Model]))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    exact (hl u).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Set.mem_Ioi.mp hy)))

private noncomputable def modalRayExt (sgn V₀ x₀ : ℝ) (G : ℂ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  halfLineC1Model (PDE.schrodingerDispersionRoot z V₀) (sgn * (x - x₀)) * G z

private noncomputable def modalRayExtDeriv (sgn V₀ x₀ : ℝ) (G : ℂ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  if sgn * (x - x₀) ≤ 0 then
    (sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * modalRay sgn V₀ x₀ G z x
  else (sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * G z

private lemma modalRayExt_apply (sgn V₀ x₀ : ℝ) (G : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    modalRayExt sgn V₀ x₀ G z x =
      if sgn * (x - x₀) ≤ 0 then modalRay sgn V₀ x₀ G z x
      else (1 + (sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * ((x - x₀ : ℝ) : ℂ)) * G z := by
  dsimp only [modalRayExt, halfLineC1Model, modalRay]
  split_ifs
  · congr 2; push_cast; ring
  · push_cast; ring

private lemma hasDerivAt_modalRayExt (sgn V₀ x₀ : ℝ) (G : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    HasDerivAt (modalRayExt sgn V₀ x₀ G z) (modalRayExtDeriv sgn V₀ x₀ G z x) x := by
  have haff : HasDerivAt (fun y : ℝ ↦ sgn * (y - x₀)) sgn x := by
    simpa using ((hasDerivAt_id x).sub_const x₀).const_mul sgn
  refine (((hasDerivAt_halfLineC1Model (PDE.schrodingerDispersionRoot z V₀)
    (sgn * (x - x₀))).scomp x haff).mul_const (G z)).congr_deriv ?_
  dsimp only [modalRayExtDeriv, modalRay, Complex.real_smul]
  split_ifs
  · push_cast; ring
  · ring

private lemma contDiff_one_modalRayExt (sgn V₀ x₀ : ℝ) (G : ℂ → ℂ) (z : ℂ) :
    ContDiff ℝ 1 (modalRayExt sgn V₀ x₀ G z) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_modalRayExt sgn V₀ x₀ G z x).differentiableAt, ?_⟩
  rw [show deriv (modalRayExt sgn V₀ x₀ G z) = modalRayExtDeriv sgn V₀ x₀ G z from
    funext fun x ↦ (hasDerivAt_modalRayExt sgn V₀ x₀ G z x).deriv]
  refine continuous_if_le (by fun_prop) continuous_const
    ((continuous_const.mul (contDiff_cexp_linear _ _ x₀ (n := 0)).continuous).continuousOn)
    continuous_const.continuousOn fun x hx ↦ ?_
  dsimp only [modalRay]
  rw [show (sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * ((x - x₀ : ℝ) : ℂ) =
    PDE.schrodingerDispersionRoot z V₀ * ((sgn * (x - x₀) : ℝ) : ℂ) by push_cast; ring, hx]
  simp

private lemma hasParamVerticalDecay_modalRayExt {σ₀ σ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ < σ)
    (sgn V₀ x₀ : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) {G : ℂ → ℂ} (hG : HasHalfPlaneDecay σ₀ 3 G) :
    HasParamVerticalDecay σ Set.univ 1 (modalRayExt sgn V₀ x₀ G) := by
  have hsgn_norm : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  have hz_mem : ∀ y : ℝ, ((σ : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | σ₀ < z.re} :=
    fun y ↦ by simp [hσ]
  have hz_pos : ∀ y : ℝ, 0 < (((σ : ℂ) + (y : ℂ) * Complex.I)).re := fun y ↦ by simp; linarith
  have hlam_c : Continuous (fun y : ℝ ↦
      PDE.schrodingerDispersionRoot ((σ : ℂ) + (y : ℂ) * Complex.I) V₀) :=
    (differentiableOn_schrodingerDispersionRoot V₀).continuousOn.comp_continuous
      (by fun_prop) hz_pos
  have hG_c : Continuous (fun y : ℝ ↦ G ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
    hG.differentiableOn.continuousOn.comp_continuous (by fun_prop) hz_mem
  obtain ⟨C, hC, hb⟩ := hG.bound hσ
  refine hasParamVerticalDecay_iff.mpr ⟨fun y ↦ (contDiff_one_modalRayExt sgn V₀ x₀ G _).contDiffOn,
    fun u _ ↦ ?_, fun u₀ _ ↦ ⟨Set.Ioo (u₀ - 1) (u₀ + 1),
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, Set.subset_univ _, fun j k hjk ↦ ?_⟩⟩
  · by_cases hu : sgn * (u - x₀) ≤ 0
    · have heq : (fun y : ℝ ↦ modalRayExt sgn V₀ x₀ G ((σ : ℂ) + (y : ℂ) * Complex.I) u) =
          fun y : ℝ ↦ Complex.exp
            (PDE.schrodingerDispersionRoot ((σ : ℂ) + (y : ℂ) * Complex.I) V₀ *
              ((sgn * (u - x₀) : ℝ) : ℂ)) * G ((σ : ℂ) + (y : ℂ) * Complex.I) :=
        funext fun y ↦ by
          dsimp only [modalRayExt, halfLineC1Model]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
      rw [heq]; exact ((hlam_c.mul continuous_const).cexp.mul hG_c).aestronglyMeasurable
    · have heq : (fun y : ℝ ↦ modalRayExt sgn V₀ x₀ G ((σ : ℂ) + (y : ℂ) * Complex.I) u) =
          fun y : ℝ ↦ (1 + PDE.schrodingerDispersionRoot ((σ : ℂ) + (y : ℂ) * Complex.I) V₀ *
            ((sgn * (u - x₀) : ℝ) : ℂ)) * G ((σ : ℂ) + (y : ℂ) * Complex.I) :=
        funext fun y ↦ by
          dsimp only [modalRayExt, halfLineC1Model]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
      rw [heq]
      exact ((continuous_const.add (hlam_c.mul continuous_const)).mul hG_c).aestronglyMeasurable
  · let R : ℝ := 1 + |u₀ - x₀|
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg (u₀ - x₀)]
    let K : ℝ := R * (2 + |V₀|)
    have hK_pos : 0 ≤ K := by dsimp [K]; positivity
    have hK1 : 1 ≤ K := by dsimp [K]; nlinarith [abs_nonneg V₀]
    have hK_lam : 1 + |V₀| ≤ K := by dsimp [K]; nlinarith [abs_nonneg V₀]
    have hK_lin : 1 + (1 + |V₀|) * R ≤ K := by dsimp [K]; nlinarith [abs_nonneg V₀]
    refine ⟨K * C, by positivity, fun y u hu ↦ ?_⟩
    let z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hz_re : z.re = σ := by simp [z]
    change ‖z ^ j * iteratedDeriv k (modalRayExt sgn V₀ x₀ G z) u‖ ≤ (K * C) / (1 + y ^ 2)
    have hu_abs : |u - x₀| ≤ R := by
      have hu0 : |u - u₀| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      calc |u - x₀| = |(u - u₀) + (u₀ - x₀)| := by ring_nf
        _ ≤ |u - u₀| + |u₀ - x₀| := abs_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
    have hj_le : ‖z ^ j‖ ≤ 1 + ‖z‖ := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : j ≤ 1) with rfl | rfl <;>
        simp [norm_nonneg]
    have hk_le : ‖iteratedDeriv k (modalRayExt sgn V₀ x₀ G z) u‖ ≤
        (K * (1 + ‖z‖)) * ‖G z‖ := by
      have hlam_le := norm_schrodingerDispersionRoot_le z V₀
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl
      · rw [iteratedDeriv_zero, modalRayExt_apply]; split_ifs with hle
        · dsimp only [modalRay]; rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (norm_cexp_modalRay_le_one (hz_pos y) hle)).trans
            (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [norm_nonneg z]))
        · rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
          rw [norm_one, norm_mul, norm_mul, hsgn_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hm : ‖PDE.schrodingerDispersionRoot z V₀‖ * |u - x₀| ≤
              ((1 + |V₀|) * R) * (1 + ‖z‖) := by
            simpa only [mul_right_comm] using
              mul_le_mul hlam_le hu_abs (abs_nonneg _) (by positivity)
          nlinarith [norm_nonneg z]
      · rw [iteratedDeriv_one, (hasDerivAt_modalRayExt sgn V₀ x₀ G z u).deriv]
        dsimp only [modalRayExtDeriv]; split_ifs with hle
        · dsimp only [modalRay]; rw [norm_mul, norm_mul, norm_mul, hsgn_norm, one_mul]
          exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
            (norm_cexp_modalRay_le_one (hz_pos y) hle)) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (hlam_le.trans (by nlinarith [norm_nonneg z]))
              (norm_nonneg _))
        · rw [norm_mul, norm_mul, hsgn_norm, one_mul]
          exact mul_le_mul_of_nonneg_right (hlam_le.trans (by nlinarith [norm_nonneg z]))
            (norm_nonneg _)
    have hne : 1 + ‖z‖ ≠ 0 := by positivity
    rw [norm_mul]
    calc ‖z ^ j‖ * ‖iteratedDeriv k (modalRayExt sgn V₀ x₀ G z) u‖
        ≤ (1 + ‖z‖) * ((K * (1 + ‖z‖)) * (C / (1 + ‖z‖) ^ 5)) :=
          mul_le_mul hj_le (hk_le.trans (mul_le_mul_of_nonneg_left (hb z hz_re.ge)
            (by positivity))) (norm_nonneg _) (by positivity)
      _ = (K * C) / (1 + ‖z‖) ^ 3 := by
          rw [show (1 + ‖z‖) ^ 5 = (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 3 by ring]; field_simp [hne]
      _ ≤ (K * C) / (1 + ‖z‖) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by decide : 2 ≤ 3))
      _ ≤ (K * C) / (1 + y ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by simpa [z] using one_add_im_sq_le_sq z)

private lemma bromwich_modalRayExt_interface {σ₀ σ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ < σ)
    (sgn V₀ x₀ : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) {G : ℂ → ℂ} (hG : HasHalfPlaneDecay σ₀ 3 G)
    (t : ℝ) (g : ℝ → ℂ)
    (hg : g =ᶠ[𝓝 x₀] fun u ↦ bromwichHalfPlane σ (fun z ↦ modalRayExt sgn V₀ x₀ G z u) t) :
    deriv g x₀ =
      bromwichHalfPlane σ (fun z ↦ (sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * G z) t ∧
      ContinuousAt (deriv g) x₀ := by
  have hp := hasParamVerticalDecay_modalRayExt hσ₀ hσ sgn V₀ x₀ hsgn hG
  have hcd2 := contDiffOn_bromwichHalfPlane_param isOpen_univ hp
  rw [Set.univ_prod_univ, contDiffOn_univ] at hcd2
  have hcd : ContDiff ℝ 1 (fun u ↦ bromwichHalfPlane σ (fun z ↦ modalRayExt sgn V₀ x₀ G z u) t) :=
    hcd2.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨hg.deriv_eq.trans ?_, (hcd.continuous_deriv le_rfl).continuousAt.congr hg.symm.deriv⟩
  rw [← iteratedDeriv_one, iteratedDeriv_bromwichHalfPlane_param isOpen_univ hp le_rfl (mem_univ _)]
  congr 1; ext z
  rw [iteratedDeriv_one, (hasDerivAt_modalRayExt sgn V₀ x₀ G z x₀).deriv]
  simp [modalRayExtDeriv, modalRay]

private lemma tendsto_bromwich_modalRay_farField {σ₀ σ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ < σ)
    (sgn V₀ x₀ t : ℝ) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl_le : ∀ᶠ x in l, sgn * (x - x₀) ≤ 0) (hl_bot : Tendsto (fun x ↦ sgn * (x - x₀)) l atBot)
    {G : ℂ → ℂ} (hG : HasHalfPlaneDecay σ₀ 3 G) {w : ℝ → ℝ → ℂ}
    (hw_ev : ∀ᶠ x in l, w x t = bromwichHalfPlane σ (fun z ↦ modalRay sgn V₀ x₀ G z x) t) :
    Tendsto (fun x ↦ w x t) l (𝓝 0) := by
  obtain ⟨C, hC, hb0⟩ := (hG.mono_order (by decide : 0 ≤ 3)).bound hσ
  have hb : ∀ z : ℂ, σ ≤ z.re → ‖G z‖ ≤ C / (1 + ‖z‖) ^ 2 := hb0
  have hz_mem : ∀ y : ℝ, ((σ : ℂ) + (y : ℂ) * Complex.I) ∈ {z : ℂ | σ₀ < z.re} :=
    fun y ↦ by simp [hσ]
  have hz_pos : ∀ y : ℝ, 0 < (((σ : ℂ) + (y : ℂ) * Complex.I)).re := fun y ↦ by simp; linarith
  rw [tendsto_congr' (by filter_upwards [hw_ev] with x hx; rw [hx, bromwichHalfPlane_def,
    verticalLineIntegral_def])]
  have hint : Tendsto (fun x : ℝ ↦ ∫ y : ℝ,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
        modalRay sgn V₀ x₀ G ((σ : ℂ) + (y : ℂ) * Complex.I) x) l (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ (Real.exp (σ * t) * C) * (1 + y ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul _) ?_
    · filter_upwards [hl_le] with x hx
      exact ((by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ))).mul
        ((hasHalfPlaneDecay_modalRay hσ₀ sgn V₀ x₀ x hx
          hG).differentiableOn.continuousOn.comp_continuous
          (by fun_prop) hz_mem)).aestronglyMeasurable
    · filter_upwards [hl_le] with x hx
      refine Eventually.of_forall fun y ↦ ?_
      let z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hy_pos : 0 < 1 + y ^ 2 := by positivity
      have hz_sq : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ 2 := by simpa [z] using one_add_im_sq_le_sq z
      dsimp only [modalRay]
      rw [norm_mul, Complex.norm_exp, show (z * (t : ℂ)).re = σ * t by simp [z], norm_mul]
      refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _)
        (norm_cexp_modalRay_le_one (V₀ := V₀) (hz_pos y) hx)).trans ((hb z (by simp [z])).trans
        ((div_le_div_of_nonneg_left hC hy_pos hz_sq).trans_eq (div_eq_mul_inv _ _))))
        (Real.exp_pos (σ * t)).le).trans_eq ?_
      ring
    · refine Eventually.of_forall fun y ↦ tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      let z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hexp_lim := Real.tendsto_exp_atBot.comp (hl_bot.const_mul_atBot
        (PDE.re_schrodingerDispersionRoot_pos (hz_pos y) V₀))
      have hnorm : (fun x : ℝ ↦ ‖Complex.exp (z * (t : ℂ)) * modalRay sgn V₀ x₀ G z x‖) =
          fun x : ℝ ↦ (Real.exp (σ * t) * ‖G z‖) *
            Real.exp ((PDE.schrodingerDispersionRoot z V₀).re * (sgn * (x - x₀))) := by
        ext x; dsimp only [modalRay]
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
          show (z * (t : ℂ)).re = σ * t by simp [z],
          show ((sgn : ℂ) * PDE.schrodingerDispersionRoot z V₀ * ((x - x₀ : ℝ) : ℂ)).re =
            (PDE.schrodingerDispersionRoot z V₀).re * (sgn * (x - x₀)) by simp; ring]
        ring
      rw [hnorm]; simpa using hexp_lim.const_mul (Real.exp (σ * t) * ‖G z‖)
  simpa using hint.const_mul (1 / (2 * (Real.pi : ℂ)))

private lemma exteriorModalLaplace_eq_modalRayExt_right {x_l x_r : ℝ} (V_l V_r : ℝ)
    (vHat : ℝ → ℂ → ℂ) (z : ℂ) {u : ℝ} (hu : (x_l + x_r) / 2 < u) :
    exteriorModalLaplace x_l x_r V_l V_r vHat z u = modalRayExt (-1) V_r x_r (vHat x_r) z u := by
  by_cases hxr : x_r ≤ u
  · rw [exteriorModalLaplace_of_le_right _ _ _ _ _ _ hxr, ← modalRay_neg_one, modalRayExt_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : (-1) * (u - x_r) ≤ 0) h]
  · rw [exteriorModalLaplace_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxr, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
      modalRayExt_apply, ite_eq_right_iff.mpr fun h ↦ by linarith]
    push_cast; ring

private lemma exteriorModalLaplace_eq_modalRayExt_left {x_l x_r : ℝ} (hxlr : x_l < x_r)
    (V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ) (z : ℂ) {u : ℝ} (hu : u < (x_l + x_r) / 2) :
    exteriorModalLaplace x_l x_r V_l V_r vHat z u = modalRayExt 1 V_l x_l (vHat x_l) z u := by
  by_cases hxl : u ≤ x_l
  · rw [exteriorModalLaplace_of_le_left hxlr _ _ _ _ hxl, ← modalRay_one, modalRayExt_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 1 * (u - x_l) ≤ 0) h]
  · rw [exteriorModalLaplace_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith,
      ite_eq_right_iff.mpr fun h ↦ absurd h hxl, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
      modalRayExt_apply, ite_eq_right_iff.mpr fun h ↦ by linarith]
    push_cast; ring

private lemma exteriorBromwichField_interface_left {x_l x_r V_l V_r σ₀ σ : ℝ}
    (hxlr : x_l < x_r) (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ < σ) {v : ℝ → ℝ → ℂ}
    (hdl : HasHalfPlaneDecay σ₀ 3 (fun s ↦ PaleyWiener.oneSidedLaplace (v x_l) s)) (t : ℝ) :
    deriv (fun u ↦ exteriorBromwichField x_l x_r V_l V_r σ v u t) x_l =
      bromwichHalfPlane σ (tbcBoundarySymbol x_l x_r V_l V_r
        (fun y z ↦ PaleyWiener.oneSidedLaplace (v y) z) x_l) t ∧
      ContinuousAt (fun u ↦ deriv (fun z ↦ exteriorBromwichField x_l x_r V_l V_r σ v z t) u)
        x_l := by
  obtain ⟨hd, hc⟩ := bromwich_modalRayExt_interface hσ₀ hσ 1 V_l x_l (Or.inl rfl) hdl t
    (fun u ↦ exteriorBromwichField x_l x_r V_l V_r σ v u t)
    (eventually_of_mem (isOpen_Iio.mem_nhds (by linarith : x_l < (x_l + x_r) / 2)) fun u hu ↦ by
      dsimp only; rw [exteriorBromwichField_apply]; congr 1; ext z
      exact exteriorModalLaplace_eq_modalRayExt_left hxlr _ _ _ _ (Set.mem_Iio.mp hu))
  exact ⟨hd.trans (by congr 1; ext z; simp [tbcBoundarySymbol_left hxlr.ne]), hc⟩

private lemma exteriorBromwichField_interface_right {x_l x_r V_l V_r σ₀ σ : ℝ}
    (hxlr : x_l < x_r) (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ < σ) {v : ℝ → ℝ → ℂ}
    (hdr : HasHalfPlaneDecay σ₀ 3 (fun s ↦ PaleyWiener.oneSidedLaplace (v x_r) s)) (t : ℝ) :
    deriv (fun u ↦ exteriorBromwichField x_l x_r V_l V_r σ v u t) x_r =
      bromwichHalfPlane σ (tbcBoundarySymbol x_l x_r V_l V_r
        (fun y z ↦ PaleyWiener.oneSidedLaplace (v y) z) x_r) t ∧
      ContinuousAt (fun u ↦ deriv (fun z ↦ exteriorBromwichField x_l x_r V_l V_r σ v z t) u)
        x_r := by
  obtain ⟨hd, hc⟩ := bromwich_modalRayExt_interface hσ₀ hσ (-1) V_r x_r (Or.inr rfl) hdr t
    (fun u ↦ exteriorBromwichField x_l x_r V_l V_r σ v u t)
    (eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith : (x_l + x_r) / 2 < x_r)) fun u hu ↦ by
      dsimp only; rw [exteriorBromwichField_apply]; congr 1; ext z
      exact exteriorModalLaplace_eq_modalRayExt_right _ _ _ _ (Set.mem_Ioi.mp hu))
  exact ⟨hd.trans (by congr 1; ext z; simp [tbcBoundarySymbol_right]), hc⟩

/-- Converse TBC modal synthesis: if $v$ solves `IsReducedInteriorTBC` on $(x_l, x_r)$ with
constant exterior potentials $V_l, V_r$ and boundary Laplace traces obeying
`HasHalfPlaneDecay σ₀ 3` ($\sigma > \sigma_0 \ge 0$), then pairing $v$ with
`exteriorBromwichField x_l x_r V_l V_r σ v` yields `IsCoupledSchrodingerPair`. -/
theorem reducedInteriorTBC_implies_coupledSchrodinger {x_l x_r V_l V_r σ₀ σ : ℝ}
    (hxlr : x_l < x_r) (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ < σ)
    {V : ℝ → ℝ → ℝ} {ψ_ini : ℝ → ℂ} {v : ℝ → ℝ → ℂ}
    (hv : IsReducedInteriorTBC x_l x_r V_l V_r σ V ψ_ini v)
    (hV_l : ∀ x ∈ leftExteriorDomain x_l, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_l)
    (hV_r : ∀ x ∈ rightExteriorDomain x_r, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_r)
    (hv_cont : ∀ xb ∈ ({x_l, x_r} : Set ℝ), ContinuousOn (v xb) (Set.Ioi 0))
    (hv_int : ∀ xb ∈ ({x_l, x_r} : Set ℝ),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * (t : ℂ)) * v xb t) (Set.Ioi 0))
    (hdecay : ∀ xb ∈ ({x_l, x_r} : Set ℝ),
      HasHalfPlaneDecay σ₀ 3 (fun s ↦ PaleyWiener.oneSidedLaplace (v xb) s)) :
    IsCoupledSchrodingerPair x_l x_r V ψ_ini v (exteriorBromwichField x_l x_r V_l V_r σ v) := by
  have hv_iff := isReducedInteriorTBC_iff.mp hv
  have hdl := hdecay x_l (Or.inl rfl)
  have hdr := hdecay x_r (Or.inr rfl)
  have hpde_l := (modalRay_bromwich_pde_and_bounds σ₀ ((σ₀ + σ) / 2) σ hσ₀
    (by linarith) (by linarith) 1 V_l x_l (Or.inl rfl) (Set.Iio x_l) isOpen_Iio
    (fun x hx ↦ by linarith [Set.mem_Iio.mp hx]) hdl
    (w := exteriorBromwichField x_l x_r V_l V_r σ v) fun x hx t ↦ by
      simp [exteriorBromwichField_apply,
        exteriorModalLaplace_of_le_left hxlr _ _ _ _ (Set.mem_Iio.mp hx).le, modalRay_one]).1
  have hpde_r := (modalRay_bromwich_pde_and_bounds σ₀ ((σ₀ + σ) / 2) σ hσ₀
    (by linarith) (by linarith) (-1) V_r x_r (Or.inr rfl) (Set.Ioi x_r) isOpen_Ioi
    (fun x hx ↦ by linarith [Set.mem_Ioi.mp hx]) hdr
    (w := exteriorBromwichField x_l x_r V_l V_r σ v) fun x hx t ↦ by
      rw [exteriorBromwichField_apply]; congr 1; ext z
      rw [exteriorModalLaplace_of_le_right _ _ _ _ _ _ (Set.mem_Ioi.mp hx).le, modalRay_neg_one]).1
  refine isCoupledSchrodingerPair_iff.mpr ⟨hv_iff.1, ?_, ?_, ⟨hv_iff.2.2, ?_⟩, ?_⟩
  · intro x hx t ht
    rcases mem_exteriorDomain.mp hx with hxl | hxr
    · rw [hV_l x (mem_leftExteriorDomain.mpr hxl) t ht]; exact hpde_l x hxl t
    · rw [hV_r x (mem_rightExteriorDomain.mpr hxr) t ht]; exact hpde_r x hxr t
  · intro xb hxb t ht
    have htrace : exteriorBromwichField x_l x_r V_l V_r σ v xb =
        bromwichHalfPlane σ (fun s ↦ PaleyWiener.oneSidedLaplace (v xb) s) := by
      ext τ; rcases hxb with rfl | rfl
      · simp [exteriorBromwichField_apply, exteriorModalLaplace_left_trace hxlr]
      · simp [exteriorBromwichField_apply]
    have hd0 := (hdecay xb hxb).mono_order (by decide : 0 ≤ 3)
    refine ⟨htrace ▸ eqOn_Ioi_of_oneSidedLaplace_eq (hv_cont xb hxb)
      (continuous_bromwichHalfPlane hd0 hσ).continuousOn (hv_int xb hxb)
      ((integrableOn_cexp_neg_mul_bromwichHalfPlane hd0 hσ (by simp [hσ])).mono_set
        Set.Ioi_subset_Ici_self)
      (fun s hs ↦ (oneSidedLaplace_bromwichHalfPlane_eq hd0 hσ (by simp; linarith)).symm) ht, ?_⟩
    rw [hv_iff.2.1 xb hxb t ht]
    rcases hxb with rfl | rfl
    · exact (exteriorBromwichField_interface_left hxlr hσ₀ hσ hdl t).1.symm
    · exact (exteriorBromwichField_interface_right hxlr hσ₀ hσ hdr t).1.symm
  · intro x hx
    rcases mem_exteriorDomain.mp hx with hxl | hxr
    · simp only [exteriorBromwichField_apply,
        exteriorModalLaplace_of_le_left hxlr _ _ _ _ hxl.le, ← modalRay_one]
      exact bromwichHalfPlane_eq_zero_of_nonpos
        ((hasHalfPlaneDecay_modalRay hσ₀ 1 V_l x_l x (by linarith) hdl).mono_order
          (by decide : 0 ≤ 3)) hσ le_rfl
    · simp only [exteriorBromwichField_apply,
        exteriorModalLaplace_of_le_right _ _ _ _ _ _ hxr.le, ← modalRay_neg_one]
      exact bromwichHalfPlane_eq_zero_of_nonpos
        ((hasHalfPlaneDecay_modalRay hσ₀ (-1) V_r x_r x (by linarith) hdr).mono_order
          (by decide : 0 ≤ 3)) hσ le_rfl
  · intro t _
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    refine ⟨tendsto_bromwich_modalRay_farField hσ₀ hσ 1 V_l x_l t
      (by filter_upwards [Iic_mem_atBot x_l] with x hx; linarith [Set.mem_Iic.mp hx])
      ((tendsto_id.atBot_add (tendsto_const_nhds (x := -x_l))).congr fun x ↦ by dsimp; ring) hdl
      (by filter_upwards [Iic_mem_atBot x_l] with x hx
          simp [exteriorBromwichField_apply, exteriorModalLaplace_of_le_left hxlr _ _ _ _ hx,
            modalRay_one]),
      tendsto_bromwich_modalRay_farField hσ₀ hσ (-1) V_r x_r t
        (by filter_upwards [Ici_mem_atTop x_r] with x hx; linarith [Set.mem_Ici.mp hx])
        ((tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add
          (tendsto_const_nhds (x := -x_r)))).congr fun x ↦ by dsimp; ring) hdr
        (by filter_upwards [Ici_mem_atTop x_r] with x hx
            rw [exteriorBromwichField_apply]; congr 1; ext z
            rw [exteriorModalLaplace_of_le_right _ _ _ _ _ _ hx, modalRay_neg_one])⟩

/-- Bidirectional equivalence between existence of a regular outgoing coupled Schrödinger exterior
field $w$ (`IsCoupledSchrodingerPair` with `HasHalfPlaneSchrodingerBounds` and $L^2$ exterior
Laplace modes) and `IsReducedInteriorTBC`. -/
theorem coupledSchrodinger_iff_reducedInteriorTBC {x_l x_r V_l V_r σ₀ σ : ℝ}
    (hxlr : x_l < x_r) (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ < σ)
    {V : ℝ → ℝ → ℝ} {ψ_ini : ℝ → ℂ} {v : ℝ → ℝ → ℂ}
    (hV_l : ∀ x ∈ leftExteriorDomain x_l, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_l)
    (hV_r : ∀ x ∈ rightExteriorDomain x_r, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_r)
    (hv_cont : ∀ xb ∈ ({x_l, x_r} : Set ℝ), ContinuousOn (v xb) (Set.Ioi 0))
    (hv_int : ∀ xb ∈ ({x_l, x_r} : Set ℝ),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * (t : ℂ)) * v xb t) (Set.Ioi 0))
    (hvx_cont : ∀ xb ∈ ({x_l, x_r} : Set ℝ),
      ContinuousOn (fun t ↦ deriv (fun y ↦ v y t) xb) (Set.Ioi 0))
    (hvx_int : ∀ xb ∈ ({x_l, x_r} : Set ℝ),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * (t : ℂ)) * deriv (fun y ↦ v y t) xb)
        (Set.Ioi 0))
    (hdecay : ∀ xb ∈ ({x_l, x_r} : Set ℝ),
      HasHalfPlaneDecay σ₀ 3 (fun s ↦ PaleyWiener.oneSidedLaplace (v xb) s)) :
    (∃ (w : ℝ → ℝ → ℂ) (M σ₁ : ℝ),
      σ₀ ≤ σ₁ ∧ σ₁ < σ ∧ IsCoupledSchrodingerPair x_l x_r V ψ_ini v w ∧
      HasHalfPlaneSchrodingerBounds (leftExteriorDomain x_l) w M σ₁ ∧
      HasHalfPlaneSchrodingerBounds (rightExteriorDomain x_r) w M σ₁ ∧
      (∀ t ∈ Set.Ioi (0 : ℝ),
        ContinuousWithinAt (fun y ↦ deriv (fun z ↦ w z t) y) (Set.Iic x_l) x_l ∧
        ContinuousWithinAt (fun y ↦ deriv (fun z ↦ w z t) y) (Set.Ici x_r) x_r) ∧
      (∀ s : ℝ, σ ≤ s →
        ContinuousOn (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) (Set.Iic x_l) ∧
        ContDiffOn ℝ 2 (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) (Set.Iio x_l) ∧
        MemLp (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) 2
          (volume.restrict (Set.Iio x_l)) ∧
        ContinuousOn (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) (Set.Ici x_r) ∧
        ContDiffOn ℝ 2 (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) (Set.Ioi x_r) ∧
        MemLp (fun y ↦ PaleyWiener.oneSidedLaplace (w y) (s : ℂ)) 2
          (volume.restrict (Set.Ioi x_r)))) ↔
      IsReducedInteriorTBC x_l x_r V_l V_r σ V ψ_ini v := by
  constructor
  · rintro ⟨w, M, σ₁, hσ₀₁, hσ₁, hpair, hreg_l, hreg_r, hwx_c, hw_lap⟩
    exact coupledSchrodinger_implies_reducedInteriorTBC hxlr
      (max_lt (lt_of_le_of_lt hσ₀ hσ) hσ₁) hpair hV_l hV_r hreg_l hreg_r
      (fun t ht ↦ (hwx_c t ht).1) (fun t ht ↦ (hwx_c t ht).2)
      (fun s hs ↦ ⟨(hw_lap s hs).1, (hw_lap s hs).2.1, (hw_lap s hs).2.2.1⟩)
      (fun s hs ↦ ⟨(hw_lap s hs).2.2.2.1, (hw_lap s hs).2.2.2.2.1, (hw_lap s hs).2.2.2.2.2⟩)
      (fun xb hxb ↦ ((hasHalfPlaneDecay_tbcBoundarySymbol hxlr hσ₀ hdecay hxb).mono_order
        (by decide : 0 ≤ 2)).mono_abscissa hσ₀₁) hvx_cont hvx_int
  · intro hv
    have hdl := hdecay x_l (Or.inl rfl)
    have hdr := hdecay x_r (Or.inr rfl)
    let w := exteriorBromwichField x_l x_r V_l V_r σ v
    let σ₁ := (σ₀ + σ) / 2
    have hσ₁_gt : σ₀ < σ₁ := by dsimp [σ₁]; linarith
    have hσ₁_lt : σ₁ < σ := by dsimp [σ₁]; linarith
    obtain ⟨_, Ml, hbl⟩ := modalRay_bromwich_pde_and_bounds σ₀ σ₁ σ hσ₀ hσ₁_gt hσ₁_lt 1 V_l x_l
      (Or.inl rfl) (Set.Iio x_l) isOpen_Iio (fun x hx ↦ by linarith [Set.mem_Iio.mp hx]) hdl
      (w := w) fun x hx t ↦ by simp [w, exteriorBromwichField_apply,
        exteriorModalLaplace_of_le_left hxlr _ _ _ _ (Set.mem_Iio.mp hx).le, modalRay_one]
    obtain ⟨_, Mr, hbr⟩ := modalRay_bromwich_pde_and_bounds σ₀ σ₁ σ hσ₀ hσ₁_gt hσ₁_lt (-1) V_r x_r
      (Or.inr rfl) (Set.Ioi x_r) isOpen_Ioi (fun x hx ↦ by linarith [Set.mem_Ioi.mp hx]) hdr
      (w := w) fun x hx t ↦ by dsimp [w]; rw [exteriorBromwichField_apply]; congr 1; ext z; rw [
        exteriorModalLaplace_of_le_right _ _ _ _ _ _ (Set.mem_Ioi.mp hx).le, modalRay_neg_one]
    have hmono : ∀ {U : Set ℝ} {M₁ M₂ : ℝ}, M₁ ≤ M₂ →
        HasHalfPlaneSchrodingerBounds U w M₁ σ₁ → HasHalfPlaneSchrodingerBounds U w M₂ σ₁ := by
      intro U M₁ M₂ hM hb; rw [hasHalfPlaneSchrodingerBounds_iff] at hb ⊢
      obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4⟩ := hb
      exact ⟨a1, a2, a3, a4, a5,
        fun x hx t ht ↦ (b1 x hx t ht).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le),
        fun x hx t ht ↦ (b2 x hx t ht).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le),
        fun x hx t ht ↦ (b3 x hx t ht).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le),
        fun x hx t ht ↦ (b4 x hx t ht).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)⟩
    refine ⟨w, max Ml Mr, σ₁, hσ₁_gt.le, hσ₁_lt,
      reducedInteriorTBC_implies_coupledSchrodinger hxlr hσ₀ hσ hv hV_l hV_r hv_cont hv_int hdecay,
      leftExteriorDomain_def x_l ▸ hmono (le_max_left Ml Mr) hbl,
      rightExteriorDomain_def x_r ▸ hmono (le_max_right Ml Mr) hbr,
      fun t _ ↦ ⟨(exteriorBromwichField_interface_left hxlr hσ₀ hσ hdl t).2.continuousWithinAt,
        (exteriorBromwichField_interface_right hxlr hσ₀ hσ hdr t).2.continuousWithinAt⟩,
      fun s hs ↦ ?_⟩
    have hs_pos : 0 < (s : ℂ).re := by simp; linarith
    have hs_absc : σ₀ < (s : ℂ).re := by simp; linarith
    have hlap_l : ∀ y ∈ Set.Iic x_l, PaleyWiener.oneSidedLaplace (w y) (s : ℂ) =
        repairedLeftExteriorLaplace (PaleyWiener.oneSidedLaplace (v x_l) (s : ℂ)) V_l (s : ℂ)
          x_l y := fun y hy ↦ by
      rw [show w y = bromwichHalfPlane σ
        (fun z ↦ modalRay 1 V_l x_l (fun q ↦ PaleyWiener.oneSidedLaplace (v x_l) q) z y) by
          ext τ; simp [w, exteriorBromwichField_apply,
            exteriorModalLaplace_of_le_left hxlr _ _ _ _ hy, modalRay_one],
        oneSidedLaplace_bromwichHalfPlane_eq ((hasHalfPlaneDecay_modalRay hσ₀ 1 V_l x_l y
          (by linarith [Set.mem_Iic.mp hy]) hdl).mono_order (by decide : 0 ≤ 3)) hσ hs_absc,
        modalRay_one]
    have hlap_r : ∀ y ∈ Set.Ici x_r, PaleyWiener.oneSidedLaplace (w y) (s : ℂ) =
        repairedRightExteriorLaplace (PaleyWiener.oneSidedLaplace (v x_r) (s : ℂ)) V_r (s : ℂ)
          x_r y := fun y hy ↦ by
      rw [show w y = bromwichHalfPlane σ
        (fun z ↦ modalRay (-1) V_r x_r (fun q ↦ PaleyWiener.oneSidedLaplace (v x_r) q) z y) by
          ext τ; dsimp [w]; rw [exteriorBromwichField_apply]; congr 1; ext z; rw [
            exteriorModalLaplace_of_le_right _ _ _ _ _ _ hy, modalRay_neg_one],
        oneSidedLaplace_bromwichHalfPlane_eq ((hasHalfPlaneDecay_modalRay hσ₀ (-1) V_r x_r y
          (by linarith [Set.mem_Ici.mp hy]) hdr).mono_order (by decide : 0 ≤ 3)) hσ hs_absc,
        modalRay_neg_one]
    have hcd_l : ContDiff ℝ 2 (repairedLeftExteriorLaplace
        (PaleyWiener.oneSidedLaplace (v x_l) (s : ℂ)) V_l (s : ℂ) x_l) := by
      rw [funext (repairedLeftExteriorLaplace_apply _ _ _ _)]; exact contDiff_cexp_linear _ _ _
    have hcd_r : ContDiff ℝ 2 (repairedRightExteriorLaplace
        (PaleyWiener.oneSidedLaplace (v x_r) (s : ℂ)) V_r (s : ℂ) x_r) := by
      rw [funext (repairedRightExteriorLaplace_apply _ _ _ _)]; exact contDiff_cexp_linear _ _ _
    exact ⟨hcd_l.continuous.continuousOn.congr hlap_l,
      hcd_l.contDiffOn.congr (fun y hy ↦ hlap_l y (Set.Iio_subset_Iic_self hy)),
      (repairedLeftExteriorLaplace_memLp_and_deriv hs_pos V_l x_l _).1.ae_eq
        (ae_restrict_of_forall_mem measurableSet_Iio fun y hy ↦
          (hlap_l y (Set.Iio_subset_Iic_self hy)).symm),
      hcd_r.continuous.continuousOn.congr hlap_r,
      hcd_r.contDiffOn.congr (fun y hy ↦ hlap_r y (Set.Ioi_subset_Ici_self hy)),
      (repairedRightExteriorLaplace_memLp_and_deriv hs_pos V_r x_r _).1.ae_eq
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
          (hlap_r y (Set.Ioi_subset_Ici_self hy)).symm)⟩

/-! ### 4. Non-Degenerate Standing-Wave and Outgoing Radiation Witnesses -/

private noncomputable def interiorBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma interiorBump_eq_zero_of_half_le_abs {x : ℝ} (hx : 1 / 2 ≤ |x|) :
    interiorBump x = 0 :=
  interiorBump.zero_of_le_dist (by simpa [interiorBump, Real.dist_eq] using hx)

private lemma deriv_deriv_interiorBump_eq_zero_of_eq_zero {x : ℝ} (hx : interiorBump x = 0) :
    deriv (deriv (interiorBump : ℝ → ℝ)) x = 0 := by
  have habs : 1 / 2 ≤ |x| := by
    by_contra hlt
    exact (interiorBump.pos_of_mem_ball
      (by simpa [interiorBump, Metric.mem_ball, Real.dist_eq] using not_le.mp hlt)).ne' hx
  have hcont : Continuous (deriv (deriv (interiorBump : ℝ → ℝ))) :=
    ((interiorBump.contDiff (n := 2)).continuous_iteratedDeriv 2 le_rfl).congr fun y ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hop : IsOpen {u : ℝ | 1 / 2 < |u|} := isOpen_lt continuous_const continuous_abs
  have hvan : ∀ y : ℝ, 1 / 2 < |y| → deriv (deriv (interiorBump : ℝ → ℝ)) y = 0 := fun y hy ↦ by
    have hd1 : deriv (interiorBump : ℝ → ℝ) =ᶠ[𝓝 y] 0 :=
      eventually_of_mem (hop.mem_nhds hy) fun u hu ↦
        (Filter.EventuallyEq.deriv_eq (f₁ := (interiorBump : ℝ → ℝ)) (f := 0)
          (eventually_of_mem (hop.mem_nhds hu) fun z hz ↦
            interiorBump_eq_zero_of_half_le_abs (Set.mem_ofPred.mp hz).le)).trans
          (by simp)
    exact hd1.deriv_eq.trans (by simp)
  have ht_lim : Tendsto (fun ε : ℝ ↦ (1 + ε) * x) (𝓝[>] 0) (𝓝 x) := by
    have h0 : Continuous fun ε : ℝ ↦ (1 + ε) * x :=
      (continuous_const.add continuous_id).mul continuous_const
    simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hcont.continuousAt.tendsto.comp ht_lim)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hgt : 1 / 2 < |(1 + ε) * x| := by
    rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
  exact (hvan _ hgt).symm

/-- Non-degenerate standing-wave witness on $(x_l, x_r) = (-1, 1)$ satisfying all hypotheses of
`coupledSchrodinger_iff_reducedInteriorTBC`, `IsReducedInteriorTBC`, and
`IsCoupledSchrodingerPair` simultaneously with $\psi_{\mathrm{ini}}(0) = 1 \ne 0$ and
$v(0, 0) = 1 \ne 0$. -/
theorem exists_coupledSchrodinger_tbc_witness :
    ∃ (V : ℝ → ℝ → ℝ) (ψ_ini : ℝ → ℂ) (v : ℝ → ℝ → ℂ),
      ψ_ini 0 ≠ 0 ∧ v 0 0 ≠ 0 ∧
      (∀ x ∈ leftExteriorDomain (-1), ∀ t ∈ Set.Ioi (0 : ℝ), V x t = 0) ∧
      (∀ x ∈ rightExteriorDomain 1, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = 0) ∧
      (∀ xb ∈ ({(-1 : ℝ), 1} : Set ℝ), ContinuousOn (v xb) (Set.Ioi 0)) ∧
      (∀ xb ∈ ({(-1 : ℝ), 1} : Set ℝ),
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * v xb t) (Set.Ioi 0)) ∧
      (∀ xb ∈ ({(-1 : ℝ), 1} : Set ℝ),
        ContinuousOn (fun t ↦ deriv (fun y ↦ v y t) xb) (Set.Ioi 0)) ∧
      (∀ xb ∈ ({(-1 : ℝ), 1} : Set ℝ),
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * deriv (fun y ↦ v y t) xb)
          (Set.Ioi 0)) ∧
      (∀ xb ∈ ({(-1 : ℝ), 1} : Set ℝ),
        HasHalfPlaneDecay 0 3 (fun s ↦ PaleyWiener.oneSidedLaplace (v xb) s)) ∧
      IsReducedInteriorTBC (-1) 1 0 0 1 V ψ_ini v ∧
      IsCoupledSchrodingerPair (-1) 1 V ψ_ini v (exteriorBromwichField (-1) 1 0 0 1 v) := by
  classical
  let φ : ℝ → ℝ := interiorBump
  let V : ℝ → ℝ → ℝ := fun x _ ↦
    if x ∈ interiorDomain (-1) 1 then
      if φ x = 0 then 0 else 1 + deriv (deriv φ) x / φ x
    else 0
  let ψ_ini : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  let v : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-Complex.I * (t : ℂ)) * (φ x : ℂ)
  have hφ0 : φ 0 = 1 := interiorBump.one_of_mem_closedBall (by simp [interiorBump])
  have hvan_xb : ∀ xb ∈ ({(-1 : ℝ), 1} : Set ℝ),
      (∀ t : ℝ, v xb t = 0) ∧ (∀ t : ℝ, deriv (fun y ↦ v y t) xb = 0) := fun xb hxb ↦ by
    have hop : IsOpen {u : ℝ | 1 / 2 < |u|} := isOpen_lt continuous_const continuous_abs
    have hgt : 1 / 2 < |xb| := by rcases hxb with rfl | rfl <;> norm_num
    refine ⟨fun t ↦ by simp [v, φ, interiorBump_eq_zero_of_half_le_abs hgt.le], fun t ↦ ?_⟩
    exact (Filter.EventuallyEq.deriv_eq (f₁ := fun y ↦ v y t) (f := 0)
      (eventually_of_mem (hop.mem_nhds hgt) fun u hu ↦ by
        simp [v, φ, interiorBump_eq_zero_of_half_le_abs (Set.mem_ofPred.mp hu).le])).trans
      (by simp)
  have hv_lap0 : ∀ xb ∈ ({(-1 : ℝ), 1} : Set ℝ),
      (fun s ↦ PaleyWiener.oneSidedLaplace (v xb) s) = 0 := fun xb hxb ↦ by
    ext s; simp [PaleyWiener.oneSidedLaplace_def, (hvan_xb xb hxb).1]
  have hred : IsReducedInteriorTBC (-1) 1 0 0 1 V ψ_ini v := by
    refine isReducedInteriorTBC_iff.mpr ⟨fun x hx t _ ↦ ?_, fun xb hxb t _ ↦ ?_,
      fun x _ ↦ by simp [v, ψ_ini]⟩
    · have hdt : deriv (v x) t = -Complex.I * Complex.exp (-Complex.I * (t : ℂ)) * (φ x : ℂ) := by
        have h1 : HasDerivAt (fun u : ℝ ↦ -Complex.I * (u : ℂ)) (-Complex.I) t := by
          simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul (-Complex.I)
        simpa [v, mul_comm (Complex.exp _), mul_assoc] using (h1.cexp.mul_const (φ x : ℂ)).deriv
      have hdx1 : ∀ y : ℝ, deriv (fun z ↦ v z t) y =
          Complex.exp (-Complex.I * (t : ℂ)) * ((deriv φ y : ℝ) : ℂ) := fun y ↦ by
        have hb1 := ((interiorBump.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
        have hc1 : HasDerivAt (fun z : ℝ ↦ ((φ z : ℝ) : ℂ)) ((deriv φ y : ℝ) : ℂ) y := by
          simpa [Function.comp_def, φ] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hb1
        exact (hc1.const_mul (Complex.exp (-Complex.I * (t : ℂ)))).deriv
      have hdxx : deriv (fun y ↦ deriv (fun z ↦ v z t) y) x =
          Complex.exp (-Complex.I * (t : ℂ)) * ((deriv (deriv φ) x : ℝ) : ℂ) := by
        rw [funext hdx1]
        have hb2 := ((interiorBump.contDiff (n := 2)).contDiffAt (x := x)
          ).differentiableAt_deriv_two.hasDerivAt
        have hc2 : HasDerivAt (fun y : ℝ ↦ ((deriv φ y : ℝ) : ℂ))
            ((deriv (deriv φ) x : ℝ) : ℂ) x := by
          simpa [Function.comp_def, φ] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hb2
        exact (hc2.const_mul (Complex.exp (-Complex.I * (t : ℂ)))).deriv
      rw [hdt, hdxx]; dsimp only [V, v]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      by_cases hbx : φ x = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbx h,
          deriv_deriv_interiorBump_eq_zero_of_eq_zero hbx, hbx]; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbx]
        have hbx_c : (φ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbx
        push_cast; field_simp [hbx_c]; rw [Complex.I_sq]; ring
    · rw [(hvan_xb xb hxb).2 t, show tbcBoundarySymbol (-1) 1 0 0
        (fun y z ↦ PaleyWiener.oneSidedLaplace (v y) z) xb = fun _ ↦ 0 by
          ext s; rcases hxb with rfl | rfl
          · rw [tbcBoundarySymbol_left (by norm_num), congrFun (hv_lap0 (-1) (Or.inl rfl)) s]; simp
          · rw [tbcBoundarySymbol_right, congrFun (hv_lap0 1 (Or.inr rfl)) s]; simp,
        bromwichHalfPlane_zero]
  have hV_l : ∀ x ∈ leftExteriorDomain (-1), ∀ t ∈ Set.Ioi (0 : ℝ), V x t = 0 := fun x hx _ _ ↦
    ite_eq_right_iff.mpr fun h ↦
      absurd h (Set.disjoint_right.mp (disjoint_interiorDomain_leftExteriorDomain (-1) 1) hx)
  have hV_r : ∀ x ∈ rightExteriorDomain 1, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = 0 := fun x hx _ _ ↦
    ite_eq_right_iff.mpr fun h ↦
      absurd h (Set.disjoint_right.mp (disjoint_interiorDomain_rightExteriorDomain (-1) 1) hx)
  refine ⟨V, ψ_ini, v, by simp [ψ_ini, hφ0], by simp [v, hφ0], hV_l, hV_r,
    fun xb hxb ↦ continuousOn_const.congr fun t _ ↦ (hvan_xb xb hxb).1 t,
    fun xb hxb ↦ integrableOn_zero.congr_fun (fun t _ ↦ by simp [(hvan_xb xb hxb).1 t])
      measurableSet_Ioi,
    fun xb hxb ↦ continuousOn_const.congr fun t _ ↦ (hvan_xb xb hxb).2 t,
    fun xb hxb ↦ integrableOn_zero.congr_fun (fun t _ ↦ by simp [(hvan_xb xb hxb).2 t])
      measurableSet_Ioi,
    fun xb hxb ↦ hv_lap0 xb hxb ▸ hasHalfPlaneDecay_zero 0 3, hred,
    reducedInteriorTBC_implies_coupledSchrodinger (by norm_num) le_rfl zero_lt_one hred hV_l hV_r
      (fun xb hxb ↦ continuousOn_const.congr fun t _ ↦ (hvan_xb xb hxb).1 t)
      (fun xb hxb ↦ integrableOn_zero.congr_fun (fun t _ ↦ by simp [(hvan_xb xb hxb).1 t])
        measurableSet_Ioi)
      (fun xb hxb ↦ hv_lap0 xb hxb ▸ hasHalfPlaneDecay_zero 0 3)⟩

private lemma hasHalfPlaneDecay_inv_add_one_fifth :
    HasHalfPlaneDecay (-1) 3 (fun z : ℂ ↦ (z + 1)⁻¹ ^ 5) := by
  have heq : (fun z : ℂ ↦ (z + 1)⁻¹ ^ 5) =
      fun z ↦ (1 / (z + 1) ^ 2) * (1 / (z + 1) ^ 3) := by ext z; simp [pow_succ]; ring
  rw [heq]
  refine hasHalfPlaneDecay_iff.mpr
    ⟨hasHalfPlaneDecay_inv_add_one_sq.differentiableOn.mul
      hasHalfPlaneDecay_inv_add_one_cube.differentiableOn, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C₂, hC₂, hb₂⟩ := hasHalfPlaneDecay_inv_add_one_sq.bound hσ₁
  obtain ⟨C₃, hC₃, hb₃⟩ := hasHalfPlaneDecay_inv_add_one_cube.bound hσ₁
  refine ⟨C₂ * C₃, by positivity, fun z hz ↦ ?_⟩
  rw [norm_mul]
  exact (mul_le_mul (hb₂ z hz) (hb₃ z hz) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [div_mul_div_comm]; congr 1; ring)

/-- Outgoing Bromwich radiation non-vanishing: $s \mapsto (s + 1)^{-5}$ satisfies
`HasHalfPlaneDecay 0 3`, and its synthesized outgoing right exterior Bromwich mode at
$x = 2 > 1 = x_r$ is not identically zero on $(0, \infty)$. -/
theorem exteriorBromwich_radiation_ne_zero :
    HasHalfPlaneDecay 0 3 (fun s : ℂ ↦ (s + 1)⁻¹ ^ 5) ∧
      ¬ Set.EqOn
        (bromwichHalfPlane 1 (fun s : ℂ ↦ repairedRightExteriorLaplace ((s + 1)⁻¹ ^ 5) 0 s 1 2))
        0 (Set.Ioi 0) := by
  have hd0 : HasHalfPlaneDecay 0 3 (fun s : ℂ ↦ (s + 1)⁻¹ ^ 5) :=
    hasHalfPlaneDecay_inv_add_one_fifth.mono_abscissa (by norm_num)
  refine ⟨hd0, fun hzero ↦ ?_⟩
  have hFr : HasHalfPlaneDecay 0 0
      (fun s : ℂ ↦ repairedRightExteriorLaplace ((s + 1)⁻¹ ^ 5) 0 s 1 2) := by
    simpa only [modalRay_neg_one] using
      (hasHalfPlaneDecay_modalRay le_rfl (-1) 0 1 2 (by norm_num) hd0).mono_order
        (by decide : 0 ≤ 3)
  have hlap := oneSidedLaplace_bromwichHalfPlane_eq hFr zero_lt_one (z := 1) (by simp)
  have hlap0 : PaleyWiener.oneSidedLaplace
      (bromwichHalfPlane 1 (fun s : ℂ ↦ repairedRightExteriorLaplace ((s + 1)⁻¹ ^ 5) 0 s 1 2))
      1 = 0 := by
    rw [PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by rw [hzero ht, Pi.zero_apply, mul_zero]
  rw [hlap0, repairedRightExteriorLaplace_apply] at hlap
  exact mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 5 (inv_ne_zero (by norm_num))) hlap.symm

/-- Non-vanishing outgoing exterior synthesis via `exteriorBromwichField`: there exists an interior
field $v$ whose boundary Laplace trace obeys `HasHalfPlaneDecay 0 3` and whose synthesized
`exteriorBromwichField (-1) 1 0 0 1 v` is strictly non-zero at $(2, t)$ for some $t > 0$. -/
theorem exists_nonzero_exteriorBromwichField_radiation :
    ∃ v : ℝ → ℝ → ℂ,
      (∀ xb ∈ ({(-1 : ℝ), 1} : Set ℝ),
        HasHalfPlaneDecay 0 3 (fun s ↦ PaleyWiener.oneSidedLaplace (v xb) s)) ∧
      ∃ t ∈ Set.Ioi (0 : ℝ), exteriorBromwichField (-1) 1 0 0 1 v 2 t ≠ 0 := by
  let g : ℝ → ℂ := bromwichHalfPlane 1 (fun s : ℂ ↦ (s + 1)⁻¹ ^ 5)
  let v : ℝ → ℝ → ℂ := fun _ t ↦ g t
  have hlap_eq : ∀ z : ℂ, 0 < z.re →
      PaleyWiener.oneSidedLaplace g z = (z + 1)⁻¹ ^ 5 := fun z hz ↦
    oneSidedLaplace_bromwichHalfPlane_eq
      (hasHalfPlaneDecay_inv_add_one_fifth.mono_order (by decide : 0 ≤ 3))
      (by norm_num : (-1 : ℝ) < 1) (by linarith)
  have hd0 := exteriorBromwich_radiation_ne_zero.1
  have hd_g : HasHalfPlaneDecay 0 3 (fun s ↦ PaleyWiener.oneSidedLaplace g s) := by
    refine hasHalfPlaneDecay_iff.mpr
      ⟨hd0.differentiableOn.congr (fun z hz ↦ hlap_eq z hz), fun σ₁ hσ₁ ↦ ?_⟩
    obtain ⟨C, hC, hb⟩ := hd0.bound hσ₁
    exact ⟨C, hC, fun z hz ↦ by rw [hlap_eq z (by linarith)]; exact hb z hz⟩
  refine ⟨v, fun _ _ ↦ hd_g, ?_⟩
  by_contra h_all
  push Not at h_all
  refine exteriorBromwich_radiation_ne_zero.2 fun t ht ↦ ?_
  have h_eq : exteriorBromwichField (-1) 1 0 0 1 v 2 t =
      bromwichHalfPlane 1 (fun s : ℂ ↦ repairedRightExteriorLaplace ((s + 1)⁻¹ ^ 5) 0 s 1 2) t := by
    rw [exteriorBromwichField_apply]
    refine bromwichHalfPlane_congr t fun y ↦ ?_
    rw [exteriorModalLaplace_of_le_right _ _ _ _ _ _ (by norm_num : (1 : ℝ) ≤ 2)]
    dsimp only [v]; rw [hlap_eq _ (by simp)]
  exact h_eq.symm.trans (h_all t ht)

end Papers.arxiv_2403_14436
