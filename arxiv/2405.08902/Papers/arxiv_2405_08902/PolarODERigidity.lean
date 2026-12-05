module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v1, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08902.DirichletEnergyMinimization

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Polar ODE Reduction and One-Dimensional Radial Profile Rigidity

This helper module establishes the polar first-order ODE reduction and one-dimensional radial
profile uniqueness needed for the equality characterization in Section 4.3 (`\subsection{The
equality part}`) of David Kalaj, *Minimization of Dirichlet energy of $j$-degree mappings between
annuli* (`arXiv:2405.08902v1`):

* Boundary sphere modulus recovery (`norm_eq_on_spheres_of_continuousOn_of_w1p0`) and closure
  mapping (`mapsTo_closure_openAnnulus_of_ae_of_continuousOn`) for continuous maps in
  $\mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$.
* Pointwise almost-everywhere and continuous equality from saturating integral inequalities
  (`eqOn_of_integral_le_ae_of_continuousOn`).
* Polar ODE reduction (`exists_unit_const_and_radial_ode_of_polar_pde`): any $C^1$ solution on
  $\mathbb{A}(r_1, r_2)$ to the radial and angular optimality equations factors as
  $h(z) = c_0 G(|z|) (z / |z|)^j$ with $|c_0| = 1$ and $G'(t) = \sqrt{j^2 G(t)^2 + c_1} / t$.
* One-dimensional radial profile uniqueness (`eqOn_squeezing_profile_of_sqrt_ode`): any monotone
  continuous solution $G : [\rho, r_\circ] \to [1, R]$ to $G'(t) = \sqrt{j^2 G(t)^2 + c_1} / t$
  on $\{G > 1\}$ with $G(\rho) = 1$ and $G(r_\circ) = R$ coincides with
  `if 1 ≤ t then stationaryRadialProfile j r₀ R t else 1`.

## Main declarations

* `Papers.arxiv_2405_08902.norm_eq_on_spheres_of_continuousOn_of_w1p0`: inner and outer sphere
  modulus boundary values from $W^{1,2}_0$ radial trace.
* `Papers.arxiv_2405_08902.eqOn_of_integral_le_ae_of_continuousOn`: pointwise equality on an
  open set from saturating an integral bound.
* `Papers.arxiv_2405_08902.exists_unit_const_and_radial_ode_of_polar_pde`: factorization
  $h(z) = c_0 G(|z|) (z / |z|)^j$ and radial ODE from the polar optimality PDE.
* `Papers.arxiv_2405_08902.eqOn_squeezing_profile_of_sqrt_ode`: uniqueness of the one-dimensional
  radial profile $G$.

## Source correspondence

Corresponds to `arXiv:2405.08902v1` (`DegreeJEnergy.tex`), Section 4.3 (lines 455–460).

## Formalization Notes

None.
-/

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2405_08902

open Complex

/-! ### 1. Pointwise Equality, Boundary Sphere Values, and Polar ODE Reduction -/

section PointwiseAndPolarODE

public lemma integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {h : ℂ → ℂ} (hW12 : MemW12Planar (annulusOpens r₁ r₂) h) :
    IntegrableOn (fun z ↦ hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens r₁ r₂) h z))
      (openAnnulus r₁ r₂) volume := by
  have _ := lt_trans hr₁ hr
  obtain ⟨_, Dh, hDh, hDhLp⟩ := hW12
  have hweak_Lp : MemLp (weakFDerivPlanar (annulusOpens r₁ r₂) h) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    hDhLp.ae_eq (weakFDerivPlanar_ae_eq hDh).symm
  have h1 : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z 1) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ 1 : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  have hI : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z I) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  have h1_int : Integrable (fun z ↦ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z 1‖ ^ 2)
      (volume.restrict (openAnnulus r₁ r₂)) := by
    simpa using h1.integrable_norm_rpow (by norm_num) (by norm_num)
  have hI_int : Integrable (fun z ↦ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z I‖ ^ 2)
      (volume.restrict (openAnnulus r₁ r₂)) := by
    simpa using hI.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [IntegrableOn]
  exact h1_int.add hI_int

public lemma integrableOn_det_weakFDerivPlanar {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {h : ℂ → ℂ} (hW12 : MemW12Planar (annulusOpens r₁ r₂) h) :
    IntegrableOn (fun z ↦ (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det)
      (openAnnulus r₁ r₂) volume := by
  have _ := lt_trans hr₁ hr
  obtain ⟨_, Dh, hDh, hDhLp⟩ := hW12
  have hweak_Lp : MemLp (weakFDerivPlanar (annulusOpens r₁ r₂) h) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    hDhLp.ae_eq (weakFDerivPlanar_ae_eq hDh).symm
  have h1 : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z 1) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ 1 : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  have hI : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z I) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  rw [IntegrableOn]
  convert ((reCLM.comp_memLp' h1).integrable_mul (imCLM.comp_memLp' hI)).sub
    ((reCLM.comp_memLp' hI).integrable_mul (imCLM.comp_memLp' h1)) using 1
  ext z
  change LinearMap.det (weakFDerivPlanar (annulusOpens r₁ r₂) h z : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

public lemma mapsTo_closure_openAnnulus_of_ae_of_continuousOn {r₁ r₂ R₁ R₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) {h : ℂ → ℂ}
    (hcont : ContinuousOn h (closedAnnulus r₁ r₂))
    (hmaps : ∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂), h z ∈ closedAnnulus R₁ R₂) :
    MapsTo h (closedAnnulus r₁ r₂) (closedAnnulus R₁ R₂) := by
  have hclosed : IsClosed (closedAnnulus R₁ R₂) := (isCompact_closedAnnulus R₁ R₂).isClosed
  have hmaps_open : MapsTo h (openAnnulus r₁ r₂) (closedAnnulus R₁ R₂) := by
    intro z hz
    by_contra hnot
    have hopen_pre : IsOpen (openAnnulus r₁ r₂ ∩ h ⁻¹' (closedAnnulus R₁ R₂)ᶜ) := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hw_op, hw_not⟩
      have hw_at : ContinuousAt h w := hcont.continuousAt
        (Filter.mem_of_superset ((isOpen_openAnnulus r₁ r₂).mem_nhds hw_op)
          fun _ hu ↦ mem_closedAnnulus.mpr
            ⟨(mem_openAnnulus.mp hu).1.le, (mem_openAnnulus.mp hu).2.le⟩)
      exact Filter.inter_mem ((isOpen_openAnnulus r₁ r₂).mem_nhds hw_op)
        (hw_at (hclosed.isOpen_compl.mem_nhds hw_not))
    have hpos : 0 < volume (openAnnulus r₁ r₂ ∩ h ⁻¹' (closedAnnulus R₁ R₂)ᶜ) :=
      hopen_pre.measure_pos volume ⟨z, hz, hnot⟩
    have hzero : volume (openAnnulus r₁ r₂ ∩ h ⁻¹' (closedAnnulus R₁ R₂)ᶜ) = 0 := by
      have h1 := ae_iff.mp hmaps
      rw [Measure.restrict_apply' (isOpen_openAnnulus r₁ r₂).measurableSet, inter_comm] at h1
      exact h1
    exact hpos.ne' hzero
  have hcl : closure (openAnnulus r₁ r₂) = closedAnnulus r₁ r₂ :=
    closure_openAnnulus_eq_closedAnnulus hr₁ hr
  rw [← hcl] at hcont ⊢
  exact (hmaps_open.closure_of_continuousOn hcont).mono_right hclosed.closure_eq.subset

public lemma norm_eq_on_spheres_of_continuousOn_of_w1p0 {r₁ r₂ R₁ R₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {h : ℂ → ℂ}
    (hcont : ContinuousOn h (closedAnnulus r₁ r₂))
    {w : TauCeti.W1p volume (annulusOpens r₁ r₂) 2}
    (hw0 : w ∈ TauCeti.w1p0Submodule volume (annulusOpens r₁ r₂) 2)
    (hw_ae : TauCeti.W1p.value w =ᵐ[volume.restrict (openAnnulus r₁ r₂)]
      fun z ↦ ‖h z‖ - annularLinearProfile r₁ r₂ R₁ R₂ z) :
    (∀ z ∈ sphere (0 : ℂ) r₁, ‖h z‖ = R₁) ∧ (∀ z ∈ sphere (0 : ℂ) r₂, ‖h z‖ = R₂) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  let f : ℂ → ℝ := fun z ↦ |‖h z‖ - annularLinearProfile r₁ r₂ R₁ R₂ z|
  have hf_cont : ContinuousOn f (closedAnnulus r₁ r₂) := by
    have hlin_cont : Continuous (fun z ↦ annularLinearProfile r₁ r₂ R₁ R₂ z) := by
      simp only [annularLinearProfile_def]; fun_prop
    exact (hcont.norm.sub hlin_cont.continuousOn).abs
  have hae_strip : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
      ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))),
      (TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 =
        (f (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 := by
    filter_upwards [ae_strip_of_ae_openAnnulus' hr₁ hr hw_ae] with p hp
    rw [hp]; dsimp [f]; rw [sq_abs]
  have hpoint : ∀ (r_b R_b : ℝ) (hrb : r_b = r₁ ∨ r_b = r₂)
      (hlin_b : ∀ z ∈ sphere (0 : ℂ) r_b, annularLinearProfile r₁ r₂ R₁ R₂ z = R_b),
      ∀ z₀ ∈ sphere (0 : ℂ) r_b, ‖h z₀‖ = R_b := by
    intro r_b R_b hrb hlin_b z₀ hz₀
    have hr_b_pos : 0 < r_b := by rcases hrb with rfl | rfl <;> assumption
    have hz₀_cl : z₀ ∈ closedAnnulus r₁ r₂ := by
      rw [mem_closedAnnulus, mem_sphere_zero_iff_norm.mp hz₀]
      rcases hrb with rfl | rfl
      · exact ⟨le_rfl, hr.le⟩
      · exact ⟨hr.le, le_rfl⟩
    by_contra hne
    have hf0 : 0 < f z₀ := by
      dsimp [f]; rw [hlin_b z₀ hz₀]; exact abs_pos.mpr (sub_ne_zero.mpr hne)
    set ε := f z₀ / 2
    have hε : 0 < ε := half_pos hf0
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousOn_iff.mp hf_cont z₀ hz₀_cl ε hε
    let τ₀ : ℝ := if Complex.arg z₀ < 0 then Complex.arg z₀ + 2 * Real.pi else Complex.arg z₀
    have hτ₀_mem : τ₀ ∈ Icc 0 (2 * Real.pi) := by
      dsimp [τ₀]; split_ifs with hlt
      · exact ⟨by linarith [Complex.neg_pi_lt_arg z₀], by linarith⟩
      · push Not at hlt; exact ⟨hlt, by linarith [Complex.arg_le_pi z₀]⟩
    have hexp_z₀ : Complex.exp ((Real.log r_b : ℂ) + (τ₀ : ℂ) * I) = z₀ := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_b_pos,
        ← mem_sphere_zero_iff_norm.mp hz₀]
      have harg_eq : Complex.exp ((τ₀ : ℂ) * I) = Complex.exp ((Complex.arg z₀ : ℂ) * I) := by
        dsimp [τ₀]; split_ifs with hlt
        · rw [ofReal_add, add_mul, Complex.exp_add, ofReal_mul, ofReal_ofNat,
            Complex.exp_two_pi_mul_I, mul_one]
        · rfl
      rw [harg_eq, Complex.norm_mul_exp_arg_mul_I z₀]
    have hexp_cont : Continuous fun p : ℝ × ℝ ↦ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
      fun_prop
    obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.continuousAt_iff.mp
      (hexp_cont.continuousAt (x := (Real.log r_b, τ₀))) δ hδ
    let α := max 0 (τ₀ - δ₁ / 2)
    let β := min (2 * Real.pi) (τ₀ + δ₁ / 2)
    have hαβ : α < β := by
      dsimp [α, β]
      exact max_lt (lt_min (by positivity) (by linarith [hτ₀_mem.1]))
        (lt_min (by linarith [hτ₀_mem.2]) (by linarith))
    set L := β - α
    have hL : 0 < L := sub_pos.mpr hαβ
    have hsub_τ : Ioo α β ⊆ Ioo 0 (2 * Real.pi) := fun τ hτ ↦
      ⟨lt_of_le_of_lt (le_max_left _ _) hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hτ_dist : ∀ τ ∈ Ioo α β, |τ - τ₀| < δ₁ := fun τ hτ ↦ by
      rw [abs_lt]
      refine ⟨?_, ?_⟩
      · linarith [le_max_right (0 : ℝ) (τ₀ - δ₁ / 2), hτ.1]
      · linarith [min_le_right (2 * Real.pi) (τ₀ + δ₁ / 2), hτ.2]
    let η := min (min (δ₁ / 2) ((Real.log r₂ - Real.log r₁) / 2))
      ((L * ε ^ 2) / (‖TauCeti.W1p.gradient w‖ ^ 2 + 1))
    have hη_pos : 0 < η := by
      have hlog_lt : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ hr
      exact lt_min (lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hlog_lt)))
        (div_pos (mul_pos hL (sq_pos_of_pos hε)) (by positivity))
    have hη_log : η < Real.log r₂ - Real.log r₁ := by
      have hlog_lt : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ hr
      exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
        (half_lt_self (sub_pos.mpr hlog_lt))
    let Ix := if r_b = r₁ then Ioo (Real.log r₁) (Real.log r₁ + η)
      else Ioo (Real.log r₂ - η) (Real.log r₂)
    have hIx_sub : Ix ⊆ Ioo (Real.log r₁) (Real.log r₂) := by
      dsimp [Ix]; split_ifs with h1
      · exact fun x hx ↦ ⟨hx.1, by linarith [hx.2, hη_log]⟩
      · exact fun x hx ↦ ⟨by linarith [hx.1, hη_log], hx.2⟩
    have hIx_dist : ∀ x ∈ Ix, |x - Real.log r_b| < δ₁ := by
      intro x hx
      have hη_δ₁ : η < δ₁ :=
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₁)
      dsimp [Ix] at hx; split_ifs at hx with h1
      · subst h1; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
      · have h2 : r_b = r₂ := hrb.resolve_left h1
        subst h2; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hIx_vol : volume.real Ix = η := by
      dsimp [Ix]; split_ifs <;>
        simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hη_pos.le]
    let S_rect := Ix ×ˢ Ioo α β
    have hS_sub_strip : S_rect ⊆ Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi) :=
      prod_mono hIx_sub hsub_τ
    have hS_meas : MeasurableSet S_rect := by
      dsimp [S_rect, Ix]; split_ifs <;> exact measurableSet_Ioo.prod measurableSet_Ioo
    have hS_fin : volume S_rect ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      dsimp [S_rect, Ix]; split_ifs <;>
        exact ENNReal.mul_ne_top (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])
    have hS_vol : volume.real S_rect = η * L := by
      rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
        ← measureReal_def, hIx_vol, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le]
    have hlow : η * L * ε ^ 2 ≤
        ∫ p in S_rect, (TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 := by
      have hconst_int : IntegrableOn (fun _ : ℝ × ℝ ↦ ε ^ 2) S_rect volume :=
        integrableOn_const hS_fin
      have hw_int : IntegrableOn
          (fun p : ℝ × ℝ ↦ (TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2)
          S_rect volume := by
        have hmem := memLp_comp_exp_strip' hr₁ hr (Lp.memLp (TauCeti.W1p.value w))
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hmem
        have hint : Integrable
            (fun p : ℝ × ℝ ↦ ‖TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^
              ENNReal.toReal 2)
            (volume.restrict (Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi))) :=
          hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        exact IntegrableOn.congr_fun (IntegrableOn.mono_set hint hS_sub_strip)
          (fun p _ ↦ by simp [Real.norm_eq_abs, sq_abs]) hS_meas
      have hae_S : ∀ᵐ p ∂volume.restrict S_rect,
          ε ^ 2 ≤ (TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 := by
        have hae_sub : ∀ᵐ p ∂volume.restrict S_rect,
            (TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 =
              (f (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 :=
          ae_restrict_of_ae_restrict_of_subset hS_sub_strip
            (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at hae_strip)
        filter_upwards [hae_sub, ae_restrict_mem hS_meas] with p hp_eq hp_mem
        rw [hp_eq]
        have hp_strip := hS_sub_strip hp_mem
        have hexp_mem : Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I) ∈ closedAnnulus r₁ r₂ := by
          rw [mem_closedAnnulus, norm_exp_strip]
          exact ⟨(Real.exp_log hr₁).symm.trans_le (Real.exp_lt_exp.mpr hp_strip.1.1).le,
            (Real.exp_lt_exp.mpr hp_strip.1.2).le.trans_eq (Real.exp_log hr₂)⟩
        have hp_dist : dist p (Real.log r_b, τ₀) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hIx_dist p.1 hp_mem.1, hτ_dist p.2 hp_mem.2⟩
        have hexp_dist : dist (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) z₀ < δ := by
          rw [← hexp_z₀]; exact hδ₁_ball hp_dist
        have hf_close := hδ_ball _ hexp_mem hexp_dist
        rw [Real.dist_eq, abs_lt] at hf_close
        have hε_le : ε ≤ f (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
          dsimp [ε] at hf_close ⊢; linarith [hf_close.1]
        exact sq_le_sq.mpr
          (by rw [abs_of_pos hε, abs_of_pos (lt_of_lt_of_le hε hε_le)]; exact hε_le)
      calc η * L * ε ^ 2 = ∫ _ in S_rect, ε ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, hS_vol]
        _ ≤ ∫ p in S_rect, (TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 :=
            integral_mono_ae hconst_int hw_int hae_S
    have hdecay := w1p0_annulus_strip_sq_bound hr₁ hr hw0 hη_pos hη_log
    have hhi :
        (∫ p in S_rect, (TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) ≤
          (η ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
      have hmem := memLp_comp_exp_strip' hr₁ hr (Lp.memLp (TauCeti.W1p.value w))
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hmem
      have hint_norm : Integrable
          (fun p : ℝ × ℝ ↦
            ‖TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^
              ENNReal.toReal 2)
          (volume.restrict (Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi))) :=
        hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hint_all : IntegrableOn
          (fun p : ℝ × ℝ ↦ (TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2)
          (Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi)) volume :=
        IntegrableOn.congr_fun hint_norm
          (fun p _ ↦ by simp [Real.norm_eq_abs, sq_abs])
          (measurableSet_Ioo.prod measurableSet_Ioo)
      dsimp [S_rect, Ix] at *
      split_ifs with h1
      · have hsub1 : Ioo (Real.log r₁) (Real.log r₁ + η) ×ˢ Ioo α β ⊆
            Ioo (Real.log r₁) (Real.log r₁ + η) ×ˢ Ioo 0 (2 * Real.pi) :=
          prod_mono Subset.rfl hsub_τ
        have hsub2 : Ioo (Real.log r₁) (Real.log r₁ + η) ×ˢ Ioo 0 (2 * Real.pi) ⊆
            Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi) :=
          prod_mono (fun x hx ↦ ⟨hx.1, by linarith [hx.2, hη_log]⟩) Subset.rfl
        exact (setIntegral_mono_set (hint_all.mono_set hsub2)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hsub1.eventuallySubset).trans hdecay.1
      · have hsub1 : Ioo (Real.log r₂ - η) (Real.log r₂) ×ˢ Ioo α β ⊆
            Ioo (Real.log r₂ - η) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi) :=
          prod_mono Subset.rfl hsub_τ
        have hsub2 : Ioo (Real.log r₂ - η) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi) ⊆
            Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi) :=
          prod_mono (fun x hx ↦ ⟨by linarith [hx.1, hη_log], hx.2⟩) Subset.rfl
        exact (setIntegral_mono_set (hint_all.mono_set hsub2)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hsub1.eventuallySubset).trans hdecay.2
    have hη_grad : η * ‖TauCeti.W1p.gradient w‖ ^ 2 ≤ L * ε ^ 2 := by
      have h1 : η ≤ (L * ε ^ 2) / (‖TauCeti.W1p.gradient w‖ ^ 2 + 1) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity)).mp h1
      nlinarith [sq_nonneg ‖TauCeti.W1p.gradient w‖]
    have hη_sq : (η ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2 ≤ η * (L * ε ^ 2 / 2) := by
      have : (η ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2 =
          (η / 2) * (η * ‖TauCeti.W1p.gradient w‖ ^ 2) := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left hη_grad (half_pos hη_pos).le).trans_eq (by ring)
    have hstrict : η * (L * ε ^ 2 / 2) < η * L * ε ^ 2 := by
      have : η * L * ε ^ 2 - η * (L * ε ^ 2 / 2) = η * L * ε ^ 2 / 2 := by ring
      linarith [mul_pos (mul_pos hη_pos hL) (sq_pos_of_pos hε)]
    linarith
  exact ⟨hpoint r₁ R₁ (Or.inl rfl) fun z hz ↦ annularLinearProfile_eq_inner hz,
    hpoint r₂ R₂ (Or.inr rfl) fun z hz ↦ annularLinearProfile_eq_outer hr.ne hz⟩

public lemma eqOn_of_integral_le_ae_of_continuousOn {U : Set ℂ} (hU : IsOpen U)
    {f g : ℂ → ℝ} (hf_cont : ContinuousOn f U) (hg_cont : ContinuousOn g U)
    (hf_int : IntegrableOn f U volume) (hg_int : IntegrableOn g U volume)
    (hle_ae : f ≤ᵐ[volume.restrict U] g) (hint_le : ∫ z in U, g z ≤ ∫ z in U, f z) :
    EqOn f g U := by
  have hdiff_nonneg : 0 ≤ᵐ[volume.restrict U] fun z ↦ g z - f z := by
    filter_upwards [hle_ae] with z hz using sub_nonneg.mpr hz
  have hdiff_int_le : (∫ z in U, (g z - f z)) ≤ 0 := by
    rw [integral_sub hg_int hf_int]
    linarith
  have hdiff_int_eq : (∫ z in U, (g z - f z)) = 0 :=
    le_antisymm hdiff_int_le (integral_nonneg_of_ae hdiff_nonneg)
  have hae_zero : (fun z ↦ g z - f z) =ᵐ[volume.restrict U] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae hdiff_nonneg (hg_int.sub hf_int)).mp
      hdiff_int_eq
  have hae_eq : f =ᵐ[volume.restrict U] g := by
    filter_upwards [hae_zero] with z hz
    dsimp only [Pi.zero_apply] at hz
    linarith
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae_eq hU hf_cont hg_cont

public lemma eq_div_norm_pow_mul_zpow_of_angular_pde {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (j : ℕ) {h : ℂ → ℂ} (hcd : ContDiffOn ℝ 1 h (openAnnulus r₁ r₂))
    (hang : ∀ z ∈ openAnnulus r₁ r₂,
      fderiv ℝ h z (I * (z / (‖z‖ : ℂ))) = ((j : ℝ) / ‖z‖ : ℝ) • (I * h z)) :
    EqOn h (fun z ↦ (h (‖z‖ : ℂ) / ((‖z‖ : ℂ) ^ j)) * z ^ j) (openAnnulus r₁ r₂) := by
  let q : ℂ → ℂ := fun z ↦ h z * z ^ (-(j : ℤ))
  have hcircle : ∀ {t : ℝ}, t ∈ Ioo r₁ r₂ → ∀ τ : ℝ,
      q ((t : ℂ) * Complex.exp ((τ : ℂ) * I)) = q (t : ℂ) := by
    intro t ht τ
    have ht0 : 0 < t := lt_trans hr₁ ht.1
    let γ : ℝ → ℂ := fun s ↦ q ((t : ℂ) * Complex.exp ((s : ℂ) * I))
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ 0 s := by
      intro s
      let w : ℂ := (t : ℂ) * Complex.exp ((s : ℂ) * I)
      have hw_norm : ‖w‖ = t := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le, norm_exp_ofReal_mul_I, mul_one]
      have hw_mem : w ∈ openAnnulus r₁ r₂ := by rw [mem_openAnnulus, hw_norm]; exact ht
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact ht0.ne')
      have hw_curve : HasDerivAt (fun u : ℝ ↦ (t : ℂ) * Complex.exp ((u : ℂ) * I)) (I * w) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * I) (1 * I) s :=
          (Complex.ofRealCLM.hasDerivAt).mul_const I
        have h2 := (Complex.hasDerivAt_exp ((s : ℂ) * I)).comp s h1
        have h3 := h2.const_mul (t : ℂ)
        refine h3.congr_deriv ?_
        dsimp [w]; ring
      have hh_fderiv : HasFDerivAt h (fderiv ℝ h w) w :=
        (((hcd w hw_mem).differentiableWithinAt one_ne_zero).differentiableAt
          ((isOpen_openAnnulus r₁ r₂).mem_nhds hw_mem)).hasFDerivAt
      have hpow_deriv : HasDerivAt (fun z : ℂ ↦ z ^ (-(j : ℤ)))
          ((-(j : ℤ) : ℂ) * w ^ (-(j : ℤ) - 1)) w := by
        simpa using hasDerivAt_zpow (-(j : ℤ)) w (Or.inl hw_ne)
      have hprod := (hh_fderiv.comp_hasDerivAt s hw_curve).mul (hpow_deriv.comp s hw_curve)
      refine hprod.congr_deriv ?_
      have hIw_eq : I * w = t • (I * (w / (‖w‖ : ℂ))) := by
        rw [hw_norm, Complex.real_smul]
        have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
        field_simp [htc]
      have hang_w : fderiv ℝ h w (I * w) = (j : ℂ) * (I * h w) := by
        rw [hIw_eq, (fderiv ℝ h w).map_smul, hang w hw_mem, hw_norm, smul_smul,
          mul_div_cancel₀ _ ht0.ne', Complex.real_smul, ofReal_natCast]
      have hzpow_w : w ^ (-(j : ℤ) - 1) * (I * w) = I * w ^ (-(j : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hw_ne, zpow_neg_one]
        calc w ^ (-(j : ℤ)) * w⁻¹ * (I * w)
            = I * (w ^ (-(j : ℤ)) * (w⁻¹ * w)) := by ring
          _ = I * w ^ (-(j : ℤ)) := by rw [inv_mul_cancel₀ hw_ne, mul_one]
      rw [hang_w]
      calc (j : ℂ) * (I * h w) * w ^ (-(j : ℤ)) +
              h w * ((-(j : ℤ) : ℂ) * w ^ (-(j : ℤ) - 1) * (I * w))
          = (j : ℂ) * (I * h w) * w ^ (-(j : ℤ)) +
              h w * ((-(j : ℤ) : ℂ) * (w ^ (-(j : ℤ) - 1) * (I * w))) := by ring
        _ = (j : ℂ) * (I * h w) * w ^ (-(j : ℤ)) +
              h w * ((-(j : ℤ) : ℂ) * (I * w ^ (-(j : ℤ)))) := by rw [hzpow_w]
        _ = 0 := by push_cast; ring
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hγ_deriv s).differentiableAt) (fun s ↦ (hγ_deriv s).deriv) τ 0
    simpa [γ] using hconst
  intro z hz
  have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus hr₁.le hz
  have hpol : ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I)) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  have hq_eq : q z = q (‖z‖ : ℂ) := by
    calc q z = q ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I)) := by rw [hpol]
      _ = q (‖z‖ : ℂ) := hcircle (mem_openAnnulus.mp hz) (Complex.arg z)
  dsimp only [q] at hq_eq
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at hq_eq
  have hzj_ne : z ^ j ≠ 0 := pow_ne_zero j hz_ne
  calc h z = (h z * (z ^ j)⁻¹) * z ^ j := by rw [mul_assoc, inv_mul_cancel₀ hzj_ne, mul_one]
    _ = (h (‖z‖ : ℂ) * ((‖z‖ : ℂ) ^ j)⁻¹) * z ^ j := by rw [hq_eq]
    _ = (h (‖z‖ : ℂ) / ((‖z‖ : ℂ) ^ j)) * z ^ j := by rw [div_eq_mul_inv]

public lemma exists_unit_const_and_radial_ode_of_polar_pde {r₁ r₂ c₁ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {j : ℕ} (hj : 0 < j)
    {h : ℂ → ℂ} (hcont : ContinuousOn h (closedAnnulus r₁ r₂))
    (hcd : ContDiffOn ℝ 1 h (openAnnulus r₁ r₂))
    (hnorm_ge : ∀ z ∈ closedAnnulus r₁ r₂, 1 ≤ ‖h z‖)
    (hrad : ∀ z ∈ openAnnulus r₁ r₂,
      fderiv ℝ h z (z / (‖z‖ : ℂ)) =
        (√((j : ℝ) ^ 2 * ‖h z‖ ^ 2 + c₁) / (‖z‖ * ‖h z‖) : ℝ) • h z)
    (hang : ∀ z ∈ openAnnulus r₁ r₂,
      fderiv ℝ h z (I * (z / (‖z‖ : ℂ))) = ((j : ℝ) / ‖z‖ : ℝ) • (I * h z)) :
    ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧
      EqOn h (fun z ↦ c₀ * radialDegreeJMap j (fun t ↦ ‖h (t : ℂ)‖) z)
        (closedAnnulus r₁ r₂) ∧
      ∀ t ∈ Ioo r₁ r₂,
        HasDerivAt (fun s : ℝ ↦ ‖h (s : ℂ)‖)
          (√((j : ℝ) ^ 2 * ‖h (t : ℂ)‖ ^ 2 + c₁) / t) t := by
  have heq_open := eq_div_norm_pow_mul_zpow_of_angular_pde hr₁ j hcd hang
  have hrhs_cont : ContinuousOn (fun z : ℂ ↦ (h (‖z‖ : ℂ) / ((‖z‖ : ℂ) ^ j)) * z ^ j)
      (closedAnnulus r₁ r₂) := by
    refine ((hcont.comp (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun z hz ↦ ?_).div ((Complex.continuous_ofReal.comp continuous_norm).continuousOn.pow j)
      fun z hz ↦ ?_).mul (continuousOn_id.pow j)
    · dsimp only [Function.comp_apply]
      rw [mem_closedAnnulus, norm_real, Real.norm_of_nonneg (norm_nonneg z)]
      exact mem_closedAnnulus.mp hz
    · have hzn : r₁ ≤ ‖z‖ := (mem_closedAnnulus.mp hz).1
      exact pow_ne_zero j (ofReal_ne_zero.mpr (lt_of_lt_of_le hr₁ hzn).ne')
  have heq_closed : EqOn h (fun z : ℂ ↦ (h (‖z‖ : ℂ) / ((‖z‖ : ℂ) ^ j)) * z ^ j)
      (closedAnnulus r₁ r₂) := by
    have hcl : closure (openAnnulus r₁ r₂) = closedAnnulus r₁ r₂ :=
      closure_openAnnulus_eq_closedAnnulus hr₁.le hr
    rw [← hcl] at hcont hrhs_cont ⊢
    exact heq_open.of_subset_closure hcont hrhs_cont subset_closure Subset.rfl
  let q : ℝ → ℂ := fun t ↦ h (t : ℂ) / ((t : ℂ) ^ j)
  have hq_cont : ContinuousOn q (Icc r₁ r₂) := by
    refine (hcont.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_).div
      (Complex.continuous_ofReal.continuousOn.pow j)
      fun t ht ↦ pow_ne_zero j (ofReal_ne_zero.mpr (lt_of_lt_of_le hr₁ ht.1).ne')
    rw [mem_closedAnnulus, norm_real, Real.norm_of_nonneg (lt_of_lt_of_le hr₁ ht.1).le]
    exact ht
  have hq_ne : ∀ t ∈ Icc r₁ r₂, q t ≠ 0 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hr₁ ht.1
    have hmem : (t : ℂ) ∈ closedAnnulus r₁ r₂ := by
      rw [mem_closedAnnulus, norm_real, Real.norm_of_nonneg ht0.le]; exact ht
    have hh_ne : h (t : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hnorm_ge (t : ℂ) hmem])
    exact div_ne_zero hh_ne (pow_ne_zero j (ofReal_ne_zero.mpr ht0.ne'))
  let lam : ℝ → ℝ := fun t ↦
    √((j : ℝ) ^ 2 * ‖h (t : ℂ)‖ ^ 2 + c₁) / (t * ‖h (t : ℂ)‖) - (j : ℝ) / t
  have hq_deriv : ∀ t ∈ Ioo r₁ r₂, HasDerivAt q (((lam t : ℝ) : ℂ) * q t) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hr₁ ht.1
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hmem : (t : ℂ) ∈ openAnnulus r₁ r₂ := by
      rw [mem_openAnnulus, norm_real, Real.norm_of_nonneg ht0.le]; exact ht
    have hh_fd : HasFDerivAt h (fderiv ℝ h (t : ℂ)) (t : ℂ) :=
      (((hcd (t : ℂ) hmem).differentiableWithinAt one_ne_zero).differentiableAt
        ((isOpen_openAnnulus r₁ r₂).mem_nhds hmem)).hasFDerivAt
    have hh_line : HasDerivAt (fun s : ℝ ↦ h (s : ℂ)) (fderiv ℝ h (t : ℂ) 1) t :=
      hh_fd.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    have hunit : (t : ℂ) / (‖(t : ℂ)‖ : ℂ) = 1 := by
      rw [norm_real, Real.norm_of_nonneg ht0.le, div_self htc]
    have hnorm_t : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg ht0.le]
    have hh_dval : fderiv ℝ h (t : ℂ) 1 =
        (√((j : ℝ) ^ 2 * ‖h (t : ℂ)‖ ^ 2 + c₁) / (t * ‖h (t : ℂ)‖) : ℝ) • h (t : ℂ) := by
      have hr_t := hrad (t : ℂ) hmem
      rwa [hunit, hnorm_t] at hr_t
    have hpow_d : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) ^ j)) ((j : ℂ) * (t : ℂ) ^ (j - 1)) t :=
      ((hasDerivAt_pow j (t : ℂ)).comp t Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
    have hdiv_d := HasDerivAt.div hh_line hpow_d (pow_ne_zero j htc)
    refine hdiv_d.congr_deriv ?_
    rw [hh_dval]
    have hpow_split : (t : ℂ) ^ j = (t : ℂ) ^ (j - 1) * (t : ℂ) := by
      cases j with
      | zero => omega
      | succ n => simp [pow_succ]
    have hpow_m1 : (t : ℂ) ^ (j - 1) ≠ 0 := pow_ne_zero (j - 1) htc
    dsimp only [q, lam]
    rw [Complex.real_smul, ofReal_sub, ofReal_div, hpow_split]
    field_simp [htc, hpow_m1]
    push_cast
    field_simp [htc]
  have hnorm_q_deriv : ∀ t ∈ Ioo r₁ r₂, HasDerivAt (fun s ↦ ‖q s‖) (lam t * ‖q t‖) t := by
    intro t ht
    have hqd := hq_deriv t ht
    have hre_d : HasDerivAt (fun s ↦ (q s).re) ((((lam t : ℝ) : ℂ) * q t).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hqd
    have him_d : HasDerivAt (fun s ↦ (q s).im) ((((lam t : ℝ) : ℂ) * q t).im) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hqd
    have hsq_d : HasDerivAt (fun s ↦ ‖q s‖ ^ 2) (2 * lam t * ‖q t‖ ^ 2) t := by
      have heq : (fun s ↦ ‖q s‖ ^ 2) = fun s ↦ (q s).re ^ 2 + (q s).im ^ 2 := by
        ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [heq]
      refine ((hre_d.pow 2).add (him_d.pow 2)).congr_deriv ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Nat.cast_ofNat, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
        sub_zero, add_zero]
      ring
    have hq_pos : 0 < ‖q t‖ := norm_pos_iff.mpr (hq_ne t (Ioo_subset_Icc_self ht))
    have hsqrt_d := (hsq_d.sqrt (sq_pos_of_pos hq_pos).ne').congr_of_eventuallyEq
      (.of_forall fun s ↦ (Real.sqrt_sq (norm_nonneg (q s))).symm)
    refine hsqrt_d.congr_deriv ?_
    rw [Real.sqrt_sq hq_pos.le]
    field_simp [hq_pos.ne']
  let e : ℝ → ℂ := fun t ↦ q t / (‖q t‖ : ℂ)
  have he_cont : ContinuousOn e (Icc r₁ r₂) :=
    hq_cont.div (Complex.continuous_ofReal.continuousOn.comp hq_cont.norm (mapsTo_univ _ _))
      fun t ht ↦ ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hq_ne t ht))
  have he_deriv : ∀ t ∈ Ioo r₁ r₂, HasDerivAt e 0 t := by
    intro t ht
    have hqd := hq_deriv t ht
    have hnd : HasDerivAt (fun s : ℝ ↦ (‖q s‖ : ℂ)) ((lam t * ‖q t‖ : ℝ) : ℂ) t := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hnorm_q_deriv t ht)
    have hqn_ne : ((‖q t‖ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hq_ne t (Ioo_subset_Icc_self ht)))
    have hd := HasDerivAt.div hqd hnd hqn_ne
    refine hd.congr_deriv ?_
    rw [ofReal_mul]
    field_simp [hqn_ne]
    ring
  have he_open : EqOn e (fun _ ↦ e ((r₁ + r₂) / 2)) (Ioo r₁ r₂) := by
    intro t ht
    have hmid : (r₁ + r₂) / 2 ∈ Ioo r₁ r₂ := ⟨by linarith, by linarith⟩
    apply Complex.ext
    · obtain ⟨ξ, _, hξ⟩ := domain_mvt
        (fun s hs ↦
          (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
            (he_deriv s hs)).hasFDerivAt.hasFDerivWithinAt)
        (convex_Ioo r₁ r₂) hmid ht
      simpa [sub_eq_zero] using hξ
    · obtain ⟨ξ, _, hξ⟩ := domain_mvt
        (fun s hs ↦
          (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
            (he_deriv s hs)).hasFDerivAt.hasFDerivWithinAt)
        (convex_Ioo r₁ r₂) hmid ht
      simpa [sub_eq_zero] using hξ
  have he_closed : EqOn e (fun _ ↦ e ((r₁ + r₂) / 2)) (Icc r₁ r₂) := by
    rw [← closure_Ioo hr.ne] at he_cont ⊢
    exact he_open.of_subset_closure he_cont continuousOn_const subset_closure Subset.rfl
  have he_const : ∀ t ∈ Icc r₁ r₂, e t = e r₁ := fun t ht ↦
    (he_closed ht).trans (he_closed (left_mem_Icc.mpr hr.le)).symm
  refine ⟨e r₁, ?_, ?_, ?_⟩
  · have hq0 : q r₁ ≠ 0 := hq_ne r₁ (left_mem_Icc.mpr hr.le)
    dsimp [e]
    rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hq0)]
  · intro z hz
    have hzn_mem : ‖z‖ ∈ Icc r₁ r₂ := mem_closedAnnulus.mp hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr₁ hzn_mem.1).ne'
    have hqn_ne : ((‖q ‖z‖‖ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hq_ne ‖z‖ hzn_mem))
    have hq_eq : q ‖z‖ = e r₁ * (‖q ‖z‖‖ : ℂ) := by
      rw [← he_const ‖z‖ hzn_mem]
      dsimp [e]
      rw [div_mul_cancel₀ _ hqn_ne]
    have hnorm_G : ‖h (‖z‖ : ℂ)‖ = ‖q ‖z‖‖ * ‖z‖ ^ j := by
      have ht0 : 0 < ‖z‖ := lt_of_lt_of_le hr₁ hzn_mem.1
      dsimp [q]
      rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg ht0.le,
        div_mul_cancel₀ _ (pow_ne_zero j ht0.ne')]
    rw [heq_closed hz]
    dsimp only
    rw [radialDegreeJMap_of_ne_zero _ _ hz_ne]
    change q ‖z‖ * z ^ j = e r₁ * (((‖h (‖z‖ : ℂ)‖ : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) ^ j)
    rw [hq_eq, hnorm_G, ofReal_mul, ofReal_pow, div_pow, mul_assoc, mul_assoc]
    congr 1
    have hzn_pow_ne : ((‖z‖ : ℂ) ^ j) ≠ 0 :=
      pow_ne_zero j (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne))
    field_simp [hzn_pow_ne]
  · intro t ht
    have ht0 : 0 < t := lt_trans hr₁ ht.1
    have hmem : (t : ℂ) ∈ closedAnnulus r₁ r₂ := by
      rw [mem_closedAnnulus, norm_real, Real.norm_of_nonneg ht0.le]; exact Ioo_subset_Icc_self ht
    have hh_pos : 0 < ‖h (t : ℂ)‖ := by linarith [hnorm_ge (t : ℂ) hmem]
    have hev : (fun s : ℝ ↦ ‖h (s : ℂ)‖) =ᶠ[𝓝 t] fun s : ℝ ↦ ‖q s‖ * s ^ j := by
      filter_upwards [Ioi_mem_nhds ht0] with s hs
      dsimp [q]
      rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hs.le,
        div_mul_cancel₀ _ (pow_ne_zero j hs.ne')]
    have hd := ((hnorm_q_deriv t ht).mul (hasDerivAt_pow j t)).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    have hG_t : ‖q t‖ * t ^ j = ‖h (t : ℂ)‖ := by
      dsimp [q]
      rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg ht0.le,
        div_mul_cancel₀ _ (pow_ne_zero j ht0.ne')]
    have hpow_split : t ^ j = t ^ (j - 1) * t := by
      cases j with
      | zero => omega
      | succ n => simp [pow_succ]
    dsimp [lam]
    calc (√((j : ℝ) ^ 2 * ‖h (t : ℂ)‖ ^ 2 + c₁) / (t * ‖h (t : ℂ)‖) - (j : ℝ) / t) *
            ‖q t‖ * t ^ j + ‖q t‖ * ((j : ℝ) * t ^ (j - 1))
        = (√((j : ℝ) ^ 2 * ‖h (t : ℂ)‖ ^ 2 + c₁) / (t * ‖h (t : ℂ)‖) - (j : ℝ) / t) *
            (‖q t‖ * t ^ j) + (j : ℝ) * (‖q t‖ * (t ^ (j - 1) * t)) / t := by
          field_simp [ht0.ne']
      _ = (√((j : ℝ) ^ 2 * ‖h (t : ℂ)‖ ^ 2 + c₁) / (t * ‖h (t : ℂ)‖) - (j : ℝ) / t) *
            ‖h (t : ℂ)‖ + (j : ℝ) * ‖h (t : ℂ)‖ / t := by
          rw [← hpow_split, hG_t]
      _ = √((j : ℝ) ^ 2 * ‖h (t : ℂ)‖ ^ 2 + c₁) / t := by
          field_simp [ht0.ne', hh_pos.ne']; ring

end PointwiseAndPolarODE

/-! ### 2. One-Dimensional Radial Profile Rigidity (`G_map = G` and `G_map = G_squeezing`) -/

section RadialProfileRigidity

private lemma tail_inv_sqrt_strictAntiOn {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r) :
    StrictAntiOn (fun u : ℝ ↦
      ∫ σ in u..R, 1 / √((j : ℝ) ^ 2 * σ ^ 2 + stationaryConst j r R)) (Ioc 1 R) := by
  set c₁ := stationaryConst j r R
  have hc₁_lo : -(j : ℝ) ^ 2 ≤ c₁ := neg_sq_le_stationaryConst hj hr
  have hrad_pos : ∀ σ : ℝ, 1 < σ → 0 < (j : ℝ) ^ 2 * σ ^ 2 + c₁ := by
    intro σ hσ
    have hjr : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have hσ2 : 1 < σ ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hjr]
  intro u₁ hu₁ u₂ hu₂ hlt
  have hcont : ContinuousOn (fun σ ↦ 1 / √((j : ℝ) ^ 2 * σ ^ 2 + c₁)) (Icc u₁ R) := by
    refine continuousOn_const.div (ContinuousOn.sqrt ?_) fun σ hσ ↦
      (Real.sqrt_pos.mpr (hrad_pos σ (lt_of_lt_of_le hu₁.1 hσ.1))).ne'
    exact (continuousOn_const.mul (continuousOn_pow 2)).add continuousOn_const
  have hsub := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont.mono (Icc_subset_Icc_right hu₂.2)).intervalIntegrable_of_Icc hlt.le)
    ((hcont.mono (Icc_subset_Icc_left hlt.le)).intervalIntegrable_of_Icc hu₂.2)
  have hpos : 0 < ∫ σ in u₁..u₂, 1 / √((j : ℝ) ^ 2 * σ ^ 2 + c₁) := by
    refine intervalIntegral.integral_pos hlt
      (hcont.mono (Icc_subset_Icc_right hu₂.2))
      (fun _ _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _))
      ⟨(u₁ + u₂) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact div_pos zero_lt_one (Real.sqrt_pos.mpr (hrad_pos _ (by linarith [hu₁.1])))
  linarith

private lemma tail_inv_sqrt_eq_log_div_of_ode {j : ℕ} {r R t_star a : ℝ}
    (hj : 0 < j) (hr : 1 < r) (ht_star_pos : 0 < t_star) (ha_lo : t_star < a) (ha_hi : a < r)
    {G_map : ℝ → ℝ} (hG_cont : ContinuousOn G_map (Icc t_star r))
    (hGr : G_map r = R) (hG_gt : ∀ t ∈ Ioo t_star r, 1 < G_map t)
    (hG_deriv : ∀ t ∈ Ioo t_star r,
      HasDerivAt G_map (√((j : ℝ) ^ 2 * G_map t ^ 2 + stationaryConst j r R) / t) t) :
    (∫ σ in (G_map a)..R, 1 / √((j : ℝ) ^ 2 * σ ^ 2 + stationaryConst j r R)) =
      Real.log (r / a) := by
  set c₁ := stationaryConst j r R
  have hc₁_lo : -(j : ℝ) ^ 2 ≤ c₁ := neg_sq_le_stationaryConst hj hr
  have hrad_pos : ∀ σ : ℝ, 1 < σ → 0 < (j : ℝ) ^ 2 * σ ^ 2 + c₁ := by
    intro σ hσ
    have hjr : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have hσ2 : 1 < σ ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hjr]
  have hG_mono : MonotoneOn G_map (Icc t_star r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t_star r) hG_cont
      (fun t ht ↦
        (hG_deriv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_ioo : t ∈ Ioo t_star r := by simpa [interior_Icc] using ht
    rw [(hG_deriv t ht_ioo).deriv]
    exact div_nonneg (Real.sqrt_nonneg _) (lt_trans ht_star_pos ht_ioo.1).le
  have hGa_gt : 1 < G_map a := hG_gt a ⟨ha_lo, ha_hi⟩
  have hGa_le_R : G_map a ≤ R := by
    rw [← hGr]
    exact hG_mono ⟨ha_lo.le, ha_hi.le⟩ (right_mem_Icc.mpr (lt_trans ha_lo ha_hi).le) ha_hi.le
  let u₀ : ℝ := (1 + G_map a) / 2
  have hu₀_gt : 1 < u₀ := by dsimp [u₀]; linarith
  have hu₀_lt_Ga : u₀ < G_map a := by dsimp [u₀]; linarith
  let Φ : ℝ → ℝ := fun u ↦ ∫ σ in u₀..u, 1 / √((j : ℝ) ^ 2 * σ ^ 2 + c₁)
  have hΦ_deriv : ∀ u ∈ Ioi u₀,
      HasDerivAt Φ (1 / √((j : ℝ) ^ 2 * u ^ 2 + c₁)) u := by
    intro u hu
    have hf_cont : ContinuousOn (fun σ ↦ 1 / √((j : ℝ) ^ 2 * σ ^ 2 + c₁)) (Icc u₀ (u + 1)) := by
      refine continuousOn_const.div (ContinuousOn.sqrt ?_) fun σ hσ ↦
        (Real.sqrt_pos.mpr (hrad_pos σ (lt_of_lt_of_le hu₀_gt hσ.1))).ne'
      exact (continuousOn_const.mul (continuousOn_pow 2)).add continuousOn_const
    exact intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        (le_of_lt hu))
      ((hf_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u
        ⟨hu, lt_add_one u⟩)
      (hf_cont.continuousAt (Icc_mem_nhds hu (by linarith)))
  let ψ : ℝ → ℝ := fun t ↦ Φ (G_map t) - Real.log t
  have hψ_cont : ContinuousOn ψ (Icc a r) := by
    refine ContinuousOn.sub ?_ (Real.continuousOn_log.mono fun t ht ↦
      (lt_of_lt_of_le (lt_trans ht_star_pos ha_lo) ht.1).ne')
    have hΦ_cont : ContinuousOn Φ (Icc (G_map a) (R + 1)) := by
      intro u hu
      have hf_cont : ContinuousOn (fun σ ↦ 1 / √((j : ℝ) ^ 2 * σ ^ 2 + c₁)) (Icc u₀ (R + 2)) := by
        refine continuousOn_const.div (ContinuousOn.sqrt ?_) fun σ hσ ↦
          (Real.sqrt_pos.mpr (hrad_pos σ (lt_of_lt_of_le hu₀_gt hσ.1))).ne'
        exact (continuousOn_const.mul (continuousOn_pow 2)).add continuousOn_const
      have hd := intervalIntegral.integral_hasDerivAt_right
        ((hf_cont.mono (Icc_subset_Icc_right (by linarith [hu.2]))).intervalIntegrable_of_Icc
          (le_trans hu₀_lt_Ga.le hu.1))
        ((hf_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u
          ⟨lt_of_lt_of_le hu₀_lt_Ga hu.1, by linarith [hu.2]⟩)
        (hf_cont.continuousAt (Icc_mem_nhds (lt_of_lt_of_le hu₀_lt_Ga hu.1) (by linarith [hu.2])))
      exact hd.continuousAt.continuousWithinAt
    refine hΦ_cont.comp (hG_cont.mono (Icc_subset_Icc_left ha_lo.le)) fun t ht ↦ ?_
    refine ⟨hG_mono ⟨ha_lo.le, ha_hi.le⟩ ⟨le_trans ha_lo.le ht.1, ht.2⟩ ht.1, ?_⟩
    have hleR : G_map t ≤ R := by
      rw [← hGr]
      exact hG_mono ⟨le_trans ha_lo.le ht.1, ht.2⟩
        (right_mem_Icc.mpr (lt_trans ha_lo ha_hi).le) ht.2
    linarith
  have hψ_deriv : ∀ t ∈ Ioo a r, HasDerivWithinAt ψ 0 (Icc a r) t := by
    intro t ht
    have ht_ioo : t ∈ Ioo t_star r := ⟨lt_trans ha_lo ht.1, ht.2⟩
    have ht0 : 0 < t := lt_trans ht_star_pos ht_ioo.1
    have hGt_gt : G_map a ≤ G_map t :=
      hG_mono ⟨ha_lo.le, ha_hi.le⟩ (Ioo_subset_Icc_self ht_ioo) ht.1.le
    have hd1 := (hΦ_deriv (G_map t) (lt_of_lt_of_le hu₀_lt_Ga hGt_gt)).comp t (hG_deriv t ht_ioo)
    have hd2 := Real.hasDerivAt_log ht0.ne'
    have hrad_t : 0 < (j : ℝ) ^ 2 * G_map t ^ 2 + c₁ := hrad_pos _ (hG_gt t ht_ioo)
    have hsqrt_ne : √((j : ℝ) ^ 2 * G_map t ^ 2 + c₁) ≠ 0 := (Real.sqrt_pos.mpr hrad_t).ne'
    refine (hd1.sub hd2).hasDerivWithinAt.congr_deriv ?_
    field_simp [hsqrt_ne, ht0.ne']
    ring
  have hψ_mono : MonotoneOn ψ (Icc a r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a r) hψ_cont
      (fun t ht ↦ (hψ_deriv t (by simpa [interior_Icc] using ht)).mono interior_subset)
      (fun _ _ ↦ le_rfl)
  have hψ_anti : AntitoneOn ψ (Icc a r) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a r) hψ_cont
      (fun t ht ↦ (hψ_deriv t (by simpa [interior_Icc] using ht)).mono interior_subset)
      (fun _ _ ↦ le_rfl)
  have hψ_eq : ψ r = ψ a := le_antisymm
    (hψ_anti (left_mem_Icc.mpr ha_hi.le) (right_mem_Icc.mpr ha_hi.le) ha_hi.le)
    (hψ_mono (left_mem_Icc.mpr ha_hi.le) (right_mem_Icc.mpr ha_hi.le) ha_hi.le)
  dsimp [ψ, Φ] at hψ_eq
  rw [hGr] at hψ_eq
  have hf_cont_R : ContinuousOn (fun σ ↦ 1 / √((j : ℝ) ^ 2 * σ ^ 2 + c₁)) (Icc u₀ R) := by
    refine continuousOn_const.div (ContinuousOn.sqrt ?_) fun σ hσ ↦
      (Real.sqrt_pos.mpr (hrad_pos σ (lt_of_lt_of_le hu₀_gt hσ.1))).ne'
    exact (continuousOn_const.mul (continuousOn_pow 2)).add continuousOn_const
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf_cont_R.mono (Icc_subset_Icc_right hGa_le_R)).intervalIntegrable_of_Icc hu₀_lt_Ga.le)
    ((hf_cont_R.mono (Icc_subset_Icc_left hu₀_lt_Ga.le)).intervalIntegrable_of_Icc hGa_le_R)
  have ha0 : 0 < a := lt_trans ht_star_pos ha_lo
  have hr0 : 0 < r := lt_trans ha0 ha_hi
  rw [Real.log_div hr0.ne' ha0.ne']
  linarith

public lemma eqOn_squeezing_profile_of_sqrt_ode {j : ℕ} {ρ r₀ R : ℝ}
    (hj : 0 < j) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr₀ : 1 < r₀) (hR : 1 < R)
    (hnb₀ : generalNitscheBound j r₀ R) {G_map : ℝ → ℝ}
    (hG_cont : ContinuousOn G_map (Icc ρ r₀)) (hG_lo : G_map ρ = 1) (hG_hi : G_map r₀ = R)
    (hG_ge : ∀ t ∈ Icc ρ r₀, 1 ≤ G_map t)
    (hG_deriv : ∀ t ∈ Ioo ρ r₀,
      HasDerivAt G_map (√((j : ℝ) ^ 2 * G_map t ^ 2 + stationaryConst j r₀ R) / t) t) :
    EqOn G_map
      (fun t ↦ if 1 ≤ t then stationaryRadialProfile j r₀ R t else 1) (Icc ρ r₀) := by
  have hρ_lt_r₀ : ρ < r₀ := lt_of_le_of_lt hρ1 hr₀
  have hG_mono : MonotoneOn G_map (Icc ρ r₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ρ r₀) hG_cont
      (fun t ht ↦
        (hG_deriv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_ioo : t ∈ Ioo ρ r₀ := by simpa [interior_Icc] using ht
    rw [(hG_deriv t ht_ioo).deriv]
    exact div_nonneg (Real.sqrt_nonneg _) (lt_trans hρ ht_ioo.1).le
  let S : Set ℝ := {t ∈ Icc ρ r₀ | G_map t = 1}
  have hS_ne : S.Nonempty := ⟨ρ, left_mem_Icc.mpr hρ_lt_r₀.le, hG_lo⟩
  have hS_bdd : BddAbove S := ⟨r₀, fun _ ht ↦ ht.1.2⟩
  set t_star := sSup S
  have ht_star_ge_ρ : ρ ≤ t_star := le_csSup hS_bdd ⟨left_mem_Icc.mpr hρ_lt_r₀.le, hG_lo⟩
  have ht_star_le_r₀ : t_star ≤ r₀ := csSup_le hS_ne fun _ ht ↦ ht.1.2
  have hS_closed : IsClosed S :=
    hG_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have ht_star_mem : t_star ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hGt_star : G_map t_star = 1 := ht_star_mem.2
  have ht_star_lt_r₀ : t_star < r₀ := by
    refine lt_of_le_of_ne ht_star_le_r₀ fun heq ↦ ?_
    rw [heq, hG_hi] at hGt_star
    linarith
  have ht_star_pos : 0 < t_star := lt_of_lt_of_le hρ ht_star_ge_ρ
  have hG_gt_above : ∀ t ∈ Ioo t_star r₀, 1 < G_map t := by
    intro t ht
    have ht_mem : t ∈ Icc ρ r₀ := ⟨le_trans ht_star_ge_ρ ht.1.le, ht.2.le⟩
    refine lt_of_le_of_ne (hG_ge t ht_mem) fun heq ↦ ?_
    have hle := le_csSup hS_bdd ⟨ht_mem, heq.symm⟩
    linarith [ht.1]
  have hG_eq_one_below : ∀ t ∈ Icc ρ t_star, G_map t = 1 := by
    intro t ht
    have ht_mem : t ∈ Icc ρ r₀ := ⟨ht.1, le_trans ht.2 ht_star_le_r₀⟩
    have hle1 : G_map t ≤ 1 := by
      rw [← hGt_star]
      exact hG_mono ht_mem ht_star_mem.1 ht.2
    exact le_antisymm hle1 (hG_ge t ht_mem)
  have htail_Gmap : ∀ a ∈ Ioo t_star r₀,
      (∫ σ in (G_map a)..R, 1 / √((j : ℝ) ^ 2 * σ ^ 2 + stationaryConst j r₀ R)) =
        Real.log (r₀ / a) := fun a ha ↦
    tail_inv_sqrt_eq_log_div_of_ode hj hr₀ ht_star_pos ha.1 ha.2
      (hG_cont.mono (Icc_subset_Icc_left ht_star_ge_ρ)) hG_hi hG_gt_above
      fun t ht ↦ hG_deriv t ⟨lt_of_le_of_lt ht_star_ge_ρ ht.1, ht.2⟩
  have htail_G : ∀ b ∈ Ioo 1 r₀,
      (∫ σ in (stationaryRadialProfile j r₀ R b)..R,
        1 / √((j : ℝ) ^ 2 * σ ^ 2 + stationaryConst j r₀ R)) =
        Real.log (r₀ / b) := fun b hb ↦
    tail_inv_sqrt_eq_log_div_of_ode hj hr₀ zero_lt_one hb.1 hb.2
      (continuousOn_stationaryRadialProfile.mono fun t ht ↦ zero_lt_one.trans_le ht.1)
      (stationaryRadialProfile_self hj hr₀)
      (fun t ht ↦ by
        have h1 := (strictMonoOn_stationaryRadialProfile_iff_generalNitscheBound hj hr₀ hR).mpr hnb₀
          (left_mem_Icc.mpr hr₀.le) (Ioo_subset_Icc_self ht) ht.1
        rwa [stationaryRadialProfile_one hj hr₀] at h1)
      fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht.1
        refine (hasDerivAt_stationaryRadialProfile (j := j) (r := r₀) (R := R) ht0).congr_deriv ?_
        rw [← (hasDerivAt_stationaryRadialProfile ht0).deriv]
        exact deriv_stationaryRadialProfile_eq_sqrt hj hr₀ hR hnb₀ ht.1.le
  have hanti := tail_inv_sqrt_strictAntiOn (R := R) hj hr₀
  have ht_star_ge_one : 1 ≤ t_star := by
    by_contra hlt; push Not at hlt
    let a : ℝ := (t_star + min 1 r₀) / 2
    have ha_gt : t_star < a := by dsimp [a]; linarith [lt_min hlt ht_star_lt_r₀]
    have ha_lt_one : a < 1 := by dsimp [a]; linarith [min_le_left (1 : ℝ) r₀]
    have ha_lt_r₀ : a < r₀ := by dsimp [a]; linarith [min_le_right (1 : ℝ) r₀]
    have hGa_mem : G_map a ∈ Ioc 1 R := by
      refine ⟨hG_gt_above a ⟨ha_gt, ha_lt_r₀⟩, ?_⟩
      rw [← hG_hi]
      exact hG_mono ⟨le_trans ht_star_ge_ρ ha_gt.le, ha_lt_r₀.le⟩
        (right_mem_Icc.mpr hρ_lt_r₀.le) ha_lt_r₀.le
    have hGa_le_Gb : ∀ b ∈ Ioo 1 r₀, G_map a ≤ stationaryRadialProfile j r₀ R b := by
      intro b hb
      have hGb_mem : stationaryRadialProfile j r₀ R b ∈ Ioc 1 R := by
        have hbij := (stationaryRadialProfile_bijOn_Ioo hj hr₀ hR hnb₀).mapsTo hb
        exact ⟨hbij.1, hbij.2.le⟩
      have hlog_lt : Real.log (r₀ / b) < Real.log (r₀ / a) := by
        refine Real.log_lt_log (div_pos (zero_lt_one.trans hr₀) (zero_lt_one.trans hb.1)) ?_
        exact div_lt_div_of_pos_left (zero_lt_one.trans hr₀) (lt_trans ht_star_pos ha_gt)
          (lt_trans ha_lt_one hb.1)
      rw [← htail_G b hb, ← htail_Gmap a ⟨ha_gt, ha_lt_r₀⟩] at hlog_lt
      by_contra hgt; push Not at hgt
      linarith [hanti hGb_mem hGa_mem hgt]
    have hGb_lim : Tendsto (stationaryRadialProfile j r₀ R) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have hc := (continuousOn_stationaryRadialProfile (j := j) (r := r₀) (R := R)).continuousAt
        (Ioi_mem_nhds zero_lt_one)
      rw [ContinuousAt, stationaryRadialProfile_one hj hr₀] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hGa_le1 : G_map a ≤ 1 := by
      refine ge_of_tendsto hGb_lim ?_
      filter_upwards [Ioo_mem_nhdsGT hr₀] with b hb
      exact hGa_le_Gb b hb
    linarith [hGa_mem.1]
  have hGmap_eq_above : ∀ a ∈ Ioo t_star r₀, G_map a = stationaryRadialProfile j r₀ R a := by
    intro a ha
    have ha1 : a ∈ Ioo 1 r₀ := ⟨lt_of_le_of_lt ht_star_ge_one ha.1, ha.2⟩
    have hGa_mem : G_map a ∈ Ioc 1 R := by
      refine ⟨hG_gt_above a ha, ?_⟩
      rw [← hG_hi]
      exact hG_mono ⟨le_trans ht_star_ge_ρ ha.1.le, ha.2.le⟩
        (right_mem_Icc.mpr hρ_lt_r₀.le) ha.2.le
    have hG_mem : stationaryRadialProfile j r₀ R a ∈ Ioc 1 R := by
      have hbij := (stationaryRadialProfile_bijOn_Ioo hj hr₀ hR hnb₀).mapsTo ha1
      exact ⟨hbij.1, hbij.2.le⟩
    have heq_int := (htail_Gmap a ha).trans (htail_G a ha1).symm
    rcases lt_trichotomy (G_map a) (stationaryRadialProfile j r₀ R a) with hlt | heq | hgt
    · linarith [hanti hGa_mem hG_mem hlt]
    · exact heq
    · linarith [hanti hG_mem hGa_mem hgt]
  have ht_star_eq_one : t_star = 1 := by
    have : (𝓝[>] t_star).NeBot := nhdsGT_neBot t_star
    have hlim1 : Tendsto G_map (𝓝[>] t_star) (𝓝 (G_map t_star)) :=
      (hG_cont.continuousWithinAt ht_star_mem.1).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_star_lt_r₀)
          fun _ ha ↦ ⟨le_trans ht_star_ge_ρ ha.1.le, ha.2.le⟩))
    have hlim2 : Tendsto (stationaryRadialProfile j r₀ R) (𝓝[>] t_star)
        (𝓝 (stationaryRadialProfile j r₀ R t_star)) :=
      (continuousOn_stationaryRadialProfile.continuousAt
        (Ioi_mem_nhds ht_star_pos)).tendsto.mono_left nhdsWithin_le_nhds
    have hev_eq : G_map =ᶠ[𝓝[>] t_star] stationaryRadialProfile j r₀ R := by
      filter_upwards [Ioo_mem_nhdsGT ht_star_lt_r₀] with a ha
      exact hGmap_eq_above a ha
    have heq_tstar : G_map t_star = stationaryRadialProfile j r₀ R t_star :=
      tendsto_nhds_unique (hlim1.congr' hev_eq) hlim2
    rw [hGt_star, ← stationaryRadialProfile_one (R := R) hj hr₀] at heq_tstar
    have hsm := (strictMonoOn_stationaryRadialProfile_iff_generalNitscheBound hj hr₀ hR).mpr hnb₀
    by_contra hne
    have hgt1 : 1 < t_star := lt_of_le_of_ne ht_star_ge_one (Ne.symm hne)
    linarith [hsm (left_mem_Icc.mpr hr₀.le) ⟨ht_star_ge_one, ht_star_le_r₀⟩ hgt1]
  intro t ht
  dsimp only
  rcases le_or_gt t 1 with hle1 | hgt1
  · rcases lt_or_eq_of_le hle1 with hlt1 | rfl
    · rw [ite_eq_right (not_le.mpr hlt1)]
      exact hG_eq_one_below t ⟨ht.1, by rwa [ht_star_eq_one]⟩
    · rw [ite_eq_left le_rfl, stationaryRadialProfile_one hj hr₀, ← ht_star_eq_one, hGt_star]
      exact ht_star_eq_one.symm
  · rw [ite_eq_left hgt1.le]
    by_cases htr₀ : t = r₀
    · rw [htr₀, hG_hi, stationaryRadialProfile_self hj hr₀]
    · exact hGmap_eq_above t ⟨by rwa [ht_star_eq_one], lt_of_le_of_ne ht.2 htr₀⟩

end RadialProfileRigidity

end Papers.arxiv_2405_08902
