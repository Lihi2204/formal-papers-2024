module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jue Wang, Yujie Wang, Lei Zhang, Enxi
   Zheng, "Near-field reconstruction of periodic structures with superimposed illumination",
   arXiv:2404.07763 (v1), https://arxiv.org/abs/2404.07763. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07763.DirectScattering
public import PaperLib.Analysis.PDE.PeriodicGrating.PeriodicLayerSpectrum
public import PaperLib.Analysis.PDE.PeriodicGrating.ClassicalDirichletSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Uniqueness of the Inverse Periodic Grating Scattering Problem (Section 3.1)

Section 3.1 (`\label{section:ip}`, Definition 3.1, Case 1 / Case 2 spectral-discreteness and
unique-continuation argument, and Proposition 3.2 `\label{PropE}`) of *Near-field reconstruction
of periodic structures with superimposed illumination* (`arXiv:2404.07763v1`,
`paper2024R2.tex:226-325`):

1. **Layer and pocket Dirichlet spectral discreteness (Definition 3.1)**:
   - `finite_layerDirichletSpectrum_on_Icc`, `discreteTopology_layerDirichletSpectrum`, and
     `exists_non_layerDirichletEigenvalue` for `PeriodicGrating.IsLayerDirichletEigenvalue` on
     `layerStripD f g`.
   - `finite_classicalDirichletSpectrum_pocket_on_Icc`,
     `discreteTopology_classicalDirichletSpectrum_pocket`, and
     `exists_non_classicalDirichletEigenvalue_pocket` for
     `PeriodicGrating.IsClassicalDirichletEigenvalue` on `pocketDomainOpens`.
2. **Boundary-vanishing bridge and Case 1 / Case 2 contradiction helpers**:
   - `totalField_eq_zero_at_upper_of_le_of_eq_on_gammaH`,
     `totalField_eq_zero_at_upper_of_lt_of_eq_on_gammaH`, and
     `totalField_eq_on_maxClosure_of_eq_on_gammaH`: vertical-limit continuation of homogeneous
     Dirichlet boundary data across `{y = f(x)}` when `g x ≤ f x`.
   - `absurd_layer_case` (Case 1, global periodic layer `g < f`) and `absurd_pocket_case`
     (Case 2, bounded groove pocket `g < f` on `(a₀, a₁)` with `g a_j = f a_j`): spectral
     discreteness forces vanishing on an open subset of `gratingSlab g H`, whence unique
     continuation contradicts `not_totalField_ae_eq_zero_on_slab`.
3. **Global inverse uniqueness (Proposition 3.2, `\label{PropE}`)**:
   - `inverse_uniqueness_superposed`, `inverse_uniqueness_superposed_on_Ioo`, and
     `inverse_uniqueness_superposed_evanescent`: multi-frequency equality of `totalField` on
     `Γ_h` across `[κ_min, κ_max]` (`0 < κ_min < κ_max`) at fixed direction `|θ| < π / 2` and
     nonzero superposed order `n₀` uniquely determines the grating profile `f = g`.
4. **Non-vacuity witness**:
   - `exists_inverseUniqueness_witness`: explicit concrete instantiation on
     `Λ = 2π`, `f(x) = (1/5) cos x`, `g(x) = 0`, `h = 1`, `H = 2`, `[κ_min, κ_max] = [1/3, 1/2]`,
     `θ = 0`, and `n₀ = 1`.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_07763

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open Elasticity (planarRealVecMk)
open scoped Topology

/-! ### 1. Layer and Classical Dirichlet Eigenvalue Discreteness Corollaries -/

/-- Finiteness of the quasi-periodic Dirichlet spectrum on compact intervals `[a, b]` for a
periodic layer strip between two regular grating profiles `f < g`. -/
theorem finite_layerDirichletSpectrum_on_Icc {Λ : ℝ} (hΛ : 0 < Λ) {f g : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g) (hfg : ∀ x, f x < g x)
    (θ a b : ℝ) :
    ({κ : ℝ | PeriodicGrating.IsLayerDirichletEigenvalue f g Λ θ κ} ∩ Set.Icc a b).Finite :=
  PeriodicGrating.finite_isLayerDirichletEigenvalue_on_Icc hΛ hf.periodic hg.periodic
    hf.contDiff hg.contDiff hfg θ a b

/-- Discreteness of the quasi-periodic Dirichlet spectrum of a periodic layer strip between two
regular grating profiles `f < g`. -/
theorem discreteTopology_layerDirichletSpectrum {Λ : ℝ} (hΛ : 0 < Λ) {f g : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g) (hfg : ∀ x, f x < g x) (θ : ℝ) :
    DiscreteTopology {κ : ℝ | PeriodicGrating.IsLayerDirichletEigenvalue f g Λ θ κ} :=
  PeriodicGrating.discreteTopology_isLayerDirichletEigenvalue hΛ hf.periodic hg.periodic
    hf.contDiff hg.contDiff hfg θ

/-- Every nondegenerate compact wavenumber interval `[κ_min, κ_max]` contains a wavenumber
avoiding the quasi-periodic layer Dirichlet spectrum between regular grating profiles `f < g`. -/
theorem exists_non_layerDirichletEigenvalue {Λ : ℝ} (hΛ : 0 < Λ) {f g : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g) (hfg : ∀ x, f x < g x) (θ : ℝ)
    {κ_min κ_max : ℝ} (hκ : κ_min < κ_max) :
    ∃ κ ∈ Set.Icc κ_min κ_max,
      ¬ PeriodicGrating.IsLayerDirichletEigenvalue f g Λ θ κ :=
  PeriodicGrating.exists_not_isLayerDirichletEigenvalue_mem_Icc hΛ hf.periodic hg.periodic
    hf.contDiff hg.contDiff hfg θ hκ

/-- Finiteness of the classical Dirichlet spectrum on compact intervals `[a, b]` for any
bounded groove pocket `pocketDomainOpens hf.continuous hg.continuous a₀ a₁`. -/
theorem finite_classicalDirichletSpectrum_pocket_on_Icc {Λ : ℝ} {f g : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g) (a₀ a₁ a b : ℝ) :
    ({κ : ℝ | PeriodicGrating.IsClassicalDirichletEigenvalue
      (pocketDomainOpens hf.continuous hg.continuous a₀ a₁) κ} ∩ Set.Icc a b).Finite :=
  PeriodicGrating.finite_isClassicalDirichletEigenvalue_on_Icc
    (by rw [coe_pocketDomainOpens]; exact isBounded_pocketDomain hf.continuous hg.continuous a₀ a₁)
    a b

/-- Discreteness of the classical Dirichlet spectrum of any bounded groove pocket
`pocketDomainOpens hf.continuous hg.continuous a₀ a₁`. -/
theorem discreteTopology_classicalDirichletSpectrum_pocket {Λ : ℝ} {f g : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g) (a₀ a₁ : ℝ) :
    DiscreteTopology {κ : ℝ | PeriodicGrating.IsClassicalDirichletEigenvalue
      (pocketDomainOpens hf.continuous hg.continuous a₀ a₁) κ} :=
  PeriodicGrating.discreteTopology_isClassicalDirichletEigenvalue
    (by rw [coe_pocketDomainOpens]; exact isBounded_pocketDomain hf.continuous hg.continuous a₀ a₁)

/-- Every nondegenerate compact wavenumber interval `[κ_min, κ_max]` contains a wavenumber
avoiding the classical Dirichlet spectrum of the bounded groove pocket
`pocketDomainOpens hf.continuous hg.continuous a₀ a₁`. -/
theorem exists_non_classicalDirichletEigenvalue_pocket {Λ : ℝ} {f g : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g) (a₀ a₁ : ℝ)
    {κ_min κ_max : ℝ} (hκ : κ_min < κ_max) :
    ∃ κ ∈ Set.Icc κ_min κ_max,
      ¬ PeriodicGrating.IsClassicalDirichletEigenvalue
        (pocketDomainOpens hf.continuous hg.continuous a₀ a₁) κ :=
  PeriodicGrating.exists_not_isClassicalDirichletEigenvalue_mem_Icc
    (by rw [coe_pocketDomainOpens]; exact isBounded_pocketDomain hf.continuous hg.continuous a₀ a₁)
    hκ

/-! ### 2. Boundary-Vanishing Bridge and Case 1 / Case 2 Contradiction Helpers -/

private lemma planarRealVecMk_eq_linComb_iu (x y : ℝ) :
    planarRealVecMk x y = x • Elasticity.planarBasis 0 + y • Elasticity.planarBasis 1 := by
  ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]

private lemma continuous_vert_slice_iu (x : ℝ) :
    Continuous (fun y : ℝ ↦ planarRealVecMk x y) := by
  simp_rw [planarRealVecMk_eq_linComb_iu]; fun_prop

/-- Boundary-vanishing bridge across `{y = f(x)}`: if the total fields for two grating profiles
`f, g` agree on `Γ_h` at wavenumber `κ > 0`, then at any `x : ℝ` with `g x ≤ f x`, the total
field for `g` vanishes at `(x, f x)`. -/
theorem totalField_eq_zero_at_upper_of_le_of_eq_on_gammaH {Λ h H : ℝ} (hΛ : 0 < Λ)
    {f g : ℝ → ℝ} (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ)
    (heq : ∀ p ∈ gratingTopGammaH Λ h,
      totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p)
    {x : ℝ} (hx : g x ≤ f x) :
    totalField hΛ hg hgh hhH hκ θ n₀ (planarRealVecMk x (f x)) = 0 := by
  let u_f := totalField hΛ hf hfh hhH hκ θ n₀
  let u_g := totalField hΛ hg hgh hhH hκ θ n₀
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun ε ↦ planarRealVecMk x (f x + ε)
  have hγ_cont : Continuous γ :=
    (continuous_vert_slice_iu x).comp (continuous_const.add continuous_id)
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (planarRealVecMk x (f x))) := by
    simpa [γ] using (hγ_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  let S_f : Set (EuclideanSpace ℝ (Fin 2)) := {p | f (p 0) ≤ p 1}
  let S_g : Set (EuclideanSpace ℝ (Fin 2)) := {p | g (p 0) ≤ p 1}
  have hγ_tend_f : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[S_f] (planarRealVecMk x (f x))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ_tend, Filter.eventually_of_mem self_mem_nhdsWithin
      fun ε (hε : 0 < ε) ↦ by simp only [S_f, γ, mem_ofPred_eq,
        Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]; linarith⟩
  have hγ_tend_g : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[S_g] (planarRealVecMk x (f x))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ_tend, Filter.eventually_of_mem self_mem_nhdsWithin
      fun ε (hε : 0 < ε) ↦ by simp only [S_g, γ, mem_ofPred_eq,
        Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]; linarith⟩
  have hlim_f : Tendsto (fun ε ↦ u_f (γ ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := ((totalField_continuousOn hΛ hf hfh hhH hκ θ n₀)
      (planarRealVecMk x (f x)) (by simp)).tendsto
    rw [totalField_eq_zero_on_boundary] at hc
    exact hc.comp hγ_tend_f
  have hlim_g : Tendsto (fun ε ↦ u_g (γ ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (u_g (planarRealVecMk x (f x)))) :=
    (((totalField_continuousOn hΛ hg hgh hhH hκ θ n₀)
      (planarRealVecMk x (f x)) (by simp [hx])).tendsto).comp hγ_tend_g
  have hev_eq : (fun ε ↦ u_f (γ ε)) =ᶠ[𝓝[>] (0 : ℝ)] (fun ε ↦ u_g (γ ε)) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      apply totalField_eq_on_maxStrip_of_eq_on_gammaH hΛ hf hg hfh hgh hhH hκ θ n₀ heq
      simp only [γ, Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
      exact max_lt (by linarith) (by linarith)
  exact tendsto_nhds_unique (hlim_g.congr' hev_eq.symm) hlim_f

/-- Strict-ordering specialization of `totalField_eq_zero_at_upper_of_le_of_eq_on_gammaH` for
`g x < f x`. -/
theorem totalField_eq_zero_at_upper_of_lt_of_eq_on_gammaH {Λ h H : ℝ} (hΛ : 0 < Λ)
    {f g : ℝ → ℝ} (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ)
    (heq : ∀ p ∈ gratingTopGammaH Λ h,
      totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p)
    {x : ℝ} (hx : g x < f x) :
    totalField hΛ hg hgh hhH hκ θ n₀ (planarRealVecMk x (f x)) = 0 :=
  totalField_eq_zero_at_upper_of_le_of_eq_on_gammaH hΛ hf hg hfh hgh hhH hκ θ n₀ heq hx.le

/-- Extension of `totalField_eq_on_maxStrip_of_eq_on_gammaH` up to the upper envelope
`{p | max (f (p 0)) (g (p 0)) ≤ p 1}`: equality of total fields on `Γ_h` implies agreement at
every point on and above `max (f x) (g x)`. -/
theorem totalField_eq_on_maxClosure_of_eq_on_gammaH {Λ h H : ℝ} (hΛ : 0 < Λ)
    {f g : ℝ → ℝ} (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ)
    (heq : ∀ p ∈ gratingTopGammaH Λ h,
      totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : max (f (p 0)) (g (p 0)) ≤ p 1) :
    totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p := by
  rcases lt_or_eq_of_le hp with hlt | heq_max
  · exact totalField_eq_on_maxStrip_of_eq_on_gammaH hΛ hf hg hfh hgh hhH hκ θ n₀ heq hlt
  · have hle_f : f (p 0) ≤ g (p 0) ∨ g (p 0) ≤ f (p 0) := le_total _ _
    rcases hle_f with hfg | hgf
    · have hp1 : p 1 = g (p 0) := by rw [← heq_max, max_eq_right hfg]
      have hp_mk : p = planarRealVecMk (p 0) (g (p 0)) := by
        rw [← hp1]; exact (Elasticity.planarRealVecMk_eta p).symm
      rw [hp_mk, totalField_eq_zero_at_upper_of_le_of_eq_on_gammaH hΛ hg hf hgh hfh hhH hκ θ n₀
        (fun q hq ↦ (heq q hq).symm) hfg, totalField_eq_zero_on_boundary]
    · have hp1 : p 1 = f (p 0) := by rw [← heq_max, max_eq_left hgf]
      have hp_mk : p = planarRealVecMk (p 0) (f (p 0)) := by
        rw [← hp1]; exact (Elasticity.planarRealVecMk_eta p).symm
      rw [hp_mk, totalField_eq_zero_on_boundary,
        totalField_eq_zero_at_upper_of_le_of_eq_on_gammaH hΛ hf hg hfh hgh hhH hκ θ n₀ heq hgf]

private lemma absurd_of_eq_zero_on_nonempty_open_slab {Λ h H κ θ : ℝ} {n₀ : ℤ} {g : ℝ → ℝ}
    (hΛ : 0 < Λ) (hθ : |θ| < Real.pi / 2) (hn₀ : n₀ ≠ 0)
    (hg : IsGratingProfile Λ g) (hgh : ∀ x, g x < h) (hhH : h < H) (hκ : 0 < κ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ PeriodicGrating.gratingSlab g H)
    (hU_zero : ∀ p ∈ U, totalField hΛ hg hgh hhH hκ θ n₀ p = 0) : False := by
  obtain ⟨p₀, hp₀_mem⟩ := hU_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀_mem
  have hp₀_slab : p₀ ∈ (PeriodicGrating.gratingSlabOpens hg.continuous H :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [PeriodicGrating.coe_gratingSlabOpens]; exact hU_sub hp₀_mem
  have hball : totalField hΛ hg hgh hhH hκ θ n₀ =ᵐ[volume.restrict (ball p₀ r)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    exact hU_zero p (hr_sub hp)
  have hprec : IsPreconnected (PeriodicGrating.gratingSlabOpens hg.continuous H :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [PeriodicGrating.coe_gratingSlabOpens]
    exact PeriodicGrating.isPreconnected_gratingSlab hg.continuous (fun x ↦ (hgh x).trans hhH)
  have hae := (totalField_isWeakHelmholtzOn_slab hΛ hg hgh hhH hκ θ
    n₀).ae_eq_zero_of_isPreconnected_of_ae_eq_zero_ball hprec hp₀_slab hr_pos hball
  rw [PeriodicGrating.coe_gratingSlabOpens] at hae
  exact not_totalField_ae_eq_zero_on_slab hΛ hg hgh hhH hκ hθ hn₀ hae

/-- **Case 1 contradiction (global periodic layer `g < f`)**: if `g x < f x` everywhere and the
total fields for `f` and `g` coincide on `Γ_h` for all `κ ∈ [κ_min, κ_max]`, choosing a
non-eigenvalue `κ ∈ [κ_min, κ_max]` for `layerStrip g f` forces `totalField` for `g` to vanish
on `layerStrip g f` and hence, by unique continuation, on `gratingSlab g H`, contradicting
`not_totalField_ae_eq_zero_on_slab`. -/
theorem absurd_layer_case {Λ h H κ_min κ_max θ : ℝ} {n₀ : ℤ} {f g : ℝ → ℝ}
    (hΛ : 0 < Λ) (hθ : |θ| < Real.pi / 2) (hn₀ : n₀ ≠ 0)
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H)
    (hκ_pos : 0 < κ_min) (hκ_lt : κ_min < κ_max)
    (hgf : ∀ x, g x < f x)
    (hmeas : ∀ κ (hκ : 0 < κ), κ ∈ Set.Icc κ_min κ_max →
      ∀ p ∈ gratingTopGammaH Λ h,
        totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p) :
    False := by
  obtain ⟨κ, hκ_mem, hκ_not⟩ := exists_non_layerDirichletEigenvalue hΛ hg hf hgf θ hκ_lt
  have hκ : 0 < κ := hκ_pos.trans_le hκ_mem.1
  let u_g := totalField hΛ hg hgh hhH hκ θ n₀
  have hsub_slab : PeriodicGrating.layerStrip g f ⊆ PeriodicGrating.gratingSlab g H := by
    intro p hp
    rw [PeriodicGrating.mem_layerStrip_iff] at hp
    rw [PeriodicGrating.mem_gratingSlab_iff]
    exact ⟨hp.1, hp.2.trans ((hfh (p 0)).trans hhH)⟩
  have hcl_sub : closure (PeriodicGrating.layerStrip g f) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | g (p 0) ≤ p 1} :=
    closure_minimal (fun _ hp ↦ (PeriodicGrating.mem_layerStrip_iff g f _).mp hp |>.1.le)
      (isClosed_le (hg.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hbdry : ∀ p ∈ frontier (PeriodicGrating.layerStrip g f), u_g p = 0 := by
    intro p hp
    have hp_fr := frontier_layerStripD_subset hg.continuous hf.continuous
      (by rwa [layerStripD_def])
    rcases hp_fr with hpg | hpf
    · exact totalField_eq_zero_of_le hΛ hg hgh hhH hκ θ n₀ hpg.le
    · have hp_mk : p = planarRealVecMk (p 0) (f (p 0)) := by
        rw [← hpf]; exact (Elasticity.planarRealVecMk_eta p).symm
      rw [hp_mk]
      exact totalField_eq_zero_at_upper_of_lt_of_eq_on_gammaH hΛ hf hg hfh hgh hhH hκ θ n₀
        (hmeas κ hκ hκ_mem) (hgf (p 0))
  have hzero_strip : ∀ p ∈ PeriodicGrating.layerStrip g f, u_g p = 0 := by
    by_contra hne
    push Not at hne
    exact hκ_not (PeriodicGrating.isLayerDirichletEigenvalue_iff.mpr
      ⟨hκ, u_g, (totalField_contDiffOn_slab hΛ hg hgh hhH hκ θ n₀).mono hsub_slab,
        (totalField_continuousOn hΛ hg hgh hhH hκ θ n₀).mono hcl_sub,
        hbdry, totalField_quasiPeriodic hΛ hg hgh hhH hκ θ n₀,
        fun p hp ↦ totalField_helmholtz_slab hΛ hg hgh hhH hκ θ n₀ (hsub_slab hp), hne⟩)
  have hne_strip : (PeriodicGrating.layerStrip g f).Nonempty :=
    ⟨planarRealVecMk 0 ((g 0 + f 0) / 2), by
      simp only [PeriodicGrating.mem_layerStrip_iff, Elasticity.planarRealVecMk_zero_apply,
        Elasticity.planarRealVecMk_one_apply]
      exact ⟨by linarith [hgf 0], by linarith [hgf 0]⟩⟩
  exact absurd_of_eq_zero_on_nonempty_open_slab hΛ hθ hn₀ hg hgh hhH hκ
    (PeriodicGrating.isOpen_layerStrip hg.continuous hf.continuous) hne_strip hsub_slab hzero_strip

/-- **Case 2 contradiction (bounded groove pocket `g < f` on `(a₀, a₁)`)**: if `g a₀ = f a₀`,
`g a₁ = f a₁`, `g < f` on `(a₀, a₁)`, and total fields coincide on `Γ_h` for all
`κ ∈ [κ_min, κ_max]`, choosing a non-eigenvalue `κ ∈ [κ_min, κ_max]` for `pocketDomain g f a₀ a₁`
forces `totalField` for `g` to vanish on the pocket and hence, by unique continuation, on
`gratingSlab g H`, contradicting `not_totalField_ae_eq_zero_on_slab`. -/
theorem absurd_pocket_case {Λ h H κ_min κ_max θ a₀ a₁ : ℝ} {n₀ : ℤ} {f g : ℝ → ℝ}
    (hΛ : 0 < Λ) (hθ : |θ| < Real.pi / 2) (hn₀ : n₀ ≠ 0)
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H)
    (hκ_pos : 0 < κ_min) (hκ_lt : κ_min < κ_max)
    (ha : a₀ < a₁) (ha₀ : g a₀ = f a₀) (ha₁ : g a₁ = f a₁)
    (hgf : ∀ x ∈ Set.Ioo a₀ a₁, g x < f x)
    (hmeas : ∀ κ (hκ : 0 < κ), κ ∈ Set.Icc κ_min κ_max →
      ∀ p ∈ gratingTopGammaH Λ h,
        totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p) :
    False := by
  obtain ⟨κ, hκ_mem, hκ_not⟩ :=
    exists_non_classicalDirichletEigenvalue_pocket hg hf a₀ a₁ hκ_lt
  have hκ : 0 < κ := hκ_pos.trans_le hκ_mem.1
  let u_g := totalField hΛ hg hgh hhH hκ θ n₀
  have hsub_slab : pocketDomain g f a₀ a₁ ⊆ PeriodicGrating.gratingSlab g H := by
    intro p hp
    rw [mem_pocketDomain_iff] at hp
    rw [PeriodicGrating.mem_gratingSlab_iff]
    exact ⟨hp.2.2.1, hp.2.2.2.trans ((hfh (p 0)).trans hhH)⟩
  have hcl_sub : closure (pocketDomain g f a₀ a₁) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | g (p 0) ≤ p 1} :=
    fun _ hp ↦ (closure_pocketDomain_subset hg.continuous hf.continuous a₀ a₁ hp).2.2.1
  have hbdry : ∀ p ∈ frontier (pocketDomain g f a₀ a₁), u_g p = 0 := by
    intro p hp
    have hp_fr := frontier_pocketDomain_subset hg.continuous hf.continuous ha₀ ha₁ hp
    rcases hp_fr.2.2 with hpg | hpf
    · exact totalField_eq_zero_of_le hΛ hg hgh hhH hκ θ n₀ hpg.le
    · have hp_mk : p = planarRealVecMk (p 0) (f (p 0)) := by
        rw [← hpf]; exact (Elasticity.planarRealVecMk_eta p).symm
      have hle : g (p 0) ≤ f (p 0) := by
        by_cases h0 : p 0 = a₀
        · rw [h0, ha₀]
        · by_cases h1 : p 0 = a₁
          · rw [h1, ha₁]
          · exact (hgf (p 0) ⟨lt_of_le_of_ne hp_fr.1 (Ne.symm h0),
              lt_of_le_of_ne hp_fr.2.1 h1⟩).le
      rw [hp_mk]
      exact totalField_eq_zero_at_upper_of_le_of_eq_on_gammaH hΛ hf hg hfh hgh hhH hκ θ n₀
        (hmeas κ hκ hκ_mem) hle
  have hzero_pocket : ∀ p ∈ pocketDomain g f a₀ a₁, u_g p = 0 := by
    by_contra hne
    push Not at hne
    rw [PeriodicGrating.isClassicalDirichletEigenvalue_iff,
      coe_pocketDomainOpens hg.continuous hf.continuous a₀ a₁] at hκ_not
    exact hκ_not ⟨hκ, u_g, (totalField_contDiffOn_slab hΛ hg hgh hhH hκ θ n₀).mono hsub_slab,
      (totalField_continuousOn hΛ hg hgh hhH hκ θ n₀).mono hcl_sub,
      hbdry, hne, fun p hp ↦ totalField_helmholtz_slab hΛ hg hgh hhH hκ θ n₀ (hsub_slab hp)⟩
  exact absurd_of_eq_zero_on_nonempty_open_slab hΛ hθ hn₀ hg hgh hhH hκ
    (isOpen_pocketDomain hg.continuous hf.continuous a₀ a₁)
    (nonempty_pocketDomain ha hgf) hsub_slab hzero_pocket

/-! ### 3. Global Uniqueness of the Inverse Problem (Proposition 3.2, `\label{PropE}`) -/

/-- **Uniqueness of the inverse grating scattering problem**: for fixed incidence angle `|θ| < π/2`,
nonzero superposed order `n₀ ≠ 0`, period `Λ > 0`, measurement height `h < H`, and nondegenerate
wavenumber interval `[κ_min, κ_max]` (`0 < κ_min < κ_max`), equality of the total fields
`totalField` on `Γ_h` for all `κ ∈ [κ_min, κ_max]` uniquely determines the `C²_{per}(0, Λ)`
grating profile (`f = g`). -/
theorem inverse_uniqueness_superposed {Λ h H κ_min κ_max θ : ℝ} {n₀ : ℤ} {f g : ℝ → ℝ}
    (hΛ : 0 < Λ) (hθ : |θ| < Real.pi / 2) (hn₀ : n₀ ≠ 0)
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H)
    (hκ_pos : 0 < κ_min) (hκ_lt : κ_min < κ_max)
    (hmeas : ∀ κ (hκ : 0 < κ), κ ∈ Set.Icc κ_min κ_max →
      ∀ p ∈ gratingTopGammaH Λ h,
        totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p) :
    f = g := by
  by_contra hne
  rcases two_grating_profile_dichotomy hΛ hf.continuous hg.continuous hf.periodic hg.periodic hne
      with (hfg | hgf) | ⟨a₀, a₁, ha, _, ⟨ha₀, ha₁, hfg⟩ | ⟨ha₀, ha₁, hgf⟩⟩
  · exact absurd_layer_case hΛ hθ hn₀ hg hf hgh hfh hhH hκ_pos hκ_lt hfg
      fun κ hκ hκI p hp ↦ (hmeas κ hκ hκI p hp).symm
  · exact absurd_layer_case hΛ hθ hn₀ hf hg hfh hgh hhH hκ_pos hκ_lt hgf hmeas
  · exact absurd_pocket_case hΛ hθ hn₀ hg hf hgh hfh hhH hκ_pos hκ_lt ha ha₀ ha₁ hfg
      fun κ hκ hκI p hp ↦ (hmeas κ hκ hκI p hp).symm
  · exact absurd_pocket_case hΛ hθ hn₀ hf hg hfh hgh hhH hκ_pos hκ_lt ha ha₀ ha₁ hgf hmeas

/-- Coordinate-interval form of `inverse_uniqueness_superposed` phrased directly on
`x ∈ (0, Λ)` along `y = h`. -/
theorem inverse_uniqueness_superposed_on_Ioo {Λ h H κ_min κ_max θ : ℝ} {n₀ : ℤ} {f g : ℝ → ℝ}
    (hΛ : 0 < Λ) (hθ : |θ| < Real.pi / 2) (hn₀ : n₀ ≠ 0)
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H)
    (hκ_pos : 0 < κ_min) (hκ_lt : κ_min < κ_max)
    (hmeas : ∀ κ (hκ : 0 < κ), κ ∈ Set.Icc κ_min κ_max →
      ∀ x ∈ Set.Ioo 0 Λ,
        totalField hΛ hf hfh hhH hκ θ n₀ (planarRealVecMk x h) =
          totalField hΛ hg hgh hhH hκ θ n₀ (planarRealVecMk x h)) :
    f = g := by
  refine inverse_uniqueness_superposed hΛ hθ hn₀ hf hg hfh hgh hhH hκ_pos hκ_lt
    fun κ hκ hκI p hp ↦ ?_
  rw [mem_gratingTopGammaH_iff] at hp
  have hp_mk : p = planarRealVecMk (p 0) h := by
    rw [← hp.2.2]; exact (Elasticity.planarRealVecMk_eta p).symm
  rw [hp_mk]
  exact hmeas κ hκ hκI (p 0) ⟨hp.1, hp.2.1⟩

/-- Evanescent-superposition form of `inverse_uniqueness_superposed` with `n₀ ∈ ℤ⁺` and explicit
evanescence `κ < |α_{n₀}|` throughout `[κ_min, κ_max]`. -/
theorem inverse_uniqueness_superposed_evanescent {Λ h H κ_min κ_max θ : ℝ} {n₀ : ℤ}
    {f g : ℝ → ℝ} (hΛ : 0 < Λ) (hθ : |θ| < Real.pi / 2) (_hn₀ : 0 < n₀)
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H)
    (hκ_pos : 0 < κ_min) (hκ_lt : κ_min < κ_max)
    (hevan : ∀ κ ∈ Set.Icc κ_min κ_max,
      κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀|)
    (hmeas : ∀ κ (hκ : 0 < κ), κ ∈ Set.Icc κ_min κ_max →
      ∀ p ∈ gratingTopGammaH Λ h,
        totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p) :
    f = g :=
  inverse_uniqueness_superposed hΛ hθ
    (ne_zero_of_lt_abs_quasiFreq hκ_pos.le hθ.le (hevan κ_min (Set.left_mem_Icc.mpr hκ_lt.le)))
    hf hg hfh hgh hhH hκ_pos hκ_lt hmeas

/-! ### 4. Non-Vacuity Witness -/

/-- Genuine non-vacuity witness for the inverse uniqueness problem:
`Λ = 2π`, `f(x) = (1/5) cos x`, `g(x) = 0 ≠ f`, `h = 1`, `H = 2`, `κ_min = 1/3`, `κ_max = 1/2`,
`θ = 0`, `n₀ = 1` jointly satisfy all standing hypotheses, evanescence on `[1/3, 1/2]`,
self-agreement of `totalField` on `Γ₁`, and distinguishability of the distinct profiles `f ≠ g`
from their `Γ₁` measurements. -/
theorem exists_inverseUniqueness_witness :
    ∃ (Λ h H κ_min κ_max θ : ℝ) (n₀ : ℤ) (f g : ℝ → ℝ)
      (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
      (hΛ : 0 < Λ) (hfh : ∀ x : ℝ, f x < h) (hgh : ∀ x : ℝ, g x < h) (hhH : h < H),
      |θ| < Real.pi / 2 ∧ 0 < n₀ ∧ 0 < κ_min ∧ κ_min < κ_max ∧
        (∀ κ ∈ Set.Icc κ_min κ_max,
          κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀|) ∧
        (gratingTopGammaH Λ h).Nonempty ∧
        (∀ (κ : ℝ) (hκ : 0 < κ), κ ∈ Set.Icc κ_min κ_max →
          ∀ p ∈ gratingTopGammaH Λ h,
            totalField hΛ hf hfh hhH hκ θ n₀ p =
              totalField hΛ hf hfh hhH hκ θ n₀ p) ∧
        f ≠ g ∧
        ¬ (∀ (κ : ℝ) (hκ : 0 < κ), κ ∈ Set.Icc κ_min κ_max →
          ∀ p ∈ gratingTopGammaH Λ h,
            totalField hΛ hf hfh hhH hκ θ n₀ p =
              totalField hΛ hg hgh hhH hκ θ n₀ p) := by
  let Λ : ℝ := 2 * Real.pi
  let f : ℝ → ℝ := fun x ↦ (1 / 5 : ℝ) * Real.cos x
  let g : ℝ → ℝ := fun _ ↦ 0
  have hΛ : 0 < Λ := by positivity
  have hf : IsGratingProfile Λ f := isGratingProfile_iff.mpr
    ⟨(contDiff_const (c := (1 / 5 : ℝ))).mul Real.contDiff_cos,
      fun x ↦ by dsimp only [f, Λ]; rw [Real.cos_periodic x]⟩
  have hg : IsGratingProfile Λ g := isGratingProfile_iff.mpr ⟨contDiff_const, fun _ ↦ rfl⟩
  have hfh : ∀ x : ℝ, f x < 1 := fun x ↦ by dsimp only [f]; linarith [Real.cos_le_one x]
  have hgh : ∀ x : ℝ, g x < 1 := fun _ ↦ by dsimp only [g]; norm_num
  have hhH : (1 : ℝ) < 2 := by norm_num
  have hθ : |(0 : ℝ)| < Real.pi / 2 := by simp [Real.pi_pos]
  have hn₀ : (0 : ℤ) < 1 := by norm_num
  have hκ_pos : (0 : ℝ) < 1 / 3 := by norm_num
  have hκ_lt : (1 / 3 : ℝ) < 1 / 2 := by norm_num
  have hevan : ∀ κ ∈ Set.Icc (1 / 3 : ℝ) (1 / 2 : ℝ),
      κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin 0) 1| := fun κ hκ ↦ by
    rw [PeriodicGrating.quasiFreq_apply]
    simp only [Real.sin_zero, mul_zero, zero_add, Int.cast_one, mul_one]
    rw [show 2 * Real.pi / Λ = 1 by dsimp only [Λ]; field_simp [Real.pi_ne_zero], abs_one]
    linarith [hκ.2]
  have hneΓ : (gratingTopGammaH Λ 1).Nonempty :=
    ⟨planarRealVecMk Real.pi 1, by
      rw [mem_gratingTopGammaH_iff]
      simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, Λ]
      exact ⟨Real.pi_pos, by linarith [Real.pi_pos], trivial⟩⟩
  have hfg_ne : f ≠ g := fun heq ↦ by
    have h0 := congrFun heq 0
    simp [f, g] at h0
  refine ⟨Λ, 1, 2, 1 / 3, 1 / 2, 0, 1, f, g, hf, hg, hΛ, hfh, hgh, hhH,
    hθ, hn₀, hκ_pos, hκ_lt, hevan, hneΓ, fun _ _ _ _ _ ↦ rfl, hfg_ne, fun hmeas ↦ hfg_ne ?_⟩
  exact inverse_uniqueness_superposed_evanescent hΛ hθ hn₀ hf hg hfh hgh hhH hκ_pos hκ_lt
    hevan hmeas

end Papers.arxiv_2404_07763

end
