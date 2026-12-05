module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ParabolicDissipation
public import Papers.arxiv_2405_15532.SpectralLinearization
public import Papers.arxiv_2405_15532.WellPosedness

import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Subcritical Local `L²` Stability of the Drug-Free Equilibrium (Theorem 3, Part A)

This module formalizes Part A of Section 5 (Theorem 3) of `arXiv:2405.15532v1` under standard Lean
axioms: whenever `basicReproductionNumber r < 1` on a smooth bounded planar domain `𝒰 ⊂ ℝ²`,
the drug-free equilibrium `E_f = (Λ / η₁, 0, 0, 0)` is Lyapunov stable and locally asymptotically
stable in `(L²(𝒰))⁴` with respect to non-negative `(H²(𝒰))⁴` initial perturbations.

## Main declarations

- `Papers.«arxiv-2405.15532».isLyapunovStableL2_drugFree_of_lt_one`: subcritical `(L²(𝒰))⁴`
  Lyapunov stability of `drugFreeEquilibrium r` when `basicReproductionNumber r < 1`.
- `Papers.«arxiv-2405.15532».isLocallyAsymptoticallyStableL2_drugFree_of_lt_one`: subcritical
  `(L²(𝒰))⁴` local asymptotic stability of `drugFreeEquilibrium r` when
  `basicReproductionNumber r < 1`.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`): Section 5 (`\label{S5}`,
  Theorem 3, drug-free equilibrium `E_f` when `R₀ < 1`).

## Formalization notes

None in Section 5.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### Part A: Subcritical Stability of `E_f` (`R₀ < 1`) -/

private lemma drugFree_u1_exp_decay
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {r : EpidemicRates} (_hR0 : basicReproductionNumber r < 1)
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2} {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u)
    (hinv_nn : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 4,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ))
    {δ_S : ℝ}
    (hu0_le : ∀ t : ℝ, 0 ≤ t →
      (W1p.value (u 0 t) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ r.Λ / r.η₁ + δ_S) :
    let κ := (r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r) / 2
    let δ_S' := (r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r) / (2 * r.β)
    δ_S = δ_S' →
      ∀ t : ℝ, 0 ≤ t →
        ‖W1p.value (u 1 t)‖ ≤ Real.exp (-κ * t) * ‖W1p.value (Wkp.firstOrder 1 (ψ₀ 1))‖ := by
  intro κ δ_S' hδ_eq t ht
  subst hδ_eq
  let b : ℝ := t + 1
  have hb : 0 < b := by linarith
  obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu b hb
  obtain ⟨h_f, _, _, hsol, hF, _⟩ :=
    exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hs
  have hv_sol := isLinearNeumannParabolicSolution_exp_mul hb.le κ (hsol 1)
  have hen := linearNeumannParabolic_l2_energy_identity hb.le hv_sol ⟨ht, by linarith⟩
  have hv_val : ∀ s, W1p.value (Real.exp (κ * s) • u 1 s) =
      Real.exp (κ * s) • W1p.value (u 1 s) := fun s ↦ by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  let H : ℝ → SpatialL2 𝒰 :=
    fun s ↦ Real.exp (κ * s) • (r.d⁻¹ • h_f 1 s + (r.d⁻¹ * κ) • W1p.value (u 1 s))
  have hH_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
      ⟪H s, W1p.value (Real.exp (κ * s) • u 1 s)⟫_ℝ ≤ 0 := by
    filter_upwards [hF 1, ae_restrict_mem measurableSet_Ioo] with s hs_F hs_oo
    rw [hv_val s, L2.inner_def]
    refine integral_nonpos_of_ae ?_
    have hsub_zero : r.β * (r.Λ / r.η₁ + δ_S') - (r.η₂ + r.σ + r.γ₁) + κ = 0 := by
      dsimp only [δ_S', κ]; rw [basicReproductionNumber_def]
      have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'; have hβ : r.β ≠ 0 := r.β_pos.ne'
      have ha0 : r.η₂ + r.σ + r.γ₁ ≠ 0 := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
      field_simp; ring
    filter_upwards [hs_F, hu0_le s hs_oo.1.le, hinv_nn s hs_oo.1.le 1,
      Lp.coeFn_smul (Real.exp (κ * s)) (r.d⁻¹ • h_f 1 s + (r.d⁻¹ * κ) • W1p.value (u 1 s)),
      Lp.coeFn_add (r.d⁻¹ • h_f 1 s) ((r.d⁻¹ * κ) • W1p.value (u 1 s)),
      Lp.coeFn_smul r.d⁻¹ (h_f 1 s),
      Lp.coeFn_smul (r.d⁻¹ * κ) (W1p.value (u 1 s)),
      Lp.coeFn_smul (Real.exp (κ * s)) (W1p.value (u 1 s))]
      with x hx hu0x hu1x hs1 ha hsA hsB hs2
    rw [RCLike.inner_apply, conj_trivial, hs1, hs2, Pi.smul_apply, Pi.smul_apply, ha,
      Pi.add_apply, hsA, hsB, Pi.smul_apply, Pi.smul_apply, hx, schrReaction_one,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hfac : r.d⁻¹ * (r.β * W1p.value (u 0 s) x * W1p.value (u 1 s) x -
          (r.η₂ + r.σ + r.γ₁) * W1p.value (u 1 s) x) +
        r.d⁻¹ * κ * W1p.value (u 1 s) x =
        r.d⁻¹ * (r.β * W1p.value (u 0 s) x - (r.η₂ + r.σ + r.γ₁) + κ) * W1p.value (u 1 s) x := by
      ring
    rw [hfac]
    have hcoeff : 0 ≤ -(r.β * W1p.value (u 0 s) x - (r.η₂ + r.σ + r.γ₁) + κ) := by
      have := mul_le_mul_of_nonneg_left hu0x r.β_pos.le; linarith
    have hL : Real.exp (κ * s) * (r.d⁻¹ * (r.β * W1p.value (u 0 s) x - (r.η₂ + r.σ + r.γ₁) + κ) *
        W1p.value (u 1 s) x) ≤ 0 := by
      have hneg : r.d⁻¹ * (r.β * W1p.value (u 0 s) x - (r.η₂ + r.σ + r.γ₁) + κ) *
          W1p.value (u 1 s) x =
          -(r.d⁻¹ * (-(r.β * W1p.value (u 0 s) x - (r.η₂ + r.σ + r.γ₁) + κ)) *
            W1p.value (u 1 s) x) := by ring
      rw [hneg]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg (inv_pos.mpr r.d_pos).le hcoeff) hu1x))
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hu1x) hL
  have hint_le : ∫ s in (0 : ℝ)..t, ⟪H s, W1p.value (Real.exp (κ * s) • u 1 s)⟫_ℝ ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
    exact integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right
      (by linarith)) hH_ae)
  have hgrad_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖W1p.gradient (Real.exp (κ * s) • u 1 s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg _
  change (r.d⁻¹ / 2) * ‖W1p.value (Real.exp (κ * t) • u 1 t)‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ‖W1p.gradient (Real.exp (κ * s) • u 1 s)‖ ^ 2 =
    (r.d⁻¹ / 2) * ‖W1p.value (Wkp.firstOrder 1 (ψ₀ 1))‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ⟪H s, W1p.value (Real.exp (κ * s) • u 1 s)⟫_ℝ at hen
  have hsq : ‖W1p.value (Real.exp (κ * t) • u 1 t)‖ ^ 2 ≤
      ‖W1p.value (Wkp.firstOrder 1 (ψ₀ 1))‖ ^ 2 := by
    have hd_pos := r.d_pos
    have hm := mul_le_mul_of_nonneg_left (by linarith :
      (r.d⁻¹ / 2) * ‖W1p.value (Real.exp (κ * t) • u 1 t)‖ ^ 2 ≤
        (r.d⁻¹ / 2) * ‖W1p.value (Wkp.firstOrder 1 (ψ₀ 1))‖ ^ 2) (by positivity : 0 ≤ 2 * r.d)
    have hd0 : r.d ≠ 0 := hd_pos.ne'
    calc ‖W1p.value (Real.exp (κ * t) • u 1 t)‖ ^ 2
        = (2 * r.d) * ((r.d⁻¹ / 2) * ‖W1p.value (Real.exp (κ * t) • u 1 t)‖ ^ 2) := by
          field_simp
      _ ≤ (2 * r.d) * ((r.d⁻¹ / 2) * ‖W1p.value (Wkp.firstOrder 1 (ψ₀ 1))‖ ^ 2) := hm
      _ = ‖W1p.value (Wkp.firstOrder 1 (ψ₀ 1))‖ ^ 2 := by field_simp
  have hnorm : Real.exp (κ * t) * ‖W1p.value (u 1 t)‖ ≤
      ‖W1p.value (Wkp.firstOrder 1 (ψ₀ 1))‖ := by
    have h1 : ‖W1p.value (Real.exp (κ * t) • u 1 t)‖ =
        Real.exp (κ * t) * ‖W1p.value (u 1 t)‖ := by
      rw [hv_val t, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← h1, ← Real.sqrt_sq (norm_nonneg (W1p.value (Real.exp (κ * t) • u 1 t)))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos (-κ * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show -κ * t + κ * t = 0 by ring, Real.exp_zero, one_mul]
    at hmul

private lemma drugFree_l2_bound_and_tendsto
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1) :
    ∃ (δ₀ C_unif : ℝ), 0 < δ₀ ∧ 0 < C_unif ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ (ψ₀ : Fin 4 → Wkp volume 𝒰 2 2) (u : Fin 4 → ℝ → W1p volume 𝒰 2),
          (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
            (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
          h2EquilibriumDist 𝒰 h𝒰.isBounded 4 ψ₀ (drugFreeEquilibrium r) < δ →
          IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
            (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
          (∀ t : ℝ, 0 ≤ t →
            l2EquilibriumDist 𝒰 h𝒰.isBounded 4 (fun i ↦ W1p.value (u i t))
              (drugFreeEquilibrium r) ≤ C_unif * δ) ∧
          Tendsto (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 4
            (fun i ↦ W1p.value (u i t)) (drugFreeEquilibrium r)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨C_H2, hCH2_pos, hSob⟩ := exists_ae_abs_le_of_wkp_two_dim2 h𝒰
  have ha_pos : 0 < r.η₂ + r.σ + r.γ₁ := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  have h1R0 : 0 < 1 - basicReproductionNumber r := sub_pos.mpr hR0
  let δ_S : ℝ := (r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r) / (2 * r.β)
  let κ : ℝ := (r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r) / 2
  have hδS_pos : 0 < δ_S := div_pos (mul_pos ha_pos h1R0) (mul_pos two_pos r.β_pos)
  have hκ_pos : 0 < κ := half_pos (mul_pos ha_pos h1R0)
  let K_unif : ℝ := r.Λ / schrMinDeathRate r + 4 * C_H2
  have hK_pos : 0 < K_unif := by
    have := div_pos r.Λ_pos (schrMinDeathRate_pos r); positivity
  let C₀ : ℝ := Real.sqrt (1 + r.η₁⁻¹ ^ 2 * (r.β * K_unif) ^ 2)
  let C₂ : ℝ := Real.sqrt (1 + (r.η₃ + r.γ₂)⁻¹ ^ 2 * r.σ ^ 2)
  let C₃ : ℝ := Real.sqrt (1 + r.η₄⁻¹ ^ 2 * (r.γ₁ + r.γ₂ * C₂) ^ 2)
  let C_unif : ℝ := Real.sqrt (C₀ ^ 2 + 1 + C₂ ^ 2 + C₃ ^ 2)
  let δ₀ : ℝ := min 1 (δ_S / C_H2)
  refine ⟨δ₀, C_unif, lt_min zero_lt_one (div_pos hδS_pos hCH2_pos),
    Real.sqrt_pos.mpr (by positivity), fun {δ} hδ_pos hδ_le ψ₀ u hψ₀ hdist hu ↦ ?_⟩
  have hδ_le1 : δ ≤ 1 := hδ_le.trans (min_le_left _ _)
  have hCH2_δ : C_H2 * δ ≤ δ_S := by
    have h1 := hδ_le.trans (min_le_right _ _)
    rwa [le_div_iff₀' hCH2_pos] at h1
  obtain ⟨_, hl2_init, hlinf_init⟩ :=
    initial_linfty_and_l2_of_h2EquilibriumDist_lt h𝒰 hCH2_pos hSob hdist
  have hΛ_le : r.Λ / r.η₁ ≤ r.Λ / schrMinDeathRate r :=
    div_le_div_of_nonneg_left r.Λ_pos.le (schrMinDeathRate_pos r)
      (by rw [schrMinDeathRate_def]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hsum₀ : (fun x ↦ ∑ i : Fin 4, (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      ≤ᵐ[μ] fun _ ↦ r.Λ / schrMinDeathRate r + 4 * C_H2 := by
    filter_upwards [ae_all_iff.mpr hlinf_init] with x hx
    have hbd : ∀ i : Fin 4, Wkp.value 2 (ψ₀ i) x ≤ drugFreeEquilibrium r i + C_H2 * δ :=
      fun i ↦ by linarith [(abs_le.mp (hx i)).2]
    rw [Fin.sum_univ_four]
    have h0 := hbd 0; have h1 := hbd 1; have h2 := hbd 2; have h3 := hbd 3
    simp only [drugFreeEquilibrium_zero, drugFreeEquilibrium_one, drugFreeEquilibrium_two,
      drugFreeEquilibrium_three, zero_add] at h0 h1 h2 h3
    have hc4 : 4 * C_H2 * δ ≤ 4 * C_H2 :=
      (mul_le_mul_of_nonneg_left hδ_le1 (by positivity : 0 ≤ 4 * C_H2)).trans_eq (mul_one _)
    linarith
  have hinv := nonneg_and_sum_le_of_isGlobalStrongSCHRSolution r h𝒰
    (by positivity : 0 ≤ 4 * C_H2) hψ₀ hsum₀ (isGlobalStrongSCHRSolution_iff.mpr hu)
  have hbds_unif : ∀ t : ℝ, 0 ≤ t → ∀ j : Fin 4, ∀ᵐ x ∂μ,
      0 ≤ W1p.value (u j t) x ∧ W1p.value (u j t) x ≤ K_unif := fun t ht j ↦ by
    filter_upwards [ae_all_iff.mpr (hinv t ht).1, (hinv t ht).2] with x hnnx hsumx
    refine ⟨hnnx j, ?_⟩
    have h1 := Finset.single_le_sum (fun k _ ↦ hnnx k) (Finset.mem_univ j)
    have he : 4 * C_H2 * Real.exp (-schrMinDeathRate r * t) ≤ 4 * C_H2 := by
      have he1 : Real.exp (-schrMinDeathRate r * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [(schrMinDeathRate_pos r).le])
      simpa using mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 4 * C_H2)
    dsimp only [K_unif]; linarith
  have hu0_le : ∀ t : ℝ, 0 ≤ t →
      (W1p.value (u 0 t) : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[μ] fun _ ↦ r.Λ / r.η₁ + δ_S := by
    intro t ht
    let b : ℝ := t + 1
    have hb : 0 < b := by linarith
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu b hb
    obtain ⟨h_f, _, _, hsol, hF, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hs
    have hinit0 : (W1p.value (Wkp.firstOrder 1 (ψ₀ 0)) : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[μ]
        fun _ ↦ r.Λ / r.η₁ + C_H2 * δ := by
      rw [Wkp.value_firstOrder 1]
      filter_upwards [hlinf_init 0] with x hx
      rw [drugFreeEquilibrium_zero] at hx; linarith [(abs_le.mp hx).2]
    have hforce0 : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
        (h_f 0 s : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[μ]
          fun x ↦ r.Λ - r.η₁ * W1p.value (u 0 s) x := by
      filter_upwards [hF 0, ae_restrict_mem measurableSet_Ioo] with s hs_F hs_oo
      filter_upwards [hs_F, (hinv s hs_oo.1.le).1 0, (hinv s hs_oo.1.le).1 1] with x hx h0 h1
      rw [hx, schrReaction_zero]
      linarith [mul_nonneg (mul_nonneg r.β_pos.le h0) h1]
    have hcmp := ae_le_const_add_exp_of_linear_reaction h𝒰.isBounded hb.le r.d_pos r.η₁_pos
      (hsol 0) hinit0 hforce0 ⟨ht, by linarith⟩
    filter_upwards [hcmp] with x hx
    have he : C_H2 * δ * Real.exp (-r.η₁ * t) ≤ C_H2 * δ := by
      have he1 : Real.exp (-r.η₁ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [r.η₁_pos.le])
      simpa using mul_le_mul_of_nonneg_left he1 (mul_nonneg hCH2_pos.le hδ_pos.le)
    linarith
  have hu1_le := drugFree_u1_exp_decay h𝒰 hR0 hu (fun t ht ↦ (hinv t ht).1) hu0_le rfl
  have hw1_init : ‖W1p.value (Wkp.firstOrder 1 (ψ₀ 1))‖ < δ := by
    have h := hl2_init 1
    rwa [drugFreeEquilibrium_one, w1p_const_zero_eq, sub_zero] at h
  have hu1_unif : ∀ t : ℝ, 0 ≤ t → ‖W1p.value (u 1 t)‖ ≤ δ := fun t ht ↦ by
    have he : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hκ_pos.le])
    exact (hu1_le t ht).trans
      (((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (one_mul _)).trans hw1_init.le)
  have hu1_tendsto : Tendsto (fun t ↦ ‖W1p.value (u 1 t)‖) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t ↦ Real.exp (-κ * t) * ‖W1p.value (Wkp.firstOrder 1 (ψ₀ 1))‖)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, zero_mul] using (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hκ_pos))).mul_const _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ hu1_le t ht)
  let w : Fin 4 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (drugFreeEquilibrium r i)
  let w0 : Fin 4 → W1p volume 𝒰 2 :=
    fun i ↦ Wkp.firstOrder 1 (ψ₀ i) - W1p.const (drugFreeEquilibrium r i)
  have hw0_norm : ∀ i, ‖W1p.value (w0 i)‖ ≤ δ := fun i ↦ (hl2_init i).le
  have hg0_mem_pt : ∀ t : ℝ,
      MemLp (fun x ↦ -(r.β * (min (max (W1p.value (u 0 t) x) 0) K_unif) *
        W1p.value (u 1 t) x)) 2 μ := fun t ↦ by
    have hmeas_cl : AEStronglyMeasurable
        (fun x ↦ min (max (W1p.value (u 0 t) x) 0) K_unif) μ :=
      ((Lp.aestronglyMeasurable (W1p.value (u 0 t))).sup aestronglyMeasurable_const).inf
        aestronglyMeasurable_const
    have hmeas : AEStronglyMeasurable
        (fun x ↦ -(r.β * (min (max (W1p.value (u 0 t) x) 0) K_unif) *
          W1p.value (u 1 t) x)) μ :=
      ((hmeas_cl.const_mul r.β).mul (Lp.aestronglyMeasurable (W1p.value (u 1 t)))).neg
    refine ((Lp.memLp (W1p.value (u 1 t))).const_mul (r.β * K_unif)).mono hmeas ?_
    filter_upwards with x
    have hcl_nn : 0 ≤ min (max (W1p.value (u 0 t) x) 0) K_unif :=
      le_min (le_max_right _ _) hK_pos.le
    have hcl_le : min (max (W1p.value (u 0 t) x) 0) K_unif ≤ K_unif := min_le_right _ _
    simp only [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos r.β_pos, abs_of_nonneg hcl_nn,
      abs_of_nonneg hK_pos.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcl_le r.β_pos.le) (abs_nonneg _)
  let g₀ : ℝ → SpatialL2 𝒰 := fun t ↦ (hg0_mem_pt t).toLp _
  have hg₀_bd : ∀ t : ℝ, 0 ≤ t → ‖g₀ t‖ ≤ r.β * K_unif * ‖W1p.value (u 1 t)‖ := fun t _ ↦ by
    calc ‖(hg0_mem_pt t).toLp _‖
        ≤ ‖(r.β * K_unif) • W1p.value (u 1 t)‖ := by
          refine Lp.norm_le_norm_of_ae_le ?_
          filter_upwards [(hg0_mem_pt t).coeFn_toLp,
            Lp.coeFn_smul (r.β * K_unif) (W1p.value (u 1 t))] with x hx1 hx2
          have hcl_nn : 0 ≤ min (max (W1p.value (u 0 t) x) 0) K_unif :=
            le_min (le_max_right _ _) hK_pos.le
          have hcl_le : min (max (W1p.value (u 0 t) x) 0) K_unif ≤ K_unif := min_le_right _ _
          rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
            abs_mul, abs_mul, abs_of_pos r.β_pos, abs_of_nonneg hcl_nn, abs_mul,
            abs_of_nonneg (mul_nonneg r.β_pos.le hK_pos.le)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcl_le r.β_pos.le)
            (abs_nonneg _)
      _ = r.β * K_unif * ‖W1p.value (u 1 t)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg r.β_pos.le hK_pos.le)]
  have hg₀_unif : ∀ t : ℝ, 0 ≤ t → ‖g₀ t‖ ≤ r.β * K_unif * δ := fun t ht ↦
    (hg₀_bd t ht).trans (mul_le_mul_of_nonneg_left (hu1_unif t ht)
      (mul_nonneg r.β_pos.le hK_pos.le))
  have hg₀_tendsto : Tendsto (fun t ↦ ‖g₀ t‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hu1_tendsto.const_mul (r.β * K_unif))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ hg₀_bd t ht)
  have hsol₀_pair : ∀ b : ℝ, 0 < b → MemLp g₀ 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (w0 0)
        (fun s ↦ r.d⁻¹ • (-(r.η₁ • W1p.value (w 0 s)) + g₀ s)) (w 0) w' := fun b hb ↦ by
    refine damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 0 (drugFreeEquilibrium r 0) r.η₁
      g₀ hb ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs_oo
    filter_upwards [(hg0_mem_pt s).coeFn_toLp, hbds_unif s hs_oo.1.le 0] with x hg hx0
    have hmax : max (W1p.value (u 0 s) x) 0 = W1p.value (u 0 s) x := max_eq_left hx0.1
    have hcl : min (max (W1p.value (u 0 s) x) 0) K_unif = W1p.value (u 0 s) x := by
      rw [hmax]; exact min_eq_left hx0.2
    rw [hg, hcl, schrReaction_zero, drugFreeEquilibrium_zero]
    have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'; field_simp; ring
  obtain ⟨hw0_bd, hw0_tend⟩ := damped_parabolic_uniform_bound_and_tendsto r.d_pos r.η₁_pos
    (mul_nonneg (mul_nonneg r.β_pos.le hK_pos.le) hδ_pos.le) (fun b hb ↦ (hsol₀_pair b hb).2)
    (fun b hb ↦ (hsol₀_pair b hb).1) hg₀_unif hg₀_tendsto
  let g₂ : ℝ → SpatialL2 𝒰 := fun s ↦ r.σ • W1p.value (u 1 s)
  have hg₂_bd : ∀ s : ℝ, 0 ≤ s → ‖g₂ s‖ ≤ r.σ * δ := fun s hs ↦ by
    dsimp only [g₂]; rw [norm_smul, Real.norm_of_nonneg r.σ_pos.le]
    exact mul_le_mul_of_nonneg_left (hu1_unif s hs) r.σ_pos.le
  have hg₂_tend : Tendsto (fun t ↦ ‖g₂ t‖) atTop (𝓝 0) := by
    have heq : (fun t ↦ ‖g₂ t‖) = fun t ↦ r.σ * ‖W1p.value (u 1 t)‖ := funext fun t ↦ by
      dsimp only [g₂]; rw [norm_smul, Real.norm_of_nonneg r.σ_pos.le]
    rw [heq]; simpa using hu1_tendsto.const_mul r.σ
  have hsol₂_pair : ∀ b : ℝ, 0 < b → MemLp g₂ 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (w0 2)
        (fun s ↦ r.d⁻¹ • (-((r.η₃ + r.γ₂) • W1p.value (w 2 s)) + g₂ s)) (w 2) w' :=
    fun b hb ↦ by
    refine damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 2 (drugFreeEquilibrium r 2)
      (r.η₃ + r.γ₂) g₂ hb ?_
    filter_upwards with s
    filter_upwards [Lp.coeFn_smul r.σ (W1p.value (u 1 s))] with x hsm
    change (g₂ s : EuclideanSpace ℝ (Fin 2) → ℝ) x = _ at hsm
    rw [hsm, Pi.smul_apply, smul_eq_mul, schrReaction_two, drugFreeEquilibrium_two]; ring
  obtain ⟨hw2_bd, hw2_tend⟩ := damped_parabolic_uniform_bound_and_tendsto r.d_pos
    (by linarith [r.η₃_pos, r.γ₂_pos]) (mul_nonneg r.σ_pos.le hδ_pos.le)
    (fun b hb ↦ (hsol₂_pair b hb).2) (fun b hb ↦ (hsol₂_pair b hb).1) hg₂_bd hg₂_tend
  have hu2_unif : ∀ t : ℝ, 0 ≤ t → ‖W1p.value (w 2 t)‖ ≤ C₂ * δ := fun t ht ↦ by
    have h1 := hw2_bd t ht
    have hw2_sq : ‖W1p.value (w0 2)‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw0_norm 2) 2
    have hC2_sq : C₂ ^ 2 = 1 + (r.η₃ + r.γ₂)⁻¹ ^ 2 * r.σ ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : ‖W1p.value (w0 2)‖ ^ 2 + (r.η₃ + r.γ₂)⁻¹ ^ 2 * (r.σ * δ) ^ 2 ≤ (C₂ * δ) ^ 2 := by
      calc ‖W1p.value (w0 2)‖ ^ 2 + (r.η₃ + r.γ₂)⁻¹ ^ 2 * (r.σ * δ) ^ 2
          ≤ δ ^ 2 + (r.η₃ + r.γ₂)⁻¹ ^ 2 * (r.σ * δ) ^ 2 := add_le_add_left hw2_sq _
        _ = (1 + (r.η₃ + r.γ₂)⁻¹ ^ 2 * r.σ ^ 2) * δ ^ 2 := by ring
        _ = (C₂ * δ) ^ 2 := by rw [← hC2_sq]; ring
    rw [← Real.sqrt_sq (norm_nonneg (W1p.value (w 2 t)))]
    exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hδ_pos.le))
  let g₃ : ℝ → SpatialL2 𝒰 := fun s ↦ r.γ₁ • W1p.value (u 1 s) + r.γ₂ • W1p.value (w 2 s)
  have hg₃_bd : ∀ s : ℝ, 0 ≤ s → ‖g₃ s‖ ≤ (r.γ₁ + r.γ₂ * C₂) * δ := fun s hs ↦ by
    dsimp only [g₃]
    calc ‖r.γ₁ • W1p.value (u 1 s) + r.γ₂ • W1p.value (w 2 s)‖
        ≤ ‖r.γ₁ • W1p.value (u 1 s)‖ + ‖r.γ₂ • W1p.value (w 2 s)‖ := norm_add_le _ _
      _ = r.γ₁ * ‖W1p.value (u 1 s)‖ + r.γ₂ * ‖W1p.value (w 2 s)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg r.γ₁_pos.le,
            Real.norm_of_nonneg r.γ₂_pos.le]
      _ ≤ r.γ₁ * δ + r.γ₂ * (C₂ * δ) :=
          add_le_add (mul_le_mul_of_nonneg_left (hu1_unif s hs) r.γ₁_pos.le)
            (mul_le_mul_of_nonneg_left (hu2_unif s hs) r.γ₂_pos.le)
      _ = (r.γ₁ + r.γ₂ * C₂) * δ := by ring
  have hg₃_tend : Tendsto (fun t ↦ ‖g₃ t‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hu1_tendsto.const_mul r.γ₁).add (hw2_tend.const_mul r.γ₂))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ↦ (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg r.γ₁_pos.le,
          Real.norm_of_nonneg r.γ₂_pos.le]))
  have hsol₃_pair : ∀ b : ℝ, 0 < b → MemLp g₃ 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (w0 3)
        (fun s ↦ r.d⁻¹ • (-(r.η₄ • W1p.value (w 3 s)) + g₃ s)) (w 3) w' := fun b hb ↦ by
    refine damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 3 (drugFreeEquilibrium r 3) r.η₄
      g₃ hb ?_
    filter_upwards with s
    have hw2 : w 2 s = u 2 s := by
      dsimp only [w]; rw [drugFreeEquilibrium_two, w1p_const_zero_eq, sub_zero]
    filter_upwards [Lp.coeFn_add (r.γ₁ • W1p.value (u 1 s)) (r.γ₂ • W1p.value (w 2 s)),
      Lp.coeFn_smul r.γ₁ (W1p.value (u 1 s)), Lp.coeFn_smul r.γ₂ (W1p.value (w 2 s))]
      with x ha3 hsm1 hsm2
    change (g₃ s : EuclideanSpace ℝ (Fin 2) → ℝ) x = _ at ha3
    rw [ha3, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hw2, schrReaction_three, drugFreeEquilibrium_three]
    ring
  have hC2_nn : 0 ≤ r.γ₁ + r.γ₂ * C₂ := by
    have hγ1 := r.γ₁_pos.le
    have hγ2 := r.γ₂_pos.le
    have hC2' : 0 ≤ C₂ := Real.sqrt_nonneg _
    positivity
  obtain ⟨hw3_bd, hw3_tend⟩ := damped_parabolic_uniform_bound_and_tendsto r.d_pos r.η₄_pos
    (mul_nonneg hC2_nn hδ_pos.le)
    (fun b hb ↦ (hsol₃_pair b hb).2) (fun b hb ↦ (hsol₃_pair b hb).1) hg₃_bd hg₃_tend
  have hdist_eq : ∀ t : ℝ,
      l2EquilibriumDist 𝒰 h𝒰.isBounded 4 (fun i ↦ W1p.value (u i t)) (drugFreeEquilibrium r) =
        Real.sqrt (∑ i : Fin 4, ‖W1p.value (w i t)‖ ^ 2) := fun t ↦ by
    rw [l2EquilibriumDist_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    rw [w1p_value_sub_const_eq]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [hdist_eq t, Fin.sum_univ_four]
    have h0 : ‖W1p.value (w 0 t)‖ ^ 2 ≤ C₀ ^ 2 * δ ^ 2 := by
      have hC0_sq : C₀ ^ 2 = 1 + r.η₁⁻¹ ^ 2 * (r.β * K_unif) ^ 2 := Real.sq_sqrt (by positivity)
      have hw0_sq : ‖W1p.value (w0 0)‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hw0_norm 0) 2
      have hbd := hw0_bd t ht
      calc ‖W1p.value (w 0 t)‖ ^ 2
          ≤ δ ^ 2 + r.η₁⁻¹ ^ 2 * (r.β * K_unif * δ) ^ 2 := by linarith
        _ = (1 + r.η₁⁻¹ ^ 2 * (r.β * K_unif) ^ 2) * δ ^ 2 := by ring
        _ = C₀ ^ 2 * δ ^ 2 := by rw [hC0_sq]
    have h1 : ‖W1p.value (w 1 t)‖ ^ 2 ≤ 1 * δ ^ 2 := by
      have hw1 : w 1 t = u 1 t := by
        dsimp only [w]; rw [drugFreeEquilibrium_one, w1p_const_zero_eq, sub_zero]
      rw [hw1, one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (hu1_unif t ht) 2
    have h2 : ‖W1p.value (w 2 t)‖ ^ 2 ≤ C₂ ^ 2 * δ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hu2_unif t ht) 2
      linarith [show (C₂ * δ) ^ 2 = C₂ ^ 2 * δ ^ 2 by ring]
    have h3 : ‖W1p.value (w 3 t)‖ ^ 2 ≤ C₃ ^ 2 * δ ^ 2 := by
      have hC3_sq : C₃ ^ 2 = 1 + r.η₄⁻¹ ^ 2 * (r.γ₁ + r.γ₂ * C₂) ^ 2 := Real.sq_sqrt (by positivity)
      have hw3_sq : ‖W1p.value (w0 3)‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hw0_norm 3) 2
      have hbd := hw3_bd t ht
      calc ‖W1p.value (w 3 t)‖ ^ 2
          ≤ δ ^ 2 + r.η₄⁻¹ ^ 2 * ((r.γ₁ + r.γ₂ * C₂) * δ) ^ 2 := by linarith
        _ = (1 + r.η₄⁻¹ ^ 2 * (r.γ₁ + r.γ₂ * C₂) ^ 2) * δ ^ 2 := by ring
        _ = C₃ ^ 2 * δ ^ 2 := by rw [hC3_sq]
    have hCunif_sq : C_unif ^ 2 = C₀ ^ 2 + 1 + C₂ ^ 2 + C₃ ^ 2 := Real.sq_sqrt (by positivity)
    have hsum_le : ‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2 +
        ‖W1p.value (w 2 t)‖ ^ 2 + ‖W1p.value (w 3 t)‖ ^ 2 ≤ (C_unif * δ) ^ 2 := by
      calc _ ≤ C₀ ^ 2 * δ ^ 2 + 1 * δ ^ 2 + C₂ ^ 2 * δ ^ 2 + C₃ ^ 2 * δ ^ 2 := by linarith
        _ = (C₀ ^ 2 + 1 + C₂ ^ 2 + C₃ ^ 2) * δ ^ 2 := by ring
        _ = (C_unif * δ) ^ 2 := by rw [← hCunif_sq]; ring
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hδ_pos.le))
  · simp_rw [hdist_eq, Fin.sum_univ_four]
    have hw1_tend : Tendsto (fun t ↦ ‖W1p.value (w 1 t)‖) atTop (𝓝 0) := by
      have heq : (fun t ↦ ‖W1p.value (w 1 t)‖) = fun t ↦ ‖W1p.value (u 1 t)‖ := funext fun t ↦ by
        dsimp only [w]; rw [drugFreeEquilibrium_one, w1p_const_zero_eq, sub_zero]
      rwa [heq]
    have hsum_tend : Tendsto (fun t ↦ ‖W1p.value (w 0 t)‖ ^ 2 + ‖W1p.value (w 1 t)‖ ^ 2 +
        ‖W1p.value (w 2 t)‖ ^ 2 + ‖W1p.value (w 3 t)‖ ^ 2) atTop (𝓝 0) := by
      have hz : ((0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 : ℝ) = 0 := by norm_num
      rw [← hz]
      exact (((hw0_tend.pow 2).add (hw1_tend.pow 2)).add (hw2_tend.pow 2)).add (hw3_tend.pow 2)
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsum_tend

/-- Subcritical `(L²(𝒰))⁴` Lyapunov stability of the drug-free equilibrium `E_f` when `R₀ < 1`. -/
theorem isLyapunovStableL2_drugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1) :
    IsLyapunovStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r) (drugFreeEquilibrium r) := by
  obtain ⟨δ₀, C_unif, hδ₀, hC, hspec⟩ := drugFree_l2_bound_and_tendsto h𝒰 r hR0
  rw [isLyapunovStableL2_iff]
  intro ε hε
  let δ : ℝ := min δ₀ (ε / (2 * C_unif))
  have hδ_pos : 0 < δ := lt_min hδ₀ (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun ψ₀ u hψ₀ hdist hu t ht ↦ ?_⟩
  have h1 := (hspec hδ_pos (min_le_left _ _) ψ₀ u hψ₀ hdist hu).1 t ht
  have h2 : C_unif * δ ≤ ε / 2 := by
    have hm := mul_le_mul_of_nonneg_left (min_le_right δ₀ (ε / (2 * C_unif))) hC.le
    calc C_unif * δ ≤ C_unif * (ε / (2 * C_unif)) := hm
      _ = ε / 2 := by field_simp [hC.ne']
  linarith

/-- Subcritical `(L²(𝒰))⁴` local asymptotic stability of the drug-free equilibrium `E_f` when
`R₀ < 1`. -/
theorem isLocallyAsymptoticallyStableL2_drugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1) :
    IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
      (drugFreeEquilibrium r) := by
  obtain ⟨δ₀, _, hδ₀, _, hspec⟩ := drugFree_l2_bound_and_tendsto h𝒰 r hR0
  rw [isLocallyAsymptoticallyStableL2_iff]
  exact ⟨isLyapunovStableL2_drugFree_of_lt_one h𝒰 r hR0, δ₀, hδ₀,
    fun ψ₀ u hψ₀ hdist hu ↦ (hspec hδ₀ le_rfl ψ₀ u hψ₀ hdist hu).2⟩

end Papers.arxiv_2405_15532
