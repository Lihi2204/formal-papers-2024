/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Camper, "A Szeg\H{o} Limit Theorem
   for Radially-Compressed Toeplitz Operators", arXiv:2412.00612v1,
   https://arxiv.org/abs/2412.00612. Original paper copyright (c) 2024 Trevor Camper, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2412_00612.SpecialWeights
public import Papers.arxiv_2412_00612.SzegoLimit

/-!
# Bergman and Segal–Bargmann–Fock Applications of the Radially-Compressed Szegő Limit Theorem

This module proves Section 4 of `arXiv:2412.00612v1`, instantiating Theorem 3.4 and Corollary 3.5
on the Bergman space `A²(𝔻)` (`bergmanWeight`, Corollaries 4.1–4.2 and the radial argument
equidistribution example) and the Segal–Bargmann–Fock space `ℱ²(ℂ)` (`fockWeight`, Corollaries
4.3–4.4), together with non-vacuity checks verifying that all main theorem hypotheses hold jointly
on genuine domain objects.

## Main declarations

- `Papers.arxiv_2412_00612.bergman_szego_limit`: Corollary 4.1 (repaired Bergman Szegő limit).
- `Papers.arxiv_2412_00612.bergman_spectralDensity_Ioo`: Corollary 4.2 (open-interval Bergman
  spectral density).
- `Papers.arxiv_2412_00612.bergman_spectralDensity_Icc`: Corollary 4.2 (repaired closed-interval
  Bergman spectral density under zero endpoint measure and radial limit).
- `Papers.arxiv_2412_00612.radialArgSymbol_spectralDensity`: spectral equidistribution of
  `σ(z) = ‖z‖ * arg(z)` on `(-π, π)`.
- `Papers.arxiv_2412_00612.fock_szego_limit`: Corollary 4.3 (repaired Fock Szegő limit).
- `Papers.arxiv_2412_00612.fock_spectralDensity_Ioo`: Corollary 4.4 (Fock spectral density).

## Source correspondence

- `main.tex` (`arXiv:2412.00612v1`, Section 4.1 lines 530–545,
  Section 4.2 lines 546–572).

## Formalization notes

- Corollary 4.1 (`main.tex` lines 533–535) writes `[-\inf σ, \sup σ]` instead of `[inf σ, sup σ]`
  and omits the `(N + 1)⁻¹` trace normalization factor.
- Corollary 4.2 (`main.tex` lines 540–542) omits the radial limit assumption and the zero-measure
  endpoint hypothesis `|σ̃⁻¹({α, β})| = 0` needed for the closed interval `[α, β]`.
- Corollary 4.3 (`main.tex` lines 561–563) omits `(N + 1)⁻¹` and writes `𝔻` instead of `ℂ` (also in
  Corollary 4.4, line 568); Corollary 4.4 (`main.tex` lines 567–571) also omits the endpoint
  null-measure hypothesis `|σ̃⁻¹({α, β})| = 0`, which `fock_spectralDensity_Ioo` restores.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Topology InnerProductSpace ComplexConjugate

open AddCircle Filter MeasureTheory Set Matrix

namespace Papers.arxiv_2412_00612

local instance instFactTwoPiPos''''' : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 4.1: The Bergman Space `A²(𝔻)` -/

/-- Corollary 4.1 of `arXiv:2412.00612` (repaired normalization and domain interval): for a
bounded measurable real symbol `σ : ℂ → ℝ` with `a ≤ σ z ≤ b` on `𝔻(0, 1)` and radial limit `σ̃`,
and any `ψ : ℝ → ℂ` continuous on `[a, b]`,
`lim_{N → ∞} (N + 1)⁻¹ tr(ψ(P_N T_σ P_N)) = ∫_0^{2π} ψ(σ̃(θ)) dθ/(2π)` in `A²(𝔻)`. -/
theorem bergman_szego_limit
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {a b : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_Icc : ∀ z : ℂ, ‖z‖ < 1 → σ z ∈ Icc a b)
    (hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc a b)
    (hlim : HasRadialLimit 1 σ σtilde)
    {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Icc a b)) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace
        (hermitianMatrixCfc (bergmanWeight.isHermitian_compressedToeplitzMatrix σ N) ψ))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π), ψ (σtilde θ) ∂(haarAddCircle (T := 2 * π)))) := by
  refine bergmanWeight.tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz
    bergmanWeight_hasMomentRatioLimit hσ_meas hσtilde_meas (fun z hz ↦ ?_)
    hσtilde_Icc (by simpa [bergmanWeight_radius] using hlim) hψ
  rw [bergmanWeight_radius, ENNReal.ofReal_lt_one] at hz
  exact hσ_Icc z hz

/-- Corollary 4.2 of `arXiv:2412.00612` (open-interval form): spectral density on `(α, β)` in
the Bergman space `A²(𝔻)` under `HasRadialLimit` and zero endpoint boundary measure. -/
theorem bergman_spectralDensity_Ioo
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {a b α β : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_Icc : ∀ z : ℂ, ‖z‖ < 1 → σ z ∈ Icc a b)
    (hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc a b)
    (hlim : HasRadialLimit 1 σ σtilde)
    (hαβ : α < β)
    (hnull_α : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = α} = 0)
    (hnull_β : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = β} = 0) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α < (bergmanWeight.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
        (bergmanWeight.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j < β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop
      (𝓝 ((haarAddCircle (T := 2 * π)).real
        {θ : AddCircle (2 * π) | α < σtilde θ ∧ σtilde θ < β})) := by
  refine bergmanWeight.tendsto_spectralDensity_compressedToeplitz_Ioo
    bergmanWeight_hasMomentRatioLimit hσ_meas hσtilde_meas (fun z hz ↦ ?_)
    hσtilde_Icc (by simpa [bergmanWeight_radius] using hlim) hαβ hnull_α hnull_β
  rw [bergmanWeight_radius, ENNReal.ofReal_lt_one] at hz
  exact hσ_Icc z hz

/-- Corollary 4.2 of `arXiv:2412.00612` (repaired closed-interval form): spectral density on
`[α, β]` in the Bergman space `A²(𝔻)` under `HasRadialLimit` and zero endpoint boundary measure. -/
theorem bergman_spectralDensity_Icc
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {a b α β : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_Icc : ∀ z : ℂ, ‖z‖ < 1 → σ z ∈ Icc a b)
    (hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc a b)
    (hlim : HasRadialLimit 1 σ σtilde)
    (hαβ : α < β)
    (hnull_α : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = α} = 0)
    (hnull_β : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = β} = 0) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α ≤ (bergmanWeight.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
        (bergmanWeight.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ≤ β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop
      (𝓝 ((haarAddCircle (T := 2 * π)).real
        {θ : AddCircle (2 * π) | α ≤ σtilde θ ∧ σtilde θ ≤ β})) := by
  refine bergmanWeight.tendsto_spectralDensity_compressedToeplitz_Icc
    bergmanWeight_hasMomentRatioLimit hσ_meas hσtilde_meas (fun z hz ↦ ?_)
    hσtilde_Icc (by simpa [bergmanWeight_radius] using hlim) hαβ hnull_α hnull_β
  rw [bergmanWeight_radius, ENNReal.ofReal_lt_one] at hz
  exact hσ_Icc z hz

private lemma haarAddCircle_real_equivIoc_eq_zero (γ : ℝ) :
    (haarAddCircle (T := 2 * π)).real
      {θ : AddCircle (2 * π) | (AddCircle.equivIoc (2 * π) (-π) θ : ℝ) = γ} = 0 := by
  let S : Set (AddCircle (2 * π)) :=
    {θ : AddCircle (2 * π) | (AddCircle.equivIoc (2 * π) (-π) θ : ℝ) = γ}
  change (haarAddCircle (T := 2 * π)).real S = 0
  have hmeas_eq : Measurable (fun θ : AddCircle (2 * π) ↦
      (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)) :=
    continuous_subtype_val.measurable.comp
      (AddCircle.measurableEquivIoc (T := 2 * π) (-π)).measurable
  have hS_meas : MeasurableSet S := hmeas_eq (measurableSet_singleton γ)
  rw [← integral_indicator_one hS_meas, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) (-π)]
  have hpi : -π + 2 * π = π := by ring
  rw [hpi, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hcongr : EqOn (fun t : ℝ ↦ S.indicator (1 : AddCircle (2 * π) → ℝ) (t : AddCircle (2 * π)))
      (({γ} : Set ℝ).indicator (1 : ℝ → ℝ)) (Ioc (-π) π) := by
    intro t ht
    have ht' : t ∈ Ioc (-π) (-π + 2 * π) := by rwa [hpi]
    have heq : (AddCircle.equivIoc (2 * π) (-π) (t : AddCircle (2 * π)) : ℝ) = t :=
      congr_arg Subtype.val (AddCircle.equivIoc_coe_eq (p := 2 * π) (a := -π) ht')
    by_cases htg : t = γ
    · have hS : (t : AddCircle (2 * π)) ∈ S := by
        simp only [S, mem_ofPred_eq]
        rw [heq, htg]
      dsimp only
      rw [indicator_of_mem hS, indicator_of_mem (Set.mem_singleton_iff.mpr htg)]
      rfl
    · have hS : (t : AddCircle (2 * π)) ∉ S := by
        simpa [S, mem_ofPred_eq, heq] using htg
      dsimp only
      rw [indicator_of_notMem hS, indicator_of_notMem (Set.mem_singleton_iff.not.mpr htg)]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    integral_indicator (measurableSet_singleton γ), setIntegral_measure_zero _ (by simp)]
  simp

/-- Section 4.1 example (`main.tex` line 545): for the radial argument symbol
`σ(z) = ‖z‖ * arg(z)` on `A²(𝔻)`, the eigenvalues `{λ_j^N(σ)}` of `P_N T_σ P_N` are
equidistributed on `(-π, π)` with asymptotic density `(β - α) / (2π)` for every
`-π < α < β < π`. -/
theorem radialArgSymbol_spectralDensity {α β : ℝ}
    (hα : -π < α) (hαβ : α < β) (hβ : β < π) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α < (bergmanWeight.isHermitian_compressedToeplitzMatrix radialArgSymbol N).eigenvalues j ∧
        (bergmanWeight.isHermitian_compressedToeplitzMatrix
          radialArgSymbol N).eigenvalues j < β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop (𝓝 ((β - α) / (2 * π))) := by
  let σtilde : AddCircle (2 * π) → ℝ := fun θ ↦ (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)
  have hmeas_tilde : Measurable σtilde :=
    continuous_subtype_val.measurable.comp
      (AddCircle.measurableEquivIoc (T := 2 * π) (-π)).measurable
  have hσ_Icc : ∀ z : ℂ, ‖z‖ < 1 → radialArgSymbol z ∈ Icc (-π) π := fun z hz ↦
    abs_le.mp (abs_radialArgSymbol_le hz.le)
  have hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc (-π) π := fun θ ↦
    ⟨(AddCircle.equivIoc (2 * π) (-π) θ).2.1.le,
      by linarith [(AddCircle.equivIoc (2 * π) (-π) θ).2.2]⟩
  have hten := bergman_spectralDensity_Ioo measurable_radialArgSymbol hmeas_tilde hσ_Icc
    hσtilde_Icc hasRadialLimit_radialArgSymbol hαβ (haarAddCircle_real_equivIoc_eq_zero α)
    (haarAddCircle_real_equivIoc_eq_zero β)
  rwa [haarAddCircle_real_radialArgSymbol_Ioo hα hαβ hβ] at hten

/-- Joint non-vacuity witness for `bergman_szego_limit` (and Theorem 3.4) instantiated on
`bergmanWeight`, `radialArgSymbol`, and `ψ(x) = x^2`. -/
example :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace
        (hermitianMatrixCfc
          (bergmanWeight.isHermitian_compressedToeplitzMatrix radialArgSymbol N)
          (fun x : ℝ ↦ (x : ℂ) ^ 2)))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π),
        ((AddCircle.equivIoc (2 * π) (-π) θ : ℝ) : ℂ) ^ 2
        ∂(haarAddCircle (T := 2 * π)))) := by
  let σtilde : AddCircle (2 * π) → ℝ := fun θ ↦ (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)
  have hmeas_tilde : Measurable σtilde :=
    continuous_subtype_val.measurable.comp
      (AddCircle.measurableEquivIoc (T := 2 * π) (-π)).measurable
  exact bergman_szego_limit measurable_radialArgSymbol hmeas_tilde
    (fun z hz ↦ abs_le.mp (abs_radialArgSymbol_le hz.le))
    (fun θ ↦ ⟨(AddCircle.equivIoc (2 * π) (-π) θ).2.1.le,
      by linarith [(AddCircle.equivIoc (2 * π) (-π) θ).2.2]⟩)
    hasRadialLimit_radialArgSymbol
    (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2).continuousOn

/-- Direct witness for Theorem 3.4
(`bergmanWeight.tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz_of_ne_top`)
instantiated on `bergmanWeight`, `radialArgSymbol`, and `ψ(x) = x^2`. -/
example :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace
        (hermitianMatrixCfc
          (bergmanWeight.isHermitian_compressedToeplitzMatrix radialArgSymbol N)
          (fun x : ℝ ↦ (x : ℂ) ^ 2)))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π),
        ((AddCircle.equivIoc (2 * π) (-π) θ : ℝ) : ℂ) ^ 2
        ∂(haarAddCircle (T := 2 * π)))) := by
  let σtilde : AddCircle (2 * π) → ℝ := fun θ ↦ (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)
  have hmeas_tilde : Measurable σtilde :=
    continuous_subtype_val.measurable.comp
      (AddCircle.measurableEquivIoc (T := 2 * π) (-π)).measurable
  exact bergmanWeight.tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz_of_ne_top
    (by rw [bergmanWeight_radius]; exact ENNReal.one_ne_top)
    measurable_radialArgSymbol hmeas_tilde
    (fun z hz ↦ abs_le.mp (abs_radialArgSymbol_le (by
      rw [bergmanWeight_radius, ENNReal.ofReal_lt_one] at hz; exact hz.le)))
    (fun θ ↦ ⟨(AddCircle.equivIoc (2 * π) (-π) θ).2.1.le,
      by linarith [(AddCircle.equivIoc (2 * π) (-π) θ).2.2]⟩)
    (by rw [bergmanWeight_radius]; exact hasRadialLimit_radialArgSymbol)
    (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2).continuousOn

/-- Direct witness for Corollary 3.5 (`tendsto_spectralDensity_compressedToeplitz_Ioo`)
instantiated on `bergmanWeight` and `radialArgSymbol`. -/
example {α β : ℝ} (hα : -π < α) (hαβ : α < β) (hβ : β < π) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α < (bergmanWeight.isHermitian_compressedToeplitzMatrix
          radialArgSymbol N).eigenvalues j ∧
        (bergmanWeight.isHermitian_compressedToeplitzMatrix
          radialArgSymbol N).eigenvalues j < β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop (𝓝 ((β - α) / (2 * π))) := by
  let σtilde : AddCircle (2 * π) → ℝ := fun θ ↦ (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)
  have hmeas_tilde : Measurable σtilde :=
    continuous_subtype_val.measurable.comp
      (AddCircle.measurableEquivIoc (T := 2 * π) (-π)).measurable
  have hten := bergmanWeight.tendsto_spectralDensity_compressedToeplitz_Ioo
    bergmanWeight_hasMomentRatioLimit measurable_radialArgSymbol hmeas_tilde
    (fun z hz ↦ abs_le.mp (abs_radialArgSymbol_le (by
      rw [bergmanWeight_radius, ENNReal.ofReal_lt_one] at hz; exact hz.le)))
    (fun θ ↦ ⟨(AddCircle.equivIoc (2 * π) (-π) θ).2.1.le,
      by linarith [(AddCircle.equivIoc (2 * π) (-π) θ).2.2]⟩)
    (by rw [bergmanWeight_radius]; exact hasRadialLimit_radialArgSymbol)
    hαβ (haarAddCircle_real_equivIoc_eq_zero α) (haarAddCircle_real_equivIoc_eq_zero β)
  rwa [haarAddCircle_real_radialArgSymbol_Ioo hα hαβ hβ] at hten

/-- Direct witness for Corollary 4.2 (`bergman_spectralDensity_Ioo`) on `radialArgSymbol`. -/
example {α β : ℝ} (hα : -π < α) (hαβ : α < β) (hβ : β < π) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α < (bergmanWeight.isHermitian_compressedToeplitzMatrix
          radialArgSymbol N).eigenvalues j ∧
        (bergmanWeight.isHermitian_compressedToeplitzMatrix
          radialArgSymbol N).eigenvalues j < β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop (𝓝 ((β - α) / (2 * π))) := by
  let σtilde : AddCircle (2 * π) → ℝ := fun θ ↦ (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)
  have hmeas_tilde : Measurable σtilde :=
    continuous_subtype_val.measurable.comp
      (AddCircle.measurableEquivIoc (T := 2 * π) (-π)).measurable
  have hten := bergman_spectralDensity_Ioo measurable_radialArgSymbol hmeas_tilde
    (fun z hz ↦ abs_le.mp (abs_radialArgSymbol_le hz.le))
    (fun θ ↦ ⟨(AddCircle.equivIoc (2 * π) (-π) θ).2.1.le,
      by linarith [(AddCircle.equivIoc (2 * π) (-π) θ).2.2]⟩)
    hasRadialLimit_radialArgSymbol hαβ (haarAddCircle_real_equivIoc_eq_zero α)
    (haarAddCircle_real_equivIoc_eq_zero β)
  rwa [haarAddCircle_real_radialArgSymbol_Ioo hα hαβ hβ] at hten

/-- Direct witness for Corollary 4.2 (`bergman_spectralDensity_Icc`) on `radialArgSymbol`. -/
example {α β : ℝ} (hαβ : α < β) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α ≤ (bergmanWeight.isHermitian_compressedToeplitzMatrix
          radialArgSymbol N).eigenvalues j ∧
        (bergmanWeight.isHermitian_compressedToeplitzMatrix
          radialArgSymbol N).eigenvalues j ≤ β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop
      (𝓝 ((haarAddCircle (T := 2 * π)).real
        {θ : AddCircle (2 * π) |
          α ≤ (AddCircle.equivIoc (2 * π) (-π) θ : ℝ) ∧
          (AddCircle.equivIoc (2 * π) (-π) θ : ℝ) ≤ β})) := by
  let σtilde : AddCircle (2 * π) → ℝ := fun θ ↦ (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)
  have hmeas_tilde : Measurable σtilde :=
    continuous_subtype_val.measurable.comp
      (AddCircle.measurableEquivIoc (T := 2 * π) (-π)).measurable
  exact bergman_spectralDensity_Icc measurable_radialArgSymbol hmeas_tilde
    (fun z hz ↦ abs_le.mp (abs_radialArgSymbol_le hz.le))
    (fun θ ↦ ⟨(AddCircle.equivIoc (2 * π) (-π) θ).2.1.le,
      by linarith [(AddCircle.equivIoc (2 * π) (-π) θ).2.2]⟩)
    hasRadialLimit_radialArgSymbol hαβ (haarAddCircle_real_equivIoc_eq_zero α)
    (haarAddCircle_real_equivIoc_eq_zero β)

/-! ### Section 4.2: The Segal–Bargmann–Fock Space `ℱ²(ℂ)` -/

/-- Corollary 4.3 of `arXiv:2412.00612` (repaired trace normalization and planar domain `ℂ`):
for a bounded measurable real symbol `σ : ℂ → ℝ` with `a ≤ σ z ≤ b` on `ℂ` and radial limit `σ̃`
as `r → ∞`, and any `ψ : ℝ → ℂ` continuous on `[a, b]`,
`lim_{N → ∞} (N + 1)⁻¹ tr(ψ(P_N T_σ P_N)) = ∫_0^{2π} ψ(σ̃(θ)) dθ/(2π)` in `ℱ²(ℂ)`. -/
theorem fock_szego_limit
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {a b : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_Icc : ∀ z : ℂ, σ z ∈ Icc a b)
    (hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc a b)
    (hlim : HasRadialLimit ⊤ σ σtilde)
    {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Icc a b)) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace
        (hermitianMatrixCfc (fockWeight.isHermitian_compressedToeplitzMatrix σ N) ψ))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π), ψ (σtilde θ) ∂(haarAddCircle (T := 2 * π)))) :=
  fockWeight.tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz
    hasMomentRatioLimit_fockWeight hσ_meas hσtilde_meas (fun z _ ↦ hσ_Icc z) hσtilde_Icc
    (by simpa [fockWeight_radius] using hlim) hψ

/-- Corollary 4.4 of `arXiv:2412.00612`: spectral density (Weyl law) on open intervals `(α, β)`
in the Segal–Bargmann–Fock space `ℱ²(ℂ)` for a bounded measurable symbol `σ : ℂ → ℝ` with radial
limit `σ̃` and zero endpoint boundary measure `|σ̃⁻¹({α, β})| = 0`. -/
theorem fock_spectralDensity_Ioo
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {a b α β : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_Icc : ∀ z : ℂ, σ z ∈ Icc a b)
    (hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc a b)
    (hlim : HasRadialLimit ⊤ σ σtilde)
    (hαβ : α < β)
    (hnull_α : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = α} = 0)
    (hnull_β : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = β} = 0) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α < (fockWeight.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
        (fockWeight.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j < β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop
      (𝓝 ((haarAddCircle (T := 2 * π)).real
        {θ : AddCircle (2 * π) | α < σtilde θ ∧ σtilde θ < β})) :=
  fockWeight.tendsto_spectralDensity_compressedToeplitz_Ioo
    hasMomentRatioLimit_fockWeight hσ_meas hσtilde_meas (fun z _ ↦ hσ_Icc z) hσtilde_Icc
    (by simpa [fockWeight_radius] using hlim) hαβ hnull_α hnull_β

/-- Joint non-vacuity witness for `fock_szego_limit` and `fock_spectralDensity_Ioo` on `fockWeight`
using the angular symbol `radialExtend σ̃` (`σ̃(θ) = (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)`). -/
example {α β : ℝ} (hα : -π < α) (hαβ : α < β) (hβ : β < π) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α < (fockWeight.isHermitian_compressedToeplitzMatrix
          (radialExtend fun θ ↦
            (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)) N).eigenvalues j ∧
        (fockWeight.isHermitian_compressedToeplitzMatrix
          (radialExtend fun θ ↦
            (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)) N).eigenvalues j < β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop (𝓝 ((β - α) / (2 * π))) := by
  let σtilde : AddCircle (2 * π) → ℝ := fun θ ↦ (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)
  have hmeas_tilde : Measurable σtilde :=
    continuous_subtype_val.measurable.comp
      (AddCircle.measurableEquivIoc (T := 2 * π) (-π)).measurable
  have hlim : HasRadialLimit ⊤ (radialExtend σtilde) σtilde := by
    refine hasRadialLimit_of_forall fun θ ↦ ?_
    have hr_pos : ∀ᶠ r : ℝ in radialFilter ⊤, 0 < r :=
      (eventually_mem_radialSet_radialFilter ENNReal.zero_lt_top).mono fun _ hr ↦ hr.1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr_pos] with r hr
    exact (radialExtend_polarEval hr θ σtilde).symm
  have hσ_Icc : ∀ z : ℂ, radialExtend σtilde z ∈ Icc (-π) π := fun z ↦ by
    rw [radialExtend_apply]
    dsimp [σtilde]
    exact ⟨(AddCircle.equivIoc (2 * π) (-π) (Complex.arg z : AddCircle (2 * π))).2.1.le,
      by linarith
        [(AddCircle.equivIoc (2 * π) (-π) (Complex.arg z : AddCircle (2 * π))).2.2]⟩
  have hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc (-π) π := fun θ ↦ by
    dsimp [σtilde]
    exact ⟨(AddCircle.equivIoc (2 * π) (-π) θ).2.1.le,
      by linarith [(AddCircle.equivIoc (2 * π) (-π) θ).2.2]⟩
  have hten := fock_spectralDensity_Ioo (measurable_radialExtend hmeas_tilde) hmeas_tilde
    hσ_Icc hσtilde_Icc hlim hαβ (haarAddCircle_real_equivIoc_eq_zero α)
    (haarAddCircle_real_equivIoc_eq_zero β)
  rwa [haarAddCircle_real_radialArgSymbol_Ioo hα hαβ hβ] at hten

/-- Negative constant symbol `σ ≡ -2` gives empty reversed interval `Icc (-(-2)) (-2) = ∅` while
every eigenvalue of `P_N T_{-2} P_N` equals `-2`: with `ψ(x) = if x = -2 then 1 else 0` vs
`ψ_0 ≡ 0`, both agree vacuously on `[2, -2]` yet the normalized trace differs (`1 ≠ 0`). -/
theorem erratumCor41_negConst_eigenvalues (N : ℕ) (j : Fin (N + 1)) :
    (bergmanWeight.isHermitian_compressedToeplitzMatrix (fun _ : ℂ ↦ (-2 : ℝ)) N).eigenvalues j =
      -2 := by
  have hmem := bergmanWeight.eigenvalues_compressedToeplitzMatrix_mem_Icc
    (σ := fun _ : ℂ ↦ (-2 : ℝ)) (a := -2) (b := -2) measurable_const
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) N j
  exact le_antisymm hmem.2 hmem.1

/-- Unnormalized trace of the Fock compression for constant symbol `σ ≡ 1`:
`tr(P_N T_1 P_N) = N + 1`, demonstrating why the `(N + 1)⁻¹` factor omitted in `main.tex` line 563
is required. -/
theorem erratumCor43_unnormalized_trace (N : ℕ) :
    Matrix.trace (fockWeight.compressedToeplitzMatrix (fun _ : ℂ ↦ (1 : ℝ)) N) =
      (N + 1 : ℂ) := by
  have hdiag : ∀ j : Fin (N + 1),
      (fockWeight.compressedToeplitzMatrix (fun _ : ℂ ↦ (1 : ℝ)) N) j j = 1 := by
    intro j
    rw [fockWeight.compressedToeplitzMatrix_diag (M := 1) (measurable_const (α := ℝ))
      (fun _ ↦ by norm_num) N j]
    simp only [Complex.ofReal_one, integral_const, probReal_univ, one_smul]
  simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

end Papers.arxiv_2412_00612
