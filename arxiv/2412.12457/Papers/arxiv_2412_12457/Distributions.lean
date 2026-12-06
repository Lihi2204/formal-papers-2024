module

/- Source paper attribution (adapted work):
Sultan Aitzhan, David M. Ambrose, "Local well-posedness of the Benjamin-Ono equation with
spatially quasiperiodic data", arXiv:2412.12457v1 (2024-12-16), https://arxiv.org/abs/2412.12457.
Copyright © 2024 Sultan Aitzhan, David M. Ambrose. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2412_12457.Operators
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.PSeries

/-!
# Convergence of Quasiperiodic Fourier Series in Tempered Distributions

This module formalizes Proposition 3 in Section 2 of Aitzhan–Ambrose (`arXiv:2412.12457v1`),
showing that elements of the quasiperiodic Sobolev space $H^s_{qp}$ (`QPSobolev N s`) define
tempered distributions in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ (`TemperedDistribution ℝ ℂ`)
when $N \ge 1$, $s > (N - 1)/2$, and $\alpha$ is non-resonant.

## Main declarations

* `Papers.arxiv_2412_12457.spatialFourier`: spatial Fourier integral
  $\hat{\psi}(\xi) = \int_{\mathbb{R}} \psi(x) e^{i \xi x}\,dx$.
* `Papers.arxiv_2412_12457.spatialFourierInvCLM`: spatial inverse Fourier transform on
  $\mathcal{S}(\mathbb{R}, \mathbb{C})$ satisfying
  `spatialFourier (spatialFourierInvCLM ϕ) ξ = ϕ ξ`.
* `Papers.arxiv_2412_12457.QPSobolev.summable_fourierPairing`,
  `Papers.arxiv_2412_12457.QPSobolev.norm_tsum_fourierPairing_le`,
  `Papers.arxiv_2412_12457.QPSobolev.toTemperedDistribution`:
  convergence and continuity of $H^s_{qp} \to \mathcal{S}'(\mathbb{R}, \mathbb{C})$ for
  $s > (N - 1)/2$.

## Source correspondence

Formalizes Section 2 Proposition 3 (lines 175–209) of Aitzhan–Ambrose, `arXiv:2412.12457v1`
(2024-12-16).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ContDiff Distributions FourierTransform Real SchwartzMap

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Non-Resonance and Spatial Fourier Conventions -/

section SpatialFourier

/-- Spatial Fourier integral $\hat{\psi}(\xi) = \int_{-\infty}^\infty \psi(x) e^{i \xi x}\,dx$ of
a Schwartz test function $\psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, matching the Fourier
convention in Section 2 of `arXiv:2412.12457v1`. -/
def spatialFourier (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, ψ x * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))

lemma spatialFourier_def (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    spatialFourier ψ ξ = ∫ x : ℝ, ψ x * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) := by rfl

/-- Relation between `spatialFourier` and Mathlib's unitary Fourier transform `𝓕`:
$\hat{\psi}(\xi) = (\mathcal{F}\psi)(-\xi / (2\pi))$. -/
theorem spatialFourier_eq_fourier (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    spatialFourier ψ ξ = 𝓕 ψ (-ξ / (2 * π)) := by
  rw [spatialFourier_def, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hexp : ((-2 * π * x * (-ξ / (2 * π)) : ℝ) : ℂ) * Complex.I =
      Complex.I * (ξ : ℂ) * (x : ℂ) := by
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hreal : -2 * π * x * (-ξ / (2 * π)) = ξ * x := by
      field_simp [hpi]
    rw [hreal]
    push_cast
    ring
  rw [smul_eq_mul, hexp, mul_comm]

@[simp]
lemma spatialFourier_add (ψ₁ ψ₂ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    spatialFourier (ψ₁ + ψ₂) ξ = spatialFourier ψ₁ ξ + spatialFourier ψ₂ ξ := by
  simp [spatialFourier_eq_fourier, FourierTransform.fourier_add]

@[simp]
lemma spatialFourier_smul (c : ℂ) (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    spatialFourier (c • ψ) ξ = c * spatialFourier ψ ξ := by
  simp [spatialFourier_eq_fourier, FourierTransform.fourier_smul]

/-- Canonical inclusion of smooth compactly supported test functions
$\mathcal{D}(\mathbb{R}, \mathbb{C})$ (`𝓓(⊤, ℂ)`) into Schwartz space
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def testFunctionToSchwartz (ϕ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) : 𝓢(ℝ, ℂ) :=
  ϕ.hasCompactSupport.toSchwartzMap ϕ.contDiff

@[simp]
lemma testFunctionToSchwartz_apply (ϕ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) (ξ : ℝ) :
    testFunctionToSchwartz ϕ ξ = ϕ ξ := by rfl

/-- Frequency rescaling $\xi \mapsto 2\pi\xi$ as a continuous linear equivalence on $\mathbb{R}$. -/
def mulTwoPiCLE : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π) (by positivity))

@[simp]
lemma mulTwoPiCLE_apply (x : ℝ) : mulTwoPiCLE x = (2 * π) * x := by rfl

/-- Spatial inverse Fourier transform $\mathcal{F}_x^{-1} \phi$ sending a Schwartz function
$\phi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ to the Schwartz function
$x \mapsto \frac{1}{2\pi} \int_{\mathbb{R}} \phi(\xi) e^{-i x \xi}\,d\xi$, chosen so that
`spatialFourier (spatialFourierInvCLM ϕ) ξ = ϕ ξ`. -/
def spatialFourierInvCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulTwoPiCLE)

lemma spatialFourierInvCLM_def :
    spatialFourierInvCLM =
      (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)).comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulTwoPiCLE) := by rfl

/-- Fourier inversion for `spatialFourier` and `spatialFourierInvCLM` on Schwartz space:
$\widehat{\mathcal{F}_x^{-1}\phi}(\xi) = \phi(\xi)$. -/
@[simp]
theorem spatialFourier_spatialFourierInvCLM (ϕ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    spatialFourier (spatialFourierInvCLM ϕ) ξ = ϕ ξ := by
  rw [spatialFourier_eq_fourier, spatialFourierInvCLM_def]
  change 𝓕 (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulTwoPiCLE ϕ)) (-ξ / (2 * π)) = ϕ ξ
  have hinv : 𝓕 (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulTwoPiCLE ϕ)) (-ξ / (2 * π)) =
      𝓕⁻ (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulTwoPiCLE ϕ)) (ξ / (2 * π)) := by
    rw [SchwartzMap.fourierInv_apply_eq]
    simp [neg_div]
  rw [hinv, FourierTransform.fourierInv_fourier_eq]
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    mulTwoPiCLE_apply]
  congr 1
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- Explicit rapid-decay seminorm bound for `spatialFourier`:
$(1 + \xi^2) |\hat{\psi}(\xi)|$ is controlled by a finite supremum of Schwartz seminorms of
$\psi$. -/
theorem exists_seminorm_bound_spatialFourier :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ),
        (1 + ξ ^ 2) * ‖spatialFourier ψ ξ‖ ≤ C * (S.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
  let q₀ : Seminorm ℂ 𝓢(ℝ, ℂ) :=
    (schwartzSeminormFamily ℂ ℝ ℂ (0, 0)).comp
      (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)).toLinearMap
  let q₂ : Seminorm ℂ 𝓢(ℝ, ℂ) :=
    (schwartzSeminormFamily ℂ ℝ ℂ (2, 0)).comp
      (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)).toLinearMap
  have hq₀ : Continuous q₀ :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (0, 0)).comp
      (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)).continuous
  have hq₂ : Continuous q₂ :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (2, 0)).comp
      (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)).continuous
  obtain ⟨S₀, C₀, -, hS₀⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q₀ hq₀
  obtain ⟨S₂, C₂, -, hS₂⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q₂ hq₂
  classical
  refine ⟨S₀ ∪ S₂, (C₀ : ℝ) + (2 * π) ^ 2 * (C₂ : ℝ), by positivity, fun ψ ξ ↦ ?_⟩
  rw [spatialFourier_eq_fourier]
  set η : ℝ := -ξ / (2 * π)
  have hξ_sq : ξ ^ 2 = (2 * π) ^ 2 * ‖η‖ ^ 2 := by
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have h1 : (2 * π) * η = -ξ := by
      dsimp only [η]
      field_simp [hpi]
    calc ξ ^ 2 = (-ξ) ^ 2 := by ring
      _ = ((2 * π) * η) ^ 2 := by rw [h1]
      _ = (2 * π) ^ 2 * ‖η‖ ^ 2 := by rw [mul_pow, Real.norm_eq_abs, sq_abs]
  have hb0 : ‖𝓕 ψ η‖ ≤ (C₀ : ℝ) * (S₀.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
    refine (SchwartzMap.norm_le_seminorm ℂ (𝓕 ψ) η).trans ?_
    simpa [q₀, NNReal.smul_def] using hS₀ ψ
  have hb2 : ‖η‖ ^ 2 * ‖𝓕 ψ η‖ ≤ (C₂ : ℝ) * (S₂.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
    refine (SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 ψ) 2 η).trans ?_
    simpa [q₂, NNReal.smul_def] using hS₂ ψ
  have hsup0 : (S₀.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ ≤
      ((S₀ ∪ S₂).sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
    apply Seminorm.le_def.mp
    exact Finset.sup_mono Finset.subset_union_left
  have hsup2 : (S₂.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ ≤
      ((S₀ ∪ S₂).sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
    apply Seminorm.le_def.mp
    exact Finset.sup_mono Finset.subset_union_right
  calc (1 + ξ ^ 2) * ‖𝓕 ψ η‖
      = ‖𝓕 ψ η‖ + (2 * π) ^ 2 * (‖η‖ ^ 2 * ‖𝓕 ψ η‖) := by rw [hξ_sq]; ring
    _ ≤ (C₀ : ℝ) * (S₀.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ +
          (2 * π) ^ 2 * ((C₂ : ℝ) * (S₂.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ) := by
        gcongr
    _ ≤ (C₀ : ℝ) * ((S₀ ∪ S₂).sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ +
          (2 * π) ^ 2 * ((C₂ : ℝ) * ((S₀ ∪ S₂).sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ) := by
        gcongr
    _ = ((C₀ : ℝ) + (2 * π) ^ 2 * (C₂ : ℝ)) *
          ((S₀ ∪ S₂).sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by ring

end SpatialFourier

/-! ### Lattice Summability and convergence in $\mathcal{S}'$ (Proposition 3) -/

section ConvergenceInTemperedDistributions

private lemma summable_shifted_inv_one_add_sq {a : ℝ} (ha : a ≠ 0) (β : ℝ) :
    Summable (fun m : ℤ ↦ (1 + (a * (m : ℝ) + β) ^ 2)⁻¹) ∧
      ∑' m : ℤ, (1 + (a * (m : ℝ) + β) ^ 2)⁻¹ ≤
        3 + 2 / a ^ 2 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ := by
  let m₀ : ℤ := ⌊-β / a⌋
  have ha_abs : 0 < |a| := abs_pos.mpr ha
  have hbound : ∀ d : ℤ, (1 + (a * ((d + m₀ : ℤ) : ℝ) + β) ^ 2)⁻¹ ≤
      if |d| ≤ 1 then (1 : ℝ) else (a ^ 2 * ((|d| - 1 : ℤ) : ℝ) ^ 2)⁻¹ := by
    intro d
    split_ifs with hd
    · exact inv_le_one_of_one_le₀ (by nlinarith)
    · push Not at hd
      have hsub : 1 ≤ |d| - 1 := by omega
      have hsub_pos : (0 : ℝ) < ((|d| - 1 : ℤ) : ℝ) := by
        exact_mod_cast (show (0 : ℤ) < |d| - 1 by omega)
      have hfloor_lo : (-β / a) - 1 < (m₀ : ℝ) := Int.sub_one_lt_floor _
      have hfloor_hi : (m₀ : ℝ) ≤ -β / a := Int.floor_le _
      rw [neg_div] at hfloor_lo hfloor_hi
      have hdiff_abs : |(m₀ : ℝ) + β / a| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hlin : |a * ((d + m₀ : ℤ) : ℝ) + β| ≥ |a| * ((|d| - 1 : ℤ) : ℝ) := by
        have hfactor : a * ((d + m₀ : ℤ) : ℝ) + β = a * ((d : ℝ) + ((m₀ : ℝ) + β / a)) := by
          push_cast
          field_simp [ha]
          ring
        rw [hfactor, abs_mul]
        have htri : |(d : ℝ)| - |(m₀ : ℝ) + β / a| ≤ |(d : ℝ) + ((m₀ : ℝ) + β / a)| := by
          have h1 := abs_sub_abs_le_abs_sub (d : ℝ) (-((m₀ : ℝ) + β / a))
          rwa [abs_neg, sub_neg_eq_add] at h1
        have hcast : ((|d| - 1 : ℤ) : ℝ) = |(d : ℝ)| - 1 := by
          push_cast
          rfl
        rw [hcast]
        exact mul_le_mul_of_nonneg_left (by linarith) ha_abs.le
      have hsq : a ^ 2 * ((|d| - 1 : ℤ) : ℝ) ^ 2 ≤ 1 + (a * ((d + m₀ : ℤ) : ℝ) + β) ^ 2 := by
        have h1 : (|a| * ((|d| - 1 : ℤ) : ℝ)) ^ 2 ≤ |a * ((d + m₀ : ℤ) : ℝ) + β| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        rw [mul_pow, sq_abs, sq_abs] at h1
        linarith
      exact inv_anti₀ (by positivity) hsq
  let g : ℤ → ℝ := fun d ↦ if |d| ≤ 1 then (1 : ℝ) else (a ^ 2 * ((|d| - 1 : ℤ) : ℝ) ^ 2)⁻¹
  have hg_nonneg : ∀ d : ℤ, 0 ≤ g d := by
    intro d; dsimp only [g]; split_ifs <;> positivity
  have hnat_inv_sq : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
  have hg_nat : Summable (fun n : ℕ ↦ g (n : ℤ)) := by
    rw [← summable_nat_add_iff 2]
    refine (hnat_inv_sq.mul_left (a ^ 2)⁻¹).congr fun n ↦ ?_
    have hgt : ¬(|((n + 2 : ℕ) : ℤ)| ≤ 1) := by rw [Int.abs_natCast]; omega
    dsimp only [g]
    rw [ite_eq_right hgt]
    have hcast : ((|((n + 2 : ℕ) : ℤ)| - 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by
      have : |((n + 2 : ℕ) : ℤ)| - 1 = (n + 1 : ℕ) := by rw [Int.abs_natCast]; omega
      rw [this]
      push_cast
      ring
    rw [hcast, mul_inv]
  have hg_sum : Summable g := by
    refine Summable.of_nat_of_neg hg_nat ?_
    refine hg_nat.congr fun n ↦ ?_
    dsimp only [g]
    simp [abs_neg]
  have hshift_sum : Summable (fun d : ℤ ↦ (1 + (a * ((d + m₀ : ℤ) : ℝ) + β) ^ 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound hg_sum
  have hsum : Summable (fun m : ℤ ↦ (1 + (a * (m : ℝ) + β) ^ 2)⁻¹) :=
    (Equiv.addRight m₀).summable_iff.mp hshift_sum
  refine ⟨hsum, ?_⟩
  have htsum_eq : ∑' m : ℤ, (1 + (a * (m : ℝ) + β) ^ 2)⁻¹ =
      ∑' d : ℤ, (1 + (a * ((d + m₀ : ℤ) : ℝ) + β) ^ 2)⁻¹ :=
    ((Equiv.addRight m₀).tsum_eq (fun m : ℤ ↦ (1 + (a * (m : ℝ) + β) ^ 2)⁻¹)).symm
  rw [htsum_eq]
  refine (hshift_sum.tsum_le_tsum hbound hg_sum).trans ?_
  have hg_split : ∑' d : ℤ, g d =
      g (-1) + g 0 + g 1 + (∑' n : ℕ, g ((n + 2 : ℕ) : ℤ)) +
        ∑' n : ℕ, g (-((n + 2 : ℕ) : ℤ)) := by
    have h_int := tsum_of_nat_of_neg_add_one hg_nat
      (by
        have hneg : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) := by
          have : (fun n : ℕ ↦ g (-((n : ℤ) + 1))) = fun n : ℕ ↦ g (((n + 1 : ℕ) : ℤ)) := by
            ext n; dsimp only [g]; rw [abs_neg]; norm_cast
          rw [this]
          exact (summable_nat_add_iff 1).mpr hg_nat
        exact hneg)
    rw [h_int]
    have hpos_split : ∑' n : ℕ, g (n : ℤ) =
        g 0 + g 1 + ∑' n : ℕ, g ((n + 2 : ℕ) : ℤ) := by
      rw [hg_nat.tsum_eq_zero_add]
      have h1 : Summable (fun n : ℕ ↦ g ((n + 1 : ℕ) : ℤ)) :=
        (summable_nat_add_iff 1).mpr hg_nat
      rw [h1.tsum_eq_zero_add]
      simp [add_assoc]
    have hneg_split : ∑' n : ℕ, g (-((n : ℤ) + 1)) =
        g (-1) + ∑' n : ℕ, g (-((n + 2 : ℕ) : ℤ)) := by
      have hneg : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) := by
        have : (fun n : ℕ ↦ g (-((n : ℤ) + 1))) = fun n : ℕ ↦ g (((n + 1 : ℕ) : ℤ)) := by
          ext n; dsimp only [g]; rw [abs_neg]; norm_cast
        rw [this]
        exact (summable_nat_add_iff 1).mpr hg_nat
      rw [hneg.tsum_eq_zero_add]
      have hneg_succ : (fun n : ℕ ↦ g (-(((n + 1 : ℕ) : ℤ) + 1))) =
          fun n : ℕ ↦ g (-((n + 2 : ℕ) : ℤ)) := by
        ext n
        have hidx : -(((n + 1 : ℕ) : ℤ) + 1) = -((n + 2 : ℕ) : ℤ) := by omega
        rw [hidx]
      simp only [Nat.cast_zero, zero_add]
      rw [hneg_succ]
    rw [hpos_split, hneg_split]
    ring
  rw [hg_split]
  have hg_m1 : g (-1) = 1 := by simp [g]
  have hg_0 : g 0 = 1 := by simp [g]
  have hg_1 : g 1 = 1 := by simp [g]
  have htail_pos : ∑' n : ℕ, g ((n + 2 : ℕ) : ℤ) = (a ^ 2)⁻¹ * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hgt : ¬(|((n + 2 : ℕ) : ℤ)| ≤ 1) := by rw [Int.abs_natCast]; omega
    dsimp only [g]
    rw [ite_eq_right hgt]
    have hcast : ((|((n + 2 : ℕ) : ℤ)| - 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by
      have : |((n + 2 : ℕ) : ℤ)| - 1 = (n + 1 : ℕ) := by rw [Int.abs_natCast]; omega
      rw [this]; push_cast; ring
    rw [hcast, mul_inv]
  have htail_neg : ∑' n : ℕ, g (-((n + 2 : ℕ) : ℤ)) =
      (a ^ 2)⁻¹ * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ := by
    rw [← htail_pos]
    refine tsum_congr fun n ↦ ?_
    dsimp only [g]
    rw [abs_neg]
  rw [hg_m1, hg_0, hg_1, htail_pos, htail_neg]
  have hcalc : (1 : ℝ) + 1 + 1 + (a ^ 2)⁻¹ * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ +
      (a ^ 2)⁻¹ * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ =
      3 + 2 / a ^ 2 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ := by
    ring
  exact hcalc.le

/-- Quantitative weighted $\ell^2$ estimate for the sampled spatial Fourier transform
$k \mapsto \langle k \rangle^{-2s} |\hat{\psi}(\alpha \cdot k)|^2$ whenever $N \ge 1$,
$s > (N - 1)/2$, and $\alpha$ is non-resonant. -/
theorem summable_jpBracket_mul_spatialFourier_sq {N : ℕ} {s : ℝ} (hN : 1 ≤ N)
    (hs : ((N : ℝ) - 1) / 2 < s) {α : Fin N → ℝ} (hα : IsNonresonant α) :
    ∃ (S : Finset (ℕ × ℕ)) (K : ℝ), 0 ≤ K ∧
      ∀ ψ : 𝓢(ℝ, ℂ),
        Summable (fun k : Fin N → ℤ ↦
          jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2) ∧
        ∑' k : Fin N → ℤ, jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2 ≤
          (K * (S.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ) ^ 2 := by
  obtain ⟨S, C, hC, hSF⟩ := exists_seminorm_bound_spatialFourier
  cases N with
  | zero => omega
  | succ d =>
    have hs_pos : 0 < s := by
      have : (d : ℝ) / 2 < s := by
        simpa [Nat.cast_add, Nat.cast_one] using hs
      linarith [Nat.cast_nonneg (α := ℝ) d]
    have h2s : (d : ℝ) < 2 * s := by
      have : (d : ℝ) / 2 < s := by
        simpa [Nat.cast_add, Nat.cast_one] using hs
      linarith
    have ha0 : α 0 ≠ 0 := hα.entry_ne_zero 0
    let M₁ : ℝ := 3 + 2 / (α 0) ^ 2 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹
    have hM₁_nonneg : 0 ≤ M₁ := by
      have hts : 0 ≤ ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ := tsum_nonneg fun _ ↦ by positivity
      dsimp only [M₁]
      positivity
    have hsum_d : Summable (fun k' : Fin d → ℤ ↦ jpBracket k' ^ (-2 * s)) := by
      simpa [neg_mul] using summable_jpBracket_rpow_neg (N := d) h2s
    let M₂ : ℝ := ∑' k' : Fin d → ℤ, jpBracket k' ^ (-2 * s)
    have hM₂_nonneg : 0 ≤ M₂ := tsum_nonneg fun k' ↦ (jpBracket_rpow_pos k' (-2 * s)).le
    refine ⟨S, C * Real.sqrt (M₁ * M₂), by positivity, fun ψ ↦ ?_⟩
    set P : ℝ := (S.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ
    have hP_nonneg : 0 ≤ P := apply_nonneg _ ψ
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)
    let F : (Fin (d + 1) → ℤ) → ℝ := fun k ↦
      jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2
    let G : (Fin d → ℤ) × ℤ → ℝ := fun p ↦
      (C * P) ^ 2 * jpBracket p.1 ^ (-2 * s) *
        (1 + (α 0 * (p.2 : ℝ) + ∑ i : Fin d, α i.succ * (p.1 i : ℝ)) ^ 2)⁻¹
    have hG_nonneg : ∀ p, 0 ≤ G p := fun p ↦ by
      dsimp only [G]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (jpBracket_rpow_pos p.1 (-2 * s)).le)
        (by positivity)
    have hG_inner : ∀ k' : Fin d → ℤ,
        Summable (fun k₀ : ℤ ↦ G (k', k₀)) ∧
        ∑' k₀ : ℤ, G (k', k₀) ≤ (C * P) ^ 2 * M₁ * jpBracket k' ^ (-2 * s) := by
      intro k'
      set β : ℝ := ∑ i : Fin d, α i.succ * (k' i : ℝ)
      obtain ⟨hsh, hsh_le⟩ := summable_shifted_inv_one_add_sq ha0 β
      have hsm : Summable (fun k₀ : ℤ ↦ G (k', k₀)) :=
        hsh.mul_left ((C * P) ^ 2 * jpBracket k' ^ (-2 * s))
      refine ⟨hsm, ?_⟩
      dsimp only [G]
      rw [tsum_mul_left]
      calc (C * P) ^ 2 * jpBracket k' ^ (-2 * s) *
            ∑' k₀ : ℤ, (1 + (α 0 * (k₀ : ℝ) + β) ^ 2)⁻¹
          ≤ (C * P) ^ 2 * jpBracket k' ^ (-2 * s) * M₁ :=
            mul_le_mul_of_nonneg_left hsh_le
              (mul_nonneg (sq_nonneg _) (jpBracket_rpow_pos k' (-2 * s)).le)
        _ = (C * P) ^ 2 * M₁ * jpBracket k' ^ (-2 * s) := by ring
    have hG_outer : Summable (fun k' : Fin d → ℤ ↦ ∑' k₀ : ℤ, G (k', k₀)) :=
      Summable.of_nonneg_of_le (fun k' ↦ tsum_nonneg fun k₀ ↦ hG_nonneg (k', k₀))
        (fun k' ↦ (hG_inner k').2) (hsum_d.mul_left ((C * P) ^ 2 * M₁))
    have hG_prod : Summable G :=
      (summable_prod_of_nonneg hG_nonneg).mpr ⟨fun k' ↦ (hG_inner k').1, hG_outer⟩
    let swapE : (Fin d → ℤ) × ℤ ≃ (Fin (d + 1) → ℤ) :=
      (Equiv.prodComm (Fin d → ℤ) ℤ).trans e
    have hF_le_G : ∀ p : (Fin d → ℤ) × ℤ, F (swapE p) ≤ G p := by
      rintro ⟨k', k₀⟩
      dsimp only [F, G, swapE, e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Fin.consEquiv_apply]
      have hdot : freqDot α (Fin.cons k₀ k') =
          α 0 * (k₀ : ℝ) + ∑ i : Fin d, α i.succ * (k' i : ℝ) := by
        rw [freqDot_def, Fin.sum_univ_succ]
        simp
      have hjp_le : jpBracket (Fin.cons k₀ k') ^ (-2 * s) ≤ jpBracket k' ^ (-2 * s) := by
        have hsq : latticeNormSq k' ≤ latticeNormSq (Fin.cons k₀ k') := by
          rw [latticeNormSq_def, latticeNormSq_def, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          linarith [sq_nonneg (k₀ : ℝ)]
        have hbr : jpBracket k' ≤ jpBracket (Fin.cons k₀ k') := by
          rw [jpBracket_def, jpBracket_def]
          exact Real.sqrt_le_sqrt (by linarith)
        exact Real.rpow_le_rpow_of_nonpos (jpBracket_pos k') hbr (by linarith)
      have hsf_sq : ‖spatialFourier ψ (freqDot α (Fin.cons k₀ k'))‖ ^ 2 ≤
          (C * P) ^ 2 * (1 + (freqDot α (Fin.cons k₀ k')) ^ 2)⁻¹ := by
        have h1 := hSF ψ (freqDot α (Fin.cons k₀ k'))
        have hden_pos : 0 < 1 + (freqDot α (Fin.cons k₀ k')) ^ 2 := by positivity
        have h1' : ‖spatialFourier ψ (freqDot α (Fin.cons k₀ k'))‖ ≤
            (C * P) / (1 + (freqDot α (Fin.cons k₀ k')) ^ 2) :=
          (le_div_iff₀' hden_pos).mpr h1
        have h2 : ‖spatialFourier ψ (freqDot α (Fin.cons k₀ k'))‖ ^ 2 ≤
            ((C * P) / (1 + (freqDot α (Fin.cons k₀ k')) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1' 2
        have hden_ge : 1 ≤ 1 + (freqDot α (Fin.cons k₀ k')) ^ 2 := by nlinarith
        have hinv_le : ((1 + (freqDot α (Fin.cons k₀ k')) ^ 2) ^ 2)⁻¹ ≤
            (1 + (freqDot α (Fin.cons k₀ k')) ^ 2)⁻¹ := by
          refine inv_anti₀ hden_pos ?_
          nlinarith
        calc ‖spatialFourier ψ (freqDot α (Fin.cons k₀ k'))‖ ^ 2
            ≤ (C * P) ^ 2 * ((1 + (freqDot α (Fin.cons k₀ k')) ^ 2) ^ 2)⁻¹ := by
              simpa [div_eq_mul_inv, mul_pow] using h2
          _ ≤ (C * P) ^ 2 * (1 + (freqDot α (Fin.cons k₀ k')) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
      calc jpBracket (Fin.cons k₀ k') ^ (-2 * s) *
            ‖spatialFourier ψ (freqDot α (Fin.cons k₀ k'))‖ ^ 2
          ≤ jpBracket k' ^ (-2 * s) *
            ((C * P) ^ 2 * (1 + freqDot α (Fin.cons k₀ k') ^ 2)⁻¹) :=
            mul_le_mul hjp_le hsf_sq (sq_nonneg _) (jpBracket_rpow_pos k' (-2 * s)).le
        _ = (C * P) ^ 2 * jpBracket k' ^ (-2 * s) *
              (1 + (α 0 * (k₀ : ℝ) + ∑ i : Fin d, α i.succ * (k' i : ℝ)) ^ 2)⁻¹ := by
            rw [hdot]; ring
    have hF_comp_sum : Summable (F ∘ swapE) :=
      Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (jpBracket_rpow_pos _ _).le (sq_nonneg _))
        hF_le_G hG_prod
    have hF_sum : Summable F := swapE.summable_iff.mp hF_comp_sum
    refine ⟨hF_sum, ?_⟩
    rw [← swapE.tsum_eq F]
    have htsum_G : ∑' p, G p ≤ (C * P) ^ 2 * M₁ * M₂ := by
      rw [hG_prod.tsum_prod' (fun k' ↦ (hG_inner k').1)]
      calc ∑' k' : Fin d → ℤ, ∑' k₀ : ℤ, G (k', k₀)
          ≤ ∑' k' : Fin d → ℤ, (C * P) ^ 2 * M₁ * jpBracket k' ^ (-2 * s) :=
            hG_outer.tsum_le_tsum (fun k' ↦ (hG_inner k').2) (hsum_d.mul_left _)
        _ = (C * P) ^ 2 * M₁ * M₂ := by rw [tsum_mul_left]
    calc ∑' p, F (swapE p)
        ≤ ∑' p, G p := hF_comp_sum.tsum_le_tsum hF_le_G hG_prod
      _ ≤ (C * P) ^ 2 * M₁ * M₂ := htsum_G
      _ = (C * Real.sqrt (M₁ * M₂) * P) ^ 2 := by
          have hsq : (C * Real.sqrt (M₁ * M₂) * P) ^ 2 =
              C ^ 2 * P ^ 2 * Real.sqrt (M₁ * M₂) ^ 2 := by ring
          rw [hsq, Real.sq_sqrt (mul_nonneg hM₁_nonneg hM₂_nonneg)]
          ring

/-- Absolute summability of the quasiperiodic Fourier pairing
$\sum_{k \in \mathbb{Z}^N} \hat{f}(k) \hat{\psi}(\alpha \cdot k)$ for $f \in H^s_{qp}$ and
$\psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ when $N \ge 1$, $s > (N - 1)/2$, and $\alpha$ is
non-resonant (Proposition 3 of Section 2). -/
theorem QPSobolev.summable_fourierPairing {N : ℕ} {s : ℝ} (hN : 1 ≤ N)
    (hs : ((N : ℝ) - 1) / 2 < s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    (f : QPSobolev N s) (ψ : 𝓢(ℝ, ℂ)) :
    Summable (fun k : Fin N → ℤ ↦ f.coeff k * spatialFourier ψ (freqDot α k)) := by
  obtain ⟨_, _, _, hspec⟩ := summable_jpBracket_mul_spatialFourier_sq hN hs hα
  have hψ := (hspec ψ).1
  refine Summable.of_norm_bounded ((f.summable_sq.add hψ).mul_left (1 / 2 : ℝ)) fun k ↦ ?_
  rw [norm_mul]
  have hcancel : jpBracket k ^ s * jpBracket k ^ (-s) = 1 := by
    rw [← Real.rpow_add (jpBracket_pos k), add_neg_cancel, Real.rpow_zero]
  set a : ℝ := jpBracket k ^ s * ‖f.coeff k‖
  set b : ℝ := jpBracket k ^ (-s) * ‖spatialFourier ψ (freqDot α k)‖
  have hab : ‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖ = a * b := by
    dsimp only [a, b]
    calc ‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖
        = 1 * (‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖) := (one_mul _).symm
      _ = (jpBracket k ^ s * jpBracket k ^ (-s)) *
            (‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖) := by rw [hcancel]
      _ = jpBracket k ^ s * ‖f.coeff k‖ * (jpBracket k ^ (-s) *
            ‖spatialFourier ψ (freqDot α k)‖) := by ring
  rw [hab]
  have hamgm : a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  refine hamgm.trans_eq ?_
  dsimp only [a, b]
  rw [mul_pow, mul_pow, ← jpBracket_rpow_two_mul, ← jpBracket_rpow_two_mul]
  ring_nf

/-- Cauchy–Schwarz bound for the quasiperiodic Fourier pairing:
$\left|\sum_{k \in \mathbb{Z}^N} \hat{f}(k) \hat{\psi}(\alpha \cdot k)\right|
\le \|f\|_{H^s_{qp}} \left(\sum_{k \in \mathbb{Z}^N} \langle k \rangle^{-2s}
|\hat{\psi}(\alpha \cdot k)|^2\right)^{1/2}$. -/
theorem QPSobolev.norm_tsum_fourierPairing_le {N : ℕ} {s : ℝ} (hN : 1 ≤ N)
    (hs : ((N : ℝ) - 1) / 2 < s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    (f : QPSobolev N s) (ψ : 𝓢(ℝ, ℂ)) :
    ‖∑' k : Fin N → ℤ, f.coeff k * spatialFourier ψ (freqDot α k)‖ ≤
      ‖f‖ * Real.sqrt (∑' k : Fin N → ℤ,
        jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2) := by
  obtain ⟨_, _, _, hspec⟩ := summable_jpBracket_mul_spatialFourier_sq hN hs hα
  have hψ_sum := (hspec ψ).1
  have hnorm_sum : Summable (fun k : Fin N → ℤ ↦
      ‖f.coeff k * spatialFourier ψ (freqDot α k)‖) :=
    (QPSobolev.summable_fourierPairing hN hs hα f ψ).norm
  have h1 : ‖∑' k : Fin N → ℤ, f.coeff k * spatialFourier ψ (freqDot α k)‖ ≤
      ∑' k : Fin N → ℤ, ‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖ := by
    simpa [norm_mul] using norm_tsum_le_tsum_norm hnorm_sum
  refine h1.trans ?_
  let a : (Fin N → ℤ) → ℝ := fun k ↦ jpBracket k ^ s * ‖f.coeff k‖
  let b : (Fin N → ℤ) → ℝ := fun k ↦ jpBracket k ^ (-s) * ‖spatialFourier ψ (freqDot α k)‖
  have ha_sq : Summable (fun k ↦ a k ^ 2) := by
    refine f.summable_sq.congr fun k ↦ ?_
    dsimp only [a]
    rw [mul_pow, ← jpBracket_rpow_two_mul]
  have hb_sq : Summable (fun k ↦ b k ^ 2) := by
    refine hψ_sum.congr fun k ↦ ?_
    dsimp only [b]
    rw [mul_pow, ← jpBracket_rpow_two_mul]
    ring_nf
  have hcs_fin : ∀ F : Finset (Fin N → ℤ),
      ∑ k ∈ F, ‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖ ≤
        ‖f‖ * Real.sqrt (∑' k : Fin N → ℤ,
          jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2) := by
    intro F
    have hprod : ∑ k ∈ F, ‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖ =
        ∑ k ∈ F, a k * b k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [a, b]
      have hcancel : jpBracket k ^ s * jpBracket k ^ (-s) = 1 := by
        rw [← Real.rpow_add (jpBracket_pos k), add_neg_cancel, Real.rpow_zero]
      calc ‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖
          = 1 * (‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖) := (one_mul _).symm
        _ = (jpBracket k ^ s * jpBracket k ^ (-s)) *
              (‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖) := by rw [hcancel]
        _ = jpBracket k ^ s * ‖f.coeff k‖ * (jpBracket k ^ (-s) *
              ‖spatialFourier ψ (freqDot α k)‖) := by ring
    rw [hprod]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F a b
    have hFa : ∑ k ∈ F, a k ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [QPSobolev.norm_sq_eq]
      have hconv : ∑ k ∈ F, a k ^ 2 = ∑ k ∈ F, jpBracket k ^ (2 * s) * ‖f.coeff k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [a]
        rw [mul_pow, ← jpBracket_rpow_two_mul]
      rw [hconv]
      exact f.summable_sq.sum_le_tsum F
        (fun k _ ↦ mul_nonneg (jpBracket_rpow_pos k _).le (sq_nonneg _))
    have hFb : ∑ k ∈ F, b k ^ 2 ≤
        ∑' k : Fin N → ℤ, jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2 := by
      have hconv : ∑ k ∈ F, b k ^ 2 =
          ∑ k ∈ F, jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [b]
        rw [mul_pow, ← jpBracket_rpow_two_mul]
        ring_nf
      rw [hconv]
      exact hψ_sum.sum_le_tsum F (fun k _ ↦ mul_nonneg (jpBracket_rpow_pos k _).le (sq_nonneg _))
    have hsq_le : (∑ k ∈ F, a k * b k) ^ 2 ≤
        (‖f‖ * Real.sqrt (∑' k : Fin N → ℤ,
          jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun k ↦
        mul_nonneg (jpBracket_rpow_pos k _).le (sq_nonneg _))]
      exact hcs.trans (mul_le_mul hFa hFb (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
    exact nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (norm_nonneg f) (Real.sqrt_nonneg _)) (by simpa [sq] using hsq_le)
  have hsum_ab : Summable (fun k : Fin N → ℤ ↦
      ‖f.coeff k‖ * ‖spatialFourier ψ (freqDot α k)‖) := by
    simpa [norm_mul] using hnorm_sum
  exact hsum_ab.tsum_le_of_sum_le hcs_fin

/-- Tempered distribution in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ associated to $f \in H^s_{qp}$
when $N \ge 1$, $s > (N - 1)/2$, and $\alpha \in \mathbb{R}^N$ is non-resonant, acting on
$\psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ by
$\langle f, \psi \rangle = \sum_{k \in \mathbb{Z}^N} \hat{f}(k) \hat{\psi}(\alpha \cdot k)$
(Proposition 3 of Section 2). -/
def QPSobolev.toTemperedDistribution {N : ℕ} {s : ℝ} (hN : 1 ≤ N)
    (hs : ((N : ℝ) - 1) / 2 < s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    (f : QPSobolev N s) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ <|
    SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
      (fun ψ : 𝓢(ℝ, ℂ) ↦ ∑' k : Fin N → ℤ, f.coeff k * spatialFourier ψ (freqDot α k))
      (fun ψ₁ ψ₂ ↦ by
        simp only [spatialFourier_add, mul_add]
        exact (QPSobolev.summable_fourierPairing hN hs hα f ψ₁).tsum_add
          (QPSobolev.summable_fourierPairing hN hs hα f ψ₂))
      (fun c ψ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, spatialFourier_smul, ← tsum_mul_left]
        refine tsum_congr fun k ↦ by ring)
      (by
        obtain ⟨S, K, hK, hspec⟩ := summable_jpBracket_mul_spatialFourier_sq hN hs hα
        refine ⟨S, ‖f‖ * K, mul_nonneg (norm_nonneg f) hK, fun ψ ↦ ?_⟩
        refine (QPSobolev.norm_tsum_fourierPairing_le hN hs hα f ψ).trans ?_
        have hsqrt : Real.sqrt (∑' k : Fin N → ℤ,
            jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2) ≤
            K * (S.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
          have hle := (hspec ψ).2
          calc Real.sqrt (∑' k : Fin N → ℤ,
                jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2)
              ≤ Real.sqrt ((K * (S.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ) ^ 2) :=
                Real.sqrt_le_sqrt hle
            _ = K * (S.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ :=
                Real.sqrt_sq (mul_nonneg hK (apply_nonneg _ ψ))
        calc ‖f‖ * Real.sqrt (∑' k : Fin N → ℤ,
              jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2)
            ≤ ‖f‖ * (K * (S.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ) :=
              mul_le_mul_of_nonneg_left hsqrt (norm_nonneg f)
          _ = ‖f‖ * K * (S.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by ring)

@[simp]
lemma QPSobolev.toTemperedDistribution_apply {N : ℕ} {s : ℝ} (hN : 1 ≤ N)
    (hs : ((N : ℝ) - 1) / 2 < s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    (f : QPSobolev N s) (ψ : 𝓢(ℝ, ℂ)) :
    f.toTemperedDistribution hN hs hα ψ =
      ∑' k : Fin N → ℤ, f.coeff k * spatialFourier ψ (freqDot α k) := by
  show f.toTemperedDistribution hN hs hα ψ = _; rfl

/-- When the Fourier series of $f \in H^s_{qp}$ is absolutely summable, the distributional pairing
$\sum_{k \in \mathbb{Z}^N} \hat{f}(k) \hat{\psi}(\alpha \cdot k)$ equals the Lebesgue integral
$\int_{-\infty}^{\infty} f(x) \psi(x)\,dx$. -/
theorem QPSobolev.integral_eval_mul_eq_tsum {N : ℕ} {s : ℝ} (α : Fin N → ℝ)
    (f : QPSobolev N s) (hsum : Summable (fun k : Fin N → ℤ ↦ ‖f.coeff k‖)) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, (f.eval α x : ℂ) * ψ x =
      ∑' k : Fin N → ℤ, f.coeff k * spatialFourier ψ (freqDot α k) := by
  have hfun : (fun x : ℝ ↦ (f.eval α x : ℂ) * ψ x) =
      fun x : ℝ ↦ ∑' k : Fin N → ℤ,
        f.coeff k * (ψ x * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))) := by
    ext x
    rw [← QPSobolev.evalComplex_eq_ofReal α f x hsum, QPSobolev.evalComplex_def, ← tsum_mul_right]
    refine tsum_congr fun k ↦ by ring
  rw [hfun]
  have hF_int : ∀ k : Fin N → ℤ,
      Integrable (fun x : ℝ ↦
        f.coeff k * (ψ x * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ)))) := by
    intro k
    refine Integrable.const_mul ?_ (f.coeff k)
    have hcont : Continuous (fun x : ℝ ↦
        Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))) := by fun_prop
    refine (ψ.integrable.norm).mono'
      (ψ.continuous.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hexp : ‖Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))‖ = 1 := by
      have : Complex.I * (freqDot α k : ℂ) * (x : ℂ) =
          ((freqDot α k * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one]
  have hF_sum : Summable (fun k : Fin N → ℤ ↦
      ∫ x : ℝ, ‖f.coeff k * (ψ x * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ)))‖) := by
    refine (hsum.mul_right (∫ x : ℝ, ‖ψ x‖)).congr fun k ↦ ?_
    have hpt : (fun x : ℝ ↦
        ‖f.coeff k * (ψ x * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ)))‖) =
        fun x : ℝ ↦ ‖f.coeff k‖ * ‖ψ x‖ := by
      ext x
      have hexp : ‖Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))‖ = 1 := by
        have : Complex.I * (freqDot α k : ℂ) * (x : ℂ) =
            ((freqDot α k * x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hexp, mul_one]
    rw [hpt, integral_const_mul]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun k ↦ ?_
  rw [integral_const_mul, spatialFourier_def]

/-- When $f \in H^s_{qp}$ ($s > (N - 1)/2$) has absolutely summable Fourier coefficients, the
tempered distribution `f.toTemperedDistribution hN hs hα` agrees with integration against
`f.eval α`. -/
theorem QPSobolev.toTemperedDistribution_eq_integral {N : ℕ} {s : ℝ} (hN : 1 ≤ N)
    (hs : ((N : ℝ) - 1) / 2 < s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    (f : QPSobolev N s) (hsum : Summable (fun k : Fin N → ℤ ↦ ‖f.coeff k‖)) (ψ : 𝓢(ℝ, ℂ)) :
    f.toTemperedDistribution hN hs hα ψ = ∫ x : ℝ, (f.eval α x : ℂ) * ψ x :=
  (QPSobolev.integral_eval_mul_eq_tsum α f hsum ψ).symm

end ConvergenceInTemperedDistributions

end Papers.arxiv_2412_12457
