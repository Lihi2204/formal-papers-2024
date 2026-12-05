module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevgeniia Yevgenieva, Alexander Zuyev,
   Peter Benner, "Stability and decay rate estimates for a nonlinear dispersed flow reactor
   model with boundary control", arXiv:2411.11550, https://arxiv.org/abs/2411.11550, DOI:
   https://doi.org/10.23919/ECC65951.2025.11187013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11550.Model
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Contraction Semigroup Generation for the Linear DFTR Operator

This file formalizes Section 2 (`Theorem \ref{th0}`) and Section 4.1 (`Lemma \ref{th1}`) of
`preprint.tex` (`arXiv:2411.11550`), proving via the Lumer--Phillips
theorem (`TauCeti.Semigroups.IsMDissipative.exists_contractionSemigroup_generator_eq`) that the
linear DFTR advection-diffusion operator `dftrOperator hl Dax v α` generates a strongly continuous
contraction semigroup on `X = L²(0, l)` whenever `l > 0`, `D_ax > 0`, `v > 0`, and `α ≤ 1 / 2`:

* `dftrOperator_inner_eq`, `dftrOperator_isDissipative`: integration by parts identity
  `⟪𝒜 ξ, ξ⟫ = -v (1/2 - α) ξ(0)² - D_ax ∫₀ˡ (ξ')² - (v/2) ξ(l)² ≤ 0`.
* `dense_dftrZeroDomain`, `dense_dftrDomain`: density of the zero-boundary subspace `D₀` and
  hence of `D_α(𝒜)` in `L²(0, l)` via embedded smooth compactly supported test functions.
* `dftrOperator_subScalar_surjective`: explicit variation-of-parameters solution of `\eqref{eq1.6}`
  given by `\eqref{eq1.7}`, proving `R(λI - 𝒜) = L²(0, l)` for all `λ > 0` (`α ≤ 1 / 2`).
* `dftrOperator_isMDissipative`, `dftrContractionSemigroup`, `dftrSemigroup`,
  `dftrSemigroup_generator`: `m`-dissipativity and contraction semigroup generation (`Lemma th1`).

## Source correspondence

* `preprint.tex` (`arXiv:2411.11550`, Section 2 `Theorem \ref{th0}`,
  Section 4.1 `Lemma \ref{th1}`, `\eqref{eq1.6}`, `\eqref{eq1.7}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_11550

/-! ### Integration by parts and dissipativity -/

/-- Integration by parts identity from the proof of `Lemma \ref{th1}` (`preprint.tex`, Section 4.1):
for any `ξ ∈ dftrH2Submodule hl Dax v α` with `l > 0` and `v ≠ 0`,
`⟪𝒜 ξ, ξ⟫_{L²} = -v (1 / 2 - α) ξ(0)² - D_ax ∫₀ˡ (ξ')² dx - (v / 2) ξ(l)²`. -/
theorem dftrOperator_inner_eq {l Dax v α : ℝ} (hl : 0 < l) (hv : v ≠ 0) {ξ : dftrH2 l}
    (hξ : ξ ∈ dftrH2Submodule hl Dax v α)
    (hx : TauCeti.Wkp.value 2 ξ ∈ (dftrOperator hl Dax v α).domain :=
      dftrOperator_domain hl Dax v α ▸
        (mem_dftrDomain_iff hl Dax v α _).mpr ⟨ξ, (mem_dftrH2Submodule_iff hl Dax v α ξ).mp hξ,
          rfl⟩) :
    ⟪dftrOperator hl Dax v α ⟨TauCeti.Wkp.value 2 ξ, hx⟩, TauCeti.Wkp.value 2 ξ⟫_ℝ =
      -(v * (1 / 2 - α) * (dftrVal0 hl ξ) ^ 2) -
        Dax * (∫ s in Set.Ioo 0 l,
          (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2) -
        (v / 2) * (dftrValL hl ξ) ^ 2 := by
  let u₁ : TauCeti.W1p volume (dftrOpen l) 2 := TauCeti.Wkp.firstOrder 1 ξ
  let u₂ : TauCeti.W1p volume (dftrOpen l) 2 := TauCeti.Wkp.derivW1pL 0 l 2 ξ
  have hu₁_val : (TauCeti.W1p.value u₁ : ℝ → ℝ) = (TauCeti.Wkp.value 2 ξ : ℝ → ℝ) := by
    rw [show u₁ = TauCeti.Wkp.firstOrder 1 ξ from rfl, TauCeti.Wkp.value_firstOrder 1 ξ]
  have hu₁_grad : TauCeti.W1p.gradient u₁ =
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) := by
    rw [show u₁ = TauCeti.Wkp.firstOrder 1 ξ from rfl, TauCeti.Wkp.firstOrder_one ξ]
  have hu₂_val : TauCeti.W1p.value u₂ = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) :=
    TauCeti.Wkp.value_derivW1pL ξ
  have hrep1_ae : (TauCeti.Wkp.value 2 ξ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)]
      fun s ↦ TauCeti.W1p.intervalRepresentativeL hl u₁ (Set.projIcc 0 l hl.le s) := by
    rw [← hu₁_val]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl u₁
  have hrep2_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo 0 l)]
      fun s ↦ TauCeti.W1p.intervalRepresentativeL hl u₂ (Set.projIcc 0 l hl.le s) := by
    rw [← hu₂_val]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl u₂
  have hgrad2_ae := TauCeti.Wkp.gradient_derivW1pL_ae ξ
  have htrace1 : TauCeti.W1p.intervalTraceL hl u₁ = (dftrVal0 hl ξ, dftrValL hl ξ) := by
    rw [TauCeti.W1p.intervalTraceL_apply, dftrVal0_eq hl ξ, dftrValL_eq hl ξ]
  have htrace2 : TauCeti.W1p.intervalTraceL hl u₂ = (dftrDeriv0 hl ξ, dftrDerivL hl ξ) := by
    rw [TauCeti.W1p.intervalTraceL_apply, dftrDeriv0_eq hl ξ, dftrDerivL_eq hl ξ,
      TauCeti.Wkp.derivIntervalRepresentativeL_def]
  have hibp2 : (∫ s in (0 : ℝ)..l,
        TauCeti.W1p.intervalRepresentativeL hl u₁ (Set.projIcc 0 l hl.le s) *
          TauCeti.W1p.gradient u₂ s) =
      dftrValL hl ξ * dftrDerivL hl ξ - dftrVal0 hl ξ * dftrDeriv0 hl ξ -
        (∫ s in (0 : ℝ)..l,
          TauCeti.W1p.gradient u₁ s *
            TauCeti.W1p.intervalRepresentativeL hl u₂ (Set.projIcc 0 l hl.le s)) := by
    have h := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hl u₁ u₂
    rwa [htrace1, htrace2] at h
  have hibp1 : (∫ s in (0 : ℝ)..l,
        TauCeti.W1p.intervalRepresentativeL hl u₁ (Set.projIcc 0 l hl.le s) *
          TauCeti.W1p.gradient u₁ s) =
      (dftrValL hl ξ) ^ 2 - (dftrVal0 hl ξ) ^ 2 -
        (∫ s in (0 : ℝ)..l,
          TauCeti.W1p.gradient u₁ s *
            TauCeti.W1p.intervalRepresentativeL hl u₁ (Set.projIcc 0 l hl.le s)) := by
    have h := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hl u₁ u₁
    rw [htrace1] at h
    simpa only [sq] using h
  have h_int2 : (∫ s in Set.Ioo 0 l,
        TauCeti.Wkp.value 2 ξ s * TauCeti.Wkp.iteratedGradient 1 ξ s 1) =
      dftrValL hl ξ * dftrDerivL hl ξ - dftrVal0 hl ξ * dftrDeriv0 hl ξ -
        (∫ s in Set.Ioo 0 l, (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2) := by
    have hlhs : (∫ s in Set.Ioo 0 l,
          TauCeti.Wkp.value 2 ξ s * TauCeti.Wkp.iteratedGradient 1 ξ s 1) =
        ∫ s in (0 : ℝ)..l,
          TauCeti.W1p.intervalRepresentativeL hl u₁ (Set.projIcc 0 l hl.le s) *
            TauCeti.W1p.gradient u₂ s := by
      rw [intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hrep1_ae, hgrad2_ae] with s hs1 hs2
      rw [hs1, hs2]
    have hrhs : (∫ s in Set.Ioo 0 l,
          (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2) =
        ∫ s in (0 : ℝ)..l,
          TauCeti.W1p.gradient u₁ s *
            TauCeti.W1p.intervalRepresentativeL hl u₂ (Set.projIcc 0 l hl.le s) := by
      rw [intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hrep2_ae] with s hs2
      rw [hu₁_grad, ← hs2, sq]
    rw [hlhs, hrhs, hibp2]
  have h_int1 : 2 * (∫ s in Set.Ioo 0 l,
        TauCeti.Wkp.value 2 ξ s * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) =
      (dftrValL hl ξ) ^ 2 - (dftrVal0 hl ξ) ^ 2 := by
    have hL : (∫ s in Set.Ioo 0 l,
          TauCeti.Wkp.value 2 ξ s * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) =
        ∫ s in (0 : ℝ)..l,
          TauCeti.W1p.intervalRepresentativeL hl u₁ (Set.projIcc 0 l hl.le s) *
            TauCeti.W1p.gradient u₁ s := by
      rw [intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hrep1_ae] with s hs1
      rw [hs1, hu₁_grad]
    have hR : (∫ s in (0 : ℝ)..l,
          TauCeti.W1p.gradient u₁ s *
            TauCeti.W1p.intervalRepresentativeL hl u₁ (Set.projIcc 0 l hl.le s)) =
        ∫ s in (0 : ℝ)..l,
          TauCeti.W1p.intervalRepresentativeL hl u₁ (Set.projIcc 0 l hl.le s) *
            TauCeti.W1p.gradient u₁ s :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    rw [hL]
    rw [hR] at hibp1
    linarith [hibp1]
  have hop_ae := dftrOperator_apply_value_ae hl Dax v α hξ hx
  have hint_prod2 : IntegrableOn
      (fun s ↦ TauCeti.Wkp.value 2 ξ s * TauCeti.Wkp.iteratedGradient 1 ξ s 1)
      (Set.Ioo 0 l) volume := by
    have h1 : MemLp (TauCeti.Wkp.value 2 ξ : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 l)) :=
      Lp.memLp _
    have h2 : MemLp (fun s ↦ TauCeti.Wkp.iteratedGradient 1 ξ s 1) 2
        (volume.restrict (Set.Ioo 0 l)) :=
      (Lp.memLp (TauCeti.W1p.gradient u₂)).ae_eq hgrad2_ae
    exact h1.integrable_mul h2
  have hint_prod1 : IntegrableOn
      (fun s ↦ TauCeti.Wkp.value 2 ξ s * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s)
      (Set.Ioo 0 l) volume :=
    (Lp.memLp (TauCeti.Wkp.value 2 ξ)).integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ)))
  have hinn : ⟪dftrOperator hl Dax v α ⟨TauCeti.Wkp.value 2 ξ, hx⟩, TauCeti.Wkp.value 2 ξ⟫_ℝ =
      Dax * (∫ s in Set.Ioo 0 l,
          TauCeti.Wkp.value 2 ξ s * TauCeti.Wkp.iteratedGradient 1 ξ s 1) -
        v * (∫ s in Set.Ioo 0 l,
          TauCeti.Wkp.value 2 ξ s * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) := by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : (∫ s in Set.Ioo 0 l,
          ⟪dftrOperator hl Dax v α ⟨TauCeti.Wkp.value 2 ξ, hx⟩ s, TauCeti.Wkp.value 2 ξ s⟫_ℝ) =
        ∫ s in Set.Ioo 0 l,
          (Dax * (TauCeti.Wkp.value 2 ξ s * TauCeti.Wkp.iteratedGradient 1 ξ s 1) -
            v * (TauCeti.Wkp.value 2 ξ s *
              TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s)) := by
      refine integral_congr_ae ?_
      filter_upwards [hop_ae] with s hs
      rw [Real.inner_apply, hs]
      ring
    change ∫ s in Set.Ioo 0 l, _ = _
    rw [hcongr, integral_sub (hint_prod2.const_mul Dax) (hint_prod1.const_mul v),
      integral_const_mul, integral_const_mul]
  rw [mem_dftrH2Submodule_iff] at hξ
  have hbc0 : Dax * dftrDeriv0 hl ξ = v * (1 - α) * dftrVal0 hl ξ := by
    have h1 := congrArg (· * v) hξ.1.symm
    have h2 : (Dax / v) * dftrDeriv0 hl ξ * v = Dax * dftrDeriv0 hl ξ := by field_simp
    linarith [h1, h2]
  rw [hinn, h_int2, hξ.2, mul_zero, zero_sub]
  have h_half : (∫ s in Set.Ioo 0 l,
        TauCeti.Wkp.value 2 ξ s * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) =
      ((dftrValL hl ξ) ^ 2 - (dftrVal0 hl ξ) ^ 2) / 2 := by
    linarith
  rw [h_half]
  calc Dax * (-(dftrVal0 hl ξ * dftrDeriv0 hl ξ) -
          (∫ s in Set.Ioo 0 l, (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2)) -
        v * (((dftrValL hl ξ) ^ 2 - (dftrVal0 hl ξ) ^ 2) / 2)
      = -(dftrVal0 hl ξ * (Dax * dftrDeriv0 hl ξ)) -
          Dax * (∫ s in Set.Ioo 0 l,
            (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2) -
          v * (((dftrValL hl ξ) ^ 2 - (dftrVal0 hl ξ) ^ 2) / 2) := by ring
    _ = -(dftrVal0 hl ξ * (v * (1 - α) * dftrVal0 hl ξ)) -
          Dax * (∫ s in Set.Ioo 0 l,
            (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2) -
          v * (((dftrValL hl ξ) ^ 2 - (dftrVal0 hl ξ) ^ 2) / 2) := by rw [hbc0]
    _ = -(v * (1 / 2 - α) * (dftrVal0 hl ξ) ^ 2) -
          Dax * (∫ s in Set.Ioo 0 l,
            (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2) -
          (v / 2) * (dftrValL hl ξ) ^ 2 := by ring

/-- Dissipativity of `dftrOperator hl Dax v α` on `L²(0, l)` (condition `(ii)` of
`Theorem \ref{th0}`) when `l > 0`, `D_ax ≥ 0`, `v > 0`, and `α ≤ 1 / 2`. -/
theorem dftrOperator_isDissipative {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 ≤ Dax) (hv : 0 < v)
    (hα : α ≤ 1 / 2) : IsDissipative (dftrOperator hl Dax v α) := by
  rw [isDissipative_iff_real_inner_nonpos]
  rintro ⟨x, hx⟩
  have hx' : x ∈ dftrDomain hl Dax v α := (dftrOperator_domain hl Dax v α) ▸ hx
  obtain ⟨ξ, hξ_mem, hval⟩ := (mem_dftrDomain_iff hl Dax v α x).mp hx'
  have hξ : ξ ∈ dftrH2Submodule hl Dax v α := (mem_dftrH2Submodule_iff hl Dax v α ξ).mpr hξ_mem
  have hx_sub : (⟨x, hx⟩ : (dftrOperator hl Dax v α).domain) =
      ⟨TauCeti.Wkp.value 2 ξ, dftrOperator_domain hl Dax v α ▸
        (mem_dftrDomain_iff hl Dax v α _).mpr ⟨ξ, hξ_mem, rfl⟩⟩ :=
    Subtype.ext hval.symm
  rw [hx_sub, dftrOperator_inner_eq hl hv.ne' hξ]
  have h1 : 0 ≤ v * (1 / 2 - α) * (dftrVal0 hl ξ) ^ 2 :=
    mul_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hα)) (sq_nonneg _)
  have h2 : 0 ≤ Dax * (∫ s in Set.Ioo 0 l,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) s) ^ 2) :=
    mul_nonneg hDax (integral_nonneg fun _ ↦ sq_nonneg _)
  have h3 : 0 ≤ (v / 2) * (dftrValL hl ξ) ^ 2 :=
    mul_nonneg (div_nonneg hv.le two_pos.le) (sq_nonneg _)
  linarith

/-! ### Density of the zero-boundary subspace `D₀` and domain `D_α(𝒜)` -/

private lemma testFunction_mem_dftrZeroH2Submodule {l : ℝ} (hl : 0 < l)
    (phi : 𝓓(dftrOpen l, ℝ)) :
    TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := dftrOpen l) (p := 2) 2 phi ∈
      dftrZeroH2Submodule hl := by
  let ξ : dftrH2 l :=
    TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := dftrOpen l) (p := 2) 2 phi
  have hval_ae : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 ξ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo 0 l)]
      fun t ↦ (phi : ℝ → ℝ) (Set.projIcc 0 l hl.le t) := by
    rw [TauCeti.Wkp.value_firstOrder 1 ξ, TauCeti.Wkp.value_ofTestFunctionₗ]
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := dftrOpen l) 2 phi,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, Set.projIcc_of_mem hl.le (Ioo_subset_Icc_self htI)]
  let phiMap : C(Set.Icc 0 l, ℝ) :=
    ⟨fun t : Set.Icc 0 l ↦ (phi : ℝ → ℝ) t.1,
      phi.contDiff.continuous.comp continuous_subtype_val⟩
  have hphiMap_apply : ∀ t : Set.Icc 0 l, phiMap t = (phi : ℝ → ℝ) t.1 := fun _ ↦ rfl
  have hrep_val : TauCeti.W1p.intervalRepresentativeL hl (TauCeti.Wkp.firstOrder 1 ξ) = phiMap :=
    (TauCeti.W1p.intervalRepresentativeL_eq_iff hl (TauCeti.Wkp.firstOrder 1 ξ) phiMap).mpr hval_ae
  have hlo : TauCeti.Wkp.lowerOrder 1 ξ =
      TauCeti.W1p.ofTestFunctionₗ volume (dftrOpen l) 2 phi := by
    dsimp only [ξ]
    rw [TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 1 phi, TauCeti.Wkp.ofTestFunctionₗ_one]
    rfl
  have hgrad_ae : (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 l 2 ξ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo 0 l)]
      fun t ↦ deriv (phi : ℝ → ℝ) (Set.projIcc 0 l hl.le t) := by
    rw [TauCeti.Wkp.value_derivW1pL ξ, hlo, TauCeti.W1p.gradient_ofTestFunctionₗ]
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := dftrOpen l)
        2 phi, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, gradient_eq_deriv', Set.projIcc_of_mem hl.le (Ioo_subset_Icc_self htI)]
  let dphiMap : C(Set.Icc 0 l, ℝ) :=
    ⟨fun t : Set.Icc 0 l ↦ deriv (phi : ℝ → ℝ) t.1,
      (phi.contDiff.continuous_deriv (by simp)).comp continuous_subtype_val⟩
  have hdphiMap_apply : ∀ t : Set.Icc 0 l, dphiMap t = deriv (phi : ℝ → ℝ) t.1 := fun _ ↦ rfl
  have hrep_deriv : TauCeti.Wkp.derivIntervalRepresentativeL hl ξ = dphiMap := by
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff]
    exact hgrad_ae
  have hzero0 : (phi : ℝ → ℝ) =ᶠ[𝓝 0] 0 := by
    have hnot : (0 : ℝ) ∉ tsupport (phi : ℝ → ℝ) := fun h ↦ (phi.tsupport_subset h).1.ne rfl
    exact notMem_tsupport_iff_eventuallyEq.mp hnot
  have hzerol : (phi : ℝ → ℝ) =ᶠ[𝓝 l] 0 := by
    have hnot : l ∉ tsupport (phi : ℝ → ℝ) := fun h ↦ (phi.tsupport_subset h).2.ne rfl
    exact notMem_tsupport_iff_eventuallyEq.mp hnot
  rw [mem_dftrZeroH2Submodule_iff, dftrVal0_eq, hrep_val, hphiMap_apply,
    dftrDeriv0_eq, hrep_deriv, hdphiMap_apply, dftrDerivL_eq, hrep_deriv, hdphiMap_apply]
  refine ⟨hzero0.eq_of_nhds, ?_, ?_⟩
  · change deriv (phi : ℝ → ℝ) 0 = 0
    rw [hzero0.deriv_eq]
    simp
  · change deriv (phi : ℝ → ℝ) l = 0
    rw [hzerol.deriv_eq]
    simp

/-- The zero-boundary subspace `D₀ = {ξ ∈ H²(0, l) : ξ(0) = ξ'(0) = ξ'(l) = 0}` is dense in
`X = L²(0, l)` (proof of `Lemma \ref{th1}`, condition `(i)`). -/
theorem dense_dftrZeroDomain {l : ℝ} (hl : 0 < l) :
    Dense (dftrZeroDomain hl : Set (dftrL2 l)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  have hzero : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 l), f x = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (Lp.locallyIntegrableOn f (by simp)) fun g hg hgc hgs ↦ ?_
    let phi : 𝓓(dftrOpen l, ℝ) := ⟨g, hg, hgc, hgs⟩
    let ξ : dftrH2 l :=
      TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := dftrOpen l) (p := 2) 2 phi
    have hmem : TauCeti.Wkp.value 2 ξ ∈ dftrZeroDomain hl :=
      (mem_dftrZeroDomain_iff hl _).mpr
        ⟨ξ, (mem_dftrZeroH2Submodule_iff hl ξ).mp (testFunction_mem_dftrZeroH2Submodule hl phi),
          rfl⟩
    have hinner : ⟪TauCeti.Wkp.value 2 ξ, f⟫_ℝ = 0 := hf _ hmem
    rw [MeasureTheory.L2.inner_def, TauCeti.Wkp.value_ofTestFunctionₗ] at hinner
    calc ∫ x, g x • f x
        = ∫ x in (dftrOpen l : Set ℝ), g x • f x := by
          rw [← integral_indicator (dftrOpen l).isOpen.measurableSet]
          congr 1
          symm
          apply Set.indicator_eq_self.2
          change (Function.support fun x ↦ g x • f x) ⊆ Set.Ioo 0 l
          exact (Function.support_smul_subset_left g f).trans ((subset_tsupport g).trans hgs)
      _ = 0 := by
          rw [← hinner]
          refine integral_congr_ae ?_
          filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := dftrOpen l) 2
              phi] with x hx
          have hphi : (phi : ℝ → ℝ) x = g x := rfl
          rw [Real.inner_apply, hx, hphi, smul_eq_mul]
  change (f : ℝ → ℝ) =ᵐ[volume.restrict (dftrOpen l : Set ℝ)] 0 at hzero
  exact hzero.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (dftrOpen l : Set ℝ))).symm

/-- Density of `D_α(𝒜)` in `X = L²(0, l)` (condition `(i)` of `Theorem \ref{th0}` in
`Lemma \ref{th1}`). -/
theorem dense_dftrDomain {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) :
    Dense ((dftrOperator hl Dax v α).domain : Set (dftrL2 l)) := by
  rw [dftrOperator_domain]
  exact (dense_dftrZeroDomain hl).mono (dftrZeroDomain_le_dftrDomain hl Dax v α)

/-! ### Explicit resolvent formula `(𝒜 - λI)ξ = η` and Lumer--Phillips generation -/

/-- Surjectivity of `λI - 𝒜` (`R(𝒜 - λI) = L²(0, l)`) for every `λ > 0` and `α ≤ 1 / 2`
(condition `(iii)` of `Theorem \ref{th0}` in `Lemma \ref{th1}`, proved explicitly by variation of
parameters `\eqref{eq1.6}`–`\eqref{eq1.7}`). -/
theorem dftrOperator_subScalar_surjective {l Dax v α lam : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) (hlam : 0 < lam) :
    Function.Surjective fun x : (dftrOperator hl Dax v α).domain ↦
      lam • (x : dftrL2 l) - dftrOperator hl Dax v α x := by
  intro η
  have hdisc_pos : 0 < v ^ 2 + 4 * Dax * lam := by positivity
  let q : ℝ := Real.sqrt (v ^ 2 + 4 * Dax * lam)
  have hq_sq : q ^ 2 = v ^ 2 + 4 * Dax * lam := Real.sq_sqrt hdisc_pos.le
  have hq_gt_v : v < q := by
    have h1 : v ^ 2 < q ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) h1
  have hq_pos : 0 < q := hv.trans hq_gt_v
  let ν₁ : ℝ := (v - q) / (2 * Dax)
  let ν₂ : ℝ := (v + q) / (2 * Dax)
  have hν₁_neg : ν₁ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hq_gt_v) (by positivity)
  have hν₂_pos : 0 < ν₂ := div_pos (add_pos hv hq_pos) (by positivity)
  have hν_diff : Dax * (ν₂ - ν₁) = q := by
    dsimp only [ν₁, ν₂]
    field_simp
    ring
  have hν_prod : Dax * ν₁ * ν₂ = -lam := by
    dsimp only [ν₁, ν₂]
    have hsq : (v - q) * (v + q) = -(4 * Dax * lam) := by linarith [hq_sq]
    calc Dax * ((v - q) / (2 * Dax)) * ((v + q) / (2 * Dax))
        = ((v - q) * (v + q)) / (4 * Dax) := by field_simp; ring
      _ = -(4 * Dax * lam) / (4 * Dax) := by rw [hsq]
      _ = -lam := by field_simp
  have hchar1 : Dax * ν₁ ^ 2 - v * ν₁ - lam = 0 := by
    dsimp only [ν₁]
    field_simp
    nlinarith [hq_sq]
  have hchar2 : Dax * ν₂ ^ 2 - v * ν₂ - lam = 0 := by
    dsimp only [ν₂]
    field_simp
    nlinarith [hq_sq]
  let η₀ : ℝ → ℝ := fun s ↦ -((η : ℝ → ℝ) s)
  have hη₀_int : IntegrableOn η₀ (Set.Ioo 0 l) volume := by
    have hmem : MemLp (η : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 l)) := Lp.memLp η
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 l)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 l
    exact (hmem.integrable one_le_two).neg
  have h_ii : ∀ ν : ℝ, IntervalIntegrable (fun s ↦ η₀ s * Real.exp (-ν * s)) volume 0 l := by
    intro ν
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le]
    have hc : ContinuousOn (fun s ↦ Real.exp (-ν * s)) (Set.Icc 0 l) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hmeas : AEStronglyMeasurable (fun s ↦ η₀ s * Real.exp (-ν * s))
        (volume.restrict (Set.Ioo 0 l)) :=
      hη₀_int.aestronglyMeasurable.mul
        ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    refine (hη₀_int.norm.mul_const (max C 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    have hbd : |Real.exp (-ν * s)| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC s (Ioo_subset_Icc_self hs)
    exact mul_le_mul_of_nonneg_left (hbd.trans (le_max_left C 0)) (abs_nonneg _)
  let f₁ : ℝ → ℝ := fun s ↦ η₀ s * Real.exp (-ν₁ * s)
  let f₂ : ℝ → ℝ := fun s ↦ η₀ s * Real.exp (-ν₂ * s)
  have hf₁_ii : IntervalIntegrable f₁ volume 0 l := h_ii ν₁
  have hf₂_ii : IntervalIntegrable f₂ volume 0 l := h_ii ν₂
  let J₁ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f₁ s
  let J₂ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f₂ s
  have hJ₁_ac : AbsolutelyContinuousOnInterval J₁ 0 l :=
    hf₁_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hJ₂_ac : AbsolutelyContinuousOnInterval J₂ 0 l :=
    hf₂_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  let a₁ : ℝ := (Dax / v) * ν₁ - (1 - α)
  let a₂ : ℝ := (Dax / v) * ν₂ - (1 - α)
  let b₁ : ℝ := ν₁ * Real.exp (ν₁ * l)
  let b₂ : ℝ := ν₂ * Real.exp (ν₂ * l)
  let det : ℝ := a₁ * b₂ - a₂ * b₁
  have hdet_neg : det < 0 := by
    have hdet_eq : det =
        (Dax * ν₁ * ν₂ / v) * (Real.exp (ν₂ * l) - Real.exp (ν₁ * l)) -
          (1 - α) * (ν₂ * Real.exp (ν₂ * l) - ν₁ * Real.exp (ν₁ * l)) := by
      dsimp only [det, a₁, a₂, b₁, b₂]
      ring
    have hexp_diff : 0 < Real.exp (ν₂ * l) - Real.exp (ν₁ * l) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
    have hterm1 : (Dax * ν₁ * ν₂ / v) * (Real.exp (ν₂ * l) - Real.exp (ν₁ * l)) < 0 := by
      rw [hν_prod]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hlam) hv) hexp_diff
    have hterm2 : 0 ≤ (1 - α) * (ν₂ * Real.exp (ν₂ * l) - ν₁ * Real.exp (ν₁ * l)) := by
      refine mul_nonneg (by linarith) (sub_nonneg.mpr ?_)
      have hpos2 : 0 < ν₂ * Real.exp (ν₂ * l) := mul_pos hν₂_pos (Real.exp_pos _)
      have hneg1 : ν₁ * Real.exp (ν₁ * l) < 0 := mul_neg_of_neg_of_pos hν₁_neg (Real.exp_pos _)
      linarith
    linarith
  let rhs : ℝ := -(ν₂ * Real.exp (ν₂ * l) * J₂ l - ν₁ * Real.exp (ν₁ * l) * J₁ l) / q
  let C₃ : ℝ := -(a₂ * rhs) / det
  let C₄ : ℝ := (a₁ * rhs) / det
  have hsys1 : a₁ * C₃ + a₂ * C₄ = 0 := by
    dsimp only [C₃, C₄]
    field_simp [hdet_neg.ne]
    ring
  have hsys2 : b₁ * C₃ + b₂ * C₄ = rhs := by
    dsimp only [C₃, C₄]
    have : det = a₁ * b₂ - a₂ * b₁ := rfl
    field_simp [hdet_neg.ne]
    rw [this]
    ring
  let A₁ : ℝ → ℝ := fun x ↦ C₃ - J₁ x / q
  let A₂ : ℝ → ℝ := fun x ↦ C₄ + J₂ x / q
  let ξ₀ : ℝ → ℝ := fun x ↦ A₂ x * Real.exp (ν₂ * x) + A₁ x * Real.exp (ν₁ * x)
  let ξ₁ : ℝ → ℝ := fun x ↦ ν₂ * A₂ x * Real.exp (ν₂ * x) + ν₁ * A₁ x * Real.exp (ν₁ * x)
  let ξ₂ : ℝ → ℝ := fun x ↦
    ν₂ ^ 2 * A₂ x * Real.exp (ν₂ * x) + ν₁ ^ 2 * A₁ x * Real.exp (ν₁ * x) + η₀ x / Dax
  have hexp₁_ac : AbsolutelyContinuousOnInterval (fun x ↦ Real.exp (ν₁ * x)) 0 l :=
    ((Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contDiffOn).absolutelyContinuousOnInterval
  have hexp₂_ac : AbsolutelyContinuousOnInterval (fun x ↦ Real.exp (ν₂ * x)) 0 l :=
    ((Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contDiffOn).absolutelyContinuousOnInterval
  have hA₁_ac : AbsolutelyContinuousOnInterval A₁ 0 l := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ C₃) 0 l :=
      contDiffOn_const.absolutelyContinuousOnInterval
    have hdiv : AbsolutelyContinuousOnInterval (fun x ↦ (-q⁻¹) * J₁ x) 0 l :=
      ((contDiffOn_const (c := -q⁻¹)).absolutelyContinuousOnInterval).mul hJ₁_ac
    refine (hconst.add hdiv).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, A₁]
    ring
  have hA₂_ac : AbsolutelyContinuousOnInterval A₂ 0 l := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ C₄) 0 l :=
      contDiffOn_const.absolutelyContinuousOnInterval
    have hdiv : AbsolutelyContinuousOnInterval (fun x ↦ q⁻¹ * J₂ x) 0 l :=
      ((contDiffOn_const (c := q⁻¹)).absolutelyContinuousOnInterval).mul hJ₂_ac
    refine (hconst.add hdiv).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, A₂]
    ring
  have hξ₀_ac : AbsolutelyContinuousOnInterval ξ₀ 0 l :=
    (hA₂_ac.mul hexp₂_ac).add (hA₁_ac.mul hexp₁_ac)
  have hξ₁_ac : AbsolutelyContinuousOnInterval ξ₁ 0 l := by
    have h1 : AbsolutelyContinuousOnInterval (fun x ↦ ν₂ * (A₂ x * Real.exp (ν₂ * x))) 0 l :=
      ((contDiffOn_const (c := ν₂)).absolutelyContinuousOnInterval).mul (hA₂_ac.mul hexp₂_ac)
    have h2 : AbsolutelyContinuousOnInterval (fun x ↦ ν₁ * (A₁ x * Real.exp (ν₁ * x))) 0 l :=
      ((contDiffOn_const (c := ν₁)).absolutelyContinuousOnInterval).mul (hA₁_ac.mul hexp₁_ac)
    refine (h1.add h2).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, ξ₁]
    ring
  have hderiv_ae :
      ∀ᵐ x ∂volume.restrict (Set.Ioo 0 l),
        HasDerivAt ξ₀ (ξ₁ x) x ∧ HasDerivAt ξ₁ (ξ₂ x) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hf₁_ii.ae_hasDerivAt_integral, hf₂_ii.ae_hasDerivAt_integral]
      with x hx₁ hx₂ hxI
    have hx_uIcc : x ∈ Set.uIcc 0 l := uIcc_of_le hl.le ▸ Ioo_subset_Icc_self hxI
    have h0_uIcc : (0 : ℝ) ∈ Set.uIcc 0 l := left_mem_uIcc
    have hdJ₁ : HasDerivAt J₁ (f₁ x) x := hx₁ hx_uIcc 0 h0_uIcc
    have hdJ₂ : HasDerivAt J₂ (f₂ x) x := hx₂ hx_uIcc 0 h0_uIcc
    have hdA₁ : HasDerivAt A₁ (-(f₁ x / q)) x := by
      have hsub := (hasDerivAt_const x C₃).sub (hdJ₁.div_const q)
      convert hsub using 1
      ring
    have hdA₂ : HasDerivAt A₂ (f₂ x / q) x := by
      have hadd := (hasDerivAt_const x C₄).add (hdJ₂.div_const q)
      convert hadd using 1
      ring
    have hde₁ : HasDerivAt (fun t ↦ Real.exp (ν₁ * t)) (ν₁ * Real.exp (ν₁ * x)) x := by
      have h := (Real.hasDerivAt_exp (ν₁ * x)).comp x ((hasDerivAt_id x).const_mul ν₁)
      simpa only [Function.comp_def, id_eq, mul_one, mul_comm (Real.exp _)] using h
    have hde₂ : HasDerivAt (fun t ↦ Real.exp (ν₂ * t)) (ν₂ * Real.exp (ν₂ * x)) x := by
      have h := (Real.hasDerivAt_exp (ν₂ * x)).comp x ((hasDerivAt_id x).const_mul ν₂)
      simpa only [Function.comp_def, id_eq, mul_one, mul_comm (Real.exp _)] using h
    have hp₁ : HasDerivAt (fun t ↦ A₁ t * Real.exp (ν₁ * t))
        (-(f₁ x / q) * Real.exp (ν₁ * x) + A₁ x * (ν₁ * Real.exp (ν₁ * x))) x :=
      hdA₁.mul hde₁
    have hp₂ : HasDerivAt (fun t ↦ A₂ t * Real.exp (ν₂ * t))
        ((f₂ x / q) * Real.exp (ν₂ * x) + A₂ x * (ν₂ * Real.exp (ν₂ * x))) x :=
      hdA₂.mul hde₂
    have hcancel0 : (f₂ x / q) * Real.exp (ν₂ * x) + -(f₁ x / q) * Real.exp (ν₁ * x) = 0 := by
      dsimp only [f₁, f₂]
      have hexp1 : Real.exp (-ν₁ * x) * Real.exp (ν₁ * x) = 1 := by
        rw [← Real.exp_add, show -ν₁ * x + ν₁ * x = 0 by ring, Real.exp_zero]
      have hexp2 : Real.exp (-ν₂ * x) * Real.exp (ν₂ * x) = 1 := by
        rw [← Real.exp_add, show -ν₂ * x + ν₂ * x = 0 by ring, Real.exp_zero]
      calc (η₀ x * Real.exp (-ν₂ * x) / q) * Real.exp (ν₂ * x) +
            -(η₀ x * Real.exp (-ν₁ * x) / q) * Real.exp (ν₁ * x)
          = (η₀ x / q) * (Real.exp (-ν₂ * x) * Real.exp (ν₂ * x)) -
              (η₀ x / q) * (Real.exp (-ν₁ * x) * Real.exp (ν₁ * x)) := by ring
        _ = 0 := by rw [hexp1, hexp2]; ring
    have hcancel1 : ν₂ * ((f₂ x / q) * Real.exp (ν₂ * x)) +
          ν₁ * (-(f₁ x / q) * Real.exp (ν₁ * x)) = η₀ x / Dax := by
      dsimp only [f₁, f₂]
      have hexp1 : Real.exp (-ν₁ * x) * Real.exp (ν₁ * x) = 1 := by
        rw [← Real.exp_add, show -ν₁ * x + ν₁ * x = 0 by ring, Real.exp_zero]
      have hexp2 : Real.exp (-ν₂ * x) * Real.exp (ν₂ * x) = 1 := by
        rw [← Real.exp_add, show -ν₂ * x + ν₂ * x = 0 by ring, Real.exp_zero]
      have hν_ne : ν₂ - ν₁ ≠ 0 := by linarith
      calc ν₂ * ((η₀ x * Real.exp (-ν₂ * x) / q) * Real.exp (ν₂ * x)) +
            ν₁ * (-(η₀ x * Real.exp (-ν₁ * x) / q) * Real.exp (ν₁ * x))
          = (η₀ x / q) *
              (ν₂ * (Real.exp (-ν₂ * x) * Real.exp (ν₂ * x)) -
                ν₁ * (Real.exp (-ν₁ * x) * Real.exp (ν₁ * x))) := by ring
        _ = (η₀ x / q) * (ν₂ - ν₁) := by rw [hexp1, hexp2]; ring
        _ = η₀ x / Dax := by
            rw [← hν_diff]
            field_simp [hν_ne, hDax.ne']
    refine ⟨?_, ?_⟩
    · have hsum := hp₂.add hp₁
      convert hsum using 1
      dsimp only [ξ₁]
      linarith [hcancel0]
    · have hsum := (hp₂.const_mul ν₂).add (hp₁.const_mul ν₁)
      convert hsum using 1
      · funext t
        dsimp only [Pi.add_apply, ξ₁]
        ring
      · dsimp only [ξ₂]
        linarith [hcancel1]
  have hwd₁ : TauCeti.HasWeakLineDerivOn volume (dftrOpen l) ξ₀ ξ₁ 1 := by
    refine hξ₀_ac.hasWeakLineDerivOn.congr_ae_deriv ?_
    filter_upwards [hderiv_ae] with x hx
    exact hx.1.deriv
  have hwd₂ : TauCeti.HasWeakLineDerivOn volume (dftrOpen l) ξ₁ ξ₂ 1 := by
    refine hξ₁_ac.hasWeakLineDerivOn.congr_ae_deriv ?_
    filter_upwards [hderiv_ae] with x hx
    exact hx.2.deriv
  have hξ₀_cont : ContinuousOn ξ₀ (Set.Icc 0 l) := by
    simpa only [uIcc_of_le hl.le] using hξ₀_ac.continuousOn
  have hξ₁_cont : ContinuousOn ξ₁ (Set.Icc 0 l) := by
    simpa only [uIcc_of_le hl.le] using hξ₁_ac.continuousOn
  have hξ₀_lp : MemLp ξ₀ 2 (volume.restrict (Set.Ioo 0 l)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hξ₀_cont isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hξ₁_lp : MemLp ξ₁ 2 (volume.restrict (Set.Ioo 0 l)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hξ₁_cont isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hξ₂_lp : MemLp ξ₂ 2 (volume.restrict (Set.Ioo 0 l)) := by
    have hsmooth_part : MemLp
        (fun x ↦ ν₂ ^ 2 * A₂ x * Real.exp (ν₂ * x) + ν₁ ^ 2 * A₁ x * Real.exp (ν₁ * x)) 2
        (volume.restrict (Set.Ioo 0 l)) := by
      have hc : ContinuousOn
          (fun x ↦ ν₂ ^ 2 * A₂ x * Real.exp (ν₂ * x) + ν₁ ^ 2 * A₁ x * Real.exp (ν₁ * x))
          (Set.Icc 0 l) := by
        have hA₁c : ContinuousOn A₁ (Set.Icc 0 l) := by
          simpa only [uIcc_of_le hl.le] using hA₁_ac.continuousOn
        have hA₂c : ContinuousOn A₂ (Set.Icc 0 l) := by
          simpa only [uIcc_of_le hl.le] using hA₂_ac.continuousOn
        have he1c : ContinuousOn (fun x ↦ Real.exp (ν₁ * x)) (Set.Icc 0 l) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        have he2c : ContinuousOn (fun x ↦ Real.exp (ν₂ * x)) (Set.Icc 0 l) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        exact ((continuousOn_const.mul hA₂c).mul he2c).add ((continuousOn_const.mul hA₁c).mul he1c)
      exact ContinuousOn.memLp_restrict_of_subset_isCompact hc isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2
    have heta_part : MemLp (fun x ↦ η₀ x / Dax) 2 (volume.restrict (Set.Ioo 0 l)) := by
      have hneg : MemLp η₀ 2 (volume.restrict (Set.Ioo 0 l)) := (Lp.memLp η).neg
      simpa only [div_eq_inv_mul] using hneg.const_mul Dax⁻¹
    exact hsmooth_part.add heta_part
  obtain ⟨ξ, hξ0_ae, hξ1_ae, hξ2_ae⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hξ₀_lp hξ₁_lp hξ₂_lp hwd₁ hwd₂
  let ξ₀Map : C(Set.Icc 0 l, ℝ) :=
    ⟨fun t : Set.Icc 0 l ↦ ξ₀ t.1, continuousOn_iff_continuous_domRestrict.mp hξ₀_cont⟩
  let ξ₁Map : C(Set.Icc 0 l, ℝ) :=
    ⟨fun t : Set.Icc 0 l ↦ ξ₁ t.1, continuousOn_iff_continuous_domRestrict.mp hξ₁_cont⟩
  have hξ₀Map_apply : ∀ t : Set.Icc 0 l, ξ₀Map t = ξ₀ t.1 := fun _ ↦ rfl
  have hξ₁Map_apply : ∀ t : Set.Icc 0 l, ξ₁Map t = ξ₁ t.1 := fun _ ↦ rfl
  have hrep0 : TauCeti.W1p.intervalRepresentativeL hl (TauCeti.Wkp.firstOrder 1 ξ) = ξ₀Map := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_firstOrder 1 ξ]
    filter_upwards [hξ0_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hξ₀Map_apply, Set.projIcc_of_mem hl.le (Ioo_subset_Icc_self hxI)]
  have hrep1 : TauCeti.Wkp.derivIntervalRepresentativeL hl ξ = ξ₁Map := by
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff,
      TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hξ1_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hξ₁Map_apply, Set.projIcc_of_mem hl.le (Ioo_subset_Icc_self hxI)]
  have hJ₁0 : J₁ 0 = 0 := intervalIntegral.integral_same
  have hJ₂0 : J₂ 0 = 0 := intervalIntegral.integral_same
  have hv0 : dftrVal0 hl ξ = C₃ + C₄ := by
    rw [dftrVal0_eq, hrep0, hξ₀Map_apply]
    dsimp only [ξ₀, A₁, A₂]
    simp only [hJ₁0, hJ₂0, zero_div, add_zero, sub_zero, mul_zero, Real.exp_zero, mul_one]
    ring
  have hd0 : dftrDeriv0 hl ξ = ν₁ * C₃ + ν₂ * C₄ := by
    rw [dftrDeriv0_eq, hrep1, hξ₁Map_apply]
    dsimp only [ξ₁, A₁, A₂]
    simp only [hJ₁0, hJ₂0, zero_div, add_zero, sub_zero, mul_zero, Real.exp_zero, mul_one]
    ring
  have hdl : dftrDerivL hl ξ = 0 := by
    rw [dftrDerivL_eq, hrep1, hξ₁Map_apply]
    dsimp only [ξ₁, A₁, A₂]
    have hexpand : ν₂ * (C₄ + J₂ l / q) * Real.exp (ν₂ * l) +
          ν₁ * (C₃ - J₁ l / q) * Real.exp (ν₁ * l) =
        (b₁ * C₃ + b₂ * C₄) - rhs := by
      dsimp only [b₁, b₂, rhs]
      ring
    rw [hexpand, hsys2, sub_self]
  have hbc0 : (1 - α) * dftrVal0 hl ξ = (Dax / v) * dftrDeriv0 hl ξ := by
    rw [hv0, hd0]
    linarith [show a₁ * C₃ + a₂ * C₄ = (Dax / v) * (ν₁ * C₃ + ν₂ * C₄) - (1 - α) * (C₃ + C₄) by
      dsimp only [a₁, a₂]; ring, hsys1]
  have hξ_mem : ξ ∈ dftrH2Submodule hl Dax v α :=
    (mem_dftrH2Submodule_iff hl Dax v α ξ).mpr ⟨hbc0, hdl⟩
  have hdom : TauCeti.Wkp.value 2 ξ ∈ (dftrOperator hl Dax v α).domain :=
    dftrOperator_domain hl Dax v α ▸
      (mem_dftrDomain_iff hl Dax v α _).mpr ⟨ξ, ⟨hbc0, hdl⟩, rfl⟩
  refine ⟨⟨TauCeti.Wkp.value 2 ξ, hdom⟩, ?_⟩
  apply Lp.ext
  have hsub := Lp.coeFn_sub (lam • TauCeti.Wkp.value 2 ξ)
    (dftrOperator hl Dax v α ⟨TauCeti.Wkp.value 2 ξ, hdom⟩)
  have hsmul := Lp.coeFn_smul lam (TauCeti.Wkp.value 2 ξ)
  have hop := dftrOperator_apply_value_ae hl Dax v α hξ_mem hdom
  filter_upwards [hsub, hsmul, hop, hξ0_ae, hξ1_ae, hξ2_ae]
    with x hxsub hxsmul hxop hx0 hx1 hx2
  rw [hxsub, Pi.sub_apply, hxsmul, Pi.smul_apply, smul_eq_mul, hxop, hx0, hx1, hx2]
  have hode : lam * ξ₀ x - (Dax * ξ₂ x - v * ξ₁ x) = (η : ℝ → ℝ) x := by
    dsimp only [ξ₀, ξ₁, ξ₂, η₀]
    have hsplit : lam * (A₂ x * Real.exp (ν₂ * x) + A₁ x * Real.exp (ν₁ * x)) -
          (Dax * (ν₂ ^ 2 * A₂ x * Real.exp (ν₂ * x) + ν₁ ^ 2 * A₁ x * Real.exp (ν₁ * x) +
            (-((η : ℝ → ℝ) x)) / Dax) -
            v * (ν₂ * A₂ x * Real.exp (ν₂ * x) + ν₁ * A₁ x * Real.exp (ν₁ * x))) =
        -(A₂ x * Real.exp (ν₂ * x) * (Dax * ν₂ ^ 2 - v * ν₂ - lam)) -
          (A₁ x * Real.exp (ν₁ * x) * (Dax * ν₁ ^ 2 - v * ν₁ - lam)) +
          Dax * (((η : ℝ → ℝ) x) / Dax) := by
      ring
    rw [hsplit, hchar1, hchar2, mul_zero, mul_zero, neg_zero, sub_zero, zero_add,
      mul_div_cancel₀ _ hDax.ne']
  exact hode

/-- **`m`-dissipativity of `𝒜`**: for `l > 0`, `D_ax > 0`, `v > 0`, and `α ≤ 1 / 2`, the linear
DFTR operator `dftrOperator hl Dax v α` is `m`-dissipative on `L²(0, l)`. -/
theorem dftrOperator_isMDissipative {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) :
    IsMDissipative (dftrOperator hl Dax v α) :=
  (dftrOperator_isDissipative hl hDax.le hv hα).isMDissipative zero_lt_one
    (dftrOperator_subScalar_surjective hl hDax hv hα zero_lt_one)

/-- Canonical strongly continuous contraction semigroup `{e^{t\mathcal{A}}}_{t \ge 0}` on
`X = L²(0, l)` generated by `dftrOperator hl Dax v α` via Lumer--Phillips (`Lemma \ref{th1}`). -/
def dftrContractionSemigroup {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) : ContractionSemigroup (dftrL2 l) :=
  (dftrOperator_isMDissipative hl hDax hv hα).yosidaLimitSemigroup (dense_dftrDomain hl Dax v α)

/-- The strongly continuous semigroup generated by `dftrOperator hl Dax v α` (`Lemma \ref{th1}`). -/
def dftrSemigroup {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) : StronglyContinuousSemigroup (dftrL2 l) :=
  (dftrContractionSemigroup hl hDax hv hα).toStronglyContinuousSemigroup

/-- Definitional unfolding of `dftrSemigroup` as the underlying semigroup of
`dftrContractionSemigroup`. -/
theorem dftrSemigroup_def {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) :
    dftrSemigroup hl hDax hv hα =
      (dftrContractionSemigroup hl hDax hv hα).toStronglyContinuousSemigroup :=
  (rfl)

/-- **`Lemma \ref{th1}` (`preprint.tex`, Section 4.1)**: `dftrOperator hl Dax v α` is the
infinitesimal generator of the strongly continuous contraction semigroup `dftrSemigroup`. -/
@[simp]
theorem dftrSemigroup_generator {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) :
    (dftrSemigroup hl hDax hv hα).generator = dftrOperator hl Dax v α :=
  (dftrOperator_isMDissipative hl hDax hv hα).yosidaLimitSemigroup_generator
    (dense_dftrDomain hl Dax v α)

/-- Explicit existence statement of `Lemma \ref{th1}` via `Theorem \ref{th0}` (Lumer--Phillips):
for `l > 0`, `D_ax > 0`, `v > 0`, `α ≤ 1 / 2`, `dftrOperator` generates a strongly continuous
contraction semigroup on `L²(0, l)`. -/
theorem exists_contractionSemigroup_dftrOperator {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) :
    ∃ S : ContractionSemigroup (dftrL2 l),
      S.toStronglyContinuousSemigroup.generator = dftrOperator hl Dax v α :=
  ⟨dftrContractionSemigroup hl hDax hv hα, dftrSemigroup_generator hl hDax hv hα⟩

end Papers.arxiv_2411_11550

end
