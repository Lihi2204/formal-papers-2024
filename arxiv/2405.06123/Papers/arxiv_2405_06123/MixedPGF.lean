module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.KolmogorovKernel
public import Papers.arxiv_2405_06123.CanonicalProcess
public import Papers.arxiv_2405_06123.GeneratingFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Auxiliary Moment Integrals and Mixed PGF Derivatives (`arXiv:2405.06123v1`, Section 4)

This module formalizes the integral building blocks (`etaFun`, `phiXFun`, `phiYFun`, `gammaFun`)
and the higher-order / mixed partial derivatives of `bivariatePGF` in Section 4 of
Di Crescenzo and Paraggio (`arXiv:2405.06123v1`) under standard Lean axioms.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 4 (`\label{Section4}`):
  - Eqs. `\label{psi}`, `\label{mY}`, `\label{gamma}`: `etaFun`, `phiXFun`, `phiYFun`,
    `gammaFun`, and `integral_lam_add_mu_div_etaFun`.
  - Eqs. `\label{derz2PGF}`, `\label{der2z2PGF}`, `\label{derivataG}`:
    `pgfMixedSeries`, `hasDerivWithinAt_bivariatePGF_dt_z2`,
    `hasDerivWithinAt_bivariatePGF_dt_z2_z2`, `hasDerivWithinAt_bivariatePGF_dt_z1_z2`.

## Formalization notes

Eq. `\label{der2z2PGF}` in the source omitted an `=` sign in typography.
-/

public section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2405_06123
/-! ### 1. Auxiliary integral functions `etaFun`, `phiXFun`, `phiYFun`, `gammaFun` -/

section AuxiliaryIntegrals

/-- Exponential growth factor `η(t) = exp(∫_0^t (λ(τ) - μ(τ)) dτ)` (`\label{psi}`). -/
noncomputable def etaFun (lam mu : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ τ in (0 : ℝ)..t, (lam τ - mu τ))

/-- Unapplied definitional unfolding of `etaFun`. -/
theorem etaFun_def (lam mu : ℝ → ℝ) :
    etaFun lam mu = fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t, (lam τ - mu τ)) := by rfl

/-- Pointwise evaluation of `etaFun`. -/
theorem etaFun_apply (lam mu : ℝ → ℝ) (t : ℝ) :
    etaFun lam mu t = Real.exp (∫ τ in (0 : ℝ)..t, (lam τ - mu τ)) := by rfl

/-- Auxiliary integral `φ_X(t) = ∫_0^t λ(τ) / η(τ) dτ` (`\label{psi}`). -/
noncomputable def phiXFun (lam mu : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, lam τ / etaFun lam mu τ

/-- Unapplied definitional unfolding of `phiXFun`. -/
theorem phiXFun_def (lam mu : ℝ → ℝ) :
    phiXFun lam mu = fun t ↦ ∫ τ in (0 : ℝ)..t, lam τ / etaFun lam mu τ := by rfl

/-- Pointwise evaluation of `phiXFun`. -/
theorem phiXFun_apply (lam mu : ℝ → ℝ) (t : ℝ) :
    phiXFun lam mu t = ∫ τ in (0 : ℝ)..t, lam τ / etaFun lam mu τ := by rfl

/-- Auxiliary integral `φ_Y(t) = ∫_0^t λ(τ) η(τ) dτ` (`\label{mY}`). -/
noncomputable def phiYFun (lam mu : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, lam τ * etaFun lam mu τ

/-- Unapplied definitional unfolding of `phiYFun`. -/
theorem phiYFun_def (lam mu : ℝ → ℝ) :
    phiYFun lam mu = fun t ↦ ∫ τ in (0 : ℝ)..t, lam τ * etaFun lam mu τ := by rfl

/-- Pointwise evaluation of `phiYFun`. -/
theorem phiYFun_apply (lam mu : ℝ → ℝ) (t : ℝ) :
    phiYFun lam mu t = ∫ τ in (0 : ℝ)..t, lam τ * etaFun lam mu τ := by rfl

/-- Auxiliary mixed-moment integral
`γ(t) = ∫_0^t μ(τ) η(τ) (2 φ_X(τ) + j - 1) dτ` (`\label{gamma}`). -/
noncomputable def gammaFun (lam mu : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, mu τ * etaFun lam mu τ * (2 * phiXFun lam mu τ + (j : ℝ) - 1)

/-- Unapplied definitional unfolding of `gammaFun`. -/
theorem gammaFun_def (lam mu : ℝ → ℝ) (j : ℕ) :
    gammaFun lam mu j =
      fun t ↦ ∫ τ in (0 : ℝ)..t,
        mu τ * etaFun lam mu τ * (2 * phiXFun lam mu τ + (j : ℝ) - 1) := by rfl

/-- Pointwise evaluation of `gammaFun`. -/
theorem gammaFun_apply (lam mu : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    gammaFun lam mu j t =
      ∫ τ in (0 : ℝ)..t,
        mu τ * etaFun lam mu τ * (2 * phiXFun lam mu τ + (j : ℝ) - 1) := by rfl

@[simp]
theorem etaFun_zero (lam mu : ℝ → ℝ) : etaFun lam mu 0 = 1 := by
  simp [etaFun_apply]

@[simp]
theorem phiXFun_zero (lam mu : ℝ → ℝ) : phiXFun lam mu 0 = 0 := by
  simp [phiXFun_apply]

@[simp]
theorem phiYFun_zero (lam mu : ℝ → ℝ) : phiYFun lam mu 0 = 0 := by
  simp [phiYFun_apply]

@[simp]
theorem gammaFun_zero (lam mu : ℝ → ℝ) (j : ℕ) : gammaFun lam mu j 0 = 0 := by
  simp [gammaFun_apply]

theorem etaFun_pos (lam mu : ℝ → ℝ) (t : ℝ) : 0 < etaFun lam mu t :=
  Real.exp_pos _

theorem etaFun_ne_zero (lam mu : ℝ → ℝ) (t : ℝ) : etaFun lam mu t ≠ 0 :=
  (etaFun_pos lam mu t).ne'

theorem hasDerivWithinAt_etaFun {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (etaFun lam mu) ((lam t - mu t) * etaFun lam mu t) (Set.Ici 0) t := by
  have hd := (hasDerivWithinAt_integral_Ici (hlam.sub hmu) ht).exp
  exact hd.congr_deriv (by simp only [etaFun_apply, Pi.sub_apply]; ring)

theorem continuousOn_etaFun {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0)) :
    ContinuousOn (etaFun lam mu) (Set.Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_etaFun hlam hmu ht).continuousWithinAt

theorem hasDerivWithinAt_inv_etaFun {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (etaFun lam mu s)⁻¹)
      ((mu t - lam t) / etaFun lam mu t) (Set.Ici 0) t := by
  have hd := (hasDerivWithinAt_etaFun hlam hmu ht).inv (etaFun_ne_zero lam mu t)
  refine hd.congr_deriv ?_
  have hne : etaFun lam mu t ≠ 0 := etaFun_ne_zero lam mu t
  field_simp; ring

theorem hasDerivWithinAt_phiXFun {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (phiXFun lam mu) (lam t / etaFun lam mu t) (Set.Ici 0) t := by
  have hcont : ContinuousOn (fun τ ↦ lam τ / etaFun lam mu τ) (Set.Ici 0) :=
    hlam.div (continuousOn_etaFun hlam hmu) (fun τ _ ↦ etaFun_ne_zero lam mu τ)
  exact hasDerivWithinAt_integral_Ici hcont ht

theorem continuousOn_phiXFun {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0)) :
    ContinuousOn (phiXFun lam mu) (Set.Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_phiXFun hlam hmu ht).continuousWithinAt

theorem hasDerivWithinAt_phiYFun {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (phiYFun lam mu) (lam t * etaFun lam mu t) (Set.Ici 0) t := by
  have hcont : ContinuousOn (fun τ ↦ lam τ * etaFun lam mu τ) (Set.Ici 0) :=
    hlam.mul (continuousOn_etaFun hlam hmu)
  exact hasDerivWithinAt_integral_Ici hcont ht

theorem continuousOn_phiYFun {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0)) :
    ContinuousOn (phiYFun lam mu) (Set.Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_phiYFun hlam hmu ht).continuousWithinAt

theorem hasDerivWithinAt_gammaFun {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (gammaFun lam mu j)
      (mu t * etaFun lam mu t * (2 * phiXFun lam mu t + (j : ℝ) - 1)) (Set.Ici 0) t := by
  have hcont : ContinuousOn
      (fun τ ↦ mu τ * etaFun lam mu τ * (2 * phiXFun lam mu τ + (j : ℝ) - 1)) (Set.Ici 0) :=
    (hmu.mul (continuousOn_etaFun hlam hmu)).mul
      (((continuousOn_const.mul (continuousOn_phiXFun hlam hmu)).add continuousOn_const).sub
        continuousOn_const)
  exact hasDerivWithinAt_integral_Ici hcont ht

theorem continuousOn_gammaFun {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (j : ℕ) :
    ContinuousOn (gammaFun lam mu j) (Set.Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_gammaFun hlam hmu j ht).continuousWithinAt

/-- Fundamental integral relation `∫_0^t (λ(τ) + μ(τ)) / η(τ) dτ = 1 / η(t) + 2 φ_X(t) - 1`. -/
theorem integral_lam_add_mu_div_etaFun {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, (lam τ + mu τ) / etaFun lam mu τ =
      1 / etaFun lam mu t + 2 * phiXFun lam mu t - 1 := by
  let g : ℝ → ℝ := fun s ↦
    (∫ τ in (0 : ℝ)..s, (lam τ + mu τ) / etaFun lam mu τ) -
      (1 / etaFun lam mu s + 2 * phiXFun lam mu s - 1)
  have hcont_int : ContinuousOn (fun τ ↦ (lam τ + mu τ) / etaFun lam mu τ) (Set.Ici 0) :=
    (hlam.add hmu).div (continuousOn_etaFun hlam hmu) (fun τ _ ↦ etaFun_ne_zero lam mu τ)
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
    have h1 := hasDerivWithinAt_integral_Ici hcont_int hs
    have h2 : HasDerivWithinAt (fun u ↦ 1 / etaFun lam mu u)
        ((mu s - lam s) / etaFun lam mu s) (Set.Ici 0) s := by
      simpa [one_div] using hasDerivWithinAt_inv_etaFun hlam hmu hs
    have h3 := (hasDerivWithinAt_phiXFun hlam hmu hs).const_mul 2
    have h4 := ((h2.add h3).sub (hasDerivWithinAt_const s (Set.Ici 0) 1))
    convert h1.sub h4 using 1
    ring
  have hg0 : g t = g 0 := eq_on_Ici_of_hasDerivWithinAt_zero hg_deriv ht
  have hz : g 0 = 0 := by simp [g]
  linarith [hg0, hz]

end AuxiliaryIntegrals

/-! ### 2. Higher-order and mixed PGF series derivatives (`\label{derz2PGF}`, `\label{der2z2PGF}`,
`\label{derivataG}`) -/

section MixedPGFDerivatives

/-- Auxiliary lemma `summable_inv_cube_prod` for termwise series differentiation. -/
theorem summable_inv_cube_prod :
    Summable (fun p : ℕ × ℕ ↦ (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
  let e : (Σ m : ℕ, {p : ℕ × ℕ // p.1 + p.2 = m}) ≃ ℕ × ℕ :=
    Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)
  rw [← e.summable_iff]
  have hfiber : ∀ m : ℕ,
      Summable (fun q : {p : ℕ × ℕ // p.1 + p.2 = m} ↦
        (((q.1.1 + q.1.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := fun m ↦ by
    have : Finite {p : ℕ × ℕ // p.1 + p.2 = m} := by
      refine Finite.of_injective (fun q ↦ (⟨q.1.1, by omega⟩ : Fin (m + 1))) ?_
      intro q₁ q₂ hq
      have h1 : q₁.1.1 = q₂.1.1 := congrArg Fin.val hq
      exact Subtype.ext (Prod.ext h1 (by have := q₁.2; have := q₂.2; omega))
    exact Summable.of_finite
  refine (summable_sigma_of_nonneg
    (fun _ ↦ inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))).mpr ⟨hfiber, ?_⟩
  have hsum_fiber : ∀ m : ℕ,
      (∑' q : {p : ℕ × ℕ // p.1 + p.2 = m}, (((q.1.1 + q.1.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) =
        (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun m ↦ by
    have hconst : ∀ q : {p : ℕ × ℕ // p.1 + p.2 = m},
        (((q.1.1 + q.1.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ = (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun q ↦ by
      rw [q.2]
    let eFin : Fin (m + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = m} :=
      ⟨fun i ↦ ⟨(i.1, m - i.1), by omega⟩, fun q ↦ ⟨q.1.1, by omega⟩,
        fun i ↦ Fin.ext rfl,
        fun q ↦ Subtype.ext (Prod.ext rfl (by have hq := q.2; dsimp only at *; omega))⟩
    rw [← eFin.tsum_eq]
    simp_rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp
  simp_rw [show ∀ x (y : {p : ℕ × ℕ // p.1 + p.2 = x}), e ⟨x, y⟩ = y.1 from fun _ _ ↦ rfl,
    hsum_fiber]
  have h2 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  exact (summable_nat_add_iff 1).mpr h2

/-- Auxiliary lemma `hasDerivWithinAt_tsum_Icc` for termwise series differentiation. -/
theorem hasDerivWithinAt_tsum_Icc {α : Type*} {a b : ℝ}
    {g g' : α → ℝ → ℝ} {u : α → ℝ} (hu : Summable u)
    (hg : ∀ i x, x ∈ Set.Icc a b → HasDerivWithinAt (g i) (g' i x) (Set.Icc a b) x)
    (hg' : ∀ i x, x ∈ Set.Icc a b → ‖g' i x‖ ≤ u i)
    (hsum : ∀ x ∈ Set.Icc a b, Summable (fun i ↦ g i x))
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    HasDerivWithinAt (fun x ↦ ∑' i, g i x) (∑' i, g' i y) (Set.Icc a b) y := by
  classical
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ (norm_nonneg (g' i y)).trans (hg' i y hy)
  have hsum_g' : Summable (fun i ↦ g' i y) :=
    Summable.of_norm_bounded hu fun i ↦ hg' i y hy
  have hF_rem : ∀ ε > 0, ∃ F₀ : Finset α, ∑' i : ↑(F₀ : Set α)ᶜ, u i.1 < ε / 8 := fun ε hε ↦ by
    have hball :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hu.hasSum (ε / 8) (by positivity))
    obtain ⟨F₁, hF₁⟩ := hball
    refine ⟨F₁, ?_⟩
    have hval : (∑' i : ↑(F₁ : Set α)ᶜ, u i.1) = (∑' i, u i) - ∑ i ∈ F₁, u i := by
      have h1 := hu.sum_add_tsum_compl (s := F₁)
      linarith
    have hdist := hF₁ F₁ le_rfl
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hu.sum_le_tsum F₁ fun i _ ↦ hu_nn i))] at hdist
    linarith
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := hF_rem ε hε
  have hfin_deriv : HasDerivWithinAt (fun x ↦ ∑ i ∈ F₀, g i x) (∑ i ∈ F₀, g' i y)
      (Set.Icc a b) y :=
    HasDerivWithinAt.fun_sum fun i _ ↦ hg i y hy
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds] at hfin_deriv
  obtain ⟨δ, hδ, hfin_ball⟩ := hfin_deriv (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x hx hxy ↦ ?_⟩
  by_cases hxy0 : x = y
  · subst hxy0; simpa using hε
  have hxy_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy0)
  have hfin_bound :
      |((∑ i ∈ F₀, g i x) - (∑ i ∈ F₀, g i y)) - (x - y) * (∑ i ∈ F₀, g' i y)| <
        (ε / 2) * |x - y| := by
    have hb := hfin_ball hx hxy
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_abs, abs_abs, smul_eq_mul, inv_mul_lt_iff₀ hxy_pos] at hb
    linarith
  have hmvt : ∀ i, |g i x - g i y - (x - y) * g' i y| ≤ (2 * u i) * |x - y| := fun i ↦ by
    have hdiff := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ hg i z hz) (fun z hz ↦ hg' i z hz) hy hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hdiff
    calc |g i x - g i y - (x - y) * g' i y|
        ≤ |g i x - g i y| + |(x - y) * g' i y| := abs_sub _ _
      _ ≤ u i * |x - y| + |x - y| * u i := by
          gcongr
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hg' i y hy) (abs_nonneg _)
      _ = (2 * u i) * |x - y| := by ring
  have hrem_x := (hsum x hx).sum_add_tsum_compl (s := F₀)
  have hrem_y := (hsum y hy).sum_add_tsum_compl (s := F₀)
  have hrem_g' := hsum_g'.sum_add_tsum_compl (s := F₀)
  have hsx : Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ g i.1 x) := (hsum x hx).subtype _
  have hsy : Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ g i.1 y) := (hsum y hy).subtype _
  have hsg' : Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ (x - y) * g' i.1 y) :=
    (hsum_g'.subtype _).mul_left (x - y)
  have hrem_diff :
      ((∑' i, g i x) - (∑' i, g i y)) - (x - y) * (∑' i, g' i y) =
        (((∑ i ∈ F₀, g i x) - (∑ i ∈ F₀, g i y)) - (x - y) * (∑ i ∈ F₀, g' i y)) +
          ∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y) := by
    have hsplit :
        (∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y)) =
          (∑' i : ↑(F₀ : Set α)ᶜ, g i.1 x) - (∑' i : ↑(F₀ : Set α)ᶜ, g i.1 y) -
            (x - y) * (∑' i : ↑(F₀ : Set α)ᶜ, g' i.1 y) := by
      rw [(hsx.sub hsy).tsum_sub hsg', hsx.tsum_sub hsy, tsum_mul_left]
    rw [hsplit, ← hrem_x, ← hrem_y, ← hrem_g']
    ring
  have hrem_bound :
      |∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y)| ≤
        (ε / 4) * |x - y| := by
    have hsum_maj : Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ (2 * u i.1) * |x - y|) :=
      ((hu.subtype _).mul_left 2).mul_right |x - y|
    have hsum_abs :
        Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ |g i.1 x - g i.1 y - (x - y) * g' i.1 y|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ hmvt i.1) hsum_maj
    have hnorm :
        Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ ‖g i.1 x - g i.1 y - (x - y) * g' i.1 y‖) :=
      hsum_abs.congr fun i ↦ (Real.norm_eq_abs _).symm
    have hle_norm :
        ‖∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y)‖ ≤
          ∑' i : ↑(F₀ : Set α)ᶜ, ‖g i.1 x - g i.1 y - (x - y) * g' i.1 y‖ :=
      norm_tsum_le_tsum_norm hnorm
    simp only [Real.norm_eq_abs] at hle_norm
    calc |∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y)|
        ≤ ∑' i : ↑(F₀ : Set α)ᶜ, |g i.1 x - g i.1 y - (x - y) * g' i.1 y| := hle_norm
      _ ≤ ∑' i : ↑(F₀ : Set α)ᶜ, (2 * u i.1) * |x - y| :=
          hsum_abs.tsum_le_tsum (fun i ↦ hmvt i.1) hsum_maj
      _ = (2 * ∑' i : ↑(F₀ : Set α)ᶜ, u i.1) * |x - y| := by
          rw [tsum_mul_right, tsum_mul_left]
      _ ≤ (ε / 4) * |x - y| :=
          mul_le_mul_of_nonneg_right (by linarith [hF₀]) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_abs, abs_abs, smul_eq_mul, inv_mul_lt_iff₀ hxy_pos]
  calc |((∑' i, g i x) - (∑' i, g i y)) - (x - y) * (∑' i, g' i y)|
      ≤ |((∑ i ∈ F₀, g i x) - (∑ i ∈ F₀, g i y)) - (x - y) * (∑ i ∈ F₀, g' i y)| +
          |∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y)| := by
        rw [hrem_diff]; exact abs_add_le _ _
    _ < (ε / 2) * |x - y| + (ε / 4) * |x - y| :=
        add_lt_add_of_lt_of_le hfin_bound hrem_bound
    _ < |x - y| * ε := by nlinarith

/-- Auxiliary lemma `stateProb_mul_dom` for termwise series differentiation. -/
theorem stateProb_mul_dom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ p : ℕ × ℕ,
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d * stateProb P X Y t p.1 p.2 ≤
        M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
  obtain ⟨C, _, hmom⟩ := uniform_moment_bound_stateProb P X Y hlam hmu hlam_nn hmu_nn j (d + 3) hT
  let M : ℝ := max (C * 2 ^ (d + 3)) ((2 : ℝ) ^ (d + 3))
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  refine ⟨M, hM, fun t ht p ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hmom t ht
  have hbd : ((p.1 + p.2 : ℕ) : ℝ) ^ (d + 3) * stateProb P X Y t p.1 p.2 ≤ C := by
    have hterm : ((p.1 + p.2 : ℕ) : ℝ) ^ (d + 3) * stateProb P X Y t p.1 p.2 ≤
        ∑' q : ℕ × ℕ, ((q.1 + q.2 : ℕ) : ℝ) ^ (d + 3) * stateProb P X Y t q.1 q.2 :=
      hsum.le_tsum p fun q _ ↦
        mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (stateProb_nonneg P X Y t q.1 q.2)
    exact hterm.trans hle
  have hpos : (0 : ℝ) < ((p.1 + p.2 + 1 : ℕ) : ℝ) := by positivity
  rw [le_mul_inv_iff₀ (pow_pos hpos 3)]
  have hmul : ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d * stateProb P X Y t p.1 p.2 *
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3 =
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (d + 3) * stateProb P X Y t p.1 p.2 := by
    rw [pow_add]; ring
  rw [hmul]
  rcases Nat.eq_zero_or_pos (p.1 + p.2) with h0 | hpos_nat
  · have hp0 : p.1 + p.2 + 1 = 1 := by omega
    rw [hp0]; simp only [Nat.cast_one, one_pow, one_mul]
    have hsp1 : stateProb P X Y t p.1 p.2 ≤ 1 := by
      rw [stateProb_def]; exact measureReal_le_one
    exact hsp1.trans (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_max_right _ _))
  · have hle_nat : p.1 + p.2 + 1 ≤ 2 * (p.1 + p.2) := by omega
    have hcast : ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ 2 * ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast hle_nat
    calc ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (d + 3) * stateProb P X Y t p.1 p.2
        ≤ (2 * ((p.1 + p.2 : ℕ) : ℝ)) ^ (d + 3) * stateProb P X Y t p.1 p.2 := by
          gcongr; exact stateProb_nonneg P X Y t p.1 p.2
      _ = 2 ^ (d + 3) * (((p.1 + p.2 : ℕ) : ℝ) ^ (d + 3) * stateProb P X Y t p.1 p.2) := by
          rw [mul_pow]; ring
      _ ≤ 2 ^ (d + 3) * C := by gcongr
      _ = C * 2 ^ (d + 3) := mul_comm _ _
      _ ≤ M := le_max_left _ _

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mixed factorial-moment partial series
`∂_{z₁}^a ∂_{z₂}^b G_j(z₁, z₂, t)` as a series of falling factorials. -/
noncomputable def pgfMixedSeries (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (a b : ℕ)
    (z₁ z₂ t : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ,
    stateProb P X Y t p.1 p.2 *
      (((p.1.descFactorial a : ℕ) : ℝ) * z₁ ^ (p.1 - a)) *
      (((p.2.descFactorial b : ℕ) : ℝ) * z₂ ^ (p.2 - b))

theorem pgfMixedSeries_def (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (a b : ℕ) (z₁ z₂ t : ℝ) :
    pgfMixedSeries P X Y a b z₁ z₂ t =
      ∑' p : ℕ × ℕ,
        stateProb P X Y t p.1 p.2 *
          (((p.1.descFactorial a : ℕ) : ℝ) * z₁ ^ (p.1 - a)) *
          (((p.2.descFactorial b : ℕ) : ℝ) * z₂ ^ (p.2 - b)) := by rfl

theorem pgfMixedSeries_zero_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ z₂ t : ℝ} (ht : 0 ≤ t) (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    pgfMixedSeries P X Y 0 0 z₁ z₂ t = bivariatePGF P X Y z₁ z₂ t := by
  rw [pgfMixedSeries_def, bivariatePGF_eq_tsum (lam := lam) (mu := mu) P X Y j ht hz₁ hz₂]
  refine tsum_congr fun p ↦ ?_
  simp

private lemma descFactorial_le_add_pow (n a : ℕ) :
    n.descFactorial a ≤ (n + 1) ^ a := by
  calc n.descFactorial a ≤ n ^ a := Nat.descFactorial_le_pow n a
    _ ≤ (n + 1) ^ a := Nat.pow_le_pow_left (Nat.le_succ n) a

theorem summable_pgfMixedSeries (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (a b : ℕ) {t z₁ z₂ : ℝ} (ht : 0 ≤ t) (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦
      stateProb P X Y t p.1 p.2 *
        (((p.1.descFactorial a : ℕ) : ℝ) * z₁ ^ (p.1 - a)) *
        (((p.2.descFactorial b : ℕ) : ℝ) * z₂ ^ (p.2 - b))) := by
  have hdom := summable_stateProb_mul_pow_add (P := P) (X := X) (Y := Y)
    hlam hmu hlam_nn hmu_nn j (a + b) ht
  refine Summable.of_norm_bounded hdom fun p ↦ ?_
  have hsp := stateProb_nonneg P X Y t p.1 p.2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hsp,
    Nat.abs_cast, Nat.abs_cast, abs_pow, abs_pow]
  have h1 : |z₁| ^ (p.1 - a) ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₁
  have h2 : |z₂| ^ (p.2 - b) ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₂
  have hda : (p.1.descFactorial a : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ a := by
    exact_mod_cast (descFactorial_le_add_pow p.1 a).trans (Nat.pow_le_pow_left (by omega) a)
  have hdb : (p.2.descFactorial b : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ b := by
    exact_mod_cast (descFactorial_le_add_pow p.2 b).trans (Nat.pow_le_pow_left (by omega) b)
  have ha_le : (p.1.descFactorial a : ℝ) * |z₁| ^ (p.1 - a) ≤
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ a := by
    calc (p.1.descFactorial a : ℝ) * |z₁| ^ (p.1 - a)
        ≤ (p.1.descFactorial a : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ a := by linarith
  have hb_le : (p.2.descFactorial b : ℝ) * |z₂| ^ (p.2 - b) ≤
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ b := by
    calc (p.2.descFactorial b : ℝ) * |z₂| ^ (p.2 - b)
        ≤ (p.2.descFactorial b : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ b := by linarith
  have hprod : ((p.1.descFactorial a : ℝ) * |z₁| ^ (p.1 - a)) *
      ((p.2.descFactorial b : ℝ) * |z₂| ^ (p.2 - b)) ≤
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + b) := by
    rw [pow_add]
    exact mul_le_mul ha_le hb_le (by positivity) (by positivity)
  rw [mul_assoc, mul_comm (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + b))]
  exact mul_le_mul_of_nonneg_left hprod hsp

theorem hasDerivWithinAt_pgfMixedSeries_z1 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (a b : ℕ) {t z₁ z₂ : ℝ} (ht : 0 ≤ t)
    (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun u ↦ pgfMixedSeries P X Y a b u z₂ t)
      (pgfMixedSeries P X Y (a + 1) b z₁ z₂ t) (Set.Icc (-1) 1) z₁ := by
  have hz₂' : |z₂| ≤ 1 := abs_le.mpr hz₂
  obtain ⟨M, _, hdom⟩ := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j (a + 1 + b) ht
  have hd_term : ∀ p : ℕ × ℕ, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt
        (fun x ↦ stateProb P X Y t p.1 p.2 *
          (((p.1.descFactorial a : ℕ) : ℝ) * x ^ (p.1 - a)) *
          (((p.2.descFactorial b : ℕ) : ℝ) * z₂ ^ (p.2 - b)))
        (stateProb P X Y t p.1 p.2 *
          (((p.1.descFactorial (a + 1) : ℕ) : ℝ) * u ^ (p.1 - (a + 1))) *
          (((p.2.descFactorial b : ℕ) : ℝ) * z₂ ^ (p.2 - b)))
        (Set.Icc (-1) 1) u := fun p u _ ↦ by
    have hp := (hasDerivAt_pow (p.1 - a) u).hasDerivWithinAt (s := Set.Icc (-1) 1)
    have hmul := ((hp.const_mul ((p.1.descFactorial a : ℕ) : ℝ)).const_mul
      (stateProb P X Y t p.1 p.2)).mul_const (((p.2.descFactorial b : ℕ) : ℝ) * z₂ ^ (p.2 - b))
    refine hmul.congr_deriv ?_
    have hdesc_cast : ((p.1.descFactorial (a + 1) : ℕ) : ℝ) =
        ((p.1 - a : ℕ) : ℝ) * ((p.1.descFactorial a : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_succ p.1 a
    have hpow : p.1 - a - 1 = p.1 - (a + 1) := by omega
    rw [hdesc_cast, hpow]
    ring
  have hbd_term : ∀ p : ℕ × ℕ, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      ‖stateProb P X Y t p.1 p.2 *
          (((p.1.descFactorial (a + 1) : ℕ) : ℝ) * u ^ (p.1 - (a + 1))) *
          (((p.2.descFactorial b : ℕ) : ℝ) * z₂ ^ (p.2 - b))‖ ≤
        M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun p u hu ↦ by
    have hu' : |u| ≤ 1 := abs_le.mpr hu
    have hsp := stateProb_nonneg P X Y t p.1 p.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hsp,
      Nat.abs_cast, Nat.abs_cast, abs_pow, abs_pow]
    have h1 : |u| ^ (p.1 - (a + 1)) ≤ 1 := pow_le_one₀ (abs_nonneg _) hu'
    have h2 : |z₂| ^ (p.2 - b) ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₂'
    have hda : (p.1.descFactorial (a + 1) : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + 1) := by
      exact_mod_cast (descFactorial_le_add_pow p.1 (a + 1)).trans
        (Nat.pow_le_pow_left (by omega) (a + 1))
    have hdb : (p.2.descFactorial b : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ b := by
      exact_mod_cast (descFactorial_le_add_pow p.2 b).trans (Nat.pow_le_pow_left (by omega) b)
    have ha_le : (p.1.descFactorial (a + 1) : ℝ) * |u| ^ (p.1 - (a + 1)) ≤
        ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + 1) := by
      calc (p.1.descFactorial (a + 1) : ℝ) * |u| ^ (p.1 - (a + 1))
          ≤ (p.1.descFactorial (a + 1) : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + 1) := by linarith
    have hb_le : (p.2.descFactorial b : ℝ) * |z₂| ^ (p.2 - b) ≤
        ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ b := by
      calc (p.2.descFactorial b : ℝ) * |z₂| ^ (p.2 - b)
          ≤ (p.2.descFactorial b : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ b := by linarith
    have hprod : ((p.1.descFactorial (a + 1) : ℝ) * |u| ^ (p.1 - (a + 1))) *
        ((p.2.descFactorial b : ℝ) * |z₂| ^ (p.2 - b)) ≤
        ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + 1 + b) := by
      rw [pow_add]
      exact mul_le_mul ha_le hb_le (by positivity) (by positivity)
    calc stateProb P X Y t p.1 p.2 *
          ((p.1.descFactorial (a + 1) : ℝ) * |u| ^ (p.1 - (a + 1))) *
          ((p.2.descFactorial b : ℝ) * |z₂| ^ (p.2 - b))
        = stateProb P X Y t p.1 p.2 *
            (((p.1.descFactorial (a + 1) : ℝ) * |u| ^ (p.1 - (a + 1))) *
            ((p.2.descFactorial b : ℝ) * |z₂| ^ (p.2 - b))) := by ring
      _ ≤ stateProb P X Y t p.1 p.2 * ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + 1 + b) :=
          mul_le_mul_of_nonneg_left hprod hsp
      _ = ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + 1 + b) * stateProb P X Y t p.1 p.2 := mul_comm _ _
      _ ≤ M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := hdom t ⟨ht, le_rfl⟩ p
  exact hasDerivWithinAt_tsum_Icc (summable_inv_cube_prod.mul_left M) hd_term hbd_term
    (fun u hu ↦ summable_pgfMixedSeries P X Y hlam hmu hlam_nn hmu_nn j a b ht
      (abs_le.mpr hu) hz₂') hz₁

theorem hasDerivWithinAt_pgfMixedSeries_z2 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (a b : ℕ) {t z₁ z₂ : ℝ} (ht : 0 ≤ t)
    (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun v ↦ pgfMixedSeries P X Y a b z₁ v t)
      (pgfMixedSeries P X Y a (b + 1) z₁ z₂ t) (Set.Icc (-1) 1) z₂ := by
  have hz₁' : |z₁| ≤ 1 := abs_le.mpr hz₁
  obtain ⟨M, _, hdom⟩ := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j (a + (b + 1)) ht
  have hd_term : ∀ p : ℕ × ℕ, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt
        (fun x ↦ stateProb P X Y t p.1 p.2 *
          (((p.1.descFactorial a : ℕ) : ℝ) * z₁ ^ (p.1 - a)) *
          (((p.2.descFactorial b : ℕ) : ℝ) * x ^ (p.2 - b)))
        (stateProb P X Y t p.1 p.2 *
          (((p.1.descFactorial a : ℕ) : ℝ) * z₁ ^ (p.1 - a)) *
          (((p.2.descFactorial (b + 1) : ℕ) : ℝ) * v ^ (p.2 - (b + 1))))
        (Set.Icc (-1) 1) v := fun p v _ ↦ by
    have hp := (hasDerivAt_pow (p.2 - b) v).hasDerivWithinAt (s := Set.Icc (-1) 1)
    have hmul := (hp.const_mul ((p.2.descFactorial b : ℕ) : ℝ)).const_mul
      (stateProb P X Y t p.1 p.2 * (((p.1.descFactorial a : ℕ) : ℝ) * z₁ ^ (p.1 - a)))
    refine hmul.congr_deriv ?_
    have hdesc_cast : ((p.2.descFactorial (b + 1) : ℕ) : ℝ) =
        ((p.2 - b : ℕ) : ℝ) * ((p.2.descFactorial b : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_succ p.2 b
    have hpow : p.2 - b - 1 = p.2 - (b + 1) := by omega
    rw [hdesc_cast, hpow]
    ring
  have hbd_term : ∀ p : ℕ × ℕ, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      ‖stateProb P X Y t p.1 p.2 *
          (((p.1.descFactorial a : ℕ) : ℝ) * z₁ ^ (p.1 - a)) *
          (((p.2.descFactorial (b + 1) : ℕ) : ℝ) * v ^ (p.2 - (b + 1)))‖ ≤
        M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun p v hv ↦ by
    have hv' : |v| ≤ 1 := abs_le.mpr hv
    have hsp := stateProb_nonneg P X Y t p.1 p.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hsp,
      Nat.abs_cast, Nat.abs_cast, abs_pow, abs_pow]
    have h1 : |z₁| ^ (p.1 - a) ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₁'
    have h2 : |v| ^ (p.2 - (b + 1)) ≤ 1 := pow_le_one₀ (abs_nonneg _) hv'
    have hda : (p.1.descFactorial a : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ a := by
      exact_mod_cast (descFactorial_le_add_pow p.1 a).trans (Nat.pow_le_pow_left (by omega) a)
    have hdb : (p.2.descFactorial (b + 1) : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (b + 1) := by
      exact_mod_cast (descFactorial_le_add_pow p.2 (b + 1)).trans
        (Nat.pow_le_pow_left (by omega) (b + 1))
    have ha_le : (p.1.descFactorial a : ℝ) * |z₁| ^ (p.1 - a) ≤
        ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ a := by
      calc (p.1.descFactorial a : ℝ) * |z₁| ^ (p.1 - a)
          ≤ (p.1.descFactorial a : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ a := by linarith
    have hb_le : (p.2.descFactorial (b + 1) : ℝ) * |v| ^ (p.2 - (b + 1)) ≤
        ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (b + 1) := by
      calc (p.2.descFactorial (b + 1) : ℝ) * |v| ^ (p.2 - (b + 1))
          ≤ (p.2.descFactorial (b + 1) : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (b + 1) := by linarith
    have hprod : ((p.1.descFactorial a : ℝ) * |z₁| ^ (p.1 - a)) *
        ((p.2.descFactorial (b + 1) : ℝ) * |v| ^ (p.2 - (b + 1))) ≤
        ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + (b + 1)) := by
      rw [pow_add]
      exact mul_le_mul ha_le hb_le (by positivity) (by positivity)
    calc stateProb P X Y t p.1 p.2 *
          ((p.1.descFactorial a : ℝ) * |z₁| ^ (p.1 - a)) *
          ((p.2.descFactorial (b + 1) : ℝ) * |v| ^ (p.2 - (b + 1)))
        = stateProb P X Y t p.1 p.2 *
            (((p.1.descFactorial a : ℝ) * |z₁| ^ (p.1 - a)) *
            ((p.2.descFactorial (b + 1) : ℝ) * |v| ^ (p.2 - (b + 1)))) := by ring
      _ ≤ stateProb P X Y t p.1 p.2 * ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + (b + 1)) :=
          mul_le_mul_of_nonneg_left hprod hsp
      _ = ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (a + (b + 1)) * stateProb P X Y t p.1 p.2 := mul_comm _ _
      _ ≤ M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := hdom t ⟨ht, le_rfl⟩ p
  exact hasDerivWithinAt_tsum_Icc (summable_inv_cube_prod.mul_left M) hd_term hbd_term
    (fun v hv ↦ summable_pgfMixedSeries P X Y hlam hmu hlam_nn hmu_nn j a b ht hz₁'
      (abs_le.mpr hv)) hz₂

theorem derivWithin_bivariatePGF_z1_eq_pgfMixedSeries (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t z₁ z₂ : ℝ} (ht : 0 ≤ t) (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) :
    derivWithin (fun u ↦ bivariatePGF P X Y u z₂ t) (Set.Icc (-1) 1) z₁ =
      pgfMixedSeries P X Y 1 0 z₁ z₂ t := by
  rw [derivWithin_bivariatePGF_z1 P X Y hlam hmu hlam_nn hmu_nn j ht hz₁ hz₂, pgfMixedSeries_def]
  refine tsum_congr fun p ↦ ?_
  simp

theorem derivWithin_bivariatePGF_time_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ z₂ t : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) :
    derivWithin (fun s ↦ bivariatePGF P X Y z₁ z₂ s) (Set.Ici 0) t =
      (-z₁ * lam t * (1 - z₁) + mu t * (z₂ - z₁)) * pgfMixedSeries P X Y 1 0 z₁ z₂ t := by
  rw [(hasDerivWithinAt_bivariatePGF_pde P X Y hlam hmu hlam_nn hmu_nn j hz₁ hz₂ ht).derivWithin
    (uniqueDiffOn_Ici 0 t ht),
    derivWithin_bivariatePGF_z1_eq_pgfMixedSeries P X Y hlam hmu hlam_nn hmu_nn j ht hz₁ hz₂]

/-- **Eq. `\label{derz2PGF}`**: differentiating `∂_t G_j` with respect to `z₂` on `[-1, 1]`. -/
theorem hasDerivWithinAt_bivariatePGF_dt_z2 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ z₂ t : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun v ↦ derivWithin (fun s ↦ bivariatePGF P X Y z₁ v s) (Set.Ici 0) t)
      ((-z₁ * lam t * (1 - z₁) + mu t * (z₂ - z₁)) * pgfMixedSeries P X Y 1 1 z₁ z₂ t +
        mu t * pgfMixedSeries P X Y 1 0 z₁ z₂ t)
      (Set.Icc (-1) 1) z₂ := by
  have hd_c : HasDerivWithinAt (fun v ↦ -z₁ * lam t * (1 - z₁) + mu t * (v - z₁))
      (mu t) (Set.Icc (-1) 1) z₂ := by
    have hd_sub := (hasDerivWithinAt_id z₂ (Set.Icc (-1) 1)).sub_const z₁
    have hd := (hasDerivWithinAt_const z₂ (Set.Icc (-1) 1) (-z₁ * lam t * (1 - z₁))).add
      (hd_sub.const_mul (mu t))
    exact hd.congr_deriv (by ring)
  have hd_s := hasDerivWithinAt_pgfMixedSeries_z2 P X Y hlam hmu hlam_nn hmu_nn j 1 0 ht hz₁ hz₂
  have hprod : HasDerivWithinAt
      (fun v ↦ (-z₁ * lam t * (1 - z₁) + mu t * (v - z₁)) * pgfMixedSeries P X Y 1 0 z₁ v t)
      ((-z₁ * lam t * (1 - z₁) + mu t * (z₂ - z₁)) * pgfMixedSeries P X Y 1 1 z₁ z₂ t +
        mu t * pgfMixedSeries P X Y 1 0 z₁ z₂ t)
      (Set.Icc (-1) 1) z₂ :=
    (hd_c.mul hd_s).congr_deriv (by ring)
  refine hprod.congr (fun v hv ↦ ?_) ?_
  · exact derivWithin_bivariatePGF_time_eq P X Y hlam hmu hlam_nn hmu_nn j hz₁ hv ht
  · exact derivWithin_bivariatePGF_time_eq P X Y hlam hmu hlam_nn hmu_nn j hz₁ hz₂ ht

/-- **Eq. `\label{der2z2PGF}`**: second `z₂`-derivative of `∂_t G_j` on `[-1, 1]`. -/
theorem hasDerivWithinAt_bivariatePGF_dt_z2_z2 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ z₂ t : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun v ↦ (-z₁ * lam t * (1 - z₁) + mu t * (v - z₁)) *
        pgfMixedSeries P X Y 1 1 z₁ v t + mu t * pgfMixedSeries P X Y 1 0 z₁ v t)
      ((-z₁ * lam t * (1 - z₁) + mu t * (z₂ - z₁)) * pgfMixedSeries P X Y 1 2 z₁ z₂ t +
        2 * mu t * pgfMixedSeries P X Y 1 1 z₁ z₂ t)
      (Set.Icc (-1) 1) z₂ := by
  have hd_c : HasDerivWithinAt (fun v ↦ -z₁ * lam t * (1 - z₁) + mu t * (v - z₁))
      (mu t) (Set.Icc (-1) 1) z₂ := by
    have hd_sub := (hasDerivWithinAt_id z₂ (Set.Icc (-1) 1)).sub_const z₁
    have hd := (hasDerivWithinAt_const z₂ (Set.Icc (-1) 1) (-z₁ * lam t * (1 - z₁))).add
      (hd_sub.const_mul (mu t))
    exact hd.congr_deriv (by ring)
  have hd_s11 := hasDerivWithinAt_pgfMixedSeries_z2 P X Y hlam hmu hlam_nn hmu_nn j 1 1 ht hz₁ hz₂
  have hd_s10 := hasDerivWithinAt_pgfMixedSeries_z2 P X Y hlam hmu hlam_nn hmu_nn j 1 0 ht hz₁ hz₂
  exact ((hd_c.mul hd_s11).add (hd_s10.const_mul (mu t))).congr_deriv (by ring)

/-- **Eq. `\label{derivataG}`**: `z₁`-derivative of `∂²_{z₂ ∂t} G_j` on `[-1, 1]`. -/
theorem hasDerivWithinAt_bivariatePGF_dt_z1_z2 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ z₂ t : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun u ↦ (-u * lam t * (1 - u) + mu t * (z₂ - u)) *
        pgfMixedSeries P X Y 1 1 u z₂ t + mu t * pgfMixedSeries P X Y 1 0 u z₂ t)
      ((-z₁ * lam t * (1 - z₁) + mu t * (z₂ - z₁)) * pgfMixedSeries P X Y 2 1 z₁ z₂ t +
        mu t * pgfMixedSeries P X Y 2 0 z₁ z₂ t +
        (-lam t - mu t + 2 * z₁ * lam t) * pgfMixedSeries P X Y 1 1 z₁ z₂ t)
      (Set.Icc (-1) 1) z₁ := by
  have hd_c : HasDerivWithinAt (fun u ↦ -u * lam t * (1 - u) + mu t * (z₂ - u))
      (-lam t - mu t + 2 * z₁ * lam t) (Set.Icc (-1) 1) z₁ := by
    have hid := hasDerivWithinAt_id z₁ (Set.Icc (-1) 1)
    have h1 := (hid.neg.mul_const (lam t)).mul ((hasDerivWithinAt_const z₁ _ 1).sub hid)
    have h2 := ((hasDerivWithinAt_const z₁ (Set.Icc (-1) 1) z₂).sub hid).const_mul (mu t)
    exact (h1.add h2).congr_deriv (by
      simp only [id_eq, Pi.sub_apply, Pi.neg_apply]
      ring)
  have hd_s11 := hasDerivWithinAt_pgfMixedSeries_z1 P X Y hlam hmu hlam_nn hmu_nn j 1 1 ht hz₁ hz₂
  have hd_s10 := hasDerivWithinAt_pgfMixedSeries_z1 P X Y hlam hmu hlam_nn hmu_nn j 1 0 ht hz₁ hz₂
  exact ((hd_c.mul hd_s11).add (hd_s10.const_mul (mu t))).congr_deriv (by ring)

end MixedPGFDerivatives

end Papers.arxiv_2405_06123
