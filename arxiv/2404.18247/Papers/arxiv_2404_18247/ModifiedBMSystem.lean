module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v3), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18247.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Breitenlohner–Maison and Modified Linear Systems for `arXiv:2404.18247v3`

Formalization of Sections `\ref{sec:subsol}`–`\ref{sec:modLP}` of Cardoso–Mayorga Peña–Nampuri
(`arXiv:2404.18247v3`) under standard Lean axioms, covering dual-coordinate Hodge star
Cauchy–Riemann and harmonicity identities, the spectral parameter `τ`, the `V = 0`
Breitenlohner–Maison Lax pair, and the `V ≠ 0` modified Lax pair (including the exact
`[A_ρ, Ω]` commutator residual); see `CosetExamples2D` for the `SL(2, ℝ)/SO(2)` examples.

## Source correspondence

- `fortschr.tex` (`arXiv:2404.18247v3`), lines `423-704`
  (Section `\ref{sec:bmmod}`, Subsections 3.1–3.2).
-/

public section

namespace Papers.arxiv_2404_18247

open Matrix MeasureTheory
open scoped Topology

private lemma contDiffAt_two_partials {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra ℝ 𝕜'] {f : ℝ × ℝ → 𝕜'} {ρ v : ℝ} (hf : ContDiffAt ℝ 2 f (ρ, v)) :
    let f_ρ := fun p : ℝ × ℝ ↦ deriv (fun r ↦ f (r, p.2)) p.1
    let f_v := fun p : ℝ × ℝ ↦ deriv (fun s ↦ f (p.1, s)) p.2
    let H := fderiv ℝ (fderiv ℝ f) (ρ, v)
    HasDerivAt (fun r ↦ f (r, v)) (f_ρ (ρ, v)) ρ ∧
      HasDerivAt (fun s ↦ f (ρ, s)) (f_v (ρ, v)) v ∧
      HasDerivAt (fun r ↦ f_ρ (r, v)) (H (1, 0) (1, 0)) ρ ∧
      HasDerivAt (fun s ↦ f_ρ (ρ, s)) (H (0, 1) (1, 0)) v ∧
      HasDerivAt (fun r ↦ f_v (r, v)) (H (0, 1) (1, 0)) ρ ∧
      HasDerivAt (fun s ↦ f_v (ρ, s)) (H (0, 1) (0, 1)) v := by
  intro f_ρ f_v H
  have hf2 : ∀ᶠ p in 𝓝 (ρ, v), ContDiffAt ℝ 2 f p := hf.eventually (by simp)
  have hev_ρ : ∀ᶠ p in 𝓝 (ρ, v), f_ρ p = fderiv ℝ f p (1, 0) := by
    filter_upwards [hf2] with p hp
    have hd : HasFDerivAt f (fderiv ℝ f p) p := (hp.differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun r : ℝ ↦ (r, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hd.comp_hasDerivAt p.1 hline).deriv
  have hev_v : ∀ᶠ p in 𝓝 (ρ, v), f_v p = fderiv ℝ f p (0, 1) := by
    filter_upwards [hf2] with p hp
    have hd : HasFDerivAt f (fderiv ℝ f p) p := (hp.differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hd.comp_hasDerivAt p.2 hline).deriv
  have hf_fderiv : HasFDerivAt (fderiv ℝ f) H (ρ, v) :=
    ((hf.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt
  have hsymm : H (1, 0) (0, 1) = H (0, 1) (1, 0) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hf_ρ_fderiv : HasFDerivAt (fun p ↦ fderiv ℝ f p (1, 0))
      ((ContinuousLinearMap.apply ℝ 𝕜' (1, 0)).comp H) (ρ, v) := by
    change HasFDerivAt (ContinuousLinearMap.apply ℝ 𝕜' (1, 0) ∘ fderiv ℝ f) _ (ρ, v)
    exact (ContinuousLinearMap.apply ℝ 𝕜' (1, 0)).hasFDerivAt.comp (ρ, v) hf_fderiv
  have hf_v_fderiv : HasFDerivAt (fun p ↦ fderiv ℝ f p (0, 1))
      ((ContinuousLinearMap.apply ℝ 𝕜' (0, 1)).comp H) (ρ, v) := by
    change HasFDerivAt (ContinuousLinearMap.apply ℝ 𝕜' (0, 1) ∘ fderiv ℝ f) _ (ρ, v)
    exact (ContinuousLinearMap.apply ℝ 𝕜' (0, 1)).hasFDerivAt.comp (ρ, v) hf_fderiv
  have hd_base : HasFDerivAt f (fderiv ℝ f (ρ, v)) (ρ, v) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hline_ρ : HasFDerivAt (fun r : ℝ ↦ (r, v))
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))) ρ :=
    (hasDerivAt_id ρ).hasFDerivAt.prodMk (hasDerivAt_const ρ v).hasFDerivAt
  have hline_v : HasFDerivAt (fun s : ℝ ↦ (ρ, s))
      ((ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) v :=
    (hasDerivAt_const v ρ).hasFDerivAt.prodMk (hasDerivAt_id v).hasFDerivAt
  have h1 : HasDerivAt (fun r ↦ f (r, v)) (f_ρ (ρ, v)) ρ := by
    rw [hev_ρ.self_of_nhds]
    exact ((hd_base.comp ρ hline_ρ).hasDerivAt.congr_deriv (by simp))
  have h2 : HasDerivAt (fun s ↦ f (ρ, s)) (f_v (ρ, v)) v := by
    rw [hev_v.self_of_nhds]
    exact ((hd_base.comp v hline_v).hasDerivAt.congr_deriv (by simp))
  have h3 : HasDerivAt (fun r ↦ f_ρ (r, v)) (H (1, 0) (1, 0)) ρ := by
    have hc := (hf_ρ_fderiv.comp ρ hline_ρ).hasDerivAt
    have hnh : ∀ᶠ r in 𝓝 ρ, f_ρ (r, v) = fderiv ℝ f (r, v) (1, 0) :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hev_ρ
    exact (hc.congr_of_eventuallyEq hnh).congr_deriv (by simp)
  have h4 : HasDerivAt (fun s ↦ f_ρ (ρ, s)) (H (0, 1) (1, 0)) v := by
    have hc := (hf_ρ_fderiv.comp v hline_v).hasDerivAt
    have hnh : ∀ᶠ s in 𝓝 v, f_ρ (ρ, s) = fderiv ℝ f (ρ, s) (1, 0) :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hev_ρ
    exact (hc.congr_of_eventuallyEq hnh).congr_deriv (by simp)
  have h5 : HasDerivAt (fun r ↦ f_v (r, v)) (H (0, 1) (1, 0)) ρ := by
    have hc := (hf_v_fderiv.comp ρ hline_ρ).hasDerivAt
    have hnh : ∀ᶠ r in 𝓝 ρ, f_v (r, v) = fderiv ℝ f (r, v) (0, 1) :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hev_v
    rw [← hsymm]
    exact (hc.congr_of_eventuallyEq hnh).congr_deriv (by simp)
  have h6 : HasDerivAt (fun s ↦ f_v (ρ, s)) (H (0, 1) (0, 1)) v := by
    have hc := (hf_v_fderiv.comp v hline_v).hasDerivAt
    have hnh : ∀ᶠ s in 𝓝 v, f_v (ρ, s) = fderiv ℝ f (ρ, s) (0, 1) :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hev_v
    exact (hc.congr_of_eventuallyEq hnh).congr_deriv (by simp)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### 1. Spectral Parameter `τ` and Cauchy–Riemann Relations -/

section SpectralParameter

/-- Any point on the spectral curve with `lam ≠ 0` and `rhot ≠ 0` has `τ ≠ 0`. -/
theorem bmSpectralCurve_ne_zero {R : Type*} [CommRing R] [IsDomain R] {lam rhot vt ω τ : R}
    (hcurve : bmSpectralCurve lam rhot vt ω τ) (hlam : lam ≠ 0) (hrhot : rhot ≠ 0) :
    τ ≠ 0 := by
  intro hτ
  rw [bmSpectralCurve_iff, hτ] at hcurve
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    zero_sub, neg_eq_zero] at hcurve
  exact mul_ne_zero hlam hrhot hcurve

/-- When `lam ^ 2 = 1` and `(ω - vt) ^ 2 + lam * rhot ^ 2 ≠ 0`, the spectral-curve denominator
`lam + τ ^ 2` is nonzero. -/
theorem bmSpectralCurve_add_sq_ne_zero {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {lam rhot vt ω τ : R} (hcurve : bmSpectralCurve lam rhot vt ω τ) (hlam : lam ^ 2 = 1)
    (hdisc : (ω - vt) ^ 2 + lam * rhot ^ 2 ≠ 0) :
    lam + τ ^ 2 ≠ 0 := by
  intro hzero
  have hτ2 : τ ^ 2 = -lam := eq_neg_of_add_eq_zero_right hzero
  rw [bmSpectralCurve_iff] at hcurve
  have hlin : 2 * lam * ((ω - vt) * τ - rhot) = 0 := by
    calc
      2 * lam * ((ω - vt) * τ - rhot)
          = rhot * (-lam) + 2 * lam * (ω - vt) * τ - lam * rhot := by ring
      _ = rhot * τ ^ 2 + 2 * lam * (ω - vt) * τ - lam * rhot := by rw [hτ2]
      _ = 0 := hcurve
  have h2lam : (2 : R) * lam ≠ 0 := by
    apply mul_ne_zero (NeZero.ne (2 : R))
    intro h
    rw [h, zero_pow two_ne_zero] at hlam
    exact zero_ne_one hlam
  have hrel : (ω - vt) * τ = rhot := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left h2lam)
  apply hdisc
  calc
    (ω - vt) ^ 2 + lam * rhot ^ 2
        = lam ^ 2 * (ω - vt) ^ 2 + lam * ((ω - vt) * τ) ^ 2 := by rw [hlam, one_mul, hrel]
    _ = lam * (ω - vt) ^ 2 * (lam + τ ^ 2) := by ring
    _ = 0 := by rw [hzero, mul_zero]

/-- The real spectral branches `bmTauReal` satisfy the Breitenlohner–Maison spectral curve
equation whenever `(ω - vt) ^ 2 + lam * rhot ^ 2 ≥ 0`, `rhot ≠ 0`, `lam ^ 2 = 1`, and
`sgn ^ 2 = 1`. -/
theorem bmTauReal_mem_bmSpectralCurve {lam sgn ω rhot vt : ℝ}
    (hlam : lam ^ 2 = 1) (hsgn : sgn ^ 2 = 1) (hrhot : rhot ≠ 0)
    (hdisc : 0 ≤ (ω - vt) ^ 2 + lam * rhot ^ 2) :
    bmSpectralCurve lam rhot vt ω (bmTauReal lam sgn ω rhot vt) := by
  rw [bmSpectralCurve_iff, bmTauReal_def]
  set s := Real.sqrt ((ω - vt) ^ 2 + lam * rhot ^ 2)
  have hs2 : s ^ 2 = (ω - vt) ^ 2 + lam * rhot ^ 2 := Real.sq_sqrt hdisc
  have hnum :
      rhot * ((-lam * (ω - vt) + sgn * s) / rhot) ^ 2 +
          2 * lam * (ω - vt) * ((-lam * (ω - vt) + sgn * s) / rhot) - lam * rhot =
        ((-lam ^ 2 * (ω - vt) ^ 2 + sgn ^ 2 * s ^ 2 - lam * rhot ^ 2) / rhot) := by
    field_simp [hrhot]
    ring
  rw [hnum, hlam, hsgn, hs2]
  simp

/-- Implicit partial derivative of any spectral-curve branch with respect to `rhot`. -/
theorem bmSpectralCurve_hasDerivAt_rhot {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {τ_r : 𝕜 → 𝕜} {τ_r' lam rhot₀ vt₀ ω : 𝕜}
    (hτ : HasDerivAt τ_r τ_r' rhot₀)
    (hcurve : ∀ᶠ r in 𝓝 rhot₀, bmSpectralCurve lam r vt₀ ω (τ_r r))
    (hrhot : rhot₀ ≠ 0) (hden : lam + (τ_r rhot₀) ^ 2 ≠ 0) :
    τ_r' = τ_r rhot₀ * (lam - (τ_r rhot₀) ^ 2) / (rhot₀ * (lam + (τ_r rhot₀) ^ 2)) := by
  have hcurve₀ : bmSpectralCurve lam rhot₀ vt₀ ω (τ_r rhot₀) := hcurve.self_of_nhds
  have hF :
      HasDerivAt (fun r ↦ r * (τ_r r) ^ 2 + 2 * lam * (ω - vt₀) * τ_r r - lam * r)
        (1 * (τ_r rhot₀) ^ 2 + rhot₀ * (2 * τ_r rhot₀ ^ (2 - 1) * τ_r') +
          2 * lam * (ω - vt₀) * τ_r' - lam * 1) rhot₀ := by
    have h1 := (hasDerivAt_id rhot₀).fun_mul (hτ.fun_pow 2)
    have h2 := hτ.const_mul (2 * lam * (ω - vt₀))
    have h3 := (hasDerivAt_id rhot₀).const_mul lam
    exact (h1.fun_add h2).fun_sub h3
  have hF_zero :
      HasDerivAt (fun r ↦ r * (τ_r r) ^ 2 + 2 * lam * (ω - vt₀) * τ_r r - lam * r) 0 rhot₀ := by
    refine (hasDerivAt_const rhot₀ (0 : 𝕜)).congr_of_eventuallyEq ?_
    filter_upwards [hcurve] with r hr
    exact (bmSpectralCurve_iff lam r vt₀ ω (τ_r r)).mp hr
  have heq := hF.unique hF_zero
  simp only [Nat.reduceSub, pow_one, one_mul, mul_one] at heq
  have hcoeff :
      (2 * rhot₀ * τ_r rhot₀ + 2 * lam * (ω - vt₀)) * τ_r rhot₀ =
        rhot₀ * (lam + (τ_r rhot₀) ^ 2) := by
    rw [bmSpectralCurve_iff] at hcurve₀
    linear_combination hcurve₀
  have hmul : rhot₀ * (lam + (τ_r rhot₀) ^ 2) * τ_r' =
      τ_r rhot₀ * (lam - (τ_r rhot₀) ^ 2) := by
    calc
      rhot₀ * (lam + (τ_r rhot₀) ^ 2) * τ_r'
          = τ_r rhot₀ * ((2 * rhot₀ * τ_r rhot₀ + 2 * lam * (ω - vt₀)) * τ_r') := by
            rw [← hcoeff]; ring
      _ = τ_r rhot₀ * (lam - (τ_r rhot₀) ^ 2) := by
            linear_combination τ_r rhot₀ * heq
  exact eq_div_of_mul_eq (mul_ne_zero hrhot hden) (by linear_combination hmul)

/-- Implicit partial derivative of any spectral-curve branch with respect to `vt`. -/
theorem bmSpectralCurve_hasDerivAt_vt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {τ_v : 𝕜 → 𝕜} {τ_v' lam rhot₀ vt₀ ω : 𝕜}
    (hτ : HasDerivAt τ_v τ_v' vt₀)
    (hcurve : ∀ᶠ v in 𝓝 vt₀, bmSpectralCurve lam rhot₀ v ω (τ_v v))
    (hrhot : rhot₀ ≠ 0) (hden : lam + (τ_v vt₀) ^ 2 ≠ 0) :
    τ_v' = 2 * lam * (τ_v vt₀) ^ 2 / (rhot₀ * (lam + (τ_v vt₀) ^ 2)) := by
  have hcurve₀ : bmSpectralCurve lam rhot₀ vt₀ ω (τ_v vt₀) := hcurve.self_of_nhds
  have hF :
      HasDerivAt (fun v ↦ rhot₀ * (τ_v v) ^ 2 + 2 * lam * (ω - v) * τ_v v - lam * rhot₀)
        (rhot₀ * (2 * τ_v vt₀ ^ (2 - 1) * τ_v') +
          (2 * lam * (0 - 1) * τ_v vt₀ + 2 * lam * (ω - vt₀) * τ_v') - 0) vt₀ := by
    have h1 := (hτ.fun_pow 2).const_mul rhot₀
    have hsub : HasDerivAt (fun v ↦ 2 * lam * (ω - v)) (2 * lam * (0 - 1)) vt₀ :=
      ((hasDerivAt_const vt₀ ω).fun_sub (hasDerivAt_id vt₀)).const_mul (2 * lam)
    have h2 := hsub.fun_mul hτ
    exact (h1.fun_add h2).fun_sub (hasDerivAt_const vt₀ (lam * rhot₀))
  have hF_zero :
      HasDerivAt (fun v ↦ rhot₀ * (τ_v v) ^ 2 + 2 * lam * (ω - v) * τ_v v - lam * rhot₀) 0
        vt₀ := by
    refine (hasDerivAt_const vt₀ (0 : 𝕜)).congr_of_eventuallyEq ?_
    filter_upwards [hcurve] with v hv
    exact (bmSpectralCurve_iff lam rhot₀ v ω (τ_v v)).mp hv
  have heq := hF.unique hF_zero
  simp only [Nat.reduceSub, pow_one, zero_sub, mul_neg, mul_one, sub_zero] at heq
  have hcoeff :
      (2 * rhot₀ * τ_v vt₀ + 2 * lam * (ω - vt₀)) * τ_v vt₀ =
        rhot₀ * (lam + (τ_v vt₀) ^ 2) := by
    rw [bmSpectralCurve_iff] at hcurve₀
    linear_combination hcurve₀
  have hmul : rhot₀ * (lam + (τ_v vt₀) ^ 2) * τ_v' = 2 * lam * (τ_v vt₀) ^ 2 := by
    calc
      rhot₀ * (lam + (τ_v vt₀) ^ 2) * τ_v'
          = τ_v vt₀ * ((2 * rhot₀ * τ_v vt₀ + 2 * lam * (ω - vt₀)) * τ_v') := by
            rw [← hcoeff]; ring
      _ = 2 * lam * (τ_v vt₀) ^ 2 := by
            linear_combination τ_v vt₀ * heq
  exact eq_div_of_mul_eq (mul_ne_zero hrhot hden) (by linear_combination hmul)

/-- Linear combinations of the spectral-curve partial derivatives. -/
theorem bmSpectralCurve_deriv_relations {R : Type*} [Field R] {lam rhot₀ τ₀ τ_r' τ_v' : R}
    (hrhot : rhot₀ ≠ 0) (hden : lam + τ₀ ^ 2 ≠ 0)
    (hτr : τ_r' = τ₀ * (lam - τ₀ ^ 2) / (rhot₀ * (lam + τ₀ ^ 2)))
    (hτv : τ_v' = 2 * lam * τ₀ ^ 2 / (rhot₀ * (lam + τ₀ ^ 2))) :
    -τ_v' + τ₀ * τ_r' = -(τ₀ ^ 2) / rhot₀ ∧ lam * τ_r' + τ₀ * τ_v' = lam * τ₀ / rhot₀ := by
  rw [hτr, hτv]
  constructor
  · field_simp [hrhot, hden]
    ring
  · field_simp [hrhot, hden]
    ring

/-- Explicit `rhot`-derivative of `bmTauReal` on the nondegenerate locus. -/
theorem hasDerivAt_bmTauReal_rhot {lam sgn ω rhot vt : ℝ}
    (hlam : lam ^ 2 = 1) (hsgn : sgn ^ 2 = 1) (hrhot : rhot ≠ 0)
    (hdisc : 0 < (ω - vt) ^ 2 + lam * rhot ^ 2) :
    let τ := bmTauReal lam sgn ω rhot vt
    HasDerivAt (fun r ↦ bmTauReal lam sgn ω r vt)
      (τ * (lam - τ ^ 2) / (rhot * (lam + τ ^ 2))) rhot := by
  intro τ
  have hdisc_ne : (ω - vt) ^ 2 + lam * rhot ^ 2 ≠ 0 := ne_of_gt hdisc
  have hdiff_rad :
      DifferentiableAt ℝ (fun r ↦ Real.sqrt ((ω - vt) ^ 2 + lam * r ^ 2)) rhot := by
    have hpoly : DifferentiableAt ℝ (fun r ↦ (ω - vt) ^ 2 + lam * r ^ 2) rhot :=
      (differentiableAt_const _).fun_add ((differentiableAt_fun_id.fun_pow 2).const_mul lam)
    exact hpoly.sqrt hdisc_ne
  have hdiff : DifferentiableAt ℝ (fun r ↦ bmTauReal lam sgn ω r vt) rhot := by
    have hnum : DifferentiableAt ℝ
        (fun r ↦ -lam * (ω - vt) + sgn * Real.sqrt ((ω - vt) ^ 2 + lam * r ^ 2)) rhot :=
      (differentiableAt_const _).fun_add (hdiff_rad.const_mul sgn)
    simpa only [bmTauReal_def] using hnum.fun_div differentiableAt_fun_id hrhot
  have hcurve : ∀ᶠ r in 𝓝 rhot, bmSpectralCurve lam r vt ω (bmTauReal lam sgn ω r vt) := by
    have hcont : Continuous (fun r ↦ (ω - vt) ^ 2 + lam * r ^ 2) :=
      continuous_const.add (continuous_const.mul (continuous_pow 2))
    have h_ev_pos : ∀ᶠ r in 𝓝 rhot, 0 < (ω - vt) ^ 2 + lam * r ^ 2 :=
      (hcont.continuousAt.eventually (lt_mem_nhds hdisc))
    have h_ev_ne : ∀ᶠ r in 𝓝 rhot, r ≠ 0 :=
      continuous_id.continuousAt.eventually (isOpen_ne.mem_nhds hrhot)
    filter_upwards [h_ev_pos, h_ev_ne] with r hr_pos hr_ne
    exact bmTauReal_mem_bmSpectralCurve hlam hsgn hr_ne (le_of_lt hr_pos)
  have hden : lam + τ ^ 2 ≠ 0 :=
    bmSpectralCurve_add_sq_ne_zero
      (bmTauReal_mem_bmSpectralCurve hlam hsgn hrhot (le_of_lt hdisc)) hlam hdisc_ne
  have hderiv_eq := bmSpectralCurve_hasDerivAt_rhot hdiff.hasDerivAt hcurve hrhot hden
  simpa only [τ, ← hderiv_eq] using hdiff.hasDerivAt

/-- Explicit `vt`-derivative of `bmTauReal` on the nondegenerate locus. -/
theorem hasDerivAt_bmTauReal_vt {lam sgn ω rhot vt : ℝ}
    (hlam : lam ^ 2 = 1) (hsgn : sgn ^ 2 = 1) (hrhot : rhot ≠ 0)
    (hdisc : 0 < (ω - vt) ^ 2 + lam * rhot ^ 2) :
    let τ := bmTauReal lam sgn ω rhot vt
    HasDerivAt (fun v ↦ bmTauReal lam sgn ω rhot v)
      (2 * lam * τ ^ 2 / (rhot * (lam + τ ^ 2))) vt := by
  intro τ
  have hdisc_ne : (ω - vt) ^ 2 + lam * rhot ^ 2 ≠ 0 := ne_of_gt hdisc
  have hdiff_rad :
      DifferentiableAt ℝ (fun v ↦ Real.sqrt ((ω - v) ^ 2 + lam * rhot ^ 2)) vt := by
    have hpoly : DifferentiableAt ℝ (fun v ↦ (ω - v) ^ 2 + lam * rhot ^ 2) vt :=
      (((differentiableAt_const ω).fun_sub differentiableAt_fun_id).fun_pow 2).fun_add
        (differentiableAt_const _)
    exact hpoly.sqrt hdisc_ne
  have hdiff : DifferentiableAt ℝ (fun v ↦ bmTauReal lam sgn ω rhot v) vt := by
    have hnum : DifferentiableAt ℝ
        (fun v ↦ -lam * (ω - v) + sgn * Real.sqrt ((ω - v) ^ 2 + lam * rhot ^ 2)) vt :=
      (((differentiableAt_const ω).fun_sub differentiableAt_fun_id).const_mul (-lam)).fun_add
        (hdiff_rad.const_mul sgn)
    simpa only [bmTauReal_def] using hnum.fun_div (differentiableAt_const rhot) hrhot
  have hcurve : ∀ᶠ v in 𝓝 vt, bmSpectralCurve lam rhot v ω (bmTauReal lam sgn ω rhot v) := by
    have hcont : Continuous (fun v ↦ (ω - v) ^ 2 + lam * rhot ^ 2) :=
      ((continuous_const.sub continuous_id).pow 2).add continuous_const
    have h_ev_pos : ∀ᶠ v in 𝓝 vt, 0 < (ω - v) ^ 2 + lam * rhot ^ 2 :=
      hcont.continuousAt.eventually (lt_mem_nhds hdisc)
    filter_upwards [h_ev_pos] with v hv_pos
    exact bmTauReal_mem_bmSpectralCurve hlam hsgn hrhot (le_of_lt hv_pos)
  have hden : lam + τ ^ 2 ≠ 0 :=
    bmSpectralCurve_add_sq_ne_zero
      (bmTauReal_mem_bmSpectralCurve hlam hsgn hrhot (le_of_lt hdisc)) hlam hdisc_ne
  have hderiv_eq := bmSpectralCurve_hasDerivAt_vt hdiff.hasDerivAt hcurve hrhot hden
  simpa only [τ, ← hderiv_eq] using hdiff.hasDerivAt

/-- Chain-rule PDE relations for `(τ_ρ, τ_v)` under the dual coordinate equations. -/
theorem bmTau_chain_relations {R : Type*} [Field R]
    {lam rhot τ τ_r τ_v rhot_ρ rhot_v vt_ρ vt_v τ_ρ τ_v' : R}
    (hlam : lam ^ 2 = 1)
    (hrel1 : -τ_v + τ * τ_r = -(τ ^ 2) / rhot)
    (hrel2 : lam * τ_r + τ * τ_v = lam * τ / rhot)
    (hcr1 : rhot_ρ = vt_v) (hcr2 : rhot_v = -lam * vt_ρ)
    (hτρ : τ_ρ = τ_r * rhot_ρ + τ_v * vt_ρ)
    (hτv : τ_v' = τ_r * rhot_v + τ_v * vt_v) :
    (-τ_v' + τ * τ_ρ = -(τ ^ 2 / rhot) * rhot_ρ + lam * τ / rhot * vt_ρ) ∧
      (-τ_v' + τ * τ_ρ = -(τ ^ 2 / rhot) * rhot_ρ - (τ / rhot) * rhot_v) ∧
      (lam * τ_ρ + τ * τ_v' = lam * τ / rhot * rhot_ρ - (τ ^ 2 / rhot) * rhot_v) := by
  have hvt_eq : vt_ρ = -lam * rhot_v := by
    rw [hcr2]
    linear_combination -vt_ρ * hlam
  have h1 : -τ_v' + τ * τ_ρ = -(τ ^ 2 / rhot) * rhot_ρ + lam * τ / rhot * vt_ρ := by
    calc
      -τ_v' + τ * τ_ρ
          = (-τ_v + τ * τ_r) * rhot_ρ + (lam * τ_r + τ * τ_v) * vt_ρ := by
            rw [hτρ, hτv, hcr1, hcr2]; ring
      _ = -(τ ^ 2) / rhot * rhot_ρ + lam * τ / rhot * vt_ρ := by rw [hrel1, hrel2]
      _ = -(τ ^ 2 / rhot) * rhot_ρ + lam * τ / rhot * vt_ρ := by ring
  refine ⟨h1, ?_, ?_⟩
  · calc
      -τ_v' + τ * τ_ρ = -(τ ^ 2 / rhot) * rhot_ρ + lam * τ / rhot * vt_ρ := h1
      _ = -(τ ^ 2 / rhot) * rhot_ρ - (τ / rhot) * (-lam * vt_ρ) := by ring
      _ = -(τ ^ 2 / rhot) * rhot_ρ - (τ / rhot) * rhot_v := by rw [← hcr2]
  · calc
      lam * τ_ρ + τ * τ_v'
          = (lam * τ_r + τ * τ_v) * rhot_ρ + (-τ_v + τ * τ_r) * rhot_v := by
            rw [hτρ, hτv, ← hcr1, hvt_eq]
            linear_combination -τ_v * rhot_v * hlam
      _ = lam * τ / rhot * rhot_ρ - (τ ^ 2 / rhot) * rhot_v := by
            rw [hrel1, hrel2]; ring

/-- Analytic chain-rule PDE relations for a spectral-curve parameter `τ = τ_curve (rhot, vt)`
composed with `rhot, vt : ℝ → ℝ → 𝕜` satisfying the dual coordinate equations. -/
theorem bmTau_chain_hasDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {τ_curve : 𝕜 → 𝕜 → 𝕜} {dτ : (𝕜 × 𝕜) →L[𝕜] 𝕜} {rhot vt : ℝ → ℝ → 𝕜}
    {rhot_ρ rhot_v vt_ρ vt_v lam ω : 𝕜} {ρ v : ℝ}
    (hτ : HasFDerivAt (Function.uncurry τ_curve) dτ (rhot ρ v, vt ρ v))
    (hcurve : ∀ᶠ p in 𝓝 (rhot ρ v, vt ρ v), bmSpectralCurve lam p.1 p.2 ω (τ_curve p.1 p.2))
    (hrhot_ρ : HasDerivAt (fun r ↦ rhot r v) rhot_ρ ρ)
    (hrhot_v : HasDerivAt (fun s ↦ rhot ρ s) rhot_v v)
    (hvt_ρ : HasDerivAt (fun r ↦ vt r v) vt_ρ ρ)
    (hvt_v : HasDerivAt (fun s ↦ vt ρ s) vt_v v)
    (hcr1 : rhot_ρ = vt_v) (hcr2 : rhot_v = -lam * vt_ρ)
    (hlam : lam ^ 2 = 1) (hrhot₀ : rhot ρ v ≠ 0)
    (hden : lam + (τ_curve (rhot ρ v) (vt ρ v)) ^ 2 ≠ 0) :
    let τ_ρ := dτ (1, 0) * rhot_ρ + dτ (0, 1) * vt_ρ
    let τ_v := dτ (1, 0) * rhot_v + dτ (0, 1) * vt_v
    let τ₀ := τ_curve (rhot ρ v) (vt ρ v)
    HasDerivAt (fun r ↦ τ_curve (rhot r v) (vt r v)) τ_ρ ρ ∧
      HasDerivAt (fun s ↦ τ_curve (rhot ρ s) (vt ρ s)) τ_v v ∧
      (-τ_v + τ₀ * τ_ρ = -(τ₀ ^ 2 / rhot ρ v) * rhot_ρ + lam * τ₀ / rhot ρ v * vt_ρ) ∧
      (-τ_v + τ₀ * τ_ρ = -(τ₀ ^ 2 / rhot ρ v) * rhot_ρ - (τ₀ / rhot ρ v) * rhot_v) ∧
      (lam * τ_ρ + τ₀ * τ_v = lam * τ₀ / rhot ρ v * rhot_ρ - (τ₀ ^ 2 / rhot ρ v) * rhot_v) := by
  intro τ_ρ τ_v τ₀
  have hτ_r : HasDerivAt (fun r ↦ τ_curve r (vt ρ v)) (dτ (1, 0)) (rhot ρ v) := by
    have hpair : HasDerivAt (fun r : 𝕜 ↦ (r, vt ρ v)) (1, 0) (rhot ρ v) :=
      (hasDerivAt_id (rhot ρ v)).prodMk (hasDerivAt_const (rhot ρ v) (vt ρ v))
    change HasDerivAt (Function.uncurry τ_curve ∘ fun r ↦ (r, vt ρ v)) (dτ (1, 0)) (rhot ρ v)
    exact hτ.comp_hasDerivAt (rhot ρ v) hpair
  have hτ_v' : HasDerivAt (fun s ↦ τ_curve (rhot ρ v) s) (dτ (0, 1)) (vt ρ v) := by
    have hpair : HasDerivAt (fun s : 𝕜 ↦ (rhot ρ v, s)) (0, 1) (vt ρ v) :=
      (hasDerivAt_const (vt ρ v) (rhot ρ v)).prodMk (hasDerivAt_id (vt ρ v))
    change HasDerivAt (Function.uncurry τ_curve ∘ fun s ↦ (rhot ρ v, s)) (dτ (0, 1)) (vt ρ v)
    exact hτ.comp_hasDerivAt (vt ρ v) hpair
  have hcurve_r : ∀ᶠ r in 𝓝 (rhot ρ v), bmSpectralCurve lam r (vt ρ v) ω (τ_curve r (vt ρ v)) :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hcurve
  have hcurve_v : ∀ᶠ s in 𝓝 (vt ρ v), bmSpectralCurve lam (rhot ρ v) s ω (τ_curve (rhot ρ v) s) :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hcurve
  have hd1 := bmSpectralCurve_hasDerivAt_rhot hτ_r hcurve_r hrhot₀ hden
  have hd2 := bmSpectralCurve_hasDerivAt_vt hτ_v' hcurve_v hrhot₀ hden
  obtain ⟨hr1, hr2⟩ := bmSpectralCurve_deriv_relations hrhot₀ hden hd1 hd2
  have hd_eq (a b : 𝕜) : dτ (a, b) = dτ (1, 0) * a + dτ (0, 1) * b := by
    have hab : (a, b) = a • ((1 : 𝕜), (0 : 𝕜)) + b • ((0 : 𝕜), (1 : 𝕜)) := by ext <;> simp
    rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hcomp_ρ : HasDerivAt (fun r ↦ τ_curve (rhot r v) (vt r v)) τ_ρ ρ := by
    have h := ((hτ.restrictScalars ℝ).comp ρ
      (hrhot_ρ.hasFDerivAt.prodMk hvt_ρ.hasFDerivAt)).hasDerivAt
    refine h.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    change dτ (rhot_ρ, vt_ρ) = τ_ρ
    rw [hd_eq]
  have hcomp_v : HasDerivAt (fun s ↦ τ_curve (rhot ρ s) (vt ρ s)) τ_v v := by
    have h := ((hτ.restrictScalars ℝ).comp v
      (hrhot_v.hasFDerivAt.prodMk hvt_v.hasFDerivAt)).hasDerivAt
    refine h.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    change dτ (rhot_v, vt_v) = τ_v
    rw [hd_eq]
  exact ⟨hcomp_ρ, hcomp_v, bmTau_chain_relations hlam hr1 hr2 hcr1 hcr2 rfl rfl⟩

/-- Equivalence between the 2D Hodge-star dual coordinate equations `(429)-(431)`
(`⋆ d rhot = -lam d vt`, `⋆ d vt = d rhot`) and the Cauchy–Riemann system
`∂_ρ rhot = ∂_v vt`, `∂_v rhot = -lam ∂_ρ vt` (`fortschr.tex:489`). -/
theorem hodgeStar2D_dualCoord_iff {lam : ℝ} (hlam : lam ^ 2 = 1)
    (rhot_ρ rhot_v vt_ρ vt_v : ℝ) :
    (hodgeStar2D lam (rhot_ρ, rhot_v) = -(lam • (vt_ρ, vt_v)) ↔
      hodgeStar2D lam (vt_ρ, vt_v) = (rhot_ρ, rhot_v)) ∧
      (hodgeStar2D lam (vt_ρ, vt_v) = (rhot_ρ, rhot_v) ↔
        rhot_ρ = vt_v ∧ rhot_v = -lam * vt_ρ) := by
  have h2 : hodgeStar2D lam (vt_ρ, vt_v) = (rhot_ρ, rhot_v) ↔
      rhot_ρ = vt_v ∧ rhot_v = -lam * vt_ρ := by
    rw [hodgeStar2D_def, Prod.mk.injEq, smul_eq_mul, neg_mul]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨ha.symm, hb.symm⟩, fun ⟨ha, hb⟩ ↦ ⟨ha.symm, hb.symm⟩⟩
  have h1 : hodgeStar2D lam (rhot_ρ, rhot_v) = -(lam • (vt_ρ, vt_v)) ↔
      rhot_ρ = vt_v ∧ rhot_v = -lam * vt_ρ := by
    rw [hodgeStar2D_def, Prod.smul_mk, Prod.neg_mk, Prod.mk.injEq]
    dsimp only
    simp only [smul_eq_mul]
    rcases sq_eq_one_iff.mp hlam with rfl | rfl <;> constructor <;> rintro ⟨ha, hb⟩ <;>
      constructor <;> linarith
  exact ⟨h1.trans h2.symm, h2⟩

/-- Equivalence between the coupled 2D Hodge-star dual coordinate system and the Cauchy–Riemann
relations (`fortschr.tex:489`). -/
theorem hodgeStar2D_dualCoord_pair_iff {lam : ℝ} (hlam : lam ^ 2 = 1)
    (rhot_ρ rhot_v vt_ρ vt_v : ℝ) :
    (hodgeStar2D lam (rhot_ρ, rhot_v) = -(lam • (vt_ρ, vt_v)) ∧
        hodgeStar2D lam (vt_ρ, vt_v) = (rhot_ρ, rhot_v)) ↔
      (rhot_ρ = vt_v ∧ rhot_v = -lam * vt_ρ) := by
  obtain ⟨h12, h23⟩ := hodgeStar2D_dualCoord_iff hlam rhot_ρ rhot_v vt_ρ vt_v
  exact ⟨fun h ↦ h23.mp h.2, fun h ↦ ⟨(h12.trans h23).mpr h, h23.mpr h⟩⟩

/-- Any `C²` pair `(rhot₀, vt₀)` satisfying the dual-coordinate Cauchy–Riemann system near
`(ρ, v)` solves `lam ∂_ρ² rhot₀ + ∂_v² rhot₀ = 0` and `lam ∂_ρ² vt₀ + ∂_v² vt₀ = 0`
(`fortschr.tex:425, 429-431, 470, 489-493`). -/
theorem harmonic_of_cauchyRiemann2D {lam : ℝ} (hlam : lam ^ 2 = 1)
    {rhot₀ vt₀ : ℝ → ℝ → ℝ} {ρ v : ℝ}
    (hr : ContDiffAt ℝ 2 (Function.uncurry rhot₀) (ρ, v))
    (hv : ContDiffAt ℝ 2 (Function.uncurry vt₀) (ρ, v))
    (hcr : ∀ᶠ p : ℝ × ℝ in 𝓝 (ρ, v),
      partialRho rhot₀ p.1 p.2 = partialV vt₀ p.1 p.2 ∧
      partialV rhot₀ p.1 p.2 = -lam * partialRho vt₀ p.1 p.2) :
    lam * partialRho (partialRho rhot₀) ρ v + partialV (partialV rhot₀) ρ v = 0 ∧
      lam * partialRho (partialRho vt₀) ρ v + partialV (partialV vt₀) ρ v = 0 := by
  obtain ⟨_, _, hr3, hr4, hr5, hr6⟩ := contDiffAt_two_partials hr
  obtain ⟨_, _, hv3, hv4, hv5, hv6⟩ := contDiffAt_two_partials hv
  simp only [Function.uncurry_apply_pair, ← partialRho_def, ← partialV_def]
    at hr3 hr4 hr5 hr6 hv3 hv4 hv5 hv6
  have hcr_r : ∀ᶠ r in 𝓝 ρ,
      partialRho rhot₀ r v = partialV vt₀ r v ∧
      partialV rhot₀ r v = -lam * partialRho vt₀ r v :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hcr
  have hcr_v : ∀ᶠ s in 𝓝 v,
      partialRho rhot₀ ρ s = partialV vt₀ ρ s ∧
      partialV rhot₀ ρ s = -lam * partialRho vt₀ ρ s :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hcr
  have hrr_eq : partialRho (partialRho rhot₀) ρ v =
      fderiv ℝ (fderiv ℝ (Function.uncurry vt₀)) (ρ, v) (0, 1) (1, 0) := by
    rw [partialRho_def]
    exact (hv5.congr_of_eventuallyEq (hcr_r.mono fun _ h ↦ h.1)).deriv
  have hrv_eq : partialV (partialV rhot₀) ρ v =
      -lam * fderiv ℝ (fderiv ℝ (Function.uncurry vt₀)) (ρ, v) (0, 1) (1, 0) := by
    rw [partialV_def]
    exact ((hv4.const_mul (-lam)).congr_of_eventuallyEq (hcr_v.mono fun _ h ↦ h.2)).deriv
  have hvr_eq : fderiv ℝ (fderiv ℝ (Function.uncurry rhot₀)) (ρ, v) (0, 1) (1, 0) =
      -lam * partialRho (partialRho vt₀) ρ v := by
    have h1 := hr5.unique ((hv3.const_mul (-lam)).congr_of_eventuallyEq (hcr_r.mono fun _ h ↦ h.2))
    rwa [partialRho_def, hv3.deriv]
  have hvv_eq : partialV (partialV vt₀) ρ v =
      fderiv ℝ (fderiv ℝ (Function.uncurry rhot₀)) (ρ, v) (0, 1) (1, 0) := by
    rw [partialV_def]
    exact (hr4.congr_of_eventuallyEq (hcr_v.mono fun _ h ↦ h.1.symm)).deriv
  rcases sq_eq_one_iff.mp hlam with rfl | rfl <;> constructor <;> linarith

/-- Harmonicity deduced directly from the Hodge-star dual-coordinate system
`⋆ d rhot₀ = -lam d vt₀` (`fortschr.tex:425, 429-431`). -/
theorem harmonic_of_hodgeStar2D_dualCoord {lam : ℝ} (hlam : lam ^ 2 = 1)
    {rhot₀ vt₀ : ℝ → ℝ → ℝ} {ρ v : ℝ}
    (hr : ContDiffAt ℝ 2 (Function.uncurry rhot₀) (ρ, v))
    (hv : ContDiffAt ℝ 2 (Function.uncurry vt₀) (ρ, v))
    (hstar : ∀ᶠ p : ℝ × ℝ in 𝓝 (ρ, v),
      hodgeStar2D lam (partialRho rhot₀ p.1 p.2, partialV rhot₀ p.1 p.2) =
        -(lam • (partialRho vt₀ p.1 p.2, partialV vt₀ p.1 p.2))) :
    lam * partialRho (partialRho rhot₀) ρ v + partialV (partialV rhot₀) ρ v = 0 ∧
      lam * partialRho (partialRho vt₀) ρ v + partialV (partialV vt₀) ρ v = 0 := by
  refine harmonic_of_cauchyRiemann2D hlam hr hv (hstar.mono fun p hp ↦ ?_)
  obtain ⟨h12, h23⟩ := hodgeStar2D_dualCoord_iff hlam
    (partialRho rhot₀ p.1 p.2) (partialV rhot₀ p.1 p.2)
    (partialRho vt₀ p.1 p.2) (partialV vt₀ p.1 p.2)
  exact (h12.trans h23).mp hp

end SpectralParameter

/-! ### 2. `V = 0` Breitenlohner–Maison Lax Pair -/

section BMLaxPair

/-- Equivalence between the 2D Hodge-star Breitenlohner–Maison system and the vanishing of the
differential operators `(bmOpL, bmOpM)`. -/
theorem bmLaxPair_iff_hodgeStar2D {ι R : Type*} [Fintype ι] [Ring R]
    (lam τ : R) (A_ρ A_v X X_ρ X_v : Matrix ι ι R) :
    (bmOpL τ A_ρ X X_ρ X_v = 0 ∧ bmOpM lam τ A_v X X_ρ X_v = 0) ↔
      τ • (X_ρ + A_ρ * X, X_v + A_v * X) = hodgeStar2D lam (X_ρ, X_v) := by
  rw [bmOpL_def, bmOpM_def, hodgeStar2D_def, Prod.smul_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨hL, hM⟩
    exact ⟨(neg_add_eq_zero.mp hL).symm, eq_neg_of_add_eq_zero_right hM⟩
  · rintro ⟨h1, h2⟩
    exact ⟨neg_add_eq_zero.mpr h1.symm, add_eq_zero_iff_neg_eq.mpr h2.symm⟩

private lemma hasEntryDerivAt_smul_alg {m n : Type*} {𝕜' : Type*}
    [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] {c : ℝ → 𝕜'} {c' : 𝕜'}
    {A : ℝ → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'} {t : ℝ}
    (hc : HasDerivAt c c' t) (hA : HasEntryDerivAt A A' t) :
    HasEntryDerivAt (fun s ↦ c s • A s) (c' • A t + c t • A') t := by
  rw [hasEntryDerivAt_iff] at hA ⊢
  intro i j
  simpa only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using hc.fun_mul (hA i j)

private lemma hasEntryDerivAt_const_smul_alg {m n : Type*} {𝕜' : Type*}
    [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] (c : 𝕜')
    {A : ℝ → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'} {t : ℝ}
    (hA : HasEntryDerivAt A A' t) :
    HasEntryDerivAt (fun s ↦ c • A s) (c • A') t := by
  simpa only [zero_smul, zero_add] using hasEntryDerivAt_smul_alg (hasDerivAt_const t c) hA


private lemma matrix_contDiffAt_two_partials {ι 𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra ℝ 𝕜'] {X : ℝ → ℝ → Matrix ι ι 𝕜'} {ρ v : ℝ}
    (hX : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2 i j) (ρ, v)) :
    let X_ρ := fun r s ↦ entrywiseDeriv (fun u ↦ X u s) r
    let X_v := fun r s ↦ entrywiseDeriv (fun u ↦ X r u) s
    ∃ X_ρρ X_mixed X_vv : Matrix ι ι 𝕜',
      HasEntryDerivAt (fun r ↦ X r v) (X_ρ ρ v) ρ ∧
      HasEntryDerivAt (fun s ↦ X ρ s) (X_v ρ v) v ∧
      HasEntryDerivAt (fun r ↦ X_ρ r v) X_ρρ ρ ∧
      HasEntryDerivAt (fun s ↦ X_ρ ρ s) X_mixed v ∧
      HasEntryDerivAt (fun r ↦ X_v r v) X_mixed ρ ∧
      HasEntryDerivAt (fun s ↦ X_v ρ s) X_vv v := by
  intro X_ρ X_v
  refine ⟨Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ X p.1 p.2 i j)) (ρ, v) (1, 0) (1, 0),
    Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ X p.1 p.2 i j)) (ρ, v) (0, 1) (1, 0),
    Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ X p.1 p.2 i j)) (ρ, v) (0, 1) (0, 1),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hasEntryDerivAt_iff]
    intro i j
    rcases contDiffAt_two_partials (hX i j) with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [X_ρ, X_v, entrywiseDeriv_apply, Matrix.of_apply]
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

private lemma entrywiseDeriv_eq_zero_of_eventually_zero {m n : Type*} {𝕜' : Type*}
    [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] {F : ℝ → Matrix m n 𝕜'} {t : ℝ}
    (hF : ∀ᶠ s in 𝓝 t, F s = 0) : entrywiseDeriv F t = 0 := by
  have hd : HasEntryDerivAt F 0 t := by
    rw [hasEntryDerivAt_iff]
    intro i j
    refine (hasDerivAt_const t (0 : 𝕜')).congr_of_eventuallyEq ?_
    filter_upwards [hF] with s hs
    simp [hs]
  exact hd.entrywiseDeriv_eq

/-- Off-shell commutator identity for the `V = 0` Breitenlohner–Maison Lax pair. -/
theorem bmLaxCommutator_offShell {ι 𝕜' : Type*} [Fintype ι] [NontriviallyNormedField 𝕜']
    [NormedAlgebra ℝ 𝕜'] {X A_ρ A_v : ℝ → ℝ → Matrix ι ι 𝕜'} {τ : ℝ → ℝ → 𝕜'}
    {A_ρ_ρ A_ρ_v A_v_ρ A_v_v : Matrix ι ι 𝕜'} {lam τ_ρ τ_v : 𝕜'} {ρ v : ℝ}
    (hX : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2 i j) (ρ, v))
    (hτρ : HasDerivAt (fun r ↦ τ r v) τ_ρ ρ) (hτv : HasDerivAt (fun s ↦ τ ρ s) τ_v v)
    (hAρρ : HasEntryDerivAt (fun r ↦ A_ρ r v) A_ρ_ρ ρ)
    (hAρv : HasEntryDerivAt (fun s ↦ A_ρ ρ s) A_ρ_v v)
    (hAvρ : HasEntryDerivAt (fun r ↦ A_v r v) A_v_ρ ρ)
    (hAvv : HasEntryDerivAt (fun s ↦ A_v ρ s) A_v_v v) :
    let X_ρ := fun r s ↦ entrywiseDeriv (fun u ↦ X u s) r
    let X_v := fun r s ↦ entrywiseDeriv (fun u ↦ X r u) s
    let L_f := fun r s ↦ bmOpL (τ r s) (A_ρ r s) (X r s) (X_ρ r s) (X_v r s)
    let M_f := fun r s ↦ bmOpM lam (τ r s) (A_v r s) (X r s) (X_ρ r s) (X_v r s)
    (-entrywiseDeriv (fun s ↦ M_f ρ s) v +
        τ ρ v • (entrywiseDeriv (fun r ↦ M_f r v) ρ + A_ρ ρ v * M_f ρ v)) -
      (lam • entrywiseDeriv (fun r ↦ L_f r v) ρ +
        τ ρ v • (entrywiseDeriv (fun s ↦ L_f ρ s) v + A_v ρ v * L_f ρ v)) =
      (-τ_v + τ ρ v * τ_ρ) • (X_v ρ v + A_v ρ v * X ρ v) -
        (lam * τ_ρ + τ ρ v * τ_v) • (X_ρ ρ v + A_ρ ρ v * X ρ v) -
        τ ρ v • (lam • A_ρ_ρ + A_v_v) * X ρ v +
        (τ ρ v) ^ 2 • curvature2D (A_ρ ρ v) (A_v ρ v) A_v_ρ A_ρ_v * X ρ v := by
  intro X_ρ X_v L_f M_f
  obtain ⟨X_ρρ, X_mixed, X_vv, hXρ, hXv, hXρρ, hXρv, hXvρ, hXvv⟩ :=
    matrix_contDiffAt_two_partials hX
  have hMv : HasEntryDerivAt (fun s ↦ M_f ρ s)
      (lam • X_mixed + (τ_v • (X_v ρ v + A_v ρ v * X ρ v) +
        τ ρ v • (X_vv + (A_v_v * X ρ v + A_v ρ v * X_v ρ v)))) v := by
    simp only [M_f, bmOpM_def]
    exact (hasEntryDerivAt_const_smul_alg lam hXρv).add
      (hasEntryDerivAt_smul_alg hτv (hXvv.add (hAvv.mul hXv)))
  have hMρ : HasEntryDerivAt (fun r ↦ M_f r v)
      (lam • X_ρρ + (τ_ρ • (X_v ρ v + A_v ρ v * X ρ v) +
        τ ρ v • (X_mixed + (A_v_ρ * X ρ v + A_v ρ v * X_ρ ρ v)))) ρ := by
    simp only [M_f, bmOpM_def]
    exact (hasEntryDerivAt_const_smul_alg lam hXρρ).add
      (hasEntryDerivAt_smul_alg hτρ (hXvρ.add (hAvρ.mul hXρ)))
  have hLρ : HasEntryDerivAt (fun r ↦ L_f r v)
      (-X_mixed + (τ_ρ • (X_ρ ρ v + A_ρ ρ v * X ρ v) +
        τ ρ v • (X_ρρ + (A_ρ_ρ * X ρ v + A_ρ ρ v * X_ρ ρ v)))) ρ := by
    simp only [L_f, bmOpL_def]
    exact hXvρ.neg.add (hasEntryDerivAt_smul_alg hτρ (hXρρ.add (hAρρ.mul hXρ)))
  have hLv : HasEntryDerivAt (fun s ↦ L_f ρ s)
      (-X_vv + (τ_v • (X_ρ ρ v + A_ρ ρ v * X ρ v) +
        τ ρ v • (X_mixed + (A_ρ_v * X ρ v + A_ρ ρ v * X_v ρ v)))) v := by
    simp only [L_f, bmOpL_def]
    exact hXvv.neg.add (hasEntryDerivAt_smul_alg hτv (hXρv.add (hAρv.mul hXv)))
  rw [hMv.entrywiseDeriv_eq, hMρ.entrywiseDeriv_eq, hLρ.entrywiseDeriv_eq, hLv.entrywiseDeriv_eq]
  simp only [L_f, M_f, bmOpL_def, bmOpM_def, curvature2D_def, adCommutator_apply, sq]
  simp only [smul_add, add_smul, smul_neg, neg_smul, mul_add, add_mul, mul_neg, neg_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, neg_add_rev, neg_neg, sub_eq_add_neg, mul_assoc]
  have hc1 : τ ρ v * lam = lam * τ ρ v := mul_comm _ _
  have hc2 : τ ρ v * τ_ρ = τ_ρ * τ ρ v := mul_comm _ _
  have hc3 : τ ρ v * τ_v = τ_v * τ ρ v := mul_comm _ _
  simp only [hc1, hc2, hc3]
  abel

/-- On-shell compatibility identity for the `V = 0` Breitenlohner–Maison Lax pair. -/
theorem bmLax_compatibility {ι 𝕜' : Type*} [Fintype ι] [NontriviallyNormedField 𝕜']
    [NormedAlgebra ℝ 𝕜'] {X A_ρ A_v : ℝ → ℝ → Matrix ι ι 𝕜'} {τ rhot : ℝ → ℝ → 𝕜'}
    {A_ρ_ρ A_ρ_v A_v_ρ A_v_v : Matrix ι ι 𝕜'} {lam τ_ρ τ_v rhot_ρ rhot_v : 𝕜'} {ρ v : ℝ}
    (hX : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2 i j) (ρ, v))
    (hτρ : HasDerivAt (fun r ↦ τ r v) τ_ρ ρ) (hτv : HasDerivAt (fun s ↦ τ ρ s) τ_v v)
    (hAρρ : HasEntryDerivAt (fun r ↦ A_ρ r v) A_ρ_ρ ρ)
    (hAρv : HasEntryDerivAt (fun s ↦ A_ρ ρ s) A_ρ_v v)
    (hAvρ : HasEntryDerivAt (fun r ↦ A_v r v) A_v_ρ ρ)
    (hAvv : HasEntryDerivAt (fun s ↦ A_v ρ s) A_v_v v)
    (hrhot₀ : rhot ρ v ≠ 0)
    (hrel1 : -τ_v + τ ρ v * τ_ρ = -(τ ρ v) ^ 2 / rhot ρ v * rhot_ρ - τ ρ v / rhot ρ v * rhot_v)
    (hrel2 : lam * τ_ρ + τ ρ v * τ_v =
      lam * τ ρ v / rhot ρ v * rhot_ρ - (τ ρ v) ^ 2 / rhot ρ v * rhot_v)
    (hsol : let X_ρ := fun r s ↦ entrywiseDeriv (fun u ↦ X u s) r
      let X_v := fun r s ↦ entrywiseDeriv (fun u ↦ X r u) s
      ∀ᶠ p : ℝ × ℝ in 𝓝 (ρ, v),
        bmOpL (τ p.1 p.2) (A_ρ p.1 p.2) (X p.1 p.2) (X_ρ p.1 p.2) (X_v p.1 p.2) = 0 ∧
        bmOpM lam (τ p.1 p.2) (A_v p.1 p.2) (X p.1 p.2) (X_ρ p.1 p.2) (X_v p.1 p.2) = 0) :
    (-τ ρ v • divCurrent2D lam (rhot ρ v) rhot_ρ rhot_v (A_ρ ρ v) (A_v ρ v) A_ρ_ρ A_v_v +
        (τ ρ v) ^ 2 • curvature2D (A_ρ ρ v) (A_v ρ v) A_v_ρ A_ρ_v) * X ρ v = 0 := by
  dsimp only at hsol
  set X_ρ := fun r s ↦ entrywiseDeriv (fun u ↦ X u s) r
  set X_v := fun r s ↦ entrywiseDeriv (fun u ↦ X r u) s
  set L_f := fun r s ↦ bmOpL (τ r s) (A_ρ r s) (X r s) (X_ρ r s) (X_v r s)
  set M_f := fun r s ↦ bmOpM lam (τ r s) (A_v r s) (X r s) (X_ρ r s) (X_v r s)
  have hL0' : bmOpL (τ ρ v) (A_ρ ρ v) (X ρ v) (X_ρ ρ v) (X_v ρ v) = 0 := hsol.self_of_nhds.1
  have hM0' : bmOpM lam (τ ρ v) (A_v ρ v) (X ρ v) (X_ρ ρ v) (X_v ρ v) = 0 := hsol.self_of_nhds.2
  have hL_ev_r : ∀ᶠ r in 𝓝 ρ, L_f r v = 0 :=
    (((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hsol).mono
      fun _ h ↦ h.1
  have hL_ev_s : ∀ᶠ s in 𝓝 v, L_f ρ s = 0 :=
    (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hsol).mono
      fun _ h ↦ h.1
  have hM_ev_r : ∀ᶠ r in 𝓝 ρ, M_f r v = 0 :=
    (((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hsol).mono
      fun _ h ↦ h.2
  have hM_ev_s : ∀ᶠ s in 𝓝 v, M_f ρ s = 0 :=
    (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hsol).mono
      fun _ h ↦ h.2
  have hcomm := bmLaxCommutator_offShell (lam := lam) hX hτρ hτv hAρρ hAρv hAvρ hAvv
  dsimp only at hcomm
  have hd1 : entrywiseDeriv (fun s ↦ M_f ρ s) v = 0 :=
    entrywiseDeriv_eq_zero_of_eventually_zero hM_ev_s
  have hd2 : entrywiseDeriv (fun r ↦ M_f r v) ρ = 0 :=
    entrywiseDeriv_eq_zero_of_eventually_zero hM_ev_r
  have hd3 : entrywiseDeriv (fun r ↦ L_f r v) ρ = 0 :=
    entrywiseDeriv_eq_zero_of_eventually_zero hL_ev_r
  have hd4 : entrywiseDeriv (fun s ↦ L_f ρ s) v = 0 :=
    entrywiseDeriv_eq_zero_of_eventually_zero hL_ev_s
  rw [hd1, hd2, hd3, hd4, hM0', hL0'] at hcomm
  simp only [neg_zero, add_zero, mul_zero, smul_zero, sub_zero] at hcomm
  have hdiff :
      (-τ ρ v • divCurrent2D lam (rhot ρ v) rhot_ρ rhot_v (A_ρ ρ v) (A_v ρ v) A_ρ_ρ A_v_v +
          (τ ρ v) ^ 2 • curvature2D (A_ρ ρ v) (A_v ρ v) A_v_ρ A_ρ_v) * X ρ v -
        ((-τ_v + τ ρ v * τ_ρ) • (X_v ρ v + A_v ρ v * X ρ v) -
          (lam * τ_ρ + τ ρ v * τ_v) • (X_ρ ρ v + A_ρ ρ v * X ρ v) -
          τ ρ v • (lam • A_ρ_ρ + A_v_v) * X ρ v +
          (τ ρ v) ^ 2 • curvature2D (A_ρ ρ v) (A_v ρ v) A_v_ρ A_ρ_v * X ρ v) =
        (τ ρ v * rhot_ρ / rhot ρ v) •
            bmOpM lam (τ ρ v) (A_v ρ v) (X ρ v) (X_ρ ρ v) (X_v ρ v) -
          (τ ρ v * rhot_v / rhot ρ v) •
            bmOpL (τ ρ v) (A_ρ ρ v) (X ρ v) (X_ρ ρ v) (X_v ρ v) := by
    rw [hrel1, hrel2, divCurrent2D_def]
    simp only [add_mul, neg_mul, smul_mul_assoc, smul_add, neg_smul]
    ext i j
    simp only [bmOpL_def, bmOpM_def, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul]
    field_simp [hrhot₀]
    ring
  rw [hL0', hM0', smul_zero, smul_zero, sub_zero, ← hcomm, sub_zero] at hdiff
  exact hdiff

/-- Vanishing of the 2D covariant divergence and curvature from two distinct nonzero spectral
parameters with invertible eigenmatrices. -/
theorem bmLax_eom_of_two_spectral {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]
    {D F X₁ X₂ : Matrix ι ι R} {τ₁ τ₂ : R}
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hdiff : τ₁ ≠ τ₂)
    (hX₁ : IsUnit X₁) (hX₂ : IsUnit X₂)
    (heq₁ : (-τ₁ • D + τ₁ ^ 2 • F) * X₁ = 0)
    (heq₂ : (-τ₂ • D + τ₂ ^ 2 • F) * X₂ = 0) :
    D = 0 ∧ F = 0 := by
  have h1 : -τ₁ • D + τ₁ ^ 2 • F = 0 := hX₁.mul_left_eq_zero.mp heq₁
  have h2 : -τ₂ • D + τ₂ ^ 2 • F = 0 := hX₂.mul_left_eq_zero.mp heq₂
  have hD₁ : D = τ₁ • F := by
    have hs : τ₁⁻¹ • (-τ₁ • D + τ₁ ^ 2 • F) = 0 := by rw [h1, smul_zero]
    rw [smul_add, smul_smul, mul_neg, inv_mul_cancel₀ hτ₁, neg_smul, one_smul, smul_smul] at hs
    have hpow : τ₁⁻¹ * τ₁ ^ 2 = τ₁ := by field_simp [hτ₁]
    rw [hpow] at hs
    exact neg_add_eq_zero.mp hs
  have hD₂ : D = τ₂ • F := by
    have hs : τ₂⁻¹ • (-τ₂ • D + τ₂ ^ 2 • F) = 0 := by rw [h2, smul_zero]
    rw [smul_add, smul_smul, mul_neg, inv_mul_cancel₀ hτ₂, neg_smul, one_smul, smul_smul] at hs
    have hpow : τ₂⁻¹ * τ₂ ^ 2 = τ₂ := by field_simp [hτ₂]
    rw [hpow] at hs
    exact neg_add_eq_zero.mp hs
  have hF_sub : (τ₁ - τ₂) • F = 0 := by
    rw [sub_smul, ← hD₁, ← hD₂, sub_self]
  have hF : F = 0 := (smul_eq_zero.mp hF_sub).resolve_left (sub_ne_zero.mpr hdiff)
  exact ⟨by rw [hD₁, hF, smul_zero], hF⟩

end BMLaxPair

/-! ### 3. `V ≠ 0` Modified Lax Pair and Exact `[A_ρ, Ω]` Commutator -/

section ModifiedBMLaxPair

/-- Hodge-star equivalence for the modified Breitenlohner–Maison system when `lam ^ 2 = 1`. -/
theorem modBmLaxPair_iff_hodgeStar2D {ι R : Type*} [Fintype ι] [CommRing R]
    {lam : R} (hlam : lam ^ 2 = 1) (τ : R) (A_ρ Ω X X_ρ X_v : Matrix ι ι R) :
    (bmOpL τ A_ρ X X_ρ X_v = 0 ∧ modBmOpM lam τ Ω X X_ρ X_v = 0) ↔
      τ • (X_ρ + A_ρ * X, X_v) = hodgeStar2D lam (X_ρ + (lam • Ω) * X, X_v) := by
  rw [bmOpL_def, modBmOpM_def, hodgeStar2D_def, Prod.smul_mk, Prod.mk.injEq]
  have hstar : -(lam • (X_ρ + (lam • Ω) * X)) = -(lam • X_ρ + Ω * X) := by
    rw [smul_add, smul_mul_assoc, smul_smul, ← sq, hlam, one_smul]
  rw [hstar]
  constructor
  · rintro ⟨hL, hM⟩
    refine ⟨(neg_add_eq_zero.mp hL).symm, ?_⟩
    have hadd : τ • X_v + (lam • X_ρ + Ω * X) = 0 := by rw [← hM]; abel
    exact eq_neg_of_add_eq_zero_left hadd
  · rintro ⟨h1, h2⟩
    refine ⟨neg_add_eq_zero.mpr h1.symm, ?_⟩
    have hadd : τ • X_v + (lam • X_ρ + Ω * X) = 0 := add_eq_zero_iff_eq_neg.mpr h2
    rw [← hadd]; abel

/-- Off-shell commutator identity for the modified Breitenlohner–Maison Lax pair, retaining the
exact `τ • adCommutator (A_ρ ρ) (Ω ρ)` term omitted in the source derivation. -/
theorem modBmLaxCommutator_offShell {ι 𝕜' : Type*} [Fintype ι] [NontriviallyNormedField 𝕜']
    [NormedAlgebra ℝ 𝕜'] {X : ℝ → ℝ → Matrix ι ι 𝕜'} {A_ρ Ω : ℝ → Matrix ι ι 𝕜'}
    {τ : ℝ → ℝ → 𝕜'} {A_ρ' Ω' : Matrix ι ι 𝕜'} {lam τ_ρ τ_v : 𝕜'} {ρ v : ℝ}
    (hX : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2 i j) (ρ, v))
    (hτρ : HasDerivAt (fun r ↦ τ r v) τ_ρ ρ) (hτv : HasDerivAt (fun s ↦ τ ρ s) τ_v v)
    (hAρ : HasEntryDerivAt A_ρ A_ρ' ρ) (hΩ : HasEntryDerivAt Ω Ω' ρ) :
    let X_ρ := fun r s ↦ entrywiseDeriv (fun u ↦ X u s) r
    let X_v := fun r s ↦ entrywiseDeriv (fun u ↦ X r u) s
    let L_f := fun r s ↦ bmOpL (τ r s) (A_ρ r) (X r s) (X_ρ r s) (X_v r s)
    let M_f := fun r s ↦ modBmOpM lam (τ r s) (Ω r) (X r s) (X_ρ r s) (X_v r s)
    (-entrywiseDeriv (fun s ↦ M_f ρ s) v +
        τ ρ v • (entrywiseDeriv (fun r ↦ M_f r v) ρ + A_ρ ρ * M_f ρ v)) -
      (lam • entrywiseDeriv (fun r ↦ L_f r v) ρ +
        τ ρ v • entrywiseDeriv (fun s ↦ L_f ρ s) v + Ω ρ * L_f ρ v) =
      τ ρ v • (Ω' - lam • A_ρ' + adCommutator (A_ρ ρ) (Ω ρ)) * X ρ v +
        (-τ_v + τ ρ v * τ_ρ) • X_v ρ v -
        (lam * τ_ρ + τ ρ v * τ_v) • (X_ρ ρ v + A_ρ ρ * X ρ v) := by
  intro X_ρ X_v L_f M_f
  obtain ⟨X_ρρ, X_mixed, X_vv, hXρ, hXv, hXρρ, hXρv, hXvρ, hXvv⟩ :=
    matrix_contDiffAt_two_partials hX
  have hMv : HasEntryDerivAt (fun s ↦ M_f ρ s)
      (lam • X_mixed + (τ_v • X_v ρ v + τ ρ v • X_vv) +
        (0 * X ρ v + Ω ρ * X_v ρ v)) v := by
    simp only [M_f, modBmOpM_def]
    exact ((hasEntryDerivAt_const_smul_alg lam hXρv).add
      (hasEntryDerivAt_smul_alg hτv hXvv)).add ((HasEntryDerivAt.const (Ω ρ) v).mul hXv)
  have hMρ : HasEntryDerivAt (fun r ↦ M_f r v)
      (lam • X_ρρ + (τ_ρ • X_v ρ v + τ ρ v • X_mixed) +
        (Ω' * X ρ v + Ω ρ * X_ρ ρ v)) ρ := by
    simp only [M_f, modBmOpM_def]
    exact ((hasEntryDerivAt_const_smul_alg lam hXρρ).add
      (hasEntryDerivAt_smul_alg hτρ hXvρ)).add (hΩ.mul hXρ)
  have hLρ : HasEntryDerivAt (fun r ↦ L_f r v)
      (-X_mixed + (τ_ρ • (X_ρ ρ v + A_ρ ρ * X ρ v) +
        τ ρ v • (X_ρρ + (A_ρ' * X ρ v + A_ρ ρ * X_ρ ρ v)))) ρ := by
    simp only [L_f, bmOpL_def]
    exact hXvρ.neg.add (hasEntryDerivAt_smul_alg hτρ (hXρρ.add (hAρ.mul hXρ)))
  have hLv : HasEntryDerivAt (fun s ↦ L_f ρ s)
      (-X_vv + (τ_v • (X_ρ ρ v + A_ρ ρ * X ρ v) +
        τ ρ v • (X_mixed + (0 * X ρ v + A_ρ ρ * X_v ρ v)))) v := by
    simp only [L_f, bmOpL_def]
    exact hXvv.neg.add (hasEntryDerivAt_smul_alg hτv
      (hXρv.add ((HasEntryDerivAt.const (A_ρ ρ) v).mul hXv)))
  rw [hMv.entrywiseDeriv_eq, hMρ.entrywiseDeriv_eq, hLρ.entrywiseDeriv_eq, hLv.entrywiseDeriv_eq]
  simp only [L_f, M_f, bmOpL_def, modBmOpM_def, adCommutator_apply, zero_mul, zero_add]
  simp only [smul_add, add_smul, smul_neg, neg_smul, mul_add, add_mul,
    mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul, neg_add_rev,
    neg_neg, sub_eq_add_neg, mul_assoc]
  have hc1 : τ ρ v * lam = lam * τ ρ v := mul_comm _ _
  have hc2 : τ ρ v * τ_ρ = τ_ρ * τ ρ v := mul_comm _ _
  have hc3 : τ ρ v * τ_v = τ_v * τ ρ v := mul_comm _ _
  simp only [hc1, hc2, hc3]
  abel

/-- On-shell compatibility identity for the modified Breitenlohner–Maison system, yielding the
exact `[A_ρ, Ω]` commutator residual. -/
theorem modBmLax_compatibility_exact {ι 𝕜' : Type*} [Fintype ι] [NontriviallyNormedField 𝕜']
    [NormedAlgebra ℝ 𝕜'] {X : ℝ → ℝ → Matrix ι ι 𝕜'} {A_ρ Ω : ℝ → Matrix ι ι 𝕜'}
    {τ : ℝ → ℝ → 𝕜'} {h₀ : ℝ → 𝕜'} {A_ρ' Ω' : Matrix ι ι 𝕜'}
    {lam τ_ρ τ_v h₀' rhot₀_v_div : 𝕜'} {ρ v : ℝ}
    (hX : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2 i j) (ρ, v))
    (hτρ : HasDerivAt (fun r ↦ τ r v) τ_ρ ρ) (hτv : HasDerivAt (fun s ↦ τ ρ s) τ_v v)
    (hAρ : HasEntryDerivAt A_ρ A_ρ' ρ) (hΩ : HasEntryDerivAt Ω Ω' ρ)
    (hh₀_deriv : HasDerivAt h₀ h₀' ρ) (hh₀ : h₀ ρ ≠ 0)
    (hrel1 : -τ_v + τ ρ v * τ_ρ = -(τ ρ v) ^ 2 * (h₀' / h₀ ρ) - τ ρ v * rhot₀_v_div)
    (hrel2 : lam * τ_ρ + τ ρ v * τ_v =
      lam * τ ρ v * (h₀' / h₀ ρ) - (τ ρ v) ^ 2 * rhot₀_v_div)
    (hsol : let X_ρ := fun r s ↦ entrywiseDeriv (fun u ↦ X u s) r
      let X_v := fun r s ↦ entrywiseDeriv (fun u ↦ X r u) s
      ∀ᶠ p : ℝ × ℝ in 𝓝 (ρ, v),
        bmOpL (τ p.1 p.2) (A_ρ p.1) (X p.1 p.2) (X_ρ p.1 p.2) (X_v p.1 p.2) = 0 ∧
        modBmOpM lam (τ p.1 p.2) (Ω p.1) (X p.1 p.2) (X_ρ p.1 p.2) (X_v p.1 p.2) = 0) :
    τ ρ v • ((1 / h₀ ρ) • entrywiseDeriv (fun r ↦ h₀ r • (Ω r - lam • A_ρ r)) ρ +
        adCommutator (A_ρ ρ) (Ω ρ)) * X ρ v = 0 := by
  dsimp only at hsol
  set X_ρ := fun r s ↦ entrywiseDeriv (fun u ↦ X u s) r
  set X_v := fun r s ↦ entrywiseDeriv (fun u ↦ X r u) s
  set L_f := fun r s ↦ bmOpL (τ r s) (A_ρ r) (X r s) (X_ρ r s) (X_v r s)
  set M_f := fun r s ↦ modBmOpM lam (τ r s) (Ω r) (X r s) (X_ρ r s) (X_v r s)
  have hL0 : bmOpL (τ ρ v) (A_ρ ρ) (X ρ v) (X_ρ ρ v) (X_v ρ v) = 0 := hsol.self_of_nhds.1
  have hM0 : modBmOpM lam (τ ρ v) (Ω ρ) (X ρ v) (X_ρ ρ v) (X_v ρ v) = 0 := hsol.self_of_nhds.2
  have hL_ev_r : ∀ᶠ r in 𝓝 ρ, L_f r v = 0 :=
    (((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hsol).mono
      fun _ h ↦ h.1
  have hL_ev_s : ∀ᶠ s in 𝓝 v, L_f ρ s = 0 :=
    (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hsol).mono
      fun _ h ↦ h.1
  have hM_ev_r : ∀ᶠ r in 𝓝 ρ, M_f r v = 0 :=
    (((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hsol).mono
      fun _ h ↦ h.2
  have hM_ev_s : ∀ᶠ s in 𝓝 v, M_f ρ s = 0 :=
    (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hsol).mono
      fun _ h ↦ h.2
  have hcomm := modBmLaxCommutator_offShell (lam := lam) hX hτρ hτv hAρ hΩ
  dsimp only at hcomm
  rw [entrywiseDeriv_eq_zero_of_eventually_zero hM_ev_s,
    entrywiseDeriv_eq_zero_of_eventually_zero hM_ev_r,
    entrywiseDeriv_eq_zero_of_eventually_zero hL_ev_r,
    entrywiseDeriv_eq_zero_of_eventually_zero hL_ev_s, hM0, hL0] at hcomm
  simp only [neg_zero, add_zero, mul_zero, smul_zero, sub_zero] at hcomm
  have hprod : HasEntryDerivAt (fun r ↦ h₀ r • (Ω r - lam • A_ρ r))
      (h₀' • (Ω ρ - lam • A_ρ ρ) + h₀ ρ • (Ω' - lam • A_ρ')) ρ :=
    hasEntryDerivAt_smul_alg hh₀_deriv (hΩ.sub (hasEntryDerivAt_const_smul_alg lam hAρ))
  have hdiv : (1 / h₀ ρ) • (h₀' • (Ω ρ - lam • A_ρ ρ) + h₀ ρ • (Ω' - lam • A_ρ')) =
      (h₀' / h₀ ρ) • (Ω ρ - lam • A_ρ ρ) + (Ω' - lam • A_ρ') := by
    have hc : 1 / h₀ ρ * h₀' = h₀' / h₀ ρ := by ring
    rw [smul_add, smul_smul, smul_smul, hc, one_div, inv_mul_cancel₀ hh₀, one_smul]
  rw [hprod.entrywiseDeriv_eq, hdiv]
  have hdiff :
      τ ρ v • ((h₀' / h₀ ρ) • (Ω ρ - lam • A_ρ ρ) + (Ω' - lam • A_ρ') +
          adCommutator (A_ρ ρ) (Ω ρ)) * X ρ v -
        (τ ρ v • (Ω' - lam • A_ρ' + adCommutator (A_ρ ρ) (Ω ρ)) * X ρ v +
          (-τ_v + τ ρ v * τ_ρ) • X_v ρ v -
          (lam * τ_ρ + τ ρ v * τ_v) • (X_ρ ρ v + A_ρ ρ * X ρ v)) =
        (τ ρ v * (h₀' / h₀ ρ)) •
            modBmOpM lam (τ ρ v) (Ω ρ) (X ρ v) (X_ρ ρ v) (X_v ρ v) -
          (τ ρ v * rhot₀_v_div) •
            bmOpL (τ ρ v) (A_ρ ρ) (X ρ v) (X_ρ ρ v) (X_v ρ v) := by
    rw [hrel1, hrel2]
    simp only [smul_add, smul_sub, add_mul, sub_mul, neg_mul, smul_mul_assoc]
    ext i j
    simp only [bmOpL_def, modBmOpM_def, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hL0, hM0, smul_zero, smul_zero, sub_zero, ← hcomm, sub_zero] at hdiff
  exact hdiff

/-- Corollary isolating the `[A_ρ, Ω] = 0` condition in the modified Lax pair compatibility
equation. -/
theorem modBmLax_deriv_zero_iff_commute {ι 𝕜' : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] {h₀ : ℝ → 𝕜'} {A_ρ Ω : ℝ → Matrix ι ι 𝕜'}
    {X : Matrix ι ι 𝕜'} {lam τ : 𝕜'} {ρ : ℝ}
    (hcompat : τ • ((1 / h₀ ρ) • entrywiseDeriv (fun r ↦ h₀ r • (Ω r - lam • A_ρ r)) ρ +
        adCommutator (A_ρ ρ) (Ω ρ)) * X = 0)
    (hτ : τ ≠ 0) (hX : IsUnit X) (hh₀ : h₀ ρ ≠ 0) :
    entrywiseDeriv (fun r ↦ h₀ r • (Ω r - lam • A_ρ r)) ρ = 0 ↔
      adCommutator (A_ρ ρ) (Ω ρ) = 0 := by
  have h1 : τ • ((1 / h₀ ρ) • entrywiseDeriv (fun r ↦ h₀ r • (Ω r - lam • A_ρ r)) ρ +
      adCommutator (A_ρ ρ) (Ω ρ)) = 0 := hX.mul_left_eq_zero.mp hcompat
  have h2 : (1 / h₀ ρ) • entrywiseDeriv (fun r ↦ h₀ r • (Ω r - lam • A_ρ r)) ρ +
      adCommutator (A_ρ ρ) (Ω ρ) = 0 := (smul_eq_zero.mp h1).resolve_left hτ
  constructor
  · intro hz
    rwa [hz, smul_zero, zero_add] at h2
  · intro hc
    rw [hc, add_zero] at h2
    exact (smul_eq_zero.mp h2).resolve_left (div_ne_zero one_ne_zero hh₀)

private lemma eq_of_hasEntryDerivAt_zero {m n 𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra ℝ 𝕜'] {F : ℝ → Matrix m n 𝕜'} {ρ₀ ρ : ℝ}
    (hzero : ∀ r ∈ Set.uIcc ρ₀ ρ, HasEntryDerivAt F 0 r) : F ρ = F ρ₀ := by
  ext i j
  have hderiv : ∀ r ∈ Set.uIcc ρ₀ ρ, HasDerivAt (fun u ↦ F u i j) 0 r := fun r hr ↦ by
    simpa using (hasEntryDerivAt_iff.mp (hzero r hr)) i j
  rcases le_total ρ₀ ρ with hle | hle
  · have hu : Set.Icc ρ₀ ρ = Set.uIcc ρ₀ ρ := (Set.uIcc_of_le hle).symm
    have hcont : ContinuousOn (fun u ↦ F u i j) (Set.Icc ρ₀ ρ) := fun r hr ↦
      (hderiv r (hu ▸ hr)).continuousAt.continuousWithinAt
    have hrw : ∀ r ∈ Set.Ico ρ₀ ρ, HasDerivWithinAt (fun u ↦ F u i j) 0 (Set.Ici r) r :=
      fun r hr ↦ (hderiv r (hu ▸ Set.Ico_subset_Icc_self hr)).hasDerivWithinAt
    exact constant_of_has_deriv_right_zero hcont hrw ρ (Set.right_mem_Icc.mpr hle)
  · have hu : Set.Icc ρ ρ₀ = Set.uIcc ρ₀ ρ := (Set.uIcc_of_ge hle).symm
    have hcont : ContinuousOn (fun u ↦ F u i j) (Set.Icc ρ ρ₀) := fun r hr ↦
      (hderiv r (hu ▸ hr)).continuousAt.continuousWithinAt
    have hrw : ∀ r ∈ Set.Ico ρ ρ₀, HasDerivWithinAt (fun u ↦ F u i j) 0 (Set.Ici r) r :=
      fun r hr ↦ (hderiv r (hu ▸ Set.Ico_subset_Icc_self hr)).hasDerivWithinAt
    exact (constant_of_has_deriv_right_zero hcont hrw ρ₀ (Set.right_mem_Icc.mpr hle)).symm

/-- Integrating `∂_ρ (h₀ (Ω - λ A_ρ)) = 0` along `uIcc ρ₀ ρ` yields `Ω = λ (A_ρ - C / h₀)`. -/
theorem modBm_omega_eq_of_commute {ι 𝕜' : Type*} [Fintype ι] [NontriviallyNormedField 𝕜']
    [NormedAlgebra ℝ 𝕜'] {h₀ : ℝ → 𝕜'} {A_ρ Ω : ℝ → Matrix ι ι 𝕜'} {lam : 𝕜'} {ρ₀ ρ : ℝ}
    (hlam : lam ^ 2 = 1) (hh₀ : h₀ ρ ≠ 0)
    (hzero : ∀ r ∈ Set.uIcc ρ₀ ρ,
      HasEntryDerivAt (fun u ↦ h₀ u • (Ω u - lam • A_ρ u)) 0 r) :
    ∃ C : Matrix ι ι 𝕜',
      adCommutator (A_ρ ρ) C = -(lam * h₀ ρ) • adCommutator (A_ρ ρ) (Ω ρ) ∧
      Ω ρ = lam • (A_ρ ρ - (1 / h₀ ρ) • C) := by
  set F : ℝ → Matrix ι ι 𝕜' := fun u ↦ h₀ u • (Ω u - lam • A_ρ u)
  have hconst : F ρ = F ρ₀ := eq_of_hasEntryDerivAt_zero hzero
  have hOm : Ω ρ - lam • A_ρ ρ = (1 / h₀ ρ) • F ρ₀ := by
    have hstep : h₀ ρ • (Ω ρ - lam • A_ρ ρ) = F ρ₀ := hconst
    rw [← hstep, smul_smul, one_div, inv_mul_cancel₀ hh₀, one_smul]
  refine ⟨-(lam • F ρ₀), ?_, ?_⟩
  · have hC : -(lam • F ρ₀) = -(lam * h₀ ρ) • (Ω ρ - lam • A_ρ ρ) := by
      calc
        -(lam • F ρ₀) = -(lam • F ρ) := by rw [hconst]
        _ = -(lam * h₀ ρ) • (Ω ρ - lam • A_ρ ρ) := by
            dsimp only [F]
            rw [smul_smul, neg_smul]
    rw [hC, map_smul, map_sub, map_smul, adCommutator_self, smul_zero, sub_zero]
  · have hsum : Ω ρ = lam • A_ρ ρ + (1 / h₀ ρ) • F ρ₀ := eq_add_of_sub_eq' hOm
    have hrhs : lam • (A_ρ ρ - (1 / h₀ ρ) • -(lam • F ρ₀)) =
        lam • A_ρ ρ + (1 / h₀ ρ) • F ρ₀ := by
      rw [smul_sub, smul_neg, smul_neg, sub_neg_eq_add]
      congr 1
      calc
        lam • ((1 / h₀ ρ) • (lam • F ρ₀)) = (lam * (1 / h₀ ρ) * lam) • F ρ₀ := by
              simp only [smul_smul, mul_assoc]
        _ = (lam ^ 2 * (1 / h₀ ρ)) • F ρ₀ := by congr 1; ring
        _ = (1 / h₀ ρ) • F ρ₀ := by rw [hlam, one_mul]
    exact hsum.trans hrhs.symm

/-- Difference formula `Ω = λ (A_ρ - A_ρ|_{V=0})` when `h₀ (Ω - λ A_ρ)` is constant along
`uIcc ρ₀ ρ` and matches the `V = 0` background `-λ h₀ A_ρ0`. -/
theorem modBm_omega_sub_v0 {ι 𝕜' : Type*} [Fintype ι] [NontriviallyNormedField 𝕜']
    [NormedAlgebra ℝ 𝕜'] {h₀ : ℝ → 𝕜'} {A_ρ A_ρ0 Ω : ℝ → Matrix ι ι 𝕜'} {lam : 𝕜'} {ρ₀ ρ : ℝ}
    (hlam : lam ^ 2 = 1) (hh₀ : h₀ ρ ≠ 0)
    (hzero : ∀ r ∈ Set.uIcc ρ₀ ρ,
      HasEntryDerivAt (fun u ↦ h₀ u • (Ω u - lam • A_ρ u)) 0 r)
    (hV0 : h₀ ρ₀ • (Ω ρ₀ - lam • A_ρ ρ₀) = -(lam • (h₀ ρ • A_ρ0 ρ))) :
    adCommutator (A_ρ ρ) (A_ρ0 ρ) = -lam • adCommutator (A_ρ ρ) (Ω ρ) ∧
      Ω ρ = lam • (A_ρ ρ - A_ρ0 ρ) := by
  have hconst : h₀ ρ • (Ω ρ - lam • A_ρ ρ) = -(lam • (h₀ ρ • A_ρ0 ρ)) :=
    (eq_of_hasEntryDerivAt_zero hzero).trans hV0
  have hdiff : Ω ρ - lam • A_ρ ρ = -(lam • A_ρ0 ρ) := by
    have hmul : (1 / h₀ ρ) • (h₀ ρ • (Ω ρ - lam • A_ρ ρ)) =
        (1 / h₀ ρ) • -(lam • (h₀ ρ • A_ρ0 ρ)) := by rw [hconst]
    rw [smul_smul, one_div, inv_mul_cancel₀ hh₀, one_smul] at hmul
    rw [hmul, smul_neg, smul_smul, smul_smul]
    congr 1
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hh₀, one_mul]
  refine ⟨?_, ?_⟩
  · have hcomm : adCommutator (A_ρ ρ) (Ω ρ) = -(lam • adCommutator (A_ρ ρ) (A_ρ0 ρ)) := by
      have h1 : adCommutator (A_ρ ρ) (Ω ρ - lam • A_ρ ρ) =
          adCommutator (A_ρ ρ) (-(lam • A_ρ0 ρ)) := by rw [hdiff]
      rwa [map_sub, map_smul, adCommutator_self, smul_zero, sub_zero, map_neg, map_smul] at h1
    calc
      adCommutator (A_ρ ρ) (A_ρ0 ρ)
          = (lam ^ 2) • adCommutator (A_ρ ρ) (A_ρ0 ρ) := by rw [hlam, one_smul]
      _ = -lam • -(lam • adCommutator (A_ρ ρ) (A_ρ0 ρ)) := by
            rw [smul_neg, neg_smul, neg_neg, smul_smul, ← sq]
      _ = -lam • adCommutator (A_ρ ρ) (Ω ρ) := by rw [← hcomm]
  · calc
      Ω ρ = lam • A_ρ ρ + (Ω ρ - lam • A_ρ ρ) := (add_sub_cancel _ _).symm
      _ = lam • A_ρ ρ - lam • A_ρ0 ρ := by rw [hdiff, sub_eq_add_neg]
      _ = lam • (A_ρ ρ - A_ρ0 ρ) := (smul_sub lam (A_ρ ρ) (A_ρ0 ρ)).symm

/-- Integral representation of `Ω` via the `M`-field equation `∂_ρ (h A_ρ) = λ h G` and FTC. -/
theorem modBm_omega_integral {ι 𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra ℝ 𝕜'] [CompleteSpace 𝕜']
    {h h₀ : ℝ → 𝕜'} {A_ρ A_ρ0 G Ω : ℝ → Matrix ι ι 𝕜'} {C : Matrix ι ι 𝕜'} {lam : 𝕜'} {ρ₀ ρ : ℝ}
    (hlam : lam ^ 2 = 1) (hh : h ρ ≠ 0) (hh₀ : h₀ ρ ≠ 0)
    (hV0 : A_ρ0 ρ = (1 / h₀ ρ) • C) (hOm : Ω ρ = lam • (A_ρ ρ - A_ρ0 ρ))
    (hderiv : ∀ s ∈ Set.uIcc ρ₀ ρ,
      HasEntryDerivAt (fun u ↦ h u • A_ρ u) ((lam * h s) • G s) s)
    (hint : ∀ i j, IntervalIntegrable (fun s ↦ h s * G s i j) volume ρ₀ ρ) :
    let C₀ := h ρ₀ • A_ρ ρ₀ - C
    Ω ρ = (1 / h ρ) • (Matrix.of fun i j ↦ ∫ s in ρ₀..ρ, h s * G s i j) +
      lam • ((h₀ ρ / h ρ - 1) • A_ρ0 ρ + (1 / h ρ) • C₀) := by
  intro C₀
  have hftc : Matrix.of (fun i j ↦ ∫ s in ρ₀..ρ, h s * G s i j) =
      lam • (h ρ • A_ρ ρ - h ρ₀ • A_ρ ρ₀) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hftc_ij :
        ∫ s in ρ₀..ρ, lam * (h s * G s i j) = h ρ * A_ρ ρ i j - h ρ₀ * A_ρ ρ₀ i j := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ h u * A_ρ u i j) ?_ ((hint i j).const_mul lam)
      intro s hs
      have hd := (hasEntryDerivAt_iff.mp (hderiv s hs)) i j
      simpa only [Matrix.smul_apply, smul_eq_mul, mul_assoc] using hd
    calc
      ∫ s in ρ₀..ρ, h s * G s i j
          = lam * (lam * ∫ s in ρ₀..ρ, h s * G s i j) := by
            rw [← mul_assoc, ← sq, hlam, one_mul]
      _ = lam * ∫ s in ρ₀..ρ, lam * (h s * G s i j) := by
            rw [intervalIntegral.integral_const_mul]
      _ = lam * (h ρ * A_ρ ρ i j - h ρ₀ * A_ρ ρ₀ i j) := by rw [hftc_ij]
  have hC : C = h₀ ρ • A_ρ0 ρ := by
    rw [hV0, smul_smul, one_div, mul_inv_cancel₀ hh₀, one_smul]
  rw [hftc, smul_smul]
  have hlam_inv : (1 / h ρ) * lam = lam * (1 / h ρ) := mul_comm _ _
  rw [hlam_inv, ← smul_smul]
  have hA : h ρ • A_ρ ρ - h ρ₀ • A_ρ ρ₀ = h ρ • A_ρ ρ - h₀ ρ • A_ρ0 ρ - C₀ := by
    dsimp only [C₀]
    rw [hC]
    abel
  rw [hA, hOm]
  simp only [smul_sub, smul_add, sub_smul, smul_smul]
  have h1 : 1 / h ρ * h ρ = 1 := one_div_mul_cancel hh
  have h2 : 1 / h ρ * h₀ ρ = h₀ ρ / h ρ := by ring
  rw [h1, h2, mul_one]
  abel

end ModifiedBMLaxPair

end Papers.arxiv_2404_18247

