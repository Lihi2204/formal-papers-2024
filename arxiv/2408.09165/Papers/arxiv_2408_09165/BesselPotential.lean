module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Wang, Jizheng Huang, Yu Liu,
   "Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz
   spaces", arXiv:2408.09165, https://arxiv.org/abs/2408.09165. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_09165/README.md.
-/

public import Papers.arxiv_2408_09165.Lipschitz

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Bessel–Laguerre Potentials, Theorem 4.1, and Laguerre Fractional Integrals

Formalizes the Bessel–Laguerre potential `J_λ^α`, its eigenfunction identities,
the refutation of the paper's literal `(1 + |k|)^{-λ/2}` eigenfunction claim, Theorem 4.1, and
the Laguerre fractional integral
`I_λ^α` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_09165.besselLaguerrePotential`,
  `Papers.arxiv_2408_09165.abs_besselLaguerrePotential_le_essSup`,
  `Papers.arxiv_2408_09165.eLpNorm_top_besselLaguerrePotential_le`,
  `Papers.arxiv_2408_09165.memLp_top_besselLaguerrePotential`,
  `Papers.arxiv_2408_09165.continuousOn_besselLaguerrePotential`.
* `Papers.arxiv_2408_09165.besselLaguerrePotential_orthoLaguerrePolyMulti`,
  `Papers.arxiv_2408_09165.besselLaguerrePotential_laguerrePolyMulti`,
  `Papers.arxiv_2408_09165.besselLaguerrePotential_witness_one`,
  `Papers.arxiv_2408_09165.not_eq_besselLaguerrePotential_rpow_half`.
* `Papers.arxiv_2408_09165.poissonLaguerreSemigroup_besselLaguerrePotential`,
  `Papers.arxiv_2408_09165.eLpNorm_top_poissonLaguerreSemigroup_besselLaguerrePotential_le`,
  `Papers.arxiv_2408_09165.iteratedDeriv_poissonLaguerreSemigroup_besselLaguerrePotential`,
  `Papers.arxiv_2408_09165.besselLaguerrePotential_bounded_lipschitz`: Theorem 4.1.
* `Papers.arxiv_2408_09165.laguerreAvgZeroProj`,
  `Papers.arxiv_2408_09165.laguerreFractionalIntegral`,
  `Papers.arxiv_2408_09165.integral_laguerrePolyMulti_eq_zero`,
  `Papers.arxiv_2408_09165.laguerreFractionalIntegral_laguerrePolyMulti`.

## Source correspondence

* Section 4 (`main.tex:653-758`): `\label{eq17}`,
  Theorem 4.1, and `\label{eq19}`.
  Theorem 4.1 is generalized cleanly from `α ∈ (-1/2, ∞)^d` to
  `∀ i, -1 < α i`, matching the validity range of `Lipschitz.lean` and `PoissonSemigroup.lean`.

## Formalization Notes

* Literal `(1 + |k|)^{-λ/2}` eigenfunction formula (`main.tex:656-661`): the paper formally
  writes `J_λ^α = (I + ℒ^α)^{-λ/2}` and `J_λ^α L_k^α(x) = (1 + |k|)^{-λ/2} L_k^α(x)`
  (`main.tex:660`). However, `P_s^α L_k^α = exp (-s √|k|) L_k^α`, so the subordinated integral
  `\label{eq17}` realizes `(I + √ℒ^α)^{-λ}` with exact eigenvalue `(1 + √|k|)^{-λ}`. The
  literal `(1 + |k|)^{-λ/2}` identity is refuted under standard Lean axioms by
  `not_eq_besselLaguerrePotential_rpow_half` using `d = 1`, `α = fun _ ↦ 0`, `λ = 1`,
  `k = fun _ ↦ 1`, `x = fun _ ↦ 2 ∈ posOrthant 1` (`-(1 / 2) ≠ -(1 / √2)`).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2408_09165

/-! ### 1. Bessel–Laguerre Potential and `L^∞` / Continuity Properties -/

/-- The Bessel–Laguerre potential `J_λ^α f(x)` (`\label{eq17}`, `main.tex:668-672`):
`J_λ^α f(x) = (Γ λ)⁻¹ ∫_0^∞ s^{λ - 1} e^{-s} P_s^α f(x) ds`. -/
def besselLaguerrePotential {d : ℕ} (α : Fin d → ℝ) (lam : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (Real.Gamma lam)⁻¹ *
    ∫ s in Set.Ioi (0 : ℝ), s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x

/-- Definitional unfolding of `besselLaguerrePotential`. -/
theorem besselLaguerrePotential_def {d : ℕ} (α : Fin d → ℝ) (lam : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    besselLaguerrePotential α lam f x =
      (Real.Gamma lam)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ),
          s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x := by
  rfl

/-- Scalar homogeneity of `besselLaguerrePotential`. -/
theorem besselLaguerrePotential_const_mul {d : ℕ} (α : Fin d → ℝ) (lam c : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    besselLaguerrePotential α lam (fun y ↦ c * f y) x =
      c * besselLaguerrePotential α lam f x := by
  rw [besselLaguerrePotential_def, besselLaguerrePotential_def]
  simp_rw [poissonLaguerreSemigroup_const_mul, ← mul_assoc, mul_comm _ c, mul_assoc]
  rw [integral_const_mul]
  ring

private lemma integrableOn_rpow_sub_one_mul_exp_neg {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun s : ℝ ↦ s ^ (lam - 1) * Real.exp (-s)) (Set.Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hlam one_pos).congr_fun
    (fun s _ ↦ by dsimp only; rw [one_mul]) measurableSet_Ioi

private lemma integral_rpow_sub_one_mul_exp_neg {lam : ℝ} (hlam : 0 < lam) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ (lam - 1) * Real.exp (-s) = Real.Gamma lam := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hlam one_pos
  simpa using h

private lemma aestronglyMeasurable_poissonLaguerreSemigroup_Ioi {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    AEStronglyMeasurable (fun s ↦ poissonLaguerreSemigroup α s f x)
      (volume.restrict (Set.Ioi 0)) :=
  (contDiffOn_poissonLaguerreSemigroup_left hα hf hx).continuousOn.aestronglyMeasurable
    measurableSet_Ioi

private lemma integrableOn_bessel_integrand {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {lam : ℝ} (hlam : 0 < lam) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    IntegrableOn (fun s ↦ s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x)
      (Set.Ioi 0) := by
  have hm_w : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (lam - 1) * Real.exp (-s))
      (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.pow_const _).mul
      (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
  have hm := hm_w.mul (aestronglyMeasurable_poissonLaguerreSemigroup_Ioi hα hf hx)
  let M : ℝ := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  refine ((integrableOn_rpow_sub_one_mul_exp_neg hlam).mul_const M).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hw_nn : 0 ≤ s ^ (lam - 1) * Real.exp (-s) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
  exact mul_le_mul_of_nonneg_left (abs_poissonLaguerreSemigroup_le_essSup hα hs hf hx) hw_nn

/-- Pointwise `L^∞` contractivity of `besselLaguerrePotential` on `(0, ∞)^d`:
`|J_λ^α f x| ≤ ‖f‖_{L^∞(μ_α)}`. -/
theorem abs_besselLaguerrePotential_le_essSup {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {lam : ℝ} (hlam : 0 < lam) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    |besselLaguerrePotential α lam f x| ≤ (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
  have hΓ : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  let M : ℝ := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  have hint := integrableOn_bessel_integrand hα hlam hf hx
  rw [besselLaguerrePotential_def, abs_mul, abs_of_pos (inv_pos.mpr hΓ)]
  have hle : |∫ s in Set.Ioi (0 : ℝ),
        s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x| ≤
      Real.Gamma lam * M := by
    calc |∫ s in Set.Ioi (0 : ℝ),
            s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x|
        ≤ ∫ s in Set.Ioi (0 : ℝ),
            |s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun s ↦ s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x)
      _ ≤ ∫ s in Set.Ioi (0 : ℝ), (s ^ (lam - 1) * Real.exp (-s)) * M := by
          refine setIntegral_mono_on hint.abs
            ((integrableOn_rpow_sub_one_mul_exp_neg hlam).mul_const M) measurableSet_Ioi
            fun s (hs : 0 < s) ↦ ?_
          have hw_nn : 0 ≤ s ^ (lam - 1) * Real.exp (-s) := by positivity
          rw [abs_mul, abs_of_nonneg hw_nn]
          exact mul_le_mul_of_nonneg_left (abs_poissonLaguerreSemigroup_le_essSup hα hs hf hx)
            hw_nn
      _ = Real.Gamma lam * M := by
          rw [integral_mul_const, integral_rpow_sub_one_mul_exp_neg hlam]
  calc (Real.Gamma lam)⁻¹ * |∫ s in Set.Ioi (0 : ℝ),
          s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x|
      ≤ (Real.Gamma lam)⁻¹ * (Real.Gamma lam * M) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = M := by field_simp [hΓ.ne']

/-- Spatial continuity of `x ↦ J_λ^α f x` on `(0, ∞)^d` for `0 < λ` and `MemLp f ⊤`. -/
theorem continuousOn_besselLaguerrePotential {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {lam : ℝ} (hlam : 0 < lam) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    ContinuousOn (besselLaguerrePotential α lam f) (posOrthant d) := by
  intro x hx
  have hm_w : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (lam - 1) * Real.exp (-s))
      (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.pow_const _).mul
      (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
  have hmeas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x')
      (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [(isOpen_posOrthant d).mem_nhds hx] with x' hx'
    exact hm_w.mul (aestronglyMeasurable_poissonLaguerreSemigroup_Ioi hα hf hx')
  let M : ℝ := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  have hbound : ∀ᶠ x' in 𝓝 x, ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)),
      ‖s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x'‖ ≤
        (s ^ (lam - 1) * Real.exp (-s)) * M := by
    filter_upwards [(isOpen_posOrthant d).mem_nhds hx] with x' hx'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hw_nn : 0 ≤ s ^ (lam - 1) * Real.exp (-s) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (abs_poissonLaguerreSemigroup_le_essSup hα hs hf hx') hw_nn
  have hcont : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)),
      ContinuousAt (fun x' ↦ s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x')
        x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact continuousAt_const.mul
      ((continuousOn_poissonLaguerreSemigroup hα hs hf x hx).continuousAt
        ((isOpen_posOrthant d).mem_nhds hx))
  have hint_at : ContinuousAt
      (fun x' ↦ ∫ s in Set.Ioi (0 : ℝ),
        s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f x') x :=
    continuousAt_of_dominated hmeas hbound
      ((integrableOn_rpow_sub_one_mul_exp_neg hlam).mul_const M) hcont
  exact (continuousAt_const.mul hint_at).continuousWithinAt

private lemma aestronglyMeasurable_besselLaguerrePotential {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam : ℝ} (hlam : 0 < lam) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    AEStronglyMeasurable (besselLaguerrePotential α lam f) (laguerreMeasureMulti α) :=
  ((continuousOn_besselLaguerrePotential hα hlam hf).aestronglyMeasurable
    (measurableSet_posOrthant d)).mono_ac (laguerreMeasureMulti_absolutelyContinuous hα)

/-- `L^∞(μ_α)` contractivity of `besselLaguerrePotential`:
`eLpNorm (J_λ^α f) ⊤ μ_α ≤ eLpNorm f ⊤ μ_α` for `0 < λ`. -/
theorem eLpNorm_top_besselLaguerrePotential_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {lam : ℝ} (hlam : 0 < lam) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    eLpNorm (besselLaguerrePotential α lam f) ⊤ (laguerreMeasureMulti α) ≤
      eLpNorm f ⊤ (laguerreMeasureMulti α) := by
  have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞))
    (aestronglyMeasurable_besselLaguerrePotential hα hlam hf)
    ((ae_mem_posOrthant_laguerreMeasureMulti α).mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact abs_besselLaguerrePotential_le_essSup hα hlam hf hx)
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hle
  rwa [ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne] at hle

/-- `besselLaguerrePotential α lam` preserves `L^∞(μ_α)` for `0 < λ`. -/
theorem memLp_top_besselLaguerrePotential {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {lam : ℝ} (hlam : 0 < lam) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    MemLp (besselLaguerrePotential α lam f) ⊤ (laguerreMeasureMulti α) :=
  lt_of_le_of_lt (eLpNorm_top_besselLaguerrePotential_le hα hlam hf) hf.eLpNorm_lt_top

/-! ### 2. Eigenfunction Identities and Disproof of Literal `(1 + |k|)^{-λ/2}` Claim -/

/-- Exact eigenfunction identity for `besselLaguerrePotential` on orthonormal Laguerre
polynomials: `J_λ^α Q_k^α(x) = (1 + √|k|)^{-λ} Q_k^α(x)` for `0 < λ` and `x ∈ (0, ∞)^d`. -/
theorem besselLaguerrePotential_orthoLaguerrePolyMulti {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam : ℝ} (hlam : 0 < lam) (k : Fin d → ℕ) {x : Fin d → ℝ}
    (hx : x ∈ posOrthant d) :
    besselLaguerrePotential α lam (orthoLaguerrePolyMulti α k) x =
      (1 + Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) ^ (-lam) *
        orthoLaguerrePolyMulti α k x := by
  let r : ℝ := 1 + Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)
  have hr : 0 < r := by positivity
  have hΓ : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have heq : Set.EqOn
      (fun s ↦ s ^ (lam - 1) * Real.exp (-s) *
        poissonLaguerreSemigroup α s (orthoLaguerrePolyMulti α k) x)
      (fun s ↦ (s ^ (lam - 1) * Real.exp (-(r * s))) * orthoLaguerrePolyMulti α k x)
      (Set.Ioi 0) := fun s (hs : 0 < s) ↦ by
    dsimp only
    rw [poissonLaguerreSemigroup_orthoLaguerrePolyMulti hα hs.le k hx]
    have hexp : Real.exp (-s) * Real.exp (-s * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) =
        Real.exp (-(r * s)) := by
      rw [← Real.exp_add]; congr 1; dsimp [r]; ring
    calc s ^ (lam - 1) * Real.exp (-s) *
          (Real.exp (-s * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) *
            orthoLaguerrePolyMulti α k x)
        = s ^ (lam - 1) *
            (Real.exp (-s) * Real.exp (-s * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ))) *
            orthoLaguerrePolyMulti α k x := by ring
      _ = (s ^ (lam - 1) * Real.exp (-(r * s))) * orthoLaguerrePolyMulti α k x := by
          rw [hexp]
  rw [besselLaguerrePotential_def, setIntegral_congr_fun measurableSet_Ioi heq,
    integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi hlam hr,
    one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  calc (Real.Gamma lam)⁻¹ * (r ^ (-lam) * Real.Gamma lam * orthoLaguerrePolyMulti α k x)
      = ((Real.Gamma lam)⁻¹ * Real.Gamma lam) * (r ^ (-lam) * orthoLaguerrePolyMulti α k x) := by
          ring
    _ = r ^ (-lam) * orthoLaguerrePolyMulti α k x := by rw [inv_mul_cancel₀ hΓ.ne', one_mul]

/-- Exact eigenfunction identity for `besselLaguerrePotential` on multivariate
Laguerre polynomials: `J_λ^α L_k^α(x) = (1 + √|k|)^{-λ} L_k^α(x)` for `0 < λ` and
`x ∈ (0, ∞)^d`. This realizes `(I + √ℒ^α)^{-λ}` rather than the paper's formal `(I + ℒ^α)^{-λ/2}`
(`main.tex:656-660`). -/
theorem besselLaguerrePotential_laguerrePolyMulti {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam : ℝ} (hlam : 0 < lam) (k : Fin d → ℕ) {x : Fin d → ℝ}
    (hx : x ∈ posOrthant d) :
    besselLaguerrePotential α lam (laguerrePolyMulti α k) x =
      (1 + Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) ^ (-lam) * laguerrePolyMulti α k x := by
  let c : ℝ := ∏ i : Fin d, (-1 : ℝ) ^ k i /
    Real.sqrt (Ring.choose ((k i : ℝ) + (α i + 1) - 1) (k i))
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (pow_ne_zero _ (by norm_num))
      (Real.sqrt_pos.mpr (Polynomial.ring_choose_add_sub_one_pos (by linarith [hα i]) (k i))).ne'
  have h1 := besselLaguerrePotential_orthoLaguerrePolyMulti hα hlam k hx
  rw [show orthoLaguerrePolyMulti α k = fun y ↦ c * laguerrePolyMulti α k y from
      funext (orthoLaguerrePolyMulti_eq_smul_laguerrePolyMulti α k),
    besselLaguerrePotential_const_mul] at h1
  exact mul_left_cancel₀ hc (by linarith [h1])

/-- Concrete witness at `d = 1`, `α = fun _ ↦ 0`, `λ = 1`, `k = fun _ ↦ 1`,
`x = fun _ ↦ 2 ∈ posOrthant 1`: `J_1^0 L_1^0(2) = -(1 / 2)`, whereas the literal
`(1 + |k|)^{-λ/2}` expression evaluates to `-(1 / √2) ≠ -(1 / 2)`. -/
theorem besselLaguerrePotential_witness_one :
    let α : Fin 1 → ℝ := fun _ ↦ 0
    let k : Fin 1 → ℕ := fun _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 2
    (1 ≤ (1 : ℕ)) ∧ (∀ i, -(1 / 2 : ℝ) < α i) ∧ ((0 : ℝ) < 1) ∧ x ∈ posOrthant 1 ∧
      besselLaguerrePotential α 1 (laguerrePolyMulti α k) x = -(1 / 2) ∧
      (1 + ((∑ i : Fin 1, k i : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) * laguerrePolyMulti α k x =
        -(1 / Real.sqrt 2) ∧
      besselLaguerrePotential α 1 (laguerrePolyMulti α k) x ≠
        (1 + ((∑ i : Fin 1, k i : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) * laguerrePolyMulti α k x := by
  let α : Fin 1 → ℝ := fun _ ↦ 0
  let k : Fin 1 → ℕ := fun _ ↦ 1
  let x : Fin 1 → ℝ := fun _ ↦ 2
  have hα : ∀ i, -1 < α i := fun _ ↦ by norm_num
  have hα_half : ∀ i, -(1 / 2 : ℝ) < α i := fun _ ↦ by norm_num
  have hx : x ∈ posOrthant 1 := mem_posOrthant_iff.mpr fun _ ↦ by norm_num
  have hsum : (∑ i : Fin 1, k i : ℕ) = 1 := by simp [k]
  have hL : laguerrePolyMulti α k x = -1 := by
    rw [laguerrePolyMulti_def, Fin.prod_univ_one]
    simp only [α, k, x, Polynomial.genLaguerre_one, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]
    norm_num
  have hJ : besselLaguerrePotential α 1 (laguerrePolyMulti α k) x = -(1 / 2) := by
    rw [besselLaguerrePotential_laguerrePolyMulti hα one_pos k hx, hsum, hL]
    norm_num [Real.rpow_neg_one]
  have hR : (1 + ((∑ i : Fin 1, k i : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) * laguerrePolyMulti α k x =
      -(1 / Real.sqrt 2) := by
    rw [hsum, hL]
    have hpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]
    norm_num [hpow, one_div]
  have hne : -(1 / 2 : ℝ) ≠ -(1 / Real.sqrt 2) := by
    intro heq
    have hsq2 : Real.sqrt 2 = 2 := by
      have h1 : (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by linarith
      have h2 : (2 : ℝ)⁻¹ = (Real.sqrt 2)⁻¹ := by simpa [one_div] using h1
      exact (inv_inj.mp h2).symm
    have h4 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [hsq2] at h4
    norm_num at h4
  refine ⟨le_rfl, hα_half, one_pos, hx, hJ, hR, ?_⟩
  rw [hJ, hR]
  exact hne

/-- **Disproof of the literal `(1 + |k|)^{-λ/2}` eigenfunction claim (`main.tex:660`)**:
under all standing hypotheses (`1 ≤ d`, `α ∈ (-1/2, ∞)^d`, `λ > 0`, `x ∈ (0, ∞)^d`),
the integral operator `besselLaguerrePotential` does not satisfy
`J_λ^α L_k^α(x) = (1 + |k|)^{-λ/2} L_k^α(x)`, refuted under standard Lean axioms at `d = 1`,
`α = 0`, `λ = 1`, `k = 1`, `x = 2`. -/
theorem not_eq_besselLaguerrePotential_rpow_half :
    ¬ ∀ {d : ℕ}, 1 ≤ d → ∀ {α : Fin d → ℝ}, (∀ i, -(1 / 2 : ℝ) < α i) →
      ∀ {lam : ℝ}, 0 < lam → ∀ (k : Fin d → ℕ) {x : Fin d → ℝ}, x ∈ posOrthant d →
        besselLaguerrePotential α lam (laguerrePolyMulti α k) x =
          (1 + ((∑ i : Fin d, k i : ℕ) : ℝ)) ^ (-(lam / 2)) * laguerrePolyMulti α k x := by
  intro hclaim
  obtain ⟨hd, hα, hlam, hx, _, _, hne⟩ := besselLaguerrePotential_witness_one
  exact hne (hclaim hd hα hlam (fun _ ↦ 1) hx)

/-! ### 3. Theorem 4.1 -/

private lemma aestronglyMeasurable_laguerreHeatSemigroup_comp_aux {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ft : Ω → ℝ} {fx : Ω → Fin d → ℝ} (hft : Measurable ft) (hfx : Measurable fx)
    (hpos : ∀ᵐ ω ∂μ, 0 < ft ω) {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (laguerreMeasureMulti α)) :
    AEStronglyMeasurable (fun ω ↦ laguerreHeatSemigroup α (ft ω) f (fx ω)) μ := by
  have _ := isProbabilityMeasure_laguerreMeasureMulti hα
  have hm : AEStronglyMeasurable
      (fun q : Ω × (Fin d → ℝ) ↦ laguerreHeatKernel α (ft q.1) (fx q.1) q.2 * f q.2)
      (μ.prod (laguerreMeasureMulti α)) :=
    ((measurable_laguerreHeatKernel_prod α).comp
      ((hft.comp measurable_fst).prodMk
        ((hfx.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable.mul hf.comp_snd
  refine hm.integral_prod_right'.congr ?_
  filter_upwards [hpos] with ω (hω : 0 < ft ω)
  rw [laguerreHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hω.not_ge h))]

private lemma aestronglyMeasurable_poissonLaguerreSemigroup_prod {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    AEStronglyMeasurable (fun p : (Fin d → ℝ) × ℝ ↦ poissonLaguerreSemigroup α p.2 f p.1)
      ((volume.restrict (posOrthant d)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  let μP := volume.restrict (posOrthant d)
  let μI := volume.restrict (Set.Ioi (0 : ℝ))
  let Ω := ((Fin d → ℝ) × ℝ) × ℝ
  have hpos : ∀ᵐ q : Ω ∂((μP.prod μI).prod μI), 0 < q.1.2 ^ 2 / (4 * q.2) := by
    have hq1 : ∀ᵐ q : Ω ∂((μP.prod μI).prod μI), (0 : ℝ) < q.1.2 :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
    have hq2 : ∀ᵐ q : Ω ∂((μP.prod μI).prod μI), (0 : ℝ) < q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hq1, hq2] with q h1 h2
    positivity
  have hT := aestronglyMeasurable_laguerreHeatSemigroup_comp_aux hα
    (ft := fun q : Ω ↦ q.1.2 ^ 2 / (4 * q.2)) (fx := fun q : Ω ↦ q.1.1)
    ((measurable_snd.comp measurable_fst).pow_const 2 |>.div
      (measurable_const.mul measurable_snd))
    (measurable_fst.comp measurable_fst) hpos hf.aestronglyMeasurable
  have hw : AEStronglyMeasurable (fun q : Ω ↦ Real.exp (-q.2) / Real.sqrt q.2)
      ((μP.prod μI).prod μI) :=
    (((Real.continuous_exp.comp continuous_neg).measurable.div
      Real.continuous_sqrt.measurable).comp measurable_snd).aestronglyMeasurable
  have hint := (hw.mul hT).integral_prod_right'
  refine (hint.const_mul (Real.sqrt Real.pi)⁻¹).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioi)] with p (hp : 0 < p.2)
  exact (poissonLaguerreSemigroup_eq_change_var α hp f p.1).symm

/-- **Semigroup action on the Bessel–Laguerre potential (`\label{eq18}`, `main.tex:689-691`)**:
`P_t^α (J_λ^α f) x = (Γ λ)⁻¹ ∫_0^∞ s^{λ - 1} e^{-s} P_{t + s}^α f x ds` for `t ≥ 0`, `λ > 0`,
`MemLp f ⊤`, and `x ∈ (0, ∞)^d`. -/
theorem poissonLaguerreSemigroup_besselLaguerrePotential {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    poissonLaguerreSemigroup α t (besselLaguerrePotential α lam f) x =
      (Real.Gamma lam)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ),
          s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α (t + s) f x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [besselLaguerrePotential_def]
  · have hg := memLp_top_besselLaguerrePotential hα hlam hf
    rw [poissonLaguerreSemigroup_eq_setIntegral_kernel hα ht_pos hg hx]
    let μP := volume.restrict (posOrthant d)
    let μI := volume.restrict (Set.Ioi (0 : ℝ))
    let M : ℝ := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
    have hm_ker : AEStronglyMeasurable
        (fun p : (Fin d → ℝ) × ℝ ↦
          poissonLaguerreKernel α t x p.1 * (p.2 ^ (lam - 1) * Real.exp (-p.2)))
        (μP.prod μI) :=
      ((measurable_poissonLaguerreKernel α t x).aestronglyMeasurable.comp_fst).mul
        (((measurable_id.pow_const _).mul
          (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable.comp_snd)
    have hm_prod : AEStronglyMeasurable
        (fun p : (Fin d → ℝ) × ℝ ↦
          poissonLaguerreKernel α t x p.1 *
            (p.2 ^ (lam - 1) * Real.exp (-p.2) * poissonLaguerreSemigroup α p.2 f p.1))
        (μP.prod μI) := by
      have hm_eq :
          (fun p : (Fin d → ℝ) × ℝ ↦
            poissonLaguerreKernel α t x p.1 *
              (p.2 ^ (lam - 1) * Real.exp (-p.2) * poissonLaguerreSemigroup α p.2 f p.1)) =
          fun p ↦ (poissonLaguerreKernel α t x p.1 * (p.2 ^ (lam - 1) * Real.exp (-p.2))) *
            poissonLaguerreSemigroup α p.2 f p.1 := by
        ext p; ring
      rw [hm_eq]
      exact hm_ker.mul (aestronglyMeasurable_poissonLaguerreSemigroup_prod hα hf)
    have hint_dom : Integrable
        (fun p : (Fin d → ℝ) × ℝ ↦
          (poissonLaguerreKernel α t x p.1 * (p.2 ^ (lam - 1) * Real.exp (-p.2))) * M)
        (μP.prod μI) :=
      ((integrableOn_poissonLaguerreKernel hα ht_pos hx).mul_prod
        (integrableOn_rpow_sub_one_mul_exp_neg hlam)).mul_const M
    have hint_prod : Integrable
        (fun p : (Fin d → ℝ) × ℝ ↦
          poissonLaguerreKernel α t x p.1 *
            (p.2 ^ (lam - 1) * Real.exp (-p.2) * poissonLaguerreSemigroup α p.2 f p.1))
        (μP.prod μI) := by
      refine hint_dom.mono' hm_prod ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem (measurableSet_posOrthant d)),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
        with p (hy : p.1 ∈ posOrthant d) (hs : 0 < p.2)
      have hker := poissonLaguerreKernel_nonneg hα t hx hy
      have hw : 0 ≤ p.2 ^ (lam - 1) * Real.exp (-p.2) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hker, abs_of_nonneg hw, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_poissonLaguerreSemigroup_le_essSup hα hs hf hy)
        (mul_nonneg hker hw)
    calc ∫ y in posOrthant d, poissonLaguerreKernel α t x y * besselLaguerrePotential α lam f y
        = ∫ y in posOrthant d, (Real.Gamma lam)⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
            poissonLaguerreKernel α t x y *
              (s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f y) := by
          refine setIntegral_congr_fun (measurableSet_posOrthant d) fun y _ ↦ ?_
          rw [besselLaguerrePotential_def, ← integral_const_mul, ← integral_const_mul,
            ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          ring
      _ = (Real.Gamma lam)⁻¹ * ∫ y in posOrthant d, ∫ s in Set.Ioi (0 : ℝ),
            poissonLaguerreKernel α t x y *
              (s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f y) := by
          rw [integral_const_mul]
      _ = (Real.Gamma lam)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), ∫ y in posOrthant d,
            poissonLaguerreKernel α t x y *
              (s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f y) := by
          rw [integral_integral_swap hint_prod]
      _ = (Real.Gamma lam)⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
            s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α (t + s) f x := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
          have heq : (fun y ↦ poissonLaguerreKernel α t x y *
                (s ^ (lam - 1) * Real.exp (-s) * poissonLaguerreSemigroup α s f y)) =
              fun y ↦ (s ^ (lam - 1) * Real.exp (-s)) *
                (poissonLaguerreKernel α t x y * poissonLaguerreSemigroup α s f y) := by
            ext y; ring
          rw [heq, integral_const_mul, ← poissonLaguerreSemigroup_eq_setIntegral_kernel hα ht_pos
              (memLp_top_poissonLaguerreSemigroup hα hs.le hf) hx,
            poissonLaguerreSemigroup_add hα ht_pos.le hs.le hf hx]

/-- **`L^∞` bound for `P_t^α(J_λ^α f)` (`\label{eq29.2}`, `main.tex:693-695`)**:
`‖P_t^α(J_λ^α f)‖_{L^∞(μ_α)} ≤ ‖f‖_{L^∞(μ_α)}` for `t ≥ 0`, `λ > 0`, and `MemLp f ⊤`. -/
theorem eLpNorm_top_poissonLaguerreSemigroup_besselLaguerrePotential_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    eLpNorm (poissonLaguerreSemigroup α t (besselLaguerrePotential α lam f)) ⊤
        (laguerreMeasureMulti α) ≤
      eLpNorm f ⊤ (laguerreMeasureMulti α) :=
  (eLpNorm_top_poissonLaguerreSemigroup_le hα ht
    (memLp_top_besselLaguerrePotential hα hlam hf)).trans
    (eLpNorm_top_besselLaguerrePotential_le hα hlam hf)

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g u) u := by
  have hk : (k : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
  have hda : DifferentiableAt ℝ (iteratedDerivWithin k g (Set.Ioi 0)) u :=
    (hg.differentiableOn_iteratedDerivWithin hk isOpen_Ioi.uniqueDiffOn u
      hu).differentiableAt (isOpen_Ioi.mem_nhds hu)
  have heq : iteratedDerivWithin k g (Set.Ioi 0) =ᶠ[𝓝 u] iteratedDeriv k g :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) fun _ hv ↦
      iteratedDerivWithin_of_isOpen isOpen_Ioi hv
  rw [iteratedDeriv_succ]
  exact (hda.congr_of_eventuallyEq heq.symm).hasDerivAt

private lemma eqOn_iteratedDeriv_Ioi_of_hasDerivAt {F : ℕ → ℝ → ℝ}
    (hF : ∀ k : ℕ, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (F k) (F (k + 1) t) t) (k : ℕ) :
    Set.EqOn (iteratedDeriv k (F 0)) (F k) (Set.Ioi 0) := by
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro t ht
    have heq : iteratedDeriv k (F 0) =ᶠ[𝓝 t] F k :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun _ hu ↦ ih hu
    rw [iteratedDeriv_succ, heq.deriv_eq, (hF k t ht).deriv]

private lemma integrableOn_bessel_iteratedDeriv {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (n : ℕ) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    IntegrableOn
      (fun s ↦ s ^ (lam - 1) * Real.exp (-s) *
        iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s))
      (Set.Ioi 0) := by
  have hg_smooth := contDiffOn_poissonLaguerreSemigroup_left hα hf hx
  have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hcont_g : ContinuousOn
      (fun r ↦ iteratedDeriv n (fun q ↦ poissonLaguerreSemigroup α q f x) r) (Set.Ioi 0) :=
    (hg_smooth.continuousOn_iteratedDerivWithin hn isOpen_Ioi.uniqueDiffOn).congr
      fun _ hr ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hr).symm
  have hcont_shift : ContinuousOn
      (fun s ↦ iteratedDeriv n (fun q ↦ poissonLaguerreSemigroup α q f x) (t + s))
      (Set.Ioi 0) :=
    hcont_g.comp (continuousOn_const.add continuousOn_id) fun _ (hs : 0 < _) ↦ add_pos ht hs
  have hm_w : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (lam - 1) * Real.exp (-s))
      (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.pow_const _).mul
      (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
  have hm := hm_w.mul (hcont_shift.aestronglyMeasurable measurableSet_Ioi)
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_poissonLaguerreSemigroup_le hα n
  let M : ℝ := C / t ^ n * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  refine ((integrableOn_rpow_sub_one_mul_exp_neg hlam).mul_const M).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hw_nn : 0 ≤ s ^ (lam - 1) * Real.exp (-s) := by positivity
  have hpow : C / (t + s) ^ n ≤ C / t ^ n :=
    div_le_div_of_nonneg_left hC.le (pow_pos ht n) (pow_le_pow_left₀ ht.le (by linarith) n)
  have hder : |iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)| ≤ M :=
    (hbd (add_pos ht hs) hf hx).trans
      (mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
  exact mul_le_mul_of_nonneg_left hder hw_nn

/-- **Time differentiation under the integral for `P_t^α(J_λ^α f)` (`main.tex:698-702`)**:
`∂_t^n P_t^α (J_λ^α f) x = (Γ λ)⁻¹ ∫_0^∞ s^{λ - 1} e^{-s} ∂_r^n P_r^α f x|_{r = t + s}`
for `t > 0`, `λ > 0`, `MemLp f ⊤`, and `x ∈ (0, ∞)^d`. -/
theorem iteratedDeriv_poissonLaguerreSemigroup_besselLaguerrePotential {d : ℕ}
    {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) (n : ℕ) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    iteratedDeriv n (fun u ↦ poissonLaguerreSemigroup α u (besselLaguerrePotential α lam f) x) t =
      (Real.Gamma lam)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ),
          s ^ (lam - 1) * Real.exp (-s) *
            iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s) := by
  let g : ℝ → ℝ := fun r ↦ poissonLaguerreSemigroup α r f x
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0) :=
    contDiffOn_poissonLaguerreSemigroup_left hα hf hx
  let Φ (k : ℕ) (u : ℝ) : ℝ :=
    ∫ s in Set.Ioi (0 : ℝ), s ^ (lam - 1) * Real.exp (-s) * iteratedDeriv k g (u + s)
  have hderiv : ∀ k : ℕ, ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (Φ k) (Φ (k + 1) u) u := by
    intro k u (hu : 0 < u)
    let μI := volume.restrict (Set.Ioi (0 : ℝ))
    obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_poissonLaguerreSemigroup_le hα (k + 1)
    let M : ℝ := C / (u / 2) ^ (k + 1) * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
    have hm_w : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (lam - 1) * Real.exp (-s)) μI :=
      ((measurable_id.pow_const _).mul
        (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
    have hm_k (m : ℕ) {v : ℝ} (hv : 0 < v) : AEStronglyMeasurable
        (fun s ↦ s ^ (lam - 1) * Real.exp (-s) * iteratedDeriv m g (v + s)) μI := by
      have hm_le : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_le_coe.mpr le_top
      have hc : ContinuousOn (iteratedDeriv m g) (Set.Ioi 0) :=
        (hg_smooth.continuousOn_iteratedDerivWithin hm_le isOpen_Ioi.uniqueDiffOn).congr
          fun _ hr ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hr).symm
      have hcs : ContinuousOn (fun s ↦ iteratedDeriv m g (v + s)) (Set.Ioi 0) :=
        hc.comp (continuousOn_const.add continuousOn_id) fun _ (hs : 0 < _) ↦ add_pos hv hs
      exact hm_w.mul (hcs.aestronglyMeasurable measurableSet_Ioi)
    have h_bound : ∀ᵐ s ∂μI, ∀ v ∈ Set.Ioo (u / 2) (2 * u),
        ‖s ^ (lam - 1) * Real.exp (-s) * iteratedDeriv (k + 1) g (v + s)‖ ≤
          (s ^ (lam - 1) * Real.exp (-s)) * M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) v hv
      have hw_nn : 0 ≤ s ^ (lam - 1) * Real.exp (-s) := by positivity
      have hv0 : 0 < v := by linarith [hv.1]
      have hpow : C / (v + s) ^ (k + 1) ≤ C / (u / 2) ^ (k + 1) :=
        div_le_div_of_nonneg_left hC.le (by positivity)
          (pow_le_pow_left₀ (by linarith) (by linarith [hv.1]) (k + 1))
      have hder : |iteratedDeriv (k + 1) g (v + s)| ≤ M :=
        (hbd (add_pos hv0 hs) hf hx).trans
          (mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_left hder hw_nn
    have h_diff : ∀ᵐ s ∂μI, ∀ v ∈ Set.Ioo (u / 2) (2 * u), HasDerivAt
        (fun w ↦ s ^ (lam - 1) * Real.exp (-s) * iteratedDeriv k g (w + s))
        (s ^ (lam - 1) * Real.exp (-s) * iteratedDeriv (k + 1) g (v + s)) v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) v hv
      have hvs : 0 < v + s := by linarith [hv.1]
      have hcomp := (hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi hg_smooth k hvs).comp v
        ((hasDerivAt_id v).add_const s)
      exact (hcomp.congr_deriv (mul_one _)).const_mul _
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) fun v (hv : 0 < v) ↦ hm_k k hv)
      (integrableOn_bessel_iteratedDeriv hα k hu hlam hf hx)
      (hm_k (k + 1) hu)
      h_bound
      ((integrableOn_rpow_sub_one_mul_exp_neg hlam).mul_const M)
      h_diff).2
  have hΦ_eq := eqOn_iteratedDeriv_Ioi_of_hasDerivAt hderiv n ht
  have heq : (fun u ↦ poissonLaguerreSemigroup α u (besselLaguerrePotential α lam f) x) =ᶠ[𝓝 t]
      fun u ↦ (Real.Gamma lam)⁻¹ * Φ 0 u := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    simpa only [Φ, iteratedDeriv_zero] using
      poissonLaguerreSemigroup_besselLaguerrePotential hα hu.le hlam hf hx
  rw [heq.iteratedDeriv_eq, iteratedDeriv_const_mul_field, hΦ_eq]

/-- **Theorem 4.1 (`\label{thm3.1}`, `main.tex:676-734`)**: for `∀ i, -1 < α i`, `β > 0`, and
`λ > 0`, the Bessel–Laguerre potential `J_λ^α` is bounded from `Lip_β(μ_α)` into
`Lip_{β + λ}(μ_α)`. (Generalized from `α ∈ (-1/2, ∞)^d` to `∀ i, -1 < α i`.) -/
theorem besselLaguerrePotential_bounded_lipschitz {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α β f →
      IsLaguerreLipschitz α (β + lam) (besselLaguerrePotential α lam f) ∧
        laguerreLipschitzNorm α (β + lam) (besselLaguerrePotential α lam f) ≤
          C * laguerreLipschitzNorm α β f := by
  let n : ℕ := laguerreLipOrder (β + lam)
  have hn_bl : β + lam < (n : ℝ) := lt_laguerreLipOrder (β + lam)
  have hn_b : β < (n : ℝ) := by linarith
  obtain ⟨C₀, hC₀, hpro⟩ :=
    exists_const_hasLaguerreDerivBound_of_isLaguerreLipschitz hα hβ.le hn_b
  have hΓ : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hdiff : 0 < (n : ℝ) - (β + lam) := sub_pos.mpr hn_bl
  let C₁ : ℝ := C₀ / (lam * Real.Gamma lam) + C₀ / (((n : ℝ) - (β + lam)) * Real.Gamma lam)
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨max 1 C₁, lt_max_of_lt_left one_pos, fun {f} hf ↦ ?_⟩
  have hJ_mem : MemLp (besselLaguerrePotential α lam f) ⊤ (laguerreMeasureMulti α) :=
    memLp_top_besselLaguerrePotential hα hlam hf.memLp
  obtain ⟨_, hA_n⟩ := (hasLaguerreDerivBound_def _ _ _ _ _).mp (hpro hf)
  let A : ℝ := laguerreLipschitzConst α β f
  have hA_nn : 0 ≤ A := laguerreLipschitzConst_nonneg α β f
  have hJ_bound :
      HasLaguerreDerivBound α (β + lam) n (besselLaguerrePotential α lam f) (C₁ * A) := by
    rw [hasLaguerreDerivBound_def]
    refine ⟨mul_nonneg hC₁.le hA_nn, fun {t} ht {x} hx ↦ ?_⟩
    rw [iteratedDeriv_poissonLaguerreSemigroup_besselLaguerrePotential hα n ht hlam hf.memLp hx,
      abs_mul, abs_of_pos (inv_pos.mpr hΓ)]
    have hint_g : IntegrableOn
        (fun s ↦ s ^ (lam - 1) * Real.exp (-s) *
          iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s))
        (Set.Ioi 0) :=
      integrableOn_bessel_iteratedDeriv hα n ht hlam hf.memLp hx
    have hint_abs : IntegrableOn
        (fun s ↦ |s ^ (lam - 1) * Real.exp (-s) *
          iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)|)
        (Set.Ioi 0) := hint_g.abs
    have hsplit : ∫ s in Set.Ioi (0 : ℝ),
          |s ^ (lam - 1) * Real.exp (-s) *
            iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)| =
        (∫ s in Set.Ioc (0 : ℝ) t,
          |s ^ (lam - 1) * Real.exp (-s) *
            iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)|) +
        (∫ s in Set.Ioi t,
          |s ^ (lam - 1) * Real.exp (-s) *
            iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)|) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le]
      exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_abs.mono_set Set.Ioc_subset_Ioi_self)
        (hint_abs.mono_set (Set.Ioi_subset_Ioi ht.le))
    have hI_bound : ∫ s in Set.Ioc (0 : ℝ) t,
          |s ^ (lam - 1) * Real.exp (-s) *
            iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)| ≤
        C₀ / lam * A * t ^ (-(n : ℝ) + (β + lam)) := by
      have hrpow_int : IntegrableOn (fun s : ℝ ↦ (C₀ * A * t ^ (-(n : ℝ) + β)) * s ^ (lam - 1))
          (Set.Ioc 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (r := lam - 1) (by linarith))).const_mul _
      have hmono : ∫ s in Set.Ioc (0 : ℝ) t,
            |s ^ (lam - 1) * Real.exp (-s) *
              iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)| ≤
          ∫ s in Set.Ioc (0 : ℝ) t, (C₀ * A * t ^ (-(n : ℝ) + β)) * s ^ (lam - 1) := by
        refine setIntegral_mono_on (hint_abs.mono_set Set.Ioc_subset_Ioi_self) hrpow_int
          measurableSet_Ioc fun s hs ↦ ?_
        have hs_pos : 0 < s := hs.1
        have hw_nn : 0 ≤ s ^ (lam - 1) * Real.exp (-s) := by positivity
        have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs_pos.le)
        have hts_le : (t + s) ^ (-(n : ℝ) + β) ≤ t ^ (-(n : ℝ) + β) := by
          rw [show -(n : ℝ) + β = -((n : ℝ) - β) by ring, Real.rpow_neg (by linarith),
            Real.rpow_neg ht.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht _)
            (Real.rpow_le_rpow ht.le (by linarith) (by linarith))
        have hder := (hA_n (add_pos ht hs_pos) hx).trans
          (mul_le_mul_of_nonneg_left hts_le (mul_nonneg hC₀.le hA_nn))
        rw [abs_mul, abs_of_nonneg hw_nn]
        calc s ^ (lam - 1) * Real.exp (-s) *
              |iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)|
            ≤ (s ^ (lam - 1) * 1) * (C₀ * A * t ^ (-(n : ℝ) + β)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hs_pos.le _))
                hder (abs_nonneg _) (by positivity)
          _ = (C₀ * A * t ^ (-(n : ℝ) + β)) * s ^ (lam - 1) := by ring
      have hint_eq : ∫ s in Set.Ioc (0 : ℝ) t, (C₀ * A * t ^ (-(n : ℝ) + β)) * s ^ (lam - 1) =
          C₀ / lam * A * t ^ (-(n : ℝ) + (β + lam)) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le,
          integral_rpow (Or.inl (by linarith)), show lam - 1 + 1 = lam by ring,
          Real.zero_rpow hlam.ne']
        have hpow : t ^ (-(n : ℝ) + β) * t ^ lam = t ^ (-(n : ℝ) + (β + lam)) := by
          rw [← Real.rpow_add ht]; congr 1; ring
        calc (C₀ * A * t ^ (-(n : ℝ) + β)) * ((t ^ lam - 0) / lam)
            = C₀ / lam * A * (t ^ (-(n : ℝ) + β) * t ^ lam) := by ring
          _ = C₀ / lam * A * t ^ (-(n : ℝ) + (β + lam)) := by rw [hpow]
      exact hmono.trans_eq hint_eq
    have hII_bound : ∫ s in Set.Ioi t,
          |s ^ (lam - 1) * Real.exp (-s) *
            iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)| ≤
        C₀ / ((n : ℝ) - (β + lam)) * A * t ^ (-(n : ℝ) + (β + lam)) := by
      let γ : ℝ := -(n : ℝ) + β + lam - 1
      have hγ : γ < -1 := by dsimp [γ]; linarith
      have hrpow_int : IntegrableOn (fun s : ℝ ↦ (C₀ * A) * s ^ γ) (Set.Ioi t) :=
        (integrableOn_Ioi_rpow_of_lt hγ ht).const_mul _
      have hmono : ∫ s in Set.Ioi t,
            |s ^ (lam - 1) * Real.exp (-s) *
              iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)| ≤
          ∫ s in Set.Ioi t, (C₀ * A) * s ^ γ := by
        refine setIntegral_mono_on (hint_abs.mono_set (Set.Ioi_subset_Ioi ht.le)) hrpow_int
          measurableSet_Ioi fun s (hs : t < s) ↦ ?_
        have hs_pos : 0 < s := lt_trans ht hs
        have hw_nn : 0 ≤ s ^ (lam - 1) * Real.exp (-s) := by positivity
        have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs_pos.le)
        have hts_le : (t + s) ^ (-(n : ℝ) + β) ≤ s ^ (-(n : ℝ) + β) := by
          rw [show -(n : ℝ) + β = -((n : ℝ) - β) by ring, Real.rpow_neg (by linarith),
            Real.rpow_neg hs_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hs_pos _)
            (Real.rpow_le_rpow hs_pos.le (by linarith) (by linarith))
        have hder := (hA_n (add_pos ht hs_pos) hx).trans
          (mul_le_mul_of_nonneg_left hts_le (mul_nonneg hC₀.le hA_nn))
        have hpow_s : s ^ (lam - 1) * s ^ (-(n : ℝ) + β) = s ^ γ := by
          rw [← Real.rpow_add hs_pos]; congr 1; dsimp [γ]; ring
        rw [abs_mul, abs_of_nonneg hw_nn]
        calc s ^ (lam - 1) * Real.exp (-s) *
              |iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)|
            ≤ (s ^ (lam - 1) * 1) * (C₀ * A * s ^ (-(n : ℝ) + β)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hs_pos.le _))
                hder (abs_nonneg _) (by positivity)
          _ = (C₀ * A) * (s ^ (lam - 1) * s ^ (-(n : ℝ) + β)) := by ring
          _ = (C₀ * A) * s ^ γ := by rw [hpow_s]
      have hint_eq : ∫ s in Set.Ioi t, (C₀ * A) * s ^ γ =
          C₀ / ((n : ℝ) - (β + lam)) * A * t ^ (-(n : ℝ) + (β + lam)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hγ ht]
        have hpow1 : γ + 1 = -(n : ℝ) + (β + lam) := by dsimp [γ]; ring
        rw [hpow1, show -(n : ℝ) + (β + lam) = -((n : ℝ) - (β + lam)) by ring]
        have hneg : -t ^ (-((n : ℝ) - (β + lam))) / -((n : ℝ) - (β + lam)) =
            t ^ (-((n : ℝ) - (β + lam))) / ((n : ℝ) - (β + lam)) := by
          rw [neg_div_neg_eq]
        rw [hneg]
        ring
      exact hmono.trans_eq hint_eq
    have hnorm := norm_integral_le_integral_norm
      (fun s ↦ s ^ (lam - 1) * Real.exp (-s) *
        iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s))
      (μ := volume.restrict (Set.Ioi 0))
    simp only [Real.norm_eq_abs] at hnorm
    calc (Real.Gamma lam)⁻¹ * |∫ s in Set.Ioi (0 : ℝ), s ^ (lam - 1) * Real.exp (-s) *
            iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)|
        ≤ (Real.Gamma lam)⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
            |s ^ (lam - 1) * Real.exp (-s) *
              iteratedDeriv n (fun r ↦ poissonLaguerreSemigroup α r f x) (t + s)| :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ (Real.Gamma lam)⁻¹ *
            (C₀ / lam * A * t ^ (-(n : ℝ) + (β + lam)) +
              C₀ / ((n : ℝ) - (β + lam)) * A * t ^ (-(n : ℝ) + (β + lam))) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (add_le_add hI_bound hII_bound) (by positivity)
      _ = C₁ * A * t ^ (-(n : ℝ) + (β + lam)) := by
          dsimp [C₁]; field_simp [hΓ.ne', hlam.ne', hdiff.ne']
  have hJ_lip : IsLaguerreLipschitz α (β + lam) (besselLaguerrePotential α lam f) :=
    (isLaguerreLipschitz_def _ _ _).mpr ⟨hJ_mem, C₁ * A, hJ_bound⟩
  refine ⟨hJ_lip, ?_⟩
  have hA_le : laguerreLipschitzConst α (β + lam) (besselLaguerrePotential α lam f) ≤ C₁ * A :=
    laguerreLipschitzConst_le hJ_bound
  have hM_le : (eLpNorm (besselLaguerrePotential α lam f) ⊤ (laguerreMeasureMulti α)).toReal ≤
      (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal :=
    ENNReal.toReal_mono hf.memLp.eLpNorm_lt_top.ne
      (eLpNorm_top_besselLaguerrePotential_le hα hlam hf.memLp)
  let M : ℝ := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  rw [laguerreLipschitzNorm_def, laguerreLipschitzNorm_def]
  calc (eLpNorm (besselLaguerrePotential α lam f) ⊤ (laguerreMeasureMulti α)).toReal +
          laguerreLipschitzConst α (β + lam) (besselLaguerrePotential α lam f)
      ≤ M + C₁ * A := add_le_add hM_le hA_le
    _ ≤ max 1 C₁ * M + max 1 C₁ * A :=
        add_le_add
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 C₁) hM_nn)
          (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) hA_nn)
    _ = max 1 C₁ * (M + A) := by ring

/-! ### 4. Laguerre Fractional Integral -/

/-- The zero-average projection `Π_0 f(x) = f(x) - ∫ y, f(y) dμ_α(y)` (`main.tex:742`). -/
def laguerreAvgZeroProj {d : ℕ} (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  f x - ∫ y, f y ∂laguerreMeasureMulti α

/-- Definitional unfolding of `laguerreAvgZeroProj`. -/
theorem laguerreAvgZeroProj_def {d : ℕ} (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    laguerreAvgZeroProj α f x = f x - ∫ y, f y ∂laguerreMeasureMulti α := by
  rfl

/-- The Laguerre fractional integral `I_λ^α f(x)` (`\label{eq19}`, `main.tex:738-755`):
`I_λ^α f(x) = (Γ λ)⁻¹ ∫_0^∞ s^{λ - 1} P_s^α (Π_0 f)(x) ds`. -/
def laguerreFractionalIntegral {d : ℕ} (α : Fin d → ℝ) (lam : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (Real.Gamma lam)⁻¹ *
    ∫ s in Set.Ioi (0 : ℝ),
      s ^ (lam - 1) * poissonLaguerreSemigroup α s (laguerreAvgZeroProj α f) x

/-- Definitional unfolding of `laguerreFractionalIntegral`. -/
theorem laguerreFractionalIntegral_def {d : ℕ} (α : Fin d → ℝ) (lam : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laguerreFractionalIntegral α lam f x =
      (Real.Gamma lam)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ),
          s ^ (lam - 1) * poissonLaguerreSemigroup α s (laguerreAvgZeroProj α f) x := by
  rfl

/-- Every nonconstant orthonormal Laguerre polynomial `Q_k^α` (`|k| > 0`) has zero mean under
`laguerreMeasureMulti α`. -/
theorem integral_orthoLaguerrePolyMulti_eq_zero {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {k : Fin d → ℕ} (hk : 0 < ∑ i : Fin d, k i) :
    ∫ y, orthoLaguerrePolyMulti α k y ∂laguerreMeasureMulti α = 0 := by
  have hne : (0 : Fin d → ℕ) ≠ k := by
    intro h0
    rw [← h0] at hk
    simp at hk
  have h0 : orthoLaguerrePolyMulti α 0 = fun _ ↦ 1 := by
    ext y; simp [orthoLaguerrePolyMulti_def]
  have h := integral_orthoLaguerrePolyMulti_mul hα 0 k
  rw [h0, ite_eq_right_iff.mpr fun heq ↦ absurd heq hne] at h
  simpa only [one_mul] using h

/-- Every nonconstant multivariate Laguerre polynomial `L_k^α` (`|k| > 0`) has zero mean under
`laguerreMeasureMulti α` (`main.tex:743-751`). -/
theorem integral_laguerrePolyMulti_eq_zero {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {k : Fin d → ℕ} (hk : 0 < ∑ i : Fin d, k i) :
    ∫ y, laguerrePolyMulti α k y ∂laguerreMeasureMulti α = 0 := by
  let c : ℝ := ∏ i : Fin d, (-1 : ℝ) ^ k i /
    Real.sqrt (Ring.choose ((k i : ℝ) + (α i + 1) - 1) (k i))
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (pow_ne_zero _ (by norm_num))
      (Real.sqrt_pos.mpr (Polynomial.ring_choose_add_sub_one_pos (by linarith [hα i]) (k i))).ne'
  have h := integral_orthoLaguerrePolyMulti_eq_zero hα hk
  rw [show orthoLaguerrePolyMulti α k = fun y ↦ c * laguerrePolyMulti α k y from
      funext (orthoLaguerrePolyMulti_eq_smul_laguerrePolyMulti α k), integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

/-- `Π_0 L_k^α = L_k^α` for every multi-index `k` with `0 < ∑ i, k i`. -/
@[simp]
theorem laguerreAvgZeroProj_laguerrePolyMulti {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {k : Fin d → ℕ} (hk : 0 < ∑ i : Fin d, k i) :
    laguerreAvgZeroProj α (laguerrePolyMulti α k) = laguerrePolyMulti α k := by
  ext x
  rw [laguerreAvgZeroProj_def, integral_laguerrePolyMulti_eq_zero hα hk, sub_zero]

/-- Eigenfunction identity for the Laguerre fractional integral (`main.tex:746`):
`I_λ^α L_k^α(x) = |k|^{-λ/2} L_k^α(x)` for `∀ i, -1 < α i`, `λ > 0`, `|k| > 0`, and
`x ∈ (0, ∞)^d`. -/
theorem laguerreFractionalIntegral_laguerrePolyMulti {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam : ℝ} (hlam : 0 < lam) {k : Fin d → ℕ} (hk : 0 < ∑ i : Fin d, k i)
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    laguerreFractionalIntegral α lam (laguerrePolyMulti α k) x =
      ((∑ i : Fin d, k i : ℕ) : ℝ) ^ (-(lam / 2)) * laguerrePolyMulti α k x := by
  let K : ℝ := ((∑ i : Fin d, k i : ℕ) : ℝ)
  have hK : 0 < K := Nat.cast_pos.mpr hk
  have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hΓ : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have heq : Set.EqOn
      (fun s ↦ s ^ (lam - 1) *
        poissonLaguerreSemigroup α s (laguerreAvgZeroProj α (laguerrePolyMulti α k)) x)
      (fun s ↦ (s ^ (lam - 1) * Real.exp (-(Real.sqrt K * s))) * laguerrePolyMulti α k x)
      (Set.Ioi 0) := fun s (hs : 0 < s) ↦ by
    dsimp only
    rw [laguerreAvgZeroProj_laguerrePolyMulti hα hk,
      poissonLaguerreSemigroup_laguerrePolyMulti hα hs.le k hx, neg_mul, mul_comm s]
    ring
  have hpow : (1 / Real.sqrt K) ^ lam = K ^ (-(lam / 2)) := by
    rw [one_div, Real.inv_rpow hsqrt.le, ← Real.rpow_neg hsqrt.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hK.le]
    congr 1
    ring
  rw [laguerreFractionalIntegral_def, setIntegral_congr_fun measurableSet_Ioi heq,
    integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi hlam hsqrt, hpow]
  calc (Real.Gamma lam)⁻¹ * (K ^ (-(lam / 2)) * Real.Gamma lam * laguerrePolyMulti α k x)
      = ((Real.Gamma lam)⁻¹ * Real.Gamma lam) * (K ^ (-(lam / 2)) * laguerrePolyMulti α k x) := by
          ring
    _ = K ^ (-(lam / 2)) * laguerrePolyMulti α k x := by rw [inv_mul_cancel₀ hΓ.ne', one_mul]

end Papers.arxiv_2408_09165
