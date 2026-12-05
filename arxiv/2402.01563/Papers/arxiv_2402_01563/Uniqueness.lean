module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2402_01563.Existence
public import Papers.arxiv_2402_01563.SpectralMeasure

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2402_01563.AppendixIntegration
import Papers.arxiv_2402_01563.AppendixProbability
import Papers.arxiv_2402_01563.Stability

/-!
# Uniqueness of the Wide-Sense Stationary Planar AR(1) Solution

Hilbert-space orthogonal-projection proof of almost-sure uniqueness of the wide-sense stationary
solution to $X_{i,j} = a X_{i-1,j} + b X_{i,j-1} + c X_{i-1,j-1} + \epsilon_{i,j}$ on $\mathbb{Z}^2$
under standard Lean axioms: joint wide-sense stationarity of $(X, \epsilon)$ and the cross-moment
identity $\mathbb{E}[\epsilon_{0,0} X_{k,l}] = \sigma^2 \psi_{k,l}$; orthonormality of
$\sigma^{-1} \epsilon_p$ in $L^2(\Omega, P)$, Bessel square-summability of projection coefficients
$\theta_Y(q) = \sigma^{-2} \mathbb{E}[Y_q \epsilon_{0,0}]$, orthogonal projector $P_1$ onto the
white-noise subspace $\mathcal{H}_1$ with shift commutation, fixed-point invariance on $\epsilon$,
orthogonality, and stationarity / AR(1) invariance; and equal variances via common spectral
density yielding $X_p = (P_1 X)_p = \sum_{k,l \in \mathbb{Z}} \psi_{k,l} \epsilon_{p_1-k, p_2-l}$
almost surely.

## Main declarations

- `isJointlyPlanarStationary_of_isPlanarARSol`, `cov_whiteNoise_zero_sol_eq`,
  `integral_whiteNoise_zero_mul_sol_eq`, `cov_sol_whiteNoise_eq`.
- `IsPlanarWhiteNoise.orthonormal_inv_sqrt_smul_toLp`, `planarWhiteNoiseProjCoeff`,
  `summable_sq_planarWhiteNoiseProjCoeff`, `planarWhiteNoiseProj`, `memLp_planarWhiteNoiseProj`,
  `toLp_planarWhiteNoiseProj_eq_tsum`, `hasSum_toLp_planarWhiteNoiseProj`.
- `planarWhiteNoiseProj_planarShiftX`, `ae_eq_planarWhiteNoiseProj_planarShiftX`,
  `planarWhiteNoiseProj_planarShiftY`, `ae_eq_planarWhiteNoiseProj_planarShiftY`,
  `ae_eq_planarWhiteNoiseProj_self`, `inner_sub_toLp_planarWhiteNoiseProj_eq_zero`,
  `norm_sub_toLp_planarWhiteNoiseProj_sq`, `isPlanarStationary_planarWhiteNoiseProj`,
  `isPlanarARSol_planarWhiteNoiseProj`.
- `ae_eq_planarWhiteNoiseProj_of_isPlanarARSol`,
  `planarWhiteNoiseProj_ae_eq_planarMovingAverageSol`,
  `ae_eq_planarMovingAverageSol_of_planarDiscriminant_pos`,
  `ae_eq_planarMovingAverageSol_of_isPlanarARSol`, `ae_eq_of_isPlanarARSol`,
  `unique_isPlanarStationary_sol_of_whiteNoise`.

## Source correspondence

- `\label{eq:eXs2psi}`: `isJointlyPlanarStationary_of_isPlanarARSol`, `cov_whiteNoise_zero_sol_eq`,
  `integral_whiteNoise_zero_mul_sol_eq`, `cov_sol_whiteNoise_eq`.
- `\label{prop:uniquness-eX}`, `\label{eq:def-X-4ser}`:
  `IsPlanarWhiteNoise.orthonormal_inv_sqrt_smul_toLp`, `summable_sq_planarWhiteNoiseProjCoeff`,
  `planarWhiteNoiseProj`, `ae_eq_planarWhiteNoiseProj_planarShiftX`,
  `ae_eq_planarWhiteNoiseProj_planarShiftY`, `ae_eq_planarWhiteNoiseProj_self`,
  `inner_sub_toLp_planarWhiteNoiseProj_eq_zero`, `norm_sub_toLp_planarWhiteNoiseProj_sq`,
  `isPlanarStationary_planarWhiteNoiseProj`, `isPlanarARSol_planarWhiteNoiseProj`,
  `ae_eq_planarWhiteNoiseProj_of_isPlanarARSol`,
  `planarWhiteNoiseProj_ae_eq_planarMovingAverageSol`,
  `ae_eq_planarMovingAverageSol_of_planarDiscriminant_pos`,
  `ae_eq_planarMovingAverageSol_of_isPlanarARSol`, `ae_eq_of_isPlanarARSol`,
  `unique_isPlanarStationary_sol_of_whiteNoise`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real RealInnerProductSpace Topology

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma inner_toLp_eq_integral_mul {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ⟪hX.toLp X, hY.toLp Y⟫ = ∫ ω, X ω * Y ω ∂P := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω hω1 hω2; simp [hω1, hω2, mul_comm]

private lemma norm_sq_toLp_eq_integral_sq {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ‖hX.toLp X‖ ^ 2 = ∫ ω, (X ω) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral_mul hX hX]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma ae_eq_of_toLp_eq {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (h : hX.toLp X = hY.toLp Y) : X =ᵐ[P] Y :=
  hX.coeFn_toLp.symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 P ↦ (u : Ω → ℝ)) h)).trans hY.coeFn_toLp)

private lemma covariance_congr_left {X₁ X₂ Y : Ω → ℝ} (hX : X₁ =ᵐ[P] X₂) :
    cov[X₁, Y; P] = cov[X₂, Y; P] := by
  simp only [covariance, integral_congr_ae hX]; refine integral_congr_ae ?_
  filter_upwards [hX] with ω hω; rw [hω]

private lemma covariance_congr_right {X Y₁ Y₂ : Ω → ℝ} (hY : Y₁ =ᵐ[P] Y₂) :
    cov[X, Y₁; P] = cov[X, Y₂; P] := by
  rw [covariance_comm, covariance_congr_left hY, covariance_comm]

private lemma ae_eq_noise_of_isPlanarARSol {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hsol : IsPlanarARSol a b c ε X P) (p : ℤ × ℤ) :
    ε p =ᵐ[P] fun ω ↦
      X p ω - a * X (p.1 - 1, p.2) ω - b * X (p.1, p.2 - 1) ω - c * X (p.1 - 1, p.2 - 1) ω := by
  filter_upwards [hsol p.1 p.2] with ω hω; linarith

private lemma cov_sol_noise_stencil [IsProbabilityMeasure P] {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (u h : ℤ × ℤ) :
    cov[X (u + h), ε u; P] =
      planarAutocov X P h - a * planarAutocov X P (h.1 + 1, h.2) -
        b * planarAutocov X P (h.1, h.2 + 1) - c * planarAutocov X P (h.1 + 1, h.2 + 1) := by
  have hm0 := hX.memLp (u + h); have hm1 := hX.memLp u
  have hm2 := (hX.memLp (u.1 - 1, u.2)).const_mul a
  have hm3 := (hX.memLp (u.1, u.2 - 1)).const_mul b
  have hm4 := (hX.memLp (u.1 - 1, u.2 - 1)).const_mul c
  rw [covariance_congr_right (ae_eq_noise_of_isPlanarARSol hsol u),
    show (fun ω ↦ X u ω - a * X (u.1 - 1, u.2) ω - b * X (u.1, u.2 - 1) ω -
          c * X (u.1 - 1, u.2 - 1) ω) =
        (((X u - fun ω ↦ a * X (u.1 - 1, u.2) ω) - fun ω ↦ b * X (u.1, u.2 - 1) ω) -
          fun ω ↦ c * X (u.1 - 1, u.2 - 1) ω) by rfl,
    covariance_sub_right hm0 ((hm1.sub hm2).sub hm3) hm4,
    covariance_sub_right hm0 (hm1.sub hm2) hm3, covariance_sub_right hm0 hm1 hm2,
    covariance_const_mul_right, covariance_const_mul_right, covariance_const_mul_right,
    hX.cov_eq_planarAutocov, hX.cov_eq_planarAutocov,
    hX.cov_eq_planarAutocov, hX.cov_eq_planarAutocov, add_sub_cancel_left,
    show (u + h) - (u.1 - 1, u.2) = (h.1 + 1, h.2) from Prod.ext (by dsimp; ring) (by dsimp; ring),
    show (u + h) - (u.1, u.2 - 1) = (h.1, h.2 + 1) from Prod.ext (by dsimp; ring) (by dsimp; ring),
    show (u + h) - (u.1 - 1, u.2 - 1) = (h.1 + 1, h.2 + 1) from
      Prod.ext (by dsimp; ring) (by dsimp; ring)]

end Helpers

/-! ### Joint stationarity and cross-covariance with planar white noise -/

/-- Any wide-sense stationary field $X$ solving `IsPlanarARSol a b c ε X P` is jointly wide-sense
stationary with its residual noise field $\epsilon$. -/
theorem isJointlyPlanarStationary_of_isPlanarARSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    IsJointlyPlanarStationary X ε P := by
  refine ⟨hX, IsPlanarARSol.isPlanarStationary_noise hX hsol, fun p h ↦ ?_⟩
  rw [cov_sol_noise_stencil hX hsol p h, ← cov_sol_noise_stencil hX hsol (0, 0) h,
    show ((0, 0) : ℤ × ℤ) + h = h from zero_add h]

/-- Cross-covariance identity $\mathrm{Cov}_P(\epsilon_{0,0}, X_{k,l}) = \sigma^2 \psi_{k,l}$ for
any wide-sense stationary planar AR(1) solution $X$ when $D > 0$. -/
theorem cov_whiteNoise_zero_sol_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (k l : ℤ) :
    cov[ε (0, 0), X (k, l); P] = σSq * planarTransferCoeff a b c k l := by
  have hcov_lin :
      cov[ε (0, 0), X (k, l); P] =
        planarAutocov X P (-k, -l) - a * planarAutocov X P (-k - 1, -l) -
          b * planarAutocov X P (-k, -l - 1) - c * planarAutocov X P (-k - 1, -l - 1) := by
    have h0 : ((0, 0) : ℤ × ℤ) + (k, l) = (k, l) := zero_add (k, l)
    rw [covariance_comm, ← h0, cov_sol_noise_stencil hX hsol (0, 0) (k, l),
      ← hX.planarAutocov_neg (k, l), ← hX.planarAutocov_neg (k + 1, l),
      ← hX.planarAutocov_neg (k, l + 1), ← hX.planarAutocov_neg (k + 1, l + 1),
      show -((k + 1, l) : ℤ × ℤ) = (-k - 1, -l) from Prod.ext (by dsimp; ring) rfl,
      show -((k, l + 1) : ℤ × ℤ) = (-k, -l - 1) from Prod.ext rfl (by dsimp; ring),
      show -((k + 1, l + 1) : ℤ × ℤ) = (-k - 1, -l - 1) from
        Prod.ext (by dsimp; ring) (by dsimp; ring)]
    rfl
  have hsd := (integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos
    hD hε hX hsol).2
  have hsd_cont : Continuous (planarSpectralDensity a b c σSq) := by
    rw [planarSpectralDensity_def]
    exact continuous_const.div (continuous_planarDenom a b c) fun ν ↦
      (planarDenom_pos_of_planarDiscriminant_pos hD ν).ne'
  let F (r s : ℤ) (ν₁ ν₂ : ℝ) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * (r * ν₁ + s * ν₂)) *
      (planarSpectralDensity a b c σSq (ν₁, ν₂) : ℂ)
  have hF_cont (r s : ℤ) : Continuous (Function.uncurry (F r s)) := by
    refine Continuous.mul ?_ (Complex.continuous_ofReal.comp hsd_cont)
    change Continuous fun q : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (r * q.1 + s * q.2))
    fun_prop
  have hF_in (r s : ℤ) (ν₁ : ℝ) : IntervalIntegrable (F r s ν₁) volume (-1 / 2) (1 / 2) :=
    ((hF_cont r s).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hF_out (r s : ℤ) :
      IntervalIntegrable (fun ν₁ : ℝ ↦ ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), F r s ν₁ ν₂)
        volume (-1 / 2) (1 / 2) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hF_cont r s) (-1 / 2) (1 / 2)).intervalIntegrable _ _
  have hcomb {g₀ g₁ g₂ g₃ : ℝ → ℂ}
      (hi₀ : IntervalIntegrable g₀ volume (-1 / 2) (1 / 2))
      (hi₁ : IntervalIntegrable g₁ volume (-1 / 2) (1 / 2))
      (hi₂ : IntervalIntegrable g₂ volume (-1 / 2) (1 / 2))
      (hi₃ : IntervalIntegrable g₃ volume (-1 / 2) (1 / 2)) :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2), g₀ x) - (a : ℂ) * (∫ x in (-1 / 2 : ℝ)..(1 / 2), g₁ x) -
          (b : ℂ) * (∫ x in (-1 / 2 : ℝ)..(1 / 2), g₂ x) -
          (c : ℂ) * (∫ x in (-1 / 2 : ℝ)..(1 / 2), g₃ x) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2),
          (g₀ x - (a : ℂ) * g₁ x - (b : ℂ) * g₂ x - (c : ℂ) * g₃ x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi₀ (hi₁.const_mul _),
      ← intervalIntegral.integral_sub (hi₀.sub (hi₁.const_mul _)) (hi₂.const_mul _),
      ← intervalIntegral.integral_sub
        ((hi₀.sub (hi₁.const_mul _)).sub (hi₂.const_mul _)) (hi₃.const_mul _)]
  rw [hcov_lin]
  apply Complex.ofReal_inj.mp
  push_cast
  rw [hsd.planarAutocov_eq_intervalIntegral (-k) (-l),
    hsd.planarAutocov_eq_intervalIntegral (-k - 1) (-l),
    hsd.planarAutocov_eq_intervalIntegral (-k) (-l - 1),
    hsd.planarAutocov_eq_intervalIntegral (-k - 1) (-l - 1),
    ofReal_planarTransferCoeff_eq_integral]
  change (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), F (-k) (-l) ν₁ ν₂) -
      (a : ℂ) * (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
        ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), F (-k - 1) (-l) ν₁ ν₂) -
      (b : ℂ) * (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
        ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), F (-k) (-l - 1) ν₁ ν₂) -
      (c : ℂ) * (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
        ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), F (-k - 1) (-l - 1) ν₁ ν₂) = _
  rw [hcomb (hF_out (-k) (-l)) (hF_out (-k - 1) (-l)) (hF_out (-k) (-l - 1))
    (hF_out (-k - 1) (-l - 1)), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ν₁ _ ↦ ?_
  rw [hcomb (hF_in (-k) (-l) ν₁) (hF_in (-k - 1) (-l) ν₁) (hF_in (-k) (-l - 1) ν₁)
    (hF_in (-k - 1) (-l - 1) ν₁), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
  dsimp only [F]
  have hexp (d₁ d₂ : ℤ) :
      Complex.exp (2 * Real.pi * Complex.I * ((-k - d₁ : ℤ) * ν₁ + (-l - d₂ : ℤ) * ν₂)) =
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) *
          Complex.exp (-2 * Real.pi * Complex.I * (d₁ * ν₁ + d₂ * ν₂)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hconj :
      1 - (a : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ν₁) -
          (b : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ν₂) -
          (c : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ν₁ + ν₂)) =
        conj (planarCharPoly a b c (ν₁, ν₂)) := by
    rw [conj_planarCharPoly, planarCharPoly_apply]
    simp only [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]
    congr 1; · (congr 1 <;> congr 2 <;> ring)
    · congr 2; ring
  have hg_pos := planarDenom_pos_of_planarDiscriminant_pos hD (ν₁, ν₂)
  have hpoly_ne : planarCharPoly a b c (ν₁, ν₂) ≠ 0 := fun hz ↦
    hg_pos.ne' (planarDenom_eq_zero_iff.mpr hz)
  have hconj_ne : conj (planarCharPoly a b c (ν₁, ν₂)) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr hpoly_ne
  have hdenom_eq : (planarDenom a b c (ν₁, ν₂) : ℂ) =
      planarCharPoly a b c (ν₁, ν₂) * conj (planarCharPoly a b c (ν₁, ν₂)) := by
    rw [planarDenom_apply, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have he0 := hexp 0 0; have he1 := hexp 1 0; have he2 := hexp 0 1; have he3 := hexp 1 1
  simp only [sub_zero, Int.cast_zero, Int.cast_one, zero_mul, one_mul, add_zero, zero_add,
    mul_zero, Complex.exp_zero, mul_one] at he0 he1 he2 he3
  rw [he0, he1, he2, he3, planarSpectralDensity_apply, Complex.ofReal_div, hdenom_eq]
  set E := Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂))
  set Z := planarCharPoly a b c (ν₁, ν₂)
  calc E * ((σSq : ℂ) / (Z * conj Z)) -
          (a : ℂ) * (E * Complex.exp (-2 * Real.pi * Complex.I * ν₁) * ((σSq : ℂ) / (Z * conj Z))) -
          (b : ℂ) * (E * Complex.exp (-2 * Real.pi * Complex.I * ν₂) * ((σSq : ℂ) / (Z * conj Z))) -
          (c : ℂ) * (E * Complex.exp (-2 * Real.pi * Complex.I * (ν₁ + ν₂)) *
            ((σSq : ℂ) / (Z * conj Z)))
      = E * conj Z * ((σSq : ℂ) / (Z * conj Z)) := by rw [← hconj]; ring
    _ = (σSq : ℂ) * (E / Z) := by field_simp [hpoly_ne, hconj_ne]

/-- Cross-moment identity $\int \epsilon_{0,0} X_{k,l} \, dP = \sigma^2 \psi_{k,l}$ for any
wide-sense stationary planar AR(1) solution $X$ when $D > 0$. -/
theorem integral_whiteNoise_zero_mul_sol_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (k l : ℤ) :
    ∫ ω, ε (0, 0) ω * X (k, l) ω ∂P = σSq * planarTransferCoeff a b c k l := by
  have hcov := cov_whiteNoise_zero_sol_eq hD hε hX hsol k l
  rw [covariance_eq_sub (hε.memLp (0, 0)) (hX.memLp (k, l)), hε.integral_eq_zero (0, 0),
    zero_mul, sub_zero] at hcov
  exact hcov

/-- Translated cross-covariance identity $\mathrm{Cov}_P(X_{i,j}, \epsilon_{i-k, j-l}) =
\sigma^2 \psi_{k,l}$ at arbitrary sites $(i, j) \in \mathbb{Z}^2$ when $D > 0$. -/
theorem cov_sol_whiteNoise_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (i j k l : ℤ) :
    cov[X (i, j), ε (i - k, j - l); P] = σSq * planarTransferCoeff a b c k l := by
  have hjoint := isJointlyPlanarStationary_of_isPlanarARSol hX hsol
  have hadd : ((i - k, j - l) : ℤ × ℤ) + (k, l) = (i, j) :=
    Prod.ext (by dsimp; ring) (by dsimp; ring)
  rw [← hadd, hjoint.2.2 (i - k, j - l) (k, l), covariance_comm]
  exact cov_whiteNoise_zero_sol_eq hD hε hX hsol k l

/-! ### White-noise subspace $\mathcal{H}_1$ and orthogonal projector $P_1$ -/

/-- Normalized planar white noise $\sigma^{-1} \epsilon_p$ forms an orthonormal family in
$L^2(\Omega, P)$ indexed by $\mathbb{Z}^2$ whenever $\sigma^2 > 0$. -/
theorem IsPlanarWhiteNoise.orthonormal_inv_sqrt_smul_toLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) :
    Orthonormal ℝ (fun p : ℤ × ℤ ↦ (Real.sqrt σSq)⁻¹ • (hε.memLp p).toLp (ε p)) := by
  rw [orthonormal_iff_ite]; intro p q; split_ifs with hpq
  · subst hpq
    rw [real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt hσ.le, hε.norm_toLp_sq p, inv_mul_cancel₀ hσ.ne']
  · rw [real_inner_smul_left, real_inner_smul_right, hε.inner_toLp_eq_zero hpq, mul_zero, mul_zero]

/-- Orthogonal-projection coefficient $\theta_Y(q) = \sigma^{-2} \int Y_q \epsilon_{0,0} \, dP$
onto the white-noise shift subspace $\mathcal{H}_1$. -/
noncomputable def planarWhiteNoiseProjCoeff {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) (q : ℤ × ℤ) : ℝ :=
  σSq⁻¹ * ∫ ω, Y q ω * ε (0, 0) ω ∂P

lemma planarWhiteNoiseProjCoeff_def {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) :
    planarWhiteNoiseProjCoeff ε σSq P Y = fun q ↦ σSq⁻¹ * ∫ ω, Y q ω * ε (0, 0) ω ∂P := by rfl

@[simp, grind =]
lemma planarWhiteNoiseProjCoeff_apply {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) (q : ℤ × ℤ) :
    planarWhiteNoiseProjCoeff ε σSq P Y q = σSq⁻¹ * ∫ ω, Y q ω * ε (0, 0) ω ∂P := by rfl

private lemma integral_mul_whiteNoise_eq_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (r : ℤ × ℤ) :
    ∫ ω, Z ω * ε r ω ∂P = cov[Z, ε r; P] := by
  rw [covariance_eq_sub hZ (hε.memLp r), hε.integral_eq_zero r, mul_zero, sub_zero]; rfl

private lemma inner_toLp_jointlyStationary_whiteNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε Y : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) (hY : IsJointlyPlanarStationary Y ε P) (p q : ℤ × ℤ) :
    ⟪(hY.1.memLp p).toLp (Y p), (hε.memLp (p - q)).toLp (ε (p - q))⟫ =
      ∫ ω, Y q ω * ε (0, 0) ω ∂P := by
  rw [inner_toLp_eq_integral_mul (hY.1.memLp p) (hε.memLp (p - q)),
    integral_mul_whiteNoise_eq_cov hε (hY.1.memLp p) (p - q),
    integral_mul_whiteNoise_eq_cov hε (hY.1.memLp q) (0, 0), ← hY.2.2 (p - q) q, sub_add_cancel]

/-- Bessel square-summability $\sum_{q \in \mathbb{Z}^2} \theta_Y(q)^2 < \infty$ of the projection
coefficients of any field $Y$ jointly wide-sense stationary with $\epsilon$ when $\sigma^2 > 0$. -/
theorem summable_sq_planarWhiteNoiseProjCoeff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε Y : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) (hY : IsJointlyPlanarStationary Y ε P) :
    Summable (fun q : ℤ × ℤ ↦ (planarWhiteNoiseProjCoeff ε σSq P Y q) ^ 2) := by
  have horth := hε.orthonormal_inv_sqrt_smul_toLp hσ
  have hbessel := horth.inner_products_summable (x := (hY.1.memLp (0, 0)).toLp (Y (0, 0)))
  refine (((Equiv.neg (ℤ × ℤ)).summable_iff.mpr hbessel).mul_left σSq⁻¹).congr fun q ↦ ?_
  change σSq⁻¹ * ‖⟪(Real.sqrt σSq)⁻¹ • (hε.memLp (-q)).toLp (ε (-q)),
      (hY.1.memLp (0, 0)).toLp (Y (0, 0))⟫‖ ^ 2 = (planarWhiteNoiseProjCoeff ε σSq P Y q) ^ 2
  rw [show -q = (0, 0) - q from (zero_sub q).symm, real_inner_smul_left, real_inner_comm,
    inner_toLp_jointlyStationary_whiteNoise hε hY (0, 0) q, Real.norm_eq_abs, sq_abs, mul_pow,
    inv_pow, Real.sq_sqrt hσ.le, planarWhiteNoiseProjCoeff_apply]; ring

/-- Orthogonal projection field $(P_1 Y)_p$ of $Y$ onto the white-noise shift subspace
$\mathcal{H}_1 \subset L^2(\Omega, P)$, realized as the underlying function of the $L^2(\Omega, P)$
series $\sum_{q \in \mathbb{Z}^2} \theta_Y(q) \epsilon_{p - q}$. -/
noncomputable def planarWhiteNoiseProj {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) : Ω → ℝ :=
  ((∑' q : ℤ × ℤ, planarWhiteNoiseProjCoeff ε σSq P Y q •
    @dite (Lp ℝ 2 P) (MemLp (ε (p - q)) 2 P) (Classical.propDecidable _)
      (fun h ↦ h.toLp (ε (p - q))) (fun _ ↦ 0) : Lp ℝ 2 P) : Ω → ℝ)

lemma planarWhiteNoiseProj_def {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) :
    planarWhiteNoiseProj ε σSq P Y = fun p ↦
      ((∑' q : ℤ × ℤ, planarWhiteNoiseProjCoeff ε σSq P Y q •
        @dite (Lp ℝ 2 P) (MemLp (ε (p - q)) 2 P) (Classical.propDecidable _)
          (fun h ↦ h.toLp (ε (p - q))) (fun _ ↦ 0) : Lp ℝ 2 P) : Ω → ℝ) := by rfl

@[simp, grind =]
lemma planarWhiteNoiseProj_apply {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarWhiteNoiseProj ε σSq P Y p ω =
      ((∑' q : ℤ × ℤ, planarWhiteNoiseProjCoeff ε σSq P Y q •
        @dite (Lp ℝ 2 P) (MemLp (ε (p - q)) 2 P) (Classical.propDecidable _)
          (fun h ↦ h.toLp (ε (p - q))) (fun _ ↦ 0) : Lp ℝ 2 P) : Ω → ℝ) ω := by rfl

private noncomputable def planarWhiteNoiseProjLp {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) : Lp ℝ 2 P :=
  ∑' q : ℤ × ℤ, planarWhiteNoiseProjCoeff ε σSq P Y q •
    @dite (Lp ℝ 2 P) (MemLp (ε (p - q)) 2 P) (Classical.propDecidable _)
      (fun h ↦ h.toLp (ε (p - q))) (fun _ ↦ 0)

/-- Every site of `planarWhiteNoiseProj ε σSq P Y` belongs to $L^2(\Omega, P)$. -/
theorem memLp_planarWhiteNoiseProj {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) :
    MemLp (planarWhiteNoiseProj ε σSq P Y p) 2 P :=
  Lp.memLp (planarWhiteNoiseProjLp ε σSq P Y p)

private lemma toLp_planarWhiteNoiseProj_eq_lp {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω} {Y : ℤ × ℤ → Ω → ℝ} {p : ℤ × ℤ}
    (hm : MemLp (planarWhiteNoiseProj ε σSq P Y p) 2 P) :
    hm.toLp (planarWhiteNoiseProj ε σSq P Y p) = planarWhiteNoiseProjLp ε σSq P Y p :=
  Lp.ext hm.coeFn_toLp

/-- In `Lp ℝ 2 P`, `toLp` of `planarWhiteNoiseProj ε σSq P Y p` equals the white-noise series
$\sum'_{q \in \mathbb{Z}^2} \theta_Y(q) \epsilon_{p - q}$. -/
theorem toLp_planarWhiteNoiseProj_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε Y : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    (memLp_planarWhiteNoiseProj ε σSq P Y p).toLp (planarWhiteNoiseProj ε σSq P Y p) =
      ∑' q : ℤ × ℤ,
        planarWhiteNoiseProjCoeff ε σSq P Y q • (hε.memLp (p - q)).toLp (ε (p - q)) := by
  rw [toLp_planarWhiteNoiseProj_eq_lp]
  exact tsum_congr fun q ↦ by simp only [hε.memLp (p - q), ↓reduceDIte]

private lemma toLp_planarWhiteNoiseProj_eq_tsum_reindex {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε Y : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    (memLp_planarWhiteNoiseProj ε σSq P Y p).toLp (planarWhiteNoiseProj ε σSq P Y p) =
      ∑' r : ℤ × ℤ, planarWhiteNoiseProjCoeff ε σSq P Y (p - r) • (hε.memLp r).toLp (ε r) := by
  rw [toLp_planarWhiteNoiseProj_eq_tsum hε p, ← (Equiv.subLeft p).tsum_eq]
  exact tsum_congr fun r ↦ by simp [Equiv.subLeft_apply]

/-- Unconditional `HasSum` convergence in `Lp ℝ 2 P` of the white-noise series for
`planarWhiteNoiseProj ε σSq P Y p` when $\sigma^2 > 0$ and $(Y, \epsilon)$ are jointly
stationary. -/
theorem hasSum_toLp_planarWhiteNoiseProj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε Y : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) (hY : IsJointlyPlanarStationary Y ε P)
    (p : ℤ × ℤ) :
    HasSum (fun q : ℤ × ℤ ↦
        planarWhiteNoiseProjCoeff ε σSq P Y q • (hε.memLp (p - q)).toLp (ε (p - q)))
      ((memLp_planarWhiteNoiseProj ε σSq P Y p).toLp (planarWhiteNoiseProj ε σSq P Y p)) := by
  have hsq : Summable (fun r : ℤ × ℤ ↦ (planarWhiteNoiseProjCoeff ε σSq P Y (p - r)) ^ 2) :=
    (Equiv.subLeft p).summable_iff.mpr (summable_sq_planarWhiteNoiseProjCoeff hσ hε hY)
  have hhas := hε.hasSum_lp_two_of_summable_sq hsq
  rw [← toLp_planarWhiteNoiseProj_eq_tsum_reindex hε p] at hhas
  exact ((Equiv.subLeft p).hasSum_iff.mpr hhas).congr_fun fun q ↦ by simp [Equiv.subLeft_apply]

private lemma planarWhiteNoiseProjLp_shift {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) (d p : ℤ × ℤ) :
    planarWhiteNoiseProjLp ε σSq P (fun q ↦ Y (q - d)) p =
      planarWhiteNoiseProjLp ε σSq P Y (p - d) := by
  dsimp only [planarWhiteNoiseProjLp]; rw [← (Equiv.addRight d).tsum_eq]
  refine tsum_congr fun r ↦ ?_
  have h1 : planarWhiteNoiseProjCoeff ε σSq P (fun q ↦ Y (q - d)) ((Equiv.addRight d) r) =
      planarWhiteNoiseProjCoeff ε σSq P Y r := by
    simp only [Equiv.coe_addRight, planarWhiteNoiseProjCoeff_apply, add_sub_cancel_right]
  have h2 : p - (Equiv.addRight d) r = (p - d) - r := by simp only [Equiv.coe_addRight]; abel
  rw [h1, h2]

/-- Exact commutation $P_1 (L_x Y) = L_x (P_1 Y)$ with `planarShiftX`. -/
theorem planarWhiteNoiseProj_planarShiftX {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) :
    planarWhiteNoiseProj ε σSq P (planarShiftX Y) =
      planarShiftX (planarWhiteNoiseProj ε σSq P Y) := by
  ext p ω
  have hshift : planarShiftX Y = fun q ↦ Y (q - (1, 0)) := by
    ext q ω'; rw [planarShiftX_apply, show q - (1, 0) = (q.1 - 1, q.2) by ext <;> simp]
  rw [planarShiftX_apply, show (p.1 - 1, p.2) = p - (1, 0) by ext <;> simp, hshift]
  exact congrFun (congrArg (fun u : Lp ℝ 2 P ↦ (u : Ω → ℝ))
    (planarWhiteNoiseProjLp_shift ε σSq P Y (1, 0) p)) ω

/-- Almost-everywhere commutation $P_1 (L_x Y)_p = L_x (P_1 Y)_p$ at site $p \in \mathbb{Z}^2$. -/
theorem ae_eq_planarWhiteNoiseProj_planarShiftX {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) :
    planarWhiteNoiseProj ε σSq P (planarShiftX Y) p =ᵐ[P]
      planarShiftX (planarWhiteNoiseProj ε σSq P Y) p :=
  Filter.EventuallyEq.of_eq (congrFun (planarWhiteNoiseProj_planarShiftX ε σSq P Y) p)

/-- Exact commutation $P_1 (L_y Y) = L_y (P_1 Y)$ with `planarShiftY`. -/
theorem planarWhiteNoiseProj_planarShiftY {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) :
    planarWhiteNoiseProj ε σSq P (planarShiftY Y) =
      planarShiftY (planarWhiteNoiseProj ε σSq P Y) := by
  ext p ω
  have hshift : planarShiftY Y = fun q ↦ Y (q - (0, 1)) := by
    ext q ω'; rw [planarShiftY_apply, show q - (0, 1) = (q.1, q.2 - 1) by ext <;> simp]
  rw [planarShiftY_apply, show (p.1, p.2 - 1) = p - (0, 1) by ext <;> simp, hshift]
  exact congrFun (congrArg (fun u : Lp ℝ 2 P ↦ (u : Ω → ℝ))
    (planarWhiteNoiseProjLp_shift ε σSq P Y (0, 1) p)) ω

/-- Almost-everywhere commutation $P_1 (L_y Y)_p = L_y (P_1 Y)_p$ at site $p \in \mathbb{Z}^2$. -/
theorem ae_eq_planarWhiteNoiseProj_planarShiftY {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) (Y : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) :
    planarWhiteNoiseProj ε σSq P (planarShiftY Y) p =ᵐ[P]
      planarShiftY (planarWhiteNoiseProj ε σSq P Y) p :=
  Filter.EventuallyEq.of_eq (congrFun (planarWhiteNoiseProj_planarShiftY ε σSq P Y) p)

private lemma planarWhiteNoiseProjCoeff_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) (q : ℤ × ℤ) :
    planarWhiteNoiseProjCoeff ε σSq P ε q = if q = (0, 0) then 1 else 0 := by
  rw [planarWhiteNoiseProjCoeff_apply]; split_ifs with hq
  · subst hq
    rw [show (fun ω ↦ ε (0, 0) ω * ε (0, 0) ω) = fun ω ↦ (ε (0, 0) ω) ^ 2 from
      funext fun _ ↦ (sq _).symm, hε.integral_sq_eq (0, 0), inv_mul_cancel₀ hσ.ne']
  · rw [integral_mul_whiteNoise_eq_cov hε (hε.memLp q) (0, 0), hε.cov_eq_zero hq, mul_zero]

private lemma toLp_planarWhiteNoiseProj_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    (memLp_planarWhiteNoiseProj ε σSq P ε p).toLp (planarWhiteNoiseProj ε σSq P ε p) =
      (hε.memLp p).toLp (ε p) := by
  rw [toLp_planarWhiteNoiseProj_eq_tsum hε p, tsum_eq_single (0, 0)]
  · rw [planarWhiteNoiseProjCoeff_self hσ hε (0, 0)]; simp [show p - (0, 0) = p from sub_zero p]
  · intro q hq
    rw [planarWhiteNoiseProjCoeff_self hσ hε q, ite_eq_right_iff.mpr fun h0 ↦ (hq h0).elim,
      zero_smul]

/-- Fixed-point property $(P_1 \epsilon)_p = \epsilon_p$ a.e. for white noise ($\sigma^2 > 0$). -/
theorem ae_eq_planarWhiteNoiseProj_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    planarWhiteNoiseProj ε σSq P ε p =ᵐ[P] ε p :=
  ae_eq_of_toLp_eq (memLp_planarWhiteNoiseProj ε σSq P ε p) (hε.memLp p)
    (toLp_planarWhiteNoiseProj_self hσ hε p)

/-- Orthogonality $\langle Y_p - (P_1 Y)_p, (P_1 Y)_p \rangle_{L^2(P)} = 0$ in `Lp ℝ 2 P` when
$\sigma^2 > 0$ and $(Y, \epsilon)$ are jointly wide-sense stationary. -/
theorem inner_sub_toLp_planarWhiteNoiseProj_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε Y : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) (hY : IsJointlyPlanarStationary Y ε P)
    (p : ℤ × ℤ) :
    ⟪(hY.1.memLp p).toLp (Y p) -
        (memLp_planarWhiteNoiseProj ε σSq P Y p).toLp (planarWhiteNoiseProj ε σSq P Y p),
      (memLp_planarWhiteNoiseProj ε σSq P Y p).toLp (planarWhiteNoiseProj ε σSq P Y p)⟫ = 0 := by
  set uY : Lp ℝ 2 P := (hY.1.memLp p).toLp (Y p)
  set uP := (memLp_planarWhiteNoiseProj ε σSq P Y p).toLp (planarWhiteNoiseProj ε σSq P Y p)
  have hθ_sq_shift :
      Summable (fun r : ℤ × ℤ ↦ (planarWhiteNoiseProjCoeff ε σSq P Y (p - r)) ^ 2) :=
    (Equiv.subLeft p).summable_iff.mpr (summable_sq_planarWhiteNoiseProjCoeff hσ hε hY)
  have hnorm_uP :
      ⟪uP, uP⟫ = σSq * ∑' q : ℤ × ℤ, (planarWhiteNoiseProjCoeff ε σSq P Y q) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, show uP = ∑' r : ℤ × ℤ,
      planarWhiteNoiseProjCoeff ε σSq P Y (p - r) • (hε.memLp r).toLp (ε r) from
      toLp_planarWhiteNoiseProj_eq_tsum_reindex hε p, hε.norm_sq_tsum_lp_two hθ_sq_shift]
    congr 1; simpa [Equiv.subLeft_apply] using
      (Equiv.subLeft p).tsum_eq (fun q ↦ (planarWhiteNoiseProjCoeff ε σSq P Y q) ^ 2)
  have hinner_uY :
      ⟪uY, uP⟫ = σSq * ∑' q : ℤ × ℤ, (planarWhiteNoiseProjCoeff ε σSq P Y q) ^ 2 := by
    have hL := (innerSL ℝ uY).hasSum (hasSum_toLp_planarWhiteNoiseProj hσ hε hY p)
    rw [innerSL_apply_apply] at hL; rw [← hL.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [innerSL_apply_apply, real_inner_smul_right,
      inner_toLp_jointlyStationary_whiteNoise hε hY p q, planarWhiteNoiseProjCoeff_apply]
    have hne := hσ.ne'; field_simp [hne]
  rw [inner_sub_left, hinner_uY, hnorm_uP, sub_self]

/-- Pythagorean norm identity $\|Y_p - (P_1 Y)_p\|_{L^2}^2 = \|Y_p\|_{L^2}^2 -
\|(P_1 Y)_p\|_{L^2}^2$ in `Lp ℝ 2 P` when $\sigma^2 > 0$ and $(Y, \epsilon)$ are jointly
stationary. -/
theorem norm_sub_toLp_planarWhiteNoiseProj_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε Y : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) (hY : IsJointlyPlanarStationary Y ε P)
    (p : ℤ × ℤ) :
    ‖(hY.1.memLp p).toLp (Y p) -
        (memLp_planarWhiteNoiseProj ε σSq P Y p).toLp (planarWhiteNoiseProj ε σSq P Y p)‖ ^ 2 =
      ‖(hY.1.memLp p).toLp (Y p)‖ ^ 2 -
        ‖(memLp_planarWhiteNoiseProj ε σSq P Y p).toLp
          (planarWhiteNoiseProj ε σSq P Y p)‖ ^ 2 := by
  set uY : Lp ℝ 2 P := (hY.1.memLp p).toLp (Y p)
  set uP := (memLp_planarWhiteNoiseProj ε σSq P Y p).toLp (planarWhiteNoiseProj ε σSq P Y p)
  have horth : ⟪uY - uP, uP⟫ = 0 := inner_sub_toLp_planarWhiteNoiseProj_eq_zero hσ hε hY p
  have hadd := norm_add_sq_real (uY - uP) uP; rw [sub_add_cancel, horth] at hadd; linarith

/-- Wide-sense stationarity of `planarWhiteNoiseProj ε σSq P Y` whenever $\sigma^2 > 0$ and
$(Y, \epsilon)$ are jointly wide-sense stationary. -/
theorem isPlanarStationary_planarWhiteNoiseProj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε Y : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) (hY : IsJointlyPlanarStationary Y ε P) :
    IsPlanarStationary (planarWhiteNoiseProj ε σSq P Y) P := by
  have hshift_sq (u : ℤ × ℤ) :
      Summable (fun r : ℤ × ℤ ↦ (planarWhiteNoiseProjCoeff ε σSq P Y (u - r)) ^ 2) :=
    (Equiv.subLeft u).summable_iff.mpr (summable_sq_planarWhiteNoiseProjCoeff hσ hε hY)
  have hlp_eq (u : ℤ × ℤ) : planarWhiteNoiseProjLp ε σSq P Y u =
      ∑' r : ℤ × ℤ, planarWhiteNoiseProjCoeff ε σSq P Y (u - r) • (hε.memLp r).toLp (ε r) := by
    rw [← toLp_planarWhiteNoiseProj_eq_lp (memLp_planarWhiteNoiseProj ε σSq P Y u)]
    exact toLp_planarWhiteNoiseProj_eq_tsum_reindex hε u
  have hmean0 (u : ℤ × ℤ) : ∫ ω, planarWhiteNoiseProj ε σSq P Y u ω ∂P = 0 := by
    change ∫ ω, (planarWhiteNoiseProjLp ε σSq P Y u : Ω → ℝ) ω ∂P = 0
    rw [hlp_eq u]; exact hε.integral_tsum_lp_two_eq_zero (hshift_sq u)
  refine ⟨memLp_planarWhiteNoiseProj ε σSq P Y, fun p ↦ by rw [hmean0 p, hmean0 (0, 0)],
    fun p h ↦ ?_⟩
  change cov[(planarWhiteNoiseProjLp ε σSq P Y p : Ω → ℝ),
      (planarWhiteNoiseProjLp ε σSq P Y (p - h) : Ω → ℝ); P] =
    cov[(planarWhiteNoiseProjLp ε σSq P Y h : Ω → ℝ),
      (planarWhiteNoiseProjLp ε σSq P Y (0, 0) : Ω → ℝ); P]
  rw [hlp_eq p, hlp_eq (p - h), hlp_eq h, hlp_eq (0, 0),
    hε.covariance_tsum_lp_two (hshift_sq p) (hshift_sq (p - h)),
    hε.covariance_tsum_lp_two (hshift_sq h) (hshift_sq (0, 0))]
  congr 1; rw [← (Equiv.addRight (p - h)).tsum_eq]; refine tsum_congr fun r ↦ ?_
  change planarWhiteNoiseProjCoeff ε σSq P Y (p - (r + (p - h))) *
      planarWhiteNoiseProjCoeff ε σSq P Y ((p - h) - (r + (p - h))) = _
  rw [show p - (r + (p - h)) = h - r by abel,
    show (p - h) - (r + (p - h)) = (0, 0) - r from Prod.ext (by dsimp; ring) (by dsimp; ring)]

/-- Applying `planarWhiteNoiseProj` to a wide-sense stationary planar AR(1) solution $X$ yields
another solution `IsPlanarARSol a b c ε (planarWhiteNoiseProj ε σSq P X) P` when $\sigma^2 > 0$. -/
theorem isPlanarARSol_planarWhiteNoiseProj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) :
    IsPlanarARSol a b c ε (planarWhiteNoiseProj ε σSq P X) P := by
  have hjoint := isJointlyPlanarStationary_of_isPlanarARSol hX hsol
  have hcoeff_ar (q : ℤ × ℤ) :
      planarWhiteNoiseProjCoeff ε σSq P X q -
        a * planarWhiteNoiseProjCoeff ε σSq P X (q - (1, 0)) -
        b * planarWhiteNoiseProjCoeff ε σSq P X (q - (0, 1)) -
        c * planarWhiteNoiseProjCoeff ε σSq P X (q - (1, 1)) =
      planarWhiteNoiseProjCoeff ε σSq P ε q := by
    have hm0 := hX.memLp q; have hm1 := (hX.memLp (q.1 - 1, q.2)).const_mul a
    have hm2 := (hX.memLp (q.1, q.2 - 1)).const_mul b
    have hm3 := (hX.memLp (q.1 - 1, q.2 - 1)).const_mul c
    have hcov_eq : cov[ε q, ε (0, 0); P] = cov[X q, ε (0, 0); P] -
        a * cov[X (q.1 - 1, q.2), ε (0, 0); P] - b * cov[X (q.1, q.2 - 1), ε (0, 0); P] -
        c * cov[X (q.1 - 1, q.2 - 1), ε (0, 0); P] := by
      rw [covariance_congr_left (ae_eq_noise_of_isPlanarARSol hsol q),
        show (fun ω ↦ X q ω - a * X (q.1 - 1, q.2) ω - b * X (q.1, q.2 - 1) ω -
              c * X (q.1 - 1, q.2 - 1) ω) =
            (((X q - fun ω ↦ a * X (q.1 - 1, q.2) ω) - fun ω ↦ b * X (q.1, q.2 - 1) ω) -
              fun ω ↦ c * X (q.1 - 1, q.2 - 1) ω) by rfl,
        covariance_sub_left ((hm0.sub hm1).sub hm2) hm3 (hε.memLp (0, 0)),
        covariance_sub_left (hm0.sub hm1) hm2 (hε.memLp (0, 0)),
        covariance_sub_left hm0 hm1 (hε.memLp (0, 0)),
        covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_left]
    simp only [planarWhiteNoiseProjCoeff_apply, show q - (1, 0) = (q.1 - 1, q.2) by ext <;> simp,
      show q - (0, 1) = (q.1, q.2 - 1) by ext <;> simp,
      show q - (1, 1) = (q.1 - 1, q.2 - 1) by ext <;> simp,
      integral_mul_whiteNoise_eq_cov hε (hX.memLp _) (0, 0),
      integral_mul_whiteNoise_eq_cov hε (hε.memLp q) (0, 0), hcov_eq]; ring
  rw [isPlanarARSol_iff_shift]; intro p
  have hshift_hasSum (d : ℤ × ℤ) :
      HasSum (fun q : ℤ × ℤ ↦ planarWhiteNoiseProjCoeff ε σSq P X (q - d) •
          (hε.memLp (p - q)).toLp (ε (p - q)))
        ((memLp_planarWhiteNoiseProj ε σSq P X (p - d)).toLp
          (planarWhiteNoiseProj ε σSq P X (p - d))) :=
    (((Equiv.subRight d).hasSum_iff.mpr
      (hasSum_toLp_planarWhiteNoiseProj hσ hε hjoint (p - d))).congr_fun fun q ↦ by
      simp only [Function.comp_def, Equiv.subRight_apply, show (p - d) - (q - d) = p - q by abel])
  set u0 := (memLp_planarWhiteNoiseProj ε σSq P X p).toLp (planarWhiteNoiseProj ε σSq P X p)
  set u1 := (memLp_planarWhiteNoiseProj ε σSq P X (p - (1, 0))).toLp
    (planarWhiteNoiseProj ε σSq P X (p - (1, 0)))
  set u2 := (memLp_planarWhiteNoiseProj ε σSq P X (p - (0, 1))).toLp
    (planarWhiteNoiseProj ε σSq P X (p - (0, 1)))
  set u3 := (memLp_planarWhiteNoiseProj ε σSq P X (p - (1, 1))).toLp
    (planarWhiteNoiseProj ε σSq P X (p - (1, 1)))
  have hs_congr : HasSum (fun q : ℤ × ℤ ↦ planarWhiteNoiseProjCoeff ε σSq P ε q •
      (hε.memLp (p - q)).toLp (ε (p - q))) (u0 - a • u1 - b • u2 - c • u3) :=
    ((((hasSum_toLp_planarWhiteNoiseProj hσ hε hjoint p).sub
      ((hshift_hasSum (1, 0)).const_smul a)).sub ((hshift_hasSum (0, 1)).const_smul b)).sub
      ((hshift_hasSum (1, 1)).const_smul c)).congr_fun fun q ↦ by
      rw [← hcoeff_ar q, sub_smul, sub_smul, sub_smul, smul_smul, smul_smul, smul_smul]
  have hlp_eq : u0 - a • u1 - b • u2 - c • u3 = (hε.memLp p).toLp (ε p) := by
    rw [← hs_congr.tsum_eq, ← toLp_planarWhiteNoiseProj_eq_tsum hε p]
    exact toLp_planarWhiteNoiseProj_self hσ hε p
  filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 P ↦ (u : Ω → ℝ)) hlp_eq),
    Lp.coeFn_sub (u0 - a • u1 - b • u2) (c • u3), Lp.coeFn_sub (u0 - a • u1) (b • u2),
    Lp.coeFn_sub u0 (a • u1), Lp.coeFn_smul a u1, Lp.coeFn_smul b u2, Lp.coeFn_smul c u3,
    (memLp_planarWhiteNoiseProj ε σSq P X p).coeFn_toLp,
    (memLp_planarWhiteNoiseProj ε σSq P X (p - (1, 0))).coeFn_toLp,
    (memLp_planarWhiteNoiseProj ε σSq P X (p - (0, 1))).coeFn_toLp,
    (memLp_planarWhiteNoiseProj ε σSq P X (p - (1, 1))).coeFn_toLp,
    (hε.memLp p).coeFn_toLp] with ω heq hsub3 hsub2 hsub1 hsm1 hsm2 hsm3 hc0 hc1 hc2 hc3 hεω
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub3 hsub2 hsub1 hsm1 hsm2 hsm3
  change ((u0 - a • u1 - b • u2 - c • u3 : Lp ℝ 2 P) : Ω → ℝ) ω =
    ((hε.memLp p).toLp (ε p) : Ω → ℝ) ω at heq
  rw [hsub3, hsub2, hsub1, hsm1, hsm2, hsm3, hc0, hc1, hc2, hc3, hεω,
    show p - (1, 0) = (p.1 - 1, p.2) by ext <;> simp,
    show p - (0, 1) = (p.1, p.2 - 1) by ext <;> simp,
    show p - (1, 1) = (p.1 - 1, p.2 - 1) by ext <;> simp] at heq
  simpa only [planarShiftX_apply, planarShiftY_apply] using heq

/-! ### Equality $X = P_1 X = \sum \psi_{k,l} \epsilon_{i-k, j-l}$ and almost-sure uniqueness -/

private lemma norm_sq_toLp_eq_planarAutocov_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ℤ × ℤ → Ω → ℝ}
    (hZ : IsPlanarStationary Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = 0) (p : ℤ × ℤ) :
    ‖(hZ.memLp p).toLp (Z p)‖ ^ 2 = planarAutocov Z P (0, 0) := by
  rw [norm_sq_toLp_eq_integral_sq (hZ.memLp p),
    ← variance_of_integral_eq_zero (hZ.memLp p).aemeasurable (hmean p),
    ← hZ.planarAutocov_zero_eq_variance p]

/-- Every wide-sense stationary planar AR(1) solution $X$ with $\sigma^2 > 0$ coincides almost
surely with `planarWhiteNoiseProj ε σSq P X` at every lattice site. -/
theorem ae_eq_planarWhiteNoiseProj_of_isPlanarARSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (p : ℤ × ℤ) :
    X p =ᵐ[P] planarWhiteNoiseProj ε σSq P X p := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  have hjoint := isJointlyPlanarStationary_of_isPlanarARSol hX hsol
  have hP_stat := isPlanarStationary_planarWhiteNoiseProj hσ hε hjoint
  have hP_sol := isPlanarARSol_planarWhiteNoiseProj hσ hε hX hsol
  obtain ⟨hX_mean, hX_sd⟩ :=
    integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos hD hε hX hsol
  obtain ⟨hP_mean, hP_sd⟩ :=
    integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos hD hε hP_stat hP_sol
  have hdiff_sq :
      ‖(hX.memLp p).toLp (X p) -
        (memLp_planarWhiteNoiseProj ε σSq P X p).toLp (planarWhiteNoiseProj ε σSq P X p)‖ ^ 2 =
        0 := by
    rw [norm_sub_toLp_planarWhiteNoiseProj_sq hσ hε hjoint p,
      norm_sq_toLp_eq_planarAutocov_zero hX hX_mean p,
      norm_sq_toLp_eq_planarAutocov_zero hP_stat hP_mean p,
      hX_sd.planarAutocov_eq_cos_integral 0 0, hP_sd.planarAutocov_eq_cos_integral 0 0, sub_self]
  exact ae_eq_of_toLp_eq (hX.memLp p) (memLp_planarWhiteNoiseProj ε σSq P X p)
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)))

/-- For any wide-sense stationary planar AR(1) solution $X$ with $\sigma^2 > 0$ and $D > 0$,
`planarWhiteNoiseProj ε σSq P X` coincides almost surely with `planarMovingAverageSol a b c ε`. -/
theorem planarWhiteNoiseProj_ae_eq_planarMovingAverageSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (p : ℤ × ℤ) :
    planarWhiteNoiseProj ε σSq P X p =ᵐ[P] planarMovingAverageSol a b c ε p := by
  have hθ_eq (q : ℤ × ℤ) :
      planarWhiteNoiseProjCoeff ε σSq P X q = planarTransferCoeff a b c q.1 q.2 := by
    rw [planarWhiteNoiseProjCoeff_apply,
      show (∫ ω, X q ω * ε (0, 0) ω ∂P) = ∫ ω, ε (0, 0) ω * X (q.1, q.2) ω ∂P from
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _),
      integral_whiteNoise_zero_mul_sol_eq hD hε hX hsol q.1 q.2, inv_mul_cancel_left₀ hσ.ne']
  refine ae_eq_of_toLp_eq (memLp_planarWhiteNoiseProj ε σSq P X p)
    (memLp_planarMovingAverageSol hD hε p) ?_
  rw [toLp_planarWhiteNoiseProj_eq_tsum hε p, toLp_planarMovingAverageSol_eq_tsum hD hε p]
  exact tsum_congr fun q ↦ by rw [hθ_eq q]; rfl

/-- **Uniqueness of the wide-sense stationary planar AR(1) solution for $D > 0$.** When
$\sigma^2 > 0$ and $D > 0$, every wide-sense stationary solution $X$ of `IsPlanarARSol a b c ε X P`
coincides almost surely at every site with `planarMovingAverageSol a b c ε`. -/
theorem ae_eq_planarMovingAverageSol_of_planarDiscriminant_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (p : ℤ × ℤ) :
    X p =ᵐ[P] planarMovingAverageSol a b c ε p :=
  (ae_eq_planarWhiteNoiseProj_of_isPlanarARSol hσ hε hX hsol p).trans
    (planarWhiteNoiseProj_ae_eq_planarMovingAverageSol hσ hD hε hX hsol p)

/-- **Unconditional almost-sure representation of any stationary planar AR(1) solution.** When
$\sigma^2 > 0$, any wide-sense stationary solution $X$ of `IsPlanarARSol a b c ε X P` automatically
satisfies $D > 0$ and coincides almost surely at every site with
`planarMovingAverageSol a b c ε`. -/
theorem ae_eq_planarMovingAverageSol_of_isPlanarARSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) (p : ℤ × ℤ) :
    X p =ᵐ[P] planarMovingAverageSol a b c ε p :=
  ae_eq_planarMovingAverageSol_of_planarDiscriminant_pos hσ
    (planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol) hε hX hsol p

/-- Any two wide-sense stationary solutions $X_1, X_2$ of the planar AR(1) equation driven by the
same planar white noise $\epsilon$ with $\sigma^2 > 0$ agree almost surely at every site. -/
theorem ae_eq_of_isPlanarARSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε X₁ X₂ : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX₁ : IsPlanarStationary X₁ P) (hsol₁ : IsPlanarARSol a b c ε X₁ P)
    (hX₂ : IsPlanarStationary X₂ P) (hsol₂ : IsPlanarARSol a b c ε X₂ P) (p : ℤ × ℤ) :
    X₁ p =ᵐ[P] X₂ p :=
  (ae_eq_planarMovingAverageSol_of_isPlanarARSol hσ hε hX₁ hsol₁ p).trans
    (ae_eq_planarMovingAverageSol_of_isPlanarARSol hσ hε hX₂ hsol₂ p).symm

/-- **Existence, uniqueness, and convergence of the stationary planar AR(1) solution.** Let
$\sigma^2 > 0$, $a, b, c \in \mathbb{R}$, and $\epsilon$ be planar white noise with variance
$\sigma^2$ on a probability space $(\Omega, P)$. If $D > 0$, then `planarMovingAverageSol a b c ε`
is the unique wide-sense stationary solution up to almost-sure equality, the transfer coefficients
$\psi_{k,l}$ are absolutely summable, and the moving-average double series converges in $L^2(P)$
and almost surely (including as an iterated sum). -/
theorem unique_isPlanarStationary_sol_of_whiteNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P) :
    (IsPlanarStationary (planarMovingAverageSol a b c ε) P ∧
      IsPlanarARSol a b c ε (planarMovingAverageSol a b c ε) P) ∧
    (∀ X : ℤ × ℤ → Ω → ℝ, IsPlanarStationary X P → IsPlanarARSol a b c ε X P →
      ∀ p : ℤ × ℤ, X p =ᵐ[P] planarMovingAverageSol a b c ε p) ∧
    (∀ X₁ X₂ : ℤ × ℤ → Ω → ℝ,
      IsPlanarStationary X₁ P → IsPlanarARSol a b c ε X₁ P →
      IsPlanarStationary X₂ P → IsPlanarARSol a b c ε X₂ P →
      ∀ p : ℤ × ℤ, X₁ p =ᵐ[P] X₂ p) ∧
    Summable (fun q : ℤ × ℤ ↦ |planarTransferCoeff a b c q.1 q.2|) ∧
    (∀ p : ℤ × ℤ, HasSum (fun q : ℤ × ℤ ↦ planarTransferCoeff a b c q.1 q.2 •
        (hε.memLp (p.1 - q.1, p.2 - q.2)).toLp (ε (p.1 - q.1, p.2 - q.2)))
      ((memLp_planarMovingAverageSol hD hε p).toLp (planarMovingAverageSol a b c ε p))) ∧
    (∀ p : ℤ × ℤ, ∀ᵐ ω ∂P,
      Summable (fun q : ℤ × ℤ ↦
        |planarTransferCoeff a b c q.1 q.2 * ε (p.1 - q.1, p.2 - q.2) ω|) ∧
      (∑' k : ℤ, ∑' l : ℤ, planarTransferCoeff a b c k l * ε (p.1 - k, p.2 - l) ω) =
        planarMovingAverageSol a b c ε p ω) := by
  refine ⟨⟨isPlanarStationary_planarMovingAverageSol hD hε,
      isPlanarARSol_planarMovingAverageSol hD hε⟩,
    fun X hX hsol p ↦ ae_eq_planarMovingAverageSol_of_planarDiscriminant_pos hσ hD hε hX hsol p,
    fun X₁ X₂ hX₁ hsol₁ hX₂ hsol₂ p ↦ ae_eq_of_isPlanarARSol hσ hε hX₁ hsol₁ hX₂ hsol₂ p,
    summable_abs_planarTransferCoeff_of_planarDiscriminant_pos hD,
    hasSum_toLp_planarMovingAverageSol hD hε, fun p ↦ ?_⟩
  filter_upwards [ae_summable_planarMovingAverageSol hD hε p,
    ae_tsum_prod_planarMovingAverageSol hD hε p] with _ hsum hprod using ⟨hsum, hprod⟩

end Papers.arxiv_2402_01563
