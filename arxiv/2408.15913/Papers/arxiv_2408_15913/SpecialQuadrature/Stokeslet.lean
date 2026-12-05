module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.SpecialQuadrature.DomainAndTaylor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Quadrature: Stokeslet Singularity Subtraction and Chebyshev Weights

This module formalizes Appendix A.1.1 (`\label{sec:SQ}`, lines 941--995) of Maxian and Donev
(`arXiv:2408.15913v2`) under standard Lean axioms:
1. Stokeslet singularity subtraction with exact inner coefficient $a_S(s)$ (`eq:Stsubtr`,
   `eq:UinnerSt`, `eq:StNSint`).
2. Smooth Stokeslet remainder $\mathbf{g}_{\mathrm{stok}}(s, s')$ and its removable-singularity
   limit as $s' \to s$ (`eq:FPre`, `eq:gttlimit`).
3. Arclength rescaling $\eta = -1 + 2s/L$, shifted/scaled Chebyshev nodes and quadrature on
   subintervals, Stokeslet Chebyshev weights $q_k^{(S)}(\eta)$ across all three branches
   (interior, left boundary, right boundary, and unified piecewise), exact polynomial quadrature
   theorems, and the counterexample to the printed upper limit `L` in `\eqref{eq:qRPY}`.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v2`),
Appendix A.1.1 (lines 941--995).

## Formalization notes

* In Appendix A.1.1 (`\label{eq:qRPY}`, line 992, and line 975), the rescaled upper limit is printed
  as `L` instead of `1`. `stokesletChebyshevWeight_paperFormula_counterexample` exhibits a concrete
  counterexample at `(L, a, k, η) = (2, 1/10, 0, 0)`, and `stokesletChebyshevWeight_interior`,
  `stokesletChebyshevWeight_left`, `stokesletChebyshevWeight_right`, and
  `stokesletChebyshevWeight_piecewise` establish the repaired formulas with upper limit `1`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix Polynomial
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2408_15913

/-! ### 1. Stokeslet Singularity Subtraction and Exact Inner Coefficient $a_S(s)$ -/

/-- Exact analytical coefficient $a_S(s) = \int_{D(s)} |s - s'|^{-1} \, ds'$ for the Stokeslet
singularity subtraction (Sec. A.1.1, lines 956--960; also denoted $a_L(s)$ in `eq:UinnerSt`). -/
def stokesletInnerCoeff (L a s : ℝ) : ℝ :=
  if 2 * a < s ∧ s < L - 2 * a then
    Real.log ((L - s) * s / (4 * a ^ 2))
  else if s ≤ 2 * a then
    Real.log ((L - s) / (2 * a))
  else
    Real.log (s / (2 * a))

/-- Definitional unfolding of `stokesletInnerCoeff`. -/
theorem stokesletInnerCoeff_def (L a s : ℝ) :
    stokesletInnerCoeff L a s =
      if 2 * a < s ∧ s < L - 2 * a then
        Real.log ((L - s) * s / (4 * a ^ 2))
      else if s ≤ 2 * a then
        Real.log ((L - s) / (2 * a))
      else
        Real.log (s / (2 * a)) := by
  rfl

/-- Integrability of `s' ↦ |s - s'|⁻¹` on `farDomain L a s` for `0 < a` and `s ∈ [0, L]`. -/
theorem integrableOn_inv_abs_sub_farDomain {L a s : ℝ} (ha : 0 < a) (hs : s ∈ Icc 0 L) :
    IntegrableOn (fun s' ↦ |s - s'|⁻¹) (farDomain L a s) := by
  simpa using integrableOn_inv_abs_sub_pow_farDomain ha hs 1

private lemma intervalIntegral_inv_sub_left {a s : ℝ} (ha : 0 < a) (hs : 2 * a ≤ s) :
    (∫ s' in (0 : ℝ)..(s - 2 * a), |s - s'|⁻¹) = Real.log (s / (2 * a)) := by
  have hle : (0 : ℝ) ≤ s - 2 * a := by linarith
  have hpos : ∀ x ∈ uIcc (0 : ℝ) (s - 2 * a), 0 < s - x := fun x hx ↦ by
    rw [uIcc_of_le hle] at hx; linarith [hx.2]
  have hcongr : EqOn (fun x ↦ |s - x|⁻¹) (fun x ↦ (s - x)⁻¹) (uIcc 0 (s - 2 * a)) :=
    fun x hx ↦ by dsimp only; rw [abs_of_pos (hpos x hx)]
  rw [intervalIntegral.integral_congr hcongr]
  have hd : ∀ x ∈ uIcc (0 : ℝ) (s - 2 * a),
      HasDerivAt (fun t ↦ -Real.log (s - t)) (s - x)⁻¹ x := fun x hx ↦ by
    have hsub : HasDerivAt (fun t ↦ s - t) (-1) x := (hasDerivAt_id' x).const_sub s
    have hlog := (hsub.log (hpos x hx).ne').neg
    convert hlog using 1; field_simp
  have hint : IntervalIntegrable (fun x ↦ (s - x)⁻¹) volume 0 (s - 2 * a) :=
    ContinuousOn.intervalIntegrable
      ((continuous_const.sub continuous_id).continuousOn.inv₀ fun x hx ↦ (hpos x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_zero, sub_sub_cancel,
    neg_sub_neg, Real.log_div (by linarith) (by linarith)]

private lemma intervalIntegral_inv_sub_right {L a s : ℝ} (ha : 0 < a) (hs : s ≤ L - 2 * a) :
    (∫ s' in (s + 2 * a)..L, |s - s'|⁻¹) = Real.log ((L - s) / (2 * a)) := by
  have hle : s + 2 * a ≤ L := by linarith
  have hpos : ∀ x ∈ uIcc (s + 2 * a) L, 0 < x - s := fun x hx ↦ by
    rw [uIcc_of_le hle] at hx; linarith [hx.1]
  have hcongr : EqOn (fun x ↦ |s - x|⁻¹) (fun x ↦ (x - s)⁻¹) (uIcc (s + 2 * a) L) :=
    fun x hx ↦ by dsimp only; rw [abs_sub_comm, abs_of_pos (hpos x hx)]
  rw [intervalIntegral.integral_congr hcongr]
  have hd : ∀ x ∈ uIcc (s + 2 * a) L,
      HasDerivAt (fun t ↦ Real.log (t - s)) (x - s)⁻¹ x := fun x hx ↦ by
    have hsub : HasDerivAt (fun t ↦ t - s) 1 x := (hasDerivAt_id' x).sub_const s
    simpa [one_div] using hsub.log (hpos x hx).ne'
  have hint : IntervalIntegrable (fun x ↦ (x - s)⁻¹) volume (s + 2 * a) L :=
    ContinuousOn.intervalIntegrable
      ((continuous_id.sub continuous_const).continuousOn.inv₀ fun x hx ↦ (hpos x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, add_sub_cancel_left,
    Real.log_div (by linarith) (by linarith)]

/-- Exact evaluation of the Stokeslet leading-singularity integral over `farDomain L a s`
(Sec. A.1.1, lines 956--960): $\int_{D(s)} |s - s'|^{-1} \, ds' = a_S(s)$. -/
theorem setIntegral_inv_abs_sub_farDomain {L a s : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hs : s ∈ Icc 0 L) :
    (∫ s' in farDomain L a s, |s - s'|⁻¹) = stokesletInnerCoeff L a s := by
  rw [setIntegral_farDomain_split ha hL (integrableOn_inv_abs_sub_farDomain ha hs),
    stokesletInnerCoeff_def]
  split_ifs with h1 h2
  · rw [intervalIntegral_inv_sub_left ha h1.1.le, intervalIntegral_inv_sub_right ha h1.2.le,
      ← Real.log_mul (div_pos (by linarith [h1.1]) (by positivity)).ne'
        (div_pos (by linarith [h1.2]) (by positivity)).ne']
    congr 1; field_simp; ring
  · exact intervalIntegral_inv_sub_right ha (by linarith)
  · exact intervalIntegral_inv_sub_left ha (by linarith)

/-- Explicit interval-integral form of `setIntegral_inv_abs_sub_farDomain`. -/
theorem intervalIntegral_inv_abs_sub_farDomain {L a s : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hs : s ∈ Icc 0 L) :
    (if 2 * a < s ∧ s < L - 2 * a then
        (∫ s' in (0 : ℝ)..(s - 2 * a), |s - s'|⁻¹) + ∫ s' in (s + 2 * a)..L, |s - s'|⁻¹
      else if s ≤ 2 * a then
        ∫ s' in (s + 2 * a)..L, |s - s'|⁻¹
      else
        ∫ s' in (0 : ℝ)..(s - 2 * a), |s - s'|⁻¹) = stokesletInnerCoeff L a s := by
  rw [← setIntegral_farDomain_split ha hL (integrableOn_inv_abs_sub_farDomain ha hs)]
  exact setIntegral_inv_abs_sub_farDomain ha hL hs

/-- Analytical inner Stokeslet velocity $\mathbf{U}^{(\mathrm{inner, S})}(s)$ from Eq.
(`eq:UinnerSt`, lines 951--952; the source writes $a_L(s)$ for $a_S(s)$). -/
def stokesletInnerVelocity (μ L a : ℝ) (X f : ℝ → Vec3) (s : ℝ) : Fin 3 → ℝ :=
  (stokesletInnerCoeff L a s / (8 * Real.pi * μ * ‖deriv X s‖)) •
    (((1 : Matrix (Fin 3) (Fin 3) ℝ) + unitDirOuter (deriv X s)) *ᵥ (f s).ofLp)

/-- Definitional unfolding of `stokesletInnerVelocity`. -/
theorem stokesletInnerVelocity_def (μ L a : ℝ) (X f : ℝ → Vec3) (s : ℝ) :
    stokesletInnerVelocity μ L a X f s =
      (stokesletInnerCoeff L a s / (8 * Real.pi * μ * ‖deriv X s‖)) •
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) + unitDirOuter (deriv X s)) *ᵥ (f s).ofLp) := by
  rfl

/-- Singularity-subtracted Stokeslet integrand from Eq. (`eq:StNSint`, line 965). -/
def stokesletSubtractedIntegrand (μ : ℝ) (X f : ℝ → Vec3) (s s' : ℝ) : Fin 3 → ℝ :=
  stokesletTensor μ (X s) (X s') *ᵥ (f s').ofLp -
    (1 / (8 * Real.pi * μ * ‖deriv X s‖ * |s - s'|)) •
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) + unitDirOuter (deriv X s)) *ᵥ (f s).ofLp)

/-- Definitional unfolding of `stokesletSubtractedIntegrand`. -/
theorem stokesletSubtractedIntegrand_def (μ : ℝ) (X f : ℝ → Vec3) (s s' : ℝ) :
    stokesletSubtractedIntegrand μ X f s s' =
      stokesletTensor μ (X s) (X s') *ᵥ (f s').ofLp -
        (1 / (8 * Real.pi * μ * ‖deriv X s‖ * |s - s'|)) •
          (((1 : Matrix (Fin 3) (Fin 3) ℝ) + unitDirOuter (deriv X s)) *ᵥ (f s).ofLp) := by
  rfl

/-- Exact Stokeslet singularity subtraction identity $\mathbf{U}^{(S)}(s) =
\mathbf{U}^{(\mathrm{inner, S})}(s) + \mathbf{U}^{(\mathrm{int, S})}(s)$ (Eq. `eq:Stsubtr`,
lines 945--948). -/
theorem stokeslet_singularity_subtraction {μ L a s : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hs : s ∈ Icc 0 L) {X f : ℝ → Vec3}
    (hS : IntegrableOn (fun s' ↦ stokesletTensor μ (X s) (X s') *ᵥ (f s').ofLp)
      (farDomain L a s)) :
    (∫ s' in farDomain L a s, stokesletTensor μ (X s) (X s') *ᵥ (f s').ofLp) =
      stokesletInnerVelocity μ L a X f s +
        ∫ s' in farDomain L a s, stokesletSubtractedIntegrand μ X f s s' := by
  let w : Fin 3 → ℝ := (1 / (8 * Real.pi * μ * ‖deriv X s‖)) •
    (((1 : Matrix (Fin 3) (Fin 3) ℝ) + unitDirOuter (deriv X s)) *ᵥ (f s).ofLp)
  have hlead_eq : ∀ s' : ℝ, (1 / (8 * Real.pi * μ * ‖deriv X s‖ * |s - s'|)) •
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) + unitDirOuter (deriv X s)) *ᵥ (f s).ofLp) =
      |s - s'|⁻¹ • w := fun s' ↦ by
    ext i; simp only [w, Pi.smul_apply, smul_eq_mul, one_div, mul_inv]; ring
  have hlead_int : IntegrableOn (fun s' ↦ |s - s'|⁻¹ • w) (farDomain L a s) :=
    (integrableOn_inv_abs_sub_farDomain ha hs).smul_const w
  have hlead_val : (∫ s' in farDomain L a s, |s - s'|⁻¹ • w) =
      stokesletInnerVelocity μ L a X f s := by
    rw [integral_smul_const, setIntegral_inv_abs_sub_farDomain ha hL hs]
    ext i; simp only [w, stokesletInnerVelocity_def, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  simp_rw [stokesletSubtractedIntegrand_def, hlead_eq]
  rw [integral_sub hS hlead_int, hlead_val, add_sub_cancel]

/-! ### 2. Smooth Stokeslet Remainder and Removable-Singularity Limit -/

/-- Smooth Stokeslet remainder $\mathbf{g}_{\mathrm{stok}}(s, s')$ from Eq. (`eq:FPre`,
line 973). -/
def stokesletSmoothIntegrand (μ : ℝ) (X f : ℝ → Vec3) (s s' : ℝ) : Fin 3 → ℝ :=
  (s' - s)⁻¹ •
    (|s' - s| • (stokesletTensor μ (X s) (X s') *ᵥ (f s').ofLp) -
      (1 / (8 * Real.pi * μ * ‖deriv X s‖)) •
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) + unitDirOuter (deriv X s)) *ᵥ (f s).ofLp))

/-- Definitional unfolding of `stokesletSmoothIntegrand`. -/
theorem stokesletSmoothIntegrand_def (μ : ℝ) (X f : ℝ → Vec3) (s s' : ℝ) :
    stokesletSmoothIntegrand μ X f s s' =
      (s' - s)⁻¹ •
        (|s' - s| • (stokesletTensor μ (X s) (X s') *ᵥ (f s').ofLp) -
          (1 / (8 * Real.pi * μ * ‖deriv X s‖)) •
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) + unitDirOuter (deriv X s)) *ᵥ (f s).ofLp)) := by
  rfl

/-- Exact sign-factored form of the subtracted Stokeslet integrand (Eq. `eq:FPre`, line 970). -/
theorem stokesletSubtractedIntegrand_eq_sign_smul (μ : ℝ) (X f : ℝ → Vec3) {s s' : ℝ}
    (h : s' ≠ s) :
    stokesletSubtractedIntegrand μ X f s s' =
      ((s' - s) / |s' - s|) • stokesletSmoothIntegrand μ X f s s' := by
  have hne : s' - s ≠ 0 := sub_ne_zero.mpr h
  have habs : |s' - s| ≠ 0 := abs_ne_zero.mpr hne
  rw [stokesletSubtractedIntegrand_def, stokesletSmoothIntegrand_def, smul_smul,
    show (s' - s) / |s' - s| * (s' - s)⁻¹ = |s' - s|⁻¹ by field_simp,
    smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ habs, one_smul]
  congr 2; rw [abs_sub_comm s s']; field_simp

/-- Exact finite limit formula for $\lim_{s' \to s} \mathbf{g}_{\mathrm{stok}}(s, s')$ from
Eq. (`eq:gttlimit`, lines 978--979). -/
def stokesletLimitFormula (μ : ℝ) (X f : ℝ → Vec3) (s : ℝ) : Fin 3 → ℝ :=
  let τ := deriv X s
  let κ := iteratedDeriv 2 X s
  let v := ‖τ‖
  let u := unitDirOuter τ
  let f0 := (f s).ofLp
  let f1 := (deriv f s).ofLp
  let M1 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.vecMulVec τ.ofLp κ.ofLp + Matrix.vecMulVec κ.ofLp τ.ofLp -
      ⟪τ, κ⟫_ℝ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 : ℝ) • u)
  (1 / (8 * Real.pi * μ)) •
    ((1 / (2 * v ^ 3)) • (M1 *ᵥ f0) +
      (1 / v) • (((1 : Matrix (Fin 3) (Fin 3) ℝ) + u) *ᵥ f1))

/-- Definitional unfolding of `stokesletLimitFormula`. -/
theorem stokesletLimitFormula_def (μ : ℝ) (X f : ℝ → Vec3) (s : ℝ) :
    stokesletLimitFormula μ X f s =
      let τ := deriv X s
      let κ := iteratedDeriv 2 X s
      let v := ‖τ‖
      let u := unitDirOuter τ
      let f0 := (f s).ofLp
      let f1 := (deriv f s).ofLp
      let M1 : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.vecMulVec τ.ofLp κ.ofLp + Matrix.vecMulVec κ.ofLp τ.ofLp -
          ⟪τ, κ⟫_ℝ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 : ℝ) • u)
      (1 / (8 * Real.pi * μ)) •
        ((1 / (2 * v ^ 3)) • (M1 *ᵥ f0) +
          (1 / v) • (((1 : Matrix (Fin 3) (Fin 3) ℝ) + u) *ᵥ f1)) := by
  rfl

/-- Exact removable-singularity limit $\lim_{s' \to s} \mathbf{g}_{\mathrm{stok}}(s, s')$
(Eq. `eq:gttlimit`, lines 978--979) for regular $C^2$ `X` and differentiable `f`. -/
theorem tendsto_stokesletSmoothIntegrand (μ : ℝ) {X f : ℝ → Vec3} {s : ℝ}
    (hX : ContDiffAt ℝ 2 X s) (hτ : deriv X s ≠ 0) (hf : DifferentiableAt ℝ f s) :
    Tendsto (fun s' ↦ stokesletSmoothIntegrand μ X f s s') (𝓝[≠] s)
      (𝓝 (stokesletLimitFormula μ X f s)) := by
  have hbase := (radialKernel_tendsto_of_contDiff hX hτ hf 1 1).const_smul (1 / (8 * Real.pi * μ))
  have hsub : Tendsto (fun s' : ℝ ↦ s' - s) (𝓝[≠] s) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun s' : ℝ ↦ s' - s) := continuous_id.sub continuous_const
      simpa [sub_self] using (hc.tendsto s).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s' hs'; exact sub_ne_zero.mpr hs'
  have hqne0 : ∀ᶠ h in 𝓝 (0 : ℝ), dividedDiff X s h ≠ 0 :=
    (hasDerivAt_dividedDiff hX).continuousAt.eventually_ne (by simpa using hτ)
  have hcomp := hbase.comp hsub
  simp only [Nat.cast_one] at hcomp
  have hlim : (1 / (8 * Real.pi * μ)) •
      ((1 / (2 * ‖deriv X s‖ ^ (1 + 2))) •
          (((1 : ℝ) • (Matrix.vecMulVec (deriv X s).ofLp (iteratedDeriv 2 X s).ofLp +
            Matrix.vecMulVec (iteratedDeriv 2 X s).ofLp (deriv X s).ofLp) -
            ⟪deriv X s, iteratedDeriv 2 X s⟫_ℝ •
              ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
                ((1 : ℝ) * (1 + 2 : ℝ)) • unitDirOuter (deriv X s))) *ᵥ (f s).ofLp) +
        (1 / ‖deriv X s‖ ^ 1) •
          (((1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 : ℝ) • unitDirOuter (deriv X s)) *ᵥ
            (deriv f s).ofLp)) = stokesletLimitFormula μ X f s := by
    rw [stokesletLimitFormula_def]; norm_num
  rw [hlim] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [hsub (hqne0.filter_mono nhdsWithin_le_nhds), self_mem_nhdsWithin] with s' hqne hs'
  dsimp only [Function.comp_apply]
  have hne : s' - s ≠ 0 := sub_ne_zero.mpr hs'
  have hXsub : X s - X s' = (-(s' - s)) • dividedDiff X s (s' - s) := by
    rw [dividedDiff_of_ne X s hne, smul_smul, neg_mul, mul_inv_cancel₀ hne, neg_one_smul,
      add_sub_cancel, neg_sub]
  have hn_eq : ‖X s - X s'‖ = |s' - s| * ‖dividedDiff X s (s' - s)‖ := by
    rw [hXsub, norm_smul, Real.norm_eq_abs, abs_neg]
  have hu_eq : unitDirOuter (X s - X s') = unitDirOuter (dividedDiff X s (s' - s)) := by
    rw [hXsub]; exact unitDirOuter_smul (neg_ne_zero.mpr hne) _
  have hqn0 : ‖dividedDiff X s (s' - s)‖ ≠ 0 := norm_ne_zero_iff.mpr hqne
  have hτn0 : ‖deriv X s‖ ≠ 0 := norm_ne_zero_iff.mpr hτ
  have habs : |s' - s| ≠ 0 := abs_ne_zero.mpr hne
  have hdot : ∀ w z : Vec3, w.ofLp ⬝ᵥ z.ofLp = ⟪w, z⟫_ℝ := fun w z ↦ by
    rw [PiLp.inner_apply]; dsimp only [dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [stokesletSmoothIntegrand_def, stokesletTensor_def, hn_eq, hu_eq, dividedDiff_zero]
  simp only [add_zero, add_sub_cancel, smul_mulVec, add_mulVec, one_mulVec, unitDirOuter_mulVec,
    hqn0, hτn0, ↓reduceIte, hdot, pow_one, one_smul]
  ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  field_simp [habs, hqn0, hτn0]; ring

/-! ### 3. Arclength Rescaling, Shifted/Scaled Chebyshev Quadrature, and Stokeslet Weights -/

/-- Rescaled arclength coordinate $\eta(s) = -1 + 2s / L$ mapping $[0, L]$ onto $[-1, 1]$
(Appendix A.1.1, line 975). -/
def rescaledCoord (L s : ℝ) : ℝ := -1 + 2 * s / L
/-- Definitional unfolding of `rescaledCoord`. -/
theorem rescaledCoord_def (L s : ℝ) : rescaledCoord L s = -1 + 2 * s / L := by rfl

/-- Inverse arclength rescaling $s(\eta) = L (\eta + 1) / 2$ mapping $[-1, 1]$ onto $[0, L]$. -/
def arclengthFromRescaled (L η : ℝ) : ℝ := L * (η + 1) / 2
/-- Definitional unfolding of `arclengthFromRescaled`. -/
theorem arclengthFromRescaled_def (L η : ℝ) :
    arclengthFromRescaled L η = L * (η + 1) / 2 := by rfl

/-- Right-inverse identity `rescaledCoord L (arclengthFromRescaled L η) = η` for `L ≠ 0`. -/
@[simp] theorem rescaledCoord_arclengthFromRescaled {L : ℝ} (hL : L ≠ 0) (η : ℝ) :
    rescaledCoord L (arclengthFromRescaled L η) = η := by
  rw [rescaledCoord_def, arclengthFromRescaled_def]; field_simp; ring

/-- Left-inverse identity `arclengthFromRescaled L (rescaledCoord L s) = s` for `L ≠ 0`. -/
@[simp] theorem arclengthFromRescaled_rescaledCoord {L : ℝ} (hL : L ≠ 0) (s : ℝ) :
    arclengthFromRescaled L (rescaledCoord L s) = s := by
  rw [arclengthFromRescaled_def, rescaledCoord_def]; field_simp; ring

/-- Rescaled far-field integration domain $D'(\eta) \subset (-1, 1)$. -/
def rescaledFarDomain (L a η : ℝ) : Set ℝ :=
  rescaledCoord L '' farDomain L a (arclengthFromRescaled L η)
/-- Definitional unfolding of `rescaledFarDomain`. -/
theorem rescaledFarDomain_def (L a η : ℝ) :
    rescaledFarDomain L a η =
      rescaledCoord L '' farDomain L a (arclengthFromRescaled L η) := by rfl

/-- Explicit two-interval representation $D'(\eta) = (-1, \eta - 4a/L) \cup (\eta + 4a/L, 1)$
for `0 < L`. -/
theorem rescaledFarDomain_eq_union {L : ℝ} (hL : 0 < L) (a η : ℝ) :
    rescaledFarDomain L a η = Ioo (-1) (η - 4 * a / L) ∪ Ioo (η + 4 * a / L) 1 := by
  rw [rescaledFarDomain_def, farDomain_eq_union]
  ext y
  simp only [mem_image, mem_union, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩, rfl⟩
    · left
      rw [rescaledCoord_def]; rw [arclengthFromRescaled_def] at hx1
      refine ⟨?_, ?_⟩
      · have hpos : 0 < 2 * x / L := by positivity
        linarith
      · have : 2 * x / L < 2 * (L * (η + 1) / 2 - 2 * a) / L :=
          div_lt_div_of_pos_right (by linarith) hL
        have heq : -1 + 2 * (L * (η + 1) / 2 - 2 * a) / L = η - 4 * a / L := by field_simp; ring
        linarith
    · right
      rw [rescaledCoord_def]; rw [arclengthFromRescaled_def] at hx0
      refine ⟨?_, ?_⟩
      · have : 2 * (L * (η + 1) / 2 + 2 * a) / L < 2 * x / L :=
          div_lt_div_of_pos_right (by linarith) hL
        have heq : -1 + 2 * (L * (η + 1) / 2 + 2 * a) / L = η + 4 * a / L := by field_simp; ring
        linarith
      · have : 2 * x / L < 2 * L / L := div_lt_div_of_pos_right (by linarith) hL
        have heq : 2 * L / L = 2 := by field_simp
        linarith
  · rintro (⟨hy0, hy1⟩ | ⟨hy0, hy1⟩)
    · refine ⟨arclengthFromRescaled L y, Or.inl ⟨?_, ?_⟩,
        rescaledCoord_arclengthFromRescaled hL.ne' y⟩
      · rw [arclengthFromRescaled_def]; nlinarith
      · rw [arclengthFromRescaled_def, arclengthFromRescaled_def]
        have hmul : L * y < L * (η - 4 * a / L) := mul_lt_mul_of_pos_left hy1 hL
        have heq : L * (η - 4 * a / L) = L * η - 4 * a := by field_simp
        linarith
    · refine ⟨arclengthFromRescaled L y, Or.inr ⟨?_, ?_⟩,
        rescaledCoord_arclengthFromRescaled hL.ne' y⟩
      · rw [arclengthFromRescaled_def, arclengthFromRescaled_def]
        have hmul : L * (η + 4 * a / L) < L * y := mul_lt_mul_of_pos_left hy0 hL
        have heq : L * (η + 4 * a / L) = L * η + 4 * a := by field_simp
        linarith
      · rw [arclengthFromRescaled_def]; nlinarith

/-- `rescaledFarDomain L a η` is measurable for `0 < L`. -/
theorem measurableSet_rescaledFarDomain {L : ℝ} (hL : 0 < L) (a η : ℝ) :
    MeasurableSet (rescaledFarDomain L a η) := by
  rw [rescaledFarDomain_eq_union hL]; exact measurableSet_Ioo.union measurableSet_Ioo

/-- For `0 < L`, `0 ≤ a`, and `η ∈ [-1, 1]`, `rescaledFarDomain L a η ⊆ (-1, 1)`. -/
theorem rescaledFarDomain_subset_Ioo {L a η : ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (hη : η ∈ Icc (-1) 1) : rescaledFarDomain L a η ⊆ Ioo (-1) 1 := by
  rw [rescaledFarDomain_eq_union hL]
  have h4a : 0 ≤ 4 * a / L := by positivity
  rintro y (⟨hy0, hy1⟩ | ⟨hy0, hy1⟩)
  · exact ⟨hy0, by linarith [hη.2]⟩
  · exact ⟨by linarith [hη.1], hy1⟩

/-- Affine change-of-variables identity between `farDomain L a s` and `rescaledFarDomain L a η`. -/
theorem setIntegral_farDomain_change_of_vars {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {L : ℝ} (hL : 0 < L) (a s : ℝ) (F : ℝ → α) :
    (∫ s' in farDomain L a s, F s') =
      (L / 2) • ∫ η' in rescaledFarDomain L a (rescaledCoord L s),
        F (arclengthFromRescaled L η') := by
  have himg : arclengthFromRescaled L '' rescaledFarDomain L a (rescaledCoord L s) =
      farDomain L a s := by
    rw [rescaledFarDomain_def, arclengthFromRescaled_rescaledCoord hL.ne', ← image_comp]
    have hid : arclengthFromRescaled L ∘ rescaledCoord L = id :=
      funext (arclengthFromRescaled_rescaledCoord hL.ne')
    rw [hid, image_id]
  have hd : ∀ η' ∈ rescaledFarDomain L a (rescaledCoord L s),
      HasDerivWithinAt (arclengthFromRescaled L) (L / 2)
        (rescaledFarDomain L a (rescaledCoord L s)) η' := fun η' _ ↦ by
    have hfun : arclengthFromRescaled L = fun x ↦ L * (x + 1) / 2 :=
      funext (arclengthFromRescaled_def L)
    have h1 : HasDerivAt (arclengthFromRescaled L) (L / 2) η' := by
      rw [hfun]
      have h := (((hasDerivAt_id' η').add_const (1 : ℝ)).const_mul L).div_const 2
      simpa [mul_one] using h
    exact h1.hasDerivWithinAt
  have hinj : InjOn (arclengthFromRescaled L) (rescaledFarDomain L a (rescaledCoord L s)) :=
    fun x _ y _ hxy ↦ by
      have := congrArg (rescaledCoord L) hxy
      simpa [rescaledCoord_arclengthFromRescaled hL.ne'] using this
  rw [← himg,
    integral_image_eq_integral_abs_deriv_smul (measurableSet_rescaledFarDomain hL a _) hd hinj F,
    abs_of_pos (by positivity : (0 : ℝ) < L / 2), integral_smul]

/-- Exact arclength-to-`[-1, 1]` change of variables for the sign-weighted Stokeslet remainder
integral (Eq. `eq:FPre`, line 971), producing the Jacobian factor `L / 2`. -/
theorem stokeslet_rescaled_change_of_vars {L : ℝ} (hL : 0 < L) (a s : ℝ) (G : ℝ → Fin 3 → ℝ) :
    (∫ s' in farDomain L a s, ((s' - s) / |s' - s|) • G s') =
      (L / 2) • ∫ η' in rescaledFarDomain L a (rescaledCoord L s),
        ((η' - rescaledCoord L s) / |η' - rescaledCoord L s|) •
          G (arclengthFromRescaled L η') := by
  rw [setIntegral_farDomain_change_of_vars hL a s]
  congr 1
  refine setIntegral_congr_fun (measurableSet_rescaledFarDomain hL a _) fun η' _ ↦ ?_
  have hsub : arclengthFromRescaled L η' - s = (L / 2) * (η' - rescaledCoord L s) := by
    rw [arclengthFromRescaled_def, rescaledCoord_def]; field_simp [hL.ne']; ring
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L / 2),
    mul_div_mul_left _ _ (by positivity : L / 2 ≠ 0)]

/-- Shifted and scaled Type-1 Chebyshev node on `[u, v]` of order `n + 1`:
$x_j^{[u, v]} = \frac{u + v}{2} - \frac{v - u}{2} \cos\!\left(\frac{(2j + 1)\pi}{2(n + 1)}\right)$.
-/
def shiftedChebyshevNode (u v : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (u + v) / 2 - ((v - u) / 2) *
    Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * ((n : ℝ) + 1)))

/-- Definitional unfolding of `shiftedChebyshevNode`. -/
theorem shiftedChebyshevNode_def (u v : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    shiftedChebyshevNode u v n j =
      (u + v) / 2 - ((v - u) / 2) *
        Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * ((n : ℝ) + 1))) := by
  rfl

private lemma shiftedChebyshevAngle_mem_Ioo (n : ℕ) (j : Fin (n + 1)) :
    (((2 * (j : ℝ) + 1) * Real.pi) / (2 * ((n : ℝ) + 1))) ∈ Ioo 0 Real.pi := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj_lt : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast j.isLt
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by linarith
  exact ⟨div_pos (mul_pos (by linarith) Real.pi_pos) hden,
    (div_lt_iff₀ hden).mpr (by nlinarith [Real.pi_pos])⟩

/-- Every shifted Type-1 Chebyshev node on `[u, v]` lies strictly in `(u, v)` when `u < v`. -/
theorem shiftedChebyshevNode_mem_Ioo {u v : ℝ} (huv : u < v) (n : ℕ) (j : Fin (n + 1)) :
    shiftedChebyshevNode u v n j ∈ Ioo u v := by
  obtain ⟨h0, hpi⟩ := shiftedChebyshevAngle_mem_Ioo n j
  have hlt : Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * ((n : ℝ) + 1))) < 1 :=
    (Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨h0.le, hpi.le⟩ h0).trans_eq
      Real.cos_zero
  have hgt : -1 < Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * ((n : ℝ) + 1))) :=
    Real.cos_pi.symm.trans_lt
      (Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ (right_mem_Icc.mpr Real.pi_pos.le) hpi)
  rw [shiftedChebyshevNode_def, mem_Ioo]
  constructor <;> nlinarith

/-- The shifted Type-1 Chebyshev nodes on `[u, v]` are strictly increasing for `u < v`. -/
theorem strictMono_shiftedChebyshevNode {u v : ℝ} (huv : u < v) (n : ℕ) :
    StrictMono (shiftedChebyshevNode u v n) := by
  intro j₁ j₂ hj
  obtain ⟨h10, h1pi⟩ := shiftedChebyshevAngle_mem_Ioo n j₁
  obtain ⟨h20, h2pi⟩ := shiftedChebyshevAngle_mem_Ioo n j₂
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hj_real : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.mpr hj
  have hang : (((2 * (j₁ : ℝ) + 1) * Real.pi) / (2 * ((n : ℝ) + 1))) <
      (((2 * (j₂ : ℝ) + 1) * Real.pi) / (2 * ((n : ℝ) + 1))) :=
    div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hden
  have hcos := Real.strictAntiOn_cos ⟨h10.le, h1pi.le⟩ ⟨h20.le, h2pi.le⟩ hang
  rw [shiftedChebyshevNode_def, shiftedChebyshevNode_def]
  nlinarith

/-- The shifted Type-1 Chebyshev nodes on `[u, v]` are pairwise distinct for `u < v`. -/
theorem injective_shiftedChebyshevNode {u v : ℝ} (huv : u < v) (n : ℕ) :
    Function.Injective (shiftedChebyshevNode u v n) :=
  (strictMono_shiftedChebyshevNode huv n).injective

/-- Shifted and scaled Chebyshev interpolatory quadrature weight on `[u, v]`:
$w_j^{[u, v], n} = \int_u^v \ell_j^{[u, v]}(x)\,dx$. -/
def shiftedChebyshevWeight (u v : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  ∫ x in u..v, (Lagrange.basis Finset.univ (shiftedChebyshevNode u v n) j).eval x

/-- Definitional unfolding of `shiftedChebyshevWeight`. -/
theorem shiftedChebyshevWeight_def (u v : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    shiftedChebyshevWeight u v n j =
      ∫ x in u..v, (Lagrange.basis Finset.univ (shiftedChebyshevNode u v n) j).eval x := by
  rfl

/-- **Exact polynomial quadrature on shifted/scaled Chebyshev nodes**: for any `u ≤ v`, `n : ℕ`,
and any polynomial `P : ℝ[X]` with `P.natDegree ≤ n`, the `(n + 1)`-point shifted Chebyshev
quadrature rule on `[u, v]` integrates `P` exactly. -/
theorem shiftedChebyshevQuadrature_eq_integral {u v : ℝ} (huv : u ≤ v) (n : ℕ)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ n) :
    (∑ j : Fin (n + 1), shiftedChebyshevWeight u v n j * P.eval (shiftedChebyshevNode u v n j)) =
      ∫ x in u..v, P.eval x := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp [shiftedChebyshevWeight_def]
  · have hinj := injective_shiftedChebyshevNode hlt n
    have hcard : ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) = (n + 1 : ℕ) := by
      simp
    have hdeg : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [hcard]
      exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
    have hinterp : P = Lagrange.interpolate Finset.univ (shiftedChebyshevNode u v n)
        (fun j ↦ P.eval (shiftedChebyshevNode u v n j)) :=
      Lagrange.eq_interpolate hinj.injOn hdeg
    have hsum_poly : P = ∑ j : Fin (n + 1),
        C (P.eval (shiftedChebyshevNode u v n j)) *
          Lagrange.basis Finset.univ (shiftedChebyshevNode u v n) j := by
      rw [← Lagrange.interpolate_apply Finset.univ (shiftedChebyshevNode u v n)]; exact hinterp
    have heval : (fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦
        ∑ j : Fin (n + 1), P.eval (shiftedChebyshevNode u v n j) *
          (Lagrange.basis Finset.univ (shiftedChebyshevNode u v n) j).eval x := by
      ext x; conv_lhs => rw [hsum_poly]
      simp only [eval_finsetSum, eval_mul, eval_C]
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
        IntegrableOn (fun x : ℝ ↦ P.eval (shiftedChebyshevNode u v n j) *
          (Lagrange.basis Finset.univ (shiftedChebyshevNode u v n) j).eval x) (Ioc u v) :=
      fun j _ ↦ (Continuous.mul continuous_const
        (Lagrange.basis Finset.univ (shiftedChebyshevNode u v n) j).continuous).continuousOn
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [heval, intervalIntegral.integral_of_le huv, integral_finsetSum Finset.univ hint]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_of_le huv, intervalIntegral.integral_const_mul,
      shiftedChebyshevWeight_def, mul_comm]

private lemma setIntegral_stokesletKernel_interior {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hηl : -1 + 4 * a / L ≤ η) (hηu : η ≤ 1 - 4 * a / L) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ η' in rescaledFarDomain L a η, f η' * ((η' - η) / |η' - η|)) =
      -(∫ η' in (-1 : ℝ)..(η - 4 * a / L), f η') + ∫ η' in (η + 4 * a / L)..(1 : ℝ), f η' := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  rw [rescaledFarDomain_eq_union hLpos]
  have hdisj : Disjoint (Ioo (-1) (η - 4 * a / L)) (Ioo (η + 4 * a / L) 1) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hleft_eq : EqOn (fun η' ↦ f η' * ((η' - η) / |η' - η|)) (fun η' ↦ -(f η'))
      (Ioo (-1) (η - 4 * a / L)) := fun η' hη' ↦ by
    dsimp only; have hneg : η' - η < 0 := by linarith [hη'.2]
    rw [abs_of_neg hneg, div_neg_self hneg.ne, mul_neg_one]
  have hright_eq : EqOn (fun η' ↦ f η' * ((η' - η) / |η' - η|)) f
      (Ioo (η + 4 * a / L) 1) := fun η' hη' ↦ by
    dsimp only; have hpos : 0 < η' - η := by linarith [hη'.1]
    rw [abs_of_pos hpos, div_self hpos.ne', mul_one]
  have hint_left : IntegrableOn (fun η' ↦ f η' * ((η' - η) / |η' - η|))
      (Ioo (-1) (η - 4 * a / L)) :=
    (hf.neg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      hleft_eq.symm measurableSet_Ioo
  have hint_right : IntegrableOn (fun η' ↦ f η' * ((η' - η) / |η' - η|))
      (Ioo (η + 4 * a / L) 1) :=
    (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      hright_eq.symm measurableSet_Ioo
  rw [setIntegral_union hdisj measurableSet_Ioo hint_left hint_right,
    setIntegral_congr_fun measurableSet_Ioo hleft_eq,
    setIntegral_congr_fun measurableSet_Ioo hright_eq,
    setIntegral_Ioo_eq_intervalIntegral (by linarith : (-1 : ℝ) ≤ η - 4 * a / L),
    setIntegral_Ioo_eq_intervalIntegral (by linarith : η + 4 * a / L ≤ 1),
    intervalIntegral.integral_neg]

private lemma setIntegral_stokesletKernel_left {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : η ≤ -1 + 4 * a / L) {f : ℝ → ℝ} :
    (∫ η' in rescaledFarDomain L a η, f η' * ((η' - η) / |η' - η|)) =
      ∫ η' in (η + 4 * a / L)..(1 : ℝ), f η' := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  have h4a_lt : 4 * a / L < 1 := (div_lt_one hLpos).mpr hL
  rw [rescaledFarDomain_eq_union hLpos,
    Ioo_eq_empty (by linarith : ¬(-1 : ℝ) < η - 4 * a / L), empty_union]
  have hright_eq : EqOn (fun η' ↦ f η' * ((η' - η) / |η' - η|)) f
      (Ioo (η + 4 * a / L) 1) := fun η' hη' ↦ by
    dsimp only; have hpos : 0 < η' - η := by linarith [hη'.1]
    rw [abs_of_pos hpos, div_self hpos.ne', mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioo hright_eq,
    setIntegral_Ioo_eq_intervalIntegral (by linarith : η + 4 * a / L ≤ 1)]

private lemma setIntegral_stokesletKernel_right {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : 1 - 4 * a / L ≤ η) {f : ℝ → ℝ} :
    (∫ η' in rescaledFarDomain L a η, f η' * ((η' - η) / |η' - η|)) =
      -(∫ η' in (-1 : ℝ)..(η - 4 * a / L), f η') := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  have h4a_lt : 4 * a / L < 1 := (div_lt_one hLpos).mpr hL
  rw [rescaledFarDomain_eq_union hLpos,
    Ioo_eq_empty (by linarith : ¬η + 4 * a / L < 1), union_empty]
  have hleft_eq : EqOn (fun η' ↦ f η' * ((η' - η) / |η' - η|)) (fun η' ↦ -(f η'))
      (Ioo (-1) (η - 4 * a / L)) := fun η' hη' ↦ by
    dsimp only; have hneg : η' - η < 0 := by linarith [hη'.2]
    rw [abs_of_neg hneg, div_neg_self hneg.ne, mul_neg_one]
  rw [setIntegral_congr_fun measurableSet_Ioo hleft_eq,
    setIntegral_Ioo_eq_intervalIntegral (by linarith : (-1 : ℝ) ≤ η - 4 * a / L),
    intervalIntegral.integral_neg]

/-- Precomputed Chebyshev singular quadrature weight $q_k^{(S)}(\eta)$ for the Stokeslet
remainder (Eq. `eq:qRPY`, line 992, using `Polynomial.Chebyshev.T ℝ k`). -/
def stokesletChebyshevWeight (L a : ℝ) (k : ℕ) (η : ℝ) : ℝ :=
  ∫ η' in rescaledFarDomain L a η,
    (Polynomial.Chebyshev.T ℝ k).eval η' * ((η' - η) / |η' - η|)

/-- Definitional unfolding of `stokesletChebyshevWeight`. -/
theorem stokesletChebyshevWeight_def (L a : ℝ) (k : ℕ) (η : ℝ) :
    stokesletChebyshevWeight L a k η =
      ∫ η' in rescaledFarDomain L a η,
        (Polynomial.Chebyshev.T ℝ k).eval η' * ((η' - η) / |η' - η|) := by
  rfl

/-- Repaired interior split formula for `stokesletChebyshevWeight` (`-1 + 4*a/L ≤ η ≤ 1 - 4*a/L`)
with corrected upper integration limit `1` (instead of `L` in `eq:qRPY`, line 992). -/
theorem stokesletChebyshevWeight_interior {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hηl : -1 + 4 * a / L ≤ η) (hηu : η ≤ 1 - 4 * a / L) (k : ℕ) :
    stokesletChebyshevWeight L a k η =
      -(∫ η' in (-1 : ℝ)..(η - 4 * a / L), (Polynomial.Chebyshev.T ℝ k).eval η') +
        ∫ η' in (η + 4 * a / L)..(1 : ℝ), (Polynomial.Chebyshev.T ℝ k).eval η' :=
  setIntegral_stokesletKernel_interior ha hL hηl hηu (Polynomial.Chebyshev.T ℝ k).continuous

/-- Left boundary branch of the Stokeslet Chebyshev weight (`η ≤ -1 + 4*a/L`):
$q_k^{(S)}(\eta) = \int_{\eta + 4a/L}^{1} T_k(\eta')\,d\eta'$. -/
theorem stokesletChebyshevWeight_left {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : η ≤ -1 + 4 * a / L) (k : ℕ) :
    stokesletChebyshevWeight L a k η =
      ∫ η' in (η + 4 * a / L)..(1 : ℝ), (Polynomial.Chebyshev.T ℝ k).eval η' :=
  setIntegral_stokesletKernel_left ha hL hη

/-- Shifted/scaled Chebyshev quadrature evaluation of `stokesletChebyshevWeight` on the left
boundary branch (`η ≤ -1 + 4*a/L`) over `[η + 4*a/L, 1]` for all `k ≤ n`. -/
theorem stokesletChebyshevWeight_left_shiftedChebyshev {L a η : ℝ} (ha : 0 < a)
    (hL : 4 * a < L) (hη : η ≤ -1 + 4 * a / L) {k n : ℕ} (hkn : k ≤ n) :
    stokesletChebyshevWeight L a k η =
      ∑ j : Fin (n + 1),
        shiftedChebyshevWeight (η + 4 * a / L) 1 n j *
          (Polynomial.Chebyshev.T ℝ k).eval (shiftedChebyshevNode (η + 4 * a / L) 1 n j) := by
  have hLpos : 0 < L := by linarith
  have h4a_lt : 4 * a / L < 1 := (div_lt_one hLpos).mpr hL
  rw [stokesletChebyshevWeight_left ha hL hη k]
  refine (shiftedChebyshevQuadrature_eq_integral (by linarith : η + 4 * a / L ≤ 1) n ?_).symm
  rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]; exact hkn

/-- Left endpoint (`η = -1`) evaluation of `stokesletChebyshevWeight` using shifted/scaled
Chebyshev nodes on `[-1 + 4*a/L, 1]`. -/
theorem stokesletChebyshevWeight_neg_one_shiftedChebyshev {L a : ℝ} (ha : 0 < a)
    (hL : 4 * a < L) {k n : ℕ} (hkn : k ≤ n) :
    stokesletChebyshevWeight L a k (-1) =
      ∑ j : Fin (n + 1),
        shiftedChebyshevWeight (-1 + 4 * a / L) 1 n j *
          (Polynomial.Chebyshev.T ℝ k).eval (shiftedChebyshevNode (-1 + 4 * a / L) 1 n j) := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  simpa using stokesletChebyshevWeight_left_shiftedChebyshev ha hL
    (by linarith : (-1 : ℝ) ≤ -1 + 4 * a / L) hkn

/-- Right boundary branch of the Stokeslet Chebyshev weight (`1 - 4*a/L ≤ η`):
$q_k^{(S)}(\eta) = -\int_{-1}^{\eta - 4a/L} T_k(\eta')\,d\eta'$. -/
theorem stokesletChebyshevWeight_right {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : 1 - 4 * a / L ≤ η) (k : ℕ) :
    stokesletChebyshevWeight L a k η =
      -(∫ η' in (-1 : ℝ)..(η - 4 * a / L), (Polynomial.Chebyshev.T ℝ k).eval η') :=
  setIntegral_stokesletKernel_right ha hL hη

/-- Shifted/scaled Chebyshev quadrature evaluation of `stokesletChebyshevWeight` on the right
boundary branch (`1 - 4*a/L ≤ η`) over `[-1, η - 4*a/L]` for all `k ≤ n`. -/
theorem stokesletChebyshevWeight_right_shiftedChebyshev {L a η : ℝ} (ha : 0 < a)
    (hL : 4 * a < L) (hη : 1 - 4 * a / L ≤ η) {k n : ℕ} (hkn : k ≤ n) :
    stokesletChebyshevWeight L a k η =
      -(∑ j : Fin (n + 1),
        shiftedChebyshevWeight (-1) (η - 4 * a / L) n j *
          (Polynomial.Chebyshev.T ℝ k).eval (shiftedChebyshevNode (-1) (η - 4 * a / L) n j)) := by
  have hLpos : 0 < L := by linarith
  have h4a_lt : 4 * a / L < 1 := (div_lt_one hLpos).mpr hL
  rw [stokesletChebyshevWeight_right ha hL hη k]
  congr 1
  refine (shiftedChebyshevQuadrature_eq_integral (by linarith : (-1 : ℝ) ≤ η - 4 * a / L) n ?_).symm
  rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]; exact hkn

/-- Right endpoint (`η = 1`) evaluation of `stokesletChebyshevWeight` using shifted/scaled
Chebyshev nodes on `[-1, 1 - 4*a/L]`. -/
theorem stokesletChebyshevWeight_one_shiftedChebyshev {L a : ℝ} (ha : 0 < a)
    (hL : 4 * a < L) {k n : ℕ} (hkn : k ≤ n) :
    stokesletChebyshevWeight L a k 1 =
      -(∑ j : Fin (n + 1),
        shiftedChebyshevWeight (-1) (1 - 4 * a / L) n j *
          (Polynomial.Chebyshev.T ℝ k).eval (shiftedChebyshevNode (-1) (1 - 4 * a / L) n j)) := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  simpa using stokesletChebyshevWeight_right_shiftedChebyshev ha hL
    (by linarith : 1 - 4 * a / L ≤ (1 : ℝ)) hkn

/-- Unified piecewise evaluation of `stokesletChebyshevWeight L a k η` across all three branches
(interior, left boundary, right boundary) for every `η : ℝ`. -/
theorem stokesletChebyshevWeight_piecewise {L a : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (k : ℕ) (η : ℝ) :
    stokesletChebyshevWeight L a k η =
      if -1 + 4 * a / L < η ∧ η < 1 - 4 * a / L then
        -(∫ η' in (-1 : ℝ)..(η - 4 * a / L), (Polynomial.Chebyshev.T ℝ k).eval η') +
          ∫ η' in (η + 4 * a / L)..(1 : ℝ), (Polynomial.Chebyshev.T ℝ k).eval η'
      else if η ≤ -1 + 4 * a / L then
        ∫ η' in (η + 4 * a / L)..(1 : ℝ), (Polynomial.Chebyshev.T ℝ k).eval η'
      else
        -(∫ η' in (-1 : ℝ)..(η - 4 * a / L), (Polynomial.Chebyshev.T ℝ k).eval η') := by
  split_ifs with h1 h2
  · exact stokesletChebyshevWeight_interior ha hL h1.1.le h1.2.le k
  · exact stokesletChebyshevWeight_left ha hL h2 k
  · have hge : 1 - 4 * a / L ≤ η := by
      by_contra hlt; exact h1 ⟨lt_of_not_ge h2, lt_of_not_ge hlt⟩
    exact stokesletChebyshevWeight_right ha hL hge k

/-- Exact polynomial quadrature for the Stokeslet singular kernel on the left boundary branch
(`η ≤ -1 + 4*a/L`) via shifted/scaled Chebyshev nodes on `[η + 4*a/L, 1]`. -/
theorem stokeslet_polynomial_quadrature_left {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : η ≤ -1 + 4 * a / L) (n : ℕ) {P : Polynomial ℝ} (hP : P.natDegree ≤ n) :
    (∫ η' in rescaledFarDomain L a η, P.eval η' * ((η' - η) / |η' - η|)) =
      ∑ j : Fin (n + 1),
        shiftedChebyshevWeight (η + 4 * a / L) 1 n j *
          P.eval (shiftedChebyshevNode (η + 4 * a / L) 1 n j) := by
  have h4a_lt : 4 * a / L < 1 := (div_lt_one (by linarith)).mpr hL
  rw [setIntegral_stokesletKernel_left ha hL hη]
  exact (shiftedChebyshevQuadrature_eq_integral (by linarith : η + 4 * a / L ≤ 1) n hP).symm

/-- Exact polynomial quadrature for the Stokeslet singular kernel on the right boundary branch
(`1 - 4*a/L ≤ η`) via shifted/scaled Chebyshev nodes on `[-1, η - 4*a/L]`. -/
theorem stokeslet_polynomial_quadrature_right {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : 1 - 4 * a / L ≤ η) (n : ℕ) {P : Polynomial ℝ} (hP : P.natDegree ≤ n) :
    (∫ η' in rescaledFarDomain L a η, P.eval η' * ((η' - η) / |η' - η|)) =
      -(∑ j : Fin (n + 1),
        shiftedChebyshevWeight (-1) (η - 4 * a / L) n j *
          P.eval (shiftedChebyshevNode (-1) (η - 4 * a / L) n j)) := by
  have h4a_lt : 4 * a / L < 1 := (div_lt_one (by linarith)).mpr hL
  rw [setIntegral_stokesletKernel_right ha hL hη]
  congr 1
  exact (shiftedChebyshevQuadrature_eq_integral (by linarith : (-1 : ℝ) ≤ η - 4 * a / L) n hP).symm

/-- Exact polynomial quadrature for the Stokeslet singular kernel on the interior branch
(`-1 + 4*a/L ≤ η ≤ 1 - 4*a/L`) via shifted/scaled Chebyshev nodes on `[-1, η - 4*a/L]` and
`[η + 4*a/L, 1]`. -/
theorem stokeslet_polynomial_quadrature_interior {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hηl : -1 + 4 * a / L ≤ η) (hηu : η ≤ 1 - 4 * a / L) (n : ℕ)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ n) :
    (∫ η' in rescaledFarDomain L a η, P.eval η' * ((η' - η) / |η' - η|)) =
      -(∑ j : Fin (n + 1),
          shiftedChebyshevWeight (-1) (η - 4 * a / L) n j *
            P.eval (shiftedChebyshevNode (-1) (η - 4 * a / L) n j)) +
        ∑ j : Fin (n + 1),
          shiftedChebyshevWeight (η + 4 * a / L) 1 n j *
            P.eval (shiftedChebyshevNode (η + 4 * a / L) 1 n j) := by
  rw [setIntegral_stokesletKernel_interior ha hL hηl hηu P.continuous,
    ← shiftedChebyshevQuadrature_eq_integral (by linarith : (-1 : ℝ) ≤ η - 4 * a / L) n hP,
    ← shiftedChebyshevQuadrature_eq_integral (by linarith : η + 4 * a / L ≤ 1) n hP]

/-- Exact substitution of a truncated Chebyshev expansion $\sum_{k=0}^{N-1} T_k(\eta') \mathbf{c}_k$
into the rescaled Stokeslet singular integral (Eq. `eq:expandmono`, line 989). -/
theorem stokeslet_chebyshev_expansion_integral {L a η : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hη : η ∈ Icc (-1) 1) (N : ℕ) (c : Fin N → Fin 3 → ℝ) :
    (∫ η' in rescaledFarDomain L a η,
        ((η' - η) / |η' - η|) • (∑ k : Fin N, (Polynomial.Chebyshev.T ℝ k.val).eval η' • c k)) =
      ∑ k : Fin N, stokesletChebyshevWeight L a k.val η • c k := by
  have hrew : (fun η' ↦ ((η' - η) / |η' - η|) •
        (∑ k : Fin N, (Polynomial.Chebyshev.T ℝ k.val).eval η' • c k)) =
      fun η' ↦ ∑ k : Fin N,
        ((Polynomial.Chebyshev.T ℝ k.val).eval η' * ((η' - η) / |η' - η|)) • c k := by
    ext η' i; simp only [Finset.smul_sum, smul_smul, mul_comm]
  rw [hrew]
  have hint_term : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn (fun η' ↦
        ((Polynomial.Chebyshev.T ℝ k.val).eval η' * ((η' - η) / |η' - η|)) • c k)
        (rescaledFarDomain L a η) := fun k _ ↦ by
    refine Integrable.smul_const ?_ (c k)
    have hcont : ContinuousOn
        (fun η' ↦ (Polynomial.Chebyshev.T ℝ k.val).eval η' * ((η' - η) / |η' - η|))
        (rescaledFarDomain L a η) := by
      refine (Polynomial.Chebyshev.T ℝ k.val).continuous.continuousOn.mul ?_
      refine ContinuousOn.div (continuous_id.sub continuous_const).continuousOn
        (continuous_id.sub continuous_const).abs.continuousOn fun η' hη' ↦ ?_
      rw [rescaledFarDomain_eq_union hL] at hη'
      have h4a : 0 < 4 * a / L := by positivity
      rcases hη' with ⟨_, hlt⟩ | ⟨hgt, _⟩
      · exact abs_ne_zero.mpr (by linarith)
      · exact abs_ne_zero.mpr (by linarith)
    have hbd : ∀ η' ∈ rescaledFarDomain L a η,
        |(Polynomial.Chebyshev.T ℝ k.val).eval η' * ((η' - η) / |η' - η|)| ≤
          |(Polynomial.Chebyshev.T ℝ k.val).eval η'| := fun η' _ ↦ by
      rw [abs_mul, abs_div, abs_abs]
      by_cases h0 : |η' - η| = 0
      · simp [h0]
      · rw [div_self h0, mul_one]
    have hT_int : IntegrableOn (fun η' ↦ |(Polynomial.Chebyshev.T ℝ k.val).eval η'|)
        (rescaledFarDomain L a η) :=
      ((Polynomial.Chebyshev.T ℝ k.val).continuous.abs.integrableOn_Icc).mono_set
        ((rescaledFarDomain_subset_Ioo hL ha.le hη).trans Ioo_subset_Icc_self)
    exact hT_int.mono' (hcont.aestronglyMeasurable (measurableSet_rescaledFarDomain hL a η))
      ((ae_restrict_iff' (measurableSet_rescaledFarDomain hL a η)).mpr
        (Eventually.of_forall fun η' hη' ↦ by rw [Real.norm_eq_abs]; exact hbd η' hη'))
  rw [integral_finsetSum Finset.univ hint_term]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_const, stokesletChebyshevWeight_def]

/-- Unified piecewise Chebyshev quadrature theorem for the Stokeslet singular integral across all
three branches (interior, left boundary, right boundary) for every `η ∈ [-1, 1]`. -/
theorem stokeslet_chebyshev_quadrature_piecewise {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : η ∈ Icc (-1) 1) (N : ℕ) (c : Fin N → Fin 3 → ℝ) :
    (∫ η' in rescaledFarDomain L a η,
        ((η' - η) / |η' - η|) • (∑ k : Fin N, (Polynomial.Chebyshev.T ℝ k.val).eval η' • c k)) =
      if -1 + 4 * a / L < η ∧ η < 1 - 4 * a / L then
        ∑ k : Fin N,
          (-(∫ η' in (-1 : ℝ)..(η - 4 * a / L), (Polynomial.Chebyshev.T ℝ k.val).eval η') +
            ∫ η' in (η + 4 * a / L)..(1 : ℝ), (Polynomial.Chebyshev.T ℝ k.val).eval η') • c k
      else if η ≤ -1 + 4 * a / L then
        ∑ k : Fin N,
          (∫ η' in (η + 4 * a / L)..(1 : ℝ), (Polynomial.Chebyshev.T ℝ k.val).eval η') • c k
      else
        ∑ k : Fin N,
          (-(∫ η' in (-1 : ℝ)..(η - 4 * a / L), (Polynomial.Chebyshev.T ℝ k.val).eval η')) •
            c k := by
  rw [stokeslet_chebyshev_expansion_integral (by linarith) ha hη N c]
  split_ifs with h1 h2
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [stokesletChebyshevWeight_interior ha hL h1.1.le h1.2.le k.val]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [stokesletChebyshevWeight_left ha hL h2 k.val]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hge : 1 - 4 * a / L ≤ η := by
      by_contra hlt; exact h1 ⟨lt_of_not_ge h2, lt_of_not_ge hlt⟩
    rw [stokesletChebyshevWeight_right ha hL hge k.val]

/-- Printed formula for $q_k^{(S)}(\eta)$ in Eq. (`eq:qRPY`, line 992 of `arXiv:2408.15913v2`),
with upper integration limit `L` instead of `1`. -/
def stokesletChebyshevWeightPaperFormula (L a : ℝ) (k : ℕ) (η : ℝ) : ℝ :=
  -(∫ η' in (-1 : ℝ)..(η - 4 * a / L), (Polynomial.Chebyshev.T ℝ k).eval η') +
    ∫ η' in (η + 4 * a / L)..L, (Polynomial.Chebyshev.T ℝ k).eval η'

/-- Definitional unfolding of `stokesletChebyshevWeightPaperFormula`. -/
theorem stokesletChebyshevWeightPaperFormula_def (L a : ℝ) (k : ℕ) (η : ℝ) :
    stokesletChebyshevWeightPaperFormula L a k η =
      -(∫ η' in (-1 : ℝ)..(η - 4 * a / L), (Polynomial.Chebyshev.T ℝ k).eval η') +
        ∫ η' in (η + 4 * a / L)..L, (Polynomial.Chebyshev.T ℝ k).eval η' := by
  rfl

/-- Concrete counterexample (Case-1 formalization note) showing that the printed upper limit `L`
in Eq. (`eq:qRPY`, line 992 of `arXiv:2408.15913v2`) disagrees with the rescaled integral
`stokesletChebyshevWeight`: for `(L, a, k, η) = (2, 1/10, 0, 0)`,
`stokesletChebyshevWeight 2 (1 / 10) 0 0 = 0`, while
`stokesletChebyshevWeightPaperFormula 2 (1 / 10) 0 0 = 1`. -/
theorem stokesletChebyshevWeight_paperFormula_counterexample :
    let L : ℝ := 2
    let a : ℝ := 1 / 10
    let η : ℝ := 0
    0 < a ∧ 4 * a < L ∧ -1 + 4 * a / L < η ∧ η < 1 - 4 * a / L ∧
      stokesletChebyshevWeight L a 0 η = 0 ∧
      stokesletChebyshevWeightPaperFormula L a 0 η = 1 ∧
      stokesletChebyshevWeight L a 0 η ≠ stokesletChebyshevWeightPaperFormula L a 0 η := by
  dsimp only
  have ha : (0 : ℝ) < 1 / 10 := by norm_num
  have hL : (4 : ℝ) * (1 / 10) < 2 := by norm_num
  have hl : (-1 : ℝ) + 4 * (1 / 10) / 2 < 0 := by norm_num
  have hu : (0 : ℝ) < 1 - 4 * (1 / 10) / 2 := by norm_num
  have hT0 : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ (0 : ℕ)).eval x = 1 := fun x ↦ by simp
  have htrue : stokesletChebyshevWeight 2 (1 / 10) 0 0 = 0 := by
    rw [stokesletChebyshevWeight_interior ha hL hl.le hu.le 0]
    simp only [hT0, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    norm_num
  have hpaper : stokesletChebyshevWeightPaperFormula 2 (1 / 10) 0 0 = 1 := by
    rw [stokesletChebyshevWeightPaperFormula_def]
    simp only [hT0, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    norm_num
  exact ⟨ha, hL, hl, hu, htrue, hpaper, by rw [htrue, hpaper]; norm_num⟩

end Papers.arxiv_2408_15913
