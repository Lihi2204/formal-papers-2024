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

public import Papers.arxiv_2408_15913.SpecialQuadrature.Stokeslet

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Quadrature Scheme for the Self RPY Mobility Integral

This module re-exports `Papers.arxiv_2408_15913.SpecialQuadrature.Stokeslet` (Sections A.1 and
A.1.1: domain splitting $D(s) \sqcup D^c(s)$, Stokeslet singularity subtraction $a_S(s)$,
$\mathbf{g}_{\mathrm{stok}}(s, s')$ limit, shifted/scaled Chebyshev quadrature, Stokeslet
Chebyshev weights $q_k^{(S)}(\eta)$ across all three branches, and Erratum 2 counterexample) and
formalizes Appendix A.1.2--A.1.3 (`\label{sec:DbNS}`, lines 996--1039) of Maxian and Donev
(`arXiv:2408.15913v2`) under standard Lean axioms:
1. Doublet $1/R^3$ and $1/R^5$ decomposition, analytical inner coefficient $a_D(s)$ (`eq:DbSS`,
   `eq:UinnerDb`), arclength rescaling, and smooth remainder limit (`eq:dint`, lines 1026--1028).
2. Doublet Chebyshev singular weights $q_k^{(D)}(\eta)$ across all three branches, exact polynomial
   and Chebyshev quadrature via quadratic Taylor-remainder decomposition, and closed-form $k = 0$
   weights.
3. Near-field splitting on $D^c(s)$ at $s$ (`nearDomainLeft`, `nearDomainRight`,
   `integral_nearDomain_eq_add`) and concrete intended-domain non-vacuity witnesses across all
   three branches.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix Polynomial
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2408_15913

/-! ### 1. Doublet $1/R^3$ & $1/R^5$ Decomposition, Singularity Subtraction, and Limit -/

/-- Exact analytical coefficient $a_D(s) = \int_{D(s)} |s - s'|^{-3} \, ds'$ for the doublet
singularity subtraction (Sec. A.1.2, lines 1012--1016). -/
def doubletInnerCoeff (L a s : ℝ) : ℝ :=
  if 2 * a < s ∧ s < L - 2 * a then
    1 / (4 * a ^ 2) - 1 / (2 * s ^ 2) - 1 / (2 * (L - s) ^ 2)
  else if s ≤ 2 * a then
    1 / (8 * a ^ 2) - 1 / (2 * (L - s) ^ 2)
  else
    1 / (8 * a ^ 2) - 1 / (2 * s ^ 2)

/-- Definitional unfolding of `doubletInnerCoeff`. -/
theorem doubletInnerCoeff_def (L a s : ℝ) :
    doubletInnerCoeff L a s =
      if 2 * a < s ∧ s < L - 2 * a then
        1 / (4 * a ^ 2) - 1 / (2 * s ^ 2) - 1 / (2 * (L - s) ^ 2)
      else if s ≤ 2 * a then
        1 / (8 * a ^ 2) - 1 / (2 * (L - s) ^ 2)
      else
        1 / (8 * a ^ 2) - 1 / (2 * s ^ 2) := by
  rfl

/-- Integrability of `s' ↦ (|s - s'| ^ 3)⁻¹` on `farDomain L a s` for `0 < a` and `s ∈ [0, L]`. -/
theorem integrableOn_inv_abs_sub_cube_farDomain {L a s : ℝ} (ha : 0 < a) (hs : s ∈ Icc 0 L) :
    IntegrableOn (fun s' ↦ (|s - s'| ^ 3)⁻¹) (farDomain L a s) :=
  integrableOn_inv_abs_sub_pow_farDomain ha hs 3

private lemma intervalIntegral_inv_cube_sub_left {a s : ℝ} (ha : 0 < a) (hs : 2 * a ≤ s) :
    (∫ s' in (0 : ℝ)..(s - 2 * a), (|s - s'| ^ 3)⁻¹) =
      1 / (8 * a ^ 2) - 1 / (2 * s ^ 2) := by
  have hpos : ∀ x ∈ uIcc (0 : ℝ) (s - 2 * a), 0 < s - x := fun x hx ↦ by
    rw [uIcc_of_le (by linarith)] at hx; linarith [hx.2]
  have hcongr : EqOn (fun x ↦ (|s - x| ^ 3)⁻¹) (fun x ↦ ((s - x) ^ 3)⁻¹)
      (uIcc 0 (s - 2 * a)) := fun x hx ↦ by dsimp only; rw [abs_of_pos (hpos x hx)]
  have hd : ∀ x ∈ uIcc (0 : ℝ) (s - 2 * a),
      HasDerivAt (fun t ↦ (2 * (s - t) ^ 2)⁻¹) ((s - x) ^ 3)⁻¹ x := fun x hx ↦ by
    have hne : s - x ≠ 0 := (hpos x hx).ne'
    convert (((hasDerivAt_id' x).const_sub s).pow 2 |>.const_mul 2).inv
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne)) using 1
    simp only [Pi.pow_apply]; field_simp; ring
  have hint : IntervalIntegrable (fun x ↦ ((s - x) ^ 3)⁻¹) volume 0 (s - 2 * a) :=
    ContinuousOn.intervalIntegrable
      (((continuous_const.sub continuous_id).continuousOn.pow 3).inv₀ fun x hx ↦
        pow_ne_zero 3 (hpos x hx).ne')
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_zero, sub_sub_cancel]
  have ha0 : a ≠ 0 := ha.ne'; have hs0 : s ≠ 0 := by linarith
  field_simp; ring

private lemma intervalIntegral_inv_cube_sub_right {L a s : ℝ} (ha : 0 < a) (hs : s ≤ L - 2 * a) :
    (∫ s' in (s + 2 * a)..L, (|s - s'| ^ 3)⁻¹) =
      1 / (8 * a ^ 2) - 1 / (2 * (L - s) ^ 2) := by
  have hpos : ∀ x ∈ uIcc (s + 2 * a) L, 0 < x - s := fun x hx ↦ by
    rw [uIcc_of_le (by linarith)] at hx; linarith [hx.1]
  have hcongr : EqOn (fun x ↦ (|s - x| ^ 3)⁻¹) (fun x ↦ ((x - s) ^ 3)⁻¹)
      (uIcc (s + 2 * a) L) := fun x hx ↦ by dsimp only; rw [abs_sub_comm, abs_of_pos (hpos x hx)]
  have hd : ∀ x ∈ uIcc (s + 2 * a) L,
      HasDerivAt (fun t ↦ -(2 * (t - s) ^ 2)⁻¹) ((x - s) ^ 3)⁻¹ x := fun x hx ↦ by
    have hne : x - s ≠ 0 := (hpos x hx).ne'
    convert ((((hasDerivAt_id' x).sub_const s).pow 2 |>.const_mul 2).inv
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne))).neg using 1
    simp only [Pi.pow_apply]; field_simp; ring
  have hint : IntervalIntegrable (fun x ↦ ((x - s) ^ 3)⁻¹) volume (s + 2 * a) L :=
    ContinuousOn.intervalIntegrable
      (((continuous_id.sub continuous_const).continuousOn.pow 3).inv₀ fun x hx ↦
        pow_ne_zero 3 (hpos x hx).ne')
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, add_sub_cancel_left]
  have ha0 : a ≠ 0 := ha.ne'; have hLs0 : L - s ≠ 0 := by linarith
  field_simp; ring

/-- Exact evaluation of the doublet leading-singularity integral over `farDomain L a s`
(Sec. A.1.2, lines 1012--1016): $\int_{D(s)} |s - s'|^{-3} \, ds' = a_D(s)$. -/
theorem setIntegral_inv_abs_sub_cube_farDomain {L a s : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hs : s ∈ Icc 0 L) :
    (∫ s' in farDomain L a s, (|s - s'| ^ 3)⁻¹) = doubletInnerCoeff L a s := by
  rw [setIntegral_farDomain_split ha hL (integrableOn_inv_abs_sub_cube_farDomain ha hs),
    doubletInnerCoeff_def]
  split_ifs with h1 h2
  · rw [intervalIntegral_inv_cube_sub_left ha h1.1.le,
      intervalIntegral_inv_cube_sub_right ha h1.2.le]
    have ha0 : a ≠ 0 := ha.ne'; have hs0 : s ≠ 0 := by linarith [h1.1]
    have hLs0 : L - s ≠ 0 := by linarith [h1.2]
    field_simp; ring
  · exact intervalIntegral_inv_cube_sub_right ha (by linarith)
  · exact intervalIntegral_inv_cube_sub_left ha (by linarith)

/-- Explicit $1/R^3$ isotropic and $1/R^5$ dyadic decomposition of `doubletTensor` for distinct
points `x ≠ y`. -/
theorem doubletTensor_eq_inv_cube_sub_inv_fifth (μ : ℝ) {x y : Vec3} (hxy : x ≠ y) :
    doubletTensor μ x y =
      (1 / (8 * Real.pi * μ)) •
        ((‖x - y‖ ^ 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
          (3 / ‖x - y‖ ^ 5) • Matrix.vecMulVec (x - y).ofLp (x - y).ofLp) := by
  have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  ext i j
  simp only [doubletTensor_def, unitDirOuter_def, hn, ↓reduceIte, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  split_ifs <;> field_simp

/-- Analytical inner doublet velocity $\mathbf{U}^{(\mathrm{inner, D})}(s)$ from Eq.
(`eq:UinnerDb`, line 1008). -/
def doubletInnerVelocity (μ L a : ℝ) (X f : ℝ → Vec3) (s : ℝ) : Fin 3 → ℝ :=
  (doubletInnerCoeff L a s / (8 * Real.pi * μ * ‖deriv X s‖ ^ 3)) •
    (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (deriv X s)) *ᵥ (f s).ofLp)

/-- Definitional unfolding of `doubletInnerVelocity`. -/
theorem doubletInnerVelocity_def (μ L a : ℝ) (X f : ℝ → Vec3) (s : ℝ) :
    doubletInnerVelocity μ L a X f s =
      (doubletInnerCoeff L a s / (8 * Real.pi * μ * ‖deriv X s‖ ^ 3)) •
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (deriv X s)) *ᵥ (f s).ofLp) := by
  rfl

/-- Singularity-subtracted doublet integrand from Eq. (`eq:DbSS`, line 1001). -/
def doubletSubtractedIntegrand (μ : ℝ) (X f : ℝ → Vec3) (s s' : ℝ) : Fin 3 → ℝ :=
  doubletTensor μ (X s) (X s') *ᵥ (f s').ofLp -
    (1 / (8 * Real.pi * μ * ‖deriv X s‖ ^ 3 * |s - s'| ^ 3)) •
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (deriv X s)) *ᵥ (f s).ofLp)

/-- Definitional unfolding of `doubletSubtractedIntegrand`. -/
theorem doubletSubtractedIntegrand_def (μ : ℝ) (X f : ℝ → Vec3) (s s' : ℝ) :
    doubletSubtractedIntegrand μ X f s s' =
      doubletTensor μ (X s) (X s') *ᵥ (f s').ofLp -
        (1 / (8 * Real.pi * μ * ‖deriv X s‖ ^ 3 * |s - s'| ^ 3)) •
          (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (deriv X s)) *ᵥ
            (f s).ofLp) := by
  rfl

/-- Explicit $1/R^3$ isotropic, $1/R^5$ dyadic, and $1/|s - s'|^3$ subtraction decomposition of
`doubletSubtractedIntegrand` when `X s ≠ X s'`. -/
theorem doubletSubtractedIntegrand_eq_inv_cube_sub_inv_fifth (μ : ℝ) (X f : ℝ → Vec3)
    {s s' : ℝ} (hX : X s ≠ X s') :
    doubletSubtractedIntegrand μ X f s s' =
      (1 / (8 * Real.pi * μ)) •
        (((‖X s - X s'‖ ^ 3)⁻¹ • (f s').ofLp -
          (3 / ‖X s - X s'‖ ^ 5) •
            (Matrix.vecMulVec (X s - X s').ofLp (X s - X s').ofLp *ᵥ (f s').ofLp)) -
          (1 / (‖deriv X s‖ ^ 3 * |s - s'| ^ 3)) •
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (deriv X s)) *ᵥ
              (f s).ofLp)) := by
  ext i
  simp only [doubletSubtractedIntegrand_def, doubletTensor_eq_inv_cube_sub_inv_fifth μ hX,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_mulVec, sub_mulVec, one_mulVec]
  ring

/-- Exact doublet singularity subtraction identity $\mathbf{U}^{(D)}(s) =
\mathbf{U}^{(\mathrm{inner, D})}(s) + \mathbf{U}^{(\mathrm{int, D})}(s)$ (Eq. `eq:DbSS`,
lines 1000--1002). -/
theorem doublet_singularity_subtraction {μ L a s : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hs : s ∈ Icc 0 L) {X f : ℝ → Vec3}
    (hD : IntegrableOn (fun s' ↦ doubletTensor μ (X s) (X s') *ᵥ (f s').ofLp)
      (farDomain L a s)) :
    (∫ s' in farDomain L a s, doubletTensor μ (X s) (X s') *ᵥ (f s').ofLp) =
      doubletInnerVelocity μ L a X f s +
        ∫ s' in farDomain L a s, doubletSubtractedIntegrand μ X f s s' := by
  let w : Fin 3 → ℝ := (1 / (8 * Real.pi * μ * ‖deriv X s‖ ^ 3)) •
    (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (deriv X s)) *ᵥ (f s).ofLp)
  have hlead_eq : ∀ s' : ℝ, (1 / (8 * Real.pi * μ * ‖deriv X s‖ ^ 3 * |s - s'| ^ 3)) •
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (deriv X s)) *ᵥ (f s).ofLp) =
      (|s - s'| ^ 3)⁻¹ • w := fun s' ↦ by
    ext i; simp only [w, Pi.smul_apply, smul_eq_mul, one_div, mul_inv]; ring
  have hlead_val : (∫ s' in farDomain L a s, (|s - s'| ^ 3)⁻¹ • w) =
      doubletInnerVelocity μ L a X f s := by
    rw [integral_smul_const, setIntegral_inv_abs_sub_cube_farDomain ha hL hs]
    ext i; simp only [w, doubletInnerVelocity_def, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  simp_rw [doubletSubtractedIntegrand_def, hlead_eq]
  rw [integral_sub hD ((integrableOn_inv_abs_sub_cube_farDomain ha hs).smul_const w),
    hlead_val, add_sub_cancel]

/-- Smooth doublet remainder $\mathbf{g}_D(s', s)$ from Eq. (`eq:dint`, line 1023). -/
def doubletSmoothIntegrand (μ : ℝ) (X f : ℝ → Vec3) (s' s : ℝ) : Fin 3 → ℝ :=
  (|s' - s| ^ 3 / (s' - s)) •
    (doubletTensor μ (X s) (X s') *ᵥ (f s').ofLp -
      (1 / (8 * Real.pi * μ * ‖deriv X s‖ ^ 3 * |s - s'| ^ 3)) •
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (deriv X s)) *ᵥ (f s).ofLp))

/-- Definitional unfolding of `doubletSmoothIntegrand`. -/
theorem doubletSmoothIntegrand_def (μ : ℝ) (X f : ℝ → Vec3) (s' s : ℝ) :
    doubletSmoothIntegrand μ X f s' s =
      (|s' - s| ^ 3 / (s' - s)) •
        (doubletTensor μ (X s) (X s') *ᵥ (f s').ofLp -
          (1 / (8 * Real.pi * μ * ‖deriv X s‖ ^ 3 * |s - s'| ^ 3)) •
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (deriv X s)) *ᵥ
              (f s).ofLp)) := by
  rfl

/-- Exact singular-kernel factored form of `doubletSubtractedIntegrand` (line 1021). -/
theorem doubletSubtractedIntegrand_eq_kernel_smul (μ : ℝ) (X f : ℝ → Vec3) {s s' : ℝ}
    (h : s' ≠ s) :
    doubletSubtractedIntegrand μ X f s s' =
      ((s' - s) / |s' - s| ^ 3) • doubletSmoothIntegrand μ X f s' s := by
  have hne : s' - s ≠ 0 := sub_ne_zero.mpr h
  have habs : |s' - s| ^ 3 ≠ 0 := pow_ne_zero 3 (abs_ne_zero.mpr hne)
  rw [doubletSubtractedIntegrand_def, doubletSmoothIntegrand_def, smul_smul,
    show (s' - s) / |s' - s| ^ 3 * (|s' - s| ^ 3 / (s' - s)) = 1 by field_simp, one_smul]

/-- Exact arclength-to-`[-1, 1]` change of variables for the doublet singular integral
(line 1021), producing the rescaling factor `2 / L`. -/
theorem doublet_rescaled_change_of_vars {L : ℝ} (hL : 0 < L) (a s : ℝ) (G : ℝ → Fin 3 → ℝ) :
    (∫ s' in farDomain L a s, ((s' - s) / |s' - s| ^ 3) • G s') =
      (2 / L) • ∫ η' in rescaledFarDomain L a (rescaledCoord L s),
        ((η' - rescaledCoord L s) / |η' - rescaledCoord L s| ^ 3) •
          G (arclengthFromRescaled L η') := by
  rw [setIntegral_farDomain_change_of_vars hL a s, ← integral_smul, ← integral_smul]
  refine setIntegral_congr_fun (measurableSet_rescaledFarDomain hL a _) fun η' _ ↦ ?_
  have hsub : arclengthFromRescaled L η' - s = (L / 2) * (η' - rescaledCoord L s) := by
    rw [arclengthFromRescaled_def, rescaledCoord_def]; field_simp [hL.ne']; ring
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L / 2), mul_pow, smul_smul, smul_smul]
  congr 1; field_simp [hL.ne']

/-- Exact finite limit formula for $\lim_{s' \to s} \mathbf{g}_D(s', s)$ from Appendix A.1.2
(lines 1026--1028). -/
def doubletLimitFormula (μ : ℝ) (X f : ℝ → Vec3) (s : ℝ) : Fin 3 → ℝ :=
  let τ := deriv X s; let κ := iteratedDeriv 2 X s
  let M2 : Matrix (Fin 3) (Fin 3) ℝ :=
    (-3 : ℝ) • (Matrix.vecMulVec τ.ofLp κ.ofLp + Matrix.vecMulVec κ.ofLp τ.ofLp) -
      ⟪τ, κ⟫_ℝ • ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (15 : ℝ) • unitDirOuter τ)
  (1 / (8 * Real.pi * μ)) •
    ((1 / (2 * ‖τ‖ ^ 5)) • (M2 *ᵥ (f s).ofLp) +
      (1 / ‖τ‖ ^ 3) •
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter τ) *ᵥ (deriv f s).ofLp))

/-- Definitional unfolding of `doubletLimitFormula`. -/
theorem doubletLimitFormula_def (μ : ℝ) (X f : ℝ → Vec3) (s : ℝ) :
    doubletLimitFormula μ X f s =
      let τ := deriv X s; let κ := iteratedDeriv 2 X s
      let M2 : Matrix (Fin 3) (Fin 3) ℝ :=
        (-3 : ℝ) • (Matrix.vecMulVec τ.ofLp κ.ofLp + Matrix.vecMulVec κ.ofLp τ.ofLp) -
          ⟪τ, κ⟫_ℝ • ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (15 : ℝ) • unitDirOuter τ)
      (1 / (8 * Real.pi * μ)) •
        ((1 / (2 * ‖τ‖ ^ 5)) • (M2 *ᵥ (f s).ofLp) +
          (1 / ‖τ‖ ^ 3) •
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter τ) *ᵥ (deriv f s).ofLp)) := by
  rfl

/-- Exact removable-singularity limit $\lim_{s' \to s} \mathbf{g}_D(s', s)$ (Appendix A.1.2,
lines 1026--1028) for regular $C^2$ `X` and differentiable `f`. -/
theorem tendsto_doubletSmoothIntegrand (μ : ℝ) {X f : ℝ → Vec3} {s : ℝ}
    (hX : ContDiffAt ℝ 2 X s) (hτ : deriv X s ≠ 0) (hf : DifferentiableAt ℝ f s) :
    Tendsto (fun s' ↦ doubletSmoothIntegrand μ X f s' s) (𝓝[≠] s)
      (𝓝 (doubletLimitFormula μ X f s)) := by
  have hbase :=
    (radialKernel_tendsto_of_contDiff hX hτ hf 3 (-3)).const_smul (1 / (8 * Real.pi * μ))
  have hc : Continuous (fun s' : ℝ ↦ s' - s) := continuous_id.sub continuous_const
  have hsub : Tendsto (fun s' : ℝ ↦ s' - s) (𝓝[≠] s) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [sub_self] using (hc.tendsto s).mono_left nhdsWithin_le_nhds,
        mem_of_superset self_mem_nhdsWithin fun _ hs' ↦ sub_ne_zero.mpr hs'⟩
  have hqne0 : ∀ᶠ h in 𝓝 (0 : ℝ), dividedDiff X s h ≠ 0 :=
    (hasDerivAt_dividedDiff hX).continuousAt.eventually_ne (by simpa using hτ)
  have hcomp := hbase.comp hsub
  simp only [Nat.cast_ofNat] at hcomp
  have hlim : (1 / (8 * Real.pi * μ)) •
      ((1 / (2 * ‖deriv X s‖ ^ (3 + 2))) •
          (((-3 : ℝ) • (Matrix.vecMulVec (deriv X s).ofLp (iteratedDeriv 2 X s).ofLp +
            Matrix.vecMulVec (iteratedDeriv 2 X s).ofLp (deriv X s).ofLp) -
            ⟪deriv X s, iteratedDeriv 2 X s⟫_ℝ •
              ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
                ((-3 : ℝ) * (3 + 2 : ℝ)) • unitDirOuter (deriv X s))) *ᵥ (f s).ofLp) +
        (1 / ‖deriv X s‖ ^ 3) •
          (((1 : Matrix (Fin 3) (Fin 3) ℝ) + (-3 : ℝ) • unitDirOuter (deriv X s)) *ᵥ
            (deriv f s).ofLp)) = doubletLimitFormula μ X f s := by
    rw [doubletLimitFormula_def]; congr 1; congr 1
    · congr 2; congr 1; congr 1; ext i j; simp; ring
    · congr 1; ext i; simp [sub_eq_add_neg]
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
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [doubletSmoothIntegrand_def, doubletTensor_def, hn_eq, hu_eq, abs_sub_comm s s',
    dividedDiff_zero]
  simp only [add_zero, add_sub_cancel, smul_mulVec, sub_mulVec, one_mulVec, unitDirOuter_mulVec,
    hqn0, hτn0, ↓reduceIte, hdot]
  ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, mul_pow]
  field_simp [habs, hqn0, hτn0, hne]; ring

/-! ### 2. Doublet Chebyshev Quadrature Weights Across All Three Branches -/

/-- Precomputed Chebyshev singular quadrature weight $q_k^{(D)}(\eta)$ for the doublet
remainder (Eq. `eq:intMod`, line 1032). -/
def doubletChebyshevWeight (L a : ℝ) (k : ℕ) (η : ℝ) : ℝ :=
  ∫ η' in rescaledFarDomain L a η,
    ((η' - η) / |η' - η| ^ 3) * (Polynomial.Chebyshev.T ℝ k).eval η'

/-- Definitional unfolding of `doubletChebyshevWeight`. -/
theorem doubletChebyshevWeight_def (L a : ℝ) (k : ℕ) (η : ℝ) :
    doubletChebyshevWeight L a k η =
      ∫ η' in rescaledFarDomain L a η,
        ((η' - η) / |η' - η| ^ 3) * (Polynomial.Chebyshev.T ℝ k).eval η' := by rfl

/-- For `0 < L` and `0 < a`, `η ∉ closure (rescaledFarDomain L a η)` (line 1034). -/
theorem notMem_closure_rescaledFarDomain {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (η : ℝ) :
    η ∉ closure (rescaledFarDomain L a η) := by
  rw [Metric.mem_closure_iff]; push Not
  refine ⟨4 * a / L, by positivity, fun η' hη' ↦ ?_⟩
  rw [rescaledFarDomain_eq_union hL] at hη'; rw [Real.dist_eq]
  rcases hη' with ⟨_, hlt⟩ | ⟨hgt, _⟩
  · exact le_trans (by linarith) (le_abs_self (η - η'))
  · exact le_trans (by linarith) (neg_le_abs (η - η'))

/-- Continuity of the doublet Chebyshev weight integrand on `rescaledFarDomain L a η` for
`0 < L` and `0 < a` (line 1034). -/
theorem continuousOn_doubletChebyshevIntegrand {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (k : ℕ)
    (η : ℝ) :
    ContinuousOn (fun η' ↦ ((η' - η) / |η' - η| ^ 3) * (Polynomial.Chebyshev.T ℝ k).eval η')
      (rescaledFarDomain L a η) := by
  refine ContinuousOn.mul ?_ (Polynomial.Chebyshev.T ℝ k).continuous.continuousOn
  refine ContinuousOn.div (continuous_id.sub continuous_const).continuousOn
    ((continuous_id.sub continuous_const).abs.continuousOn.pow 3) fun η' hη' ↦ ?_
  have hne : η' ≠ η := fun h ↦ by
    subst h; exact notMem_closure_rescaledFarDomain hL ha η' (subset_closure hη')
  exact pow_ne_zero 3 (abs_ne_zero.mpr (sub_ne_zero.mpr hne))

/-- Integrability of the doublet Chebyshev weight integrand on `rescaledFarDomain L a η` for
`0 < L`, `0 < a`, and `η ∈ [-1, 1]` (line 1034). -/
theorem integrableOn_doubletChebyshevIntegrand {L a η : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hη : η ∈ Icc (-1) 1) (k : ℕ) :
    IntegrableOn (fun η' ↦ ((η' - η) / |η' - η| ^ 3) * (Polynomial.Chebyshev.T ℝ k).eval η')
      (rescaledFarDomain L a η) := by
  have h4a : 0 < 4 * a / L := by positivity
  refine ((((Polynomial.Chebyshev.T ℝ k).continuous.abs.integrableOn_Icc).mono_set
      ((rescaledFarDomain_subset_Ioo hL ha.le hη).trans Ioo_subset_Icc_self)).const_mul
      ((4 * a / L) ^ 2)⁻¹).mono'
    ((continuousOn_doubletChebyshevIntegrand hL ha k η).aestronglyMeasurable
      (measurableSet_rescaledFarDomain hL a η))
    ((ae_restrict_iff' (measurableSet_rescaledFarDomain hL a η)).mpr
      (Eventually.of_forall fun η' hη' ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_abs]
  have hgt : 4 * a / L < |η' - η| := by
    rw [rescaledFarDomain_eq_union hL] at hη'
    rcases hη' with ⟨_, hlt⟩ | ⟨hgt, _⟩
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs (η' - η))
    · exact lt_of_lt_of_le (by linarith) (le_abs_self (η' - η))
  have habs_pos : 0 < |η' - η| := lt_trans h4a hgt
  rw [show |η' - η| / |η' - η| ^ 3 = (|η' - η| ^ 2)⁻¹ by field_simp [habs_pos.ne']]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ h4a.le hgt.le 2)) (abs_nonneg _)

private lemma integrableOn_div_sq_sub_of_separated {u v η δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ Ioo u v, δ ≤ |x - η|) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x ↦ f x / (x - η) ^ 2) (Ioo u v) := by
  have hcont : ContinuousOn (fun x ↦ f x / (x - η) ^ 2) (Ioo u v) :=
    ContinuousOn.div hf.continuousOn ((continuous_id.sub continuous_const).continuousOn.pow 2)
      fun x hx ↦ pow_ne_zero 2 (abs_ne_zero.mp (lt_of_lt_of_le hδ (hsep x hx)).ne')
  refine ((hf.abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul (δ ^ 2)⁻¹).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ ?_))
  have hpow : δ ^ 2 ≤ (x - η) ^ 2 := by
    rw [← sq_abs (x - η)]; exact pow_le_pow_left₀ hδ.le (hsep x hx) 2
  rw [Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hpow) (abs_nonneg _)

private lemma setIntegral_doubletKernel_interior {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hηl : -1 + 4 * a / L ≤ η) (hηu : η ≤ 1 - 4 * a / L) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ η' in rescaledFarDomain L a η, ((η' - η) / |η' - η| ^ 3) * f η') =
      -(∫ η' in (-1 : ℝ)..(η - 4 * a / L), f η' / (η' - η) ^ 2) +
        ∫ η' in (η + 4 * a / L)..(1 : ℝ), f η' / (η' - η) ^ 2 := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  rw [rescaledFarDomain_eq_union hLpos]
  have hdisj : Disjoint (Ioo (-1) (η - 4 * a / L)) (Ioo (η + 4 * a / L) 1) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hleft_eq : EqOn (fun η' ↦ ((η' - η) / |η' - η| ^ 3) * f η')
      (fun η' ↦ -(f η' / (η' - η) ^ 2)) (Ioo (-1) (η - 4 * a / L)) := fun η' hη' ↦ by
    dsimp only; have hneg : η' - η < 0 := by linarith [hη'.2]
    rw [abs_of_neg hneg]; field_simp [hneg.ne]
  have hright_eq : EqOn (fun η' ↦ ((η' - η) / |η' - η| ^ 3) * f η')
      (fun η' ↦ f η' / (η' - η) ^ 2) (Ioo (η + 4 * a / L) 1) := fun η' hη' ↦ by
    dsimp only; have hpos : 0 < η' - η := by linarith [hη'.1]
    rw [abs_of_pos hpos]; field_simp [hpos.ne']
  rw [setIntegral_union hdisj measurableSet_Ioo
      ((integrableOn_div_sq_sub_of_separated h4a
        (fun x hx ↦ le_trans (by linarith [hx.2]) (neg_le_abs (x - η))) hf).neg.congr_fun
        hleft_eq.symm measurableSet_Ioo)
      ((integrableOn_div_sq_sub_of_separated h4a
        (fun x hx ↦ le_trans (by linarith [hx.1]) (le_abs_self (x - η))) hf).congr_fun
        hright_eq.symm measurableSet_Ioo),
    setIntegral_congr_fun measurableSet_Ioo hleft_eq,
    setIntegral_congr_fun measurableSet_Ioo hright_eq,
    setIntegral_Ioo_eq_intervalIntegral (by linarith : (-1 : ℝ) ≤ η - 4 * a / L),
    setIntegral_Ioo_eq_intervalIntegral (by linarith : η + 4 * a / L ≤ 1),
    intervalIntegral.integral_neg]

private lemma setIntegral_doubletKernel_left {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : η ≤ -1 + 4 * a / L) {f : ℝ → ℝ} :
    (∫ η' in rescaledFarDomain L a η, ((η' - η) / |η' - η| ^ 3) * f η') =
      ∫ η' in (η + 4 * a / L)..(1 : ℝ), f η' / (η' - η) ^ 2 := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  have h4a_lt : 4 * a / L < 1 := (div_lt_one hLpos).mpr hL
  rw [rescaledFarDomain_eq_union hLpos,
    Ioo_eq_empty (by linarith : ¬(-1 : ℝ) < η - 4 * a / L), empty_union]
  have hright_eq : EqOn (fun η' ↦ ((η' - η) / |η' - η| ^ 3) * f η')
      (fun η' ↦ f η' / (η' - η) ^ 2) (Ioo (η + 4 * a / L) 1) := fun η' hη' ↦ by
    dsimp only; have hpos : 0 < η' - η := by linarith [hη'.1]
    rw [abs_of_pos hpos]; field_simp [hpos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hright_eq,
    setIntegral_Ioo_eq_intervalIntegral (by linarith : η + 4 * a / L ≤ 1)]

private lemma setIntegral_doubletKernel_right {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : 1 - 4 * a / L ≤ η) {f : ℝ → ℝ} :
    (∫ η' in rescaledFarDomain L a η, ((η' - η) / |η' - η| ^ 3) * f η') =
      -(∫ η' in (-1 : ℝ)..(η - 4 * a / L), f η' / (η' - η) ^ 2) := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  have h4a_lt : 4 * a / L < 1 := (div_lt_one hLpos).mpr hL
  rw [rescaledFarDomain_eq_union hLpos,
    Ioo_eq_empty (by linarith : ¬η + 4 * a / L < 1), union_empty]
  have hleft_eq : EqOn (fun η' ↦ ((η' - η) / |η' - η| ^ 3) * f η')
      (fun η' ↦ -(f η' / (η' - η) ^ 2)) (Ioo (-1) (η - 4 * a / L)) := fun η' hη' ↦ by
    dsimp only; have hneg : η' - η < 0 := by linarith [hη'.2]
    rw [abs_of_neg hneg]; field_simp [hneg.ne]
  rw [setIntegral_congr_fun measurableSet_Ioo hleft_eq,
    setIntegral_Ioo_eq_intervalIntegral (by linarith : (-1 : ℝ) ≤ η - 4 * a / L),
    intervalIntegral.integral_neg]

/-- Interior split formula for the doublet Chebyshev weight (`-1 + 4*a/L ≤ η ≤ 1 - 4*a/L`):
$q_k^{(D)}(\eta) = -\int_{-1}^{\eta - 4a/L} \frac{T_k(\eta')}{(\eta' - \eta)^2}\,d\eta' +
\int_{\eta + 4a/L}^{1} \frac{T_k(\eta')}{(\eta' - \eta)^2}\,d\eta'$. -/
theorem doubletChebyshevWeight_interior {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hηl : -1 + 4 * a / L ≤ η) (hηu : η ≤ 1 - 4 * a / L) (k : ℕ) :
    doubletChebyshevWeight L a k η =
      -(∫ η' in (-1 : ℝ)..(η - 4 * a / L),
          (Polynomial.Chebyshev.T ℝ k).eval η' / (η' - η) ^ 2) +
        ∫ η' in (η + 4 * a / L)..(1 : ℝ),
          (Polynomial.Chebyshev.T ℝ k).eval η' / (η' - η) ^ 2 :=
  setIntegral_doubletKernel_interior ha hL hηl hηu (Polynomial.Chebyshev.T ℝ k).continuous

/-- Left boundary branch of the doublet Chebyshev weight (`η ≤ -1 + 4*a/L`):
$q_k^{(D)}(\eta) = \int_{\eta + 4a/L}^{1} \frac{T_k(\eta')}{(\eta' - \eta)^2}\,d\eta'$. -/
theorem doubletChebyshevWeight_left {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : η ≤ -1 + 4 * a / L) (k : ℕ) :
    doubletChebyshevWeight L a k η =
      ∫ η' in (η + 4 * a / L)..(1 : ℝ),
        (Polynomial.Chebyshev.T ℝ k).eval η' / (η' - η) ^ 2 :=
  setIntegral_doubletKernel_left ha hL hη

/-- Right boundary branch of the doublet Chebyshev weight (`1 - 4*a/L ≤ η`):
$q_k^{(D)}(\eta) = -\int_{-1}^{\eta - 4a/L} \frac{T_k(\eta')}{(\eta' - \eta)^2}\,d\eta'$. -/
theorem doubletChebyshevWeight_right {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : 1 - 4 * a / L ≤ η) (k : ℕ) :
    doubletChebyshevWeight L a k η =
      -(∫ η' in (-1 : ℝ)..(η - 4 * a / L),
        (Polynomial.Chebyshev.T ℝ k).eval η' / (η' - η) ^ 2) :=
  setIntegral_doubletKernel_right ha hL hη

/-- Unified piecewise evaluation of `doubletChebyshevWeight L a k η` across all three branches
(interior, left boundary, right boundary) for every `η : ℝ`. -/
theorem doubletChebyshevWeight_piecewise {L a : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (k : ℕ) (η : ℝ) :
    doubletChebyshevWeight L a k η =
      if -1 + 4 * a / L < η ∧ η < 1 - 4 * a / L then
        -(∫ η' in (-1 : ℝ)..(η - 4 * a / L),
            (Polynomial.Chebyshev.T ℝ k).eval η' / (η' - η) ^ 2) +
          ∫ η' in (η + 4 * a / L)..(1 : ℝ),
            (Polynomial.Chebyshev.T ℝ k).eval η' / (η' - η) ^ 2
      else if η ≤ -1 + 4 * a / L then
        ∫ η' in (η + 4 * a / L)..(1 : ℝ),
          (Polynomial.Chebyshev.T ℝ k).eval η' / (η' - η) ^ 2
      else
        -(∫ η' in (-1 : ℝ)..(η - 4 * a / L),
          (Polynomial.Chebyshev.T ℝ k).eval η' / (η' - η) ^ 2) := by
  split_ifs with h1 h2
  · exact doubletChebyshevWeight_interior ha hL h1.1.le h1.2.le k
  · exact doubletChebyshevWeight_left ha hL h2 k
  · exact doubletChebyshevWeight_right ha hL
      (by by_contra hlt; exact h1 ⟨lt_of_not_ge h2, lt_of_not_ge hlt⟩) k

/-- Quadratic Taylor quotient polynomial $Q(x) = \frac{P(x) - P(\eta) - P'(\eta)(x - \eta)}
{(x - \eta)^2}$ for exact analytical subtraction of the doublet near-singularity. -/
def doubletRemainderPoly (P : Polynomial ℝ) (η : ℝ) : Polynomial ℝ :=
  (Polynomial.taylor η P).divX.divX.comp (Polynomial.X - Polynomial.C η)

/-- Definitional unfolding of `doubletRemainderPoly`. -/
theorem doubletRemainderPoly_def (P : Polynomial ℝ) (η : ℝ) :
    doubletRemainderPoly P η =
      (Polynomial.taylor η P).divX.divX.comp (Polynomial.X - Polynomial.C η) := by
  rfl

/-- Degree bound `(doubletRemainderPoly P η).natDegree ≤ P.natDegree - 2`. -/
theorem natDegree_doubletRemainderPoly (P : Polynomial ℝ) (η : ℝ) :
    (doubletRemainderPoly P η).natDegree ≤ P.natDegree - 2 := by
  rw [doubletRemainderPoly_def, Polynomial.natDegree_comp,
    Polynomial.natDegree_divX_eq_natDegree_tsub_one,
    Polynomial.natDegree_divX_eq_natDegree_tsub_one, Polynomial.natDegree_taylor,
    Polynomial.natDegree_X_sub_C, mul_one]
  omega

/-- Exact quadratic Taylor remainder identity for any polynomial `P : ℝ[X]` around `η`:
$P(x) = P(\eta) + P'(\eta)(x - \eta) + (x - \eta)^2 Q(x)$. -/
theorem poly_taylor2_eq (P : Polynomial ℝ) (η x : ℝ) :
    P.eval x = P.eval η + P.derivative.eval η * (x - η) +
      (x - η) ^ 2 * (doubletRemainderPoly P η).eval x := by
  have h1 := (Polynomial.divX_mul_X_add (Polynomial.taylor η P)).symm
  have h2 := (Polynomial.divX_mul_X_add (Polynomial.taylor η P).divX).symm
  have hq_poly : Polynomial.taylor η P =
      Polynomial.C ((Polynomial.taylor η P).coeff 0) +
        Polynomial.C ((Polynomial.taylor η P).coeff 1) * Polynomial.X +
        Polynomial.X ^ 2 * (Polynomial.taylor η P).divX.divX := by
    calc Polynomial.taylor η P
        = (Polynomial.taylor η P).divX * Polynomial.X +
            Polynomial.C ((Polynomial.taylor η P).coeff 0) := h1
      _ = ((Polynomial.taylor η P).divX.divX * Polynomial.X +
            Polynomial.C ((Polynomial.taylor η P).divX.coeff 0)) * Polynomial.X +
            Polynomial.C ((Polynomial.taylor η P).coeff 0) := by rw [← h2]
      _ = Polynomial.C ((Polynomial.taylor η P).coeff 0) +
            Polynomial.C ((Polynomial.taylor η P).coeff 1) * Polynomial.X +
            Polynomial.X ^ 2 * (Polynomial.taylor η P).divX.divX := by
          rw [Polynomial.coeff_divX]; ring
  rw [← Polynomial.taylor_eval_sub η P x]; conv_lhs => rw [hq_poly]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, Polynomial.taylor_coeff_zero,
    Polynomial.taylor_coeff_one, doubletRemainderPoly_def, eval_comp, eval_sub]

private lemma intervalIntegral_inv_sq_sub {u v η : ℝ} (huv : u ≤ v)
    (hne : ∀ x ∈ Icc u v, x ≠ η) :
    (∫ x in u..v, ((x - η) ^ 2)⁻¹) = 1 / (u - η) - 1 / (v - η) := by
  have hd : ∀ x ∈ uIcc u v, HasDerivAt (fun t ↦ -(t - η)⁻¹) ((x - η) ^ 2)⁻¹ x := fun x hx ↦ by
    rw [uIcc_of_le huv] at hx
    have hinv := ((hasDerivAt_id' x).sub_const η).inv (sub_ne_zero.mpr (hne x hx)) |>.neg
    convert hinv using 1; field_simp
  have hint : IntervalIntegrable (fun x ↦ ((x - η) ^ 2)⁻¹) volume u v :=
    ContinuousOn.intervalIntegrable
      (((continuous_id.sub continuous_const).continuousOn.pow 2).inv₀ fun x hx ↦ by
        rw [uIcc_of_le huv] at hx; exact pow_ne_zero 2 (sub_ne_zero.mpr (hne x hx)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring

private lemma intervalIntegral_inv_sub_of_notMem {u v η : ℝ} (huv : u ≤ v)
    (hsep : v < η ∨ η < u) :
    (∫ x in u..v, (x - η)⁻¹) = Real.log ((v - η) / (u - η)) := by
  have hne : ∀ x ∈ Icc u v, x ≠ η := fun x hx ↦ by
    rcases hsep with hlt | hgt <;> linarith [hx.1, hx.2]
  have hint : IntervalIntegrable (fun x ↦ (x - η)⁻¹) volume u v :=
    ContinuousOn.intervalIntegrable
      ((continuous_id.sub continuous_const).continuousOn.inv₀ fun x hx ↦ by
        rw [uIcc_of_le huv] at hx; exact sub_ne_zero.mpr (hne x hx))
  rcases hsep with hlt | hgt
  · have hd : ∀ x ∈ uIcc u v, HasDerivAt (fun t ↦ Real.log (η - t)) (x - η)⁻¹ x :=
      fun x hx ↦ by
        rw [uIcc_of_le huv] at hx
        have hηx : η - x ≠ 0 := by linarith [hx.2]
        have hsub_ne : x - η ≠ 0 := sub_ne_zero.mpr (hne x hx)
        have hsub : HasDerivAt (fun t : ℝ ↦ η - t) (-1) x := by
          simpa using (hasDerivAt_id' x).const_sub η
        convert hsub.log hηx using 1; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
      ← Real.log_div (by linarith : η - v ≠ 0) (by linarith : η - u ≠ 0)]
    congr 1
    have hu_ne : u - η ≠ 0 := sub_ne_zero.mpr (hne u ⟨le_rfl, huv⟩)
    have hηu : η - u ≠ 0 := by linarith
    field_simp; ring
  · have hd : ∀ x ∈ uIcc u v, HasDerivAt (fun t ↦ Real.log (t - η)) (x - η)⁻¹ x :=
      fun x hx ↦ by
        rw [uIcc_of_le huv] at hx
        simpa [one_div] using ((hasDerivAt_id' x).sub_const η).log (by linarith [hx.1] : x - η ≠ 0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
      ← Real.log_div (by linarith : v - η ≠ 0) (by linarith : u - η ≠ 0)]

/-- **Exact analytical + shifted-Chebyshev evaluation of the doublet singular kernel integral**
over any subinterval `[u, v]` disjoint from `η` (`v < η ∨ η < u`) for every polynomial `P : ℝ[X]`
with `(P.natDegree - 2) ≤ n`. -/
theorem intervalIntegral_poly_div_sq_sub {u v η : ℝ} (huv : u ≤ v) (hsep : v < η ∨ η < u)
    (n : ℕ) {P : Polynomial ℝ} (hP : P.natDegree - 2 ≤ n) :
    (∫ x in u..v, P.eval x / (x - η) ^ 2) =
      P.eval η * (1 / (u - η) - 1 / (v - η)) +
        P.derivative.eval η * Real.log ((v - η) / (u - η)) +
        ∑ j : Fin (n + 1),
          shiftedChebyshevWeight u v n j *
            (doubletRemainderPoly P η).eval (shiftedChebyshevNode u v n j) := by
  have hne : ∀ x ∈ Icc u v, x ≠ η := fun x hx ↦ by
    rcases hsep with hlt | hgt <;> linarith [hx.1, hx.2]
  have hrew : EqOn (fun x ↦ P.eval x / (x - η) ^ 2)
      (fun x ↦ P.eval η * ((x - η) ^ 2)⁻¹ + P.derivative.eval η * (x - η)⁻¹ +
        (doubletRemainderPoly P η).eval x) (uIcc u v) := fun x hx ↦ by
    rw [uIcc_of_le huv] at hx
    have hx0 : x - η ≠ 0 := sub_ne_zero.mpr (hne x hx)
    dsimp only; rw [poly_taylor2_eq P η x]; field_simp
  have hint1 : IntervalIntegrable (fun x ↦ P.eval η * ((x - η) ^ 2)⁻¹) volume u v :=
    (ContinuousOn.intervalIntegrable
      (((continuous_id.sub continuous_const).continuousOn.pow 2).inv₀ fun x hx ↦ by
        rw [uIcc_of_le huv] at hx; exact pow_ne_zero 2 (sub_ne_zero.mpr (hne x hx)))).const_mul _
  have hint2 : IntervalIntegrable (fun x ↦ P.derivative.eval η * (x - η)⁻¹) volume u v :=
    (ContinuousOn.intervalIntegrable
      ((continuous_id.sub continuous_const).continuousOn.inv₀ fun x hx ↦ by
        rw [uIcc_of_le huv] at hx; exact sub_ne_zero.mpr (hne x hx))).const_mul _
  rw [intervalIntegral.integral_congr hrew,
    intervalIntegral.integral_add (hint1.add hint2)
      ((doubletRemainderPoly P η).continuous.intervalIntegrable u v),
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_inv_sq_sub huv hne,
    intervalIntegral_inv_sub_of_notMem huv hsep,
    shiftedChebyshevQuadrature_eq_integral huv n (le_trans (natDegree_doubletRemainderPoly P η) hP)]

/-- Exact polynomial quadrature for the doublet singular kernel on the interior branch
(`-1 + 4*a/L ≤ η ≤ 1 - 4*a/L`) for any polynomial `P : ℝ[X]` with `P.natDegree - 2 ≤ n`. -/
theorem doublet_polynomial_quadrature_interior {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hηl : -1 + 4 * a / L ≤ η) (hηu : η ≤ 1 - 4 * a / L) (n : ℕ)
    {P : Polynomial ℝ} (hP : P.natDegree - 2 ≤ n) :
    (∫ η' in rescaledFarDomain L a η, ((η' - η) / |η' - η| ^ 3) * P.eval η') =
      -(P.eval η * (1 / (-1 - η) - 1 / (-(4 * a / L))) +
          P.derivative.eval η * Real.log ((-(4 * a / L)) / (-1 - η)) +
          ∑ j : Fin (n + 1),
            shiftedChebyshevWeight (-1) (η - 4 * a / L) n j *
              (doubletRemainderPoly P η).eval (shiftedChebyshevNode (-1) (η - 4 * a / L) n j)) +
        (P.eval η * (1 / (4 * a / L) - 1 / (1 - η)) +
          P.derivative.eval η * Real.log ((1 - η) / (4 * a / L)) +
          ∑ j : Fin (n + 1),
            shiftedChebyshevWeight (η + 4 * a / L) 1 n j *
              (doubletRemainderPoly P η).eval
                (shiftedChebyshevNode (η + 4 * a / L) 1 n j)) := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  rw [setIntegral_doubletKernel_interior ha hL hηl hηu P.continuous,
    intervalIntegral_poly_div_sq_sub (by linarith : (-1 : ℝ) ≤ η - 4 * a / L)
      (Or.inl (by linarith)) n hP,
    intervalIntegral_poly_div_sq_sub (by linarith : η + 4 * a / L ≤ 1)
      (Or.inr (by linarith)) n hP]
  simp only [sub_sub_cancel_left, add_sub_cancel_left]

/-- Exact polynomial quadrature for the doublet singular kernel on the left boundary branch
(`η ≤ -1 + 4*a/L`) for any polynomial `P : ℝ[X]` with `P.natDegree - 2 ≤ n`. -/
theorem doublet_polynomial_quadrature_left {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : η ≤ -1 + 4 * a / L) (n : ℕ) {P : Polynomial ℝ} (hP : P.natDegree - 2 ≤ n) :
    (∫ η' in rescaledFarDomain L a η, ((η' - η) / |η' - η| ^ 3) * P.eval η') =
      P.eval η * (1 / (4 * a / L) - 1 / (1 - η)) +
        P.derivative.eval η * Real.log ((1 - η) / (4 * a / L)) +
        ∑ j : Fin (n + 1),
          shiftedChebyshevWeight (η + 4 * a / L) 1 n j *
            (doubletRemainderPoly P η).eval (shiftedChebyshevNode (η + 4 * a / L) 1 n j) := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  have h4a_lt : 4 * a / L < 1 := (div_lt_one hLpos).mpr hL
  rw [setIntegral_doubletKernel_left ha hL hη,
    intervalIntegral_poly_div_sq_sub (by linarith : η + 4 * a / L ≤ 1)
      (Or.inr (by linarith)) n hP]
  simp only [add_sub_cancel_left]

/-- Exact polynomial quadrature for the doublet singular kernel on the right boundary branch
(`1 - 4*a/L ≤ η`) for any polynomial `P : ℝ[X]` with `P.natDegree - 2 ≤ n`. -/
theorem doublet_polynomial_quadrature_right {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : 1 - 4 * a / L ≤ η) (n : ℕ) {P : Polynomial ℝ} (hP : P.natDegree - 2 ≤ n) :
    (∫ η' in rescaledFarDomain L a η, ((η' - η) / |η' - η| ^ 3) * P.eval η') =
      -(P.eval η * (1 / (-1 - η) - 1 / (-(4 * a / L))) +
          P.derivative.eval η * Real.log ((-(4 * a / L)) / (-1 - η)) +
          ∑ j : Fin (n + 1),
            shiftedChebyshevWeight (-1) (η - 4 * a / L) n j *
              (doubletRemainderPoly P η).eval
                (shiftedChebyshevNode (-1) (η - 4 * a / L) n j)) := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  have h4a_lt : 4 * a / L < 1 := (div_lt_one hLpos).mpr hL
  rw [setIntegral_doubletKernel_right ha hL hη,
    intervalIntegral_poly_div_sq_sub (by linarith : (-1 : ℝ) ≤ η - 4 * a / L)
      (Or.inl (by linarith)) n hP]
  simp only [sub_sub_cancel_left]

/-- Unified piecewise polynomial quadrature for the doublet singular kernel across all three
branches (interior, left boundary, right boundary) for every `η : ℝ` and polynomial `P : ℝ[X]`
with `P.natDegree - 2 ≤ n`. -/
theorem doublet_polynomial_quadrature_piecewise {L a : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (n : ℕ) (η : ℝ) {P : Polynomial ℝ} (hP : P.natDegree - 2 ≤ n) :
    (∫ η' in rescaledFarDomain L a η, ((η' - η) / |η' - η| ^ 3) * P.eval η') =
      if -1 + 4 * a / L < η ∧ η < 1 - 4 * a / L then
        -(P.eval η * (1 / (-1 - η) - 1 / (-(4 * a / L))) +
            P.derivative.eval η * Real.log ((-(4 * a / L)) / (-1 - η)) +
            ∑ j : Fin (n + 1), shiftedChebyshevWeight (-1) (η - 4 * a / L) n j *
              (doubletRemainderPoly P η).eval (shiftedChebyshevNode (-1) (η - 4 * a / L) n j)) +
          (P.eval η * (1 / (4 * a / L) - 1 / (1 - η)) +
            P.derivative.eval η * Real.log ((1 - η) / (4 * a / L)) +
            ∑ j : Fin (n + 1), shiftedChebyshevWeight (η + 4 * a / L) 1 n j *
              (doubletRemainderPoly P η).eval (shiftedChebyshevNode (η + 4 * a / L) 1 n j))
      else if η ≤ -1 + 4 * a / L then
        P.eval η * (1 / (4 * a / L) - 1 / (1 - η)) +
          P.derivative.eval η * Real.log ((1 - η) / (4 * a / L)) +
          ∑ j : Fin (n + 1), shiftedChebyshevWeight (η + 4 * a / L) 1 n j *
            (doubletRemainderPoly P η).eval (shiftedChebyshevNode (η + 4 * a / L) 1 n j)
      else
        -(P.eval η * (1 / (-1 - η) - 1 / (-(4 * a / L))) +
            P.derivative.eval η * Real.log ((-(4 * a / L)) / (-1 - η)) +
            ∑ j : Fin (n + 1), shiftedChebyshevWeight (-1) (η - 4 * a / L) n j *
              (doubletRemainderPoly P η).eval (shiftedChebyshevNode (-1) (η - 4 * a / L) n j)) := by
  split_ifs with h1 h2
  · exact doublet_polynomial_quadrature_interior ha hL h1.1.le h1.2.le n hP
  · exact doublet_polynomial_quadrature_left ha hL h2 n hP
  · exact doublet_polynomial_quadrature_right ha hL
      (by by_contra hlt; exact h1 ⟨lt_of_not_ge h2, lt_of_not_ge hlt⟩) n hP

private lemma doubletRemainderPoly_one (η : ℝ) : doubletRemainderPoly 1 η = 0 := by
  simp [doubletRemainderPoly_def]

/-- Closed-form evaluation of `doubletChebyshevWeight L a 0 η` across all three branches
(`T_0 ≡ 1`). -/
theorem doubletChebyshevWeight_zero {L a : ℝ} (ha : 0 < a) (hL : 4 * a < L) (η : ℝ) :
    doubletChebyshevWeight L a 0 η =
      if -1 + 4 * a / L < η ∧ η < 1 - 4 * a / L then
        1 / (1 + η) - 1 / (1 - η)
      else if η ≤ -1 + 4 * a / L then
        L / (4 * a) - 1 / (1 - η)
      else
        -(L / (4 * a) - 1 / (1 + η)) := by
  have hLpos : 0 < L := by linarith
  have h4a : 0 < 4 * a / L := by positivity
  have h4a_lt : 4 * a / L < 1 := (div_lt_one hLpos).mpr hL
  have ha0 : a ≠ 0 := ha.ne'
  rw [doubletChebyshevWeight_def]
  simp only [Int.ofNat_zero, Polynomial.Chebyshev.T_zero, eval_one]
  split_ifs with h1 h2
  · have hq := doublet_polynomial_quadrature_interior ha hL h1.1.le h1.2.le 0 (P := 1) (by simp)
    simp only [eval_one, derivative_one, eval_zero, zero_mul, add_zero, doubletRemainderPoly_one,
      mul_zero, Finset.sum_const_zero] at hq
    have h1p : 1 + η ≠ 0 := by linarith [h1.1]
    have h1m : 1 - η ≠ 0 := by linarith [h1.2]
    rw [hq, show (-1 - η : ℝ) = -(1 + η) by ring]; field_simp; ring
  · have hq := doublet_polynomial_quadrature_left ha hL h2 0 (P := 1) (by simp)
    simp only [eval_one, derivative_one, eval_zero, zero_mul, add_zero, doubletRemainderPoly_one,
      mul_zero, Finset.sum_const_zero] at hq
    have h1m : 1 - η ≠ 0 := by linarith
    rw [hq]; field_simp
  · have hge : 1 - 4 * a / L ≤ η := by
      by_contra hlt; exact h1 ⟨lt_of_not_ge h2, lt_of_not_ge hlt⟩
    have hq := doublet_polynomial_quadrature_right ha hL hge 0 (P := 1) (by simp)
    simp only [eval_one, derivative_one, eval_zero, zero_mul, add_zero, doubletRemainderPoly_one,
      mul_zero, Finset.sum_const_zero] at hq
    have h1p : 1 + η ≠ 0 := by linarith
    rw [hq, show (-1 - η : ℝ) = -(1 + η) by ring]; field_simp; ring

/-- Exact substitution of a truncated Chebyshev expansion $\sum_{k=0}^{N-1} T_k(\eta') \mathbf{c}_k$
into the rescaled doublet singular integral (Sec. A.1.2, lines 1029--1034). -/
theorem doublet_chebyshev_expansion_integral {L a η : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hη : η ∈ Icc (-1) 1) (N : ℕ) (c : Fin N → Fin 3 → ℝ) :
    (∫ η' in rescaledFarDomain L a η,
        ((η' - η) / |η' - η| ^ 3) •
          (∑ k : Fin N, (Polynomial.Chebyshev.T ℝ k.val).eval η' • c k)) =
      ∑ k : Fin N, doubletChebyshevWeight L a k.val η • c k := by
  have hrew : (fun η' ↦ ((η' - η) / |η' - η| ^ 3) •
        (∑ k : Fin N, (Polynomial.Chebyshev.T ℝ k.val).eval η' • c k)) =
      fun η' ↦ ∑ k : Fin N,
        (((η' - η) / |η' - η| ^ 3) * (Polynomial.Chebyshev.T ℝ k.val).eval η') • c k := by
    ext η' i; simp only [Finset.smul_sum, smul_smul]
  rw [hrew, integral_finsetSum Finset.univ
    (fun k _ ↦ (integrableOn_doubletChebyshevIntegrand hL ha hη k.val).smul_const (c k))]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_smul_const, doubletChebyshevWeight_def]

/-- Unified piecewise Chebyshev quadrature theorem for the doublet singular integral across all
three branches (interior, left boundary, right boundary) for every `η ∈ [-1, 1]`. -/
theorem doublet_chebyshev_quadrature_piecewise {L a η : ℝ} (ha : 0 < a) (hL : 4 * a < L)
    (hη : η ∈ Icc (-1) 1) (N : ℕ) (c : Fin N → Fin 3 → ℝ) :
    (∫ η' in rescaledFarDomain L a η,
        ((η' - η) / |η' - η| ^ 3) •
          (∑ k : Fin N, (Polynomial.Chebyshev.T ℝ k.val).eval η' • c k)) =
      if -1 + 4 * a / L < η ∧ η < 1 - 4 * a / L then
        ∑ k : Fin N, (-(∫ η' in (-1 : ℝ)..(η - 4 * a / L),
            (Polynomial.Chebyshev.T ℝ k.val).eval η' / (η' - η) ^ 2) +
          ∫ η' in (η + 4 * a / L)..(1 : ℝ),
            (Polynomial.Chebyshev.T ℝ k.val).eval η' / (η' - η) ^ 2) • c k
      else if η ≤ -1 + 4 * a / L then
        ∑ k : Fin N, (∫ η' in (η + 4 * a / L)..(1 : ℝ),
          (Polynomial.Chebyshev.T ℝ k.val).eval η' / (η' - η) ^ 2) • c k
      else
        ∑ k : Fin N, (-(∫ η' in (-1 : ℝ)..(η - 4 * a / L),
          (Polynomial.Chebyshev.T ℝ k.val).eval η' / (η' - η) ^ 2)) • c k := by
  rw [doublet_chebyshev_expansion_integral (by linarith) ha hη N c]
  split_ifs with h1 h2
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [doubletChebyshevWeight_interior ha hL h1.1.le h1.2.le k.val]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [doubletChebyshevWeight_left ha hL h2 k.val]
  · have hge : 1 - 4 * a / L ≤ η := by
      by_contra hlt; exact h1 ⟨lt_of_not_ge h2, lt_of_not_ge hlt⟩
    exact Finset.sum_congr rfl fun k _ ↦ by rw [doubletChebyshevWeight_right ha hL hge k.val]

/-! ### 3. Near-Field Integral Split on $D^c(s)$ -/

/-- Left near-field subinterval $(\max(0, s - 2a), \min(L, s))$ for Gauss--Legendre quadrature
on $D^c(s)$ (Sec. A.1.3, lines 1037--1039). -/
def nearDomainLeft (L a s : ℝ) : Set ℝ := Ioo (max 0 (s - 2 * a)) (min L s)

/-- Definitional unfolding of `nearDomainLeft`. -/
theorem nearDomainLeft_def (L a s : ℝ) :
    nearDomainLeft L a s = Ioo (max 0 (s - 2 * a)) (min L s) := by rfl

/-- For `s ≤ L`, `nearDomainLeft L a s` simplifies to `Ioo (max 0 (s - 2 * a)) s`. -/
theorem nearDomainLeft_eq_Ioo (a : ℝ) {L s : ℝ} (hs : s ≤ L) :
    nearDomainLeft L a s = Ioo (max 0 (s - 2 * a)) s := by
  rw [nearDomainLeft_def, min_eq_right hs]

/-- Right near-field subinterval $(s, \min(L, s + 2a))$ for Gauss--Legendre quadrature on
$D^c(s)$ (Sec. A.1.3, lines 1037--1039). -/
def nearDomainRight (L a s : ℝ) : Set ℝ := Ioo s (min L (s + 2 * a))

/-- Definitional unfolding of `nearDomainRight`. -/
theorem nearDomainRight_def (L a s : ℝ) :
    nearDomainRight L a s = Ioo s (min L (s + 2 * a)) := by rfl

/-- Up to the finite set of boundary and kink points, `nearDomain L a s` equals the disjoint union
`nearDomainLeft L a s ∪ nearDomainRight L a s` when `s ∈ [0, L]`. -/
theorem nearDomain_ae_eq_union (a : ℝ) {L s : ℝ} (hs : s ∈ Icc 0 L) :
    nearDomain L a s =ᵐ[volume] nearDomainLeft L a s ∪ nearDomainRight L a s := by
  rw [ae_eq_set]
  let F : Set ℝ := {0, L, s, s - 2 * a, s + 2 * a}
  have hsub1 : nearDomain L a s \ (nearDomainLeft L a s ∪ nearDomainRight L a s) ⊆ F := by
    intro x ⟨hx_near, hx_not⟩; by_contra hxF
    simp only [F, mem_insert_iff, mem_singleton_iff, not_or] at hxF
    obtain ⟨hx0, hxL, hxs, hxl, hxr⟩ := hxF
    have hx_near' : x ∈ Icc 0 L \ farDomain L a s := by rwa [← nearDomain_def]
    have hx_Ioo : x ∈ Ioo 0 L :=
      ⟨lt_of_le_of_ne hx_near'.1.1 (Ne.symm hx0), lt_of_le_of_ne hx_near'.1.2 hxL⟩
    have habs : |x - s| ≤ 2 * a := abs_sub_le_of_mem_nearDomain hx_near hx_Ioo
    rcases lt_or_gt_of_ne hxs with hlt | hgt
    · rw [nearDomainLeft_eq_Ioo a hs.2] at hx_not
      exact hx_not (Or.inl ⟨max_lt hx_Ioo.1
        (lt_of_le_of_ne (by linarith [(abs_le.mp habs).1]) (Ne.symm hxl)), hlt⟩)
    · exact hx_not (Or.inr ⟨hgt, lt_min hx_Ioo.2
        (lt_of_le_of_ne (by linarith [(abs_le.mp habs).2]) hxr)⟩)
  have hsub2 : (nearDomainLeft L a s ∪ nearDomainRight L a s) \ nearDomain L a s ⊆ ∅ := by
    rintro x ⟨hx_u, hx_not⟩; exfalso; apply hx_not
    rw [nearDomain_def, farDomain_eq_union]
    rcases hx_u with hxL | hxR
    · rw [nearDomainLeft_eq_Ioo a hs.2] at hxL
      refine ⟨⟨(lt_of_le_of_lt (le_max_left _ _) hxL.1).le, le_trans hxL.2.le hs.2⟩, ?_⟩
      have hl : s - 2 * a < x := lt_of_le_of_lt (le_max_right _ _) hxL.1
      rintro (⟨_, h1⟩ | ⟨h2, _⟩) <;> linarith [hxL.2]
    · refine ⟨⟨le_trans hs.1 hxR.1.le, (lt_of_lt_of_le hxR.2 (min_le_left _ _)).le⟩, ?_⟩
      have hr : x < s + 2 * a := lt_of_lt_of_le hxR.2 (min_le_right _ _)
      rintro (⟨_, h1⟩ | ⟨h2, _⟩) <;> linarith [hxR.1]
  have hF : volume F = 0 := (Set.toFinite F).measure_zero volume
  exact ⟨measure_mono_null hsub1 hF, measure_mono_null hsub2 measure_empty⟩

/-- Exact splitting of the near-field integral over `nearDomain L a s` at `s` into two smooth
subinterval integrals over `[max 0 (s - 2 * a), s]` and `[s, min L (s + 2 * a)]`
(Sec. A.1.3, lines 1037--1039). -/
theorem integral_nearDomain_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc 0 L) {g : ℝ → E}
    (hg : IntegrableOn g (nearDomain L a s)) :
    (∫ s' in nearDomain L a s, g s') =
      (∫ s' in (max 0 (s - 2 * a))..s, g s') +
        ∫ s' in s..(min L (s + 2 * a)), g s' := by
  have hae := nearDomain_ae_eq_union a hs
  have hgu : IntegrableOn g (nearDomainLeft L a s ∪ nearDomainRight L a s) :=
    hg.congr_set_ae hae.symm
  have hdisj : Disjoint (nearDomainLeft L a s) (nearDomainRight L a s) := by
    rw [nearDomainLeft_eq_Ioo a hs.2, nearDomainRight_def]
    exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  rw [setIntegral_congr_set hae,
    setIntegral_union hdisj measurableSet_Ioo (hgu.mono_set subset_union_left)
      (hgu.mono_set subset_union_right),
    nearDomainLeft_eq_Ioo a hs.2, nearDomainRight_def,
    setIntegral_Ioo_eq_intervalIntegral (max_le hs.1 (by linarith)),
    setIntegral_Ioo_eq_intervalIntegral (le_min hs.2 (by linarith))]

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses Across All Three Branches -/

/-- Concrete intended-domain non-vacuity witness for both `stokesletChebyshevWeight` and
`doubletChebyshevWeight` across all three branches (interior `η = 0`, left boundary `η = -9/10`,
and right boundary `η = 9/10`) at physical parameters `L = 2`, `a = 1 / 10`. -/
theorem specialQuadrature_chebyshev_nonvacuity_witness :
    let L : ℝ := 2; let a : ℝ := 1 / 10
    let η_int : ℝ := 0; let η_left : ℝ := -9 / 10; let η_right : ℝ := 9 / 10
    0 < a ∧ 4 * a < L ∧
      (-1 + 4 * a / L < η_int ∧ η_int < 1 - 4 * a / L) ∧
      (-1 ≤ η_left ∧ η_left ≤ -1 + 4 * a / L) ∧
      (1 - 4 * a / L ≤ η_right ∧ η_right ≤ 1) ∧
      stokesletChebyshevWeight L a 0 η_int = 0 ∧
      stokesletChebyshevWeight L a 0 η_left = 17 / 10 ∧
      stokesletChebyshevWeight L a 0 η_right = -17 / 10 ∧
      doubletChebyshevWeight L a 0 η_int = 0 ∧
      doubletChebyshevWeight L a 0 η_left = 85 / 19 ∧
      doubletChebyshevWeight L a 0 η_right = -85 / 19 := by
  dsimp only
  have ha : (0 : ℝ) < 1 / 10 := by norm_num
  have hL : (4 : ℝ) * (1 / 10) < 2 := by norm_num
  have hT0 : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ (0 : ℕ)).eval x = 1 := fun x ↦ by simp
  refine ⟨ha, hL, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stokesletChebyshevWeight_interior ha hL (by norm_num) (by norm_num) 0]
    simp only [hT0, intervalIntegral.integral_const, smul_eq_mul, mul_one]; norm_num
  · rw [stokesletChebyshevWeight_left ha hL (by norm_num) 0]
    simp only [hT0, intervalIntegral.integral_const, smul_eq_mul, mul_one]; norm_num
  · rw [stokesletChebyshevWeight_right ha hL (by norm_num) 0]
    simp only [hT0, intervalIntegral.integral_const, smul_eq_mul, mul_one]; norm_num
  · rw [doubletChebyshevWeight_zero ha hL 0,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by norm_num, by norm_num⟩)]
    norm_num
  · rw [doubletChebyshevWeight_zero ha hL (-9 / 10),
      ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [h.1]),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (by norm_num))]
    norm_num
  · rw [doubletChebyshevWeight_zero ha hL (9 / 10),
      ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [h.2]),
      ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith)]
    norm_num

end Papers.arxiv_2408_15913
