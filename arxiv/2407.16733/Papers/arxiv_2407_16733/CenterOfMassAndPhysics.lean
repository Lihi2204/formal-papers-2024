module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, Marijan Markovic,
   "Conformally Natural Families of Probability Distributions on Hyperbolic Disc with a View on
   Geometric Deep Learning", arXiv:2407.16733 (v1), https://arxiv.org/abs/2407.16733. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2407_16733.ConformallyNaturalFamily
public import Papers.arxiv_2407_16733.WrappedCauchy
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace
public import TauCeti.Analysis.Complex.Conformal.Poincare.Topology

/-!
# Riemannian Center of Mass and Mathematical Physics Relations

This module formalizes the second half of Section 3 (Proposition 3.6, lines 282–294) and Section 4
(lines 411–423) of `Conf-Nat.tex` (`arXiv:2407.16733v1`):

1. **Riemannian center of mass / Karcher mean (Proposition 3.6, lines 282–293)**:
   - The Riemannian center-of-mass (Karcher mean) functional `karcherFunctional α a z` on the
     Poincaré unit disc (`karcherFunctional_def`, `karcherFunctional_nonneg`) and integrability
     of the squared hyperbolic distance against `confNatDensity α a` with respect to hyperbolic
     area (`integrableOn_karcherFunctional`).
   - Möbius covariance `karcherFunctional α a z = karcherFunctional α 0 (involutiveMoebius a z)`
     (`karcherFunctional_eq_zero_comp_involutiveMoebius`, `karcherFunctional_self_eq_zero_zero`)
     and rotational invariance at `a = 0` (`karcherFunctional_zero_mul_circle`,
     `karcherFunctional_zero_neg`).
   - Antipodal midpoint distance identities in the Poincaré disc
     (`hyperbolicDist_neg_self_eq_two_mul_zero`, `two_mul_hyperbolicDist_zero_le_add_neg`,
     `two_mul_hyperbolicDist_zero_sq_le_add_neg`,
     `two_mul_hyperbolicDist_zero_sq_lt_self_of_ne_zero`).
   - Unique minimization of `karcherFunctional α a` at `z = a` (`karcherFunctional_zero_le`,
     `karcherFunctional_zero_lt_of_ne_zero`, `karcherFunctional_self_le`,
     `karcherFunctional_self_lt_of_ne`, `isMinOn_karcherFunctional_iff_eq`).
2. **Relations with mathematical physics (Section 4, lines 411–423)**:
   - The planar Euclidean Laplacian `euclLaplacian` and hyperbolic Laplace-Beltrami operator
     `hypLaplaceBeltrami f z = (1 / 4) * (1 - ‖z‖ ^ 2) ^ 2 * euclLaplacian f z`.
   - Harmonicity of the wrapped Cauchy / Poisson kernel `a ↦ wrappedCauchyDensity a ζ` (`‖ζ‖ = 1`)
     on the open unit disc (`euclLaplacian_wrappedCauchyDensity_eq_zero`,
     `hypLaplaceBeltrami_wrappedCauchyDensity_eq_zero`).
   - Closed-form action of the hyperbolic Laplace-Beltrami operator on the kernel
     `confNatKernel α a z = ((1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ α`:
     `hypLaplaceBeltrami (confNatKernel α a) z = (α * (α - 1) * ‖involutiveMoebius a z‖ ^ 2 -
       α * (1 - ‖involutiveMoebius a z‖ ^ 2)) * confNatKernel α a z`
     (`hypLaplaceBeltrami_confNatKernel_eq`).
   - Boundary vs. interior distinction (line 415): when `‖a‖ = 1` lies on the unit circle
     (matching the boundary horocyclic Poisson-power eigenfunctions of De Micheli, Scorza, and
     Viano [20]), `‖involutiveMoebius a z‖ = 1`, so `confNatKernel α a` is an exact eigenfunction
     of `hypLaplaceBeltrami` with eigenvalue `α * (α - 1)`
     (`hypLaplaceBeltrami_confNatKernel_of_norm_eq_one`). For interior parameters `‖a‖ < 1`, the
     density `confNatDensity α a` satisfies the variable-coefficient identity
     `hypLaplaceBeltrami_confNatDensity_eq` (with value `-α * confNatDensity α a a` at `z = a`,
     `hypLaplaceBeltrami_confNatDensity_self`, and concrete witness at `α = 2, a = 0, z = 0` in
     `hypLaplaceBeltrami_confNatDensity_interior_counterexample`).
   - Coherent-state ground-state rotational symmetry (`confNatDensity_zero_circle_smul`),
     generation of `confNatDensity α a` from the ground state `a = 0` via `involutiveMoebius a`
     (`confNatDensity_eq_zero_comp_involutiveMoebius`), and the homogeneous space identification
     `Aut(𝔻) / SO(2) ≃ 𝔻` (`unitDiscAutQuotientStabilizerEquiv`).
-/

public section

namespace Papers.arxiv_2407_16733

open Complex Filter MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal Topology

/-! ### 1. Riemannian Center of Mass / Karcher Mean Functional -/

/-- The Riemannian center-of-mass (Karcher mean) functional on the hyperbolic unit disc for the
conformally natural density `confNatDensity α a`:
`J(z) = ∫ w in ball 0 1, d_hyp(z, w) ^ 2 * p(w; α, a) * τ(w)`. -/
noncomputable def karcherFunctional (α : ℝ) (a z : ℂ) : ℝ :=
  ∫ w in ball (0 : ℂ) 1,
    TauCeti.hyperbolicDist z w ^ 2 * confNatDensity α a w * hyperbolicAreaDensity w

/-- Defining formula for `karcherFunctional`. -/
theorem karcherFunctional_def (α : ℝ) (a z : ℂ) :
    karcherFunctional α a z =
      ∫ w in ball (0 : ℂ) 1,
        TauCeti.hyperbolicDist z w ^ 2 * confNatDensity α a w * hyperbolicAreaDensity w := by
  rfl

/-- For `1 < α` and `‖a‖ < 1`, the Karcher functional `karcherFunctional α a z` is everywhere
nonnegative. -/
theorem karcherFunctional_nonneg {α : ℝ} (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1) (z : ℂ) :
    0 ≤ karcherFunctional α a z := by
  rw [karcherFunctional_def]
  refine setIntegral_nonneg measurableSet_ball fun w hw ↦ ?_
  have hd : 0 ≤ TauCeti.hyperbolicDist z w ^ 2 := sq_nonneg _
  have hp : 0 ≤ confNatDensity α a w :=
    (confNatDensity_pos hα ha (mem_ball_zero_iff.mp hw)).le
  have hτ : 0 ≤ hyperbolicAreaDensity w := hyperbolicAreaDensity_nonneg w
  positivity

private theorem integrableOn_ball_one_sub_norm_sq_rpow_sub_two {β : ℝ} (hβ : 1 < β) :
    IntegrableOn (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (β - 2)) (ball (0 : ℂ) 1) := by
  refine ⟨(by fun_prop : Measurable fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (β - 2)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hEq : EqOn (fun w : ℂ ↦ ‖(1 - ‖w‖ ^ 2) ^ (β - 2)‖ₑ)
      (fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (β - 2))) (ball (0 : ℂ) 1) := by
    intro w hw
    have hpos : 0 ≤ 1 - ‖w‖ ^ 2 :=
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw)).le
    exact Real.eNorm_eq_ofReal (Real.rpow_nonneg hpos _)
  rw [setLIntegral_congr_fun measurableSet_ball hEq,
    lintegral_ball_one_sub_norm_sq_rpow_sub_two hβ]
  exact ENNReal.ofReal_lt_top

private theorem hyperbolicDist_zero_le_rpow_div {u : ℂ} (hu : ‖u‖ < 1) {δ : ℝ} (hδ : 0 < δ) :
    TauCeti.hyperbolicDist u 0 ≤
      (4 ^ δ / (2 * δ)) * (1 - ‖u‖ ^ 2) ^ (-δ) := by
  have hr0 : 0 ≤ ‖u‖ := norm_nonneg u
  have h1mr : 0 < 1 - ‖u‖ := sub_pos.mpr hu
  have h1pr : 0 < 1 + ‖u‖ := by linarith
  have h1mr2 : 0 < 1 - ‖u‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hu
  set x : ℝ := (1 + ‖u‖) / (1 - ‖u‖)
  have hx_pos : 0 < x := div_pos h1pr h1mr
  have hx_le : x ≤ 4 / (1 - ‖u‖ ^ 2) := by
    have hfac : 1 - ‖u‖ ^ 2 = (1 - ‖u‖) * (1 + ‖u‖) := by ring
    rw [div_le_div_iff₀ h1mr h1mr2, hfac]
    nlinarith
  have hlog : Real.log x ≤ x ^ δ / δ := by
    have hrpow : Real.log (x ^ δ) = δ * Real.log x := Real.log_rpow hx_pos δ
    have hle1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
    rw [le_div_iff₀ hδ, mul_comm]
    linarith
  have hxδ : x ^ δ ≤ 4 ^ δ * (1 - ‖u‖ ^ 2) ^ (-δ) := by
    calc x ^ δ
        ≤ (4 / (1 - ‖u‖ ^ 2)) ^ δ := Real.rpow_le_rpow hx_pos.le hx_le hδ.le
      _ = 4 ^ δ / (1 - ‖u‖ ^ 2) ^ δ := Real.div_rpow (by norm_num) h1mr2.le δ
      _ = 4 ^ δ * (1 - ‖u‖ ^ 2) ^ (-δ) := by
        rw [div_eq_mul_inv, Real.rpow_neg h1mr2.le]
  rw [TauCeti.hyperbolicDist_zero_right_eq_half_log hu]
  calc 1 / 2 * Real.log x
      ≤ 1 / 2 * (x ^ δ / δ) := mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ ≤ 1 / 2 * ((4 ^ δ * (1 - ‖u‖ ^ 2) ^ (-δ)) / δ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hxδ hδ.le) (by norm_num)
    _ = (4 ^ δ / (2 * δ)) * (1 - ‖u‖ ^ 2) ^ (-δ) := by ring

private theorem integrableOn_karcherFunctional_zero {α : ℝ} (hα : 1 < α) {z : ℂ} (hz : ‖z‖ < 1) :
    IntegrableOn
      (fun u : ℂ ↦ TauCeti.hyperbolicDist z u ^ 2 * confNatDensity α 0 u * hyperbolicAreaDensity u)
      (ball (0 : ℂ) 1) := by
  set δ : ℝ := (α - 1) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr hα) (by norm_num)
  set C : ℝ := (4 ^ δ / (2 * δ)) ^ 2
  have hβ : 1 < (α + 1) / 2 := by linarith
  have hint1 := integrableOn_ball_one_sub_norm_sq_rpow_sub_two hα
  have hint2 := integrableOn_ball_one_sub_norm_sq_rpow_sub_two hβ
  have hdom : IntegrableOn
      (fun u : ℂ ↦ confNatNormalizingConst α *
        (2 * TauCeti.hyperbolicDist z 0 ^ 2 * (1 - ‖u‖ ^ 2) ^ (α - 2) +
          2 * C * (1 - ‖u‖ ^ 2) ^ ((α + 1) / 2 - 2)))
      (ball (0 : ℂ) 1) :=
    ((hint1.const_mul (2 * TauCeti.hyperbolicDist z 0 ^ 2)).add
      (hint2.const_mul (2 * C))).const_mul (confNatNormalizingConst α)
  have hcont_dist : ContinuousOn (fun u : ℂ ↦ TauCeti.hyperbolicDist z u) (ball (0 : ℂ) 1) :=
    TauCeti.continuousOn_hyperbolicDist.comp (continuousOn_const.prodMk continuousOn_id)
      fun u hu ↦ ⟨mem_ball_zero_iff.mpr hz, hu⟩
  have hmeas : AEStronglyMeasurable
      (fun u : ℂ ↦ TauCeti.hyperbolicDist z u ^ 2 * confNatDensity α 0 u * hyperbolicAreaDensity u)
      (volume.restrict (ball (0 : ℂ) 1)) :=
    (((hcont_dist.pow 2).aestronglyMeasurable measurableSet_ball).mul
      (measurable_confNatDensity α 0).aestronglyMeasurable).mul
      measurable_hyperbolicAreaDensity.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_ball fun u hu ↦ ?_)
  have hun : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have h1mu : 0 < 1 - ‖u‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hun
  have hc_pos : 0 ≤ confNatNormalizingConst α := (confNatNormalizingConst_pos hα).le
  have h0lt : ‖(0 : ℂ)‖ < 1 := by norm_num
  have hnn : 0 ≤ TauCeti.hyperbolicDist z u ^ 2 * confNatDensity α 0 u *
      hyperbolicAreaDensity u := by
    have hp := (confNatDensity_pos hα h0lt hun).le
    have hτ := hyperbolicAreaDensity_nonneg u
    positivity
  rw [Real.norm_of_nonneg hnn]
  have hd_id : confNatDensity α 0 u * hyperbolicAreaDensity u =
      confNatNormalizingConst α * (1 - ‖u‖ ^ 2) ^ (α - 2) := by
    rw [confNatDensity_def, ← confNatNormalizingConst_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.one_rpow, mul_one, map_zero, zero_mul, norm_one, one_pow, div_one, mul_assoc,
      one_sub_norm_sq_rpow_mul_hyperbolicAreaDensity hun α]
  have htri : TauCeti.hyperbolicDist z u ≤
      TauCeti.hyperbolicDist z 0 + TauCeti.hyperbolicDist u 0 := by
    simpa [TauCeti.hyperbolicDist_comm 0 u] using
      TauCeti.hyperbolicDist_triangle_zero (mem_ball_zero_iff.mpr hz) hu
  have hsq : TauCeti.hyperbolicDist z u ^ 2 ≤
      2 * TauCeti.hyperbolicDist z 0 ^ 2 + 2 * TauCeti.hyperbolicDist u 0 ^ 2 := by
    have hd0 : 0 ≤ TauCeti.hyperbolicDist z u := TauCeti.hyperbolicDist_nonneg z u
    nlinarith [sq_nonneg (TauCeti.hyperbolicDist z 0 - TauCeti.hyperbolicDist u 0)]
  have hu0 : TauCeti.hyperbolicDist u 0 ≤
      (4 ^ δ / (2 * δ)) * (1 - ‖u‖ ^ 2) ^ (-δ) :=
    hyperbolicDist_zero_le_rpow_div hun hδ
  have hu0_sq : TauCeti.hyperbolicDist u 0 ^ 2 ≤ C * (1 - ‖u‖ ^ 2) ^ (-2 * δ) := by
    have hd0 : 0 ≤ TauCeti.hyperbolicDist u 0 := TauCeti.hyperbolicDist_nonneg u 0
    have hsq' : TauCeti.hyperbolicDist u 0 ^ 2 ≤
        ((4 ^ δ / (2 * δ)) * (1 - ‖u‖ ^ 2) ^ (-δ)) ^ 2 :=
      pow_le_pow_left₀ hd0 hu0 2
    refine hsq'.trans_eq ?_
    dsimp only [C]
    rw [mul_pow, ← Real.rpow_natCast ((1 - ‖u‖ ^ 2) ^ (-δ)) 2,
      ← Real.rpow_mul h1mu.le]
    ring_nf
  have hrpow_combine : (1 - ‖u‖ ^ 2) ^ (-2 * δ) * (1 - ‖u‖ ^ 2) ^ (α - 2) =
      (1 - ‖u‖ ^ 2) ^ ((α + 1) / 2 - 2) := by
    rw [← Real.rpow_add h1mu]
    congr 1
    dsimp [δ]
    ring
  calc TauCeti.hyperbolicDist z u ^ 2 * confNatDensity α 0 u * hyperbolicAreaDensity u
      = confNatNormalizingConst α *
          (TauCeti.hyperbolicDist z u ^ 2 * (1 - ‖u‖ ^ 2) ^ (α - 2)) := by
        rw [mul_assoc, hd_id]; ring
    _ ≤ confNatNormalizingConst α *
          ((2 * TauCeti.hyperbolicDist z 0 ^ 2 + 2 * TauCeti.hyperbolicDist u 0 ^ 2) *
            (1 - ‖u‖ ^ 2) ^ (α - 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc_pos
        exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg h1mu.le _)
    _ ≤ confNatNormalizingConst α *
          (2 * TauCeti.hyperbolicDist z 0 ^ 2 * (1 - ‖u‖ ^ 2) ^ (α - 2) +
            2 * C * (1 - ‖u‖ ^ 2) ^ ((α + 1) / 2 - 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc_pos
        have hterm : 2 * TauCeti.hyperbolicDist u 0 ^ 2 * (1 - ‖u‖ ^ 2) ^ (α - 2) ≤
            2 * C * (1 - ‖u‖ ^ 2) ^ ((α + 1) / 2 - 2) := by
          calc 2 * TauCeti.hyperbolicDist u 0 ^ 2 * (1 - ‖u‖ ^ 2) ^ (α - 2)
              ≤ 2 * (C * (1 - ‖u‖ ^ 2) ^ (-2 * δ)) * (1 - ‖u‖ ^ 2) ^ (α - 2) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu0_sq two_pos.le)
                  (Real.rpow_nonneg h1mu.le _)
            _ = 2 * C * ((1 - ‖u‖ ^ 2) ^ (-2 * δ) * (1 - ‖u‖ ^ 2) ^ (α - 2)) := by ring
            _ = 2 * C * (1 - ‖u‖ ^ 2) ^ ((α + 1) / 2 - 2) := by rw [hrpow_combine]
        linarith

private theorem hyperbolicDist_involutiveMoebius {a z u : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) :
    TauCeti.hyperbolicDist z (involutiveMoebius a u) =
      TauCeti.hyperbolicDist (involutiveMoebius a z) u := by
  have hau : ‖involutiveMoebius a u‖ < 1 :=
    mem_ball_zero_iff.mp (mapsTo_ball_involutiveMoebius ha (mem_ball_zero_iff.mpr hu))
  let A : Complex.UnitDisc := Complex.UnitDisc.mk a ha
  let Z : Complex.UnitDisc := Complex.UnitDisc.mk z hz
  let AU : Complex.UnitDisc := Complex.UnitDisc.mk (involutiveMoebius a u) hau
  have hiso := TauCeti.hyperbolicDist_unitDiscStandardAutomorphismEquiv (-1) A Z AU
  have hZ : (TauCeti.unitDiscStandardAutomorphismEquiv (-1) A Z : ℂ) = involutiveMoebius a z := by
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, ← involutiveMoebius_eq_neg_one_mul_div]
    rfl
  have hAU : (TauCeti.unitDiscStandardAutomorphismEquiv (-1) A AU : ℂ) = u := by
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, ← involutiveMoebius_eq_neg_one_mul_div]
    exact involutiveMoebius_involutive ha hu
  rw [hZ, hAU] at hiso
  exact hiso.symm

private theorem confNatDensity_involutiveMoebius_right (α : ℝ) {a u : ℂ}
    (ha : ‖a‖ < 1) (hu : ‖u‖ < 1) :
    confNatDensity α a (involutiveMoebius a u) = confNatDensity α 0 u := by
  have hau : ‖involutiveMoebius a u‖ < 1 :=
    mem_ball_zero_iff.mp (mapsTo_ball_involutiveMoebius ha (mem_ball_zero_iff.mpr hu))
  have h0lt : ‖(0 : ℂ)‖ < 1 := by norm_num
  rw [confNatDensity_eq_one_sub_norm_involutiveMoebius_sq_rpow α ha hau,
    involutiveMoebius_involutive ha hu,
    confNatDensity_eq_one_sub_norm_involutiveMoebius_sq_rpow α h0lt hu]
  simp [involutiveMoebius_def]

/-- **Integrability of the Karcher functional integrand.** For `1 < α`, `‖a‖ < 1`, and `‖z‖ < 1`,
`w ↦ TauCeti.hyperbolicDist z w ^ 2 * confNatDensity α a w * hyperbolicAreaDensity w` is
integrable on the open unit disc `ball (0 : ℂ) 1`. -/
theorem integrableOn_karcherFunctional {α : ℝ} (hα : 1 < α) {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    IntegrableOn
      (fun w : ℂ ↦ TauCeti.hyperbolicDist z w ^ 2 * confNatDensity α a w * hyperbolicAreaDensity w)
      (ball (0 : ℂ) 1) := by
  let A : Complex.UnitDisc := Complex.UnitDisc.mk a ha
  let g : ℂ → ℂ := fun ξ ↦ ((-1 : Circle) : ℂ) * ((ξ - a) / (1 - starRingEnd ℂ a * ξ))
  have hg_diff : ∀ u ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ g u := fun u hu ↦
    (TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula (-1) A).differentiableAt
      (isOpen_ball.mem_nhds hu)
  have hg_inj : InjOn g (ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    let Z₁ : Complex.UnitDisc := Complex.UnitDisc.mk z₁ (mem_ball_zero_iff.mp hz₁)
    let Z₂ : Complex.UnitDisc := Complex.UnitDisc.mk z₂ (mem_ball_zero_iff.mp hz₂)
    have hcoe : (TauCeti.unitDiscStandardAutomorphismEquiv (-1) A Z₁ : ℂ) =
        (TauCeti.unitDiscStandardAutomorphismEquiv (-1) A Z₂ : ℂ) := by
      simpa [g, A, Z₁, Z₂, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] using hEq
    exact congrArg (fun w : Complex.UnitDisc ↦ (w : ℂ))
      ((TauCeti.unitDiscStandardAutomorphismEquiv (-1) A).injective
        (Complex.UnitDisc.coe_injective hcoe))
  have hg_img : g '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hgu : g u = involutiveMoebius a u := (involutiveMoebius_eq_neg_one_mul_div a u).symm
      rw [hgu]
      exact mapsTo_ball_involutiveMoebius ha hu
    · intro hw
      refine ⟨involutiveMoebius a w, mapsTo_ball_involutiveMoebius ha hw, ?_⟩
      change ((-1 : Circle) : ℂ) *
          ((involutiveMoebius a w - a) / (1 - starRingEnd ℂ a * involutiveMoebius a w)) = w
      rw [← involutiveMoebius_eq_neg_one_mul_div,
        involutiveMoebius_involutive ha (mem_ball_zero_iff.mp hw)]
  rw [← hg_img,
    TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hg_diff measurableSet_ball
      hg_inj]
  have haz : ‖involutiveMoebius a z‖ < 1 :=
    mem_ball_zero_iff.mp (mapsTo_ball_involutiveMoebius ha (mem_ball_zero_iff.mpr hz))
  refine (integrableOn_karcherFunctional_zero hα haz).congr_fun (fun u hu ↦ ?_) measurableSet_ball
  have hun : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hgu : g u = involutiveMoebius a u := (involutiveMoebius_eq_neg_one_mul_div a u).symm
  have hjac : ‖deriv g u‖ ^ 2 * hyperbolicAreaDensity (g u) = hyperbolicAreaDensity u :=
    norm_deriv_sq_mul_hyperbolicAreaDensity_aut (Circle.norm_coe (-1)) ha hun
  rw [smul_eq_mul]
  calc TauCeti.hyperbolicDist (involutiveMoebius a z) u ^ 2 *
        confNatDensity α 0 u * hyperbolicAreaDensity u
      = TauCeti.hyperbolicDist z (involutiveMoebius a u) ^ 2 *
          confNatDensity α a (involutiveMoebius a u) *
          (‖deriv g u‖ ^ 2 * hyperbolicAreaDensity (g u)) := by
        rw [← hyperbolicDist_involutiveMoebius ha hz hun,
          ← confNatDensity_involutiveMoebius_right α ha hun, ← hjac]
    _ = ‖deriv g u‖ ^ 2 *
          (TauCeti.hyperbolicDist z (g u) ^ 2 * confNatDensity α a (g u) *
            hyperbolicAreaDensity (g u)) := by
        rw [hgu]; ring

/-- **Möbius covariance of the Karcher functional.** For `‖a‖ < 1` and `‖z‖ < 1`,
`karcherFunctional α a z = karcherFunctional α 0 (involutiveMoebius a z)`. -/
theorem karcherFunctional_eq_zero_comp_involutiveMoebius (α : ℝ) {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    karcherFunctional α a z = karcherFunctional α 0 (involutiveMoebius a z) := by
  rw [karcherFunctional_def, karcherFunctional_def,
    ← integral_hyperbolicArea_comp_involutiveMoebius ha
      (fun w ↦ TauCeti.hyperbolicDist z w ^ 2 * confNatDensity α a w)]
  refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
  have hun : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  rw [hyperbolicDist_involutiveMoebius ha hz hun,
    confNatDensity_involutiveMoebius_right α ha hun]

/-- Evaluating the Karcher functional at its own parameter `z = a` (`‖a‖ < 1`) yields the
origin value `karcherFunctional α 0 0`. -/
theorem karcherFunctional_self_eq_zero_zero (α : ℝ) {a : ℂ} (ha : ‖a‖ < 1) :
    karcherFunctional α a a = karcherFunctional α 0 0 := by
  rw [karcherFunctional_eq_zero_comp_involutiveMoebius α ha ha, involutiveMoebius_self]

/-- **Rotational invariance of the Karcher functional centered at the origin.** For every
`u : Circle` and `z : ℂ`, `karcherFunctional α 0 ((u : ℂ) * z) = karcherFunctional α 0 z`. -/
theorem karcherFunctional_zero_mul_circle (α : ℝ) (u : Circle) (z : ℂ) :
    karcherFunctional α 0 ((u : ℂ) * z) = karcherFunctional α 0 z := by
  rw [karcherFunctional_def, karcherFunctional_def,
    ← integral_mul_hyperbolicArea_comp_aut u 0
      (fun w ↦ TauCeti.hyperbolicDist ((u : ℂ) * z) w ^ 2 * confNatDensity α 0 w)]
  refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
  have hrot : (u : ℂ) * ((w - ((0 : Complex.UnitDisc) : ℂ)) /
      (1 - starRingEnd ℂ ((0 : Complex.UnitDisc) : ℂ) * w)) = (u : ℂ) * w := by
    simp
  rw [hrot]
  have hdist : TauCeti.hyperbolicDist ((u : ℂ) * z) ((u : ℂ) * w) =
      TauCeti.hyperbolicDist z w := by
    rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def,
      TauCeti.pseudoHyperbolicExpr_const_mul (Circle.norm_coe u)]
  have hdens : confNatDensity α 0 ((u : ℂ) * w) = confNatDensity α 0 w := by
    simp [confNatDensity_def, Circle.norm_coe]
  rw [hdist, hdens]

/-- **Reflection symmetry of the Karcher functional centered at the origin.** For every `z : ℂ`,
`karcherFunctional α 0 (-z) = karcherFunctional α 0 z`. -/
theorem karcherFunctional_zero_neg (α : ℝ) (z : ℂ) :
    karcherFunctional α 0 (-z) = karcherFunctional α 0 z := by
  simpa using karcherFunctional_zero_mul_circle α (-1 : Circle) z

/-! ### 2. Antipodal Distance Inequalities and Unique Minimizer of the Karcher Functional -/

/-- **Antipodal distance identity in the Poincaré disc.** For every `u ∈ ball (0 : ℂ) 1`, the
hyperbolic distance between `u` and `-u` is twice the hyperbolic distance from `0` to `u`. -/
theorem hyperbolicDist_neg_self_eq_two_mul_zero {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist u (-u) = 2 * TauCeti.hyperbolicDist 0 u := by
  have hun : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have h_neg : ‖-u‖ < 1 := by simpa using hun
  have hre : (u * (starRingEnd ℂ) (-u)).re = -(‖u‖ * ‖-u‖) := by
    rw [map_neg, mul_neg, Complex.neg_re, norm_neg, ← sq, ← Complex.normSq_eq_norm_sq,
      Complex.mul_conj, Complex.ofReal_re]
  have hp := (TauCeti.pseudoHyperbolicExpr_eq_add_div_one_add_mul_iff_of_norm_lt_one
    hun h_neg).mpr hre
  have huIoo : ‖u‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg u], hun⟩
  have hnegIoo : ‖-u‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg (-u)], h_neg⟩
  rw [TauCeti.hyperbolicDist_def u (-u), hp, ← Real.artanh_add huIoo hnegIoo, norm_neg,
    TauCeti.hyperbolicDist_comm 0 u, TauCeti.hyperbolicDist_zero_right]
  ring

/-- **Antipodal triangle inequality in the Poincaré disc.** For all `z, u ∈ ball (0 : ℂ) 1`,
`2 * d_hyp(0, u) ≤ d_hyp(z, u) + d_hyp(z, -u)`. -/
theorem two_mul_hyperbolicDist_zero_le_add_neg {z u : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hu : u ∈ ball (0 : ℂ) 1) :
    2 * TauCeti.hyperbolicDist 0 u ≤
      TauCeti.hyperbolicDist z u + TauCeti.hyperbolicDist z (-u) := by
  have h_neg : -u ∈ ball (0 : ℂ) 1 := by simpa using hu
  rw [← hyperbolicDist_neg_self_eq_two_mul_zero hu, TauCeti.hyperbolicDist_comm z u]
  exact TauCeti.hyperbolicDist_triangle hu h_neg hz

/-- **Squared antipodal distance inequality in the Poincaré disc.** For all
`z, u ∈ ball (0 : ℂ) 1`, `2 * d_hyp(0, u) ^ 2 ≤ d_hyp(z, u) ^ 2 + d_hyp(z, -u) ^ 2`. -/
theorem two_mul_hyperbolicDist_zero_sq_le_add_neg {z u : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hu : u ∈ ball (0 : ℂ) 1) :
    2 * TauCeti.hyperbolicDist 0 u ^ 2 ≤
      TauCeti.hyperbolicDist z u ^ 2 + TauCeti.hyperbolicDist z (-u) ^ 2 := by
  have h1 := two_mul_hyperbolicDist_zero_le_add_neg hz hu
  have h2 : 0 ≤ TauCeti.hyperbolicDist 0 u := TauCeti.hyperbolicDist_nonneg 0 u
  nlinarith [sq_nonneg (TauCeti.hyperbolicDist z u - TauCeti.hyperbolicDist z (-u))]

/-- **Strict squared antipodal distance inequality at a nonzero point.** For `z ∈ ball (0 : ℂ) 1`
with `z ≠ 0`, `2 * d_hyp(0, z) ^ 2 < d_hyp(z, z) ^ 2 + d_hyp(z, -z) ^ 2`. -/
theorem two_mul_hyperbolicDist_zero_sq_lt_self_of_ne_zero {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hne : z ≠ 0) :
    2 * TauCeti.hyperbolicDist 0 z ^ 2 <
      TauCeti.hyperbolicDist z z ^ 2 + TauCeti.hyperbolicDist z (-z) ^ 2 := by
  rw [TauCeti.hyperbolicDist_self, hyperbolicDist_neg_self_eq_two_mul_zero hz]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hne_dist : TauCeti.hyperbolicDist 0 z ≠ 0 :=
    (TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball h0 hz).not.mpr hne.symm
  have hpos : 0 < TauCeti.hyperbolicDist 0 z :=
    (TauCeti.hyperbolicDist_nonneg 0 z).lt_of_ne' hne_dist
  nlinarith

private theorem two_mul_karcherFunctional_zero_sub_eq {α : ℝ} (hα : 1 < α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    2 * (karcherFunctional α 0 z - karcherFunctional α 0 0) =
      ∫ u in ball (0 : ℂ) 1,
        (TauCeti.hyperbolicDist z u ^ 2 + TauCeti.hyperbolicDist z (-u) ^ 2 -
          2 * TauCeti.hyperbolicDist 0 u ^ 2) *
          confNatDensity α 0 u * hyperbolicAreaDensity u := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let f1 : ℂ → ℝ := fun u ↦
    TauCeti.hyperbolicDist z u ^ 2 * confNatDensity α 0 u * hyperbolicAreaDensity u
  let f2 : ℂ → ℝ := fun u ↦
    TauCeti.hyperbolicDist z (-u) ^ 2 * confNatDensity α 0 u * hyperbolicAreaDensity u
  let f0 : ℂ → ℝ := fun u ↦
    (2 * TauCeti.hyperbolicDist 0 u ^ 2) * confNatDensity α 0 u * hyperbolicAreaDensity u
  have hint_z : IntegrableOn f1 (ball (0 : ℂ) 1) :=
    integrableOn_karcherFunctional hα (by simp) hzn
  have hint_negz : IntegrableOn f2 (ball (0 : ℂ) 1) := by
    have h := integrableOn_karcherFunctional hα (a := 0) (z := -z) (by simp) (by simpa using hzn)
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_ball
    dsimp only [f2]
    have hd : TauCeti.hyperbolicDist (-z) u = TauCeti.hyperbolicDist z (-u) := by
      have h1 := TauCeti.pseudoHyperbolicExpr_const_mul (c := -1) (by simp) (-z) u
      rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def, ← h1]
      ring_nf
    rw [hd]
  have hint_0 : IntegrableOn f0 (ball (0 : ℂ) 1) := by
    have h : IntegrableOn
        (fun u : ℂ ↦ 2 * (TauCeti.hyperbolicDist 0 u ^ 2 * confNatDensity α 0 u *
          hyperbolicAreaDensity u)) (ball (0 : ℂ) 1) :=
      (integrableOn_karcherFunctional hα (a := 0) (z := 0) (by simp) (by simp)).const_mul 2
    exact h.congr_fun (fun u _ ↦ by dsimp only [f0]; ring) measurableSet_ball
  have hneg_int : karcherFunctional α 0 z = ∫ u in ball (0 : ℂ) 1, f2 u := by
    rw [karcherFunctional_def,
      ← integral_mul_hyperbolicArea_comp_aut (-1) 0
        (fun w ↦ TauCeti.hyperbolicDist z w ^ 2 * confNatDensity α 0 w)]
    refine setIntegral_congr_fun measurableSet_ball fun u _ ↦ ?_
    dsimp only [f2]
    have hrot : ((-1 : Circle) : ℂ) * ((u - ((0 : Complex.UnitDisc) : ℂ)) /
        (1 - starRingEnd ℂ ((0 : Complex.UnitDisc) : ℂ) * u)) = -u := by
      simp
    have hdens : confNatDensity α 0 (-u) = confNatDensity α 0 u := by
      simp [confNatDensity_def]
    rw [hrot, hdens]
  have h0_int : 2 * karcherFunctional α 0 0 = ∫ u in ball (0 : ℂ) 1, f0 u := by
    rw [karcherFunctional_def, ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_ball fun u _ ↦ by dsimp only [f0]; ring
  have h2z : 2 * karcherFunctional α 0 z =
      (∫ u in ball (0 : ℂ) 1, f1 u) + (∫ u in ball (0 : ℂ) 1, f2 u) := by
    rw [← hneg_int, ← karcherFunctional_def]; ring
  have hint_12 : IntegrableOn (fun u ↦ f1 u + f2 u) (ball (0 : ℂ) 1) := hint_z.add hint_negz
  rw [mul_sub, h2z, h0_int, ← MeasureTheory.integral_add hint_z hint_negz,
    ← MeasureTheory.integral_sub hint_12 hint_0]
  exact setIntegral_congr_fun measurableSet_ball fun u _ ↦ by dsimp only [f1, f2, f0]; ring

/-- For `1 < α`, the origin `0` minimizes `karcherFunctional α 0` over the open unit disc
`ball (0 : ℂ) 1`. -/
theorem karcherFunctional_zero_le {α : ℝ} (hα : 1 < α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    karcherFunctional α 0 0 ≤ karcherFunctional α 0 z := by
  suffices h : 0 ≤ 2 * (karcherFunctional α 0 z - karcherFunctional α 0 0) by linarith
  rw [two_mul_karcherFunctional_zero_sub_eq hα hz]
  refine setIntegral_nonneg measurableSet_ball fun u hu ↦ ?_
  have hd : 0 ≤ TauCeti.hyperbolicDist z u ^ 2 + TauCeti.hyperbolicDist z (-u) ^ 2 -
      2 * TauCeti.hyperbolicDist 0 u ^ 2 :=
    sub_nonneg.mpr (two_mul_hyperbolicDist_zero_sq_le_add_neg hz hu)
  have hp : 0 ≤ confNatDensity α 0 u :=
    (confNatDensity_pos hα (by simp) (mem_ball_zero_iff.mp hu)).le
  have hτ : 0 ≤ hyperbolicAreaDensity u := hyperbolicAreaDensity_nonneg u
  positivity

/-- For `1 < α` and `z ∈ ball (0 : ℂ) 1` with `z ≠ 0`, `karcherFunctional α 0 0` is strictly
smaller than `karcherFunctional α 0 z`. -/
theorem karcherFunctional_zero_lt_of_ne_zero {α : ℝ} (hα : 1 < α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hne : z ≠ 0) :
    karcherFunctional α 0 0 < karcherFunctional α 0 z := by
  suffices h : 0 < 2 * (karcherFunctional α 0 z - karcherFunctional α 0 0) by linarith
  rw [two_mul_karcherFunctional_zero_sub_eq hα hz]
  let f1 : ℂ → ℝ := fun u ↦
    TauCeti.hyperbolicDist z u ^ 2 * confNatDensity α 0 u * hyperbolicAreaDensity u
  let f2 : ℂ → ℝ := fun u ↦
    TauCeti.hyperbolicDist z (-u) ^ 2 * confNatDensity α 0 u * hyperbolicAreaDensity u
  let f0 : ℂ → ℝ := fun u ↦
    (2 * TauCeti.hyperbolicDist 0 u ^ 2) * confNatDensity α 0 u * hyperbolicAreaDensity u
  let Δ : ℂ → ℝ := fun u ↦
    (TauCeti.hyperbolicDist z u ^ 2 + TauCeti.hyperbolicDist z (-u) ^ 2 -
      2 * TauCeti.hyperbolicDist 0 u ^ 2) * confNatDensity α 0 u * hyperbolicAreaDensity u
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hint_z : IntegrableOn f1 (ball (0 : ℂ) 1) :=
    integrableOn_karcherFunctional hα (a := 0) (by simp) hzn
  have hint_negz : IntegrableOn f2 (ball (0 : ℂ) 1) := by
    have h := integrableOn_karcherFunctional hα (a := 0) (z := -z) (by simp) (by simpa using hzn)
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_ball
    dsimp only [f2]
    have hd : TauCeti.hyperbolicDist (-z) u = TauCeti.hyperbolicDist z (-u) := by
      have h1 := TauCeti.pseudoHyperbolicExpr_const_mul (c := -1) (by simp) (-z) u
      rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def, ← h1]
      ring_nf
    rw [hd]
  have hint_0 : IntegrableOn f0 (ball (0 : ℂ) 1) := by
    have h : IntegrableOn
        (fun u : ℂ ↦ 2 * (TauCeti.hyperbolicDist 0 u ^ 2 * confNatDensity α 0 u *
          hyperbolicAreaDensity u)) (ball (0 : ℂ) 1) :=
      (integrableOn_karcherFunctional hα (a := 0) (z := 0) (by simp) (by simp)).const_mul 2
    exact h.congr_fun (fun u _ ↦ by dsimp only [f0]; ring) measurableSet_ball
  have hint_12 : IntegrableOn (fun u ↦ f1 u + f2 u) (ball (0 : ℂ) 1) := hint_z.add hint_negz
  have hint_120 : IntegrableOn (fun u ↦ (f1 u + f2 u) - f0 u) (ball (0 : ℂ) 1) :=
    hint_12.sub hint_0
  have hint_Δ : IntegrableOn Δ (ball (0 : ℂ) 1) :=
    hint_120.congr_fun (fun u _ ↦ by dsimp only [f1, f2, f0, Δ]; ring) measurableSet_ball
  have hnn_Δ : 0 ≤ᵐ[volume.restrict (ball (0 : ℂ) 1)] Δ :=
    ae_restrict_of_forall_mem measurableSet_ball fun u hu ↦
      show 0 ≤ Δ u from by
        have hd := sub_nonneg.mpr (two_mul_hyperbolicDist_zero_sq_le_add_neg hz hu)
        have h0lt : ‖(0 : ℂ)‖ < 1 := by norm_num
        have hp := (confNatDensity_pos hα h0lt (mem_ball_zero_iff.mp hu)).le
        have hτ := hyperbolicAreaDensity_nonneg u
        dsimp only [Δ]
        positivity
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn_Δ hint_Δ]
  have hcont_Δ : ContinuousOn Δ (ball (0 : ℂ) 1) := by
    have hc1 : ContinuousOn (fun u : ℂ ↦ TauCeti.hyperbolicDist z u) (ball (0 : ℂ) 1) :=
      TauCeti.continuousOn_hyperbolicDist.comp (continuousOn_const.prodMk continuousOn_id)
        fun u hu ↦ ⟨hz, hu⟩
    have hc2 : ContinuousOn (fun u : ℂ ↦ TauCeti.hyperbolicDist z (-u)) (ball (0 : ℂ) 1) :=
      TauCeti.continuousOn_hyperbolicDist.comp (continuousOn_const.prodMk continuousOn_neg)
        fun u hu ↦ ⟨hz, by simpa using hu⟩
    have hc3 : ContinuousOn (fun u : ℂ ↦ TauCeti.hyperbolicDist 0 u) (ball (0 : ℂ) 1) :=
      TauCeti.continuousOn_hyperbolicDist.comp (continuousOn_const.prodMk continuousOn_id)
        fun u hu ↦ ⟨mem_ball_self zero_lt_one, hu⟩
    have hc4 : ContinuousOn (confNatDensity α 0) (ball (0 : ℂ) 1) := by
      have hEq : confNatDensity α 0 =
          fun u : ℂ ↦ ((α - 1) / Real.pi) * (1 - ‖u‖ ^ 2) ^ α := by
        ext u
        simp [confNatDensity_def]
      rw [hEq]
      refine continuousOn_const.mul ?_
      exact ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id.norm.pow 2))
        fun u _ ↦ Or.inr (zero_lt_one.trans hα).le
    have hc5 : ContinuousOn hyperbolicAreaDensity (ball (0 : ℂ) 1) := by
      have hEq : hyperbolicAreaDensity = fun u : ℂ ↦ 1 / (1 - ‖u‖ ^ 2) ^ 2 := by
        ext u; exact hyperbolicAreaDensity_def u
      rw [hEq]
      refine continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow 2)
        fun u hu ↦ pow_ne_zero 2
          (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hu)).ne'
    exact (((hc1.pow 2).add (hc2.pow 2)).sub (continuousOn_const.mul (hc3.pow 2))).mul hc4 |>.mul
      hc5
  have hpos_z : 0 < Δ z := by
    dsimp only [Δ]
    have hd := sub_pos.mpr (two_mul_hyperbolicDist_zero_sq_lt_self_of_ne_zero hz hne)
    have h0lt : ‖(0 : ℂ)‖ < 1 := by norm_num
    have hp := confNatDensity_pos hα h0lt hzn
    have hτ := hyperbolicAreaDensity_pos hzn
    positivity
  have hcontAt : ContinuousAt Δ z := hcont_Δ.continuousAt (isOpen_ball.mem_nhds hz)
  have hnhds : Function.support Δ ∩ ball (0 : ℂ) 1 ∈ 𝓝 z :=
    Filter.inter_mem (hcontAt.preimage_mem_nhds (isOpen_ne.mem_nhds hpos_z.ne'))
      (isOpen_ball.mem_nhds hz)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  exact (measure_ball_pos volume z hε).trans_le (measure_mono hsub)

/-- **Riemannian center of mass of the conformally natural family (inequality form).** For `1 < α`
and `a, z ∈ ball (0 : ℂ) 1`, `karcherFunctional α a a ≤ karcherFunctional α a z`. -/
theorem karcherFunctional_self_le {α : ℝ} (hα : 1 < α) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    karcherFunctional α a a ≤ karcherFunctional α a z := by
  have han : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [karcherFunctional_self_eq_zero_zero α han,
    karcherFunctional_eq_zero_comp_involutiveMoebius α han hzn]
  exact karcherFunctional_zero_le hα (mapsTo_ball_involutiveMoebius han hz)

/-- **Strict uniqueness of the Riemannian center of mass of the conformally natural family.** For
`1 < α` and distinct `a, z ∈ ball (0 : ℂ) 1` (`z ≠ a`),
`karcherFunctional α a a < karcherFunctional α a z`. -/
theorem karcherFunctional_self_lt_of_ne {α : ℝ} (hα : 1 < α) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) (hne : z ≠ a) :
    karcherFunctional α a a < karcherFunctional α a z := by
  have han : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [karcherFunctional_self_eq_zero_zero α han,
    karcherFunctional_eq_zero_comp_involutiveMoebius α han hzn]
  refine karcherFunctional_zero_lt_of_ne_zero hα (mapsTo_ball_involutiveMoebius han hz) ?_
  intro h0
  apply hne
  rw [← involutiveMoebius_involutive han hzn, h0, involutiveMoebius_zero_right]

/-- **Characterization of the Riemannian center of mass of `confNatDensity α a`.** For `1 < α`,
`a ∈ ball (0 : ℂ) 1`, and `z ∈ ball (0 : ℂ) 1`, `z` minimizes `karcherFunctional α a` over the
open unit disc `ball (0 : ℂ) 1` if and only if `z = a`. -/
theorem isMinOn_karcherFunctional_iff_eq {α : ℝ} (hα : 1 < α) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    (∀ w ∈ ball (0 : ℂ) 1, karcherFunctional α a z ≤ karcherFunctional α a w) ↔ z = a := by
  constructor
  · intro hmin
    by_contra hne
    exact (karcherFunctional_self_lt_of_ne hα ha hz hne).not_ge (hmin a ha)
  · rintro rfl w hw
    exact karcherFunctional_self_le hα ha hw

/-! ### 3. Section 4: Relations with Mathematical Physics -/

/-- The planar Euclidean Laplacian `Δ f(z) = ∂²f/∂x² + ∂²f/∂y²` of a real-valued function
`f : ℂ → ℝ` at `z = x + i y`. -/
noncomputable def euclLaplacian (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  deriv (fun x : ℝ ↦ deriv (fun u : ℝ ↦ f (u + z.im * Complex.I)) x) z.re +
    deriv (fun y : ℝ ↦ deriv (fun v : ℝ ↦ f (z.re + v * Complex.I)) y) z.im

/-- Defining formula for `euclLaplacian`. -/
theorem euclLaplacian_def (f : ℂ → ℝ) (z : ℂ) :
    euclLaplacian f z =
      deriv (fun x : ℝ ↦ deriv (fun u : ℝ ↦ f (u + z.im * Complex.I)) x) z.re +
        deriv (fun y : ℝ ↦ deriv (fun v : ℝ ↦ f (z.re + v * Complex.I)) y) z.im := by
  rfl

/-- The hyperbolic Laplace-Beltrami operator
`Δ_hyp f(z) = (1 / 4) * (1 - ‖z‖ ^ 2) ^ 2 * Δ f(z)` on the Poincaré unit disc. -/
noncomputable def hypLaplaceBeltrami (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ 2 * euclLaplacian f z

/-- Defining formula for `hypLaplaceBeltrami`. -/
theorem hypLaplaceBeltrami_def (f : ℂ → ℝ) (z : ℂ) :
    hypLaplaceBeltrami f z = (1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ 2 * euclLaplacian f z := by
  rfl

/-- Scalar homogeneity of `euclLaplacian`: `Δ(c * f) = c * Δ f`. -/
theorem euclLaplacian_const_mul (c : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    euclLaplacian (fun w ↦ c * f w) z = c * euclLaplacian f z := by
  simp only [euclLaplacian_def, deriv_const_mul_field']
  ring

/-- Scalar homogeneity of `hypLaplaceBeltrami`: `Δ_hyp(c * f) = c * Δ_hyp f`. -/
theorem hypLaplaceBeltrami_const_mul (c : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    hypLaplaceBeltrami (fun w ↦ c * f w) z = c * hypLaplaceBeltrami f z := by
  rw [hypLaplaceBeltrami_def, euclLaplacian_const_mul, hypLaplaceBeltrami_def]
  ring

/-- The unnormalized Poisson-power kernel
`K_{α, a}(z) = ((1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ α` on the unit disc. -/
noncomputable def confNatKernel (α : ℝ) (a z : ℂ) : ℝ :=
  ((1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2) ^ α

/-- Defining formula for `confNatKernel`. -/
theorem confNatKernel_def (α : ℝ) (a z : ℂ) :
    confNatKernel α a z = ((1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2) ^ α := by
  rfl

/-- The conformally natural density `confNatDensity α a z` factors as
`confNatNormalizingConst α * (1 - ‖a‖ ^ 2) ^ α * confNatKernel α a z`. -/
theorem confNatDensity_eq_mul_confNatKernel (α : ℝ) (a z : ℂ) :
    confNatDensity α a z =
      confNatNormalizingConst α * (1 - ‖a‖ ^ 2) ^ α * confNatKernel α a z := by
  rw [confNatDensity_def, confNatNormalizingConst_def, confNatKernel_def]

/-- For any boundary point `ζ : ℂ` on the unit circle (`‖ζ‖ = 1`), the wrapped Cauchy density
`a ↦ wrappedCauchyDensity a ζ` equals `(1 / (2π)) * confNatKernel 1 ζ a`. -/
theorem wrappedCauchyDensity_eq_div_two_pi_mul_confNatKernel {ζ : ℂ} (hζ : ‖ζ‖ = 1) (a : ℂ) :
    wrappedCauchyDensity a ζ = (1 / (2 * Real.pi)) * confNatKernel 1 ζ a := by
  rw [wrappedCauchyDensity_def, confNatKernel_def, Real.rpow_one]
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub a ζ
  rw [hζ, one_pow, sub_self, mul_zero, sub_eq_zero, norm_sub_rev a ζ] at hid
  rw [hid]

private theorem deriv_deriv_quad_div_rpow (α A B c S u₀ : ℝ)
    (hN : 0 < A - u₀ ^ 2) (hD : 0 < B - 2 * c * u₀ + S * u₀ ^ 2) :
    deriv (fun x : ℝ ↦
        deriv (fun u : ℝ ↦ ((A - u ^ 2) / (B - 2 * c * u + S * u ^ 2)) ^ α) x) u₀ =
      (((α * (α - 1) * ((-2 * u₀) * (B - 2 * c * u₀ + S * u₀ ^ 2) -
            (A - u₀ ^ 2) * (-2 * c + 2 * S * u₀)) ^ 2 +
          α * (A - u₀ ^ 2) *
            ((-2 * (B - 2 * c * u₀ + S * u₀ ^ 2) - 2 * S * (A - u₀ ^ 2)) *
              (B - 2 * c * u₀ + S * u₀ ^ 2) -
              2 * ((-2 * u₀) * (B - 2 * c * u₀ + S * u₀ ^ 2) -
                (A - u₀ ^ 2) * (-2 * c + 2 * S * u₀)) * (-2 * c + 2 * S * u₀))) /
        ((A - u₀ ^ 2) ^ 2 * (B - 2 * c * u₀ + S * u₀ ^ 2) ^ 2)) *
        ((A - u₀ ^ 2) / (B - 2 * c * u₀ + S * u₀ ^ 2)) ^ α) := by
  let N : ℝ → ℝ := fun u ↦ A - u ^ 2
  let D : ℝ → ℝ := fun u ↦ B - 2 * c * u + S * u ^ 2
  let N' : ℝ → ℝ := fun u ↦ -2 * u
  let D' : ℝ → ℝ := fun u ↦ -2 * c + 2 * S * u
  let M : ℝ → ℝ := fun u ↦ N' u * D u - N u * D' u
  have hdN : ∀ u : ℝ, HasDerivAt N (N' u) u := fun u ↦ by
    have h := (hasDerivAt_pow 2 u).const_sub A
    convert h using 1; ring
  have hdD : ∀ u : ℝ, HasDerivAt D (D' u) u := fun u ↦ by
    have h := (((hasDerivAt_id u).const_mul (2 * c)).const_sub B).add
      ((hasDerivAt_pow 2 u).const_mul S)
    convert h using 1
    · ext x; dsimp [D]
    · dsimp [D']; ring
  have hdN' : ∀ u : ℝ, HasDerivAt N' (-2) u := fun u ↦ by
    have h := (hasDerivAt_id u).const_mul (-2 : ℝ)
    convert h using 1
    · ext x; dsimp [N']
    · ring
  have hdD' : ∀ u : ℝ, HasDerivAt D' (2 * S) u := fun u ↦ by
    have h := ((hasDerivAt_id u).const_mul (2 * S)).const_add (-2 * c)
    convert h using 1
    · ext x; dsimp [D']
    · ring
  have hdM : ∀ u : ℝ, HasDerivAt M (-2 * D u - 2 * S * N u) u := fun u ↦ by
    have h := ((hdN' u).mul (hdD u)).sub ((hdN u).mul (hdD' u))
    convert h using 1
    dsimp [N, D, N', D', M]; ring
  have hdQ : ∀ u : ℝ, 0 < D u → HasDerivAt (fun t ↦ N t / D t) (M u / D u ^ 2) u :=
    fun u hDu ↦ (hdN u).div (hdD u) hDu.ne'
  have hdF : ∀ u : ℝ, 0 < N u → 0 < D u →
      HasDerivAt (fun t ↦ (N t / D t) ^ α)
        (α * (N u / D u) ^ (α - 1) * (M u / D u ^ 2)) u := by
    intro u hNu hDu
    have hQpos : 0 < N u / D u := div_pos hNu hDu
    have h := (hdQ u hDu).rpow_const (p := α) (Or.inl hQpos.ne')
    convert h using 1; ring
  have hev : (fun x : ℝ ↦ deriv (fun u : ℝ ↦ (N u / D u) ^ α) x) =ᶠ[𝓝 u₀]
      (fun x : ℝ ↦ α * (N x / D x) ^ (α - 1) * (M x / D x ^ 2)) := by
    have hopenN : IsOpen {x : ℝ | 0 < N x} := isOpen_lt continuous_const (by fun_prop)
    have hopenD : IsOpen {x : ℝ | 0 < D x} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopenN.mem_nhds hN, hopenD.mem_nhds hD] with x hxN hxD
    exact (hdF x hxN hxD).deriv
  have hQ0 : 0 < N u₀ / D u₀ := div_pos hN hD
  have hd1 : HasDerivAt (fun x : ℝ ↦ α * (N x / D x) ^ (α - 1))
      (α * ((α - 1) * (N u₀ / D u₀) ^ (α - 1 - 1) * (M u₀ / D u₀ ^ 2))) u₀ := by
    have h := ((hdQ u₀ hD).rpow_const (p := α - 1) (Or.inl hQ0.ne')).const_mul α
    convert h using 2; ring
  have hdD2 : HasDerivAt (fun x : ℝ ↦ D x ^ 2) (2 * D u₀ * D' u₀) u₀ := by
    have h := (hdD u₀).pow 2
    convert h using 1; ring
  have hd2 : HasDerivAt (fun x : ℝ ↦ M x / D x ^ 2)
      (((-2 * D u₀ - 2 * S * N u₀) * D u₀ ^ 2 - M u₀ * (2 * D u₀ * D' u₀)) /
        (D u₀ ^ 2) ^ 2) u₀ :=
    (hdM u₀).div hdD2 (pow_ne_zero 2 hD.ne')
  have hd_prod := (hd1.mul hd2).congr_of_eventuallyEq hev
  rw [hd_prod.deriv]
  have hr1 : (N u₀ / D u₀) ^ (α - 1) = (N u₀ / D u₀) ^ α / (N u₀ / D u₀) := by
    rw [Real.rpow_sub hQ0, Real.rpow_one]
  have hr2 : (N u₀ / D u₀) ^ (α - 1 - 1) = (N u₀ / D u₀) ^ α / (N u₀ / D u₀) ^ 2 := by
    have hexp : α - 1 - 1 = α - 2 := by ring
    rw [hexp, Real.rpow_sub hQ0, Real.rpow_two]
  rw [hr1, hr2]
  have hNne : N u₀ ≠ 0 := hN.ne'
  have hDne : D u₀ ≠ 0 := hD.ne'
  dsimp only [N, D, N', D', M] at hNne hDne ⊢
  field_simp [hNne, hDne]

private theorem norm_sq_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

private theorem norm_sq_one_sub_conj_mul_add_mul_I (a : ℂ) (x y : ℝ) :
    ‖1 - starRingEnd ℂ a * ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 =
      1 - 2 * a.re * x - 2 * a.im * y + (a.re ^ 2 + a.im ^ 2) * (x ^ 2 + y ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero, zero_add]
  ring

/-- **Euclidean Laplacian of the Poisson-power kernel `confNatKernel α a`.** For every `α : ℝ`,
`a : ℂ`, and `z ∈ ball (0 : ℂ) 1` with `1 - conj a * z ≠ 0`,
`euclLaplacian (confNatKernel α a) z = (4 / (1 - ‖z‖ ^ 2) ^ 2) *
  (α * (α - 1) * ‖involutiveMoebius a z‖ ^ 2 - α * (1 - ‖involutiveMoebius a z‖ ^ 2)) *
  confNatKernel α a z`. -/
theorem euclLaplacian_confNatKernel_eq (α : ℝ) (a : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    euclLaplacian (confNatKernel α a) z =
      (4 / (1 - ‖z‖ ^ 2) ^ 2) *
        (α * (α - 1) * ‖involutiveMoebius a z‖ ^ 2 -
          α * (1 - ‖involutiveMoebius a z‖ ^ 2)) *
        confNatKernel α a z := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hN_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzn
  have hD_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hz_re_im : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
  have hN_coord : 1 - ‖z‖ ^ 2 = 1 - z.re ^ 2 - z.im ^ 2 := by
    have h := norm_sq_add_mul_I z.re z.im
    rw [hz_re_im] at h
    linarith
  have hD_coord : ‖1 - starRingEnd ℂ a * z‖ ^ 2 =
      1 - 2 * a.re * z.re - 2 * a.im * z.im +
        (a.re ^ 2 + a.im ^ 2) * (z.re ^ 2 + z.im ^ 2) := by
    have h := norm_sq_one_sub_conj_mul_add_mul_I a z.re z.im
    rwa [hz_re_im] at h
  have hW_coord : ‖a - z‖ ^ 2 = (a.re - z.re) ^ 2 + (a.im - z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  let Ax : ℝ := 1 - z.im ^ 2
  let Bx : ℝ := 1 - 2 * a.im * z.im + (a.re ^ 2 + a.im ^ 2) * z.im ^ 2
  let Ay : ℝ := 1 - z.re ^ 2
  let By : ℝ := 1 - 2 * a.re * z.re + (a.re ^ 2 + a.im ^ 2) * z.re ^ 2
  let S : ℝ := a.re ^ 2 + a.im ^ 2
  have hfx : (fun u : ℝ ↦ confNatKernel α a (u + z.im * Complex.I)) =
      (fun u : ℝ ↦ ((Ax - u ^ 2) / (Bx - 2 * a.re * u + S * u ^ 2)) ^ α) := by
    ext u
    rw [confNatKernel_def, norm_sq_add_mul_I, norm_sq_one_sub_conj_mul_add_mul_I]
    dsimp only [Ax, Bx, S]
    ring_nf
  have hfy : (fun v : ℝ ↦ confNatKernel α a (z.re + v * Complex.I)) =
      (fun v : ℝ ↦ ((Ay - v ^ 2) / (By - 2 * a.im * v + S * v ^ 2)) ^ α) := by
    ext v
    rw [confNatKernel_def, norm_sq_add_mul_I, norm_sq_one_sub_conj_mul_add_mul_I]
    dsimp only [Ay, By, S]
    ring_nf
  have hNx_eq : Ax - z.re ^ 2 = 1 - ‖z‖ ^ 2 := by dsimp [Ax]; linarith [hN_coord]
  have hDx_eq : Bx - 2 * a.re * z.re + S * z.re ^ 2 = ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
    dsimp [Bx, S]; linarith [hD_coord]
  have hNy_eq : Ay - z.im ^ 2 = 1 - ‖z‖ ^ 2 := by dsimp [Ay]; linarith [hN_coord]
  have hDy_eq : By - 2 * a.im * z.im + S * z.im ^ 2 = ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
    dsimp [By, S]; linarith [hD_coord]
  rw [euclLaplacian_def, hfx, hfy,
    deriv_deriv_quad_div_rpow α Ax Bx a.re S z.re (by linarith) (by linarith),
    deriv_deriv_quad_div_rpow α Ay By a.im S z.im (by linarith) (by linarith)]
  have hK_x : ((Ax - z.re ^ 2) / (Bx - 2 * a.re * z.re + S * z.re ^ 2)) ^ α =
      confNatKernel α a z := by
    rw [hNx_eq, hDx_eq, confNatKernel_def]
  have hK_y : ((Ay - z.im ^ 2) / (By - 2 * a.im * z.im + S * z.im ^ 2)) ^ α =
      confNatKernel α a z := by
    rw [hNy_eq, hDy_eq, confNatKernel_def]
  rw [hK_x, hK_y, hNx_eq, hDx_eq, hNy_eq, hDy_eq]
  rw [involutiveMoebius_def, norm_div, div_pow]
  have hN_ne : 1 - ‖z‖ ^ 2 ≠ 0 := hN_pos.ne'
  have hD_ne : ‖1 - starRingEnd ℂ a * z‖ ≠ 0 := (norm_pos_iff.mpr hden).ne'
  field_simp [hN_ne, hD_ne]
  rw [hN_coord, hD_coord, hW_coord]
  dsimp only [Ax, Bx, Ay, By, S]
  ring

/-- **Action of the hyperbolic Laplace-Beltrami operator on the kernel `confNatKernel α a`.** For
every `α : ℝ`, `a : ℂ`, and `z ∈ ball (0 : ℂ) 1` with `1 - conj a * z ≠ 0`,
`hypLaplaceBeltrami (confNatKernel α a) z =
  (α * (α - 1) * ‖involutiveMoebius a z‖ ^ 2 - α * (1 - ‖involutiveMoebius a z‖ ^ 2)) *
  confNatKernel α a z`. -/
theorem hypLaplaceBeltrami_confNatKernel_eq (α : ℝ) (a : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    hypLaplaceBeltrami (confNatKernel α a) z =
      (α * (α - 1) * ‖involutiveMoebius a z‖ ^ 2 -
        α * (1 - ‖involutiveMoebius a z‖ ^ 2)) *
        confNatKernel α a z := by
  have hN_pos : 0 < 1 - ‖z‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hN_ne : (1 - ‖z‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hN_pos.ne'
  rw [hypLaplaceBeltrami_def, euclLaplacian_confNatKernel_eq α a hz hden]
  field_simp [hN_ne]

/-- **Boundary eigenfunction property of the Poisson-power kernel `confNatKernel α a`.** When
`‖a‖ = 1` lies on the unit circle and `z ∈ ball (0 : ℂ) 1`, `confNatKernel α a` is an exact
eigenfunction of the hyperbolic Laplace-Beltrami operator with eigenvalue `α * (α - 1)`:
`hypLaplaceBeltrami (confNatKernel α a) z = α * (α - 1) * confNatKernel α a z`. -/
theorem hypLaplaceBeltrami_confNatKernel_of_norm_eq_one (α : ℝ) {a z : ℂ}
    (ha : ‖a‖ = 1) (hz : z ∈ ball (0 : ℂ) 1) :
    hypLaplaceBeltrami (confNatKernel α a) z = α * (α - 1) * confNatKernel α a z := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 := by
    have hlt : ‖starRingEnd ℂ a * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, ha, one_mul]; exact hzn
    exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  have hnorm_moeb : ‖involutiveMoebius a z‖ = 1 := by
    rw [involutiveMoebius_def, norm_div,
      div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
    have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a
    rw [ha, one_pow, sub_self, mul_zero, sub_eq_zero, norm_sub_rev z a] at hid
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid).symm
  rw [hypLaplaceBeltrami_confNatKernel_eq α a hz hden, hnorm_moeb, one_pow, sub_self, mul_zero,
    sub_zero, mul_one]

/-- **Euclidean harmonicity of the wrapped Cauchy / Poisson kernel.** For any boundary point
`ζ : ℂ` with `‖ζ‖ = 1` and any interior point `a ∈ ball (0 : ℂ) 1`, the wrapped Cauchy density
`a ↦ wrappedCauchyDensity a ζ` has zero planar Euclidean Laplacian at `a`. -/
theorem euclLaplacian_wrappedCauchyDensity_eq_zero {ζ a : ℂ}
    (hζ : ‖ζ‖ = 1) (ha : a ∈ ball (0 : ℂ) 1) :
    euclLaplacian (fun w ↦ wrappedCauchyDensity w ζ) a = 0 := by
  have hfun : (fun w : ℂ ↦ wrappedCauchyDensity w ζ) =
      (fun w : ℂ ↦ (1 / (2 * Real.pi)) * confNatKernel 1 ζ w) := by
    ext w
    exact wrappedCauchyDensity_eq_div_two_pi_mul_confNatKernel hζ w
  have han : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hden : 1 - starRingEnd ℂ ζ * a ≠ 0 := by
    have hlt : ‖starRingEnd ℂ ζ * a‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, hζ, one_mul]; exact han
    exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  have hnorm_moeb : ‖involutiveMoebius ζ a‖ = 1 := by
    rw [involutiveMoebius_def, norm_div,
      div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
    have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub a ζ
    rw [hζ, one_pow, sub_self, mul_zero, sub_eq_zero, norm_sub_rev a ζ] at hid
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid).symm
  rw [hfun, euclLaplacian_const_mul, euclLaplacian_confNatKernel_eq 1 ζ ha hden,
    hnorm_moeb]
  ring

/-- **Hyperbolic Laplace-Beltrami harmonicity of the wrapped Cauchy / Poisson kernel.** For any
boundary point `ζ : ℂ` with `‖ζ‖ = 1` and any interior point `a ∈ ball (0 : ℂ) 1`, the wrapped
Cauchy density `a ↦ wrappedCauchyDensity a ζ` is harmonic for `hypLaplaceBeltrami`. -/
theorem hypLaplaceBeltrami_wrappedCauchyDensity_eq_zero {ζ a : ℂ}
    (hζ : ‖ζ‖ = 1) (ha : a ∈ ball (0 : ℂ) 1) :
    hypLaplaceBeltrami (fun w ↦ wrappedCauchyDensity w ζ) a = 0 := by
  rw [hypLaplaceBeltrami_def, euclLaplacian_wrappedCauchyDensity_eq_zero hζ ha, mul_zero]

/-- **Action of the hyperbolic Laplace-Beltrami operator on the conformally natural density
`confNatDensity α a` for interior parameters `‖a‖ < 1`.** For `‖a‖ < 1` and
`z ∈ ball (0 : ℂ) 1`,
`hypLaplaceBeltrami (confNatDensity α a) z =
  (α * (α - 1) * ‖involutiveMoebius a z‖ ^ 2 - α * (1 - ‖involutiveMoebius a z‖ ^ 2)) *
  confNatDensity α a z`. -/
theorem hypLaplaceBeltrami_confNatDensity_eq (α : ℝ) {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    hypLaplaceBeltrami (confNatDensity α a) z =
      (α * (α - 1) * ‖involutiveMoebius a z‖ ^ 2 -
        α * (1 - ‖involutiveMoebius a z‖ ^ 2)) *
        confNatDensity α a z := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.mp hz).le ha
  have hfun : confNatDensity α a =
      fun w ↦ (confNatNormalizingConst α * (1 - ‖a‖ ^ 2) ^ α) * confNatKernel α a w := by
    ext w
    exact confNatDensity_eq_mul_confNatKernel α a w
  rw [hfun, hypLaplaceBeltrami_const_mul, hypLaplaceBeltrami_confNatKernel_eq α a hz hden]
  ring

/-- At the modal center `z = a` (`‖a‖ < 1`), where `involutiveMoebius a a = 0`, the hyperbolic
Laplace-Beltrami operator on `confNatDensity α a` evaluates to `-α * confNatDensity α a a`. -/
theorem hypLaplaceBeltrami_confNatDensity_self (α : ℝ) {a : ℂ} (ha : ‖a‖ < 1) :
    hypLaplaceBeltrami (confNatDensity α a) a = -α * confNatDensity α a a := by
  rw [hypLaplaceBeltrami_confNatDensity_eq α ha (mem_ball_zero_iff.mpr ha),
    involutiveMoebius_self, norm_zero]
  ring

/-- **Concrete interior witness for the hyperbolic Laplace-Beltrami operator on `confNatDensity`.**
At `α = 2`, `a = 0`, and `z = 0`, `confNatDensity 2 0 0 = 1 / π`,
`hypLaplaceBeltrami (confNatDensity 2 0) 0 = -2 / π`, and
`-2 / π ≠ 2 * (2 - 1) * confNatDensity 2 0 0`. -/
theorem hypLaplaceBeltrami_confNatDensity_interior_counterexample :
    confNatDensity 2 0 0 = 1 / Real.pi ∧
      hypLaplaceBeltrami (confNatDensity 2 0) 0 = -2 / Real.pi ∧
      hypLaplaceBeltrami (confNatDensity 2 0) 0 ≠
        (2 : ℝ) * (2 - 1) * confNatDensity 2 0 0 := by
  have hp0 : confNatDensity 2 0 0 = 1 / Real.pi := by
    simp [confNatDensity_def]
    ring
  have hlap : hypLaplaceBeltrami (confNatDensity 2 0) 0 = -2 / Real.pi := by
    rw [hypLaplaceBeltrami_confNatDensity_self 2 (by simp), hp0]
    ring
  refine ⟨hp0, hlap, ?_⟩
  rw [hlap, hp0]
  intro h
  have hpi : 0 < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
  have h1 : (-2 : ℝ) * (1 / Real.pi) = 2 * (1 / Real.pi) := by linear_combination h
  nlinarith

/-! ### 4. Coherent-State Ground-State Symmetry and Homogeneous Space `Aut(𝔻) / SO(2) ≃ 𝔻` -/

/-- **Rotational invariance of the coherent-state ground state (`a = 0`).** For every `u : Circle`,
`α : ℝ`, and `z : ℂ`, `confNatDensity α 0 ((u : ℂ) * z) = confNatDensity α 0 z`. -/
theorem confNatDensity_zero_circle_smul (α : ℝ) (u : Circle) (z : ℂ) :
    confNatDensity α 0 ((u : ℂ) * z) = confNatDensity α 0 z := by
  simp [confNatDensity_def, Circle.norm_coe]

/-- **Generation of the coherent-state density family from the ground state (`a = 0`).** For
`‖a‖ < 1` and `‖z‖ < 1`, `confNatDensity α a z = confNatDensity α 0 (involutiveMoebius a z)`. -/
theorem confNatDensity_eq_zero_comp_involutiveMoebius (α : ℝ) {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    confNatDensity α a z = confNatDensity α 0 (involutiveMoebius a z) := by
  rw [confNatDensity_eq_one_sub_norm_involutiveMoebius_sq_rpow α ha hz,
    confNatDensity_def, confNatNormalizingConst_def]
  simp

/-- **Homogeneous space identification `Aut(𝔻) / Stab(0) ≃ 𝔻`.** The quotient of the disc
automorphism group `TauCeti.unitDiscAut` by the stabilizer of the origin is canonically equivalent
to the open unit disc `Complex.UnitDisc`. -/
noncomputable def unitDiscAutQuotientStabilizerEquiv :
    TauCeti.unitDiscAut ⧸ MulAction.stabilizer TauCeti.unitDiscAut (0 : Complex.UnitDisc) ≃
      Complex.UnitDisc :=
  (MulAction.orbitEquivQuotientStabilizer TauCeti.unitDiscAut (0 : Complex.UnitDisc)).symm.trans
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, by rw [MulAction.orbit_eq_univ]; trivial⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Under `unitDiscAutQuotientStabilizerEquiv`, the coset of `g : TauCeti.unitDiscAut` maps to
`g • (0 : Complex.UnitDisc)`. -/
@[simp]
theorem unitDiscAutQuotientStabilizerEquiv_coe_apply (g : TauCeti.unitDiscAut) :
    unitDiscAutQuotientStabilizerEquiv
        (g : TauCeti.unitDiscAut ⧸
          MulAction.stabilizer TauCeti.unitDiscAut (0 : Complex.UnitDisc)) =
      g • (0 : Complex.UnitDisc) := by
  simp [unitDiscAutQuotientStabilizerEquiv]

/-- The stabilizer of the origin `(0 : Complex.UnitDisc)` in `TauCeti.unitDiscAut` is the rotation
subgroup `TauCeti.unitDiscRotation.subgroupOf TauCeti.unitDiscAut`. -/
theorem stabilizer_unitDiscAut_zero_eq_rotation :
    MulAction.stabilizer TauCeti.unitDiscAut (0 : Complex.UnitDisc) =
      TauCeti.unitDiscRotation.subgroupOf TauCeti.unitDiscAut :=
  TauCeti.stabilizer_zero_eq_unitDiscRotation_subgroupOf

end Papers.arxiv_2407_16733

end
