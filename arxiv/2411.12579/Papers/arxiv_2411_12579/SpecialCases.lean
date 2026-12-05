module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Defant, Daniel Galicer, Martín
   Mansilla, Mieczysław Mastyło, Santiago Muro, "Ryll-Wojtaszczyk Formulas for bihomogeneous
   polynomials on the sphere", arXiv:2411.12579 (v2), https://arxiv.org/abs/2411.12579v2, DOI:
   https://doi.org/10.1016/j.jfa.2026.111360. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12579.AsymptoticPrelims
public import Papers.arxiv_2411_12579.IntegralFormulas

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Cases of Complex Spherical Projection Constants (`q = 1`, `S³`, and `(1, 1)`)

Formalizes under standard Lean axioms the explicit evaluations and asymptotic estimates for the
`q = 1` specialization in Section 6.3 of `arXiv:2411.12579v2`:

1. **Shifted degree-one Jacobi identity**: exact affine formulas for `P₁^{(α, β)}(2 t - 1)`.
2. **Asymptotic `liminf` and `limsup` bounds for `q = 1` (`n ≥ 2`)**: explicit boundedness and
   coboundedness guarantees together with two-sided asymptotic bounds as `p → ∞` for both
   `λ(ℋ_{p, 1}(S^{2n-1}))` and `λ(𝔓_{p, 1}(S^{2n-1}))`.
3. **Closed-form `q = 1` formulas and limits on `S³ ⊂ ℂ²` (`n = 2`, `p ≥ 2`)**: exact rational-power
   expressions for `λ(ℋ_{p, 1}(S³))` and `λ(𝔓_{p, 1}(S³))` and their `p → ∞` limits
   `8 / √e - 2` and `8 / e`.
4. **Closed-form `(1, 1)` formulas in arbitrary dimension (`n ≥ 2`)**: exact evaluations
   `λ(ℋ_{1, 1}(S^{2n-1})) = 2 (n + 1) (1 - 1 / n)^n` and
   `λ(𝔓_{1, 1}(S^{2n-1})) = 2 (n + 1) (1 - 1 / (n + 1))^n - 1`.

## Main declarations

* `Papers.arxiv_2411_12579.jacobiPoly_one_two_mul_sub_one`,
  `Papers.arxiv_2411_12579.jacobiPoly_one_two_mul_sub_one_eq_sub`
* `Papers.arxiv_2411_12579.isBoundedUnder_projectionConstant_biharmonicSphere_one`,
  `Papers.arxiv_2411_12579.liminf_limsup_projectionConstant_biharmonicSphere_one`,
  `Papers.arxiv_2411_12579.isBoundedUnder_projectionConstant_bihomogeneousSphere_one`,
  `Papers.arxiv_2411_12579.liminf_limsup_projectionConstant_bihomogeneousSphere_one`
* `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_two_one`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_two_one`,
  `Papers.arxiv_2411_12579.tendsto_projectionConstant_biharmonicSphere_two_one`,
  `Papers.arxiv_2411_12579.tendsto_projectionConstant_bihomogeneousSphere_two_one`
* `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_one_one`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_one_one`

## Source correspondence

All references are to `JFA_revised__1_.tex` (`arXiv:2411.12579v2`):
* Equations (25)–(26): `jacobiPoly_one_two_mul_sub_one`,
  `jacobiPoly_one_two_mul_sub_one_eq_sub`
* Proposition 6.6: `isBoundedUnder_projectionConstant_biharmonicSphere_one`,
  `liminf_limsup_projectionConstant_biharmonicSphere_one`,
  `isBoundedUnder_projectionConstant_bihomogeneousSphere_one`,
  `liminf_limsup_projectionConstant_bihomogeneousSphere_one`
* Proposition 6.7: `projectionConstant_biharmonicSphere_two_one`,
  `projectionConstant_bihomogeneousSphere_two_one`,
  `tendsto_projectionConstant_biharmonicSphere_two_one`,
  `tendsto_projectionConstant_bihomogeneousSphere_two_one`
* Proposition 6.8: `projectionConstant_biharmonicSphere_one_one`,
  `projectionConstant_bihomogeneousSphere_one_one`
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2411_12579

/-! ### Section 1: Shifted degree-one Jacobi polynomial formulas -/

section DegreeOneJacobi

/-- Explicit affine formula for the degree-one real Jacobi polynomial at `2 * t - 1`:
`P₁^{(α, β)}(2 * t - 1) = -(1 + β) + (α + β + 2) * t`. -/
theorem jacobiPoly_one_two_mul_sub_one (α β t : ℝ) :
    (Polynomial.jacobiPoly ℝ α β 1).eval (2 * t - 1) = -(1 + β) + (α + β + 2) * t := by
  rw [Polynomial.jacobiPoly_one]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Expansion of `P₁^{(α, β)}(2 * t - 1)` around `t = 1`:
`P₁^{(α, β)}(2 * t - 1) = (α + 1) - (α + β + 2) * (1 - t)`. -/
theorem jacobiPoly_one_two_mul_sub_one_eq_sub (α β t : ℝ) :
    (Polynomial.jacobiPoly ℝ α β 1).eval (2 * t - 1) = (α + 1) - (α + β + 2) * (1 - t) := by
  rw [jacobiPoly_one_two_mul_sub_one]; ring

end DegreeOneJacobi

/-! ### Section 2: Asymptotic `liminf` and `limsup` estimates for `q = 1` (`n ≥ 2`) -/

section AsymptoticBoundsQOne

private lemma continuous_rpow_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun t : ℝ ↦ t ^ r) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · exact continuous_const.congr fun t ↦ (Real.rpow_zero t).symm
  · exact continuous_id.rpow_const fun _ ↦ Or.inr hpos.le

private lemma gamma_nat_eq_sub_one_mul_gamma {n : ℕ} (hn : 2 ≤ n) :
    Real.Gamma (n : ℝ) = ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simpa [sub_add_cancel] using Real.Gamma_add_one (by linarith : (n : ℝ) - 1 ≠ 0)

private lemma tendsto_add_div_add_nat (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun p : ℕ ↦ ((p : ℝ) + a) / ((p : ℝ) + b)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun p : ℕ ↦ 1 + a * (p : ℝ)⁻¹) atTop (𝓝 (1 + a * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hden : Tendsto (fun p : ℕ ↦ 1 + b * (p : ℝ)⁻¹) atTop (𝓝 (1 + b * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  rw [mul_zero, add_zero] at hnum hden
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpb : (p : ℝ) + b ≠ 0 := by linarith
  simp only [Pi.div_apply]; field_simp [hp0.ne', hpb]

private lemma sandwich_isBoundedUnder_and_liminf_limsup {u L U : ℕ → ℝ} {a b : ℝ}
    (hL : Tendsto L atTop (𝓝 a)) (hU : Tendsto U atTop (𝓝 b))
    (hlu : ∀ᶠ p in atTop, L p ≤ u p ∧ u p ≤ U p) :
    (IsBoundedUnder (· ≤ ·) atTop u ∧ IsCoboundedUnder (· ≤ ·) atTop u ∧
      IsBoundedUnder (· ≥ ·) atTop u ∧ IsCoboundedUnder (· ≥ ·) atTop u) ∧
    (a ≤ Filter.liminf u atTop ∧ Filter.liminf u atTop ≤ Filter.limsup u atTop ∧
      Filter.limsup u atTop ≤ b) := by
  have hIcc : ∀ᶠ p in atTop, a - 1 ≤ u p ∧ u p ≤ b + 1 := by
    filter_upwards [hL.eventually (Ici_mem_nhds (by linarith : a - 1 < a)),
      hU.eventually (Iic_mem_nhds (by linarith : b < b + 1)), hlu] with _ hpL hpU hp
    exact ⟨hpL.trans hp.1, hp.2.trans hpU⟩
  have hb_le := isBoundedUnder_of_eventually_le (hIcc.mono fun _ h ↦ h.2)
  have hb_ge := isBoundedUnder_of_eventually_ge (hIcc.mono fun _ h ↦ h.1)
  refine ⟨⟨hb_le, hb_ge.isCoboundedUnder_le, hb_ge, hb_le.isCoboundedUnder_ge⟩,
    ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, Filter.liminf_le_limsup hb_le hb_ge,
      le_of_forall_pos_le_add fun ε hε ↦ ?_⟩⟩
  · have hev : ∀ᶠ p in atTop, a - ε ≤ u p := by
      filter_upwards [hL.eventually (Ici_mem_nhds (by linarith : a - ε < a)), hlu] with _ hpL hp
      exact hpL.trans hp.1
    linarith [Filter.le_liminf_of_le hb_le.isCoboundedUnder_ge hev]
  · have hev : ∀ᶠ p in atTop, u p ≤ b + ε := by
      filter_upwards [hU.eventually (Iic_mem_nhds (by linarith : b < b + ε)), hlu] with _ hpU hp
      exact hp.2.trans hpU
    exact Filter.limsup_le_of_le hb_ge.isCoboundedUnder_le hev

private noncomputable def gammaRatioSeq (A : ℝ) (p : ℕ) : ℝ :=
  (Real.Gamma ((p : ℝ) + A) / Real.Gamma ((p : ℝ) + 1)) *
    (Real.Gamma ((p : ℝ) / 2 + 1 / 2) / Real.Gamma ((p : ℝ) / 2 + (A - 1 / 2)))

private lemma tendsto_gammaRatioSeq (A : ℝ) :
    Tendsto (gammaRatioSeq A) atTop (𝓝 ((2 : ℝ) ^ (A - 1))) := by
  have hprod := (tendsto_gamma_nat_add_div_gamma_nat_add_mul_rpow A 1).mul
    (tendsto_gamma_half_ratio (1 / 2) (A - 1 / 2))
  rw [one_mul, show A - 1 / 2 - 1 / 2 = A - 1 by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  dsimp only [gammaRatioSeq]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpow : ((p : ℝ) ^ (A - 1) * (p : ℝ) ^ (1 / 2 - (A - 1 / 2)))⁻¹ = 1 := by
    rw [← Real.rpow_add hp0, show A - 1 + (1 / 2 - (A - 1 / 2)) = 0 by ring,
      Real.rpow_zero, inv_one]
  calc (Real.Gamma ((p : ℝ) + A) / (Real.Gamma ((p : ℝ) + 1) * (p : ℝ) ^ (A - 1))) *
        (Real.Gamma ((p : ℝ) / 2 + 1 / 2) /
          (Real.Gamma ((p : ℝ) / 2 + (A - 1 / 2)) * (p : ℝ) ^ (1 / 2 - (A - 1 / 2)))) =
      (Real.Gamma ((p : ℝ) + A) / Real.Gamma ((p : ℝ) + 1)) *
        (Real.Gamma ((p : ℝ) / 2 + 1 / 2) / Real.Gamma ((p : ℝ) / 2 + (A - 1 / 2))) *
        ((p : ℝ) ^ (A - 1) * (p : ℝ) ^ (1 / 2 - (A - 1 / 2)))⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hpow, mul_one]

private lemma rpow_two_sub_one_and_add_one {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) - 1) = (2 : ℝ) ^ (n - 1) ∧
      (2 : ℝ) ^ (((n : ℝ) + 1) - 1) = 2 * (2 : ℝ) ^ (n - 1) := by
  constructor
  · rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one],
      Real.rpow_natCast]
  · rw [add_sub_cancel_right, show (n : ℝ) = ((n - 1 + 1 : ℕ) : ℝ) by congr 1; omega,
      Real.rpow_natCast, pow_succ, mul_comm]

private lemma integral_abs_sub_sandwich {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    B * (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) * t ^ r) -
        A * (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ r) ≤
      (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ r * |A - B * (1 - t)|) ∧
    (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ r * |A - B * (1 - t)|) ≤
      A * (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ r) +
        B * (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) * t ^ r) := by
  have htr : Continuous (fun t : ℝ ↦ t ^ r) := continuous_rpow_of_nonneg hr
  have hint0 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (n - 2) * t ^ r) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow (n - 2)).mul htr).intervalIntegrable 0 1
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (n - 1) * t ^ r) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow (n - 1)).mul htr).intervalIntegrable 0 1
  have hintJ : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ (n - 2) * t ^ r * |A - B * (1 - t)|) volume 0 1 :=
    ((((continuous_const.sub continuous_id).pow (n - 2)).mul htr).mul
      (continuous_abs.comp (continuous_const.sub
        (continuous_const.mul (continuous_const.sub continuous_id))))).intervalIntegrable 0 1
  have hpow : ∀ t : ℝ, (1 - t) ^ (n - 2) * (1 - t) = (1 - t) ^ (n - 1) := fun t ↦ by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  constructor
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint1.const_mul B) (hint0.const_mul A)]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hint1.const_mul B).sub (hint0.const_mul A)) hintJ fun t ht ↦ ?_
    have hw : 0 ≤ (1 - t) ^ (n - 2) * t ^ r :=
      mul_nonneg (pow_nonneg (by linarith [ht.2]) _) (Real.rpow_nonneg ht.1 r)
    have habs : B * (1 - t) - A ≤ |A - B * (1 - t)| := by rw [abs_sub_comm]; exact le_abs_self _
    have hmul := mul_le_mul_of_nonneg_left habs hw
    have hlhs : B * ((1 - t) ^ (n - 1) * t ^ r) - A * ((1 - t) ^ (n - 2) * t ^ r) =
        (1 - t) ^ (n - 2) * t ^ r * (B * (1 - t) - A) := by rw [← hpow]; ring
    linarith
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint0.const_mul A) (hint1.const_mul B)]
    refine intervalIntegral.integral_mono_on zero_le_one hintJ
      ((hint0.const_mul A).add (hint1.const_mul B)) fun t ht ↦ ?_
    have hw : 0 ≤ (1 - t) ^ (n - 2) * t ^ r :=
      mul_nonneg (pow_nonneg (by linarith [ht.2]) _) (Real.rpow_nonneg ht.1 r)
    have hB1 : 0 ≤ B * (1 - t) := mul_nonneg hB (by linarith [ht.2])
    have habs : |A - B * (1 - t)| ≤ A + B * (1 - t) := by
      simpa [abs_of_nonneg hA, abs_of_nonneg hB1] using abs_sub A (B * (1 - t))
    have hmul := mul_le_mul_of_nonneg_left habs hw
    have hrhs : A * ((1 - t) ^ (n - 2) * t ^ r) + B * ((1 - t) ^ (n - 1) * t ^ r) =
        (1 - t) ^ (n - 2) * t ^ r * (A + B * (1 - t)) := by rw [← hpow]; ring
    linarith

private lemma gamma_prefactor_mul_beta_integrals {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) :
    let cP := Real.Gamma ((p : ℝ) + n) / (Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((p : ℝ) + 1))
    cP * (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ (((p : ℝ) - 1) / 2)) = gammaRatioSeq n p ∧
    cP * (((p : ℝ) + n) * (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) * t ^ (((p : ℝ) - 1) / 2))) =
      ((n : ℝ) - 1) * gammaRatioSeq ((n : ℝ) + 1) p := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hr : -1 < ((p : ℝ) - 1) / 2 := by linarith
  have hGnm1 : Real.Gamma ((n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGp1 : Real.Gamma ((p : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGpn2 : ((p : ℝ) + n) * Real.Gamma ((p : ℝ) + n) =
      Real.Gamma ((p : ℝ) + ((n : ℝ) + 1)) := by
    simpa [add_assoc] using (Real.Gamma_add_one (by linarith : (p : ℝ) + n ≠ 0)).symm
  dsimp only [gammaRatioSeq]
  rw [integral_one_sub_pow_mul_rpow_eq_gamma (n - 2) hr,
    integral_one_sub_pow_mul_rpow_eq_gamma (n - 1) hr,
    Nat.cast_sub hn, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    show (n : ℝ) - 2 + 1 = (n : ℝ) - 1 by ring, show (n : ℝ) - 1 + 1 = (n : ℝ) by ring,
    show ((p : ℝ) - 1) / 2 + 1 = (p : ℝ) / 2 + 1 / 2 by ring,
    show (n : ℝ) - 2 + ((p : ℝ) - 1) / 2 + 2 = (p : ℝ) / 2 + ((n : ℝ) - 1 / 2) by ring,
    show (n : ℝ) - 1 + ((p : ℝ) - 1) / 2 + 2 = (p : ℝ) / 2 + ((n : ℝ) + 1 - 1 / 2) by ring,
    gamma_nat_eq_sub_one_mul_gamma hn, ← hGpn2]
  constructor <;> field_simp [hGnm1, hGp1]

private lemma biharmonic_q_one_all {n : ℕ} (hn : 2 ≤ n) :
    let u : ℕ → ℝ := fun p ↦
      (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p 1)).toReal
    (IsBoundedUnder (· ≤ ·) atTop u ∧ IsCoboundedUnder (· ≤ ·) atTop u ∧
      IsBoundedUnder (· ≥ ·) atTop u ∧ IsCoboundedUnder (· ≥ ·) atTop u) ∧
    (((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) ≤ Filter.liminf u atTop ∧
      Filter.liminf u atTop ≤ Filter.limsup u atTop ∧
      Filter.limsup u atTop ≤ 3 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1)) := by
  let T₀ : ℕ → ℝ := fun p ↦
    ((n : ℝ) - 1) * (((p : ℝ) + n) / ((p : ℝ) + (n - 1 : ℝ))) * gammaRatioSeq n p
  let T₁ : ℕ → ℝ := fun p ↦ ((n : ℝ) - 1) * gammaRatioSeq ((n : ℝ) + 1) p
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hpow2, hpow2'⟩ := rpow_two_sub_one_and_add_one hn
  have hT₀ : Tendsto T₀ atTop (𝓝 (((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1))) := by
    have h := ((tendsto_add_div_add_nat n (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)).const_mul
      ((n : ℝ) - 1)).mul (tendsto_gammaRatioSeq n)
    rwa [mul_one, hpow2] at h
  have hT₁ : Tendsto T₁ atTop (𝓝 (2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1))) := by
    have h := (tendsto_gammaRatioSeq ((n : ℝ) + 1)).const_mul ((n : ℝ) - 1)
    rwa [hpow2', show ((n : ℝ) - 1) * (2 * (2 : ℝ) ^ (n - 1)) =
      2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) by ring] at h
  have hL : Tendsto (fun p ↦ T₁ p - T₀ p) atTop (𝓝 (((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1))) := by
    simpa [show 2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) - ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) =
      ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) by ring] using hT₁.sub hT₀
  have hU : Tendsto (fun p ↦ T₀ p + T₁ p) atTop (𝓝 (3 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1))) := by
    simpa [show ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) + 2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) =
      3 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) by ring] using hT₀.add hT₁
  refine sandwich_isBoundedUnder_and_liminf_limsup hL hU ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [projectionConstant_biharmonicSphere_eq_integral_zero_one hn p 1, jacobiPrefactor_def,
    max_eq_left hp, min_eq_right hp, show Int.natAbs ((p : ℤ) - ((1 : ℕ) : ℤ)) = p - 1 by omega,
    Nat.cast_sub hp, Nat.cast_one, Nat.cast_sub hn, Nat.cast_ofNat,
    show (∫ t in (0 : ℝ)..1,
        (1 - t) ^ (n - 2) * t ^ (((p : ℝ) - 1) / 2) *
          |(Polynomial.jacobiPoly ℝ ((n : ℝ) - 2) ((p : ℝ) - 1) 1).eval (2 * t - 1)|) =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ (((p : ℝ) - 1) / 2) *
        |((n : ℝ) - 1) - ((p : ℝ) + n - 1) * (1 - t)| from
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [jacobiPoly_one_two_mul_sub_one_eq_sub]; congr 2; ring]
  let cP := Real.Gamma ((p : ℝ) + n) / (Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((p : ℝ) + 1))
  have hpnm1 : (p : ℝ) + n - 1 ≠ 0 := by linarith
  have hc_eq : ((n + p + 1 - 1 : ℕ) : ℝ) * Real.Gamma ((n + p - 1 : ℕ) : ℝ) /
      (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + p : ℕ) : ℝ)) =
      (((p : ℝ) + n) / ((p : ℝ) + n - 1)) * cP := by
    have hGpn1 : ((p : ℝ) + n - 1) * Real.Gamma ((p : ℝ) + n - 1) = Real.Gamma ((p : ℝ) + n) := by
      simpa [sub_add_cancel] using (Real.Gamma_add_one hpnm1).symm
    have hGnm1 : Real.Gamma ((n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGp1 : Real.Gamma ((p : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    dsimp only [cP]
    rw [Nat.cast_sub (by omega : 1 ≤ n + p), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    rw [show (n : ℝ) + (p : ℝ) - 1 = (p : ℝ) + n - 1 by ring,
      show (1 : ℝ) + (p : ℝ) = (p : ℝ) + 1 by ring, ← hGpn1]
    field_simp [hpnm1, hGnm1, hGp1]; ring
  rw [hc_eq]
  have hc_nn : 0 ≤ (((p : ℝ) + n) / ((p : ℝ) + n - 1)) * cP :=
    mul_nonneg (div_nonneg (by linarith) (by linarith))
      (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le))
  obtain ⟨hb0, hb1⟩ := integral_abs_sub_sandwich hn (r := ((p : ℝ) - 1) / 2)
    (A := (n : ℝ) - 1) (B := (p : ℝ) + n - 1) (by linarith) (by linarith) (by linarith)
  obtain ⟨hg0, hg1⟩ := gamma_prefactor_mul_beta_integrals hn hp
  have h0 : (((p : ℝ) + n) / ((p : ℝ) + n - 1)) * cP *
      (((n : ℝ) - 1) * (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ (((p : ℝ) - 1) / 2))) =
      T₀ p := by
    dsimp only [T₀]
    rw [show (p : ℝ) + ((n : ℝ) - 1) = (p : ℝ) + n - 1 by ring]
    linear_combination ((n : ℝ) - 1) * (((p : ℝ) + n) / ((p : ℝ) + n - 1)) * hg0
  have h1 : (((p : ℝ) + n) / ((p : ℝ) + n - 1)) * cP *
      (((p : ℝ) + n - 1) * (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) * t ^ (((p : ℝ) - 1) / 2))) =
      T₁ p := by
    have hmul : (((p : ℝ) + n) / ((p : ℝ) + n - 1)) * ((p : ℝ) + n - 1) = (p : ℝ) + n :=
      div_mul_cancel₀ _ hpnm1
    dsimp only [T₁, cP] at hg1 ⊢
    linear_combination cP * (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) * t ^ (((p : ℝ) - 1) / 2)) *
      hmul + hg1
  have hlow := mul_le_mul_of_nonneg_left hb0 hc_nn
  have hhigh := mul_le_mul_of_nonneg_left hb1 hc_nn
  rw [mul_sub, h1, h0] at hlow; rw [mul_add, h0, h1] at hhigh
  exact ⟨hlow, hhigh⟩

private lemma bihomogeneous_q_one_all {n : ℕ} (hn : 2 ≤ n) :
    let u : ℕ → ℝ := fun p ↦
      (NormedSpace.projectionConstant ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p 1)).toReal
    (IsBoundedUnder (· ≤ ·) atTop u ∧ IsCoboundedUnder (· ≤ ·) atTop u ∧
      IsBoundedUnder (· ≥ ·) atTop u ∧ IsCoboundedUnder (· ≥ ·) atTop u) ∧
    (((n : ℝ) - 2) * (2 : ℝ) ^ (n - 1) ≤ Filter.liminf u atTop ∧
      Filter.liminf u atTop ≤ Filter.limsup u atTop ∧
      Filter.limsup u atTop ≤ (3 * (n : ℝ) - 2) * (2 : ℝ) ^ (n - 1)) := by
  let T₀ : ℕ → ℝ := fun p ↦ (n : ℝ) * gammaRatioSeq n p
  let T₁ : ℕ → ℝ := fun p ↦ ((n : ℝ) - 1) * gammaRatioSeq ((n : ℝ) + 1) p
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hpow2, hpow2'⟩ := rpow_two_sub_one_and_add_one hn
  have hT₀ : Tendsto T₀ atTop (𝓝 ((n : ℝ) * (2 : ℝ) ^ (n - 1))) := by
    have h := (tendsto_gammaRatioSeq n).const_mul (n : ℝ); rwa [hpow2] at h
  have hT₁ : Tendsto T₁ atTop (𝓝 (2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1))) := by
    have h := (tendsto_gammaRatioSeq ((n : ℝ) + 1)).const_mul ((n : ℝ) - 1)
    rwa [hpow2', show ((n : ℝ) - 1) * (2 * (2 : ℝ) ^ (n - 1)) =
      2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) by ring] at h
  have hL : Tendsto (fun p ↦ T₁ p - T₀ p) atTop (𝓝 (((n : ℝ) - 2) * (2 : ℝ) ^ (n - 1))) := by
    simpa [show 2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) - (n : ℝ) * (2 : ℝ) ^ (n - 1) =
      ((n : ℝ) - 2) * (2 : ℝ) ^ (n - 1) by ring] using hT₁.sub hT₀
  have hU : Tendsto (fun p ↦ T₀ p + T₁ p) atTop (𝓝 ((3 * (n : ℝ) - 2) * (2 : ℝ) ^ (n - 1))) := by
    simpa [show (n : ℝ) * (2 : ℝ) ^ (n - 1) + 2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) =
      (3 * (n : ℝ) - 2) * (2 : ℝ) ^ (n - 1) by ring] using hT₀.add hT₁
  refine sandwich_isBoundedUnder_and_liminf_limsup hL hU ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [projectionConstant_bihomogeneousSphere_eq_integral_zero_one hn p 1, max_eq_left hp,
    min_eq_right hp, show Int.natAbs ((p : ℤ) - ((1 : ℕ) : ℤ)) = p - 1 by omega,
    Nat.cast_sub hp, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    show (∫ t in (0 : ℝ)..1,
        (1 - t) ^ (n - 2) * t ^ (((p : ℝ) - 1) / 2) *
          |(Polynomial.jacobiPoly ℝ ((n : ℝ) - 1) ((p : ℝ) - 1) 1).eval (2 * t - 1)|) =
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (n - 2) * t ^ (((p : ℝ) - 1) / 2) * |(n : ℝ) - ((p : ℝ) + n) * (1 - t)| from
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [jacobiPoly_one_two_mul_sub_one_eq_sub]; congr 2; ring]
  let cP := Real.Gamma ((p : ℝ) + n) / (Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((p : ℝ) + 1))
  have hc_eq : Real.Gamma ((n + p : ℕ) : ℝ) /
      (Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((1 + p : ℕ) : ℝ)) = cP := by
    dsimp only [cP]; push_cast; rw [add_comm (n : ℝ), add_comm 1 (p : ℝ)]
  rw [hc_eq]
  have hc_nn : 0 ≤ cP := div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le)
  obtain ⟨hb0, hb1⟩ := integral_abs_sub_sandwich hn (r := ((p : ℝ) - 1) / 2)
    (A := (n : ℝ)) (B := (p : ℝ) + n) (by linarith) (by linarith) (by linarith)
  obtain ⟨hg0, hg1⟩ := gamma_prefactor_mul_beta_integrals hn hp
  have h0 : cP * ((n : ℝ) * (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ (((p : ℝ) - 1) / 2))) =
      T₀ p := by dsimp only [T₀]; linear_combination (n : ℝ) * hg0
  have hlow := mul_le_mul_of_nonneg_left hb0 hc_nn
  have hhigh := mul_le_mul_of_nonneg_left hb1 hc_nn
  rw [mul_sub, hg1, h0] at hlow; rw [mul_add, h0, hg1] at hhigh
  exact ⟨hlow, hhigh⟩

/-- Explicit boundedness and coboundedness (above and below along `atTop`) for the sequence
`p ↦ λ(ℋ_{p, 1}(S^{2n-1}))` (`n ≥ 2`), ensuring that `Filter.liminf` and `Filter.limsup` in `ℝ`
never evaluate to conditionally-complete lattice junk values. -/
theorem isBoundedUnder_projectionConstant_biharmonicSphere_one {n : ℕ} (hn : 2 ≤ n) :
    let u : ℕ → ℝ := fun p ↦
      (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p 1)).toReal
    IsBoundedUnder (· ≤ ·) atTop u ∧ IsCoboundedUnder (· ≤ ·) atTop u ∧
      IsBoundedUnder (· ≥ ·) atTop u ∧ IsCoboundedUnder (· ≥ ·) atTop u :=
  (biharmonic_q_one_all hn).1

/-- Two-sided asymptotic bounds for `λ(ℋ_{p, 1}(S^{2n-1}))` (`n ≥ 2`) as `p → ∞`:
`(n - 1) 2^{n - 1} ≤ liminf_{p → ∞} λ(ℋ_{p, 1}) ≤ limsup_{p → ∞} λ(ℋ_{p, 1}) ≤ 3 (n - 1) 2^{n - 1}`.
-/
theorem liminf_limsup_projectionConstant_biharmonicSphere_one {n : ℕ} (hn : 2 ≤ n) :
    let u : ℕ → ℝ := fun p ↦
      (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p 1)).toReal
    ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) ≤ Filter.liminf u atTop ∧
      Filter.liminf u atTop ≤ Filter.limsup u atTop ∧
      Filter.limsup u atTop ≤ 3 * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) :=
  (biharmonic_q_one_all hn).2

/-- Explicit boundedness and coboundedness (above and below along `atTop`) for the sequence
`p ↦ λ(𝔓_{p, 1}(S^{2n-1}))` (`n ≥ 2`), ensuring that `Filter.liminf` and `Filter.limsup` in `ℝ`
never evaluate to conditionally-complete lattice junk values. -/
theorem isBoundedUnder_projectionConstant_bihomogeneousSphere_one {n : ℕ} (hn : 2 ≤ n) :
    let u : ℕ → ℝ := fun p ↦
      (NormedSpace.projectionConstant ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p 1)).toReal
    IsBoundedUnder (· ≤ ·) atTop u ∧ IsCoboundedUnder (· ≤ ·) atTop u ∧
      IsBoundedUnder (· ≥ ·) atTop u ∧ IsCoboundedUnder (· ≥ ·) atTop u :=
  (bihomogeneous_q_one_all hn).1

/-- Two-sided asymptotic bounds for `λ(𝔓_{p, 1}(S^{2n-1}))` (`n ≥ 2`) as `p → ∞`:
`(n - 2) 2^{n - 1} ≤ liminf_{p → ∞} λ(𝔓_{p, 1}) ≤ limsup_{p → ∞} λ(𝔓_{p, 1}) ≤ (3 n - 2) 2^{n - 1}`.
-/
theorem liminf_limsup_projectionConstant_bihomogeneousSphere_one {n : ℕ} (hn : 2 ≤ n) :
    let u : ℕ → ℝ := fun p ↦
      (NormedSpace.projectionConstant ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p 1)).toReal
    ((n : ℝ) - 2) * (2 : ℝ) ^ (n - 1) ≤ Filter.liminf u atTop ∧
      Filter.liminf u atTop ≤ Filter.limsup u atTop ∧
      Filter.limsup u atTop ≤ (3 * (n : ℝ) - 2) * (2 : ℝ) ^ (n - 1) :=
  (bihomogeneous_q_one_all hn).2

end AsymptoticBoundsQOne

/-! ### Section 3: Exact `q = 1` formulas and `p → ∞` limits on `S³ ⊂ ℂ²` (`n = 2`) -/

section TwoDimFormulasAndLimits

private lemma rpow_mul_self_of_nonneg {t r : ℝ} (ht : 0 ≤ t) (hr1 : 0 < r + 1) :
    t ^ r * t = t ^ (r + 1) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [mul_zero, Real.zero_rpow hr1.ne']
  · exact (Real.rpow_add_one hpos.ne' r).symm

private lemma integral_rpow_mul_abs_linear {p c : ℝ} (hp : 1 ≤ p) (hpc : p ≤ c) :
    ∫ t in (0 : ℝ)..1, t ^ ((p - 1) / 2) * |-p + c * t| =
      8 * c / ((p + 1) * (p + 3)) * (p / c) ^ ((p + 3) / 2) -
        2 * p / (p + 1) + 2 * c / (p + 3) := by
  let r : ℝ := (p - 1) / 2
  let s : ℝ := p / c
  have hc : 0 < c := by linarith
  have hs0 : 0 < s := div_pos (by linarith) hc
  have hs1 : s ≤ 1 := (div_le_one hc).mpr hpc
  have hr_nn : 0 ≤ r := by dsimp only [r]; linarith
  have hr_gt : -1 < r := by linarith
  have hr1_pos : 0 < r + 1 := by linarith
  have hr2_pos : 0 < r + 2 := by linarith
  have hcont_r := continuous_rpow_of_nonneg hr_nn
  have hcont_r1 := continuous_rpow_of_nonneg hr1_pos.le
  have hcont_abs : Continuous (fun t : ℝ ↦ t ^ r * |-p + c * t|) :=
    hcont_r.mul (continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_abs.intervalIntegrable 0 s) (hcont_abs.intervalIntegrable s 1)]
  have hleft : (∫ t in (0 : ℝ)..s, t ^ r * |-p + c * t|) =
      p * ((s ^ (r + 1) - 0) / (r + 1)) - c * ((s ^ (r + 2) - 0) / (r + 2)) := by
    rw [show (∫ t in (0 : ℝ)..s, t ^ r * |-p + c * t|) =
        ∫ t in (0 : ℝ)..s, (p * t ^ r - c * t ^ (r + 1)) from
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hs0.le] at ht
        have hct : c * t ≤ p := by
          simpa [s, mul_div_cancel₀ p hc.ne'] using mul_le_mul_of_nonneg_left ht.2 hc.le
        rw [abs_of_nonpos (by linarith), ← rpow_mul_self_of_nonneg ht.1 hr1_pos]; ring,
      intervalIntegral.integral_sub ((hcont_r.const_mul p).intervalIntegrable 0 s)
        ((hcont_r1.const_mul c).intervalIntegrable 0 s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl hr_gt), integral_rpow (Or.inl (by linarith : -1 < r + 1)),
      show r + 1 + 1 = r + 2 by ring, Real.zero_rpow hr1_pos.ne', Real.zero_rpow hr2_pos.ne']
  have hright : (∫ t in s..1, t ^ r * |-p + c * t|) =
      c * ((1 - s ^ (r + 2)) / (r + 2)) - p * ((1 - s ^ (r + 1)) / (r + 1)) := by
    rw [show (∫ t in s..1, t ^ r * |-p + c * t|) =
        ∫ t in s..1, (c * t ^ (r + 1) - p * t ^ r) from
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hs1] at ht
        have hct : p ≤ c * t := by
          simpa [s, mul_div_cancel₀ p hc.ne'] using mul_le_mul_of_nonneg_left ht.1 hc.le
        rw [abs_of_nonneg (by linarith), ← rpow_mul_self_of_nonneg (hs0.le.trans ht.1) hr1_pos]
        ring,
      intervalIntegral.integral_sub ((hcont_r1.const_mul c).intervalIntegrable s 1)
        ((hcont_r.const_mul p).intervalIntegrable s 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < r + 1)), integral_rpow (Or.inl hr_gt),
      show r + 1 + 1 = r + 2 by ring, Real.one_rpow, Real.one_rpow]
  have hps : p * s ^ (r + 1) = c * s ^ (r + 2) := by
    rw [show p = c * s from (mul_div_cancel₀ p hc.ne').symm, mul_assoc, mul_comm s,
      ← Real.rpow_add_one hs0.ne', show r + 1 + 1 = r + 2 by ring]
  change (∫ t in (0 : ℝ)..s, t ^ r * |-p + c * t|) + (∫ t in s..1, t ^ r * |-p + c * t|) = _
  have halg : p * ((s ^ (r + 1) - 0) / (r + 1)) - c * ((s ^ (r + 2) - 0) / (r + 2)) +
      (c * ((1 - s ^ (r + 2)) / (r + 2)) - p * ((1 - s ^ (r + 1)) / (r + 1))) =
      2 * (p * s ^ (r + 1)) / (r + 1) - 2 * c * s ^ (r + 2) / (r + 2) -
        p / (r + 1) + c / (r + 2) := by field_simp [hr1_pos.ne', hr2_pos.ne']; ring
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have hp3_ne : p + 3 ≠ 0 := by linarith
  rw [hleft, hright, halg, hps, show r + 1 = (p + 1) / 2 by dsimp only [r]; ring,
    show r + 2 = (p + 3) / 2 by dsimp only [r]; ring]
  dsimp only [s]; field_simp [hp1_ne, hp3_ne]; ring

/-- Closed-form projection constant for `(p, 1)`-biharmonic spherical harmonics on `S³ ⊂ ℂ²`
(`n = 2`, `p ≥ 2`). -/
theorem projectionConstant_biharmonicSphere_two_one {p : ℕ} (hp : 2 ≤ p) :
    (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule 2 p 1)).toReal =
      ((p : ℝ) + 2) *
        (8 / ((p : ℝ) + 3) * ((p : ℝ) / ((p : ℝ) + 1)) ^ (((p : ℝ) + 3) / 2) +
          2 / ((p : ℝ) + 1) - 4 / ((p : ℝ) + 3)) := by
  have hp1 : 1 ≤ p := by omega
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  rw [projectionConstant_biharmonicSphere_eq_integral_zero_one le_rfl p 1, jacobiPrefactor_def,
    max_eq_left hp1, min_eq_right hp1]
  have hpref : ((2 + p + 1 - 1 : ℕ) : ℝ) * Real.Gamma ((2 + p - 1 : ℕ) : ℝ) /
      (Real.Gamma ((2 - 1 : ℕ) : ℝ) * Real.Gamma ((1 + p : ℕ) : ℝ)) = (p : ℝ) + 2 := by
    rw [show 2 + p + 1 - 1 = p + 2 by omega, show 2 + p - 1 = 1 + p by omega,
      show 2 - 1 = 1 by omega, Nat.cast_one, Real.Gamma_one, one_mul,
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne']
    push_cast; rfl
  rw [hpref]; congr 1
  rw [show Int.natAbs ((p : ℤ) - ((1 : ℕ) : ℤ)) = p - 1 by omega, Nat.cast_sub hp1, Nat.cast_one]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_zero]
  rw [show (∫ t in (0 : ℝ)..1, t ^ (((p : ℝ) - 1) / 2) *
        |(Polynomial.jacobiPoly ℝ 0 ((p : ℝ) - 1) 1).eval (2 * t - 1)|) =
      ∫ t in (0 : ℝ)..1, t ^ (((p : ℝ) - 1) / 2) * |-(p : ℝ) + ((p : ℝ) + 1) * t| from
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [jacobiPoly_one_two_mul_sub_one]; congr 2; ring,
    integral_rpow_mul_abs_linear hpR (by linarith)]
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by linarith
  have hp3_ne : (p : ℝ) + 3 ≠ 0 := by linarith
  field_simp [hp1_ne, hp3_ne]; ring

/-- Closed-form projection constant for `(p, 1)`-bihomogeneous spherical polynomials on `S³ ⊂ ℂ²`
(`n = 2`, `p ≥ 2`). -/
theorem projectionConstant_bihomogeneousSphere_two_one {p : ℕ} (hp : 2 ≤ p) :
    (NormedSpace.projectionConstant ℂ (MvPolynomial.bihomogeneousSphereSubmodule 2 p 1)).toReal =
      ((p : ℝ) + 1) *
        (8 * ((p : ℝ) + 2) / (((p : ℝ) + 1) * ((p : ℝ) + 3)) *
            ((p : ℝ) / ((p : ℝ) + 2)) ^ (((p : ℝ) + 3) / 2) +
          4 / ((p : ℝ) + 1) -
          4 * ((p : ℝ) + 2) / (((p : ℝ) + 1) * ((p : ℝ) + 3))) := by
  have hp1 : 1 ≤ p := by omega
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  rw [projectionConstant_bihomogeneousSphere_eq_integral_zero_one le_rfl p 1,
    max_eq_left hp1, min_eq_right hp1]
  have hpref : Real.Gamma ((2 + p : ℕ) : ℝ) /
      (Real.Gamma ((2 - 1 : ℕ) : ℝ) * Real.Gamma ((1 + p : ℕ) : ℝ)) = (p : ℝ) + 1 := by
    have h1p : (0 : ℝ) < ((1 + p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show 2 - 1 = 1 by omega, Nat.cast_one, Real.Gamma_one, one_mul,
      show ((2 + p : ℕ) : ℝ) = ((1 + p : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_add_one h1p.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos h1p).ne']
    push_cast; ring
  rw [hpref]; congr 1
  rw [show Int.natAbs ((p : ℤ) - ((1 : ℕ) : ℤ)) = p - 1 by omega, Nat.cast_sub hp1, Nat.cast_one]
  simp only [Nat.sub_self, pow_zero, one_mul]
  rw [show (∫ t in (0 : ℝ)..1, t ^ (((p : ℝ) - 1) / 2) *
        |(Polynomial.jacobiPoly ℝ 1 ((p : ℝ) - 1) 1).eval (2 * t - 1)|) =
      ∫ t in (0 : ℝ)..1, t ^ (((p : ℝ) - 1) / 2) * |-(p : ℝ) + ((p : ℝ) + 2) * t| from
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [jacobiPoly_one_two_mul_sub_one]; congr 2; ring,
    integral_rpow_mul_abs_linear hpR (by linarith)]
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by linarith
  have hp3_ne : (p : ℝ) + 3 ≠ 0 := by linarith
  field_simp [hp1_ne, hp3_ne]; ring

private lemma tendsto_nat_div_add_rpow_half {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p : ℕ ↦ ((p : ℝ) / ((p : ℝ) + a)) ^ (((p : ℝ) + 3) / 2))
      atTop (𝓝 (Real.exp (-a / 2))) := by
  have hd := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_add 1)
  have hx : Tendsto (fun p : ℕ ↦ a / (p : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    exact Set.mem_Ioi.mpr (div_pos ha (by exact_mod_cast hp))
  have hlog : Tendsto (fun p : ℕ ↦ (a / (p : ℝ))⁻¹ * Real.log (1 + a / (p : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, zero_add, Real.log_one, sub_zero, smul_eq_mul] using
      hd.tendsto_slope_zero_right.comp hx
  have hfac : Tendsto (fun p : ℕ ↦ -(a / 2) * (((p : ℝ) + 3) / (p : ℝ))) atTop (𝓝 (-a / 2)) := by
    simpa [add_zero, show -(a / 2) * 1 = -a / 2 by ring] using
      (tendsto_add_div_add_nat 3 le_rfl).const_mul (-(a / 2))
  have hexp_arg : Tendsto
      (fun p : ℕ ↦ Real.log ((p : ℝ) / ((p : ℝ) + a)) * (((p : ℝ) + 3) / 2))
      atTop (𝓝 (-a / 2)) := by
    have hmul := hlog.mul hfac; rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    have hpa : 0 < (p : ℝ) + a := by linarith
    rw [show (p : ℝ) / ((p : ℝ) + a) = (1 + a / (p : ℝ))⁻¹ by field_simp [hp0.ne', hpa.ne'],
      Real.log_inv]
    field_simp [hp0.ne', ha.ne']
  refine ((Real.continuous_exp.tendsto _).comp hexp_arg).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < (p : ℝ) / ((p : ℝ) + a) := div_pos hp0 (by linarith)
  simp only [Function.comp_apply, Real.rpow_def_of_pos hpos]

/-- Asymptotic limit `λ(ℋ_{p, 1}(S³)) → 8 / √e - 2` as `p → ∞`. -/
theorem tendsto_projectionConstant_biharmonicSphere_two_one :
    Tendsto (fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule 2 p 1)).toReal)
      atTop (𝓝 (8 / Real.sqrt (Real.exp 1) - 2)) := by
  have hcomb := ((((tendsto_add_div_add_nat 2 (by norm_num : (0 : ℝ) ≤ 3)).const_mul 8).mul
    (tendsto_nat_div_add_rpow_half (by norm_num : (0 : ℝ) < 1))).add
      ((tendsto_add_div_add_nat 2 (by norm_num : (0 : ℝ) ≤ 1)).const_mul 2)).sub
      ((tendsto_add_div_add_nat 2 (by norm_num : (0 : ℝ) ≤ 3)).const_mul 4)
  have hsqrt : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
    rw [← Real.sqrt_sq (Real.exp_pos (1 / 2)).le, sq, ← Real.exp_add]; norm_num
  rw [show 8 * 1 * Real.exp (-1 / 2) + 2 * 1 - 4 * 1 = 8 / Real.sqrt (Real.exp 1) - 2 by
    rw [hsqrt, show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.exp_neg]; ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with p hp
  rw [projectionConstant_biharmonicSphere_two_one hp]; ring

/-- Asymptotic limit `λ(𝔓_{p, 1}(S³)) → 8 / e` as `p → ∞`. -/
theorem tendsto_projectionConstant_bihomogeneousSphere_two_one :
    Tendsto (fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ (MvPolynomial.bihomogeneousSphereSubmodule 2 p 1)).toReal)
      atTop (𝓝 (8 / Real.exp 1)) := by
  have hcomb := ((((tendsto_add_div_add_nat 2 (by norm_num : (0 : ℝ) ≤ 3)).const_mul 8).mul
    (tendsto_nat_div_add_rpow_half (by norm_num : (0 : ℝ) < 2))).add
      (tendsto_const_nhds (x := (4 : ℝ)))).sub
      ((tendsto_add_div_add_nat 2 (by norm_num : (0 : ℝ) ≤ 3)).const_mul 4)
  rw [show 8 * 1 * Real.exp (-2 / 2) + 4 - 4 * 1 = 8 / Real.exp 1 by
    rw [show (-2 : ℝ) / 2 = -1 by norm_num, Real.exp_neg]; ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with p hp
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by linarith
  have hp3_ne : (p : ℝ) + 3 ≠ 0 := by linarith
  rw [projectionConstant_bihomogeneousSphere_two_one hp]; field_simp [hp1_ne, hp3_ne]

end TwoDimFormulasAndLimits

/-! ### Section 4: Closed-form `(1, 1)` formulas in arbitrary dimension (`n ≥ 2`) -/

section CaseOneOne

private lemma mul_integral_one_sub_pow_mul_abs_linear {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    (n : ℝ) * ((n : ℝ) - 1) *
        (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * |a - (a + 1) * (1 - t)|) =
      2 * (a + 1) * (1 - 1 / (a + 1)) ^ n - (a * (n : ℝ) - (a + 1) * ((n : ℝ) - 1)) := by
  let u₀ : ℝ := a / (a + 1)
  have ha1 : 0 < a + 1 := by linarith
  have hu0_pos : 0 < u₀ := div_pos ha ha1
  have hu0_le : u₀ ≤ 1 := (div_le_one ha1).mpr (by linarith)
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ u ^ (n - 2) * |a - (a + 1) * u|) 1 (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero] at hsub
  rw [hsub, ← intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun u ↦ (n : ℝ) * ((n : ℝ) - 1) * (u ^ (n - 2) * |a - (a + 1) * u|)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  change (∫ u in (0 : ℝ)..1, g u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 u₀) (hg_cont.intervalIntegrable u₀ 1)]
  let H : ℝ → ℝ := fun u ↦ a * (n : ℝ) * u ^ (n - 1) - (a + 1) * ((n : ℝ) - 1) * u ^ n
  let H' : ℝ → ℝ := fun u ↦ (n : ℝ) * ((n : ℝ) - 1) * (u ^ (n - 2) * (a - (a + 1) * u))
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (H' u) u := fun u ↦ by
    refine (((hasDerivAt_pow (n - 1) u).const_mul (a * (n : ℝ))).sub
      ((hasDerivAt_pow n u).const_mul ((a + 1) * ((n : ℝ) - 1)))).congr_deriv ?_
    dsimp only [H']
    rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show u ^ (n - 1) = u ^ (n - 2) * u by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]]
    ring
  have hH'_cont : Continuous H' := by dsimp only [H']; fun_prop
  have hleft : (∫ u in (0 : ℝ)..u₀, g u) = H u₀ - H 0 := by
    rw [show (∫ u in (0 : ℝ)..u₀, g u) = ∫ u in (0 : ℝ)..u₀, H' u from
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hu0_pos.le] at hu
        have hau : (a + 1) * u ≤ a := by
          simpa [u₀, mul_div_cancel₀ a ha1.ne'] using mul_le_mul_of_nonneg_left hu.2 ha1.le
        dsimp only [g, H']; rw [abs_of_nonneg (by linarith)],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hH_deriv u)
        (hH'_cont.intervalIntegrable 0 u₀)]
  have hright : (∫ u in u₀..1, g u) = (-H 1) - (-H u₀) := by
    rw [show (∫ u in u₀..1, g u) = ∫ u in u₀..1, (-H' u) from
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hu0_le] at hu
        have hau : a ≤ (a + 1) * u := by
          simpa [u₀, mul_div_cancel₀ a ha1.ne'] using mul_le_mul_of_nonneg_left hu.1 ha1.le
        dsimp only [g, H']; rw [abs_of_nonpos (by linarith)]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -H u) (f' := fun u ↦ -H' u)
        (fun u _ ↦ (hH_deriv u).neg) (hH'_cont.neg.intervalIntegrable u₀ 1)]
  have hH0 : H 0 = 0 := by
    dsimp only [H]; rw [zero_pow (by omega : n - 1 ≠ 0), zero_pow (by omega : n ≠ 0)]; ring
  have hH1 : H 1 = a * (n : ℝ) - (a + 1) * ((n : ℝ) - 1) := by
    dsimp only [H]; simp only [one_pow, mul_one]
  have hHu0 : H u₀ = (a + 1) * (1 - 1 / (a + 1)) ^ n := by
    have hau0 : (a + 1) * u₀ = a := mul_div_cancel₀ a ha1.ne'
    have hu0_eq : u₀ = 1 - 1 / (a + 1) := by dsimp only [u₀]; field_simp [ha1.ne']; ring
    have hpow_n : u₀ ^ n = u₀ ^ (n - 1) * u₀ := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      exact pow_succ u₀ (n - 1)
    dsimp only [H]
    rw [hpow_n]
    calc a * (n : ℝ) * u₀ ^ (n - 1) - (a + 1) * ((n : ℝ) - 1) * (u₀ ^ (n - 1) * u₀) =
          a * (n : ℝ) * u₀ ^ (n - 1) - ((n : ℝ) - 1) * (((a + 1) * u₀) * u₀ ^ (n - 1)) := by ring
      _ = ((a + 1) * u₀) * u₀ ^ (n - 1) := by rw [hau0]; ring
      _ = (a + 1) * (1 - 1 / (a + 1)) ^ n := by rw [← hu0_eq, hpow_n]; ring
  rw [hleft, hright, hH0, hH1, hHu0]; ring

/-- Closed-form projection constant for `(1, 1)`-biharmonic spherical harmonics on `S^{2n-1}`
(`n ≥ 2`): `λ(ℋ_{1, 1}(S^{2n-1})) = 2 (n + 1) (1 - 1 / n)^n`. -/
theorem projectionConstant_biharmonicSphere_one_one {n : ℕ} (hn : 2 ≤ n) :
    (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n 1 1)).toReal =
      2 * ((n : ℝ) + 1) * (1 - 1 / (n : ℝ)) ^ n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  rw [projectionConstant_biharmonicSphere_eq_integral_zero_one hn 1 1, jacobiPrefactor_def,
    max_self, min_self]
  have hpref : ((n + 1 + 1 - 1 : ℕ) : ℝ) * Real.Gamma ((n + 1 - 1 : ℕ) : ℝ) /
      (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + 1 : ℕ) : ℝ)) =
      ((n : ℝ) + 1) * ((n : ℝ) - 1) := by
    have hGnm1_ne : Real.Gamma ((n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show 1 + 1 = 2 by rfl, Nat.cast_ofNat, Real.Gamma_two, mul_one,
      gamma_nat_eq_sub_one_mul_gamma hn, Nat.cast_add, Nat.cast_one]
    field_simp [hGnm1_ne]
  have hnm2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn, Nat.cast_ofNat]
  rw [hpref, hnm2]
  simp only [Nat.cast_one, sub_self, Int.natAbs_zero, Nat.cast_zero, zero_div, Real.rpow_zero,
    mul_one]
  rw [show (∫ t in (0 : ℝ)..1,
        (1 - t) ^ (n - 2) * |(Polynomial.jacobiPoly ℝ ((n : ℝ) - 2) 0 1).eval (2 * t - 1)|) =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * |((n : ℝ) - 1) - (n : ℝ) * (1 - t)| from
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [jacobiPoly_one_two_mul_sub_one_eq_sub]; congr 2; ring]
  have heval := mul_integral_one_sub_pow_mul_abs_linear hn (by linarith : 0 < (n : ℝ) - 1)
  rw [show (n : ℝ) - 1 + 1 = (n : ℝ) by ring,
    show ((n : ℝ) - 1) * (n : ℝ) - (n : ℝ) * ((n : ℝ) - 1) = 0 by ring, sub_zero] at heval
  exact mul_left_cancel₀ hn_ne (by linear_combination ((n : ℝ) + 1) * heval)

/-- Closed-form projection constant for `(1, 1)`-bihomogeneous spherical polynomials on `S^{2n-1}`
(`n ≥ 2`): `λ(𝔓_{1, 1}(S^{2n-1})) = 2 (n + 1) (1 - 1 / (n + 1))^n - 1`. -/
theorem projectionConstant_bihomogeneousSphere_one_one {n : ℕ} (hn : 2 ≤ n) :
    (NormedSpace.projectionConstant ℂ (MvPolynomial.bihomogeneousSphereSubmodule n 1 1)).toReal =
      2 * ((n : ℝ) + 1) * (1 - 1 / ((n : ℝ) + 1)) ^ n - 1 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [projectionConstant_bihomogeneousSphere_eq_integral_zero_one hn 1 1, max_self, min_self]
  have hpref : Real.Gamma ((n + 1 : ℕ) : ℝ) /
      (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + 1 : ℕ) : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    have hGn1 : Real.Gamma (((n + 1 : ℕ) : ℝ)) = (n : ℝ) * Real.Gamma (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Real.Gamma_add_one (by linarith : (n : ℝ) ≠ 0)]
    have hGnm1_ne : Real.Gamma ((n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hGn1, gamma_nat_eq_sub_one_mul_gamma hn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show 1 + 1 = 2 by rfl, Nat.cast_ofNat, Real.Gamma_two, mul_one]
    field_simp [hGnm1_ne]
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hpref, hnm1]
  simp only [Nat.cast_one, sub_self, Int.natAbs_zero, Nat.cast_zero, zero_div, Real.rpow_zero,
    mul_one]
  rw [show (∫ t in (0 : ℝ)..1,
        (1 - t) ^ (n - 2) * |(Polynomial.jacobiPoly ℝ ((n : ℝ) - 1) 0 1).eval (2 * t - 1)|) =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * |(n : ℝ) - ((n : ℝ) + 1) * (1 - t)| from
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [jacobiPoly_one_two_mul_sub_one_eq_sub]; congr 2; ring,
    mul_integral_one_sub_pow_mul_abs_linear hn (by linarith : 0 < (n : ℝ))]
  ring

end CaseOneOne

end Papers.arxiv_2411_12579
