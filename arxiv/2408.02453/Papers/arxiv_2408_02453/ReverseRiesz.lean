module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02453.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Papers.arxiv_2408_02453.ComplexInequalities
import Papers.arxiv_2408_02453.LowerBounds
import Papers.arxiv_2408_02453.ProjectionMinorantIntegral

/-!
# Sharp Reverse Riesz-Type Inequalities for Analytic and Co-Analytic Projections

Proves the main results of Petar Melentijević (`arXiv:2408.02453v3`) on `AddCircle T` (`0 < T`,
normalized Haar measure `haarAddCircle`) under standard Lean axioms:

1. **Small-exponent sharp reverse Riesz inequality (`1 < p ≤ 2`, `p ≤ s`)**:
   $$\|f\|_{L^p} \le 2^{1 - 1/s} \sin\frac{\pi}{2p}
     \left\|\bigl(|P_+ f|^s + |P_- f|^s\bigr)^{1/s}\right\|_{L^p}$$
   with exact optimal constant `bestReverseRieszConst T p s = 2 ^ (1 - 1 / s) * sin (π / (2 * p))`.
2. **Large-exponent sharp reverse Riesz inequality (`4 ≤ p`, `p / (p - 1) ≤ s`)**:
   $$\|f\|_{L^p} \le 2^{1 - 1/s} \cos\frac{\pi}{2p}
     \left\|\bigl(|P_+ f|^s + |P_- f|^s\bigr)^{1/s}\right\|_{L^p}$$
   with exact optimal constant `bestReverseRieszConst T p s = 2 ^ (1 - 1 / s) * cos (π / (2 * p))`.
3. **Intended-domain non-vacuity checks on `AddCircle T` (and `AddCircle (2 * π)`)**:
   explicit evaluation on the mixed analytic/co-analytic mode `e_1 + e_{-1}` with both
   `circleRieszProj` and `circleCoanalyticProj` nonzero.

## Main declarations

* `norm_le_two_rpow_mul_sin_mul_rieszProjPairNorm`: sharp reverse Riesz inequality for
  `1 < p ≤ 2` and `p ≤ s`.
* `bestReverseRieszConst_eq_two_rpow_mul_sin`: exact optimal constant
  `B_{p,s} = 2 ^ (1 - 1 / s) * sin (π / (2 * p))` for `1 < p ≤ 2` and `p ≤ s`.
* `norm_le_two_rpow_mul_cos_mul_rieszProjPairNorm`: sharp reverse Riesz inequality for
  `4 ≤ p` and `p / (p - 1) ≤ s`.
* `bestReverseRieszConst_eq_two_rpow_mul_cos`: exact optimal constant
  `B_{p,s} = 2 ^ (1 - 1 / s) * cos (π / (2 * p))` for `4 ≤ p` and `p / (p - 1) ≤ s`.
* `mixedModeWitness_projections_ne_zero`: intended-domain non-vacuity witness on `AddCircle T`
  with nonzero analytic and co-analytic projections.

## Source correspondence

* `main.tex` (`arXiv:2408.02453v3`):
  * Section 1, Theorem 1.1(1) (lines 108–110) and Section 3, Proof of the First Part (lines
    247–268): `norm_le_two_rpow_mul_sin_mul_rieszProjPairNorm`,
    `bestReverseRieszConst_eq_two_rpow_mul_sin`.
  * Section 1, Theorem 1.1(2) (lines 111–113) and Section 3, Proof of the Second Part (lines
    270–283): `norm_le_two_rpow_mul_cos_mul_rieszProjPairNorm`,
    `bestReverseRieszConst_eq_two_rpow_mul_cos`.
  * Section 1, Theorem 1.1(3) (lines 114–116): proved in `Defs.lean` as
    `norm_le_rieszProjPairNorm_of_mem_Ioc` and `bestReverseRieszConst_eq_one`.

## Formalization Notes

None in Theorem 1.1 itself (uses the repaired even minorant `rieszMinorantLarge` in the proof of
Part 2 and the repaired Section 2 threshold in the lower-bound proof of Part 1; see
`README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02453

open AddCircle Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

section MainTheorem

variable {T : ℝ} [Fact (0 < T)]

private lemma norm_le_const_mul_rieszProjPairNorm_of_integral_rpow {p s A : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hA : 0 < A)
    {f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))}
    (hint : (∫ x, ‖f x‖ ^ p ∂haarAddCircle) / ((2 : ℝ) ^ p * A ^ p) ≤
      ∫ x, ((‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) / 2) ^ (p / s)
        ∂haarAddCircle) :
    ‖f‖ ≤ (2 : ℝ) ^ (1 - 1 / s) * A * rieszProjPairNorm p s f := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hrhs_eq :
      (∫ x, ((‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) / 2) ^ (p / s)
        ∂haarAddCircle) =
      (2 : ℝ) ^ (-(p / s)) * rieszProjPairNorm p s f ^ p := by
    rw [rieszProjPairNorm_rpow_eq_integral hp hs f, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.div_rpow (by positivity) zero_le_two, div_eq_inv_mul, ← Real.rpow_neg zero_le_two]
  rw [← norm_Lp_rpow_eq_integral hp0 f, hrhs_eq,
    div_le_iff₀ (by positivity)] at hint
  set C := (2 : ℝ) ^ (1 - 1 / s) * A
  have hC_pos : 0 < C := by unfold C; positivity
  have hpow_eq : (2 : ℝ) ^ (-(p / s)) * rieszProjPairNorm p s f ^ p * ((2 : ℝ) ^ p * A ^ p) =
      (C * rieszProjPairNorm p s f) ^ p := by
    have h2 : (2 : ℝ) ^ (-(p / s)) * (2 : ℝ) ^ p = ((2 : ℝ) ^ (1 - 1 / s)) ^ p := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_mul zero_le_two]
      congr 1
      field_simp [hs.ne']
      ring
    calc
      (2 : ℝ) ^ (-(p / s)) * rieszProjPairNorm p s f ^ p * ((2 : ℝ) ^ p * A ^ p)
          = ((2 : ℝ) ^ (-(p / s)) * (2 : ℝ) ^ p) * A ^ p * rieszProjPairNorm p s f ^ p := by ring
      _ = ((2 : ℝ) ^ (1 - 1 / s)) ^ p * A ^ p * rieszProjPairNorm p s f ^ p := by rw [h2]
      _ = (C * rieszProjPairNorm p s f) ^ p := by
            unfold C
            rw [Real.mul_rpow hC_pos.le (rieszProjPairNorm_nonneg p s f),
              Real.mul_rpow (by positivity) hA.le]
  rw [hpow_eq] at hint
  have hfn_nn : 0 ≤ ‖f‖ ^ p := Real.rpow_nonneg (norm_nonneg f) p
  have hrpow := Real.rpow_le_rpow hfn_nn hint (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← Real.rpow_mul (norm_nonneg f), ← Real.rpow_mul (mul_nonneg hC_pos.le
    (rieszProjPairNorm_nonneg p s f)), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.rpow_one] at hrpow

/-- **Sharp reverse Riesz inequality for `1 < p ≤ 2` and `p ≤ s`**:
for every `f ∈ Lp ℂ (ENNReal.ofReal p) haarAddCircle`,
`‖f‖ ≤ 2 ^ (1 - 1 / s) * sin (π / (2 * p)) * rieszProjPairNorm p s f`. -/
theorem norm_le_two_rpow_mul_sin_mul_rieszProjPairNorm {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hps : p ≤ s)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    ‖f‖ ≤ (2 : ℝ) ^ (1 - 1 / s) * Real.sin (Real.pi / (2 * p)) * rieszProjPairNorm p s f := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hs0 : 0 < s := lt_of_lt_of_le hp0 hps
  have hθ_lo : 0 < π / (2 * p) := by positivity
  have hθ_hi : π / (2 * p) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (π / (2 * p)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_lo (hθ_hi.trans (by linarith [Real.pi_pos]))
  have hcot_nn : 0 ≤ Real.cot (π / (2 * p)) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_hi⟩).le hsin_pos.le
  refine norm_le_const_mul_rieszProjPairNorm_of_integral_rpow hp1 hs0 hsin_pos ?_
  have hint_f : Integrable (fun x ↦ ‖f x‖ ^ p) (haarAddCircle (T := T)) :=
    (Lp.memLp f).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      |>.congr (Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal hp0.le])
  have hint_phi := integrable_rieszMinorantSmall_proj (T := T) hp1 hp2 f
  have hint_rhs :
      Integrable (fun x ↦
        ((‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) / 2) ^ (p / s))
        (haarAddCircle (T := T)) := by
    refine ((integrable_rieszProjPair_rpow (T := T) hp1 hs0 f).const_mul
      ((2 : ℝ) ^ (-(p / s)))).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, inv_mul_eq_div]
  have hae_sum : ⇑f =ᵐ[haarAddCircle] ⇑(circleRieszProj f) + ⇑(circleCoanalyticProj f) := by
    conv_lhs => rw [← circleRieszProj_add_circleCoanalyticProj f]
    exact Lp.coeFn_add (circleRieszProj f) (circleCoanalyticProj f)
  let lhsFn : AddCircle T → ℝ := fun x ↦
    ‖f x‖ ^ p / ((2 : ℝ) ^ p * Real.sin (π / (2 * p)) ^ p) +
      Real.cot (π / (2 * p)) *
        rieszMinorantSmall p (circleRieszProj f x) (star (circleCoanalyticProj f x))
  have hint_lhs : Integrable lhsFn (haarAddCircle (T := T)) :=
    (hint_f.div_const _).add (hint_phi.const_mul _)
  have hpwise : ∀ᵐ x ∂(haarAddCircle (T := T)),
      lhsFn x ≤ ((‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) / 2) ^ (p / s) := by
    filter_upwards [hae_sum] with x hx
    have hfx : f x = circleRieszProj f x + circleCoanalyticProj f x := hx
    have hlem := rieszComplexSmall_le_zero hp1 hp2 hps
      (circleRieszProj f x) (star (circleCoanalyticProj f x))
    rw [star_star, norm_star, ← hfx] at hlem
    dsimp only [lhsFn]
    linarith
  have hint_le := integral_mono_ae hint_lhs hint_rhs hpwise
  have hint_split : ∫ x, lhsFn x ∂haarAddCircle =
      (∫ x, ‖f x‖ ^ p ∂haarAddCircle) / ((2 : ℝ) ^ p * Real.sin (π / (2 * p)) ^ p) +
      Real.cot (π / (2 * p)) *
        ∫ x, rieszMinorantSmall p (circleRieszProj f x) (star (circleCoanalyticProj f x))
          ∂haarAddCircle := by
    dsimp only [lhsFn]
    rw [integral_add (hint_f.div_const _) (hint_phi.const_mul _), integral_div, integral_const_mul]
  rw [hint_split] at hint_le
  have hphi_nn : 0 ≤ Real.cot (π / (2 * p)) *
      ∫ x, rieszMinorantSmall p (circleRieszProj f x) (star (circleCoanalyticProj f x))
        ∂haarAddCircle :=
    mul_nonneg hcot_nn (integral_rieszMinorantSmall_proj_nonneg hp1 hp2 f)
  linarith

/-- **Exact evaluation of `bestReverseRieszConst` for `1 < p ≤ 2` and `p ≤ s`**:
`B_{p,s} = 2 ^ (1 - 1 / s) * sin (π / (2 * p))`. -/
theorem bestReverseRieszConst_eq_two_rpow_mul_sin {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hps : p ≤ s) :
    bestReverseRieszConst T p s = (2 : ℝ) ^ (1 - 1 / s) * Real.sin (Real.pi / (2 * p)) := by
  have hs0 : 0 < s := lt_of_lt_of_le (zero_lt_one.trans hp1) hps
  have hsin_nn : 0 ≤ Real.sin (π / (2 * p)) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])).le
  refine le_antisymm ?_ (two_rpow_mul_sin_le_bestReverseRieszConst hp1 hp2 hps)
  rw [bestReverseRieszConst_le_iff hp1 hs0 (by positivity)]
  exact norm_le_two_rpow_mul_sin_mul_rieszProjPairNorm hp1 hp2 hps

/-- **Sharp reverse Riesz inequality for `4 ≤ p` and `p / (p - 1) ≤ s`**:
for every `f ∈ Lp ℂ (ENNReal.ofReal p) haarAddCircle`,
`‖f‖ ≤ 2 ^ (1 - 1 / s) * cos (π / (2 * p)) * rieszProjPairNorm p s f`. -/
theorem norm_le_two_rpow_mul_cos_mul_rieszProjPairNorm {p s : ℝ}
    (hp : 4 ≤ p) (hps : p / (p - 1) ≤ s)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    ‖f‖ ≤ (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) * rieszProjPairNorm p s f := by
  have hp1 : 1 < p := by linarith
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (div_pos hp0 (by linarith)) hps
  have hθ_lo : 0 < π / (2 * p) := by positivity
  have hθ_hi : π / (2 * p) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos (π / (2 * p)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_hi⟩
  have htan_nn : 0 ≤ Real.tan (π / (2 * p)) :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two hθ_lo hθ_hi).le
  refine norm_le_const_mul_rieszProjPairNorm_of_integral_rpow hp1 hs0 hcos_pos ?_
  have hint_f : Integrable (fun x ↦ ‖f x‖ ^ p) (haarAddCircle (T := T)) :=
    (Lp.memLp f).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      |>.congr (Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal hp0.le])
  have hint_phi := integrable_rieszMinorantLarge_proj (T := T) hp2 f
  have hint_rhs :
      Integrable (fun x ↦
        ((‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) / 2) ^ (p / s))
        (haarAddCircle (T := T)) := by
    refine ((integrable_rieszProjPair_rpow (T := T) hp1 hs0 f).const_mul
      ((2 : ℝ) ^ (-(p / s)))).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, inv_mul_eq_div]
  have hae_sum : ⇑f =ᵐ[haarAddCircle] ⇑(circleRieszProj f) + ⇑(circleCoanalyticProj f) := by
    conv_lhs => rw [← circleRieszProj_add_circleCoanalyticProj f]
    exact Lp.coeFn_add (circleRieszProj f) (circleCoanalyticProj f)
  let lhsFn : AddCircle T → ℝ := fun x ↦
    ‖f x‖ ^ p / ((2 : ℝ) ^ p * Real.cos (π / (2 * p)) ^ p) +
      Real.tan (π / (2 * p)) *
        rieszMinorantLarge p (circleRieszProj f x) (star (circleCoanalyticProj f x))
  have hint_lhs : Integrable lhsFn (haarAddCircle (T := T)) :=
    (hint_f.div_const _).add (hint_phi.const_mul _)
  have hpwise : ∀ᵐ x ∂(haarAddCircle (T := T)),
      lhsFn x ≤ ((‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) / 2) ^ (p / s) := by
    filter_upwards [hae_sum] with x hx
    have hfx : f x = circleRieszProj f x + circleCoanalyticProj f x := hx
    have hlem := rieszComplexLarge_le_zero hp hps
      (circleRieszProj f x) (star (circleCoanalyticProj f x))
    rw [star_star, norm_star, ← hfx] at hlem
    dsimp only [lhsFn]
    linarith
  have hint_le := integral_mono_ae hint_lhs hint_rhs hpwise
  have hint_split : ∫ x, lhsFn x ∂haarAddCircle =
      (∫ x, ‖f x‖ ^ p ∂haarAddCircle) / ((2 : ℝ) ^ p * Real.cos (π / (2 * p)) ^ p) +
      Real.tan (π / (2 * p)) *
        ∫ x, rieszMinorantLarge p (circleRieszProj f x) (star (circleCoanalyticProj f x))
          ∂haarAddCircle := by
    dsimp only [lhsFn]
    rw [integral_add (hint_f.div_const _) (hint_phi.const_mul _), integral_div, integral_const_mul]
  rw [hint_split] at hint_le
  have hphi_nn : 0 ≤ Real.tan (π / (2 * p)) *
      ∫ x, rieszMinorantLarge p (circleRieszProj f x) (star (circleCoanalyticProj f x))
        ∂haarAddCircle :=
    mul_nonneg htan_nn (integral_rieszMinorantLarge_proj_nonneg hp2 f)
  linarith

/-- **Exact evaluation of `bestReverseRieszConst` for `4 ≤ p` and `p / (p - 1) ≤ s`**:
`B_{p,s} = 2 ^ (1 - 1 / s) * cos (π / (2 * p))`. -/
theorem bestReverseRieszConst_eq_two_rpow_mul_cos {p s : ℝ}
    (hp : 4 ≤ p) (hps : p / (p - 1) ≤ s) :
    bestReverseRieszConst T p s = (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) := by
  have hp1 : 1 < p := by linarith
  have hp2 : 2 < p := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hps
  have hθ_lo : 0 < π / (2 * p) := by positivity
  have hθ_hi : π / (2 * p) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hcos_nn : 0 ≤ Real.cos (π / (2 * p)) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_hi⟩).le
  refine le_antisymm ?_ (two_rpow_mul_cos_le_bestReverseRieszConst hp2 hps)
  rw [bestReverseRieszConst_le_iff hp1 hs0 (by positivity)]
  exact norm_le_two_rpow_mul_cos_mul_rieszProjPairNorm hp hps

/-- Concrete mixed analytic/co-analytic witness `e_1 + e_{-1}` (`θ ↦ 2 cos(2πθ/T)`) on
`AddCircle T` (`0 < T`, `1 < p`), demonstrating joint non-vacuity with both
`circleRieszProj f ≠ 0` and `circleCoanalyticProj f ≠ 0` and explicit pair norm `2 ^ (1 / s)`. -/
theorem mixedModeWitness_projections_ne_zero {p : ℝ} (hp : 1 < p) (s : ℝ) :
    ∃ f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)),
      circleRieszProj f ≠ 0 ∧
      circleCoanalyticProj f ≠ 0 ∧
      rieszProjPairNorm p s f = (2 : ℝ) ^ (1 / s) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let e₁ : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) :=
    fourierLp (ENNReal.ofReal p) 1
  let em₁ : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) :=
    fourierLp (ENNReal.ofReal p) (-1)
  have he₁_mem : e₁ ∈ circleHardySubspace hp.le := by
    rw [mem_circleHardySubspace_iff]
    intro n hn
    rw [congr_fun (fourierCoeff_congr_ae (coeFn_fourierLp (ENNReal.ofReal p) 1)) n,
      fourierCoeff_fourier, Pi.single_eq_of_ne (by omega)]
  have hzero_fc (k : ℤ) :
      fourierCoeff (0 : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) k = 0 := by
    rw [congr_fun (fourierCoeff_congr_ae (Lp.coeFn_zero ℂ _ (haarAddCircle (T := T)))) k]
    simp [fourierCoeff]
  have hem₁_proj : circleRieszProj em₁ = 0 := by
    apply eq_of_forall_fourierCoeff_eq (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top
    intro k
    rw [fourierCoeff_circleRieszProj hp em₁ k, hzero_fc k]
    split_ifs with hk
    · change fourierCoeff (fourierLp (T := T) (ENNReal.ofReal p) (-1)) k = 0
      rw [congr_fun (fourierCoeff_congr_ae (coeFn_fourierLp (ENNReal.ofReal p) (-1))) k,
        fourierCoeff_fourier, Pi.single_eq_of_ne (by omega)]
    · rfl
  have hP : circleRieszProj (e₁ + em₁) = e₁ := by
    rw [circleRieszProj_add hp, (circleRieszProj_eq_self_iff hp e₁).mpr he₁_mem, hem₁_proj,
      add_zero]
  have hQ : circleCoanalyticProj (e₁ + em₁) = em₁ := by
    rw [circleCoanalyticProj_def, hP, add_sub_cancel_left]
  refine ⟨e₁ + em₁, ?_, ?_, ?_⟩
  · rw [hP]
    intro h0
    have hfc := congr_arg
      (fun g : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) ↦ fourierCoeff g 1) h0
    rw [hzero_fc 1] at hfc
    change fourierCoeff (fourierLp (T := T) (ENNReal.ofReal p) 1) 1 = 0 at hfc
    rw [congr_fun (fourierCoeff_congr_ae (coeFn_fourierLp (ENNReal.ofReal p) 1)) 1,
      fourierCoeff_fourier, Pi.single_eq_same] at hfc
    exact one_ne_zero hfc
  · rw [hQ]
    intro h0
    have hfc := congr_arg
      (fun g : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) ↦ fourierCoeff g (-1)) h0
    rw [hzero_fc (-1)] at hfc
    change fourierCoeff (fourierLp (T := T) (ENNReal.ofReal p) (-1)) (-1) = 0 at hfc
    rw [congr_fun (fourierCoeff_congr_ae (coeFn_fourierLp (ENNReal.ofReal p) (-1))) (-1),
      fourierCoeff_fourier, Pi.single_eq_same] at hfc
    exact one_ne_zero hfc
  · rw [rieszProjPairNorm_def, hP, hQ]
    have hae :
        (fun x ↦ (‖e₁ x‖ ^ s + ‖em₁ x‖ ^ s) ^ (1 / s)) =ᵐ[haarAddCircle]
        fun _ : AddCircle T ↦ (2 : ℝ) ^ (1 / s) := by
      filter_upwards [coeFn_fourierLp (ENNReal.ofReal p) 1,
        coeFn_fourierLp (ENNReal.ofReal p) (-1)] with x hx1 hxm1
      rw [hx1, hxm1, fourier_apply, fourier_apply]
      norm_num
    rw [eLpNorm_congr_ae hae,
      eLpNorm_const _ (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
        (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one,
      Real.eNorm_eq_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

end MainTheorem

end Papers.arxiv_2408_02453
