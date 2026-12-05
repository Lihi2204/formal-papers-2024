module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v1),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2412_12207.LegendreBasis

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Characteristics of Power Functions Relative to Legendre Polynomials

Formalizes Section 5 (`\label{secSpFunc}`) of Konstantin A. Rybakov, *Spectral Representation and
Simulation of Fractional Brownian Motion* (`arXiv:2412.12207v1`, *Computation* 2025, 13(1), 19),
deriving the explicit polynomial-expansion formula, three-term and one-step index recurrences,
Pochhammer closed form, integer-exponent vanishing, and exponent-shift recurrences for the
Legendre-basis spectral characteristic $F_i^\alpha = \int_0^T t^\alpha \hat P(i, t)\,dt$ of
$f_\alpha(t) = t^\alpha$. All integral and recurrence identities are established for the full
integrability range $\alpha > -1$ (generalizing the $L^2$ range $\alpha > -1/2$), while the $L^2$
inner-product identification is proved for $\alpha > -1/2$. All results are proved under standard
Lean axioms.

## Main declarations

* $L^2$ identification: `powerFun_memLp_two`, `spectralChar_scaledLegendreBasis_powerFun`.
* Explicit sum & low-order evaluations: `powerSpectralChar_eq_sum`, `powerSpectralChar_zero`,
  `powerSpectralChar_one`, `powerSpectralChar_two`.
* Three-term recurrence & Theorem 2: `powerSpectralChar_three_term_recurrence`,
  `powerSpectralChar_succ`, `powerSpectralChar_eq_pochhammer`.
* Remark 1 (integer exponents): `powerSpectralChar_nat_eq_zero_of_lt`,
  `powerSpectralChar_zero_exp`, `powerSpectralChar_one_exp`, `powerSpectralChar_two_exp`.
* Remark 2 (exponent-shift recurrences & erratum witness): `powerSpectralChar_shift_mul`,
  `powerSpectralChar_add_one`, `powerSpectralChar_add_nat`,
  `powerSpectralChar_add_nat_of_not_int`, `powerSpectralChar_shift_printed_false`.

## Source correspondence

`Rybakov_arXiv_v2.tex` (`arXiv:2412.12207v1`):
Section 5 (`\label{secSpFunc}`): explicit expansion `\label{eqSpFAlphaExplicit}`, Theorem 2
(`\label{eqSpFAlphaImplicit}`, `\label{eqSpFAlphaExplicitShort}`, intermediate three-term
recurrence `\label{eqSpFAlphaImplicitAux2}`), Remark 1 (non-negative integer exponents), and
Remark 2 (exponent shift `\label{eqSpFAlphaImplicitAlpha}`).

## Formalization notes

* **Section 5, Remark 2, Eq. `\label{eqSpFAlphaImplicitAlpha}`**: prints the exponent-shift
  recurrence
  $F_i^{\alpha+k} = \frac{T^k [(\alpha+1)^{\overline{k}}]^2}{(\alpha-i+1)^{\overline{k}}
  (\alpha+i+2)^{\overline{k}}} F_i^\alpha$
  for all $\alpha > -1/2$ and $i, k \ge 0$ without excluding the poles where
  $(\alpha - i + 1)^{\overline{k}} = 0$ (i.e. $\alpha \in \mathbb{N}$ with $i - k \le \alpha < i$).
  At $T = 1$, $\alpha = 0$, $i = 1$, $k = 1$, the denominator vanishes ($0/0$) and $F_1^0 = 0$
  whereas $F_1^1 = \sqrt{3}/6 \ne 0$, so $F_1^1$ cannot be recovered as a scalar multiple of
  $F_1^0$. We prove the unconditional cleared-denominator identity `powerSpectralChar_shift_mul`,
  the guarded quotients `powerSpectralChar_add_one`, `powerSpectralChar_add_nat`, and
  `powerSpectralChar_add_nat_of_not_int`, and disprove the unguarded universal formula in
  `powerSpectralChar_shift_printed_false`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2412_12207

/-! ### Private integrability and calculus helpers -/

section Helpers

private lemma integral_Ioo_rpow {T α : ℝ} (hT : 0 < T) (hα : -1 < α) :
    ∫ t in Set.Ioo (0 : ℝ) T, t ^ α = T ^ (α + 1) / (α + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

private lemma integrableOn_Ioo_rpow_mul_scaledLegendre {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    (i : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ α * scaledLegendre T i t) (Set.Ioo 0 T) := by
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ α) (Set.Ioo 0 T) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr hα
  refine (hrpow.const_mul (Real.sqrt ((2 * (i : ℝ) + 1) / T))).mono' ?_ ?_
  · exact ((measurable_id.pow_const α).mul
      (continuous_scaledLegendre T i).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le α), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_scaledLegendre_le hT i (Ioo_subset_Icc_self ht)) (Real.rpow_nonneg ht.1.le α)

private lemma intervalIntegrable_rpow_mul_scaledLegendre {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    (i : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ α * scaledLegendre T i t) volume 0 T := by
  refine ⟨?_, ?_⟩
  · exact (integrableOn_Ioo_rpow_mul_scaledLegendre hT hα i).congr_set_ae Ioo_ae_eq_Ioc.symm
  · rw [Set.Ioc_eq_empty (not_lt.mpr hT.le)]
    exact integrableOn_empty

private lemma rpow_add_one_div_sqrt {T α : ℝ} (hT : 0 < T) :
    (1 / Real.sqrt T) * T ^ (α + 1) = T ^ α * Real.sqrt T := by
  have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  rw [Real.rpow_add_one hT.ne']
  calc
    (1 / Real.sqrt T) * (T ^ α * T)
      = T ^ α * ((Real.sqrt T * Real.sqrt T) / Real.sqrt T) := by
        rw [Real.mul_self_sqrt hT.le]; ring
    _ = T ^ α * Real.sqrt T := by field_simp [hsT]

private lemma sqrt_div_mul_rpow_add_one {T α c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) :
    Real.sqrt (c / T) * T ^ (α + 1) = T ^ α * Real.sqrt T * Real.sqrt c := by
  rw [Real.sqrt_div hc, div_eq_mul_inv,
    show Real.sqrt c * (Real.sqrt T)⁻¹ * T ^ (α + 1) =
      Real.sqrt c * ((1 / Real.sqrt T) * T ^ (α + 1)) by ring,
    rpow_add_one_div_sqrt hT]
  ring

private lemma powerSpectralChar_ibp {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    {i : ℕ} (hi : 1 ≤ i) :
    (2 * Real.sqrt (2 * (i : ℝ) + 1) / T) *
        ∫ t in Set.Ioo 0 T, t ^ (α + 1) * scaledLegendre T i t =
      -(α + 1) *
        ((1 / Real.sqrt (2 * (i : ℝ) + 3)) * powerSpectralChar T α (i + 1) -
          (1 / Real.sqrt (2 * (i : ℝ) - 1)) * powerSpectralChar T α (i - 1)) := by
  let G : ℝ → ℝ := fun t ↦
    (1 / Real.sqrt (2 * (i : ℝ) + 3)) * scaledLegendre T (i + 1) t -
      (1 / Real.sqrt (2 * (i : ℝ) - 1)) * scaledLegendre T (i - 1) t
  let H : ℝ → ℝ := fun t ↦ t ^ (α + 1) * G t
  let H' : ℝ → ℝ := fun t ↦
    (α + 1) * t ^ α * G t +
      t ^ (α + 1) * ((2 * Real.sqrt (2 * (i : ℝ) + 1) / T) * scaledLegendre T i t)
  have hG_cont : Continuous G := by
    dsimp only [G]
    exact (continuous_const.mul (continuous_scaledLegendre T (i + 1))).sub
      (continuous_const.mul (continuous_scaledLegendre T (i - 1)))
  have hH_cont : Continuous H :=
    (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ α + 1)).mul hG_cont
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt H (H' t) t := by
    intro t ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (α + 1)) ((α + 1) * t ^ α) t := by
      simpa only [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl ht.1.ne')
    exact hpow.mul (hasDerivAt_scaledLegendre_recurrence hT hi t)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ α * scaledLegendre T (i + 1) t) volume 0 T :=
    intervalIntegrable_rpow_mul_scaledLegendre hT hα (i + 1)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ α * scaledLegendre T (i - 1) t) volume 0 T :=
    intervalIntegrable_rpow_mul_scaledLegendre hT hα (i - 1)
  have hint3 : IntervalIntegrable (fun t : ℝ ↦ t ^ (α + 1) * scaledLegendre T i t) volume 0 T :=
    intervalIntegrable_rpow_mul_scaledLegendre hT (by linarith) i
  have hH'_eq : H' = fun t : ℝ ↦
      ((α + 1) * (1 / Real.sqrt (2 * (i : ℝ) + 3))) *
          (t ^ α * scaledLegendre T (i + 1) t) -
        ((α + 1) * (1 / Real.sqrt (2 * (i : ℝ) - 1))) *
          (t ^ α * scaledLegendre T (i - 1) t) +
        (2 * Real.sqrt (2 * (i : ℝ) + 1) / T) * (t ^ (α + 1) * scaledLegendre T i t) := by
    ext t
    dsimp only [H', G]
    ring
  have hint : IntervalIntegrable H' volume 0 T := by
    rw [hH'_eq]
    exact ((hint1.const_mul _).sub (hint2.const_mul _)).add (hint3.const_mul _)
  have h0 : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have hH0 : H 0 = 0 := by
      dsimp only [H]
      rw [Real.zero_rpow (by linarith), zero_mul]
    simpa [hH0] using
      (hH_cont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hTlim : Tendsto H (𝓝[<] T) (𝓝 0) := by
    have hHT : H T = 0 := by
      dsimp only [H, G]
      rw [scaledLegendre_boundary_eq_T hT hi, sub_self, mul_zero]
    simpa [hHT] using
      (hH_cont.continuousAt (x := T)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hderiv hint h0 hTlim
  rw [sub_self, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, hH'_eq] at hftc
  dsimp only at hftc
  have hi1 := integrableOn_Ioo_rpow_mul_scaledLegendre hT hα (i + 1)
  have hi2 := integrableOn_Ioo_rpow_mul_scaledLegendre hT hα (i - 1)
  have hi3 := integrableOn_Ioo_rpow_mul_scaledLegendre (α := α + 1) hT (by linarith) i
  have hsub12 : IntegrableOn
      (fun t : ℝ ↦ ((α + 1) * (1 / Real.sqrt (2 * (i : ℝ) + 3))) *
          (t ^ α * scaledLegendre T (i + 1) t) -
        ((α + 1) * (1 / Real.sqrt (2 * (i : ℝ) - 1))) *
          (t ^ α * scaledLegendre T (i - 1) t))
      (Set.Ioo 0 T) :=
    (hi1.const_mul _).sub (hi2.const_mul _)
  rw [integral_add hsub12 (hi3.const_mul _),
    integral_sub (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hftc
  rw [powerSpectralChar_def, powerSpectralChar_def]
  linear_combination hftc

end Helpers

/-! ### $L^2(\mathbb{T})$ identification for $\alpha > -1/2$ -/

section L2Identification

/-- For $\alpha > -1/2$, the power function $f_\alpha(t) = t^\alpha$ belongs to
$L^2([0, T])$ (`Lp ℝ 2 (timeMeasure T)`). -/
theorem powerFun_memLp_two {T : ℝ≥0} (hT : 0 < T) {α : ℝ} (hα : -1 / 2 < α) :
    MemLp (fun t : ℝ≥0 ↦ powerFun α (t : ℝ)) 2 (timeMeasure T) := by
  refine memLp_comp_coe_timeMeasure_of_Ioo T ?_
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ α)
      (volume.restrict (Set.Ioo (0 : ℝ) (T : ℝ))) :=
    (measurable_id.pow_const α).aestronglyMeasurable
  rw [powerFun_def, memLp_two_iff_integrable_sq hmeas]
  have h2α : IntegrableOn (fun t : ℝ ↦ t ^ (2 * α)) (Set.Ioo (0 : ℝ) (T : ℝ)) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (NNReal.coe_pos.mpr hT)).mpr (by linarith)
  refine h2α.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  rw [sq, ← Real.rpow_add ht.1, two_mul]

/-- The Legendre-basis $L^2(\mathbb{T})$ spectral characteristic
$(q(i, \cdot), f_\alpha(\cdot))_{L^2(\mathbb{T})}$ coincides with `powerSpectralChar T α i` for
$\alpha > -1/2$. -/
theorem spectralChar_scaledLegendreBasis_powerFun {T : ℝ≥0} (hT : 0 < T) {α : ℝ}
    (hα : -1 / 2 < α) (i : ℕ) :
    spectralChar (scaledLegendreBasis T hT)
        ((powerFun_memLp_two hT hα).toLp (fun t : ℝ≥0 ↦ powerFun α (t : ℝ))) i =
      powerSpectralChar (T : ℝ) α i := by
  rw [spectralChar_apply, scaledLegendreBasis_apply_toLp,
    inner_toLp_timeMeasure T (scaledLegendre_memLp T i) (powerFun_memLp_two hT hα),
    powerSpectralChar_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [powerFun_apply, mul_comm]

end L2Identification

/-! ### Explicit sum formula and low-order evaluations -/

section ExplicitSum

/-- Explicit polynomial-expansion formula for the Legendre-basis spectral characteristic of
$f_\alpha(t) = t^\alpha$ (`\label{eqSpFAlphaExplicit}`):
$$F_i^\alpha = \sqrt{\frac{2i + 1}{T}} \sum_{k=0}^i l_{ik} \frac{T^{\alpha + 1}}{\alpha + k + 1}$$
for $T > 0$ and $\alpha > -1$. -/
theorem powerSpectralChar_eq_sum {T α : ℝ} (hT : 0 < T) (hα : -1 < α) (i : ℕ) :
    powerSpectralChar T α i =
      Real.sqrt ((2 * (i : ℝ) + 1) / T) *
        ∑ k ∈ Finset.range (i + 1), legendreCoeffL i k * (T ^ (α + 1) / (α + (k : ℝ) + 1)) := by
  rw [powerSpectralChar_def]
  have hcongr :
      ∫ t in Set.Ioo 0 T, t ^ α * scaledLegendre T i t =
        ∫ t in Set.Ioo 0 T,
          Real.sqrt ((2 * (i : ℝ) + 1) / T) *
            ∑ k ∈ Finset.range (i + 1),
              (legendreCoeffL i k / T ^ k) * t ^ (α + (k : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [scaledLegendre_eq_sum hT i t, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_add ht.1, Real.rpow_natCast]
    ring
  rw [hcongr, integral_const_mul]
  congr 1
  have hint : ∀ k ∈ Finset.range (i + 1),
      IntegrableOn (fun t : ℝ ↦ (legendreCoeffL i k / T ^ k) * t ^ (α + (k : ℝ)))
        (Set.Ioo 0 T) := fun k _ ↦
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).const_mul _
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_Ioo_rpow hT (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  have hpow : T ^ (α + (k : ℝ) + 1) = T ^ (α + 1) * T ^ k := by
    rw [show α + (k : ℝ) + 1 = (α + 1) + (k : ℝ) by ring, Real.rpow_add hT, Real.rpow_natCast]
  rw [hpow]
  have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
  field_simp [hTk]

/-- Order-$0$ spectral characteristic of $f_\alpha$:
$F_0^\alpha = \frac{T^\alpha \sqrt{T}}{\alpha + 1}$. -/
theorem powerSpectralChar_zero {T α : ℝ} (hT : 0 < T) (hα : -1 < α) :
    powerSpectralChar T α 0 = T ^ α * Real.sqrt T / (α + 1) := by
  rw [powerSpectralChar_eq_sum hT hα 0]
  simp only [Nat.cast_zero, mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
    legendreCoeffL_zero, pow_zero, one_mul, add_zero]
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, ← mul_div_assoc, rpow_add_one_div_sqrt hT]

/-- Order-$1$ spectral characteristic of $f_\alpha$:
$F_1^\alpha = T^\alpha \sqrt{T} \frac{\sqrt{3}\,\alpha}{(\alpha + 1)(\alpha + 2)}$. -/
theorem powerSpectralChar_one {T α : ℝ} (hT : 0 < T) (hα : -1 < α) :
    powerSpectralChar T α 1 =
      T ^ α * Real.sqrt T * (Real.sqrt 3 * α / ((α + 1) * (α + 2))) := by
  rw [powerSpectralChar_eq_sum hT hα 1, Finset.sum_range_succ, Finset.sum_range_one]
  have hl0 : legendreCoeffL 1 0 = -1 := by simp [legendreCoeffL_def]
  have hl1 : legendreCoeffL 1 1 = 2 := by
    rw [legendreCoeffL_def]
    norm_num [Nat.choose]
  rw [hl0, hl1]
  have hα1 : α + 1 ≠ 0 := by linarith
  have hα2 : α + 2 ≠ 0 := by linarith
  have h3 : (2 * ((1 : ℕ) : ℝ) + 1) = 3 := by norm_num
  rw [h3, show (-1 : ℝ) * (T ^ (α + 1) / (α + ((0 : ℕ) : ℝ) + 1)) +
      2 * (T ^ (α + 1) / (α + ((1 : ℕ) : ℝ) + 1)) =
      T ^ (α + 1) * (2 / (α + 2) - 1 / (α + 1)) by push_cast; ring,
    ← mul_assoc, sqrt_div_mul_rpow_add_one hT (by norm_num : (0 : ℝ) ≤ 3)]
  field_simp [hα1, hα2]
  ring

end ExplicitSum

/-! ### Three-term recurrence and Theorem 2 -/

section Theorem2

/-- Three-term recurrence for the Legendre-basis spectral characteristic of $f_\alpha$
(`\label{eqSpFAlphaImplicitAux2}`):
$$-\frac{\alpha + i + 2}{\sqrt{2i + 3}} F_{i + 1}^\alpha =
\sqrt{2i + 1} F_i^\alpha - \frac{\alpha - i + 1}{\sqrt{2i - 1}} F_{i - 1}^\alpha$$
for $T > 0$, $\alpha > -1$, and $i \ge 1$. -/
theorem powerSpectralChar_three_term_recurrence {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    {i : ℕ} (hi : 1 ≤ i) :
    -((α + (i : ℝ) + 2) / Real.sqrt (2 * (i : ℝ) + 3)) * powerSpectralChar T α (i + 1) =
      Real.sqrt (2 * (i : ℝ) + 1) * powerSpectralChar T α i -
        ((α - (i : ℝ) + 1) / Real.sqrt (2 * (i : ℝ) - 1)) * powerSpectralChar T α (i - 1) := by
  have hrec_int :
      (2 * Real.sqrt (2 * (i : ℝ) + 1) / T) *
          (∫ t in Set.Ioo 0 T, t ^ (α + 1) * scaledLegendre T i t) -
        Real.sqrt (2 * (i : ℝ) + 1) * powerSpectralChar T α i =
      (((i : ℝ) + 1) / Real.sqrt (2 * (i : ℝ) + 3)) * powerSpectralChar T α (i + 1) +
        ((i : ℝ) / Real.sqrt (2 * (i : ℝ) - 1)) * powerSpectralChar T α (i - 1) := by
    have hpt :
        ∫ t in Set.Ioo 0 T,
            ((2 * Real.sqrt (2 * (i : ℝ) + 1) / T) * (t ^ (α + 1) * scaledLegendre T i t) -
              Real.sqrt (2 * (i : ℝ) + 1) * (t ^ α * scaledLegendre T i t)) =
          ∫ t in Set.Ioo 0 T,
            ((((i : ℝ) + 1) / Real.sqrt (2 * (i : ℝ) + 3)) *
                (t ^ α * scaledLegendre T (i + 1) t) +
              ((i : ℝ) / Real.sqrt (2 * (i : ℝ) - 1)) *
                (t ^ α * scaledLegendre T (i - 1) t)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have h3 := scaledLegendre_three_term_recurrence hT hi t
      have hpow : t ^ (α + 1) = t ^ α * t := Real.rpow_add_one ht.1.ne' α
      rw [hpow]
      linear_combination t ^ α * h3
    have hi0 := integrableOn_Ioo_rpow_mul_scaledLegendre hT hα i
    have hi1 := integrableOn_Ioo_rpow_mul_scaledLegendre hT hα (i + 1)
    have him := integrableOn_Ioo_rpow_mul_scaledLegendre hT hα (i - 1)
    have hip := integrableOn_Ioo_rpow_mul_scaledLegendre (α := α + 1) hT (by linarith) i
    rw [integral_sub (hip.const_mul _) (hi0.const_mul _),
      integral_add (hi1.const_mul _) (him.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hpt
    rw [powerSpectralChar_def, powerSpectralChar_def, powerSpectralChar_def]
    exact hpt
  have hibp := powerSpectralChar_ibp hT hα hi
  linear_combination hrec_int - hibp

/-- **Theorem 2** (recurrence form, `\label{eqSpFAlphaImplicit}`): for $T > 0$, $\alpha > -1$,
and $i \in \mathbb{N}$,
$$F_{i + 1}^\alpha = \sqrt{\frac{2i + 3}{2i + 1}} \frac{\alpha - i}{\alpha + i + 2} F_i^\alpha.$$
-/
theorem powerSpectralChar_succ {T α : ℝ} (hT : 0 < T) (hα : -1 < α) (i : ℕ) :
    powerSpectralChar T α (i + 1) =
      Real.sqrt ((2 * (i : ℝ) + 3) / (2 * (i : ℝ) + 1)) *
        ((α - (i : ℝ)) / (α + (i : ℝ) + 2)) * powerSpectralChar T α i := by
  induction i with
  | zero =>
    rw [powerSpectralChar_one hT hα, powerSpectralChar_zero hT hα]
    have hα1 : α + 1 ≠ 0 := by linarith
    have hα2 : α + 2 ≠ 0 := by linarith
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, sub_zero]
    field_simp [hα1, hα2]
    ring
  | succ m ih =>
    have hrec := powerSpectralChar_three_term_recurrence hT hα (i := m + 1) (Nat.succ_pos m)
    have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have h2m3_pos : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
    have h2m5_pos : (0 : ℝ) < 2 * (m : ℝ) + 5 := by positivity
    have hs1 : Real.sqrt (2 * (m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2m1_pos).ne'
    have hs3 : Real.sqrt (2 * (m : ℝ) + 3) ≠ 0 := (Real.sqrt_pos.mpr h2m3_pos).ne'
    have hs5 : Real.sqrt (2 * (m : ℝ) + 5) ≠ 0 := (Real.sqrt_pos.mpr h2m5_pos).ne'
    have hα2 : α + (m : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hα3 : α + (m : ℝ) + 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hprev :
        ((α - (m : ℝ)) / Real.sqrt (2 * (m : ℝ) + 1)) * powerSpectralChar T α m =
          ((α + (m : ℝ) + 2) / Real.sqrt (2 * (m : ℝ) + 3)) *
            powerSpectralChar T α (m + 1) := by
      rw [ih, Real.sqrt_div h2m3_pos.le]
      field_simp [hs1, hs3, hα2]
    have hrec' :
        -((α + (m : ℝ) + 3) / Real.sqrt (2 * (m : ℝ) + 5)) *
            powerSpectralChar T α (m + 2) =
          Real.sqrt (2 * (m : ℝ) + 3) * powerSpectralChar T α (m + 1) -
            ((α - (m : ℝ)) / Real.sqrt (2 * (m : ℝ) + 1)) * powerSpectralChar T α m := by
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        show α + ((m : ℝ) + 1) + 2 = α + (m : ℝ) + 3 by ring,
        show 2 * ((m : ℝ) + 1) + 3 = 2 * (m : ℝ) + 5 by ring,
        show 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 by ring,
        show α - ((m : ℝ) + 1) + 1 = α - (m : ℝ) by ring,
        show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring] using hrec
    rw [hprev] at hrec'
    have hsq3 : Real.sqrt (2 * (m : ℝ) + 3) * Real.sqrt (2 * (m : ℝ) + 3) =
        2 * (m : ℝ) + 3 := Real.mul_self_sqrt h2m3_pos.le
    have hstep :
        -((α + (m : ℝ) + 3) / Real.sqrt (2 * (m : ℝ) + 5)) *
            powerSpectralChar T α (m + 2) =
          -((α - ((m : ℝ) + 1)) / Real.sqrt (2 * (m : ℝ) + 3)) *
            powerSpectralChar T α (m + 1) := by
      rw [hrec']
      have hcomb :
          Real.sqrt (2 * (m : ℝ) + 3) - (α + (m : ℝ) + 2) / Real.sqrt (2 * (m : ℝ) + 3) =
            -((α - ((m : ℝ) + 1)) / Real.sqrt (2 * (m : ℝ) + 3)) := by
        field_simp [hs3]
        linear_combination hsq3
      linear_combination powerSpectralChar T α (m + 1) * hcomb
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show 2 * ((m : ℝ) + 1) + 3 = 2 * (m : ℝ) + 5 by ring,
      show 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 by ring,
      show α + ((m : ℝ) + 1) + 2 = α + (m : ℝ) + 3 by ring,
      Real.sqrt_div h2m5_pos.le]
    have hcoef : -((α + (m : ℝ) + 3) / Real.sqrt (2 * (m : ℝ) + 5)) ≠ 0 := by
      exact neg_ne_zero.mpr (div_ne_zero hα3 hs5)
    apply mul_left_cancel₀ hcoef
    rw [hstep]
    field_simp [hs3, hs5, hα3]

/-- Order-$2$ spectral characteristic of $f_\alpha$:
$F_2^\alpha = T^\alpha \sqrt{T} \frac{\sqrt{5}\,\alpha(\alpha - 1)}{(\alpha + 1)(\alpha + 2)
(\alpha + 3)}$. -/
theorem powerSpectralChar_two {T α : ℝ} (hT : 0 < T) (hα : -1 < α) :
    powerSpectralChar T α 2 =
      T ^ α * Real.sqrt T *
        (Real.sqrt 5 * α * (α - 1) / ((α + 1) * (α + 2) * (α + 3))) := by
  rw [powerSpectralChar_succ hT hα 1, powerSpectralChar_one hT hα]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hα1 : α + 1 ≠ 0 := by linarith
  have hα2 : α + 2 ≠ 0 := by linarith
  have hα3 : α + 3 ≠ 0 := by linarith
  rw [show 2 * ((1 : ℕ) : ℝ) + 3 = 5 by norm_num,
    show 2 * ((1 : ℕ) : ℝ) + 1 = 3 by norm_num,
    show α + ((1 : ℕ) : ℝ) + 2 = α + 3 by push_cast; ring,
    Nat.cast_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]
  field_simp [hs3, hα1, hα2, hα3]

/-- **Theorem 2** (Pochhammer explicit form, `\label{eqSpFAlphaExplicitShort}`): for $T > 0$,
$\alpha > -1$, and $i \in \mathbb{N}$,
$$F_i^\alpha = T^\alpha \sqrt{T}\,\frac{\sqrt{2i + 1}\,\alpha^{\underline{i}}}
{(\alpha + 1)^{\overline{i + 1}}}.$$ -/
theorem powerSpectralChar_eq_pochhammer {T α : ℝ} (hT : 0 < T) (hα : -1 < α) (i : ℕ) :
    powerSpectralChar T α i =
      T ^ α * Real.sqrt T *
        (Real.sqrt (2 * (i : ℝ) + 1) * (descPochhammer ℝ i).eval α /
          (ascPochhammer ℝ (i + 1)).eval (α + 1)) := by
  induction i with
  | zero =>
    rw [powerSpectralChar_zero hT hα, descPochhammer_zero, ascPochhammer_one]
    simp [div_eq_mul_inv]
  | succ i ih =>
    rw [powerSpectralChar_succ hT hα i, ih, descPochhammer_succ_eval]
    conv_rhs => rw [ascPochhammer_succ_eval]
    have h2i1_pos : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
    have h2i3_pos : (0 : ℝ) < 2 * (i : ℝ) + 3 := by positivity
    have hs1 : Real.sqrt (2 * (i : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2i1_pos).ne'
    have hpoch : (ascPochhammer ℝ (i + 1)).eval (α + 1) ≠ 0 :=
      (ascPochhammer_pos (i + 1) (α + 1) (by linarith)).ne'
    have hα2 : α + (i : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [Real.sqrt_div h2i3_pos.le,
      show 2 * ((i + 1 : ℕ) : ℝ) + 1 = 2 * (i : ℝ) + 3 by push_cast; ring,
      show α + 1 + ((i + 1 : ℕ) : ℝ) = α + (i : ℝ) + 2 by push_cast; ring]
    field_simp [hs1, hpoch, hα2]

end Theorem2

/-! ### Remark 1: Non-negative integer exponents -/

section Remark1

/-- **Remark 1**: for a non-negative integer exponent $\alpha = n \in \mathbb{N}$,
$F_i^n = 0$ whenever $n < i$. -/
theorem powerSpectralChar_nat_eq_zero_of_lt {T : ℝ} (hT : 0 < T) {n i : ℕ} (hni : n < i) :
    powerSpectralChar T (n : ℝ) i = 0 := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [powerSpectralChar_eq_pochhammer hT hn i, descPochhammer_eval_natCast_of_lt hni]
  simp

/-- Explicit evaluation of $F^0$ (Remark 1): $F_0^0 = \sqrt{T}$ and $F_i^0 = 0$ for $i \ge 1$. -/
theorem powerSpectralChar_zero_exp {T : ℝ} (hT : 0 < T) (i : ℕ) :
    powerSpectralChar T 0 i = if i = 0 then Real.sqrt T else 0 := by
  split_ifs with h0
  · subst h0
    rw [powerSpectralChar_zero hT (by norm_num)]
    simp
  · simpa only [Nat.cast_zero] using
      powerSpectralChar_nat_eq_zero_of_lt hT (n := 0) (i := i) (Nat.pos_of_ne_zero h0)

/-- Explicit evaluation of $F^1$ (Remark 1):
$F^1 = T \sqrt{T} \cdot [1/2, \sqrt{3}/6, 0, 0, \dots]^\top$. -/
theorem powerSpectralChar_one_exp {T : ℝ} (hT : 0 < T) (i : ℕ) :
    powerSpectralChar T 1 i =
      if i = 0 then T * Real.sqrt T * (1 / 2)
      else if i = 1 then T * Real.sqrt T * (Real.sqrt 3 / 6)
      else 0 := by
  split_ifs with h0 h1
  · subst h0
    rw [powerSpectralChar_zero hT (by norm_num), Real.rpow_one]
    ring
  · subst h1
    rw [powerSpectralChar_one hT (by norm_num), Real.rpow_one]
    ring
  · have hlt : 1 < i := by omega
    simpa only [Nat.cast_one] using powerSpectralChar_nat_eq_zero_of_lt hT (n := 1) hlt

/-- Explicit evaluation of $F^2$ (Remark 1):
$F^2 = T^2 \sqrt{T} \cdot [1/3, \sqrt{3}/6, \sqrt{5}/30, 0, 0, \dots]^\top$. -/
theorem powerSpectralChar_two_exp {T : ℝ} (hT : 0 < T) (i : ℕ) :
    powerSpectralChar T 2 i =
      if i = 0 then T ^ 2 * Real.sqrt T * (1 / 3)
      else if i = 1 then T ^ 2 * Real.sqrt T * (Real.sqrt 3 / 6)
      else if i = 2 then T ^ 2 * Real.sqrt T * (Real.sqrt 5 / 30)
      else 0 := by
  split_ifs with h0 h1 h2
  · subst h0
    rw [powerSpectralChar_zero hT (by norm_num), Real.rpow_two]
    ring
  · subst h1
    rw [powerSpectralChar_one hT (by norm_num), Real.rpow_two]
    ring
  · subst h2
    rw [powerSpectralChar_two hT (by norm_num), Real.rpow_two]
    ring
  · have hlt : 2 < i := by omega
    simpa only [Nat.cast_ofNat] using powerSpectralChar_nat_eq_zero_of_lt hT (n := 2) hlt

end Remark1

/-! ### Remark 2: Exponent-shift recurrences and erratum counterexample -/

section Remark2

private lemma powerSpectralChar_shift_one_mul {T α : ℝ} (hT : 0 < T) (hα : -1 < α) (i : ℕ) :
    (α - (i : ℝ) + 1) * (α + (i : ℝ) + 2) * powerSpectralChar T (α + 1) i =
      T * (α + 1) ^ 2 * powerSpectralChar T α i := by
  rw [powerSpectralChar_eq_pochhammer hT (by linarith) i,
    powerSpectralChar_eq_pochhammer hT hα i, Real.rpow_add_one hT.ne']
  have hdesc : (α - (i : ℝ) + 1) * (descPochhammer ℝ i).eval (α + 1) =
      (α + 1) * (descPochhammer ℝ i).eval α := by
    induction i with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_eval, descPochhammer_succ_eval]
      push_cast
      have h1 : α + 1 - (m : ℝ) = α - (m : ℝ) + 1 := by ring
      rw [h1]
      linear_combination (α - (m : ℝ)) * ih
  have hasc : (α + 1) * (ascPochhammer ℝ (i + 1)).eval (α + 1 + 1) =
      (ascPochhammer ℝ (i + 1)).eval (α + 1) * (α + (i : ℝ) + 2) := by
    simpa only [Nat.cast_add, Nat.cast_one,
      show α + 1 + ((i : ℝ) + 1) = α + (i : ℝ) + 2 by ring] using
      ascPochhammer_eval_succ (i + 1) (α + 1)
  have hden1 : (ascPochhammer ℝ (i + 1)).eval (α + 1) ≠ 0 :=
    (ascPochhammer_pos (i + 1) (α + 1) (by linarith)).ne'
  have hden2 : (ascPochhammer ℝ (i + 1)).eval (α + 1 + 1) ≠ 0 :=
    (ascPochhammer_pos (i + 1) (α + 1 + 1) (by linarith)).ne'
  field_simp [hden1, hden2]
  calc
    (α - (i : ℝ) + 1) * (α + (i : ℝ) + 2) * (descPochhammer ℝ i).eval (α + 1) *
        (ascPochhammer ℝ (i + 1)).eval (α + 1)
      = ((α - (i : ℝ) + 1) * (descPochhammer ℝ i).eval (α + 1)) *
          ((ascPochhammer ℝ (i + 1)).eval (α + 1) * (α + (i : ℝ) + 2)) := by ring
    _ = ((α + 1) * (descPochhammer ℝ i).eval α) *
          ((α + 1) * (ascPochhammer ℝ (i + 1)).eval (α + 1 + 1)) := by
        rw [hdesc, ← hasc]
    _ = (α + 1) ^ 2 * (ascPochhammer ℝ (i + 1)).eval (α + 1 + 1) *
          (descPochhammer ℝ i).eval α := by ring

/-- **Remark 2** (unconditional cleared-denominator exponent-shift identity):
$$(\alpha - i + 1)^{\overline{k}} (\alpha + i + 2)^{\overline{k}} F_i^{\alpha + k} =
T^k [(\alpha + 1)^{\overline{k}}]^2 F_i^\alpha$$
holds for all $T > 0$, $\alpha > -1$, and $i, k \in \mathbb{N}$ without pole exclusions. -/
theorem powerSpectralChar_shift_mul {T α : ℝ} (hT : 0 < T) (hα : -1 < α) (i k : ℕ) :
    (ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) *
        (ascPochhammer ℝ k).eval (α + (i : ℝ) + 2) *
        powerSpectralChar T (α + (k : ℝ)) i =
      T ^ k * ((ascPochhammer ℝ k).eval (α + 1)) ^ 2 * powerSpectralChar T α i := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      Nat.cast_add, Nat.cast_one, ← add_assoc, pow_succ]
    have hstep := powerSpectralChar_shift_one_mul hT
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < α + (k : ℝ)) i
    calc
      (ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) * (α - (i : ℝ) + 1 + (k : ℝ)) *
          ((ascPochhammer ℝ k).eval (α + (i : ℝ) + 2) * (α + (i : ℝ) + 2 + (k : ℝ))) *
          powerSpectralChar T (α + (k : ℝ) + 1) i
        = (ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) *
            (ascPochhammer ℝ k).eval (α + (i : ℝ) + 2) *
            ((α + (k : ℝ) - (i : ℝ) + 1) * (α + (k : ℝ) + (i : ℝ) + 2) *
              powerSpectralChar T (α + (k : ℝ) + 1) i) := by ring
      _ = (ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) *
            (ascPochhammer ℝ k).eval (α + (i : ℝ) + 2) *
            (T * (α + (k : ℝ) + 1) ^ 2 * powerSpectralChar T (α + (k : ℝ)) i) := by
          rw [hstep]
      _ = T * (α + 1 + (k : ℝ)) ^ 2 *
            ((ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) *
              (ascPochhammer ℝ k).eval (α + (i : ℝ) + 2) *
              powerSpectralChar T (α + (k : ℝ)) i) := by ring
      _ = T * (α + 1 + (k : ℝ)) ^ 2 *
            (T ^ k * ((ascPochhammer ℝ k).eval (α + 1)) ^ 2 * powerSpectralChar T α i) := by
          rw [ih]
      _ = T ^ k * T * ((ascPochhammer ℝ k).eval (α + 1) * (α + 1 + (k : ℝ))) ^ 2 *
            powerSpectralChar T α i := by ring

/-- **Remark 2** (one-step exponent-shift recurrence):
$$F_i^{\alpha + 1} = \frac{T (\alpha + 1)^2}{(\alpha - i + 1)(\alpha + i + 2)} F_i^\alpha$$
for $T > 0$, $\alpha > -1$, and $\alpha - i + 1 \ne 0$. -/
theorem powerSpectralChar_add_one {T α : ℝ} (hT : 0 < T) (hα : -1 < α) {i : ℕ}
    (hne : α - (i : ℝ) + 1 ≠ 0) :
    powerSpectralChar T (α + 1) i =
      (T * (α + 1) ^ 2 / ((α - (i : ℝ) + 1) * (α + (i : ℝ) + 2))) *
        powerSpectralChar T α i := by
  have hmul := powerSpectralChar_shift_one_mul hT hα i
  have hpos : α + (i : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hden : (α - (i : ℝ) + 1) * (α + (i : ℝ) + 2) ≠ 0 := mul_ne_zero hne hpos
  apply mul_left_cancel₀ hden
  rw [hmul]
  field_simp [hne, hpos]

/-- **Remark 2** (general $k$-step exponent-shift recurrence, guarded
`\label{eqSpFAlphaImplicitAlpha}`):
$$F_i^{\alpha + k} = \frac{T^k [(\alpha + 1)^{\overline{k}}]^2}
{(\alpha - i + 1)^{\overline{k}} (\alpha + i + 2)^{\overline{k}}} F_i^\alpha$$
for $T > 0$, $\alpha > -1$, and $(\alpha - i + 1)^{\overline{k}} \ne 0$. -/
theorem powerSpectralChar_add_nat {T α : ℝ} (hT : 0 < T) (hα : -1 < α) {i k : ℕ}
    (hne : (ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) ≠ 0) :
    powerSpectralChar T (α + (k : ℝ)) i =
      (T ^ k * ((ascPochhammer ℝ k).eval (α + 1)) ^ 2 /
        ((ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) *
          (ascPochhammer ℝ k).eval (α + (i : ℝ) + 2))) *
        powerSpectralChar T α i := by
  have hmul := powerSpectralChar_shift_mul hT hα i k
  have hpos : (0 : ℝ) < (ascPochhammer ℝ k).eval (α + (i : ℝ) + 2) :=
    ascPochhammer_pos k (α + (i : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hden :
      (ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) *
        (ascPochhammer ℝ k).eval (α + (i : ℝ) + 2) ≠ 0 :=
    mul_ne_zero hne hpos.ne'
  apply mul_left_cancel₀ hden
  rw [hmul]
  field_simp [hden]

/-- **Remark 2** (non-integer corollary): when $\alpha > -1$ is not a non-negative integer,
the pole condition $(\alpha - i + 1)^{\overline{k}} \ne 0$ holds automatically for all
$i, k \in \mathbb{N}$, so the $k$-step exponent-shift recurrence holds unconditionally. -/
theorem powerSpectralChar_add_nat_of_not_int {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    (hα_nat : ∀ m : ℕ, α ≠ (m : ℝ)) (i k : ℕ) :
    powerSpectralChar T (α + (k : ℝ)) i =
      (T ^ k * ((ascPochhammer ℝ k).eval (α + 1)) ^ 2 /
        ((ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) *
          (ascPochhammer ℝ k).eval (α + (i : ℝ) + 2))) *
        powerSpectralChar T α i := by
  refine powerSpectralChar_add_nat hT hα ?_
  intro hzero
  obtain ⟨j, _, hj⟩ := (ascPochhammer_eval_eq_zero_iff k (α - (i : ℝ) + 1)).mp hzero
  have hji : j + 1 ≤ i := by
    by_contra hlt
    have hge : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show i ≤ j by omega)
    linarith
  have hα_eq : α = ((i - 1 - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  exact hα_nat (i - 1 - j) hα_eq

/-- **Source erratum witness for Remark 2, Eq. `\label{eqSpFAlphaImplicitAlpha}`**: the printed
unguarded universal formula fails at $T = 1$, $\alpha = 0$, $i = 1$, $k = 1$ (which satisfies
$T > 0$ and $\alpha > -1/2$), where $F_1^1 = \sqrt{3}/6 \ne 0$ while $F_1^0 = 0$ and the printed
denominator $(\alpha - i + 1)^{\overline{1}} = 0$ vanishes. -/
theorem powerSpectralChar_shift_printed_false :
    ¬ ∀ (T α : ℝ), 0 < T → -1 / 2 < α → ∀ (i k : ℕ),
      powerSpectralChar T (α + (k : ℝ)) i =
        (T ^ k * ((ascPochhammer ℝ k).eval (α + 1)) ^ 2 /
          ((ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) *
            (ascPochhammer ℝ k).eval (α + (i : ℝ) + 2))) *
          powerSpectralChar T α i := by
  intro h
  have hbad := h 1 0 one_pos (by norm_num) 1 1
  have hlhs : powerSpectralChar 1 (0 + ((1 : ℕ) : ℝ)) 1 = Real.sqrt 3 / 6 := by
    rw [Nat.cast_one, zero_add, powerSpectralChar_one_exp one_pos 1]
    norm_num
  have hrhs : powerSpectralChar 1 0 1 = 0 := by
    rw [powerSpectralChar_zero_exp one_pos 1]
    norm_num
  rw [hlhs, hrhs, mul_zero] at hbad
  have hpos : (0 : ℝ) < Real.sqrt 3 / 6 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  linarith

end Remark2

end Papers.arxiv_2412_12207
