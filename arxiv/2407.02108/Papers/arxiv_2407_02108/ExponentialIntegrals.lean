module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02108.FresnelConditions
public import Papers.arxiv_2407_02108.CharacteristicsAndGluing
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Generalized
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refractive Exponential Integral Kernel and Quadrature Grid (Section 11)

Formalization of Section 11 ("Precision") of Olivier Pironneau, *"Numerical Simulation of
Polarized Light and Temperature with a Refractive Interface"*:

1. Refractive transmission angle domain $M = \{\mu : 1 - (1 - \mu^2) n^2(z) / n^2(z') > 0\}$
   and its characterization via the critical cosine $\mu_c = \sqrt{1 - n^2(z') / n^2(z)}$.
2. The refractive exponential integral kernel $J_k(z, z')$, its equivalence with the
   characteristic Snell cosine and attenuation representations, and unconditional nonnegativity.
3. Exact reduction when the refractive index $n$ is a nonzero constant to the canonical
   generalized exponential integral `Complex.expIntegralTail` (and `Real.expIntegralE1` for
   $k = 1$), together with positivity, order antitonicity, tail bound, recurrence, and the
   linear-absorption benchmark profile $\kappa(y) = 1 - y/2$.
4. The adaptive quadrature grid $\mu^j$ refining quadratically below the threshold $\mu^*$.

Uses only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_02108

noncomputable section

open MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Refractive Transmission Domain `M` and Singularity Threshold -/

/-- The refractive transmission angle domain
$M = \{\mu : 1 - (1 - \mu^2) \frac{n(z)^2}{n(z')^2} > 0\}$. -/
def transmissionAngleSet (n : ℝ → ℝ) (z z' : ℝ) : Set ℝ :=
  {μ : ℝ | 0 < 1 - (1 - μ ^ 2) * (n z / n z') ^ 2}

/-- Definitional unfolding of `transmissionAngleSet`. -/
theorem transmissionAngleSet_def :
    transmissionAngleSet = fun n z z' ↦ {μ : ℝ | 0 < 1 - (1 - μ ^ 2) * (n z / n z') ^ 2} :=
  (rfl)

/-- Membership characterization for `transmissionAngleSet`. -/
@[simp, grind =]
theorem transmissionAngleSet_mem_iff (n : ℝ → ℝ) (z z' μ : ℝ) :
    μ ∈ transmissionAngleSet n z z' ↔ 0 < 1 - (1 - μ ^ 2) * (n z / n z') ^ 2 :=
  (Iff.rfl)

/-- `transmissionAngleSet` is symmetric under negating `μ`. -/
theorem neg_mem_transmissionAngleSet_iff (n : ℝ → ℝ) (z z' μ : ℝ) :
    -μ ∈ transmissionAngleSet n z z' ↔ μ ∈ transmissionAngleSet n z z' := by
  simp only [transmissionAngleSet_mem_iff, neg_sq]

/-- At equal heights (`z' = z`) with `n z ≠ 0`, `μ ∈ transmissionAngleSet n z z` iff `μ ≠ 0`. -/
theorem mem_transmissionAngleSet_self_iff {n : ℝ → ℝ} {z μ : ℝ} (hnz : n z ≠ 0) :
    μ ∈ transmissionAngleSet n z z ↔ μ ≠ 0 := by
  rw [transmissionAngleSet_mem_iff, div_self hnz, one_pow, mul_one, sub_sub_cancel]
  exact sq_pos_iff

/-- Explicit formula $\mu_c(n(z)/n(z')) = \sqrt{1 - n^2(z')/n^2(z)}$ for the critical
cosine threshold. -/
theorem criticalCos_div_eq (n : ℝ → ℝ) (z z' : ℝ) :
    criticalCos (n z / n z') = Real.sqrt (1 - n z' ^ 2 / n z ^ 2) := by
  rw [criticalCos_apply, div_pow, one_div_div]

private theorem criticalCos_nonneg (x : ℝ) : 0 ≤ criticalCos x := by
  rw [criticalCos_apply]; exact Real.sqrt_nonneg _

private theorem criticalCos_div_sq {a b : ℝ} (hab : |b| ≤ |a|) :
    (criticalCos (a / b)) ^ 2 = 1 - (b / a) ^ 2 := by
  have hba2 : (b / a) ^ 2 ≤ 1 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [div_pow, div_le_one (sq_pos_of_ne_zero ha), sq_le_sq]; exact hab
  rw [criticalCos_apply, div_pow, one_div_div, ← div_pow]
  exact Real.sq_sqrt (sub_nonneg.mpr hba2)

/-- Singularity threshold characterization (`|n z'| < |n z|`): for `0 ≤ μ`,
`μ ∈ transmissionAngleSet n z z'` iff `criticalCos (n z / n z') < μ`. -/
theorem mem_transmissionAngleSet_iff_criticalCos {n : ℝ → ℝ} {z z' μ : ℝ} (hμ : 0 ≤ μ)
    (hnz' : n z' ≠ 0) (habs : |n z'| < |n z|) :
    μ ∈ transmissionAngleSet n z z' ↔ criticalCos (n z / n z') < μ := by
  have hr2 : 1 < (n z / n z') ^ 2 := by
    rw [div_pow, one_lt_div (sq_pos_of_ne_zero hnz'), sq_lt_sq]; exact habs
  have hr2_pos : 0 < (n z / n z') ^ 2 := zero_lt_one.trans hr2
  have hsq := criticalCos_div_sq habs.le
  rw [transmissionAngleSet_mem_iff, sub_pos]
  constructor
  · intro hlt
    have h1 : 1 - μ ^ 2 < 1 / (n z / n z') ^ 2 := (lt_div_iff₀ hr2_pos).mpr hlt
    rw [div_pow, one_div_div, ← div_pow] at h1
    have hsq_lt : (criticalCos (n z / n z')) ^ 2 < μ ^ 2 := by linarith
    exact lt_of_not_ge fun hle ↦ not_lt_of_ge (pow_le_pow_left₀ hμ hle 2) hsq_lt
  · intro hlt
    have hc0 : 0 ≤ criticalCos (n z / n z') := criticalCos_nonneg _
    have hsq_lt : (criticalCos (n z / n z')) ^ 2 < μ ^ 2 := by nlinarith
    rw [hsq] at hsq_lt
    have h1 : 1 - μ ^ 2 < 1 / (n z / n z') ^ 2 := by
      rw [div_pow, one_div_div, ← div_pow]; linarith
    exact (lt_div_iff₀ hr2_pos).mp h1

/-- Transmission domain characterization when `|n z| ≤ |n z'|` and `μ ∈ [0, 1]`:
`μ ∈ transmissionAngleSet n z z'` iff `0 < μ` or `(n z / n z') ^ 2 < 1`. -/
theorem mem_transmissionAngleSet_iff_of_abs_le {n : ℝ → ℝ} {z z' μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hnz : n z ≠ 0) (hnz' : n z' ≠ 0) (habs : |n z| ≤ |n z'|) :
    μ ∈ transmissionAngleSet n z z' ↔ 0 < μ ∨ (n z / n z') ^ 2 < 1 := by
  have hr2_pos : 0 < (n z / n z') ^ 2 := sq_pos_of_ne_zero (div_ne_zero hnz hnz')
  have hr2_le : (n z / n z') ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_ne_zero hnz'), sq_le_sq]; exact habs
  have h1mu : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  rw [transmissionAngleSet_mem_iff, sub_pos]
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    rw [le_antisymm hnot.1 hμ.1, le_antisymm hr2_le hnot.2] at hlt
    norm_num at hlt
  · rintro (hpos | hlt1)
    · have h1 : 1 - μ ^ 2 < 1 := by nlinarith
      exact (mul_le_mul_of_nonneg_left hr2_le h1mu).trans_lt (by linarith)
    · exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (sq_nonneg μ)) hr2_pos.le).trans_lt
        (by linarith)

/-- Combined `[0, 1]` characterization of `transmissionAngleSet` in both refractive regimes. -/
theorem mem_transmissionAngleSet_iff_of_mem_Icc {n : ℝ → ℝ} {z z' μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hnz : n z ≠ 0) (hnz' : n z' ≠ 0) :
    μ ∈ transmissionAngleSet n z z' ↔
      if |n z| ≤ |n z'| then 0 < μ ∨ (n z / n z') ^ 2 < 1
      else criticalCos (n z / n z') < μ := by
  split_ifs with habs
  · exact mem_transmissionAngleSet_iff_of_abs_le hμ hnz hnz' habs
  · exact mem_transmissionAngleSet_iff_criticalCos hμ.1 hnz' (lt_of_not_ge habs)

/-- When `|n z| ≤ |n z'|` (with nonzero indices), `(0, 1] ⊆ transmissionAngleSet n z z'`. -/
theorem Ioc_subset_transmissionAngleSet_of_abs_le {n : ℝ → ℝ} {z z' : ℝ}
    (hnz : n z ≠ 0) (hnz' : n z' ≠ 0) (habs : |n z| ≤ |n z'|) :
    Set.Ioc (0 : ℝ) 1 ⊆ transmissionAngleSet n z z' := fun _ hμ ↦
  (mem_transmissionAngleSet_iff_of_abs_le ⟨hμ.1.le, hμ.2⟩ hnz hnz' habs).mpr (Or.inl hμ.1)

/-- When `|n z| < |n z'|`, `[0, 1] ∩ transmissionAngleSet n z z' = [0, 1]`. -/
theorem Icc_inter_transmissionAngleSet_of_abs_lt {n : ℝ → ℝ} {z z' : ℝ}
    (hnz : n z ≠ 0) (hnz' : n z' ≠ 0) (habs : |n z| < |n z'|) :
    Set.Icc (0 : ℝ) 1 ∩ transmissionAngleSet n z z' = Set.Icc 0 1 := by
  refine inter_eq_left.mpr fun μ hμ ↦ ?_
  have hr2 : (n z / n z') ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_ne_zero hnz'), sq_lt_sq]; exact habs
  exact (mem_transmissionAngleSet_iff_of_abs_le hμ hnz hnz' habs.le).mpr (Or.inr hr2)

/-- When `|n z'| < |n z|`, `[0, 1] ∩ transmissionAngleSet n z z' = (μ_c, 1]`. -/
theorem Icc_inter_transmissionAngleSet_of_abs_gt {n : ℝ → ℝ} {z z' : ℝ}
    (hnz' : n z' ≠ 0) (habs : |n z'| < |n z|) :
    Set.Icc (0 : ℝ) 1 ∩ transmissionAngleSet n z z' =
      Set.Ioc (criticalCos (n z / n z')) 1 := by
  ext μ; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨h0, h1⟩, hM⟩
    exact ⟨(mem_transmissionAngleSet_iff_criticalCos h0 hnz' habs).mp hM, h1⟩
  · rintro ⟨hc, h1⟩
    have h0 : 0 ≤ μ := (criticalCos_nonneg _).trans hc.le
    exact ⟨⟨h0, h1⟩, (mem_transmissionAngleSet_iff_criticalCos h0 hnz' habs).mpr hc⟩

/-- When `n z = n z' ≠ 0`, `(0, 1] ⊆ transmissionAngleSet n z z'` and
`[0, 1] ∩ transmissionAngleSet n z z' = (0, 1]`. -/
theorem Icc_inter_transmissionAngleSet_eq_Ioc {n : ℝ → ℝ} {z z' : ℝ}
    (hzz' : n z = n z') (hnz : n z ≠ 0) :
    Set.Ioc (0 : ℝ) 1 ⊆ transmissionAngleSet n z z' ∧
      Set.Icc (0 : ℝ) 1 ∩ transmissionAngleSet n z z' = Set.Ioc 0 1 := by
  have hnz' : n z' ≠ 0 := hzz' ▸ hnz
  have hsub := Ioc_subset_transmissionAngleSet_of_abs_le hnz hnz' (by rw [hzz'])
  refine ⟨hsub, ?_⟩
  ext μ; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
  refine ⟨fun ⟨⟨h0, h1⟩, hM⟩ ↦ ⟨lt_of_le_of_ne h0 (fun h0' ↦ ?_), h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨⟨h0.le, h1⟩, hsub ⟨h0, h1⟩⟩⟩
  rw [transmissionAngleSet_mem_iff, hzz', div_self hnz', ← h0'] at hM; norm_num at hM

/-! ### 2. Refractive Exponential Integral Kernel `J_k(z, z')` -/

/-- Refractive exponential integral kernel
$J_k(z, z') = \int_{[0, 1] \cap M} \mu^{k - 1}
\frac{\exp\left(-\kappa_\nu \int_z^{z'} \kappa(y)
(1 - (1 - \mu^2) \frac{n^2(z)}{n^2(y)})_+^{-1/2}\,dy\right)}
{(1 - (1 - \mu^2) \frac{n^2(z)}{n^2(z')})^{1/2}}\,d\mu$. -/
def refractiveExpKernel (k : ℕ) (κν : ℝ) (κ n : ℝ → ℝ) (z z' : ℝ) : ℝ :=
  ∫ μ in Set.Icc (0 : ℝ) 1 ∩ transmissionAngleSet n z z',
    μ ^ ((k : ℤ) - 1) *
      Real.exp (-κν * ∫ y in z..z',
        κ y * (max 0 (1 - (1 - μ ^ 2) * (n z / n y) ^ 2)) ^ (-(1 / 2 : ℝ))) /
      Real.sqrt (1 - (1 - μ ^ 2) * (n z / n z') ^ 2)

/-- Definitional unfolding of `refractiveExpKernel`. -/
theorem refractiveExpKernel_def :
    refractiveExpKernel = fun (k : ℕ) (κν : ℝ) (κ n : ℝ → ℝ) (z z' : ℝ) ↦
      ∫ μ in Set.Icc (0 : ℝ) 1 ∩ transmissionAngleSet n z z',
        μ ^ ((k : ℤ) - 1) *
          Real.exp (-κν * ∫ y in z..z',
            κ y * (max 0 (1 - (1 - μ ^ 2) * (n z / n y) ^ 2)) ^ (-(1 / 2 : ℝ))) /
          Real.sqrt (1 - (1 - μ ^ 2) * (n z / n z') ^ 2) :=
  (rfl)

/-- Pointwise evaluation of `refractiveExpKernel`. -/
@[simp, grind =]
theorem refractiveExpKernel_apply (k : ℕ) (κν : ℝ) (κ n : ℝ → ℝ) (z z' : ℝ) :
    refractiveExpKernel k κν κ n z z' =
      ∫ μ in Set.Icc (0 : ℝ) 1 ∩ transmissionAngleSet n z z',
        μ ^ ((k : ℤ) - 1) *
          Real.exp (-κν * ∫ y in z..z',
            κ y * (max 0 (1 - (1 - μ ^ 2) * (n z / n y) ^ 2)) ^ (-(1 / 2 : ℝ))) /
          Real.sqrt (1 - (1 - μ ^ 2) * (n z / n z') ^ 2) :=
  (rfl)

private theorem max_zero_rpow_neg_half (a : ℝ) :
    (max 0 a) ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
  by_cases ha : 0 < a
  · rw [max_eq_right ha.le, Real.rpow_neg ha.le, Real.sqrt_eq_rpow]
  · have hle : a ≤ 0 := not_lt.mp ha
    rw [max_eq_left hle, Real.zero_rpow (by norm_num), Real.sqrt_eq_zero'.mpr hle, inv_zero]

/-- Pointwise equality relating the positive-part inverse square root in `refractiveExpKernel`
to `charSnellCos`. -/
theorem posPart_rpow_neg_half_eq_inv_charSnellCos (n : ℝ → ℝ) (z μ y : ℝ) :
    (max 0 (1 - (1 - μ ^ 2) * (n z / n y) ^ 2)) ^ (-(1 / 2 : ℝ)) =
      (charSnellCos n z μ y)⁻¹ := by
  rw [charSnellCos_apply, snellCos_apply, mul_comm (1 - μ ^ 2) ((n z / n y) ^ 2),
    max_zero_rpow_neg_half]

/-- Pointwise equality relating the denominator square root in `refractiveExpKernel`
to `charSnellCos`. -/
theorem sqrt_transmission_eq_charSnellCos (n : ℝ → ℝ) (z μ z' : ℝ) :
    Real.sqrt (1 - (1 - μ ^ 2) * (n z / n z') ^ 2) = charSnellCos n z μ z' := by
  rw [charSnellCos_apply, snellCos_apply, mul_comm (1 - μ ^ 2) ((n z / n z') ^ 2)]

/-- Bridge rewriting `refractiveExpKernel` in terms of `charSnellCos`. -/
theorem refractiveExpKernel_eq_charSnellCos (k : ℕ) (κν : ℝ) (κ n : ℝ → ℝ) (z z' : ℝ) :
    refractiveExpKernel k κν κ n z z' =
      ∫ μ in Set.Icc (0 : ℝ) 1 ∩ transmissionAngleSet n z z',
        μ ^ ((k : ℤ) - 1) *
          Real.exp (-κν * ∫ y in z..z', κ y / charSnellCos n z μ y) /
          charSnellCos n z μ z' := by
  rw [refractiveExpKernel_apply]
  refine setIntegral_congr_fun
    (measurableSet_Icc.inter (measurableSet_lt measurable_const (by fun_prop))) fun μ _ ↦ ?_
  simp_rw [posPart_rpow_neg_half_eq_inv_charSnellCos, ← div_eq_mul_inv,
    sqrt_transmission_eq_charSnellCos]

/-- Bridge rewriting `refractiveExpKernel` in terms of `attenuation` and `charSnellCos`. -/
theorem refractiveExpKernel_eq_attenuation (k : ℕ) (κν : ℝ) (κ n : ℝ → ℝ) (z z' : ℝ) :
    refractiveExpKernel k κν κ n z z' =
      ∫ μ in Set.Icc (0 : ℝ) 1 ∩ transmissionAngleSet n z z',
        μ ^ ((k : ℤ) - 1) * attenuation (fun y ↦ κν * κ y) n z μ z z' /
          charSnellCos n z μ z' := by
  rw [refractiveExpKernel_eq_charSnellCos]
  refine setIntegral_congr_fun
    (measurableSet_Icc.inter (measurableSet_lt measurable_const (by fun_prop))) fun μ _ ↦ ?_
  have hmul := intervalIntegral.integral_const_mul (μ := volume) (a := z) (b := z') κν
    (fun y ↦ κ y / charSnellCos n z μ y)
  have hint : κν * ∫ y in z..z', κ y / charSnellCos n z μ y =
      ∫ y in z..z', (κν * κ y) / charSnellCos n z μ y := by
    rw [← hmul]; exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [attenuation_apply, neg_mul, hint]

/-- `refractiveExpKernel` is unconditionally nonnegative. -/
theorem refractiveExpKernel_nonneg (k : ℕ) (κν : ℝ) (κ n : ℝ → ℝ) (z z' : ℝ) :
    0 ≤ refractiveExpKernel k κν κ n z z' := by
  rw [refractiveExpKernel_apply]
  refine setIntegral_nonneg
    (measurableSet_Icc.inter (measurableSet_lt measurable_const (by fun_prop))) fun μ hμ ↦ ?_
  exact div_nonneg (mul_nonneg (zpow_nonneg hμ.1.1 _) (Real.exp_nonneg _)) (Real.sqrt_nonneg _)

/-! ### 3. Constant-`n` Reduction to `Complex.expIntegralTail` and `Real.expIntegralE1` -/

private theorem integrableOn_rpow_sub_two_exp_neg_div (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun μ : ℝ ↦ μ ^ ((k : ℤ) - 2) * Real.exp (-τ / μ)) (Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-(k : ℂ)) * Complex.exp (-((τ : ℂ) * (t : ℂ)))
  have hg := Complex.integrableOn_expIntegralTail_integrand (z := (k : ℂ)) hτ
  have himg : (fun μ : ℝ ↦ μ⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨μ, ⟨hμ0, hμ1⟩, h⟩ ↦ h ▸ (one_lt_inv₀ hμ0).mpr hμ1,
      fun ht ↦ ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩⟩
  have hderiv : ∀ μ ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(μ ^ 2)⁻¹) (Ioo 0 1) μ :=
    fun μ hμ ↦ (hasDerivAt_inv hμ.1.ne').hasDerivWithinAt
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
    inv_injective.injOn] at hg
  have hre : IntegrableOn (fun μ : ℝ ↦ Complex.reCLM (|-(μ ^ 2)⁻¹| • g μ⁻¹)) (Ioo (0 : ℝ) 1) :=
    Complex.reCLM.integrable_comp hg
  refine hre.congr_fun (fun μ hμ ↦ ?_) measurableSet_Ioo
  have hμ0 : 0 < μ := hμ.1
  have hpow : ((μ⁻¹ : ℝ) : ℂ) ^ (-(k : ℂ)) = ((μ ^ (k : ℤ) : ℝ) : ℂ) := by
    rw [show -(k : ℂ) = (((-(k : ℤ) : ℤ) : ℂ)) by push_cast; rfl, Complex.cpow_intCast,
      Complex.ofReal_inv, inv_zpow, zpow_neg, inv_inv, Complex.ofReal_zpow]
  have hzpow : (μ ^ 2)⁻¹ * μ ^ (k : ℤ) = μ ^ ((k : ℤ) - 2) := by
    rw [sub_eq_add_neg, zpow_add₀ hμ0.ne', zpow_neg, ← zpow_natCast μ 2, mul_comm]; rfl
  change (|-(μ ^ 2)⁻¹| • g μ⁻¹).re = _
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hμ0)), Complex.real_smul]
  dsimp only [g]
  rw [hpow, ← Complex.ofReal_mul τ μ⁻¹, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul (μ ^ (k : ℤ)), ← Complex.ofReal_mul (μ ^ 2)⁻¹, Complex.ofReal_re,
    ← mul_assoc, hzpow, ← neg_mul, ← div_eq_mul_inv]

/-- When `n` is a nonzero constant, `refractiveExpKernel` reduces to the `(0, 1)` integral
representation of `E_k`. -/
theorem refractiveExpKernel_const_eq_integral_Ioo {n : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hn : ∀ y, n y = c) (k : ℕ) (κν : ℝ) (κ : ℝ → ℝ) (z z' : ℝ) :
    refractiveExpKernel k κν κ n z z' =
      ∫ μ in Set.Ioo (0 : ℝ) 1,
        μ ^ ((k : ℤ) - 2) * Real.exp (-(κν * ∫ y in z..z', κ y) / μ) := by
  have hdom : Set.Icc (0 : ℝ) 1 ∩ transmissionAngleSet n z z' = Set.Ioc 0 1 :=
    (Icc_inter_transmissionAngleSet_eq_Ioc ((hn z).trans (hn z').symm) (hn z ▸ hc)).2
  rw [refractiveExpKernel_apply, hdom, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ ?_
  have hμ0 : 0 < μ := hμ.1
  have hratio : ∀ y, 1 - (1 - μ ^ 2) * (n z / n y) ^ 2 = μ ^ 2 := fun y ↦ by
    rw [hn z, hn y, div_self hc]; ring
  have hinv_rpow : (μ ^ 2) ^ (-(1 / 2 : ℝ)) = μ⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hμ0.le]
    norm_num; exact Real.rpow_neg_one μ
  have hint_const :
      ∫ y in z..z', κ y * (max 0 (1 - (1 - μ ^ 2) * (n z / n y) ^ 2)) ^ (-(1 / 2 : ℝ)) =
        (∫ y in z..z', κ y) * μ⁻¹ := by
    rw [← intervalIntegral.integral_mul_const μ⁻¹ κ]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [hratio y, max_eq_right (sq_nonneg μ), hinv_rpow]
  rw [hint_const, hratio z', Real.sqrt_sq hμ0.le]
  have hzpow : μ ^ ((k : ℤ) - 1) / μ = μ ^ ((k : ℤ) - 2) := by
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hμ0.ne']; congr 1; ring
  have hexp_arg : -κν * ((∫ y in z..z', κ y) * μ⁻¹) = -(κν * ∫ y in z..z', κ y) / μ := by
    rw [div_eq_mul_inv]; ring
  rw [hexp_arg, mul_div_right_comm, hzpow]

/-- **Main constant-`n` reduction**: when `n` is a nonzero constant `c ≠ 0` and
`τ := κν * ∫ y in z..z', κ y > 0`, the kernel `(refractiveExpKernel k κν κ n z z' : ℂ)` equals
`Complex.expIntegralTail (k : ℂ) τ`. -/
theorem refractiveExpKernel_const_eq_expIntegralTail {n : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hn : ∀ y, n y = c) (k : ℕ) {κν : ℝ} {κ : ℝ → ℝ} {z z' : ℝ}
    (hτ : 0 < κν * ∫ y in z..z', κ y) :
    (refractiveExpKernel k κν κ n z z' : ℂ) =
      Complex.expIntegralTail (k : ℂ) (κν * ∫ y in z..z', κ y) := by
  let τ : ℝ := κν * ∫ y in z..z', κ y
  have hcomm := Complex.ofRealCLM.integral_comp_comm (integrableOn_rpow_sub_two_exp_neg_div k hτ)
  change _ = Complex.expIntegralTail (k : ℂ) τ
  rw [refractiveExpKernel_const_eq_integral_Ioo hc hn k κν κ z z']
  change Complex.ofRealCLM (∫ μ in Ioo (0 : ℝ) 1, μ ^ ((k : ℤ) - 2) * Real.exp (-τ / μ)) = _
  rw [← hcomm, Complex.expIntegralTail_eq_integral_Ioo_zero_one]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ _ ↦ ?_
  change ((μ ^ ((k : ℤ) - 2) * Real.exp (-τ / μ) : ℝ) : ℂ) =
    (μ : ℂ) ^ ((k : ℂ) - 2) * Complex.exp (-((τ : ℂ) / (μ : ℂ)))
  have hpow : ((μ ^ ((k : ℤ) - 2) : ℝ) : ℂ) = (μ : ℂ) ^ ((k : ℂ) - 2) := by
    rw [show (k : ℂ) - 2 = (((k : ℤ) - 2 : ℤ) : ℂ) by push_cast; rfl,
      Complex.cpow_intCast, Complex.ofReal_zpow]
  rw [Complex.ofReal_mul, hpow, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
    neg_div]

/-- Specialization of `refractiveExpKernel_const_eq_expIntegralTail` at `z = 0`, matching
$J_k(0, z') = E_k(\kappa_\nu \int_0^{z'} \kappa(y)\,dy)$. -/
theorem refractiveExpKernel_const_zero_eq_expIntegralTail {n : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hn : ∀ y, n y = c) (k : ℕ) {κν : ℝ} {κ : ℝ → ℝ} {z' : ℝ}
    (hτ : 0 < κν * ∫ y in (0 : ℝ)..z', κ y) :
    (refractiveExpKernel k κν κ n 0 z' : ℂ) =
      Complex.expIntegralTail (k : ℂ) (κν * ∫ y in (0 : ℝ)..z', κ y) :=
  refractiveExpKernel_const_eq_expIntegralTail hc hn k hτ

/-- Real-part representation of `refractiveExpKernel` at constant `n`. -/
theorem refractiveExpKernel_const_eq_expIntegralTail_re {n : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hn : ∀ y, n y = c) (k : ℕ) {κν : ℝ} {κ : ℝ → ℝ} {z z' : ℝ}
    (hτ : 0 < κν * ∫ y in z..z', κ y) :
    refractiveExpKernel k κν κ n z z' =
      (Complex.expIntegralTail (k : ℂ) (κν * ∫ y in z..z', κ y)).re := by
  simpa using congr_arg Complex.re (refractiveExpKernel_const_eq_expIntegralTail hc hn k hτ)

/-- Bridge for $k = 1$ at constant `n` to the classical real exponential integral
`Real.expIntegralE1`. -/
theorem refractiveExpKernel_const_one_eq_expIntegralE1 {n : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hn : ∀ y, n y = c) {κν : ℝ} {κ : ℝ → ℝ} {z z' : ℝ}
    (hτ : 0 < κν * ∫ y in z..z', κ y) :
    refractiveExpKernel 1 κν κ n z z' =
      Real.expIntegralE1 (κν * ∫ y in z..z', κ y) := by
  have h := refractiveExpKernel_const_eq_expIntegralTail hc hn 1 hτ
  rw [Nat.cast_one, Complex.expIntegralTail_one_eq_expIntegralE1 hτ] at h
  exact Complex.ofReal_inj.mp h

/-- Strict positivity of `refractiveExpKernel` when `n` is a nonzero constant and `τ > 0`. -/
theorem refractiveExpKernel_const_pos {n : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (hn : ∀ y, n y = c)
    (k : ℕ) {κν : ℝ} {κ : ℝ → ℝ} {z z' : ℝ} (hτ : 0 < κν * ∫ y in z..z', κ y) :
    0 < refractiveExpKernel k κν κ n z z' := by
  rw [refractiveExpKernel_const_eq_expIntegralTail_re hc hn k hτ]
  exact Complex.expIntegralTail_ofReal_re_pos (k : ℝ) hτ

/-- Strict antitonicity in the order `k` at constant `n` when `τ > 0`
(in particular `J_5 < J_3 < J_1`). -/
theorem refractiveExpKernel_const_strictAnti_order {n : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hn : ∀ y, n y = c) {k₁ k₂ : ℕ} (hk : k₁ < k₂) {κν : ℝ} {κ : ℝ → ℝ} {z z' : ℝ}
    (hτ : 0 < κν * ∫ y in z..z', κ y) :
    refractiveExpKernel k₂ κν κ n z z' < refractiveExpKernel k₁ κν κ n z z' := by
  rw [refractiveExpKernel_const_eq_expIntegralTail_re hc hn k₁ hτ,
    refractiveExpKernel_const_eq_expIntegralTail_re hc hn k₂ hτ]
  exact Complex.strictAnti_expIntegralTail_ofReal_re hτ (Nat.cast_lt.mpr hk)

/-- Exponential tail bound $J_k(z, z') \le e^{-\tau} / \tau$ at constant `n` for `τ > 0`. -/
theorem refractiveExpKernel_const_le_exp_neg_div {n : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hn : ∀ y, n y = c) (k : ℕ) {κν : ℝ} {κ : ℝ → ℝ} {z z' : ℝ}
    (hτ : 0 < κν * ∫ y in z..z', κ y) :
    refractiveExpKernel k κν κ n z z' ≤
      Real.exp (-(κν * ∫ y in z..z', κ y)) / (κν * ∫ y in z..z', κ y) := by
  have hnorm := Complex.norm_expIntegralTail_le_of_nonneg
    (z := (k : ℂ)) (by simp : (0 : ℝ) ≤ ((k : ℂ)).re) hτ
  rwa [← refractiveExpKernel_const_eq_expIntegralTail hc hn k hτ, Complex.norm_real,
    Real.norm_of_nonneg (refractiveExpKernel_nonneg k κν κ n z z')] at hnorm

/-- Integration-by-parts recurrence $k J_{k + 1}(z, z') + \tau J_k(z, z') = e^{-\tau}$ at
constant `n` for `τ > 0`. -/
theorem refractiveExpKernel_const_recurrence {n : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hn : ∀ y, n y = c) (k : ℕ) {κν : ℝ} {κ : ℝ → ℝ} {z z' : ℝ}
    (hτ : 0 < κν * ∫ y in z..z', κ y) :
    (k : ℝ) * refractiveExpKernel (k + 1) κν κ n z z' +
      (κν * ∫ y in z..z', κ y) * refractiveExpKernel k κν κ n z z' =
        Real.exp (-(κν * ∫ y in z..z', κ y)) := by
  have hrec := Complex.expIntegralTail_recurrence (k : ℂ) hτ
  rw [← Nat.cast_add_one, ← refractiveExpKernel_const_eq_expIntegralTail hc hn (k + 1) hτ,
    ← refractiveExpKernel_const_eq_expIntegralTail hc hn k hτ, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp] at hrec
  exact Complex.ofReal_inj.mp hrec

/-- Benchmark reduction for linear absorption: for constant `n`, `κν = 1 / 2`, and
`κ(y) = 1 - y / 2` with `0 < z' < 4`, the optical depth evaluates to `(z' - z' ^ 2 / 4) / 2 > 0`
and `refractiveExpKernel k` equals `E_k((z' - z' ^ 2 / 4) / 2)`. -/
theorem refractiveExpKernel_linear_benchmark {n : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hn : ∀ y, n y = c) (k : ℕ) {z' : ℝ} (hz0 : 0 < z') (hz4 : z' < 4) :
    (refractiveExpKernel k (1 / 2) (fun y ↦ 1 - y / 2) n 0 z' : ℂ) =
      Complex.expIntegralTail (k : ℂ) ((z' - z' ^ 2 / 4) / 2) := by
  have hint : ∫ y in (0 : ℝ)..z', (1 - y / 2) = z' - z' ^ 2 / 4 := by
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) z',
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 4) (1 - y / 2) y := fun y _ ↦
      ((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 4)).congr_deriv (by ring)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub (continuous_id.div_const 2)).intervalIntegrable 0 z')
  have hmul : (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..z', (1 - y / 2) = (z' - z' ^ 2 / 4) / 2 := by
    rw [hint]; ring
  have hτ : 0 < (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..z', (1 - y / 2) := by rw [hmul]; nlinarith
  rw [← hmul]; exact refractiveExpKernel_const_zero_eq_expIntegralTail hc hn k hτ

/-! ### 4. Adaptive Quadrature Grid Near `μ = 0` -/

/-- Adaptive quadrature grid $\mu^j$: quadratic $(j \delta\mu)^2$ when $j \delta\mu < \mu^*$
and linear $j \delta\mu$ otherwise. -/
def adaptiveMuGrid (δμ μStar : ℝ) (j : ℕ) : ℝ :=
  if (j : ℝ) * δμ < μStar then ((j : ℝ) * δμ) ^ 2 else (j : ℝ) * δμ

/-- Definitional unfolding of `adaptiveMuGrid`. -/
theorem adaptiveMuGrid_def :
    adaptiveMuGrid = fun (δμ μStar : ℝ) (j : ℕ) ↦
      if (j : ℝ) * δμ < μStar then ((j : ℝ) * δμ) ^ 2 else (j : ℝ) * δμ :=
  (rfl)

/-- Pointwise evaluation of `adaptiveMuGrid`. -/
@[simp, grind =]
theorem adaptiveMuGrid_apply (δμ μStar : ℝ) (j : ℕ) :
    adaptiveMuGrid δμ μStar j =
      if (j : ℝ) * δμ < μStar then ((j : ℝ) * δμ) ^ 2 else (j : ℝ) * δμ :=
  (rfl)

/-- `adaptiveMuGrid` is nonnegative whenever `0 ≤ δμ`. -/
theorem adaptiveMuGrid_nonneg {δμ : ℝ} (hδ : 0 ≤ δμ) (μStar : ℝ) (j : ℕ) :
    0 ≤ adaptiveMuGrid δμ μStar j := by
  rw [adaptiveMuGrid_apply]; split_ifs
  · exact sq_nonneg _
  · exact mul_nonneg (Nat.cast_nonneg j) hδ

/-- `adaptiveMuGrid` starts at `0` at index `j = 0`. -/
theorem adaptiveMuGrid_zero (δμ μStar : ℝ) : adaptiveMuGrid δμ μStar 0 = 0 := by simp

/-- On the fine sub-threshold regime `(j : ℝ) * δμ < μStar`, `adaptiveMuGrid` is quadratic. -/
theorem adaptiveMuGrid_of_lt {δμ μStar : ℝ} {j : ℕ} (h : (j : ℝ) * δμ < μStar) :
    adaptiveMuGrid δμ μStar j = ((j : ℝ) * δμ) ^ 2 := by simp [h]

/-- On the coarse regime `μStar ≤ (j : ℝ) * δμ`, `adaptiveMuGrid` is linear. -/
theorem adaptiveMuGrid_of_le {δμ μStar : ℝ} {j : ℕ} (h : μStar ≤ (j : ℝ) * δμ) :
    adaptiveMuGrid δμ μStar j = (j : ℝ) * δμ := by simp [not_lt.mpr h]

/-- For `0 < δμ` and `μStar ≤ 1`, `adaptiveMuGrid` is strictly increasing in `j` (both on each
piece and across the switch at `μStar`). -/
theorem adaptiveMuGrid_strictMono {δμ μStar : ℝ} (hδ : 0 < δμ) (hStar : μStar ≤ 1) :
    StrictMono (adaptiveMuGrid δμ μStar) := by
  intro i j hij
  have hijR : (i : ℝ) * δμ < (j : ℝ) * δμ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hδ
  have hi0 : 0 ≤ (i : ℝ) * δμ := mul_nonneg (Nat.cast_nonneg i) hδ.le
  rw [adaptiveMuGrid_apply, adaptiveMuGrid_apply]
  by_cases hi : (i : ℝ) * δμ < μStar <;> by_cases hj : (j : ℝ) * δμ < μStar
  · simp only [hi, hj, ↓reduceIte]; nlinarith
  · simp only [hi, hj, ↓reduceIte]
    have hi1 : (i : ℝ) * δμ < 1 := hi.trans_le hStar
    exact (by nlinarith : ((i : ℝ) * δμ) ^ 2 ≤ (i : ℝ) * δμ).trans_lt hijR
  · exact absurd (hijR.trans hj) hi
  · simp only [hi, hj, ↓reduceIte]; exact hijR

/-- Sub-threshold quadratic refinement: for `0 < δμ`, `0 < j`, and `(j : ℝ) * δμ < μStar ≤ 1`,
the grid point satisfies `adaptiveMuGrid δμ μStar j < (j : ℝ) * δμ`. -/
theorem adaptiveMuGrid_lt_linear {δμ μStar : ℝ} {j : ℕ} (hδ : 0 < δμ) (hj0 : 0 < j)
    (hj : (j : ℝ) * δμ < μStar) (hStar : μStar ≤ 1) :
    adaptiveMuGrid δμ μStar j < (j : ℝ) * δμ := by
  have hx0 : 0 < (j : ℝ) * δμ := mul_pos (Nat.cast_pos.mpr hj0) hδ
  have hx1 : (j : ℝ) * δμ < 1 := hj.trans_le hStar
  rw [adaptiveMuGrid_of_lt hj]; nlinarith

/-- Grid points with `(j : ℝ) * δμ ≤ 1` lie in `[0, 1]` whenever `0 ≤ δμ` and `μStar ≤ 1`. -/
theorem adaptiveMuGrid_mem_Icc {δμ μStar : ℝ} {j : ℕ} (hδ : 0 ≤ δμ) (hStar : μStar ≤ 1)
    (hj : (j : ℝ) * δμ ≤ 1) :
    adaptiveMuGrid δμ μStar j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨adaptiveMuGrid_nonneg hδ μStar j, ?_⟩
  rw [adaptiveMuGrid_apply]
  split_ifs with hlt
  · have h0 : 0 ≤ (j : ℝ) * δμ := mul_nonneg (Nat.cast_nonneg j) hδ
    have h1 : (j : ℝ) * δμ < 1 := hlt.trans_le hStar; nlinarith
  · exact hj

/-- At any transition index crossing `0 < μStar < 1`, the step size exhibits a positive jump
exceeding `μStar - μStar ^ 2 > 0`. -/
theorem adaptiveMuGrid_jump_gt {δμ μStar : ℝ} {i j : ℕ} (hδ : 0 ≤ δμ)
    (hStar0 : 0 < μStar) (hStar1 : μStar < 1)
    (hi : (i : ℝ) * δμ < μStar) (hj : μStar ≤ (j : ℝ) * δμ) :
    0 < μStar - μStar ^ 2 ∧
      μStar - μStar ^ 2 < adaptiveMuGrid δμ μStar j - adaptiveMuGrid δμ μStar i := by
  rw [adaptiveMuGrid_of_lt hi, adaptiveMuGrid_of_le hj]
  have hi0 : 0 ≤ (i : ℝ) * δμ := mul_nonneg (Nat.cast_nonneg i) hδ
  exact ⟨by nlinarith, by nlinarith⟩

end

end Papers.arxiv_2407_02108
