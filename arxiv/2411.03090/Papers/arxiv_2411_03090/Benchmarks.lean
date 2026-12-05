module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima, "Adjoint lattice kinetic scheme for topology
optimization in fluid problems", arXiv:2411.03090 (v1), https://arxiv.org/abs/2411.03090.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_03090.Interpolation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Formulations, Sensitivity Verification, and Memory Bounds for ALKS

Formalization of sensitivity verification (§2.6), dimensionless numbers and parabolic inlet
velocity profiles (§§2.6, 3.1–3.4), continuous objective and constraint functionals on
`EuclideanSpace ℝ (Fin d)` (§§3.1–3.4), and exact double-precision memory complexity comparisons
between ALKS and ALBM across all four benchmarks of `arXiv:2411.03090v1`.

## Main declarations

* **Central finite-difference sensitivity verification** (§2.6):
  `Papers.arxiv_2411_03090.centralDiffQuotient`,
  `Papers.arxiv_2411_03090.tendsto_centralDiffQuotient_of_hasDerivAt`,
  `Papers.arxiv_2411_03090.abs_centralDiffQuotient_sub_le`,
  `Papers.arxiv_2411_03090.abs_centralDiffQuotient_sub_deriv_le`,
  `Papers.arxiv_2411_03090.centralDiffQuotient_quadratic`.
* **Dimensionless numbers and inlet profiles** (§§2.6, 3.1–3.4):
  `Papers.arxiv_2411_03090.reynoldsNumber`, `Papers.arxiv_2411_03090.rayleighNumber`,
  `Papers.arxiv_2411_03090.reynoldsNumber_eq_iff`,
  `Papers.arxiv_2411_03090.rayleighNumber_scale_length`,
  `Papers.arxiv_2411_03090.parabolicProfile`, `Papers.arxiv_2411_03090.sensVerificationInlet`,
  `Papers.arxiv_2411_03090.pipeBendInlet`, `Papers.arxiv_2411_03090.heatExchangerInlet`,
  `Papers.arxiv_2411_03090.doublePipeInlet`.
* **Benchmark objective and constraint functionals** (§§3.1–3.4):
  `Papers.arxiv_2411_03090.pressureDropFunctional`,
  `Papers.arxiv_2411_03090.SatisfiesPressureDropConstraint`,
  `Papers.arxiv_2411_03090.satisfiesPressureDropConstraint_const`,
  `Papers.arxiv_2411_03090.SatisfiesVolumeConstraint`,
  `Papers.arxiv_2411_03090.satisfiesVolumeConstraint_solid_of_const_one`,
  `Papers.arxiv_2411_03090.energyLossFunctional`,
  `Papers.arxiv_2411_03090.heatExchangeObjective`,
  `Papers.arxiv_2411_03090.meanHeatedTempObjective`,
  `Papers.arxiv_2411_03090.poiseuille_constTemp_isOptimalDensity_heatExchange`.
* **Memory complexity models, Tables 1–8, and Erratum 6** (§§3.1–3.4):
  `Papers.arxiv_2411_03090.steadyNonThermalMemoryALKS`,
  `Papers.arxiv_2411_03090.steadyNonThermalMemoryALBM`,
  `Papers.arxiv_2411_03090.unsteadyNonThermalMemoryALKS`,
  `Papers.arxiv_2411_03090.unsteadyNonThermalMemoryALBM`,
  `Papers.arxiv_2411_03090.steadyThermalMemoryALKS`,
  `Papers.arxiv_2411_03090.steadyThermalMemoryALBM`,
  `Papers.arxiv_2411_03090.unsteadyThermalMemoryALKS`,
  `Papers.arxiv_2411_03090.unsteadyThermalMemoryALBM`,
  `Papers.arxiv_2411_03090.erratum_table_heatsink_alks_row1_arithmetic`.

## Source correspondence

* `main.tex` (`arXiv:2411.03090v1`):
  - §2.6: `\label{eq:inlet_flow}`, `\label{eq:sensfdm}`.
  - §3.1: Eq. 485, Tables 1–2.
  - §3.2: Eq. 564, Tables 3–4.
  - §3.3: Eq. 707, Tables 5–6.
  - §3.4: `\label{eq:objective_heatsink}`,
    Tables 7–8.

## Formalization Notes

* Table 7 (`\label{tab:heatsink_memory_usage_ALKS}`, line 928 of
  `main.tex` in `arXiv:2411.03090v1`): row 1 prints
  `141 × 161 × 12 × 8 = 3.88 MB`, whereas `141 * 161 * 12 * 8 = 2,179,296` bytes (`≈ 2.18 MB`);
  `3.88 MB` equals `201 * 201 * 12 * 8 = 3,878,496` bytes from Table 5
  (`\label{tab:heatexchanger_memory_usage_ALKS}`, line 808). Formalized in
  `erratum_table_heatsink_alks_row1_arithmetic`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03090

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Central Finite-Difference Sensitivity Verification -/

/-- Second-order central finite-difference quotient `(J (γ + ε) - J (γ - ε)) / (2 * ε)` for
verifying design sensitivities. -/
noncomputable def centralDiffQuotient (J : ℝ → ℝ) (γ ε : ℝ) : ℝ :=
  (J (γ + ε) - J (γ - ε)) / (2 * ε)

theorem centralDiffQuotient_def (J : ℝ → ℝ) (γ ε : ℝ) :
    centralDiffQuotient J γ ε = (J (γ + ε) - J (γ - ε)) / (2 * ε) := rfl

@[simp]
theorem centralDiffQuotient_const (c γ ε : ℝ) :
    centralDiffQuotient (fun _ ↦ c) γ ε = 0 := by
  simp [centralDiffQuotient]

@[simp]
theorem centralDiffQuotient_neg (J : ℝ → ℝ) (γ ε : ℝ) :
    centralDiffQuotient J γ (-ε) = centralDiffQuotient J γ ε := by
  rw [centralDiffQuotient_def, centralDiffQuotient_def, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- The central finite-difference quotient converges to `J'` as `ε → 0` (`ε ≠ 0`) whenever
`HasDerivAt J J' γ`. -/
theorem tendsto_centralDiffQuotient_of_hasDerivAt {J : ℝ → ℝ} {J' γ : ℝ}
    (hJ : HasDerivAt J J' γ) :
    Tendsto (fun ε ↦ centralDiffQuotient J γ ε) (𝓝[≠] 0) (𝓝 J') := by
  have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have h : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 (-0)) :=
          (continuous_neg (G := ℝ)).continuousAt.tendsto
        rw [neg_zero] at h
        exact h.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun ε hε ↦ neg_ne_zero.mpr hε)
  have havg : Tendsto (fun ε ↦ (ε⁻¹ • (J (γ + ε) - J γ) +
      (-ε)⁻¹ • (J (γ + -ε) - J γ)) / 2) (𝓝[≠] 0) (𝓝 ((J' + J') / 2)) :=
    (hJ.tendsto_slope_zero.add (hJ.tendsto_slope_zero.comp hneg)).div_const 2
  rw [show (J' + J') / 2 = J' by ring] at havg
  refine havg.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  rw [centralDiffQuotient_def, smul_eq_mul, smul_eq_mul, ← sub_eq_add_neg]
  field_simp
  ring

/-- Second-order error bound `|centralDiffQuotient J γ ε - J' γ| ≤ M * ε ^ 2 / 6` for a
three-times differentiable function with `|J'''| ≤ M` on `[γ - |ε|, γ + |ε|]`, proved by three
applications of Cauchy's mean value theorem. -/
theorem abs_centralDiffQuotient_sub_le {J J' J'' J''' : ℝ → ℝ} {γ ε M : ℝ}
    (hε : ε ≠ 0)
    (hJc : ContinuousOn J (Icc (γ - |ε|) (γ + |ε|)))
    (hJ'c : ContinuousOn J' (Icc (γ - |ε|) (γ + |ε|)))
    (hJ''c : ContinuousOn J'' (Icc (γ - |ε|) (γ + |ε|)))
    (hJ : ∀ x ∈ Ioo (γ - |ε|) (γ + |ε|), HasDerivAt J (J' x) x)
    (hJ' : ∀ x ∈ Ioo (γ - |ε|) (γ + |ε|), HasDerivAt J' (J'' x) x)
    (hJ'' : ∀ x ∈ Ioo (γ - |ε|) (γ + |ε|), HasDerivAt J'' (J''' x) x)
    (hM : ∀ ξ ∈ Icc (γ - |ε|) (γ + |ε|), |J''' ξ| ≤ M) :
    |centralDiffQuotient J γ ε - J' γ| ≤ M * ε ^ 2 / 6 := by
  let h0 : ℝ := |ε|
  have hh0 : 0 < h0 := abs_pos.mpr hε
  let g : ℝ → ℝ := fun h ↦ J (γ + h) - J (γ - h) - 2 * h * J' γ
  let g' : ℝ → ℝ := fun h ↦ J' (γ + h) + J' (γ - h) - 2 * J' γ
  let g'' : ℝ → ℝ := fun h ↦ J'' (γ + h) - J'' (γ - h)
  let g''' : ℝ → ℝ := fun h ↦ J''' (γ + h) + J''' (γ - h)
  have hadd_sub : ∀ h ∈ Icc 0 h0, γ + h ∈ Icc (γ - h0) (γ + h0) := fun h hh ↦
    ⟨by linarith [hh.1, hh0], by linarith [hh.2]⟩
  have hsub_sub : ∀ h ∈ Icc 0 h0, γ - h ∈ Icc (γ - h0) (γ + h0) := fun h hh ↦
    ⟨by linarith [hh.2], by linarith [hh.1, hh0]⟩
  have hadd_oo : ∀ {b : ℝ}, b ≤ h0 → ∀ h ∈ Ioo 0 b, γ + h ∈ Ioo (γ - h0) (γ + h0) :=
    fun hb h hh ↦ ⟨by linarith [hh.1, hh0], by linarith [hh.2, hb]⟩
  have hsub_oo : ∀ {b : ℝ}, b ≤ h0 → ∀ h ∈ Ioo 0 b, γ - h ∈ Ioo (γ - h0) (γ + h0) :=
    fun hb h hh ↦ ⟨by linarith [hh.2, hb], by linarith [hh.1, hh0]⟩
  have hgc : ContinuousOn g (Icc 0 h0) :=
    ((hJc.comp (continuousOn_const.add continuousOn_id) hadd_sub).sub
      (hJc.comp (continuousOn_const.sub continuousOn_id) hsub_sub)).sub
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
  have hg'c : ContinuousOn g' (Icc 0 h0) :=
    ((hJ'c.comp (continuousOn_const.add continuousOn_id) hadd_sub).add
      (hJ'c.comp (continuousOn_const.sub continuousOn_id) hsub_sub)).sub continuousOn_const
  have hg''c : ContinuousOn g'' (Icc 0 h0) :=
    (hJ''c.comp (continuousOn_const.add continuousOn_id) hadd_sub).sub
      (hJ''c.comp (continuousOn_const.sub continuousOn_id) hsub_sub)
  have hgd : ∀ h ∈ Ioo 0 h0, HasDerivAt g (g' h) h := fun h hh ↦ by
    have hp : HasDerivAt (fun t ↦ J (γ + t)) (J' (γ + h)) h := by
      simpa [Function.comp_def] using
        (hJ _ (hadd_oo le_rfl h hh)).comp h ((hasDerivAt_id h).const_add γ)
    have hm : HasDerivAt (fun t ↦ J (γ - t)) (-J' (γ - h)) h := by
      simpa [Function.comp_def] using
        (hJ _ (hsub_oo le_rfl h hh)).comp h ((hasDerivAt_id h).const_sub γ)
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t * J' γ) (2 * J' γ) h := by
      simpa using ((hasDerivAt_id h).const_mul 2).mul_const (J' γ)
    convert (hp.sub hm).sub hlin using 1
    dsimp [g']; ring
  have hg'd : ∀ h ∈ Ioo 0 h0, HasDerivAt g' (g'' h) h := fun h hh ↦ by
    have hp : HasDerivAt (fun t ↦ J' (γ + t)) (J'' (γ + h)) h := by
      simpa [Function.comp_def] using
        (hJ' _ (hadd_oo le_rfl h hh)).comp h ((hasDerivAt_id h).const_add γ)
    have hm : HasDerivAt (fun t ↦ J' (γ - t)) (-J'' (γ - h)) h := by
      simpa [Function.comp_def] using
        (hJ' _ (hsub_oo le_rfl h hh)).comp h ((hasDerivAt_id h).const_sub γ)
    convert (hp.add hm).sub_const (2 * J' γ) using 1
  have hg''d : ∀ h ∈ Ioo 0 h0, HasDerivAt g'' (g''' h) h := fun h hh ↦ by
    have hp : HasDerivAt (fun t ↦ J'' (γ + t)) (J''' (γ + h)) h := by
      simpa [Function.comp_def] using
        (hJ'' _ (hadd_oo le_rfl h hh)).comp h ((hasDerivAt_id h).const_add γ)
    have hm : HasDerivAt (fun t ↦ J'' (γ - t)) (-J''' (γ - h)) h := by
      simpa [Function.comp_def] using
        (hJ'' _ (hsub_oo le_rfl h hh)).comp h ((hasDerivAt_id h).const_sub γ)
    convert hp.sub hm using 1
    dsimp [g''']; ring
  obtain ⟨c1, hc1, eq1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hh0 hgc hgd
    (fun h ↦ h ^ 3) (fun h ↦ 3 * h ^ 2) (by fun_prop)
    (fun h _ ↦ by simpa using hasDerivAt_pow 3 h)
  obtain ⟨c2, hc2, eq2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g' g'' hc1.1
    (hg'c.mono (Icc_subset_Icc_right hc1.2.le))
    (fun h hh ↦ hg'd h ⟨hh.1, hh.2.trans hc1.2⟩)
    (fun h ↦ 3 * h ^ 2) (fun h ↦ 6 * h) (by fun_prop)
    (fun h _ ↦ by convert (hasDerivAt_pow 2 h).const_mul 3 using 1; ring)
  obtain ⟨c3, hc3, eq3⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g'' g''' hc2.1
    (hg''c.mono (Icc_subset_Icc_right (hc2.2.trans hc1.2).le))
    (fun h hh ↦ hg''d h ⟨hh.1, hh.2.trans (hc2.2.trans hc1.2)⟩)
    (fun h ↦ 6 * h) (fun _ ↦ 6) (by fun_prop)
    (fun h _ ↦ by simpa using (hasDerivAt_id h).const_mul 6)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']; ring
  have hg''0 : g'' 0 = 0 := by simp [g'']
  simp only [hg0, hg'0, hg''0, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero] at eq1 eq2 eq3
  have hmul : h0 ^ 3 * (3 * c1 ^ 2 * c2 * g''' c3) = g h0 * (3 * c1 ^ 2 * (6 * c2)) := by
    calc
      h0 ^ 3 * (3 * c1 ^ 2 * c2 * g''' c3)
          = h0 ^ 3 * (3 * c1 ^ 2 * (6 * c2 * g''' c3)) / 6 := by ring
      _ = h0 ^ 3 * (3 * c1 ^ 2 * (g'' c2 * 6)) / 6 := by rw [eq3]
      _ = h0 ^ 3 * (3 * c1 ^ 2 * g'' c2) := by ring
      _ = h0 ^ 3 * (g' c1 * (6 * c2)) := by rw [eq2]
      _ = (h0 ^ 3 * g' c1) * (6 * c2) := by ring
      _ = (g h0 * (3 * c1 ^ 2)) * (6 * c2) := by rw [eq1]
      _ = g h0 * (3 * c1 ^ 2 * (6 * c2)) := by ring
  have hc1_pos : 0 < c1 := hc1.1
  have hc2_pos : 0 < c2 := hc2.1
  have hcancel : 6 * g h0 = h0 ^ 3 * g''' c3 := by
    apply mul_right_cancel₀ (by positivity : 3 * c1 ^ 2 * c2 ≠ 0)
    linarith [hmul]
  have hc3_lt : c3 < h0 := hc3.2.trans (hc2.2.trans hc1.2)
  have hbound : |g''' c3| ≤ 2 * M := by
    have h1M := hM (γ + c3) (hadd_sub c3 ⟨hc3.1.le, hc3_lt.le⟩)
    have h2M := hM (γ - c3) (hsub_sub c3 ⟨hc3.1.le, hc3_lt.le⟩)
    calc
      |g''' c3| = |J''' (γ + c3) + J''' (γ - c3)| := rfl
      _ ≤ |J''' (γ + c3)| + |J''' (γ - c3)| := abs_add_le _ _
      _ ≤ 2 * M := by linarith
  have hgh0 : 6 * |g h0| ≤ 2 * M * h0 ^ 3 := by
    have h1 : 6 * |g h0| = h0 ^ 3 * |g''' c3| := by
      calc
        6 * |g h0| = |6| * |g h0| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        _ = |6 * g h0| := (abs_mul 6 (g h0)).symm
        _ = |h0 ^ 3 * g''' c3| := by rw [hcancel]
        _ = |h0 ^ 3| * |g''' c3| := abs_mul _ _
        _ = h0 ^ 3 * |g''' c3| := by rw [abs_of_pos (pow_pos hh0 3)]
    nlinarith [pow_pos hh0 3]
  have hdiff : centralDiffQuotient J γ ε - J' γ = g h0 / (2 * h0) := by
    rcases le_or_gt 0 ε with hpos | hneg
    · have hh : h0 = ε := abs_of_nonneg hpos
      rw [hh, centralDiffQuotient_def]; dsimp [g]; field_simp
    · have hh : h0 = -ε := abs_of_neg hneg
      rw [hh, centralDiffQuotient_def]
      dsimp [g]
      rw [sub_neg_eq_add, show γ + -ε = γ - ε by ring]
      field_simp
      ring
  rw [hdiff, abs_div, abs_of_pos (show 0 < 2 * h0 by positivity),
    div_le_iff₀ (show 0 < 2 * h0 by positivity)]
  calc
    |g h0| ≤ 2 * M * h0 ^ 3 / 6 := by linarith
    _ = M * h0 ^ 2 / 6 * (2 * h0) := by ring
    _ = M * ε ^ 2 / 6 * (2 * h0) := by rw [sq_abs]

/-- Second-order accuracy `|centralDiffQuotient J γ ε - deriv J γ| ≤ M * ε ^ 2 / 6` for a
`C^3` function on `[γ - |ε|, γ + |ε|]`. -/
theorem abs_centralDiffQuotient_sub_deriv_le {J : ℝ → ℝ} {γ ε M : ℝ}
    (hε : ε ≠ 0) (hC3 : ContDiffOn ℝ 3 J (Icc (γ - |ε|) (γ + |ε|)))
    (hM : ∀ ξ ∈ Icc (γ - |ε|) (γ + |ε|),
      |iteratedDerivWithin 3 J (Icc (γ - |ε|) (γ + |ε|)) ξ| ≤ M) :
    |centralDiffQuotient J γ ε - deriv J γ| ≤ M * ε ^ 2 / 6 := by
  let s := Icc (γ - |ε|) (γ + |ε|)
  have hh0 : 0 < |ε| := abs_pos.mpr hε
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hmem : ∀ x ∈ Ioo (γ - |ε|) (γ + |ε|), s ∈ 𝓝 x := fun x hx ↦ Icc_mem_nhds hx.1 hx.2
  have hderiv : ∀ m : ℕ, m < 3 → ∀ x ∈ Ioo (γ - |ε|) (γ + |ε|),
      HasDerivAt (iteratedDerivWithin m J s) (iteratedDerivWithin (m + 1) J s x) x := by
    intro m hm x hx
    have hda : DifferentiableAt ℝ (iteratedDerivWithin m J s) x :=
      (hC3.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm) hu x
        (Ioo_subset_Icc_self hx)).differentiableAt (hmem x hx)
    rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (hmem x hx)]
    exact hda.hasDerivAt
  have hγ : iteratedDerivWithin 1 J s γ = deriv J γ := by
    rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (hmem γ ⟨by linarith, by linarith⟩)]
  rw [← hγ]
  exact abs_centralDiffQuotient_sub_le hε hC3.continuousOn
    (hC3.continuousOn_iteratedDerivWithin (by norm_num) hu)
    (hC3.continuousOn_iteratedDerivWithin (by norm_num) hu)
    (fun x hx ↦ by simpa [iteratedDerivWithin_zero] using hderiv 0 (by norm_num) x hx)
    (hderiv 1 (by norm_num)) (hderiv 2 (by norm_num)) hM

/-- The central finite-difference quotient recovers the exact derivative `2 * a * γ + b` for
every quadratic polynomial `a * x ^ 2 + b * x + c` (`ε ≠ 0`). -/
theorem centralDiffQuotient_quadratic (a b c γ ε : ℝ) (hε : ε ≠ 0) :
    centralDiffQuotient (fun x ↦ a * x ^ 2 + b * x + c) γ ε = 2 * a * γ + b := by
  rw [centralDiffQuotient_def]
  field_simp
  ring

/-! ### 2. Dimensionless Numbers and Parabolic Inlet Velocity Profiles -/

/-- Reynolds number `Re = L * u0 / ν` with characteristic length `L`, reference velocity `u0`,
and kinematic viscosity `ν`. -/
noncomputable def reynoldsNumber (L u0 ν : ℝ) : ℝ := L * u0 / ν

theorem reynoldsNumber_def (L u0 ν : ℝ) : reynoldsNumber L u0 ν = L * u0 / ν := rfl

/-- Positivity of the Reynolds number when `L`, `u0`, and `ν` are positive. -/
theorem reynoldsNumber_pos {L u0 ν : ℝ} (hL : 0 < L) (hu0 : 0 < u0) (hν : 0 < ν) :
    0 < reynoldsNumber L u0 ν :=
  div_pos (mul_pos hL hu0) hν

/-- Scaling law for the Reynolds number under independent scaling of `L`, `u0`, and `ν`. -/
theorem reynoldsNumber_scale (sL su sν L u0 ν : ℝ) :
    reynoldsNumber (sL * L) (su * u0) (sν * ν) = (sL * su / sν) * reynoldsNumber L u0 ν := by
  rw [reynoldsNumber_def, reynoldsNumber_def]
  ring

/-- Inversion of the Reynolds number relation for the reference velocity `u0` when `L ≠ 0` and
`ν ≠ 0`. -/
theorem reynoldsNumber_eq_iff {L u0 ν Re : ℝ} (hL : L ≠ 0) (hν : ν ≠ 0) :
    reynoldsNumber L u0 ν = Re ↔ u0 = Re * ν / L := by
  rw [reynoldsNumber_def, div_eq_iff hν, mul_comm L u0, eq_div_iff hL]

/-- Rayleigh number `Ra = g * β * ΔT * L ^ 3 / (ν * Kf)` for natural convection benchmarks. -/
noncomputable def rayleighNumber (g β ΔT L ν Kf : ℝ) : ℝ := g * β * ΔT * L ^ 3 / (ν * Kf)

theorem rayleighNumber_def (g β ΔT L ν Kf : ℝ) :
    rayleighNumber g β ΔT L ν Kf = g * β * ΔT * L ^ 3 / (ν * Kf) := rfl

/-- Positivity of the Rayleigh number when all physical parameters are positive. -/
theorem rayleighNumber_pos {g β ΔT L ν Kf : ℝ}
    (hg : 0 < g) (hβ : 0 < β) (hΔT : 0 < ΔT) (hL : 0 < L) (hν : 0 < ν) (hKf : 0 < Kf) :
    0 < rayleighNumber g β ΔT L ν Kf :=
  div_pos (mul_pos (mul_pos (mul_pos hg hβ) hΔT) (pow_pos hL 3)) (mul_pos hν hKf)

/-- Cubic length-scaling law for the Rayleigh number under rescaling `L ↦ c * L`. -/
theorem rayleighNumber_scale_length (g β ΔT L ν Kf c : ℝ) :
    rayleighNumber g β ΔT (c * L) ν Kf = c ^ 3 * rayleighNumber g β ΔT L ν Kf := by
  rw [rayleighNumber_def, rayleighNumber_def]
  ring

/-- Parabolic channel inlet profile `u0 * (y - yMin) * (y - yMax)`. -/
def parabolicProfile (u0 yMin yMax y : ℝ) : ℝ := u0 * (y - yMin) * (y - yMax)

theorem parabolicProfile_def (u0 yMin yMax y : ℝ) :
    parabolicProfile u0 yMin yMax y = u0 * (y - yMin) * (y - yMax) := rfl

@[simp]
theorem parabolicProfile_left (u0 yMin yMax : ℝ) :
    parabolicProfile u0 yMin yMax yMin = 0 := by
  simp [parabolicProfile]

@[simp]
theorem parabolicProfile_right (u0 yMin yMax : ℝ) :
    parabolicProfile u0 yMin yMax yMax = 0 := by
  simp [parabolicProfile]

private lemma parabolicProfile_sq_eq (u0 yMin yMax y : ℝ) :
    parabolicProfile u0 yMin yMax y =
      u0 * ((y - (yMin + yMax) / 2) ^ 2 - (yMax - yMin) ^ 2 / 4) := by
  rw [parabolicProfile_def]
  ring

/-- Symmetry of the parabolic profile about the channel midpoint `(yMin + yMax) / 2`. -/
theorem parabolicProfile_symm (u0 yMin yMax y : ℝ) :
    parabolicProfile u0 yMin yMax (yMin + yMax - y) = parabolicProfile u0 yMin yMax y := by
  rw [parabolicProfile_def, parabolicProfile_def]
  ring

/-- Value of the parabolic profile at the channel midpoint `(yMin + yMax) / 2`. -/
theorem parabolicProfile_midpoint (u0 yMin yMax : ℝ) :
    parabolicProfile u0 yMin yMax ((yMin + yMax) / 2) = -u0 * (yMax - yMin) ^ 2 / 4 := by
  rw [parabolicProfile_sq_eq]
  ring

/-- Exact magnitude bound `|parabolicProfile u0 yMin yMax y| ≤ |u0| * (yMax - yMin) ^ 2 / 4`
for `y ∈ [yMin, yMax]`. -/
theorem abs_parabolicProfile_le {u0 yMin yMax y : ℝ} (hy : y ∈ Icc yMin yMax) :
    |parabolicProfile u0 yMin yMax y| ≤ |u0| * (yMax - yMin) ^ 2 / 4 := by
  have hle : (y - yMin) * (y - yMax) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hy.2)
  have hge : -((yMax - yMin) ^ 2 / 4) ≤ (y - yMin) * (y - yMax) := by
    nlinarith [sq_nonneg (y - (yMin + yMax) / 2), show (y - yMin) * (y - yMax) =
      (y - (yMin + yMax) / 2) ^ 2 - (yMax - yMin) ^ 2 / 4 by ring]
  have habs : |(y - yMin) * (y - yMax)| ≤ (yMax - yMin) ^ 2 / 4 :=
    abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (yMax - yMin)]⟩
  rw [parabolicProfile_def, mul_assoc, abs_mul]
  calc
    |u0| * |(y - yMin) * (y - yMax)| ≤ |u0| * ((yMax - yMin) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left habs (abs_nonneg u0)
    _ = |u0| * (yMax - yMin) ^ 2 / 4 := by ring

/-- Nonnegativity of `parabolicProfile` on `[yMin, yMax]` when `u0 ≤ 0` (inflow orientation). -/
theorem parabolicProfile_nonneg_of_nonpos {u0 yMin yMax y : ℝ}
    (hu0 : u0 ≤ 0) (hy : y ∈ Icc yMin yMax) : 0 ≤ parabolicProfile u0 yMin yMax y := by
  rw [parabolicProfile_def, mul_assoc]
  exact mul_nonneg_of_nonpos_of_nonpos hu0
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hy.2))

/-- Exact interval integral of the parabolic profile over `[yMin, yMax]`. -/
theorem intervalIntegral_parabolicProfile (u0 yMin yMax : ℝ) :
    ∫ y in yMin..yMax, parabolicProfile u0 yMin yMax y = -u0 * (yMax - yMin) ^ 3 / 6 := by
  let F : ℝ → ℝ := fun y ↦ u0 * ((y - yMin) ^ 3 / 3 - (yMax - yMin) * (y - yMin) ^ 2 / 2)
  have hderiv : ∀ y ∈ uIcc yMin yMax, HasDerivAt F (parabolicProfile u0 yMin yMax y) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - yMin) ^ 3 / 3) ((y - yMin) ^ 2) y := by
      have h := (((hasDerivAt_id' y).sub_const yMin).fun_pow 3).div_const 3
      convert h using 1; norm_num
    have h2 : HasDerivAt (fun t : ℝ ↦ (yMax - yMin) * (t - yMin) ^ 2 / 2)
        ((yMax - yMin) * (y - yMin)) y := by
      have h :=
        ((((hasDerivAt_id' y).sub_const yMin).fun_pow 2).const_mul (yMax - yMin)).div_const 2
      convert h using 1; norm_num; ring
    convert (h1.sub h2).const_mul u0 using 1
    rw [parabolicProfile_def]; ring
  have hint : IntervalIntegrable (parabolicProfile u0 yMin yMax) volume yMin yMax := by
    have hcont : Continuous (parabolicProfile u0 yMin yMax) := by
      rw [show parabolicProfile u0 yMin yMax = fun y ↦ u0 * (y - yMin) * (y - yMax) from
        funext (parabolicProfile_def u0 yMin yMax)]
      fun_prop
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self]
  ring

/-- Parabolic inlet velocity profile for the sensitivity verification benchmark (§2.6). -/
def sensVerificationInlet (u0 dx y : ℝ) : ℝ := parabolicProfile u0 (33 * dx) (67 * dx) y

theorem sensVerificationInlet_def (u0 dx y : ℝ) :
    sensVerificationInlet u0 dx y = parabolicProfile u0 (33 * dx) (67 * dx) y := rfl

/-- Parabolic inlet velocity profile for the pipe bend benchmark (§3.1). -/
def pipeBendInlet (u0 dx y : ℝ) : ℝ := parabolicProfile u0 (70 * dx) (90 * dx) y

theorem pipeBendInlet_def (u0 dx y : ℝ) :
    pipeBendInlet u0 dx y = parabolicProfile u0 (70 * dx) (90 * dx) y := rfl

/-- Parabolic inlet velocity profile for the heat exchanger benchmark (§3.3). -/
def heatExchangerInlet (u0 dx y : ℝ) : ℝ := parabolicProfile u0 (67 * dx) (133 * dx) y

theorem heatExchangerInlet_def (u0 dx y : ℝ) :
    heatExchangerInlet u0 dx y = parabolicProfile u0 (67 * dx) (133 * dx) y := rfl

/-- Time-periodic double-pipe inlet velocity profile (§3.2) on the two left inlets
`[17 * dx, 33 * dx]` and `[57 * dx, 83 * dx]`, vanishing elsewhere. -/
noncomputable def doublePipeInlet (u0 dx Nt y t : ℝ) : ℝ :=
  if 17 * dx ≤ y ∧ y ≤ 33 * dx then
    Real.cos (2 * Real.pi * t / Nt) * parabolicProfile u0 (17 * dx) (33 * dx) y
  else if 57 * dx ≤ y ∧ y ≤ 83 * dx then
    Real.sin (2 * Real.pi * t / Nt) * parabolicProfile u0 (57 * dx) (83 * dx) y
  else 0

theorem doublePipeInlet_def (u0 dx Nt y t : ℝ) :
    doublePipeInlet u0 dx Nt y t =
      if 17 * dx ≤ y ∧ y ≤ 33 * dx then
        Real.cos (2 * Real.pi * t / Nt) * parabolicProfile u0 (17 * dx) (33 * dx) y
      else if 57 * dx ≤ y ∧ y ≤ 83 * dx then
        Real.sin (2 * Real.pi * t / Nt) * parabolicProfile u0 (57 * dx) (83 * dx) y
      else 0 := rfl

/-- Time periodicity of `doublePipeInlet` with period `Nt` (`Nt ≠ 0`). -/
theorem doublePipeInlet_periodic (u0 dx Nt y t : ℝ) (hNt : Nt ≠ 0) :
    doublePipeInlet u0 dx Nt y (t + Nt) = doublePipeInlet u0 dx Nt y t := by
  have harg : 2 * Real.pi * (t + Nt) / Nt = 2 * Real.pi * t / Nt + 2 * Real.pi := by field_simp
  simp only [doublePipeInlet_def, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma doublePipeInlet_eval_phase (u0 dx Nt y t c s : ℝ)
    (hc : Real.cos (2 * Real.pi * t / Nt) = c) (hs : Real.sin (2 * Real.pi * t / Nt) = s) :
    doublePipeInlet u0 dx Nt y t =
      if 17 * dx ≤ y ∧ y ≤ 33 * dx then c * parabolicProfile u0 (17 * dx) (33 * dx) y
      else if 57 * dx ≤ y ∧ y ≤ 83 * dx then s * parabolicProfile u0 (57 * dx) (83 * dx) y
      else 0 := by
  rw [doublePipeInlet_def, hc, hs]

private lemma doublePipeInlet_upper_zero_dx (u0 dx y : ℝ)
    (h1 : 17 * dx ≤ y ∧ y ≤ 33 * dx) (h2 : 57 * dx ≤ y ∧ y ≤ 83 * dx) :
    parabolicProfile u0 (57 * dx) (83 * dx) y = 0 := by
  have hdx : dx = 0 := by linarith [h1.2, h2.1]
  have hy : y = 0 := by linarith [h1.1, h1.2, hdx]
  simp [parabolicProfile, hdx, hy]

/-- Phase value of `doublePipeInlet` at `t = 0`: lower inlet active, upper inactive. -/
theorem doublePipeInlet_at_zero (u0 dx Nt y : ℝ) :
    doublePipeInlet u0 dx Nt y 0 =
      if 17 * dx ≤ y ∧ y ≤ 33 * dx then parabolicProfile u0 (17 * dx) (33 * dx) y else 0 := by
  rw [doublePipeInlet_eval_phase u0 dx Nt y 0 1 0 (by simp) (by simp)]
  split_ifs <;> simp

/-- Phase value of `doublePipeInlet` at `t = Nt / 4`: lower inlet inactive, upper active. -/
theorem doublePipeInlet_at_quarter (u0 dx Nt y : ℝ) (hNt : Nt ≠ 0) :
    doublePipeInlet u0 dx Nt y (Nt / 4) =
      if 57 * dx ≤ y ∧ y ≤ 83 * dx then parabolicProfile u0 (57 * dx) (83 * dx) y else 0 := by
  have harg : 2 * Real.pi * (Nt / 4) / Nt = Real.pi / 2 := by field_simp; ring
  rw [doublePipeInlet_eval_phase u0 dx Nt y (Nt / 4) 0 1
    (by rw [harg, Real.cos_pi_div_two]) (by rw [harg, Real.sin_pi_div_two])]
  split_ifs with h1 h2
  · simp [doublePipeInlet_upper_zero_dx u0 dx y h1 h2]
  · simp
  · simp
  · rfl

/-- Phase value of `doublePipeInlet` at `t = Nt / 2`: lower inlet reversed, upper inactive. -/
theorem doublePipeInlet_at_half (u0 dx Nt y : ℝ) (hNt : Nt ≠ 0) :
    doublePipeInlet u0 dx Nt y (Nt / 2) =
      if 17 * dx ≤ y ∧ y ≤ 33 * dx then -parabolicProfile u0 (17 * dx) (33 * dx) y else 0 := by
  have harg : 2 * Real.pi * (Nt / 2) / Nt = Real.pi := by field_simp
  rw [doublePipeInlet_eval_phase u0 dx Nt y (Nt / 2) (-1) 0
    (by rw [harg, Real.cos_pi]) (by rw [harg, Real.sin_pi])]
  split_ifs <;> simp

/-- Phase value of `doublePipeInlet` at `t = 3 * Nt / 4`: lower inlet inactive, upper reversed. -/
theorem doublePipeInlet_at_three_quarters (u0 dx Nt y : ℝ) (hNt : Nt ≠ 0) :
    doublePipeInlet u0 dx Nt y (3 * Nt / 4) =
      if 57 * dx ≤ y ∧ y ≤ 83 * dx then -parabolicProfile u0 (57 * dx) (83 * dx) y else 0 := by
  have harg : 2 * Real.pi * (3 * Nt / 4) / Nt = Real.pi / 2 + Real.pi := by field_simp; ring
  rw [doublePipeInlet_eval_phase u0 dx Nt y (3 * Nt / 4) 0 (-1)
    (by rw [harg, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero])
    (by rw [harg, Real.sin_add_pi, Real.sin_pi_div_two])]
  split_ifs with h1 h2
  · simp [doublePipeInlet_upper_zero_dx u0 dx y h1 h2]
  · simp
  · simp
  · ring

/-- Push-push phase at `t = Nt / 8`: both inlets have factor `+√2 / 2`. -/
theorem doublePipeInlet_at_octant_one (u0 dx Nt y : ℝ) (hNt : Nt ≠ 0) :
    doublePipeInlet u0 dx Nt y (Nt / 8) =
      if 17 * dx ≤ y ∧ y ≤ 33 * dx then
        (Real.sqrt 2 / 2) * parabolicProfile u0 (17 * dx) (33 * dx) y
      else if 57 * dx ≤ y ∧ y ≤ 83 * dx then
        (Real.sqrt 2 / 2) * parabolicProfile u0 (57 * dx) (83 * dx) y
      else 0 := by
  have harg : 2 * Real.pi * (Nt / 8) / Nt = Real.pi / 4 := by field_simp; ring
  exact doublePipeInlet_eval_phase u0 dx Nt y (Nt / 8) (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)
    (by rw [harg, Real.cos_pi_div_four]) (by rw [harg, Real.sin_pi_div_four])

/-- Pull-push phase at `t = 3 * Nt / 8`: lower inlet has factor `-√2 / 2`, upper `+√2 / 2`. -/
theorem doublePipeInlet_at_octant_three (u0 dx Nt y : ℝ) (hNt : Nt ≠ 0) :
    doublePipeInlet u0 dx Nt y (3 * Nt / 8) =
      if 17 * dx ≤ y ∧ y ≤ 33 * dx then
        -(Real.sqrt 2 / 2) * parabolicProfile u0 (17 * dx) (33 * dx) y
      else if 57 * dx ≤ y ∧ y ≤ 83 * dx then
        (Real.sqrt 2 / 2) * parabolicProfile u0 (57 * dx) (83 * dx) y
      else 0 := by
  have harg : 2 * Real.pi * (3 * Nt / 8) / Nt = Real.pi - Real.pi / 4 := by field_simp; ring
  exact doublePipeInlet_eval_phase u0 dx Nt y (3 * Nt / 8) (-(Real.sqrt 2 / 2)) (Real.sqrt 2 / 2)
    (by rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four])
    (by rw [harg, Real.sin_pi_sub, Real.sin_pi_div_four])

/-- Pull-pull phase at `t = 5 * Nt / 8`: both inlets have factor `-√2 / 2`. -/
theorem doublePipeInlet_at_octant_five (u0 dx Nt y : ℝ) (hNt : Nt ≠ 0) :
    doublePipeInlet u0 dx Nt y (5 * Nt / 8) =
      if 17 * dx ≤ y ∧ y ≤ 33 * dx then
        -(Real.sqrt 2 / 2) * parabolicProfile u0 (17 * dx) (33 * dx) y
      else if 57 * dx ≤ y ∧ y ≤ 83 * dx then
        -(Real.sqrt 2 / 2) * parabolicProfile u0 (57 * dx) (83 * dx) y
      else 0 := by
  have harg : 2 * Real.pi * (5 * Nt / 8) / Nt = Real.pi / 4 + Real.pi := by field_simp; ring
  exact doublePipeInlet_eval_phase u0 dx Nt y (5 * Nt / 8) (-(Real.sqrt 2 / 2)) (-(Real.sqrt 2 / 2))
    (by rw [harg, Real.cos_add_pi, Real.cos_pi_div_four])
    (by rw [harg, Real.sin_add_pi, Real.sin_pi_div_four])

/-- Push-pull phase at `t = 7 * Nt / 8`: lower inlet has factor `+√2 / 2`, upper `-√2 / 2`. -/
theorem doublePipeInlet_at_octant_seven (u0 dx Nt y : ℝ) (hNt : Nt ≠ 0) :
    doublePipeInlet u0 dx Nt y (7 * Nt / 8) =
      if 17 * dx ≤ y ∧ y ≤ 33 * dx then
        (Real.sqrt 2 / 2) * parabolicProfile u0 (17 * dx) (33 * dx) y
      else if 57 * dx ≤ y ∧ y ≤ 83 * dx then
        -(Real.sqrt 2 / 2) * parabolicProfile u0 (57 * dx) (83 * dx) y
      else 0 := by
  have harg : 2 * Real.pi * (7 * Nt / 8) / Nt = 2 * Real.pi - Real.pi / 4 := by field_simp; ring
  exact doublePipeInlet_eval_phase u0 dx Nt y (7 * Nt / 8) (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2))
    (by rw [harg, Real.cos_two_pi_sub, Real.cos_pi_div_four])
    (by rw [harg, Real.sin_two_pi_sub, Real.sin_pi_div_four])

/-! ### 3. Benchmark Objective and Constraint Functionals -/

/-- Static pressure drop functional `∫ x in Γin, p x ∂μΓ - ∫ x in Γout, p x ∂μΓ` used as the
objective in the pipe bend problem (§3.1) and constraint in the heat exchanger (§3.3). -/
noncomputable def pressureDropFunctional {d : ℕ}
    (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Γin Γout : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Γin, p x ∂μΓ) - ∫ x in Γout, p x ∂μΓ

theorem pressureDropFunctional_def {d : ℕ}
    (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Γin Γout : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    pressureDropFunctional μΓ Γin Γout p = (∫ x in Γin, p x ∂μΓ) - ∫ x in Γout, p x ∂μΓ := rfl

/-- Evaluation of `pressureDropFunctional` for a spatially constant pressure field `p ≡ p0`. -/
theorem pressureDropFunctional_const {d : ℕ}
    (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Γin Γout : Set (EuclideanSpace ℝ (Fin d))) (p0 : ℝ) :
    pressureDropFunctional μΓ Γin Γout (fun _ ↦ p0) = p0 * (μΓ.real Γin - μΓ.real Γout) := by
  rw [pressureDropFunctional_def, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- Static pressure drop constraint `G = ∫_{Γin} p - ∫_{Γout} p ≤ η * Δp0` for the heat exchanger
benchmark (§3.3), guarded by finite boundary measures and
integrability. -/
def SatisfiesPressureDropConstraint {d : ℕ}
    (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Γin Γout : Set (EuclideanSpace ℝ (Fin d))) (η Δp0 : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  μΓ Γin ≠ ⊤ ∧ μΓ Γout ≠ ⊤ ∧ IntegrableOn p Γin μΓ ∧ IntegrableOn p Γout μΓ ∧
    pressureDropFunctional μΓ Γin Γout p ≤ η * Δp0

theorem satisfiesPressureDropConstraint_def {d : ℕ}
    (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Γin Γout : Set (EuclideanSpace ℝ (Fin d))) (η Δp0 : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesPressureDropConstraint μΓ Γin Γout η Δp0 p ↔
      μΓ Γin ≠ ⊤ ∧ μΓ Γout ≠ ⊤ ∧ IntegrableOn p Γin μΓ ∧ IntegrableOn p Γout μΓ ∧
        pressureDropFunctional μΓ Γin Γout p ≤ η * Δp0 := Iff.rfl

theorem satisfiesPressureDropConstraint_iff {d : ℕ}
    (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Γin Γout : Set (EuclideanSpace ℝ (Fin d))) (η Δp0 : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesPressureDropConstraint μΓ Γin Γout η Δp0 p ↔
      μΓ Γin ≠ ⊤ ∧ μΓ Γout ≠ ⊤ ∧ IntegrableOn p Γin μΓ ∧ IntegrableOn p Γout μΓ ∧
        pressureDropFunctional μΓ Γin Γout p ≤ η * Δp0 := Iff.rfl

/-- On finite-measure inlet and outlet boundaries of equal measure (`μΓ.real Γin = μΓ.real Γout`),
any spatially constant pressure field `p ≡ p0` satisfies `SatisfiesPressureDropConstraint`
whenever `0 ≤ η * Δp0`. -/
theorem satisfiesPressureDropConstraint_const {d : ℕ}
    {μΓ : Measure (EuclideanSpace ℝ (Fin d))}
    {Γin Γout : Set (EuclideanSpace ℝ (Fin d))}
    (hΓin : μΓ Γin ≠ ⊤) (hΓout : μΓ Γout ≠ ⊤)
    (heq : μΓ.real Γin = μΓ.real Γout)
    {η Δp0 : ℝ} (hη : 0 ≤ η * Δp0) (p0 : ℝ) :
    SatisfiesPressureDropConstraint μΓ Γin Γout η Δp0 (fun _ ↦ p0) := by
  rw [satisfiesPressureDropConstraint_iff]
  refine ⟨hΓin, hΓout, integrableOn_const hΓin, integrableOn_const hΓout, ?_⟩
  rw [pressureDropFunctional_const, heq, sub_self, mul_zero]
  exact hη

/-- Volume-fraction constraint `∫ x in O, γ x ∂μ ≤ Vmax * μ.real O` (§3.1), guarded by finite
domain measure `μ O ≠ ⊤` and integrability `IntegrableOn γ O μ`. -/
def SatisfiesVolumeConstraint {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (O : Set (EuclideanSpace ℝ (Fin d)))
    (Vmax : ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  μ O ≠ ⊤ ∧ IntegrableOn γ O μ ∧ ∫ x in O, γ x ∂μ ≤ Vmax * μ.real O

theorem satisfiesVolumeConstraint_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (O : Set (EuclideanSpace ℝ (Fin d)))
    (Vmax : ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesVolumeConstraint μ O Vmax γ ↔
      μ O ≠ ⊤ ∧ IntegrableOn γ O μ ∧ ∫ x in O, γ x ∂μ ≤ Vmax * μ.real O := Iff.rfl

theorem satisfiesVolumeConstraint_iff {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (O : Set (EuclideanSpace ℝ (Fin d)))
    (Vmax : ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesVolumeConstraint μ O Vmax γ ↔
      μ O ≠ ⊤ ∧ IntegrableOn γ O μ ∧ ∫ x in O, γ x ∂μ ≤ Vmax * μ.real O := Iff.rfl

/-- A constant design variable `γ ≡ Vmax` satisfies the volume constraint on any finite-measure
domain `O` (`μ O ≠ ⊤`). -/
theorem satisfiesVolumeConstraint_const {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO : μ O ≠ ⊤) (Vmax : ℝ) :
    SatisfiesVolumeConstraint μ O Vmax (fun _ ↦ Vmax) := by
  rw [satisfiesVolumeConstraint_iff]
  refine ⟨hO, integrableOn_const hO, ?_⟩
  rw [mul_comm Vmax (μ.real O), ← smul_eq_mul, ← setIntegral_const]

/-- On a domain of strictly positive finite measure (`0 < μ.real O`), an integrable density `γ`
satisfies the volume constraint if and only if its spatial average over `O` is at most `Vmax`. -/
theorem satisfiesVolumeConstraint_iff_average_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (O : Set (EuclideanSpace ℝ (Fin d)))
    (hO : 0 < μ.real O) (Vmax : ℝ) {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : IntegrableOn γ O μ) :
    SatisfiesVolumeConstraint μ O Vmax γ ↔ (∫ x in O, γ x ∂μ) / μ.real O ≤ Vmax := by
  have hOneTop : μ O ≠ ⊤ := by
    intro htop
    rw [Measure.real_def, htop, ENNReal.toReal_top] at hO
    exact lt_irrefl 0 hO
  rw [satisfiesVolumeConstraint_iff, div_le_iff₀ hO]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hOneTop, hγ, h⟩⟩

/-- Time-integrated boundary energy loss functional
`∫ t in I, ∫ x in Γ, -⟪n x, u t x⟫_ℝ * (p t x + (1 / 2) * ‖u t x‖ ^ 2) ∂μΓ ∂μI`
for the periodic double pipe benchmark (§3.2). -/
noncomputable def energyLossFunctional {d : ℕ}
    (μI : Measure ℝ) (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (I : Set ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ t in I, ∫ x in Γ, -⟪n x, u t x⟫_ℝ * (p t x + (1 / 2 : ℝ) * ‖u t x‖ ^ 2) ∂μΓ ∂μI

theorem energyLossFunctional_def {d : ℕ}
    (μI : Measure ℝ) (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (I : Set ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    energyLossFunctional μI μΓ I Γ n u p =
      ∫ t in I, ∫ x in Γ, -⟪n x, u t x⟫_ℝ * (p t x + (1 / 2 : ℝ) * ‖u t x‖ ^ 2) ∂μΓ ∂μI := rfl

/-- The energy loss functional vanishes identically when the velocity field is zero. -/
theorem energyLossFunctional_zero_vel {d : ℕ}
    (μI : Measure ℝ) (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (I : Set ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    energyLossFunctional μI μΓ I Γ n (fun _ _ ↦ 0) p = 0 := by
  simp [energyLossFunctional_def]

/-- Heat exchange objective `-∫ x in O, βγ x * (1 - T x) ∂μ` for the forced-convection heat
exchanger benchmark (§3.3). -/
noncomputable def heatExchangeObjective {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (O : Set (EuclideanSpace ℝ (Fin d)))
    (βγ T : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  -∫ x in O, βγ x * (1 - T x) ∂μ

theorem heatExchangeObjective_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (O : Set (EuclideanSpace ℝ (Fin d)))
    (βγ T : EuclideanSpace ℝ (Fin d) → ℝ) :
    heatExchangeObjective μ O βγ T = -∫ x in O, βγ x * (1 - T x) ∂μ := rfl

/-- Nonpositivity of the heat exchange objective when `0 ≤ βγ` and `T ≤ 1` pointwise. -/
theorem heatExchangeObjective_nonpos {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (O : Set (EuclideanSpace ℝ (Fin d)))
    {βγ T : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : ∀ x, 0 ≤ βγ x) (hT : ∀ x, T x ≤ 1) :
    heatExchangeObjective μ O βγ T ≤ 0 := by
  rw [heatExchangeObjective_def, neg_nonpos]
  exact integral_nonneg fun x ↦ mul_nonneg (hβ x) (sub_nonneg.mpr (hT x))

/-- Nonpositivity of the heat exchange objective when `O` is measurable and `0 ≤ βγ x`, `T x ≤ 1`
hold on `O`. -/
theorem heatExchangeObjective_nonpos_on {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO : MeasurableSet O) {βγ T : EuclideanSpace ℝ (Fin d) → ℝ}
    (hβ : ∀ x ∈ O, 0 ≤ βγ x) (hT : ∀ x ∈ O, T x ≤ 1) :
    heatExchangeObjective μ O βγ T ≤ 0 := by
  rw [heatExchangeObjective_def, neg_nonpos]
  exact setIntegral_nonneg hO fun x hx ↦ mul_nonneg (hβ x hx) (sub_nonneg.mpr (hT x hx))

/-- Space-time mean heated boundary temperature objective
`(∫ t in I, ∫ x in Γq, T t x ∂μΓ ∂μI) / (∫ _ in I, ∫ _ in Γq, (1 : ℝ) ∂μΓ ∂μI)`
for the transient natural convection heatsink (§3.4). -/
noncomputable def meanHeatedTempObjective {d : ℕ}
    (μI : Measure ℝ) (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (I : Set ℝ) (Γq : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ t in I, ∫ x in Γq, T t x ∂μΓ ∂μI) / ∫ _ in I, ∫ _ in Γq, (1 : ℝ) ∂μΓ ∂μI

theorem meanHeatedTempObjective_def {d : ℕ}
    (μI : Measure ℝ) (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (I : Set ℝ) (Γq : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    meanHeatedTempObjective μI μΓ I Γq T =
      (∫ t in I, ∫ x in Γq, T t x ∂μΓ ∂μI) / ∫ _ in I, ∫ _ in Γq, (1 : ℝ) ∂μΓ ∂μI := rfl

/-- Exact recovery of `T0` by `meanHeatedTempObjective` for a constant temperature field `T ≡ T0`
when `0 < μI.real I` and `0 < μΓ.real Γq`. -/
theorem meanHeatedTempObjective_const {d : ℕ}
    (μI : Measure ℝ) (μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (I : Set ℝ) (Γq : Set (EuclideanSpace ℝ (Fin d)))
    (hI : 0 < μI.real I) (hΓ : 0 < μΓ.real Γq) (T0 : ℝ) :
    meanHeatedTempObjective μI μΓ I Γq (fun _ _ ↦ T0) = T0 := by
  rw [meanHeatedTempObjective_def]
  simp only [setIntegral_const, smul_eq_mul, mul_one]
  have hpos : μI.real I * μΓ.real Γq ≠ 0 := (mul_pos hI hΓ).ne'
  field_simp

/-- Solid area constraint from §3.4 (`SatisfiesVolumeConstraint μ D Vmax (fun x ↦ 1 - γ x)`):
on a finite-measure design domain `D` (`μ D ≠ ⊤`), a pure fluid design `γ ≡ 1` satisfies the
solid volume-fraction bound whenever `0 ≤ Vmax`. -/
theorem satisfiesVolumeConstraint_solid_of_const_one {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : μ D ≠ ⊤) {Vmax : ℝ} (hV : 0 ≤ Vmax) :
    SatisfiesVolumeConstraint μ D Vmax (fun x ↦ 1 - (fun _ ↦ (1 : ℝ)) x) := by
  rw [satisfiesVolumeConstraint_iff]
  simp only [sub_self]
  exact ⟨hD, integrableOn_zero, by rw [integral_zero]; exact mul_nonneg hV ENNReal.toReal_nonneg⟩

/-- Concrete fluid-PDE instantiation of `IsFeasibleDensity` and `IsOptimalDensity`: using the
steady 2D Poiseuille thermal-fluid solution `(poiseuillePressure, poiseuilleVelocity, T ≡ 2)`,
solid area constraint `SatisfiesVolumeConstraint μ D Vmax (fun x ↦ 1 - γ x)`, and heat-exchange
objective `heatExchangeObjective`, the pure fluid density `γ* ≡ 1` satisfies all three governing
PDEs (`SatisfiesContinuityAt`, `SatisfiesBrinkmanNSAt`, `SatisfiesThermalEnergyAt`) everywhere,
realizes `IsFeasibleDensity` and `IsOptimalDensity`, and strictly beats suboptimal feasible
densities whenever `0 < βBar`, `0 < μ.real O`, and `0 < Vmax`. -/
theorem poiseuille_constTemp_isOptimalDensity_heatExchange
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) (O D : Set (EuclideanSpace ℝ (Fin 2)))
    (αBar qα Kf Ks qK βBar qβ ν u0 a b Vmax : ℝ) (g : EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (hO : MeasurableSet O) (hD : μ D ≠ ⊤) (hOD : O ⊆ D) (hβBar : 0 ≤ βBar) (hqβ : 0 < qβ)
    (hV : 0 ≤ Vmax) :
    let U : (EuclideanSpace ℝ (Fin 2) → ℝ) →
        ((ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) ×
          (ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ×
          (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)) :=
      fun _ ↦ (poiseuillePressure ν u0, poiseuilleVelocity u0 a b, fun _ _ ↦ 2)
    let J : (EuclideanSpace ℝ (Fin 2) → ℝ) →
        ((ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) ×
          (ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ×
          (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)) → ℝ :=
      fun γ state ↦
        heatExchangeObjective μ O (fun x ↦ heatSourceCoeff βBar qβ (γ x)) (state.2.2 0)
    let G : (EuclideanSpace ℝ (Fin 2) → ℝ) →
        ((ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) ×
          (ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ×
          (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)) → ℝ :=
      fun γ _ ↦ (∫ x in D, (1 - γ x) ∂μ) - Vmax * μ.real D
    let γStar : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    IsOptimalDensity D U J G γStar ∧
      SatisfiesVolumeConstraint μ D Vmax (fun x ↦ 1 - γStar x) ∧
      (∀ t x,
        SatisfiesContinuityAt ((U γStar).2.1 t) x ∧
          SatisfiesBrinkmanNSAt (U γStar).1 (U γStar).2.1 ν
            (fun y ↦ brinkmanAlpha αBar qα (γStar y))
            (fun s y ↦ boussinesqForce g β 2 ((U γStar).2.2 s y)) t x ∧
          SatisfiesThermalEnergyAt (U γStar).2.1 (U γStar).2.2
            (fun y ↦ thermalDiffusivityInterp Kf Ks qK (γStar y))
            (fun s y ↦ fictitiousHeatSource βBar qβ (γStar y) ((U γStar).2.2 s y)) t x) ∧
      (0 < βBar → 0 < μ.real O → 0 < Vmax →
        ∃ γ₀, IsFeasibleDensity D U G γ₀ ∧ J γStar (U γStar) < J γ₀ (U γ₀)) := by
  intro U J G γStar
  have hvol : SatisfiesVolumeConstraint μ D Vmax (fun x ↦ 1 - γStar x) :=
    satisfiesVolumeConstraint_solid_of_const_one hD hV
  have hG : G γStar (U γStar) ≤ 0 := by
    have hv := hvol.2.2
    simpa [G] using hv
  have hJstar : J γStar (U γStar) = 0 := by
    simp [J, U, γStar, heatExchangeObjective_def]
  have hJ_eq : ∀ γ : EuclideanSpace ℝ (Fin 2) → ℝ,
      J γ (U γ) = ∫ x in O, heatSourceCoeff βBar qβ (γ x) ∂μ := fun γ ↦ by
    simp only [J, U, heatExchangeObjective_def]
    have hfun : (fun x ↦ heatSourceCoeff βBar qβ (γ x) * (1 - (2 : ℝ))) =
        fun x ↦ -heatSourceCoeff βBar qβ (γ x) := by ext x; ring
    rw [hfun, integral_neg, neg_neg]
  have hopt : IsOptimalDensity D U J G γStar := by
    refine ⟨⟨isAdmissibleDensity_const D ⟨zero_le_one, le_rfl⟩, hG⟩, fun γ hγ ↦ ?_⟩
    rw [hJstar, hJ_eq]
    refine setIntegral_nonneg hO fun x hx ↦ ?_
    exact mul_nonneg hβBar (rampWeight_nonneg hqβ (hγ.1 x (hOD hx)))
  have hpde : ∀ t x,
      SatisfiesContinuityAt ((U γStar).2.1 t) x ∧
        SatisfiesBrinkmanNSAt (U γStar).1 (U γStar).2.1 ν
          (fun y ↦ brinkmanAlpha αBar qα (γStar y))
          (fun s y ↦ boussinesqForce g β 2 ((U γStar).2.2 s y)) t x ∧
        SatisfiesThermalEnergyAt (U γStar).2.1 (U γStar).2.2
          (fun y ↦ thermalDiffusivityInterp Kf Ks qK (γStar y))
          (fun s y ↦ fictitiousHeatSource βBar qβ (γStar y) ((U γStar).2.2 s y)) t x := by
    intro t x
    refine ⟨poiseuilleVelocity_satisfiesContinuityAt u0 a b t x, ?_, ?_⟩
    · simpa only [U, γStar, brinkmanAlpha_one, boussinesqForce_at_ref] using
        poiseuille_satisfiesBrinkmanNSAt ν u0 a b t x
    · simpa only [U, γStar, fictitiousHeatSource_one_gamma] using
        constTemp_satisfiesThermalEnergyAt (poiseuilleVelocity u0 a b)
          (fun y ↦ thermalDiffusivityInterp Kf Ks qK 1) 2 t x
  refine ⟨hopt, hvol, hpde, fun hβpos hμpos hVpos ↦ ?_⟩
  let c : ℝ := max 0 (1 - Vmax)
  have hc0 : 0 ≤ c := le_max_left 0 (1 - Vmax)
  have hc1 : c < 1 := max_lt zero_lt_one (by linarith)
  have hcV : 1 - c ≤ Vmax := by linarith [le_max_right (0 : ℝ) (1 - Vmax)]
  let γ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ c
  refine ⟨γ₀, ⟨isAdmissibleDensity_const D ⟨hc0, hc1.le⟩, ?_⟩, ?_⟩
  · simp only [G, γ₀, setIntegral_const, smul_eq_mul]
    have hμD : 0 ≤ μ.real D := ENNReal.toReal_nonneg
    nlinarith
  · rw [hJstar, hJ_eq]
    simp only [γ₀, setIntegral_const, smul_eq_mul]
    exact mul_pos hμpos (mul_pos hβpos (rampWeight_pos_of_mem_Ico hqβ ⟨hc0, hc1⟩))

/-! ### 4. Memory Complexity Models, Tables 1–8, and Erratum 6 -/

/-- Double-precision byte footprint of ALKS for steady non-thermal flows (Table 1). -/
def steadyNonThermalMemoryALKS (nx ny : ℕ) : ℕ := nx * ny * (8 + 2 * 10) * 8

theorem steadyNonThermalMemoryALKS_def (nx ny : ℕ) :
    steadyNonThermalMemoryALKS nx ny = nx * ny * (8 + 2 * 10) * 8 := rfl

/-- Double-precision byte footprint of ALBM for steady non-thermal flows (Table 2). -/
def steadyNonThermalMemoryALBM (nx ny : ℕ) : ℕ := nx * ny * (4 + 2 * 22) * 8

theorem steadyNonThermalMemoryALBM_def (nx ny : ℕ) :
    steadyNonThermalMemoryALBM nx ny = nx * ny * (4 + 2 * 22) * 8 := rfl

/-- Double-precision byte footprint of ALKS for unsteady non-thermal flows (Table 3). -/
def unsteadyNonThermalMemoryALKS (nx ny nt : ℕ) : ℕ := nx * ny * (8 + 2 * 8 + 2 * nt) * 8

theorem unsteadyNonThermalMemoryALKS_def (nx ny nt : ℕ) :
    unsteadyNonThermalMemoryALKS nx ny nt = nx * ny * (8 + 2 * 8 + 2 * nt) * 8 := rfl

/-- Double-precision byte footprint of ALBM for unsteady non-thermal flows (Table 4). -/
def unsteadyNonThermalMemoryALBM (nx ny nt : ℕ) : ℕ := nx * ny * (4 + 2 * 20 + 2 * nt) * 8

theorem unsteadyNonThermalMemoryALBM_def (nx ny nt : ℕ) :
    unsteadyNonThermalMemoryALBM nx ny nt = nx * ny * (4 + 2 * 20 + 2 * nt) * 8 := rfl

/-- Double-precision byte footprint of ALKS for steady thermal flows (Table 5). -/
def steadyThermalMemoryALKS (nx ny : ℕ) : ℕ := nx * ny * (12 + 2 * 16) * 8

theorem steadyThermalMemoryALKS_def (nx ny : ℕ) :
    steadyThermalMemoryALKS nx ny = nx * ny * (12 + 2 * 16) * 8 := rfl

/-- Double-precision byte footprint of ALBM for steady thermal flows (Table 6). -/
def steadyThermalMemoryALBM (nx ny : ℕ) : ℕ := nx * ny * (6 + 2 * 44) * 8

theorem steadyThermalMemoryALBM_def (nx ny : ℕ) :
    steadyThermalMemoryALBM nx ny = nx * ny * (6 + 2 * 44) * 8 := rfl

/-- Double-precision byte footprint of ALKS for unsteady thermal flows (Table 7). -/
def unsteadyThermalMemoryALKS (nx ny nt : ℕ) : ℕ := nx * ny * (12 + 2 * 13 + 3 * nt) * 8

theorem unsteadyThermalMemoryALKS_def (nx ny nt : ℕ) :
    unsteadyThermalMemoryALKS nx ny nt = nx * ny * (12 + 2 * 13 + 3 * nt) * 8 := rfl

/-- Double-precision byte footprint of ALBM for unsteady thermal flows (Table 8). -/
def unsteadyThermalMemoryALBM (nx ny nt : ℕ) : ℕ := nx * ny * (5 + 2 * 33 + 12 * nt) * 8

theorem unsteadyThermalMemoryALBM_def (nx ny nt : ℕ) :
    unsteadyThermalMemoryALBM nx ny nt = nx * ny * (5 + 2 * 33 + 12 * nt) * 8 := rfl

/-- Exact steady non-thermal memory reduction `1 - ALKS / ALBM = 5 / 12` (`≈ 41.67%`). -/
theorem steadyNonThermal_memory_reduction {nx ny : ℕ} (hx : 0 < nx) (hy : 0 < ny) :
    1 - (steadyNonThermalMemoryALKS nx ny : ℝ) / steadyNonThermalMemoryALBM nx ny = 5 / 12 := by
  rw [steadyNonThermalMemoryALKS_def, steadyNonThermalMemoryALBM_def]
  have hgrid : (nx : ℝ) * ny ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hx.ne') (Nat.cast_ne_zero.mpr hy.ne')
  push_cast
  field_simp
  norm_num

/-- Strict memory advantage `ALKS < ALBM` for all unsteady non-thermal grids and step counts. -/
theorem unsteadyNonThermal_memory_lt {nx ny : ℕ} (hx : 0 < nx) (hy : 0 < ny) (nt : ℕ) :
    unsteadyNonThermalMemoryALKS nx ny nt < unsteadyNonThermalMemoryALBM nx ny nt := by
  rw [unsteadyNonThermalMemoryALKS_def, unsteadyNonThermalMemoryALBM_def]
  have hgrid : 0 < nx * ny := Nat.mul_pos hx hy
  nlinarith

/-- In unsteady non-thermal simulations, `ALKS / ALBM → 1` as `nt → ∞` since both schemes store
the full velocity time history `(u_x, u_y)`. -/
theorem tendsto_unsteadyNonThermal_memory_ratio {nx ny : ℕ} (hx : 0 < nx) (hy : 0 < ny) :
    Tendsto (fun nt : ℕ ↦
      (unsteadyNonThermalMemoryALKS nx ny nt : ℝ) / unsteadyNonThermalMemoryALBM nx ny nt)
      atTop (𝓝 1) := by
  have hgrid : (nx : ℝ) * ny ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hx.ne') (Nat.cast_ne_zero.mpr hy.ne')
  have hlin : Tendsto (fun nt : ℕ ↦ (44 : ℝ) + 2 * nt) atTop atTop :=
    tendsto_atTop_add_const_left atTop (44 : ℝ)
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun nt : ℕ ↦ 1 - 20 / ((44 : ℝ) + 2 * nt)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlin)
  rw [sub_zero] at hlim
  refine hlim.congr fun nt ↦ ?_
  rw [unsteadyNonThermalMemoryALKS_def, unsteadyNonThermalMemoryALBM_def]
  have hden : (44 : ℝ) + 2 * nt ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Exact steady thermal memory reduction `1 - ALKS / ALBM = 25 / 47` (`≈ 53.19%`). -/
theorem steadyThermal_memory_reduction {nx ny : ℕ} (hx : 0 < nx) (hy : 0 < ny) :
    1 - (steadyThermalMemoryALKS nx ny : ℝ) / steadyThermalMemoryALBM nx ny = 25 / 47 := by
  rw [steadyThermalMemoryALKS_def, steadyThermalMemoryALBM_def]
  have hgrid : (nx : ℝ) * ny ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hx.ne') (Nat.cast_ne_zero.mpr hy.ne')
  push_cast
  field_simp
  norm_num

/-- Strict memory advantage `ALKS < ALBM` for all unsteady thermal grids and step counts. -/
theorem unsteadyThermal_memory_lt {nx ny : ℕ} (hx : 0 < nx) (hy : 0 < ny) (nt : ℕ) :
    unsteadyThermalMemoryALKS nx ny nt < unsteadyThermalMemoryALBM nx ny nt := by
  rw [unsteadyThermalMemoryALKS_def, unsteadyThermalMemoryALBM_def]
  have hgrid : 0 < nx * ny := Nat.mul_pos hx hy
  nlinarith

/-- In unsteady thermal simulations, `1 - ALKS / ALBM → 3 / 4` (`75%`) as `nt → ∞`. -/
theorem tendsto_unsteadyThermal_memory_reduction {nx ny : ℕ} (hx : 0 < nx) (hy : 0 < ny) :
    Tendsto (fun nt : ℕ ↦
      1 - (unsteadyThermalMemoryALKS nx ny nt : ℝ) / unsteadyThermalMemoryALBM nx ny nt)
      atTop (𝓝 (3 / 4)) := by
  have hgrid : (nx : ℝ) * ny ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hx.ne') (Nat.cast_ne_zero.mpr hy.ne')
  have hlin : Tendsto (fun nt : ℕ ↦ 4 * ((71 : ℝ) + 12 * nt)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
      (tendsto_atTop_add_const_left atTop (71 : ℝ)
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12) tendsto_natCast_atTop_atTop))
  have hlim : Tendsto (fun nt : ℕ ↦ (3 / 4 : ℝ) - 81 / (4 * ((71 : ℝ) + 12 * nt)))
      atTop (𝓝 (3 / 4 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlin)
  rw [sub_zero] at hlim
  refine hlim.congr fun nt ↦ ?_
  rw [unsteadyThermalMemoryALKS_def, unsteadyThermalMemoryALBM_def]
  have hden : (71 : ℝ) + 12 * nt ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Concrete byte counts for the pipe bend benchmark on the `101 × 101` grid (Tables 1–2). -/
theorem pipebend_memory_bytes :
    101 * 101 * 8 * 8 = 652864 ∧
    101 * 101 * 2 * 10 * 8 = 1632160 ∧
    steadyNonThermalMemoryALKS 101 101 = 2285024 ∧
    101 * 101 * 4 * 8 = 326432 ∧
    101 * 101 * 2 * 22 * 8 = 3590752 ∧
    steadyNonThermalMemoryALBM 101 101 = 3917184 := by
  rw [steadyNonThermalMemoryALKS_def, steadyNonThermalMemoryALBM_def]
  norm_num

/-- Concrete byte counts for the periodic double pipe benchmark on `101 × 101`, `nt = 20000`
(Tables 3–4). -/
theorem doublepipe_memory_bytes :
    101 * 101 * 8 * 8 = 652864 ∧
    101 * 101 * 2 * 8 * 8 = 1305728 ∧
    101 * 101 * 20000 * 2 * 8 = 3264320000 ∧
    unsteadyNonThermalMemoryALKS 101 101 20000 = 3266278592 ∧
    101 * 101 * 4 * 8 = 326432 ∧
    101 * 101 * 2 * 20 * 8 = 3264320 ∧
    unsteadyNonThermalMemoryALBM 101 101 20000 = 3267910752 := by
  rw [unsteadyNonThermalMemoryALKS_def, unsteadyNonThermalMemoryALBM_def]
  norm_num

/-- Concrete byte counts for the heat exchanger benchmark on the `201 × 201` grid (Tables 5–6). -/
theorem heatexchanger_memory_bytes :
    201 * 201 * 12 * 8 = 3878496 ∧
    201 * 201 * 2 * 16 * 8 = 10342656 ∧
    steadyThermalMemoryALKS 201 201 = 14221152 ∧
    201 * 201 * 6 * 8 = 1939248 ∧
    201 * 201 * 2 * 44 * 8 = 28442304 ∧
    steadyThermalMemoryALBM 201 201 = 30381552 := by
  rw [steadyThermalMemoryALKS_def, steadyThermalMemoryALBM_def]
  norm_num

/-- Concrete byte counts for the transient heatsink benchmark on `141 × 161`, `nt = 50000`
(Tables 7–8). -/
theorem heatsink_memory_bytes :
    141 * 161 * 12 * 8 = 2179296 ∧
    141 * 161 * 2 * 13 * 8 = 4721808 ∧
    141 * 161 * 50000 * 3 * 8 = 27241200000 ∧
    unsteadyThermalMemoryALKS 141 161 50000 = 27248101104 ∧
    141 * 161 * 5 * 8 = 908040 ∧
    141 * 161 * 2 * 33 * 8 = 11986128 ∧
    141 * 161 * 50000 * 12 * 8 = 108964800000 ∧
    unsteadyThermalMemoryALBM 141 161 50000 = 108977694168 := by
  rw [unsteadyThermalMemoryALKS_def, unsteadyThermalMemoryALBM_def]
  norm_num

/-- Concrete memory reduction bounds `7499 / 10000 < 1 - ALKS / ALBM < 3 / 4` (`≈ 75%`) on the
transient heatsink grid `(141, 161, 50000)`. -/
theorem heatsink_memory_reduction_bounds :
    (7499 / 10000 : ℝ) <
      1 - (unsteadyThermalMemoryALKS 141 161 50000 : ℝ) /
        unsteadyThermalMemoryALBM 141 161 50000 ∧
    1 - (unsteadyThermalMemoryALKS 141 161 50000 : ℝ) /
      unsteadyThermalMemoryALBM 141 161 50000 < 3 / 4 := by
  rw [unsteadyThermalMemoryALKS_def, unsteadyThermalMemoryALBM_def]
  norm_num

/-- Arithmetic verification for Table 7 (`tab:heatsink_memory_usage_ALKS`, line 928 of
`main.tex` in `arXiv:2411.03090v1`): `141 * 161 * 12 * 8 = 2179296`
bytes (`≈ 2.18 MB`), whereas Table 7 prints `141 × 161 × 12 × 8 = 3.88 MB` (which equals
`201 * 201 * 12 * 8 = 3878496 ≈ 3.88 MB` from Table 5), a discrepancy exceeding `1.70 MB`. -/
theorem erratum_table_heatsink_alks_row1_arithmetic :
    141 * 161 * 12 * 8 = 2179296 ∧
    201 * 201 * 12 * 8 = 3878496 ∧
    2179296 ≠ 3878496 ∧
    |(2179296 : ℝ) - 3880000| > 1700000 := by
  norm_num

end Papers.arxiv_2411_03090

end
