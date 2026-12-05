module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v1), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2406_15945.ScalingExpectationsAndErrata

/-!
# Far-Field Local Cosine Limit, Expectation Integrals, and Remark 4 Comparisons

This module closes three analytical bridges from Sections III.B–III.C and Appendices A.4–A.5 of
`arXiv:2406.15945v1`:

1. The exact centered local position vector $\mathbf{Q}_l^T(\mathbf{p}_{\mathrm{T}} -
   \mathbf{p}_{\mathrm{c}, l})$ and its genuine `Filter.Tendsto` far-field limit ($\rho \to \infty$)
   to $\cos(\theta - \phi_l)$ and `dirFieldFactor` (`\label{eq_appendix_appr_F}`, lines 783–788).
2. Explicit integral bridges equating the Table I expectation constants (`expectedRateSq*` and
   `expectedProbingPower*`) to the true angular integrals of `angleRateSqLead L N F` and
   `probingPowerDiag P_tr L M F` evaluated on the canonical half-space isotropic
   (`isoGainLocal`) and directive (`dirGainLocal`) antenna patterns for $L = 2, 3, 4$.
3. Complete Remark 4 (`\label{rem:CRB}`, lines 496–508) cross-configuration comparisons, including
   the $L = 2$ isotropic/directive collapse (`directiveExponent_two`), the $L = 3, 4$
   isotropic vs. directive orderings, and the Remark 4 erratum showing
   $\mathbb{E}_\theta\{r^2(\theta)\}|_{L=4}^{\mathrm{Dir}} <
   \mathbb{E}_\theta\{r^2(\theta)\}|_{L=3}^{\mathrm{Dir}}$ for all $N > 0$ while the expected CRB
   product $\mathbb{E}_\theta\{e(\theta)\} \mathbb{E}_\theta\{r^2(\theta)\}$ strictly increases
   across $L = 2, 3, 4$.

## Main declarations

* `Papers.arxiv_2406_15945.rotToLocal_transpose_targetPos_sub_sectorCenter`,
  `tendsto_rotToLocal_transpose_targetPos_sub_sectorCenter_div_norm`,
  `tendsto_farField_dirFieldFactor`:
  Exact offset sector position and far-field `Filter.Tendsto` convergence as $\rho \to \infty$.
* `Papers.arxiv_2406_15945.expectedRateSqL2_eq_integral_angleRateSqLead`,
  `expectedProbingPowerL2_eq_integral_probingPowerDiag`,
  `expectedRateSqL3Iso_eq_integral_angleRateSqLead`,
  `expectedProbingPowerL3Iso_eq_integral_probingPowerDiag`,
  `expectedRateSqL3Dir_eq_integral_angleRateSqLead`,
  `expectedProbingPowerL3Dir_eq_integral_probingPowerDiag`,
  `expectedRateSqL4Iso_eq_integral_angleRateSqLead`,
  `expectedProbingPowerL4Iso_eq_integral_probingPowerDiag`,
  `expectedRateSqL4Dir_eq_integral_angleRateSqLead`,
  `expectedProbingPowerL4Dir_eq_integral_probingPowerDiag`:
  Integral bridges linking `angleRateSqLead` and `probingPowerDiag` on `isoGainLocal` /
  `dirGainLocal` to all Table I angular expectations for $L = 2, 3, 4$.
* `Papers.arxiv_2406_15945.directiveExponent_two`, `dirGainLocal_directiveExponent_two`,
  `expectedRateSqL3Iso_lt_L4Iso`, `expectedRateSqL4Dir_lt_L3Dir`,
  `expectedProbingPower_mul_rateSq_L2_lt_L3Dir`,
  `expectedProbingPower_mul_rateSq_L3Dir_lt_L4Dir`:
  Remark 4 comparisons and formal verification of the directive $\mathbb{E}\{r^2(\theta)\}$
  non-monotonicity erratum between $L = 3$ and $L = 4$.

## Source correspondence

* Section III.C.
* Appendix A.4 (`\label{app:AP derive}`, lines 783–788).
* Appendix A.5 (`\label{Appendix_e_r}`, lines 793–831).

## Formalization Notes

* In Section III.C Remark 4 (`\label{rem:CRB}`, arXiv:2406.15945v1, line 503), the third bullet
  states that under the directive antenna pattern, $\mathbb{E}_\theta\{e(\theta)\}$ and
  $\mathbb{E}_\theta\{r^2(\theta)\}$ each increase with $L$ across $L = 2, 3, 4$ (rounded to
  $0.116 N^3$ for both $L = 3$ and $L = 4$ in Table I lines 479 and 486). While
  $\mathbb{E}_\theta\{e(\theta)\}$ strictly increases ($1 < 4 / \pi < 3 / 2$,
  `expectedProbingPowerL2_lt_L3Dir`, `expectedProbingPowerL3Dir_lt_L4Dir`) and the product
  $\mathbb{E}_\theta\{e(\theta)\} \mathbb{E}_\theta\{r^2(\theta)\}$ strictly increases
  ($\pi^2 / 96 < 4 / 27 < 9 \pi^2 / 512$, `expectedProbingPower_mul_rateSq_L2_lt_L3Dir`,
  `expectedProbingPower_mul_rateSq_L3Dir_lt_L4Dir`), the exact expectations satisfy
  $\mathbb{E}_\theta\{r^2(\theta)\}|_{L=4}^{\mathrm{Dir}} = \frac{3\pi^2}{256} N^3 \approx 0.1157
  N^3 < \frac{\pi}{27} N^3 \approx 0.1164 N^3 =
  \mathbb{E}_\theta\{r^2(\theta)\}|_{L=3}^{\mathrm{Dir}}$ for all $N > 0$
  (`expectedRateSqL4Dir_lt_L3Dir`).
-/

public section

namespace Papers.arxiv_2406_15945

open scoped Matrix

/-! ### Appendix A.4: Centered Offset Position and Far-Field Cosine Limit -/

/-- Exact local-coordinate expression for the offset target vector
$\mathbf{Q}_l^T (\mathbf{p}_{\mathrm{T}} - \mathbf{p}_{\mathrm{c}, l}) =
[\rho \cos(\theta - \phi_l) - M \cdot \mathrm{sectorInradiusFactor}(L),
 \rho \sin(\theta - \phi_l)]^T$ (`\label{eq_appendix_appr_F}`, line 784). -/
theorem rotToLocal_transpose_targetPos_sub_sectorCenter (L M l : ℕ) (ρ θ : ℝ) :
    (rotToLocal (sectorAngle L l))ᵀ.mulVec (targetPos ρ θ - sectorCenterGlobal L M l) =
      ![ρ * Real.cos (θ - sectorAngle L l) - (M : ℝ) * sectorInradiusFactor L,
        ρ * Real.sin (θ - sectorAngle L l)] := by
  rw [sub_eq_add_neg, Matrix.mulVec_add, rotToLocal_transpose_neg_sectorCenterGlobal,
    ← rotToGlobal_eq_transpose_rotToLocal, targetPos_def, Matrix.mulVec_smul,
    rotToGlobal_mulVec_unitDir]
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

private theorem abs_div_sqrt_sq_add_sq_le_one (a b : ℝ) :
    |a / Real.sqrt (a ^ 2 + b ^ 2)| ≤ 1 := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · rw [h0, Real.sqrt_zero, div_zero, abs_zero]; norm_num
  · have hpos : 0 < a ^ 2 + b ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg a) (sq_nonneg b)) (Ne.symm h0)
    have hs_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hpos
    rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))

/-- Far-field limit (`Filter.Tendsto` as $\rho \to \infty$) of the centered sector direction cosine:
$\frac{[\mathbf{Q}_l^T (\mathbf{p}_{\mathrm{T}} - \mathbf{p}_{\mathrm{c}, l})]_1}
{\|\mathbf{Q}_l^T (\mathbf{p}_{\mathrm{T}} - \mathbf{p}_{\mathrm{c}, l})\|_2} \to
\cos(\theta - \phi_l)$ (`\label{eq_appendix_appr_F}`, lines 784–786). -/
theorem tendsto_rotToLocal_transpose_targetPos_sub_sectorCenter_div_norm
    (L M l : ℕ) (θ : ℝ) :
    let q := fun ρ : ℝ ↦
      (rotToLocal (sectorAngle L l))ᵀ.mulVec (targetPos ρ θ - sectorCenterGlobal L M l)
    Filter.Tendsto
      (fun ρ : ℝ ↦ q ρ 0 / Real.sqrt ((q ρ 0) ^ 2 + (q ρ 1) ^ 2))
      Filter.atTop (nhds (Real.cos (θ - sectorAngle L l))) := by
  intro q
  set r : ℝ := (M : ℝ) * sectorInradiusFactor L
  set c : ℝ := Real.cos (θ - sectorAngle L l)
  set s : ℝ := Real.sin (θ - sectorAngle L l)
  have h_inv : Filter.Tendsto (fun ρ : ℝ ↦ ρ⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have h_num : Filter.Tendsto (fun ρ : ℝ ↦ c - r * ρ⁻¹) Filter.atTop (nhds c) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (h_inv.const_mul r)
  have h_den_sq :
      Filter.Tendsto (fun ρ : ℝ ↦ 1 - 2 * r * c * ρ⁻¹ + r ^ 2 * (ρ⁻¹) ^ 2)
        Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun ρ : ℝ ↦ 1 - 2 * r * c * ρ⁻¹) Filter.atTop (nhds 1) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (h_inv.const_mul (2 * r * c))
    have h2 : Filter.Tendsto (fun ρ : ℝ ↦ r ^ 2 * (ρ⁻¹) ^ 2) Filter.atTop (nhds 0) := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using
        (h_inv.pow 2).const_mul (r ^ 2)
    simpa only [add_zero] using h1.add h2
  have h_den :
      Filter.Tendsto (fun ρ : ℝ ↦ Real.sqrt (1 - 2 * r * c * ρ⁻¹ + r ^ 2 * (ρ⁻¹) ^ 2))
        Filter.atTop (nhds 1) := by
    simpa only [Real.sqrt_one] using h_den_sq.sqrt
  have h_quot :
      Filter.Tendsto
        (fun ρ : ℝ ↦ (c - r * ρ⁻¹) / Real.sqrt (1 - 2 * r * c * ρ⁻¹ + r ^ 2 * (ρ⁻¹) ^ 2))
        Filter.atTop (nhds c) := by
    simpa only [div_one] using
      (h_num.div h_den one_ne_zero).congr fun x ↦ Pi.div_apply _ _ x
  refine h_quot.congr' (Filter.eventually_atTop.mpr ⟨1, fun ρ hρ ↦ ?_⟩)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hq0 : q ρ 0 = ρ * c - r := by
    dsimp [q]; rw [rotToLocal_transpose_targetPos_sub_sectorCenter]; rfl
  have hq1 : q ρ 1 = ρ * s := by
    dsimp [q]; rw [rotToLocal_transpose_targetPos_sub_sectorCenter]; rfl
  have h_rad :
      (ρ * c - r) ^ 2 + (ρ * s) ^ 2 = ρ ^ 2 * (1 - 2 * r * c * ρ⁻¹ + r ^ 2 * (ρ⁻¹) ^ 2) := by
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    field_simp [hρ_pos.ne']
    linear_combination ρ ^ 2 * hcs
  dsimp only
  rw [hq0, hq1, h_rad, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ_pos.le]
  have h_top : ρ * c - r = ρ * (c - r * ρ⁻¹) := by field_simp [hρ_pos.ne']
  rw [h_top, mul_div_mul_left _ _ hρ_pos.ne']

/-- Far-field limit (`Filter.Tendsto` as $\rho \to \infty$) of the full exact-geometry directive
amplitude expression from `\label{eq_appendix_appr_F}` (lines 784–786) to `dirFieldFactor` when
$\cos(\theta - \phi_l) > 0$. -/
theorem tendsto_farField_dirFieldFactor (L M l : ℕ) (α_L θ : ℝ)
    (hcos : 0 < Real.cos (θ - sectorAngle L l)) :
    let q := fun ρ : ℝ ↦
      (rotToLocal (sectorAngle L l))ᵀ.mulVec (targetPos ρ θ - sectorCenterGlobal L M l)
    Filter.Tendsto
      (fun ρ : ℝ ↦ Real.sqrt (2 * (α_L + 1)) *
        (Real.cos (Real.arccos (q ρ 0 / Real.sqrt ((q ρ 0) ^ 2 + (q ρ 1) ^ 2)))) ^ (α_L / 2))
      Filter.atTop (nhds (dirFieldFactor α_L θ (sectorAngle L l))) := by
  intro q
  have h_cos := tendsto_rotToLocal_transpose_targetPos_sub_sectorCenter_div_norm L M l θ
  have h_rpow :
      Filter.Tendsto
        (fun ρ : ℝ ↦ (q ρ 0 / Real.sqrt ((q ρ 0) ^ 2 + (q ρ 1) ^ 2)) ^ (α_L / 2))
        Filter.atTop (nhds (Real.cos (θ - sectorAngle L l) ^ (α_L / 2))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hcos.ne')).tendsto.comp h_cos
  rw [dirFieldFactor_def, ite_eq_left hcos.le]
  refine (h_rpow.const_mul (Real.sqrt (2 * (α_L + 1)))).congr fun ρ ↦ ?_
  congr 2
  have h_le : -1 ≤ q ρ 0 / Real.sqrt ((q ρ 0) ^ 2 + (q ρ 1) ^ 2) :=
    (abs_le.mp (abs_div_sqrt_sq_add_sq_le_one (q ρ 0) (q ρ 1))).1
  have h_ge : q ρ 0 / Real.sqrt ((q ρ 0) ^ 2 + (q ρ 1) ^ 2) ≤ 1 :=
    (abs_le.mp (abs_div_sqrt_sq_add_sq_le_one (q ρ 0) (q ρ 1))).2
  exact (Real.cos_arccos h_le h_ge).symm

/-! ### Sector Illumination Sign Lemmas on Open Intervals -/

/-- For $L = 2$ and $\theta \in (-\pi / 2, \pi / 2)$, sector $1$ faces away ($\cos < 0$) and sector
$2$ faces the target ($\cos > 0$). -/
theorem sector2_cos_signs_on_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Real.cos (t - sectorAngle 2 1) < 0 ∧ 0 < Real.cos (t - sectorAngle 2 2) := by
  have ht0 : -(Real.pi / 2) < t := by linarith [ht.1]
  have ht1 : t < Real.pi / 2 := ht.2
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨ht0, ht1⟩
  have ha1 : t - sectorAngle 2 1 = t - Real.pi := by rw [sectorAngle_def]; push_cast; ring
  have ha2 : t - sectorAngle 2 2 = t - 2 * Real.pi := by rw [sectorAngle_def]; push_cast; ring
  exact ⟨by rw [ha1, Real.cos_sub_pi]; linarith, by rw [ha2, Real.cos_sub_two_pi]; exact hcos⟩

/-- For $L = 3$ in Phase 1 ($\theta \in (0, \pi / 3)$), sectors $1$ and $2$ face away ($\cos < 0$)
and only sector $3$ illuminates ($\cos > 0$). -/
theorem sector3_phase1_cos_signs_on_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 3)) :
    Real.cos (t - sectorAngle 3 1) < 0 ∧ Real.cos (t - sectorAngle 3 2) < 0 ∧
      0 < Real.cos (t - sectorAngle 3 3) := by
  have hpi := Real.pi_pos
  have ha1 : t - sectorAngle 3 1 = (t + Real.pi / 6) - Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have ha2 : t - sectorAngle 3 2 = (t + Real.pi / 2) - 2 * Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have ha3 : t - sectorAngle 3 3 = (t - Real.pi / 6) - 2 * Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have hc1_pos : 0 < Real.cos (t + Real.pi / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs2_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  have hc3_pos : 0 < Real.cos (t - Real.pi / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [ha1, Real.cos_sub_pi]; linarith
  · rw [ha2, Real.cos_sub_two_pi, Real.cos_add_pi_div_two]; linarith
  · rwa [ha3, Real.cos_sub_two_pi]

/-- For $L = 3$ in Phase 2 ($\theta \in (\pi / 3, 2\pi / 3)$), sector $2$ faces away ($\cos < 0$)
and sectors $1$ and $3$ both illuminate ($\cos > 0$). -/
theorem sector3_phase2_cos_signs_on_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3)) :
    0 < Real.cos (t - sectorAngle 3 1) ∧ Real.cos (t - sectorAngle 3 2) < 0 ∧
      0 < Real.cos (t - sectorAngle 3 3) := by
  have hpi := Real.pi_pos
  have ha1 : t - sectorAngle 3 1 = t - 5 * Real.pi / 6 := by rw [sectorAngle_def]; push_cast; ring
  have ha2 : t - sectorAngle 3 2 = (t + Real.pi / 2) - 2 * Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have ha3 : t - sectorAngle 3 3 = (t - Real.pi / 6) - 2 * Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have hc1_pos : 0 < Real.cos (t - 5 * Real.pi / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs2_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hc3_pos : 0 < Real.cos (t - Real.pi / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rwa [ha1]
  · rw [ha2, Real.cos_sub_two_pi, Real.cos_add_pi_div_two]; linarith
  · rwa [ha3, Real.cos_sub_two_pi]

/-- For $L = 4$ on the open quadrant $\theta \in (\pi / 4, 3\pi / 4)$, sectors $1$ and $4$ satisfy
$\cos(\theta - \phi_l) > 0$ while sectors $2$ and $3$ satisfy $\cos(\theta - \phi_l) < 0$. -/
theorem sector4_cos_signs_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)) :
    0 < Real.cos (t - sectorAngle 4 1) ∧ Real.cos (t - sectorAngle 4 2) < 0 ∧
      Real.cos (t - sectorAngle 4 3) < 0 ∧ 0 < Real.cos (t - sectorAngle 4 4) := by
  have hpi := Real.pi_pos
  have hc1 : 0 < Real.cos (t - 3 * Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2, hpi]⟩
  have hc4 : 0 < Real.cos (t - Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, hpi], by linarith [ht.2]⟩
  have ha1 : t - sectorAngle 4 1 = t - 3 * Real.pi / 4 := by rw [sectorAngle_def]; push_cast; ring
  have ha2 : t - sectorAngle 4 2 = (t - Real.pi / 4) - Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have ha3 : t - sectorAngle 4 3 = (t - 3 * Real.pi / 4) - Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have ha4 : t - sectorAngle 4 4 = (t - Real.pi / 4) - 2 * Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  exact ⟨by rwa [ha1], by rw [ha2, Real.cos_sub_pi]; linarith,
    by rw [ha3, Real.cos_sub_pi]; linarith, by rwa [ha4, Real.cos_sub_two_pi]⟩

/-! ### Integral Bridges from `angleRateSqLead` / `probingPowerDiag` to Table I Expectations -/

private theorem ae_uIoc_eq_of_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ θ ∈ Set.Ioo a b, f θ = g θ) :
    ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc a b → f θ = g θ := by
  have h_sub : {θ : ℝ | ¬ (θ ∈ Set.uIoc a b → f θ = g θ)} ⊆ ({b} : Set ℝ) := by
    intro θ hθ
    by_contra hnb
    apply hθ
    intro hmem
    rw [Set.uIoc_of_le hab] at hmem
    exact hfg θ ⟨hmem.1, lt_of_le_of_ne hmem.2 hnb⟩
  exact MeasureTheory.ae_iff.mpr
    (MeasureTheory.measure_mono_null h_sub (MeasureTheory.measure_singleton b))

private theorem integral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ θ ∈ Set.Ioo a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  intervalIntegral.integral_congr_ae (ae_uIoc_eq_of_eqOn_Ioo hab hfg)

private theorem intervalIntegrable_of_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hfg : ∀ θ ∈ Set.Ioo a b, f θ = g θ) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  refine hg.congr_ae ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
    ((ae_uIoc_eq_of_eqOn_Ioo hab hfg).mono fun θ hθ hm ↦ (hθ hm).symm)

private theorem dirGainLocal_three_val {x : ℝ} (hx : 0 ≤ Real.cos x) :
    Real.sqrt (dirGainLocal (directiveExponent 3) x) =
      Real.sqrt 4 * Real.cos x ^ ((1 : ℝ) / 2) := by
  rw [dirGainLocal_def, directiveExponent_three, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    show (2 : ℝ) * (1 + 1) = 4 by norm_num, Real.rpow_one]
  rw [Real.sqrt_mul (by norm_num)]
  congr 1
  exact Real.sqrt_eq_rpow _

private theorem dirGainLocal_four_sq_eq {x : ℝ} (hx : 0 ≤ Real.cos x) :
    (Real.sqrt (dirGainLocal (directiveExponent 4) x)) ^ 2 = 6 * Real.cos x ^ 2 := by
  rw [dirGainLocal_def, directiveExponent_four, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    show (2 : ℝ) * (2 + 1) = 6 by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.sq_sqrt (by positivity)]

private theorem sqrt_isoGainLocal_eq_zero_of_neg {x : ℝ} (hx : Real.cos x < 0) :
    Real.sqrt (isoGainLocal x) = 0 := by
  rw [isoGainLocal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx), Real.sqrt_zero]

private theorem sqrt_dirGainLocal_eq_zero_of_neg {α x : ℝ} (hx : Real.cos x < 0) :
    Real.sqrt (dirGainLocal α x) = 0 := by
  rw [dirGainLocal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx), Real.sqrt_zero]

/-- For $L = 2$ under the half-space isotropic (equivalently directive, $\alpha_2 = 0$) pattern
`isoGainLocal`, integrating `angleRateSqLead 2 N F` over $[-\pi / 2, \pi / 2]$ recovers
`expectedRateSqL2 N`. -/
theorem expectedRateSqL2_eq_integral_angleRateSqLead (N : ℕ) :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 2 l))
    (1 / Real.pi) * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), angleRateSqLead 2 N F θ) =
      expectedRateSqL2 N := by
  intro F
  rw [expectedRateSqL2_def]
  congr 1
  refine integral_congr_Ioo (by linarith [Real.pi_pos]) fun t ht ↦ ?_
  obtain ⟨hc1, hc2⟩ := sector2_cos_signs_on_Ioo ht
  have hF1 : F t 1 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc1
  have hF2 : (F t 2) ^ 2 = 2 := by
    have hp : 0 ≤ Real.cos (t - sectorAngle 2 2) := hc2.le
    dsimp [F]
    rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h, Real.sq_sqrt (by norm_num)]
  rw [angleRateSqLead_two_eq_of_sector_one_zero N F t hF1, angleRateSqLeadL2_iso_eq N F t hF2]

/-- For $L = 2$ under `isoGainLocal`, integrating `probingPowerDiag P_tr 2 M F` over
$[-\pi / 2, \pi / 2]$ recovers `expectedProbingPowerL2 P_tr (2 * M)`. -/
theorem expectedProbingPowerL2_eq_integral_probingPowerDiag (P_tr : ℝ) (M : ℕ) :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 2 l))
    (1 / Real.pi) * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), probingPowerDiag P_tr 2 M F θ) =
      expectedProbingPowerL2 P_tr (2 * M) := by
  intro F
  rw [expectedProbingPowerL2_def]
  congr 1
  refine integral_congr_Ioo (by linarith [Real.pi_pos]) fun t ht ↦ ?_
  obtain ⟨hc1, hc2⟩ := sector2_cos_signs_on_Ioo ht
  have hF1 : F t 1 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc1
  have hF2 : (F t 2) ^ 2 = 2 := by
    have hp : 0 ≤ Real.cos (t - sectorAngle 2 2) := hc2.le
    dsimp [F]
    rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h, Real.sq_sqrt (by norm_num)]
  rw [probingPowerDiag_two_eq_probingPowerL2 P_tr M F t hF1, probingPowerL2_def, hF2]
  ring

/-- For $L = 3$ under `isoGainLocal`, integrating `angleRateSqLead 3 N F` over the full period
$[0, 2\pi / 3]$ (splitting across Phase 1 $[0, \pi / 3]$ and Phase 2 $[\pi / 3, 2\pi / 3]$) recovers
`expectedRateSqL3Iso N`. -/
theorem expectedRateSqL3Iso_eq_integral_angleRateSqLead (N : ℕ) :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 3 l))
    (3 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi / 3), angleRateSqLead 3 N F θ) =
      expectedRateSqL3Iso N := by
  intro F
  have h_p1 : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 3),
      angleRateSqLead 3 N F t = tableRateSqL3IsoPhase1 N := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3⟩ := sector3_phase1_cos_signs_on_Ioo ht
    have hF1 : F t 1 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc1
    have hF2 : F t 2 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc2
    have hF3 : (F t 3) ^ 2 = 2 := by
      dsimp [F]; rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hc3.le h,
        Real.sq_sqrt (by norm_num)]
    rw [angleRateSqLead_three_eq_Phase1 N F t hF1 hF2, angleRateSqLeadL3Phase1_iso_eq N F t hF3]
  have h_p2 : ∀ t ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3),
      angleRateSqLead 3 N F t = tableRateSqL3IsoPhase2 N := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3⟩ := sector3_phase2_cos_signs_on_Ioo ht
    have hF1 : (F t 1) ^ 2 = 2 := by
      dsimp [F]; rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hc1.le h,
        Real.sq_sqrt (by norm_num)]
    have hF2 : F t 2 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc2
    have hF3 : (F t 3) ^ 2 = 2 := by
      dsimp [F]; rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hc3.le h,
        Real.sq_sqrt (by norm_num)]
    rw [angleRateSqLead_three_eq_Phase2 N F t hF2, angleRateSqLeadL3Phase2_iso_eq N F t hF1 hF3]
  have hi1 : IntervalIntegrable (angleRateSqLead 3 N F) MeasureTheory.volume 0 (Real.pi / 3) :=
    intervalIntegrable_of_eqOn_Ioo (by linarith [Real.pi_pos]) intervalIntegrable_const h_p1
  have hi2 : IntervalIntegrable (angleRateSqLead 3 N F) MeasureTheory.volume
      (Real.pi / 3) (2 * Real.pi / 3) :=
    intervalIntegrable_of_eqOn_Ioo (by linarith [Real.pi_pos]) intervalIntegrable_const h_p2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, expectedRateSqL3Iso_def]
  congr 1
  rw [integral_congr_Ioo (by linarith [Real.pi_pos]) h_p1,
    integral_congr_Ioo (by linarith [Real.pi_pos]) h_p2]

/-- For $L = 3$ under `isoGainLocal`, integrating `probingPowerDiag P_tr 3 M F` over
$[0, 2\pi / 3]$ recovers `expectedProbingPowerL3Iso P_tr (3 * M)`. -/
theorem expectedProbingPowerL3Iso_eq_integral_probingPowerDiag (P_tr : ℝ) (M : ℕ) :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 3 l))
    (3 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi / 3), probingPowerDiag P_tr 3 M F θ) =
      expectedProbingPowerL3Iso P_tr (3 * M) := by
  intro F
  have h_p1 : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 3),
      probingPowerDiag P_tr 3 M F t = (2 / 3) * P_tr * ((3 * M : ℕ) : ℝ) := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3⟩ := sector3_phase1_cos_signs_on_Ioo ht
    have hF1 : F t 1 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc1
    have hF2 : F t 2 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc2
    have hF3 : (F t 3) ^ 2 = 2 := by
      dsimp [F]; rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hc3.le h,
        Real.sq_sqrt (by norm_num)]
    rw [probingPowerDiag_three_eq_probingPowerL3Phase1 P_tr M F t hF1 hF2,
      probingPowerL3Phase1_def, hF3]
    ring
  have h_p2 : ∀ t ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3),
      probingPowerDiag P_tr 3 M F t = (4 / 3) * P_tr * ((3 * M : ℕ) : ℝ) := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3⟩ := sector3_phase2_cos_signs_on_Ioo ht
    have hF1 : (F t 1) ^ 2 = 2 := by
      dsimp [F]; rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hc1.le h,
        Real.sq_sqrt (by norm_num)]
    have hF2 : F t 2 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc2
    have hF3 : (F t 3) ^ 2 = 2 := by
      dsimp [F]; rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hc3.le h,
        Real.sq_sqrt (by norm_num)]
    rw [probingPowerDiag_three_eq_probingPowerL3Phase2 P_tr M F t hF2,
      probingPowerL3Phase2_def, hF1, hF3]
    ring
  have hi1 : IntervalIntegrable (probingPowerDiag P_tr 3 M F) MeasureTheory.volume
      0 (Real.pi / 3) :=
    intervalIntegrable_of_eqOn_Ioo (by linarith [Real.pi_pos]) intervalIntegrable_const h_p1
  have hi2 : IntervalIntegrable (probingPowerDiag P_tr 3 M F) MeasureTheory.volume
      (Real.pi / 3) (2 * Real.pi / 3) :=
    intervalIntegrable_of_eqOn_Ioo (by linarith [Real.pi_pos]) intervalIntegrable_const h_p2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, expectedProbingPowerL3Iso_def]
  congr 1
  rw [integral_congr_Ioo (by linarith [Real.pi_pos]) h_p1,
    integral_congr_Ioo (by linarith [Real.pi_pos]) h_p2]

/-- For $L = 3$ under the half-space directive pattern `dirGainLocal (directiveExponent 3)`,
integrating `angleRateSqLead 3 N F` over $[0, 2\pi / 3]$ recovers `expectedRateSqL3Dir N`. -/
theorem expectedRateSqL3Dir_eq_integral_angleRateSqLead (N : ℕ) :
    let F : ℝ → ℕ → ℝ :=
      fun t l ↦ Real.sqrt (dirGainLocal (directiveExponent 3) (t - sectorAngle 3 l))
    (3 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi / 3), angleRateSqLead 3 N F θ) =
      expectedRateSqL3Dir N := by
  intro F
  have h_p1 : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 3),
      angleRateSqLead 3 N F t = tableRateSqL3DirPhase1 N t := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3⟩ := sector3_phase1_cos_signs_on_Ioo ht
    have hF1 : F t 1 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc1
    have hF2 : F t 2 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc2
    have hF3 : F t 3 = dirFieldFactor (directiveExponent 3) t (sectorAngle 3 3) := by
      dsimp [F]; rw [dirGainLocal_three_val hc3.le, dirFieldFactor_def, ite_eq_left hc3.le,
        directiveExponent_three]
      norm_num
    rw [angleRateSqLead_three_eq_Phase1 N F t hF1 hF2,
      angleRateSqLeadL3Phase1_dir_eq N F t ht.1.le ht.2.le hF3]
  have h_p2 : ∀ t ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3),
      angleRateSqLead 3 N F t = tableRateSqL3DirPhase2 N t := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3⟩ := sector3_phase2_cos_signs_on_Ioo ht
    have hF1 : F t 1 = dirFieldFactor (directiveExponent 3) t (sectorAngle 3 1) := by
      dsimp [F]; rw [dirGainLocal_three_val hc1.le, dirFieldFactor_def, ite_eq_left hc1.le,
        directiveExponent_three]
      norm_num
    have hF2 : F t 2 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc2
    have hF3 : F t 3 = dirFieldFactor (directiveExponent 3) t (sectorAngle 3 3) := by
      dsimp [F]; rw [dirGainLocal_three_val hc3.le, dirFieldFactor_def, ite_eq_left hc3.le,
        directiveExponent_three]
      norm_num
    rw [angleRateSqLead_three_eq_Phase2 N F t hF2,
      angleRateSqLeadL3Phase2_dir_eq N F t ht.1.le ht.2.le hF1 hF3]
  have hc_1 : ContinuousOn (tableRateSqL3DirPhase1 N) (Set.uIcc 0 (Real.pi / 3)) := by
    rw [show tableRateSqL3DirPhase1 N = fun θ ↦
      Real.pi ^ 2 * (N : ℝ) ^ 3 * Real.cos (θ - Real.pi / 6) / 81 from
      funext (tableRateSqL3DirPhase1_def N)]
    fun_prop
  have hc_2 : ContinuousOn (tableRateSqL3DirPhase2 N)
      (Set.uIcc (Real.pi / 3) (2 * Real.pi / 3)) := by
    rw [show tableRateSqL3DirPhase2 N = fun θ ↦ Real.pi ^ 2 * (N : ℝ) ^ 3 * Real.sin θ / 81 from
      funext (tableRateSqL3DirPhase2_def N)]
    fun_prop
  have hi1 : IntervalIntegrable (angleRateSqLead 3 N F) MeasureTheory.volume 0 (Real.pi / 3) :=
    intervalIntegrable_of_eqOn_Ioo (by linarith [Real.pi_pos]) hc_1.intervalIntegrable h_p1
  have hi2 : IntervalIntegrable (angleRateSqLead 3 N F) MeasureTheory.volume
      (Real.pi / 3) (2 * Real.pi / 3) :=
    intervalIntegrable_of_eqOn_Ioo (by linarith [Real.pi_pos]) hc_2.intervalIntegrable h_p2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, expectedRateSqL3Dir_def]
  congr 1
  rw [integral_congr_Ioo (by linarith [Real.pi_pos]) h_p1,
    integral_congr_Ioo (by linarith [Real.pi_pos]) h_p2]

/-- For $L = 3$ under `dirGainLocal (directiveExponent 3)`, integrating
`probingPowerDiag P_tr 3 M F` over $[0, 2\pi / 3]$ recovers
`expectedProbingPowerL3Dir P_tr (3 * M)`. -/
theorem expectedProbingPowerL3Dir_eq_integral_probingPowerDiag (P_tr : ℝ) (M : ℕ) :
    let F : ℝ → ℕ → ℝ :=
      fun t l ↦ Real.sqrt (dirGainLocal (directiveExponent 3) (t - sectorAngle 3 l))
    (3 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi / 3), probingPowerDiag P_tr 3 M F θ) =
      expectedProbingPowerL3Dir P_tr (3 * M) := by
  intro F
  have h_p1 : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 3),
      probingPowerDiag P_tr 3 M F t =
        (4 / 3) * P_tr * ((3 * M : ℕ) : ℝ) * Real.cos (t - Real.pi / 6) := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3⟩ := sector3_phase1_cos_signs_on_Ioo ht
    have hF1 : F t 1 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc1
    have hF2 : F t 2 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc2
    have hF3 : F t 3 = dirFieldFactor (directiveExponent 3) t (sectorAngle 3 3) := by
      dsimp [F]; rw [dirGainLocal_three_val hc3.le, dirFieldFactor_def, ite_eq_left hc3.le,
        directiveExponent_three]
      norm_num
    rw [probingPowerDiag_three_eq_probingPowerL3Phase1 P_tr M F t hF1 hF2,
      probingPowerL3Phase1_dir_eq P_tr (3 * M) F t ht.1.le ht.2.le hF3]
  have h_p2 : ∀ t ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3),
      probingPowerDiag P_tr 3 M F t =
        (4 / 3) * P_tr * ((3 * M : ℕ) : ℝ) * Real.sin t := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3⟩ := sector3_phase2_cos_signs_on_Ioo ht
    have hF1 : F t 1 = dirFieldFactor (directiveExponent 3) t (sectorAngle 3 1) := by
      dsimp [F]; rw [dirGainLocal_three_val hc1.le, dirFieldFactor_def, ite_eq_left hc1.le,
        directiveExponent_three]
      norm_num
    have hF2 : F t 2 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc2
    have hF3 : F t 3 = dirFieldFactor (directiveExponent 3) t (sectorAngle 3 3) := by
      dsimp [F]; rw [dirGainLocal_three_val hc3.le, dirFieldFactor_def, ite_eq_left hc3.le,
        directiveExponent_three]
      norm_num
    rw [probingPowerDiag_three_eq_probingPowerL3Phase2 P_tr M F t hF2,
      probingPowerL3Phase2_dir_eq P_tr (3 * M) F t ht.1.le ht.2.le hF1 hF3]
  have hc_1 : ContinuousOn
      (fun t ↦ (4 / 3) * P_tr * ((3 * M : ℕ) : ℝ) * Real.cos (t - Real.pi / 6))
      (Set.uIcc 0 (Real.pi / 3)) := by fun_prop
  have hc_2 : ContinuousOn
      (fun t ↦ (4 / 3) * P_tr * ((3 * M : ℕ) : ℝ) * Real.sin t)
      (Set.uIcc (Real.pi / 3) (2 * Real.pi / 3)) := by fun_prop
  have hi1 : IntervalIntegrable (probingPowerDiag P_tr 3 M F) MeasureTheory.volume
      0 (Real.pi / 3) :=
    intervalIntegrable_of_eqOn_Ioo (by linarith [Real.pi_pos]) hc_1.intervalIntegrable h_p1
  have hi2 : IntervalIntegrable (probingPowerDiag P_tr 3 M F) MeasureTheory.volume
      (Real.pi / 3) (2 * Real.pi / 3) :=
    intervalIntegrable_of_eqOn_Ioo (by linarith [Real.pi_pos]) hc_2.intervalIntegrable h_p2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, expectedProbingPowerL3Dir_def]
  congr 1
  rw [integral_congr_Ioo (by linarith [Real.pi_pos]) h_p1,
    integral_congr_Ioo (by linarith [Real.pi_pos]) h_p2]

/-- For $L = 4$ under `isoGainLocal`, integrating `angleRateSqLead 4 N F` over the sector-$(1, 4)$
quadrant $[\pi / 4, 3\pi / 4]$ recovers `expectedRateSqL4Iso N`. -/
theorem expectedRateSqL4Iso_eq_integral_angleRateSqLead (N : ℕ) :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 4 l))
    (2 / Real.pi) * (∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), angleRateSqLead 4 N F θ) =
      expectedRateSqL4Iso N := by
  intro F
  have h_on : ∀ t ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
      angleRateSqLead 4 N F t = tableRateSqL4Iso N := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3, hc4⟩ := sector4_cos_signs_of_mem_Ioo ht
    have hF1 : (F t 1) ^ 2 = 2 := by
      dsimp [F]; rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hc1.le h,
        Real.sq_sqrt (by norm_num)]
    have hF2 : F t 2 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc2
    have hF3 : F t 3 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc3
    have hF4 : (F t 4) ^ 2 = 2 := by
      dsimp [F]; rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hc4.le h,
        Real.sq_sqrt (by norm_num)]
    rw [angleRateSqLead_four_eq_L4 N F t hF2 hF3, angleRateSqLeadL4_iso_eq N F t hF1 hF4]
  rw [integral_congr_Ioo (by linarith [Real.pi_pos]) h_on, expectedRateSqL4Iso_def,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring_nf

/-- For $L = 4$ under `isoGainLocal`, integrating `probingPowerDiag P_tr 4 M F` over
$[\pi / 4, 3\pi / 4]$ recovers `expectedProbingPowerL4Iso P_tr (4 * M)`. -/
theorem expectedProbingPowerL4Iso_eq_integral_probingPowerDiag (P_tr : ℝ) (M : ℕ) :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 4 l))
    (2 / Real.pi) * (∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), probingPowerDiag P_tr 4 M F θ) =
      expectedProbingPowerL4Iso P_tr (4 * M) := by
  intro F
  have h_on : ∀ t ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
      probingPowerDiag P_tr 4 M F t = P_tr * ((4 * M : ℕ) : ℝ) := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3, hc4⟩ := sector4_cos_signs_of_mem_Ioo ht
    have hF1 : (F t 1) ^ 2 = 2 := by
      dsimp [F]; rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hc1.le h,
        Real.sq_sqrt (by norm_num)]
    have hF2 : F t 2 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc2
    have hF3 : F t 3 = 0 := sqrt_isoGainLocal_eq_zero_of_neg hc3
    have hF4 : (F t 4) ^ 2 = 2 := by
      dsimp [F]; rw [isoGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hc4.le h,
        Real.sq_sqrt (by norm_num)]
    rw [probingPowerDiag_four_eq_probingPowerL4 P_tr M F t hF2 hF3, probingPowerL4_def, hF1, hF4]
    ring
  rw [integral_congr_Ioo (by linarith [Real.pi_pos]) h_on, expectedProbingPowerL4Iso_def,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring_nf

/-- For $L = 4$ under the half-space directive pattern `dirGainLocal (directiveExponent 4)`,
integrating `angleRateSqLead 4 N F` over $[\pi / 4, 3\pi / 4]$ recovers `expectedRateSqL4Dir N` via
translation $\theta \mapsto \theta - \pi / 2$. -/
theorem expectedRateSqL4Dir_eq_integral_angleRateSqLead (N : ℕ) :
    let F : ℝ → ℕ → ℝ :=
      fun t l ↦ Real.sqrt (dirGainLocal (directiveExponent 4) (t - sectorAngle 4 l))
    (2 / Real.pi) * (∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), angleRateSqLead 4 N F θ) =
      expectedRateSqL4Dir N := by
  intro F
  have h_on : ∀ t ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
      angleRateSqLead 4 N F t = rateSqL4DirEq39a N (t - Real.pi / 2) := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3, hc4⟩ := sector4_cos_signs_of_mem_Ioo ht
    have hF1 : (F t 1) ^ 2 = 6 * Real.cos (t - sectorAngle 4 1) ^ 2 := by
      dsimp [F]; exact dirGainLocal_four_sq_eq hc1.le
    have hF2 : F t 2 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc2
    have hF3 : F t 3 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc3
    have hF4 : (F t 4) ^ 2 = 6 * Real.cos (t - sectorAngle 4 4) ^ 2 := by
      dsimp [F]; exact dirGainLocal_four_sq_eq hc4.le
    rw [angleRateSqLead_four_eq_L4 N F t hF2 hF3, angleRateSqLeadL4_def, hF1, hF4]
    rw [rateSqL4DirEq39a_def,
      show (t - Real.pi / 2) - Real.pi / 4 = t - sectorAngle 4 1 by
        rw [sectorAngle_def]; push_cast; ring,
      show (t - Real.pi / 2) + Real.pi / 4 = (t - sectorAngle 4 4) + 2 * Real.pi by
        rw [sectorAngle_def]; push_cast; ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
    ring
  rw [integral_congr_Ioo (by linarith [Real.pi_pos]) h_on,
    intervalIntegral.integral_comp_sub_right (rateSqL4DirEq39a N) (Real.pi / 2),
    show Real.pi / 4 - Real.pi / 2 = -Real.pi / 4 by ring,
    show 3 * Real.pi / 4 - Real.pi / 2 = Real.pi / 4 by ring, expectedRateSqL4Dir_def]

/-- For $L = 4$ under `dirGainLocal (directiveExponent 4)`, integrating
`probingPowerDiag P_tr 4 M F` over $[\pi / 4, 3\pi / 4]$ recovers
`expectedProbingPowerL4Dir P_tr (4 * M)`. -/
theorem expectedProbingPowerL4Dir_eq_integral_probingPowerDiag (P_tr : ℝ) (M : ℕ) :
    let F : ℝ → ℕ → ℝ :=
      fun t l ↦ Real.sqrt (dirGainLocal (directiveExponent 4) (t - sectorAngle 4 l))
    (2 / Real.pi) * (∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), probingPowerDiag P_tr 4 M F θ) =
      expectedProbingPowerL4Dir P_tr (4 * M) := by
  intro F
  have h_on : ∀ t ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
      probingPowerDiag P_tr 4 M F t = (3 / 2) * P_tr * ((4 * M : ℕ) : ℝ) := fun t ht ↦ by
    obtain ⟨hc1, hc2, hc3, hc4⟩ := sector4_cos_signs_of_mem_Ioo ht
    have hF1 : (F t 1) ^ 2 = 6 * Real.cos (t - sectorAngle 4 1) ^ 2 := by
      dsimp [F]; exact dirGainLocal_four_sq_eq hc1.le
    have hF2 : F t 2 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc2
    have hF3 : F t 3 = 0 := sqrt_dirGainLocal_eq_zero_of_neg hc3
    have hF4 : (F t 4) ^ 2 = 6 * Real.cos (t - sectorAngle 4 4) ^ 2 := by
      dsimp [F]; exact dirGainLocal_four_sq_eq hc4.le
    rw [probingPowerDiag_four_eq_probingPowerL4 P_tr M F t hF2 hF3, probingPowerL4_def, hF1, hF4,
      show t - sectorAngle 4 1 = (t - Real.pi / 2) - Real.pi / 4 by
        rw [sectorAngle_def]; push_cast; ring,
      show t - sectorAngle 4 4 = ((t - Real.pi / 2) + Real.pi / 4) - 2 * Real.pi by
        rw [sectorAngle_def]; push_cast; ring, Real.cos_sub_two_pi]
    linear_combination (P_tr * ((4 * M : ℕ) : ℝ)) * probingPowerCoeffL4Dir_eq (t - Real.pi / 2)
  rw [integral_congr_Ioo (by linarith [Real.pi_pos]) h_on, expectedProbingPowerL4Dir_def,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring_nf

/-! ### Complete Remark 4 Comparisons and $\mathbb{E}\{r^2(\theta)\}$ Non-Monotonicity Erratum -/

/-- For $L = 2$, `directiveExponent 2 = 0`, matching the explicit paper convention
$\alpha_2 = 0$ (line 790) directly without logarithm/division totalization, so the half-space
directive gain collapses identically to the half-space isotropic gain
(`dirGainLocal_directiveExponent_two`). -/
theorem directiveExponent_two : directiveExponent 2 = 0 := by
  rw [directiveExponent_def, ite_eq_left (by decide)]

/-- Under $\alpha_2 = 0$, the half-space directive antenna gain for $L = 2$ equals `isoGainLocal`
everywhere (Remark 4, line 501). -/
theorem dirGainLocal_directiveExponent_two (θ_l : ℝ) :
    dirGainLocal (directiveExponent 2) θ_l = isoGainLocal θ_l := by
  rw [directiveExponent_two, dirGainLocal_zero_eq_isoGainLocal]

/-- Under the isotropic antenna pattern, the expected probing power equals $P^{\mathrm{tr}} N$
across all three sector counts $L = 2, 3, 4$. -/
theorem expectedProbingPower_iso_eq (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL2 P_tr N = expectedProbingPowerL3Iso P_tr N ∧
      expectedProbingPowerL3Iso P_tr N = expectedProbingPowerL4Iso P_tr N := by
  rw [expectedProbingPowerL2_eq, expectedProbingPowerL3Iso_eq, expectedProbingPowerL4Iso_eq]
  exact ⟨rfl, rfl⟩

/-- Under the isotropic pattern for $N > 0$, `expectedRateSqL3Iso N` ($\frac{\pi^2}{108} N^3$)
is strictly less than `expectedRateSqL4Iso N` ($\frac{\pi^2}{96} N^3$), while $L = 4$ matches
$L = 2$. -/
theorem expectedRateSqL3Iso_lt_L4Iso (N : ℕ) (hN : 0 < N) :
    expectedRateSqL3Iso N < expectedRateSqL4Iso N := by
  rw [expectedRateSqL3Iso_eq, expectedRateSqL4Iso_eq]
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Under the half-space isotropic pattern, $L = 4$ and $L = 2$ share the same expected squared
angle rate $\frac{\pi^2}{96} N^3$ (though $L = 4$ is constant in $\theta$ while $L = 2$ decays as
$\cos^2(\theta)$, Remark 4, line 502). -/
theorem expectedRateSqL4Iso_eq_L2 (N : ℕ) : expectedRateSqL4Iso N = expectedRateSqL2 N := by
  rw [expectedRateSqL4Iso_eq, expectedRateSqL2_eq]

/-- Erratum to Remark 4 (`\label{rem:CRB}`, line 503): for every $N > 0$, under the half-space
directive antenna pattern, the exact $L = 4$ expected squared angle rate
$\mathbb{E}_\theta\{r^2(\theta)\}|_{L=4}^{\mathrm{Dir}} = \frac{3\pi^2}{256} N^3 \approx 0.1157 N^3$
is **strictly smaller** than the $L = 3$ expected squared angle rate
$\mathbb{E}_\theta\{r^2(\theta)\}|_{L=3}^{\mathrm{Dir}} = \frac{\pi}{27} N^3 \approx 0.1164 N^3$
(since $81 \pi < 256$), reversing the third bullet's claim that
$\mathbb{E}_\theta\{r^2(\theta)\}$ increases with $L$ across $L = 2, 3, 4$. -/
theorem expectedRateSqL4Dir_lt_L3Dir (N : ℕ) (hN : 0 < N) :
    expectedRateSqL4Dir N < expectedRateSqL3Dir N := by
  rw [expectedRateSqL4Dir_eq, expectedRateSqL3Dir_eq]
  have h_coeff : 3 * Real.pi ^ 2 / 256 < Real.pi / 27 := by
    have h_lt : 81 * Real.pi < 256 := by linarith [Real.pi_lt_d2]
    nlinarith [Real.pi_pos]
  exact mul_lt_mul_of_pos_right h_coeff (by positivity)

/-- Combined CRB product comparison for $L = 2$ vs. $L = 3$ directive ($P^{\mathrm{tr}} > 0$,
$N > 0$):
$\mathbb{E}_\theta\{e(\theta)\}|_{L=2} \mathbb{E}_\theta\{r^2(\theta)\}|_{L=2} =
\frac{\pi^2}{96} P^{\mathrm{tr}} N^4 < \frac{4}{27} P^{\mathrm{tr}} N^4 =
\mathbb{E}_\theta\{e(\theta)\}|_{L=3}^{\mathrm{Dir}}
\mathbb{E}_\theta\{r^2(\theta)\}|_{L=3}^{\mathrm{Dir}}$. -/
theorem expectedProbingPower_mul_rateSq_L2_lt_L3Dir (P_tr : ℝ) (N : ℕ)
    (hP : 0 < P_tr) (hN : 0 < N) :
    expectedProbingPowerL2 P_tr N * expectedRateSqL2 N <
      expectedProbingPowerL3Dir P_tr N * expectedRateSqL3Dir N := by
  rw [expectedProbingPowerL2_eq, expectedRateSqL2_eq,
    expectedProbingPowerL3Dir_eq, expectedRateSqL3Dir_eq]
  have h_pi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_lhs : (P_tr * (N : ℝ)) * ((Real.pi ^ 2 / 96) * (N : ℝ) ^ 3) =
      (Real.pi ^ 2 / 96) * (P_tr * (N : ℝ) ^ 4) := by ring
  have h_rhs : ((4 / Real.pi) * P_tr * (N : ℝ)) * ((Real.pi / 27) * (N : ℝ) ^ 3) =
      (4 / 27 : ℝ) * (P_tr * (N : ℝ) ^ 4) := by field_simp [h_pi]
  rw [h_lhs, h_rhs]
  have h_coeff : Real.pi ^ 2 / 96 < 4 / 27 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  exact mul_lt_mul_of_pos_right h_coeff (by positivity)

/-- Combined CRB product comparison for $L = 3$ directive vs. $L = 4$ directive
($P^{\mathrm{tr}} > 0$, $N > 0$): despite the drop in $\mathbb{E}_\theta\{r^2(\theta)\}$ from
$L = 3$ to $L = 4$, the probing-power gain yields
$\mathbb{E}_\theta\{e(\theta)\}|_{L=3}^{\mathrm{Dir}}
\mathbb{E}_\theta\{r^2(\theta)\}|_{L=3}^{\mathrm{Dir}} =
\frac{4}{27} P^{\mathrm{tr}} N^4 < \frac{9\pi^2}{512} P^{\mathrm{tr}} N^4 =
\mathbb{E}_\theta\{e(\theta)\}|_{L=4}^{\mathrm{Dir}}
\mathbb{E}_\theta\{r^2(\theta)\}|_{L=4}^{\mathrm{Dir}}$. -/
theorem expectedProbingPower_mul_rateSq_L3Dir_lt_L4Dir (P_tr : ℝ) (N : ℕ)
    (hP : 0 < P_tr) (hN : 0 < N) :
    expectedProbingPowerL3Dir P_tr N * expectedRateSqL3Dir N <
      expectedProbingPowerL4Dir P_tr N * expectedRateSqL4Dir N := by
  rw [expectedProbingPowerL3Dir_eq, expectedRateSqL3Dir_eq,
    expectedProbingPowerL4Dir_eq, expectedRateSqL4Dir_eq]
  have h_pi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_lhs : ((4 / Real.pi) * P_tr * (N : ℝ)) * ((Real.pi / 27) * (N : ℝ) ^ 3) =
      (4 / 27 : ℝ) * (P_tr * (N : ℝ) ^ 4) := by field_simp [h_pi]
  have h_rhs : ((3 / 2 : ℝ) * P_tr * (N : ℝ)) * ((3 * Real.pi ^ 2 / 256) * (N : ℝ) ^ 3) =
      (9 * Real.pi ^ 2 / 512) * (P_tr * (N : ℝ) ^ 4) := by ring
  rw [h_lhs, h_rhs]
  have h_coeff : (4 / 27 : ℝ) < 9 * Real.pi ^ 2 / 512 := by
    nlinarith [Real.pi_gt_d4]
  exact mul_lt_mul_of_pos_right h_coeff (by positivity)

end Papers.arxiv_2406_15945
