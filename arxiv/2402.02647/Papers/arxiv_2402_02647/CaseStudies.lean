module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Venkateshwaran, Indu Kant Deo, Jasmin
   Jelovica, Rajeev K. Jaiman, "A multi-objective optimization framework for reducing the impact
   of ship noise on marine mammals", arXiv:2402.02647 (v1), https://arxiv.org/abs/2402.02647v1.
   Original paper copyright (c) 2024 Akash Venkateshwaran, Indu Kant Deo, Jasmin Jelovica,
   Rajeev K. Jaiman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02647.Acoustics
public import Papers.arxiv_2402_02647.FuelPropulsion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case Studies, Propagation Shadow Zones, and Quantitative Trade-Off Verification

This module formalizes under standard Lean axioms the empirical decibel-to-intensity conversion
benchmarks, shipping case-study configurations, physical acoustic propagation phenomena, and
quantitative multi-objective optimization results from Venkateshwaran, Deo, Jelovica, and Jaiman
(`arXiv:2402.02647v1`):

1. **Decibel-to-intensity reduction conversions and slowdown benchmarks**: exact inverse mapping
   between decibel reduction $\Delta L$ and fractional linear acoustic intensity reduction
   $1 - 10^{-\Delta L / 10}$, strict monotonicity, rational bounds for the 2022 ECHO vessel
   slowdown trials (`2.7 dB`, `2.8 dB`, `3.1 dB`), and the fifth-power Ross intensity reduction
   $1 - 0.7^5 = 83193 / 100000 > 83\%$ for a $30\%$ speed reduction.
2. **Case-study taxonomy and bathymetric route properties**: the seven simulation subcases
   (`T1`, `T2`, `T3`, `A1`, `A2`, `B1`, `B2`), route assignments (`caseTRoute`, `caseARoute`,
   `caseBRoute`), marine mammal counts (`1` vs `25`), GEBCO `0.31 NM` bathymetry indicators, and
   depth/distance inequalities between shallow Salish Sea (`Case A`), test (`Case T`), and deep
   Celtic Sea (`Case B`) routes.
3. **Deep-water upward-refracting turning depth and overhead `±45°` ray-cone geometry**: exact
   turning depth $z_{\mathrm{turn}} = (c_0 / \cos\theta_0 - c_0)/g > 0$ for a linear sound-speed
   profile $c(z) = c_0 + g z$, sound-speed comparison below $z_{\mathrm{turn}}$, Snell's-law
   turning-depth exclusion beyond $z_{\mathrm{turn}}$, and horizontal-versus-vertical excursion
   inequality $|z(s) - z(0)| \le |r(s) - r(0)|$ inside the `±45°` launch-angle fan.
4. **Table 1 quantitative results and trade-off verification**: complete formalization of the
   noise-dominant ($\hat{\mathcal{J}}^*_1$), fuel-dominant ($\hat{\mathcal{J}}^*_2$), and TOPSIS
   trade-off ($\hat{\mathcal{J}}_t$) metrics across all seven subcases, arrival-time feasibility,
   fuel-dominant ETA saturation, Pareto bracketing, normalized `5%` margin bounds in Case T,
   Case A2/B2 incremental gains, deep-water shadow-zone vs seamount noise ranking, and Case T1
   peak received levels.

## Main declarations

* `Papers.arxiv_2402_02647.dbReductionIntensityFraction`,
  `Papers.arxiv_2402_02647.dbReductionFromIntensityFraction`,
  `Papers.arxiv_2402_02647.dbReductionIntensityFraction_dbReductionFromIntensityFraction`,
  `Papers.arxiv_2402_02647.dbReductionFromIntensityFraction_dbReductionIntensityFraction`,
  `Papers.arxiv_2402_02647.strictMono_dbReductionIntensityFraction`: decibel-to-intensity
  reduction conversions, inverse identities, and strict monotonicity.
* `Papers.arxiv_2402_02647.echo_haro_strait_reduction_mem_Ioo`,
  `Papers.arxiv_2402_02647.echo_boundary_pass_reduction_mem_Ioo`,
  `Papers.arxiv_2402_02647.echo_swiftsure_bank_reduction_mem_Ioo`,
  `Papers.arxiv_2402_02647.ross_thirty_percent_slowdown_factor`: ECHO 2022 trial bounds and
  Ross fifth-power slowdown reduction.
* `Papers.arxiv_2402_02647.CaseStudyId`, `Papers.arxiv_2402_02647.CaseStudyId.route`,
  `Papers.arxiv_2402_02647.CaseStudyId.mammalCount`,
  `Papers.arxiv_2402_02647.CaseStudyId.usesGebcoBathymetry`,
  `Papers.arxiv_2402_02647.gebcoResolutionNM`: seven-subcase taxonomy and bathymetry metadata.
* `Papers.arxiv_2402_02647.linearSsp`,
  `Papers.arxiv_2402_02647.upwardRefractingTurningDepth`,
  `Papers.arxiv_2402_02647.upwardRefractingTurningDepth_pos`,
  `Papers.arxiv_2402_02647.linearSsp_lt_of_lt_upwardRefractingTurningDepth`,
  `Papers.arxiv_2402_02647.not_snell_reachable_of_upwardRefractingTurningDepth_lt`,
  `Papers.arxiv_2402_02647.straightRay_depth_le_range_of_launch_cone`: deep-water
  upward-refraction turning depth, Snell turning-depth exclusion, and `±45°` launch-cone bound.
* `Papers.arxiv_2402_02647.SolutionMetrics`, `Papers.arxiv_2402_02647.TradeoffMetrics`,
  `Papers.arxiv_2402_02647.CaseTableEntry`, `Papers.arxiv_2402_02647.table1Results`,
  `Papers.arxiv_2402_02647.table1_eta_feasible`,
  `Papers.arxiv_2402_02647.table1_fuel_dominant_saturates_eta`,
  `Papers.arxiv_2402_02647.table1_tradeoff_fuel_strictly_between`,
  `Papers.arxiv_2402_02647.table1_tradeoff_noise_strictly_between_of_ne_T3`,
  `Papers.arxiv_2402_02647.table1_caseT3_anchor_inversion`,
  `Papers.arxiv_2402_02647.table1_caseT_normalized_within_five_percent`,
  `Papers.arxiv_2402_02647.table1_caseA2_tradeoff_gains`,
  `Papers.arxiv_2402_02647.table1_caseB2_tradeoff_gains`,
  `Papers.arxiv_2402_02647.table1_caseT_fuel_dominant_noise_ranking`,
  `Papers.arxiv_2402_02647.caseT1_peak_received_levels`: Table 1 data and quantitative theorems.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.02647v1`):
* Section 1 (line 179): ECHO 2022 slowdown trial broadband reductions (`2.7 dB ≈ 46%`,
  `2.8 dB ≈ 48%`, `3.1 dB ≈ 51%`) and `30%` speed-reduction benchmarks.
* Section 5 (`\label{sec_case_studies}`, lines 612–668): `CaseStudyId` (`T1`, `T2`, `T3`, `A1`,
  `A2`, `B1`, `B2`), route parameters, mammal counts, and GEBCO `0.31 NM` bathymetry resolution.
* Section 6 (`\label{sec_results_d}`, lines 669–761) and Section 7 (lines
  776–777): Table 1 optimization outcomes, Case T1 peak received sound pressure levels (`125.01`,
  `132.14`, `146.50 dB`), `±45°` overhead launch fan, deep-water upward-refraction shadow zones,
  and Case A2 / B2 trade-off reductions.

## Formalization Notes

1. **Decibel-to-percentage intensity reduction discrepancy (Section 6 lines 751 & 756; Section 7
   line 776)**: The text states that Case A2's `1.31 dB` reduction and Case B2's `0.95 dB`
   reduction correspond to `95.0%` and `88.9%` reductions in linear acoustic intensity
   (matching $1 - 10^{-1.31} \approx 0.951$ and $1 - 10^{-0.95} \approx 0.888$, omitting the
   factor of $10$ in $1 - 10^{-\Delta L / 10}$). Under the paper's intensity formula
   $I = I_0 10^{\mathrm{SPL}/10}$, `1.31 dB` and `0.95 dB` correspond to
   `dbReductionIntensityFraction 1.31 ∈ (0.26, 0.27)` (`~26.0%`) and
   `dbReductionIntensityFraction 0.95 ∈ (0.19, 0.20)` (`~19.6%`), while `95.0%` and `88.9%`
   intensity reductions require `> 13 dB` and `> 9.5 dB` respectively.
2. **Table 1 Case T3 Pareto anchor inversion (Section 6 `\label{tab_results}`, lines 677 & 683)**:
   Table 1 reports `6.13 dB` for the Case T3 trade-off solution ($\hat{\mathcal{J}}_t$) versus
   `6.14 dB` for the single-objective noise-dominant anchor ($\hat{\mathcal{J}}^*_1$), which
   minimizes $\mathcal{J}_1$ alone (`table1_caseT3_anchor_inversion`).
-/

public section

namespace Papers.arxiv_2402_02647

/-! ### Part 1: Decibel-to-Intensity Reduction Conversions and Slowdown Benchmarks -/

/-- Fractional reduction `1 - 10^(-deltaDb / 10)` in linear acoustic intensity corresponding to a
decibel decrease of `deltaDb` dB. -/
noncomputable def dbReductionIntensityFraction (deltaDb : ℝ) : ℝ :=
  1 - (10 : ℝ) ^ (-deltaDb / 10)

theorem dbReductionIntensityFraction_def :
    dbReductionIntensityFraction = fun deltaDb ↦ 1 - (10 : ℝ) ^ (-deltaDb / 10) := by
  unfold dbReductionIntensityFraction; rfl

@[simp, grind =]
theorem dbReductionIntensityFraction_apply (deltaDb : ℝ) :
    dbReductionIntensityFraction deltaDb = 1 - (10 : ℝ) ^ (-deltaDb / 10) := by
  unfold dbReductionIntensityFraction; rfl

/-- Decibel reduction `-10 * log₁₀(1 - frac)` required to achieve a fractional reduction `frac < 1`
in linear acoustic intensity. -/
noncomputable def dbReductionFromIntensityFraction (frac : ℝ) : ℝ :=
  -10 * Real.logb 10 (1 - frac)

theorem dbReductionFromIntensityFraction_def :
    dbReductionFromIntensityFraction = fun frac ↦ -10 * Real.logb 10 (1 - frac) := by
  unfold dbReductionFromIntensityFraction; rfl

@[simp, grind =]
theorem dbReductionFromIntensityFraction_apply (frac : ℝ) :
    dbReductionFromIntensityFraction frac = -10 * Real.logb 10 (1 - frac) := by
  unfold dbReductionFromIntensityFraction; rfl

theorem dbReductionIntensityFraction_zero : dbReductionIntensityFraction 0 = 0 := by
  simp [dbReductionIntensityFraction_apply]

theorem dbReductionFromIntensityFraction_zero : dbReductionFromIntensityFraction 0 = 0 := by
  simp [dbReductionFromIntensityFraction_apply]

/-- Right-inverse identity: converting a fractional intensity reduction `frac < 1` into decibels
and back recovers `frac`. -/
theorem dbReductionIntensityFraction_dbReductionFromIntensityFraction {frac : ℝ}
    (hfrac : frac < 1) :
    dbReductionIntensityFraction (dbReductionFromIntensityFraction frac) = frac := by
  rw [dbReductionIntensityFraction_apply, dbReductionFromIntensityFraction_apply]
  have hexp : -(-10 * Real.logb 10 (1 - frac)) / 10 = Real.logb 10 (1 - frac) := by ring
  rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) (sub_pos.mpr hfrac)]
  ring

/-- Left-inverse identity: converting any decibel reduction `deltaDb` into a fractional intensity
reduction and back recovers `deltaDb`. -/
theorem dbReductionFromIntensityFraction_dbReductionIntensityFraction (deltaDb : ℝ) :
    dbReductionFromIntensityFraction (dbReductionIntensityFraction deltaDb) = deltaDb := by
  rw [dbReductionFromIntensityFraction_apply, dbReductionIntensityFraction_apply]
  have hsub : 1 - (1 - (10 : ℝ) ^ (-deltaDb / 10)) = (10 : ℝ) ^ (-deltaDb / 10) := by ring
  rw [hsub, Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-- Fractional linear intensity reduction is strictly increasing in the decibel drop `deltaDb`. -/
theorem strictMono_dbReductionIntensityFraction : StrictMono dbReductionIntensityFraction := by
  intro a b hab
  rw [dbReductionIntensityFraction_apply, dbReductionIntensityFraction_apply]
  have hexp : -b / 10 < -a / 10 := by linarith
  have hpow : (10 : ℝ) ^ (-b / 10) < (10 : ℝ) ^ (-a / 10) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  linarith

/-- Helper bounding `(10 : ℝ) ^ (-(p : ℝ) / q)` from below by rational `a` via `q`-th powers. -/
private lemma rat_lt_rpow_ten_neg_div {a : ℝ} {p q : ℕ} (hq : 0 < q)
    (hpow : a ^ q < ((10 : ℝ) ^ (-(p : ℤ)))) :
    a < (10 : ℝ) ^ (-(p : ℝ) / q) := by
  have hy_pos : 0 < (10 : ℝ) ^ (-(p : ℝ) / q) := Real.rpow_pos_of_pos (by norm_num) _
  have hy_pow : ((10 : ℝ) ^ (-(p : ℝ) / q)) ^ q = (10 : ℝ) ^ (-(p : ℤ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), ← Real.rpow_intCast]
    congr 1
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    simp only [Int.cast_neg, Int.cast_natCast]
    field_simp [hq_ne]
  by_contra! hle
  linarith [pow_le_pow_left₀ hy_pos.le hle q]

/-- Helper bounding `(10 : ℝ) ^ (-(p : ℝ) / q)` from above by rational `b ≥ 0` via `q`-th powers. -/
private lemma rpow_ten_neg_div_lt_rat {b : ℝ} {p q : ℕ} (hb : 0 ≤ b) (hq : 0 < q)
    (hpow : ((10 : ℝ) ^ (-(p : ℤ))) < b ^ q) :
    (10 : ℝ) ^ (-(p : ℝ) / q) < b := by
  have hy_pow : ((10 : ℝ) ^ (-(p : ℝ) / q)) ^ q = (10 : ℝ) ^ (-(p : ℤ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), ← Real.rpow_intCast]
    congr 1
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    simp only [Int.cast_neg, Int.cast_natCast]
    field_simp [hq_ne]
  by_contra! hge
  linarith [pow_le_pow_left₀ hb hge q]

/-- ECHO 2022 Haro Strait median broadband reduction (`2.7 dB`) corresponds to a linear sound
intensity reduction strictly between `46%` and `47%`. -/
theorem echo_haro_strait_reduction_mem_Ioo :
    dbReductionIntensityFraction 2.7 ∈ Set.Ioo (0.46 : ℝ) 0.47 := by
  rw [dbReductionIntensityFraction_apply]
  have hexp : -(2.7 : ℝ) / 10 = -(27 : ℝ) / (100 : ℕ) := by norm_num
  rw [hexp]
  have hlo : (0.53 : ℝ) < (10 : ℝ) ^ (-(27 : ℝ) / (100 : ℕ)) :=
    rat_lt_rpow_ten_neg_div (by norm_num) (by norm_num)
  have hhi : (10 : ℝ) ^ (-(27 : ℝ) / (100 : ℕ)) < (0.54 : ℝ) :=
    rpow_ten_neg_div_lt_rat (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- ECHO 2022 Boundary Pass median broadband reduction (`2.8 dB`) corresponds to a linear sound
intensity reduction strictly between `47%` and `48%`. -/
theorem echo_boundary_pass_reduction_mem_Ioo :
    dbReductionIntensityFraction 2.8 ∈ Set.Ioo (0.47 : ℝ) 0.48 := by
  rw [dbReductionIntensityFraction_apply]
  have hexp : -(2.8 : ℝ) / 10 = -(7 : ℝ) / (25 : ℕ) := by norm_num
  rw [hexp]
  have hlo : (0.52 : ℝ) < (10 : ℝ) ^ (-(7 : ℝ) / (25 : ℕ)) :=
    rat_lt_rpow_ten_neg_div (by norm_num) (by norm_num)
  have hhi : (10 : ℝ) ^ (-(7 : ℝ) / (25 : ℕ)) < (0.53 : ℝ) :=
    rpow_ten_neg_div_lt_rat (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- ECHO 2022 Swiftsure Bank broadband reduction (`3.1 dB`) corresponds to a linear sound
intensity reduction strictly between `50%` and `52%`. -/
theorem echo_swiftsure_bank_reduction_mem_Ioo :
    dbReductionIntensityFraction 3.1 ∈ Set.Ioo (0.50 : ℝ) 0.52 := by
  rw [dbReductionIntensityFraction_apply]
  have hexp : -(3.1 : ℝ) / 10 = -(31 : ℝ) / (100 : ℕ) := by norm_num
  rw [hexp]
  have hlo : (0.48 : ℝ) < (10 : ℝ) ^ (-(31 : ℝ) / (100 : ℕ)) :=
    rat_lt_rpow_ten_neg_div (by norm_num) (by norm_num)
  have hhi : (10 : ℝ) ^ (-(31 : ℝ) / (100 : ℕ)) < (0.50 : ℝ) :=
    rpow_ten_neg_div_lt_rat (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Under the fifth-power Ross source intensity scaling `I ∝ v^5`, a `30%` vessel speed reduction
(`v' = 0.7 v`) scales linear source intensity by `0.7^5 = 16807 / 100000`, reducing intensity by
`83193 / 100000 > 83%`. -/
theorem ross_thirty_percent_slowdown_factor :
    (0.7 : ℝ) ^ (5 : ℕ) = 16807 / 100000 ∧
      1 - (0.7 : ℝ) ^ (5 : ℕ) = 83193 / 100000 ∧
      (0.83 : ℝ) < 1 - (0.7 : ℝ) ^ (5 : ℕ) := by
  norm_num

/-- Quantitative erratum witness for Case A2: a `1.31 dB` reduction corresponds to a linear
intensity reduction strictly between `26%` and `27%` (far below `95.0%`), whereas a `95.0%`
intensity reduction requires strictly more than `13 dB`. -/
theorem caseA2_db_reduction_discrepancy :
    dbReductionIntensityFraction 1.31 ∈ Set.Ioo (0.26 : ℝ) 0.27 ∧
      dbReductionIntensityFraction 1.31 < 0.95 ∧
      (13 : ℝ) < dbReductionFromIntensityFraction 0.95 := by
  have hmem : dbReductionIntensityFraction 1.31 ∈ Set.Ioo (0.26 : ℝ) 0.27 := by
    rw [dbReductionIntensityFraction_apply]
    have hlo_exp : -(33 : ℝ) / (250 : ℕ) ≤ -(1.31 : ℝ) / 10 := by norm_num
    have hhi_exp : -(1.31 : ℝ) / 10 = -(131 : ℝ) / (1000 : ℕ) := by norm_num
    have hlo1 : (0.73 : ℝ) < (10 : ℝ) ^ (-(33 : ℝ) / (250 : ℕ)) :=
      rat_lt_rpow_ten_neg_div (by norm_num) (by norm_num)
    have hlo : (0.73 : ℝ) < (10 : ℝ) ^ (-(1.31 : ℝ) / 10) :=
      hlo1.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo_exp)
    have hhi : (10 : ℝ) ^ (-(1.31 : ℝ) / 10) < (0.74 : ℝ) := by
      rw [hhi_exp]
      refine rpow_ten_neg_div_lt_rat (by norm_num) (by norm_num) ?_
      have h100 : (8 / (10 : ℝ) ^ (14 : ℕ)) < (0.74 : ℝ) ^ (100 : ℕ) := by norm_num
      have h1000 : ((8 / (10 : ℝ) ^ (14 : ℕ))) ^ (10 : ℕ) ≤
          ((0.74 : ℝ) ^ (100 : ℕ)) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h100.le 10
      rw [← pow_mul] at h1000
      calc
        ((10 : ℝ) ^ (-(131 : ℤ))) < ((8 / (10 : ℝ) ^ (14 : ℕ))) ^ (10 : ℕ) := by norm_num
        _ ≤ (0.74 : ℝ) ^ (1000 : ℕ) := h1000
    exact ⟨by linarith, by linarith⟩
  have hdb : (13 : ℝ) < dbReductionFromIntensityFraction 0.95 := by
    rw [dbReductionFromIntensityFraction_apply]
    have hsub : (1 : ℝ) - 0.95 = 1 / 20 := by norm_num
    rw [hsub]
    have hlog : Real.logb 10 (1 / 20 : ℝ) < -(13 : ℝ) / (10 : ℕ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
      exact rat_lt_rpow_ten_neg_div (by norm_num) (by norm_num)
    linarith
  exact ⟨hmem, by linarith [hmem.2], hdb⟩

/-- Quantitative erratum witness for Case B2: a `0.95 dB` reduction corresponds to a linear
intensity reduction strictly between `19%` and `20%` (far below `88.9%`), whereas an `88.9%`
intensity reduction requires strictly more than `9.5 dB`. -/
theorem caseB2_db_reduction_discrepancy :
    dbReductionIntensityFraction 0.95 ∈ Set.Ioo (0.19 : ℝ) 0.20 ∧
      dbReductionIntensityFraction 0.95 < 0.889 ∧
      (9.5 : ℝ) < dbReductionFromIntensityFraction 0.889 := by
  have hmem : dbReductionIntensityFraction 0.95 ∈ Set.Ioo (0.19 : ℝ) 0.20 := by
    rw [dbReductionIntensityFraction_apply]
    have hexp : -(0.95 : ℝ) / 10 = -(19 : ℝ) / (200 : ℕ) := by norm_num
    rw [hexp]
    have hlo : (0.80 : ℝ) < (10 : ℝ) ^ (-(19 : ℝ) / (200 : ℕ)) :=
      rat_lt_rpow_ten_neg_div (by norm_num) (by norm_num)
    have hhi : (10 : ℝ) ^ (-(19 : ℝ) / (200 : ℕ)) < (0.81 : ℝ) :=
      rpow_ten_neg_div_lt_rat (by norm_num) (by norm_num) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hdb : (9.5 : ℝ) < dbReductionFromIntensityFraction 0.889 := by
    rw [dbReductionFromIntensityFraction_apply]
    have hsub : (1 : ℝ) - 0.889 = 111 / 1000 := by norm_num
    rw [hsub]
    have hlog : Real.logb 10 (111 / 1000 : ℝ) < -(19 : ℝ) / (20 : ℕ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
      exact rat_lt_rpow_ten_neg_div (by norm_num) (by norm_num)
    linarith
  exact ⟨hmem, by linarith [hmem.2], hdb⟩

/-! ### Part 2: Case-Study Taxonomy, Bathymetry, and Acoustic Shadow-Zone Geometry -/

/-- Identifier for the seven shipping optimization subcases across the test (`T1`–`T3`),
shallow-water Salish Sea (`A1`–`A2`), and deep-water Celtic Sea (`B1`–`B2`) configurations. -/
inductive CaseStudyId : Type
  | T1 | T2 | T3 | A1 | A2 | B1 | B2
  deriving DecidableEq, Repr

/-- Finite enumeration of all seven `CaseStudyId` subcases. -/
instance instFintypeCaseStudyId : Fintype CaseStudyId where
  elems := {.T1, .T2, .T3, .A1, .A2, .B1, .B2}
  complete x := by cases x <;> simp

@[simp]
theorem card_caseStudyId : Fintype.card CaseStudyId = 7 := rfl

/-- Underlying route specification (`caseTRoute`, `caseARoute`, or `caseBRoute`) associated with
each case-study identifier. -/
def CaseStudyId.route : CaseStudyId → VoyageRouteSpec
  | .T1 | .T2 | .T3 => caseTRoute
  | .A1 | .A2 => caseARoute
  | .B1 | .B2 => caseBRoute

theorem CaseStudyId.route_def :
    CaseStudyId.route = fun c ↦ match c with
      | .T1 | .T2 | .T3 => caseTRoute
      | .A1 | .A2 => caseARoute
      | .B1 | .B2 => caseBRoute := by
  unfold CaseStudyId.route; rfl

/-- Number of marine mammal receivers modeled in each subcase (`1` in Case T; `25` randomly
distributed mammals in Cases A and B). -/
def CaseStudyId.mammalCount : CaseStudyId → ℕ
  | .T1 | .T2 | .T3 => 1
  | .A1 | .A2 | .B1 | .B2 => 25

theorem CaseStudyId.mammalCount_def :
    CaseStudyId.mammalCount = fun c ↦ match c with
      | .T1 | .T2 | .T3 => 1
      | .A1 | .A2 | .B1 | .B2 => 25 := by
  unfold CaseStudyId.mammalCount; rfl

/-- Whether the subcase uses realistic gridded bathymetry extracted from the GEBCO database (`A2`
and `B2`) rather than idealized synthetic or constant depth profiles. -/
def CaseStudyId.usesGebcoBathymetry : CaseStudyId → Bool
  | .A2 | .B2 => true
  | .T1 | .T2 | .T3 | .A1 | .B1 => false

theorem CaseStudyId.usesGebcoBathymetry_def :
    CaseStudyId.usesGebcoBathymetry = fun c ↦ match c with
      | .A2 | .B2 => true
      | .T1 | .T2 | .T3 | .A1 | .B1 => false := by
  unfold CaseStudyId.usesGebcoBathymetry; rfl

/-- Spatial resolution (`0.31 NM`) of the GEBCO bathymetry grid used in Cases A2 and B2. -/
def gebcoResolutionNM : ℝ := 0.31

theorem gebcoResolutionNM_def : gebcoResolutionNM = 0.31 := by
  unfold gebcoResolutionNM; rfl

theorem gebcoResolutionNM_pos : 0 < gebcoResolutionNM := by
  rw [gebcoResolutionNM_def]; norm_num

/-- Average water depth along the shallow Salish Sea route (`Case A`) is strictly smaller than
along the deep Celtic Sea route (`Case B`). -/
theorem caseARoute_avgDepth_lt_caseBRoute : caseARoute.avgDepthM < caseBRoute.avgDepthM :=
  show (158.1 : ℝ) < 503.1 by norm_num

/-- Maximum water depth along the shallow Salish Sea route (`Case A`) is strictly smaller than
along the deep Celtic Sea route (`Case B`). -/
theorem caseARoute_maxDepth_lt_caseBRoute : caseARoute.maxDepthM < caseBRoute.maxDepthM :=
  show (331.2 : ℝ) < 5042.5 by norm_num

/-- Total route distance in `Case A` (`110.09 NM`) is strictly shorter than in `Case T`
(`200 NM`). -/
theorem caseARoute_distance_lt_caseTRoute :
    caseARoute.totalDistanceNM < caseTRoute.totalDistanceNM :=
  show (110.09 : ℝ) < 200 by norm_num

/-- Total route distance in `Case T` (`200 NM`) is strictly shorter than in `Case B`
(`641.68 NM`). -/
theorem caseTRoute_distance_lt_caseBRoute :
    caseTRoute.totalDistanceNM < caseBRoute.totalDistanceNM :=
  show (200 : ℝ) < 641.68 by norm_num

/-- Linear depth-dependent sound speed profile `c(z) = c₀ + g * z` with surface sound speed `c₀`
and vertical gradient `g`. -/
def linearSsp (c₀ g z : ℝ) : ℝ := c₀ + g * z

theorem linearSsp_def : linearSsp = fun c₀ g z ↦ c₀ + g * z := by
  unfold linearSsp; rfl

@[simp, grind =]
theorem linearSsp_apply (c₀ g z : ℝ) : linearSsp c₀ g z = c₀ + g * z := by
  unfold linearSsp; rfl

/-- Turning depth `z_turn = (c₀ / cos θ₀ - c₀) / g` at which an upward-refracting ray launched
from `z = 0` at grazing angle `θ₀` becomes horizontal (`c(z_turn) = c₀ / cos θ₀`). -/
noncomputable def upwardRefractingTurningDepth (c₀ g θ₀ : ℝ) : ℝ :=
  (c₀ / Real.cos θ₀ - c₀) / g

theorem upwardRefractingTurningDepth_def :
    upwardRefractingTurningDepth = fun c₀ g θ₀ ↦ (c₀ / Real.cos θ₀ - c₀) / g := by
  unfold upwardRefractingTurningDepth; rfl

@[simp, grind =]
theorem upwardRefractingTurningDepth_apply (c₀ g θ₀ : ℝ) :
    upwardRefractingTurningDepth c₀ g θ₀ = (c₀ / Real.cos θ₀ - c₀) / g := by
  unfold upwardRefractingTurningDepth; rfl

/-- For any positive surface sound speed `c₀ > 0`, positive upward-refracting gradient `g > 0`,
and non-horizontal grazing angle `0 < |θ₀| < π / 2`, the turning depth is strictly positive. -/
theorem upwardRefractingTurningDepth_pos {c₀ g θ₀ : ℝ}
    (hc₀ : 0 < c₀) (hg : 0 < g) (hθ_pos : 0 < |θ₀|) (hθ_lt : |θ₀| < Real.pi / 2) :
    0 < upwardRefractingTurningDepth c₀ g θ₀ := by
  rw [upwardRefractingTurningDepth_apply]
  have hcos_pos : 0 < Real.cos θ₀ := by
    rw [← Real.cos_abs]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hcos_lt_one : Real.cos θ₀ < 1 := by
    rw [← Real.cos_abs, ← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨abs_nonneg θ₀, hθ_lt.le.trans (by linarith [Real.pi_pos])⟩ hθ_pos
  have hc_lt : c₀ < c₀ / Real.cos θ₀ := (lt_div_iff₀ hcos_pos).mpr (by nlinarith)
  exact div_pos (sub_pos.mpr hc_lt) hg

/-- At any depth `z` strictly shallower than `upwardRefractingTurningDepth c₀ g θ₀`, the linear
upward-refracting sound speed satisfies `linearSsp c₀ g z < c₀ / cos θ₀`. -/
theorem linearSsp_lt_of_lt_upwardRefractingTurningDepth {c₀ g θ₀ z : ℝ}
    (hg : 0 < g) (hz : z < upwardRefractingTurningDepth c₀ g θ₀) :
    linearSsp c₀ g z < c₀ / Real.cos θ₀ := by
  rw [upwardRefractingTurningDepth_apply, lt_div_iff₀ hg] at hz
  rw [linearSsp_apply]
  linarith

/-- At any depth `z` strictly deeper than `upwardRefractingTurningDepth c₀ g θ₀`, the linear
upward-refracting sound speed strictly exceeds the turning sound speed `c₀ / cos θ₀`. -/
theorem lt_linearSsp_of_upwardRefractingTurningDepth_lt {c₀ g θ₀ z : ℝ}
    (hg : 0 < g) (hz : upwardRefractingTurningDepth c₀ g θ₀ < z) :
    c₀ / Real.cos θ₀ < linearSsp c₀ g z := by
  rw [upwardRefractingTurningDepth_apply, div_lt_iff₀ hg] at hz
  rw [linearSsp_apply]
  linarith

/-- Turning-depth shadow-zone exclusion: under Snell's law `cos θ / c(z) = cos θ₀ / c₀` with
`|cos θ| ≤ 1`, no ray launched from `z = 0` at angle `θ₀` (`0 < |θ₀| < π / 2`) in a linear
upward-refracting medium (`c₀ > 0`, `g > 0`) can penetrate to any depth `z` strictly beyond
`upwardRefractingTurningDepth c₀ g θ₀`. -/
theorem not_snell_reachable_of_upwardRefractingTurningDepth_lt {c₀ g θ₀ z θ : ℝ}
    (hc₀ : 0 < c₀) (hg : 0 < g) (hθ_pos : 0 < |θ₀|) (hθ_lt : |θ₀| < Real.pi / 2)
    (hz : upwardRefractingTurningDepth c₀ g θ₀ < z)
    (hsnell : Real.cos θ / linearSsp c₀ g z = Real.cos θ₀ / c₀) :
    False := by
  have hcos_pos : 0 < Real.cos θ₀ := by
    rw [← Real.cos_abs]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hcz_ne : linearSsp c₀ g z ≠ 0 := by
    intro hzero
    rw [hzero, div_zero] at hsnell
    exact (div_pos hcos_pos hc₀).ne' hsnell.symm
  have hcos_eq : Real.cos θ = linearSsp c₀ g z * (Real.cos θ₀ / c₀) :=
    ((div_eq_iff hcz_ne).mp hsnell).trans (mul_comm _ _)
  have habs_le : |linearSsp c₀ g z * (Real.cos θ₀ / c₀)| ≤ 1 := by
    rw [← hcos_eq]
    exact Real.abs_cos_le_one θ
  have hprod_le : linearSsp c₀ g z * (Real.cos θ₀ / c₀) ≤ 1 :=
    (le_abs_self _).trans habs_le
  have hcz_le : linearSsp c₀ g z ≤ c₀ / Real.cos θ₀ := by
    rw [le_div_iff₀ hcos_pos]
    have hmul := mul_le_mul_of_nonneg_right hprod_le hc₀.le
    have hsimp : linearSsp c₀ g z * (Real.cos θ₀ / c₀) * c₀ = linearSsp c₀ g z * Real.cos θ₀ := by
      field_simp [hc₀.ne']
    linarith
  exact (lt_linearSsp_of_upwardRefractingTurningDepth_lt hg hz).not_ge hcz_le

/-- Within the `±45°` launch-angle fan (`|θ₀| ≤ π / 4`), vertical sine magnitude is bounded above
by horizontal cosine magnitude: `|sin θ₀| ≤ |cos θ₀|`. -/
theorem abs_sin_le_abs_cos_of_abs_le_pi_div_four {θ₀ : ℝ} (hcone : |θ₀| ≤ Real.pi / 4) :
    |Real.sin θ₀| ≤ |Real.cos θ₀| := by
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos θ₀ := by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs θ₀]
    exact Real.antitoneOn_cos ⟨abs_nonneg θ₀, hcone.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hcone
  have hcos_sq : 1 / 2 ≤ Real.cos θ₀ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hcos_ge 2
    have hhalf : (Real.sqrt 2 / 2) ^ (2 : ℕ) = 1 / 2 := by
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hsin_sq : Real.sin θ₀ ^ 2 ≤ Real.cos θ₀ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ₀]
  exact sq_le_sq.mp hsin_sq

/-- Overhead `±45°` launch-fan excursion bound: for a straight-line ray in a uniform medium
`c₀ > 0` launched at grazing angle `|θ₀| ≤ π / 4`, vertical displacement never exceeds horizontal
range (`|z(s) - z(0)| ≤ |r(s) - r(0)|` for all `s : ℝ`), excluding direct overhead arrivals. -/
theorem straightRay_depth_le_range_of_launch_cone {c₀ : ℝ} (_hc₀ : 0 < c₀)
    (r₀ z₀ θ₀ : ℝ) (hcone : |θ₀| ≤ Real.pi / 4) (s : ℝ) :
    let r : ℝ → ℝ := fun t ↦ r₀ + t * Real.cos θ₀
    let z : ℝ → ℝ := fun t ↦ z₀ + t * Real.sin θ₀
    |z s - z 0| ≤ |r s - r 0| := by
  dsimp only
  have hr : r₀ + s * Real.cos θ₀ - (r₀ + 0 * Real.cos θ₀) = s * Real.cos θ₀ := by ring
  have hz : z₀ + s * Real.sin θ₀ - (z₀ + 0 * Real.sin θ₀) = s * Real.sin θ₀ := by ring
  rw [hr, hz, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sin_le_abs_cos_of_abs_le_pi_div_four hcone) (abs_nonneg s)

/-! ### Part 3: Table 1 Results and Quantitative Trade-Off Verification -/

/-- Arrival time `ETA` (in hours), broadband received noise objective `J₁` (in dB), and total
voyage fuel consumption `J₂` (in metric tons) for a single-objective extreme solution. -/
@[ext]
structure SolutionMetrics where
  /-- Actual voyage arrival time (in hours). -/
  etaActual : ℝ
  /-- Voyage underwater radiated noise objective `J₁` (in dB). -/
  j1Db : ℝ
  /-- Total voyage fuel consumption `J₂` (in metric tons). -/
  j2Mt : ℝ

/-- Arrival time `ETA` (in hours), dimensional objectives `(J₁, J₂)`, and normalized Pareto
coordinates `(Ĵ₁, Ĵ₂)` for the TOPSIS trade-off solution. -/
@[ext]
structure TradeoffMetrics where
  /-- Actual voyage arrival time (in hours). -/
  etaActual : ℝ
  /-- Voyage underwater radiated noise objective `J₁` (in dB). -/
  j1Db : ℝ
  /-- Total voyage fuel consumption `J₂` (in metric tons). -/
  j2Mt : ℝ
  /-- Normalized noise objective coordinate `Ĵ₁ ∈ [0, 1]`. -/
  j1Norm : ℝ
  /-- Normalized fuel objective coordinate `Ĵ₂ ∈ [0, 1]`. -/
  j2Norm : ℝ

/-- Complete Table 1 row summary containing the noise-dominant, fuel-dominant, and TOPSIS
trade-off solutions for a case-study subcase. -/
@[ext]
structure CaseTableEntry where
  /-- Single-objective noise-dominant anchor solution. -/
  noiseDominant : SolutionMetrics
  /-- Single-objective fuel-dominant anchor solution. -/
  fuelDominant : SolutionMetrics
  /-- Multi-objective TOPSIS trade-off solution. -/
  optimal : TradeoffMetrics

/-- Quantitative optimization outcomes reported across all seven subcases (`T1`–`B2`). -/
def table1Results : CaseStudyId → CaseTableEntry
  | .T1 =>
      { noiseDominant := { etaActual := 15.63, j1Db := 6.53, j2Mt := 2638.38 }
        fuelDominant := { etaActual := 16.00, j1Db := 8.52, j2Mt := 1640.89 }
        optimal :=
          { etaActual := 15.98, j1Db := 7.17, j2Mt := 1687.54, j1Norm := 0.046, j2Norm := 0.034 } }
  | .T2 =>
      { noiseDominant := { etaActual := 15.39, j1Db := 6.53, j2Mt := 2648.46 }
        fuelDominant := { etaActual := 16.00, j1Db := 8.67, j2Mt := 1639.02 }
        optimal :=
          { etaActual := 15.99, j1Db := 7.12, j2Mt := 1685.22, j1Norm := 0.045, j2Norm := 0.021 } }
  | .T3 =>
      { noiseDominant := { etaActual := 14.77, j1Db := 6.14, j2Mt := 2587.77 }
        fuelDominant := { etaActual := 16.00, j1Db := 7.12, j2Mt := 1642.10 }
        optimal :=
          { etaActual := 15.99, j1Db := 6.13, j2Mt := 1667.16, j1Norm := 0.028, j2Norm := 0.019 } }
  | .A1 =>
      { noiseDominant := { etaActual := 9.99, j1Db := 9.75, j2Mt := 817.25 }
        fuelDominant := { etaActual := 10.00, j1Db := 11.34, j2Mt := 692.27 }
        optimal :=
          { etaActual := 9.99, j1Db := 9.96, j2Mt := 698.62, j1Norm := 0.050, j2Norm := 0.016 } }
  | .A2 =>
      { noiseDominant := { etaActual := 9.98, j1Db := 9.80, j2Mt := 820.03 }
        fuelDominant := { etaActual := 10.00, j1Db := 11.26, j2Mt := 693.79 }
        optimal :=
          { etaActual := 9.99, j1Db := 9.95, j2Mt := 698.12, j1Norm := 0.034, j2Norm := 0.015 } }
  | .B1 =>
      { noiseDominant := { etaActual := 49.39, j1Db := 7.95, j2Mt := 23564.57 }
        fuelDominant := { etaActual := 60.00, j1Db := 9.05, j2Mt := 11648.59 }
        optimal :=
          { etaActual := 59.99, j1Db := 7.97, j2Mt := 11693.19,
            j1Norm := 0.003, j2Norm := 0.004 } }
  | .B2 =>
      { noiseDominant := { etaActual := 50.29, j1Db := 8.20, j2Mt := 23638.44 }
        fuelDominant := { etaActual := 60.00, j1Db := 9.18, j2Mt := 11554.32 }
        optimal :=
          { etaActual := 59.99, j1Db := 8.23, j2Mt := 11645.84,
            j1Norm := 0.007, j2Norm := 0.007 } }

theorem table1Results_def :
    table1Results = fun c ↦ match c with
      | .T1 =>
          { noiseDominant := { etaActual := 15.63, j1Db := 6.53, j2Mt := 2638.38 }
            fuelDominant := { etaActual := 16.00, j1Db := 8.52, j2Mt := 1640.89 }
            optimal :=
              { etaActual := 15.98, j1Db := 7.17, j2Mt := 1687.54,
                j1Norm := 0.046, j2Norm := 0.034 } }
      | .T2 =>
          { noiseDominant := { etaActual := 15.39, j1Db := 6.53, j2Mt := 2648.46 }
            fuelDominant := { etaActual := 16.00, j1Db := 8.67, j2Mt := 1639.02 }
            optimal :=
              { etaActual := 15.99, j1Db := 7.12, j2Mt := 1685.22,
                j1Norm := 0.045, j2Norm := 0.021 } }
      | .T3 =>
          { noiseDominant := { etaActual := 14.77, j1Db := 6.14, j2Mt := 2587.77 }
            fuelDominant := { etaActual := 16.00, j1Db := 7.12, j2Mt := 1642.10 }
            optimal :=
              { etaActual := 15.99, j1Db := 6.13, j2Mt := 1667.16,
                j1Norm := 0.028, j2Norm := 0.019 } }
      | .A1 =>
          { noiseDominant := { etaActual := 9.99, j1Db := 9.75, j2Mt := 817.25 }
            fuelDominant := { etaActual := 10.00, j1Db := 11.34, j2Mt := 692.27 }
            optimal :=
              { etaActual := 9.99, j1Db := 9.96, j2Mt := 698.62,
                j1Norm := 0.050, j2Norm := 0.016 } }
      | .A2 =>
          { noiseDominant := { etaActual := 9.98, j1Db := 9.80, j2Mt := 820.03 }
            fuelDominant := { etaActual := 10.00, j1Db := 11.26, j2Mt := 693.79 }
            optimal :=
              { etaActual := 9.99, j1Db := 9.95, j2Mt := 698.12,
                j1Norm := 0.034, j2Norm := 0.015 } }
      | .B1 =>
          { noiseDominant := { etaActual := 49.39, j1Db := 7.95, j2Mt := 23564.57 }
            fuelDominant := { etaActual := 60.00, j1Db := 9.05, j2Mt := 11648.59 }
            optimal :=
              { etaActual := 59.99, j1Db := 7.97, j2Mt := 11693.19,
                j1Norm := 0.003, j2Norm := 0.004 } }
      | .B2 =>
          { noiseDominant := { etaActual := 50.29, j1Db := 8.20, j2Mt := 23638.44 }
            fuelDominant := { etaActual := 60.00, j1Db := 9.18, j2Mt := 11554.32 }
            optimal :=
              { etaActual := 59.99, j1Db := 8.23, j2Mt := 11645.84,
                j1Norm := 0.007, j2Norm := 0.007 } } := by
  unfold table1Results; rfl

private lemma caseTRoute_etaHours_eq : caseTRoute.etaHours = 16 := rfl

private lemma caseARoute_etaHours_eq : caseARoute.etaHours = 10 := rfl

private lemma caseBRoute_etaHours_eq : caseBRoute.etaHours = 60 := rfl

/-- Every solution across all seven subcases satisfies the voyage arrival-time constraint
`etaActual ≤ c.route.etaHours`. -/
theorem table1_eta_feasible (c : CaseStudyId) :
    (table1Results c).noiseDominant.etaActual ≤ c.route.etaHours ∧
      (table1Results c).fuelDominant.etaActual ≤ c.route.etaHours ∧
      (table1Results c).optimal.etaActual ≤ c.route.etaHours := by
  cases c <;>
    simp only [table1Results, CaseStudyId.route, caseTRoute_etaHours_eq, caseARoute_etaHours_eq,
      caseBRoute_etaHours_eq] <;>
    norm_num

/-- In every subcase, the fuel-dominant solution saturates the voyage arrival-time deadline
`etaActual = c.route.etaHours`. -/
theorem table1_fuel_dominant_saturates_eta (c : CaseStudyId) :
    (table1Results c).fuelDominant.etaActual = c.route.etaHours := by
  cases c <;>
    simp only [table1Results, CaseStudyId.route, caseTRoute_etaHours_eq, caseARoute_etaHours_eq,
      caseBRoute_etaHours_eq] <;>
    norm_num

/-- Across all seven subcases, the TOPSIS trade-off fuel consumption lies strictly between the
fuel-dominant minimum and the noise-dominant maximum. -/
theorem table1_tradeoff_fuel_strictly_between (c : CaseStudyId) :
    (table1Results c).fuelDominant.j2Mt < (table1Results c).optimal.j2Mt ∧
      (table1Results c).optimal.j2Mt < (table1Results c).noiseDominant.j2Mt := by
  cases c <;> simp [table1Results] <;> norm_num

/-- For every subcase other than `T3`, the TOPSIS trade-off noise level lies strictly between the
noise-dominant minimum and the fuel-dominant maximum. -/
theorem table1_tradeoff_noise_strictly_between_of_ne_T3 {c : CaseStudyId} (hc : c ≠ .T3) :
    (table1Results c).noiseDominant.j1Db < (table1Results c).optimal.j1Db ∧
      (table1Results c).optimal.j1Db < (table1Results c).fuelDominant.j1Db := by
  cases c <;> simp_all [table1Results] <;> norm_num

/-- Erratum witness for Case `T3`: the reported trade-off noise objective (`6.13 dB`) is strictly
below the reported single-objective noise-dominant anchor (`6.14 dB`). -/
theorem table1_caseT3_anchor_inversion :
    (table1Results .T3).optimal.j1Db = 6.13 ∧
      (table1Results .T3).noiseDominant.j1Db = 6.14 ∧
      (table1Results .T3).optimal.j1Db < (table1Results .T3).noiseDominant.j1Db := by
  simp [table1Results]; norm_num

/-- In all three Case T subcases (`T1`, `T2`, `T3`), both normalized TOPSIS trade-off coordinates
lie strictly inside `(0, 0.05)` (within the `5%` normalized margin). -/
theorem table1_caseT_normalized_within_five_percent {c : CaseStudyId}
    (hc : c = .T1 ∨ c = .T2 ∨ c = .T3) :
    (0 < (table1Results c).optimal.j1Norm ∧ (table1Results c).optimal.j1Norm < 0.05) ∧
      (0 < (table1Results c).optimal.j2Norm ∧ (table1Results c).optimal.j2Norm < 0.05) := by
  rcases hc with rfl | rfl | rfl <;> simp [table1Results] <;> norm_num

/-- Quantitative trade-off comparison for Case `A2`: the optimal solution reduces noise by
`1.31 dB` while adding `4.33 MT` of fuel (`4.33 / 693.79 ≈ 0.624%`). -/
theorem table1_caseA2_tradeoff_gains :
    (table1Results .A2).fuelDominant.j1Db - (table1Results .A2).optimal.j1Db = 1.31 ∧
      (table1Results .A2).optimal.j2Mt - (table1Results .A2).fuelDominant.j2Mt = 4.33 ∧
      ((4.33 : ℝ) / 693.79) ∈ Set.Ioo (0.006 : ℝ) 0.0065 := by
  simp only [table1Results]
  norm_num

/-- Quantitative trade-off comparison for Case `B2`: the optimal solution reduces noise by
`0.95 dB` while adding `91.52 MT` of fuel (`91.52 / 11554.32 ≈ 0.792%`). -/
theorem table1_caseB2_tradeoff_gains :
    (table1Results .B2).fuelDominant.j1Db - (table1Results .B2).optimal.j1Db = 0.95 ∧
      (table1Results .B2).optimal.j2Mt - (table1Results .B2).fuelDominant.j2Mt = 91.52 ∧
      ((91.52 : ℝ) / 11554.32) ∈ Set.Ioo (0.0078 : ℝ) 0.0081 := by
  simp only [table1Results]
  norm_num

/-- Fuel-dominant noise ordering across Case T: deep-water upward refraction (`T3`, `7.12 dB`)
yields lower received noise than flat shallow water (`T1`, `8.52 dB`), which in turn is lower
than shallow water with a reflecting seamount (`T2`, `8.67 dB`). -/
theorem table1_caseT_fuel_dominant_noise_ranking :
    (table1Results .T3).fuelDominant.j1Db < (table1Results .T1).fuelDominant.j1Db ∧
      (table1Results .T1).fuelDominant.j1Db < (table1Results .T2).fuelDominant.j1Db := by
  simp only [table1Results]
  norm_num

/-- Peak sound pressure levels received by the phocid carnivore (`PCW`) along the Case `T1` route
under the noise-dominant (`125.01 dB`), TOPSIS trade-off (`132.14 dB`), and fuel-dominant
(`146.50 dB`) speed profiles. -/
theorem caseT1_peak_received_levels :
    (125.01 : ℝ) < 132.14 ∧ (132.14 : ℝ) < 146.50 := by
  norm_num

end Papers.arxiv_2402_02647
