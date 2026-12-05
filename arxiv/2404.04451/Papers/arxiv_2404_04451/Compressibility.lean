module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Brodskyi, Vitaliy Gyrya, Anatoly
   Zlotnik, "Simulation of Gas Mixture Dynamics in a Pipeline Network using Explicit
   Staggered-Grid Discretization", arXiv:2404.04451 (v1), https://arxiv.org/abs/2404.04451v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2404_04451.EquationOfState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Compressibility Factor Correlations for Hydrogen and Natural Gas

This module formalizes under standard Lean axioms the isothermal linear compressibility factor
approximations $Z(p) = 1 + a p$ at reference temperature $T = 298.15\,\mathrm{K} =
536.67\,{}^\circ\mathrm{R}$ used for pipeline gas mixture modeling, together with their calibration
from experimental hydrogen measurements and empirical natural-gas correlations:

1. **Reference temperature, pressure unit conversions, and linear slope extraction**: exact
   Rankine-to-Kelvin scaling at $298.15\,\mathrm{K}$, conversion constants between atmospheres,
   Pascals, and pounds per square inch, and exact inversion of $Z(p) = 1 + a p$ via
   $a = (Z - 1) / p$.
2. **Hydrogen experimental dataset and linear compressibility model**: all 15 isothermal
   pressure-compressibility measurements of Mihara, Sagara, Arai, and Saito (1977) at
   $298.15\,\mathrm{K}$, strict super-ideal behavior $Z_{\mathrm{H}_2} > 1$, strict pressure
   monotonicity across the dataset, per-point and mean slope bounds, comparison against the
   tabulated column values, and uniform accuracy (`< 4 × 10⁻⁴`) of the simulation correlation
   $Z_{\mathrm{H}}(p) = 1 + 0.59 \times 10^{-8} p$ across all 15 measurements.
3. **Natural-gas pseudo-critical, pseudo-reduced, and linear compressibility correlations**:
   pseudo-reduced temperature and pressure ratios (Dranchuk, Purvis, and Robinson, 1971),
   Sutton's (1985) quadratic correlations for $T_{pc}(\gamma_g)$ and $P_{pc}(\gamma_g)$ with strict
   positivity and monotonicity on $\gamma_g \in [0.5, 1.0]$, exact evaluations at $\gamma_g = 0.7$,
   dimensional conversion of linearized isotherms, calibration from Kareem, Iwalewa, and
   Al-Marhoun (2016) at $(P_{pr}, Z) = (2, 0.7666)$, and analytical properties of the simulation
   correlation $Z_{\mathrm{NG}}(p) = 1 - 0.25 \times 10^{-7} p$ across pipeline operating
   pressures.

## Main declarations

* `Papers.arxiv_2404_04451.standardRefTempKelvin`,
  `Papers.arxiv_2404_04451.standardRefTempRankine`,
  `Papers.arxiv_2404_04451.standardRefTempRankine_eq_kelvin`: standard isothermal reference
  temperature $298.15\,\mathrm{K} = 536.67\,{}^\circ\mathrm{R}$ and exact Rankine conversion.
* `Papers.arxiv_2404_04451.paPerAtm`, `Papers.arxiv_2404_04451.psiPerPa`: pressure unit
  conversion constants ($101{,}325\,\mathrm{Pa}/\mathrm{atm}$ and
  $0.000145\,\mathrm{psi}/\mathrm{Pa}$).
* `Papers.arxiv_2404_04451.strictMono_linearCompressibility`,
  `Papers.arxiv_2404_04451.strictAnti_linearCompressibility`,
  `Papers.arxiv_2404_04451.compressibilitySlopeFromPoint`,
  `Papers.arxiv_2404_04451.compressibilitySlopeFromAtm`: strict monotonicity/antitonicity of
  `linearCompressibility`, slope extraction from $(p, Z)$, and exact affine recovery.
* `Papers.arxiv_2404_04451.hydrogenExpPressureAtm`,
  `Papers.arxiv_2404_04451.hydrogenExpZ`,
  `Papers.arxiv_2404_04451.hydrogenPointSlope`,
  `Papers.arxiv_2404_04451.hydrogenMeanSlope`: 15-point experimental hydrogen compressibility
  dataset, exact per-point slopes in $\mathrm{Pa}^{-1}$, and arithmetic mean slope.
* `Papers.arxiv_2404_04451.hydrogenTabulatedSlope`,
  `Papers.arxiv_2404_04451.hydrogenTabulatedMeanSlope`,
  `Papers.arxiv_2404_04451.tabulatedHydrogenSlopeApprox`: printed per-point $a_h$ entries from
  the appendix table, their exact mean $5.8654 \times 10^{-8}$, and proximity to $5.865 \times
  10^{-8}$.
* `Papers.arxiv_2404_04451.simHydrogenSlope`, `Papers.arxiv_2404_04451.simHydrogenZ`,
  `Papers.arxiv_2404_04451.simHydrogenZ_exp_error_lt`: simulation hydrogen slope
  $0.59 \times 10^{-8}\,\mathrm{Pa}^{-1}$, linear correlation $Z_{\mathrm{H}}(p)$, strict
  monotonicity, and `< 4 × 10⁻⁴` uniform error across all 15 experimental data points.
* `Papers.arxiv_2404_04451.pseudoReducedTemp`, `Papers.arxiv_2404_04451.pseudoReducedPress`:
  pseudo-reduced temperature $T / T_{pc}$ and pseudo-reduced pressure $P / P_{pc}$.
* `Papers.arxiv_2404_04451.suttonPseudoCriticalTemp`,
  `Papers.arxiv_2404_04451.suttonPseudoCriticalPress`,
  `Papers.arxiv_2404_04451.ngSpecificGravity`: Sutton's quadratic correlations for $T_{pc}$ and
  $P_{pc}$, positivity and monotonicity on $[0.5, 1.0]$, and exact evaluation at $\gamma_g = 0.7$.
* `Papers.arxiv_2404_04451.kareemNaturalGasSlopePa`,
  `Papers.arxiv_2404_04451.simNaturalGasSlope`,
  `Papers.arxiv_2404_04451.simNaturalGasZ`: Kareem et al. dimensional natural-gas slope,
  simulation slope $-0.25 \times 10^{-7}\,\mathrm{Pa}^{-1}$, strict antitonicity, sub-ideal
  compressibility, and positivity for $p < 4 \times 10^7\,\mathrm{Pa}$.

## Source correspondence

* Section 5.2.4 (`\label{sec:testnetwork_eos}`, lines 857–866 of
  `main.tex`, `arXiv:2404.04451v1`): simulation linear
  compressibility models `simNaturalGasZ` and `simHydrogenZ`.
* Appendix 7.3 (`\label{appendix:compressibility}`, lines 1121–1203): isothermal reference
  temperature (`standardRefTempKelvin`, `standardRefTempRankine`), Table 5
  (`\label{tab:hydrogen_compressibility}`, lines 1129–1168) hydrogen dataset and mean slope
  (`hydrogenExpPressureAtm`, `hydrogenExpZ`, `hydrogenPointSlope`, `hydrogenMeanSlope`,
  `hydrogenTabulatedSlope`, `hydrogenTabulatedMeanSlope`), Sutton correlations
  (`\label{eq:Pseudocritical_T_and_P}`, lines 1178–1190), and pseudo-reduced natural-gas slope
  derivation (`\label{eq:compressibility_pressure_pseudo-reduced}`, lines 1192–1202).

## Formalization Notes

* In `arXiv:2404.04451v1`, Appendix 7.3.1 (`\label{appendix:compressibility}`, Table 5
  `\label{tab:hydrogen_compressibility}`, lines 1137–1168), the worked example writes
  $5.97 \times 10^{-8} = (1.0021 - 1) / (3.5129 \cdot 101{,}325)$ using the conversion factor
  $1\,\mathrm{atm} = 101{,}325\,\mathrm{Pa}$, and Table 5 lists per-point $a_h$ values in
  $(5.77 \times 10^{-8}, 6.01 \times 10^{-8})$ with mean $5.865 \times 10^{-8}$. Exact rational
  arithmetic gives $(1.0021 - 1) / (3.5129 \cdot 101{,}325) = 7 / 1{,}186{,}481{,}975 \approx
  5.8998 \times 10^{-9}\,\mathrm{Pa}^{-1}$ (`hydrogen_worked_example_ne_claimed`,
  `hydrogen_worked_example_dist_claimed`, `hydrogen_worked_example_approx`); all 15 exact slopes
  `hydrogenPointSlope i` lie in $(5.71 \times 10^{-9}, 5.93 \times 10^{-9})\,\mathrm{Pa}^{-1}$
  (`hydrogenPointSlope_mem_Ioo`) with mean `hydrogenMeanSlope` $\approx 5.7964 \times
  10^{-9}\,\mathrm{Pa}^{-1}$ (`hydrogenMeanSlope_approx`), matching the order of magnitude of the
  simulation slope $0.59 \times 10^{-8} = 5.9 \times 10^{-9}\,\mathrm{Pa}^{-1}$ used in
  Section 5.2.4 (`hydrogenMeanSlope_close_to_simHydrogenSlope`, `simHydrogenZ_exp_error_lt`). The
  printed $a_h$ column of Table 5 (`hydrogenTabulatedSlope`) instead corresponds to dividing by
  $10{,}013.25$ rather than $101{,}325$ (`hydrogenTabulatedSlope_from_scaled_factor`), lies in
  $(5.77 \times 10^{-8}, 6.01 \times 10^{-8})$ (`hydrogenTabulatedSlope_mem_Ioo`), and has mean
  $5.8654 \times 10^{-8} \approx 5.865 \times 10^{-8}$ (`hydrogenTabulatedMeanSlope_approx`).
-/

public section

namespace Papers.arxiv_2404_04451

/-! ### 1. Reference Temperature, Unit Conversions & Linear Compressibility Slope Extraction -/

/-- Standard isothermal reference temperature $T = 298.15\,\mathrm{K}$ used for compressibility
factor calibration. -/
noncomputable def standardRefTempKelvin : ℝ := 298.15

/-- Definitional unfolding of `standardRefTempKelvin`. -/
theorem standardRefTempKelvin_def : standardRefTempKelvin = 298.15 := by rfl

/-- Standard isothermal reference temperature expressed on the Rankine scale,
$T = 536.67\,{}^\circ\mathrm{R}$. -/
noncomputable def standardRefTempRankine : ℝ := 536.67

/-- Definitional unfolding of `standardRefTempRankine`. -/
theorem standardRefTempRankine_def : standardRefTempRankine = 536.67 := by rfl

/-- Strict positivity of the Kelvin reference temperature. -/
@[simp]
theorem standardRefTempKelvin_pos : 0 < standardRefTempKelvin := by
  norm_num [standardRefTempKelvin]

/-- Nonvanishing of the Kelvin reference temperature. -/
@[simp]
theorem standardRefTempKelvin_ne_zero : standardRefTempKelvin ≠ 0 :=
  ne_of_gt standardRefTempKelvin_pos

/-- Strict positivity of the Rankine reference temperature. -/
@[simp]
theorem standardRefTempRankine_pos : 0 < standardRefTempRankine := by
  norm_num [standardRefTempRankine]

/-- Nonvanishing of the Rankine reference temperature. -/
@[simp]
theorem standardRefTempRankine_ne_zero : standardRefTempRankine ≠ 0 :=
  ne_of_gt standardRefTempRankine_pos

/-- Exact conversion between the Rankine and Kelvin standard reference temperatures:
$536.67 = \frac{9}{5} \cdot 298.15$. -/
theorem standardRefTempRankine_eq_kelvin :
    standardRefTempRankine = (9 / 5) * standardRefTempKelvin := by
  norm_num [standardRefTempRankine, standardRefTempKelvin]

/-- Inverse Kelvin-from-Rankine relation $298.15 = \frac{5}{9} \cdot 536.67$. -/
theorem standardRefTempKelvin_eq_rankine :
    standardRefTempKelvin = (5 / 9) * standardRefTempRankine := by
  norm_num [standardRefTempRankine, standardRefTempKelvin]

/-- Exact conversion factor from standard atmospheres to Pascals
($1\,\mathrm{atm} = 101{,}325\,\mathrm{Pa}$). -/
noncomputable def paPerAtm : ℝ := 101325

/-- Definitional unfolding of `paPerAtm`. -/
theorem paPerAtm_def : paPerAtm = 101325 := by rfl

/-- Strict positivity of the Pascal-per-atmosphere conversion factor. -/
@[simp]
theorem paPerAtm_pos : 0 < paPerAtm := by
  norm_num [paPerAtm]

/-- Nonvanishing of the Pascal-per-atmosphere conversion factor. -/
@[simp]
theorem paPerAtm_ne_zero : paPerAtm ≠ 0 :=
  ne_of_gt paPerAtm_pos

/-- Conversion factor from Pascals to pounds per square inch
($0.000145\,\mathrm{psi}/\mathrm{Pa}$) used in the natural-gas compressibility calibration. -/
noncomputable def psiPerPa : ℝ := 0.000145

/-- Definitional unfolding of `psiPerPa`. -/
theorem psiPerPa_def : psiPerPa = 0.000145 := by rfl

/-- Strict positivity of the psi-per-Pascal conversion factor. -/
@[simp]
theorem psiPerPa_pos : 0 < psiPerPa := by
  norm_num [psiPerPa]

/-- Nonvanishing of the psi-per-Pascal conversion factor. -/
@[simp]
theorem psiPerPa_ne_zero : psiPerPa ≠ 0 :=
  ne_of_gt psiPerPa_pos

/-- A positive compressibility slope yields a strictly increasing compressibility factor in
pressure. -/
theorem strictMono_linearCompressibility {a : ℝ} (ha : 0 < a) :
    StrictMono (linearCompressibility a) := by
  intro p₁ p₂ hp
  rw [linearCompressibility_def, linearCompressibility_def]
  linarith [mul_lt_mul_of_pos_left hp ha]

/-- A negative compressibility slope yields a strictly decreasing compressibility factor in
pressure. -/
theorem strictAnti_linearCompressibility {a : ℝ} (ha : a < 0) :
    StrictAnti (linearCompressibility a) := by
  intro p₁ p₂ hp
  rw [linearCompressibility_def, linearCompressibility_def]
  linarith [mul_lt_mul_of_neg_left hp ha]

/-- Linear compressibility slope $a = (Z - 1) / p$ extracted from a single pressure-compressibility
pair $(p, Z)$ with pressure in Pascals. -/
noncomputable def compressibilitySlopeFromPoint (pPa z : ℝ) : ℝ := (z - 1) / pPa

/-- Definitional unfolding of `compressibilitySlopeFromPoint`. -/
theorem compressibilitySlopeFromPoint_def (pPa z : ℝ) :
    compressibilitySlopeFromPoint pPa z = (z - 1) / pPa := by rfl

/-- An ideal-gas point $Z = 1$ yields zero compressibility slope at any pressure. -/
@[simp]
theorem compressibilitySlopeFromPoint_one (pPa : ℝ) :
    compressibilitySlopeFromPoint pPa 1 = 0 := by
  simp [compressibilitySlopeFromPoint]

/-- Exact recovery of the compressibility factor $Z$ from its extracted linear slope at any nonzero
pressure $p_{\mathrm{Pa}} \neq 0$. -/
theorem compressibilitySlopeFromPoint_recovery {pPa : ℝ} (hp : pPa ≠ 0) (z : ℝ) :
    1 + compressibilitySlopeFromPoint pPa z * pPa = z := by
  unfold compressibilitySlopeFromPoint
  rw [div_mul_cancel₀ _ hp]
  ring

/-- Extracting the slope from a linear compressibility factor $1 + a \cdot p_{\mathrm{Pa}}$ at
$p_{\mathrm{Pa}} \neq 0$ recovers $a$ identically. -/
theorem compressibilitySlopeFromPoint_linear {pPa : ℝ} (hp : pPa ≠ 0) (a : ℝ) :
    compressibilitySlopeFromPoint pPa (1 + a * pPa) = a := by
  unfold compressibilitySlopeFromPoint
  field_simp [hp]
  ring

/-- Super-ideal compressibility ($Z > 1$) at positive pressure yields a strictly positive linear
slope. -/
theorem compressibilitySlopeFromPoint_pos {pPa z : ℝ} (hp : 0 < pPa) (hz : 1 < z) :
    0 < compressibilitySlopeFromPoint pPa z :=
  div_pos (sub_pos.mpr hz) hp

/-- Sub-ideal compressibility ($Z < 1$) at positive pressure yields a strictly negative linear
slope. -/
theorem compressibilitySlopeFromPoint_neg {pPa z : ℝ} (hp : 0 < pPa) (hz : z < 1) :
    compressibilitySlopeFromPoint pPa z < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr hz) hp

/-- Linear compressibility slope $a = (Z - 1) / (p_{\mathrm{atm}} \cdot 101{,}325)$ in
$\mathrm{Pa}^{-1}$ extracted from pressure in atmospheres and compressibility factor $Z$. -/
noncomputable def compressibilitySlopeFromAtm (pAtm z : ℝ) : ℝ :=
  (z - 1) / (pAtm * paPerAtm)

/-- Definitional unfolding of `compressibilitySlopeFromAtm`. -/
theorem compressibilitySlopeFromAtm_def (pAtm z : ℝ) :
    compressibilitySlopeFromAtm pAtm z = (z - 1) / (pAtm * paPerAtm) := by rfl

/-- `compressibilitySlopeFromAtm` agrees with `compressibilitySlopeFromPoint` after converting
atmospheres to Pascals. -/
theorem compressibilitySlopeFromAtm_eq_point (pAtm z : ℝ) :
    compressibilitySlopeFromAtm pAtm z =
      compressibilitySlopeFromPoint (pAtm * paPerAtm) z := by rfl

/-- An ideal-gas point $Z = 1$ yields zero slope per Pascal at any atmospheric pressure. -/
@[simp]
theorem compressibilitySlopeFromAtm_one (pAtm : ℝ) :
    compressibilitySlopeFromAtm pAtm 1 = 0 := by
  simp [compressibilitySlopeFromAtm]

/-- Exact recovery of $Z$ from `compressibilitySlopeFromAtm` at any nonzero atmospheric pressure
$p_{\mathrm{atm}} \neq 0$. -/
theorem compressibilitySlopeFromAtm_recovery {pAtm : ℝ} (hp : pAtm ≠ 0) (z : ℝ) :
    1 + compressibilitySlopeFromAtm pAtm z * (pAtm * paPerAtm) = z :=
  compressibilitySlopeFromPoint_recovery (mul_ne_zero hp paPerAtm_ne_zero) z

/-- Super-ideal compressibility ($Z > 1$) at positive atmospheric pressure yields a strictly
positive slope in $\mathrm{Pa}^{-1}$. -/
theorem compressibilitySlopeFromAtm_pos {pAtm z : ℝ} (hp : 0 < pAtm) (hz : 1 < z) :
    0 < compressibilitySlopeFromAtm pAtm z :=
  compressibilitySlopeFromPoint_pos (mul_pos hp paPerAtm_pos) hz

/-! ### 2. Hydrogen Compressibility Experimental Dataset & Mean Slope -/

/-- Experimental pressures (in $\mathrm{atm}$) for pure hydrogen at $T = 298.15\,\mathrm{K}$ across
all 15 measurements of Mihara, Sagara, Arai, and Saito (1977), ordered from highest to lowest
pressure. -/
noncomputable def hydrogenExpPressureAtm : Fin 15 → ℝ
  | ⟨0, _⟩ => 83.731
  | ⟨1, _⟩ => 69.748
  | ⟨2, _⟩ => 52.613
  | ⟨3, _⟩ => 43.964
  | ⟨4, _⟩ => 33.291
  | ⟨5, _⟩ => 27.872
  | ⟨6, _⟩ => 21.155
  | ⟨7, _⟩ => 17.732
  | ⟨8, _⟩ => 13.478
  | ⟨9, _⟩ => 11.306
  | ⟨10, _⟩ => 8.6021
  | ⟨11, _⟩ => 7.2187
  | ⟨12, _⟩ => 5.4954
  | ⟨13, _⟩ => 4.6129
  | ⟨14, _⟩ => 3.5129
  | ⟨n + 15, h⟩ => (Nat.not_lt_of_ge (Nat.le_add_left 15 n) h).elim

/-- Experimental compressibility factors $Z_{\mathrm{H}_2}$ for pure hydrogen at
$T = 298.15\,\mathrm{K}$ corresponding to `hydrogenExpPressureAtm` (Mihara, Sagara, Arai, and
Saito, 1977). -/
noncomputable def hydrogenExpZ : Fin 15 → ℝ
  | ⟨0, _⟩ => 1.0503
  | ⟨1, _⟩ => 1.0417
  | ⟨2, _⟩ => 1.0312
  | ⟨3, _⟩ => 1.0260
  | ⟨4, _⟩ => 1.0196
  | ⟨5, _⟩ => 1.0163
  | ⟨6, _⟩ => 1.0123
  | ⟨7, _⟩ => 1.0103
  | ⟨8, _⟩ => 1.0078
  | ⟨9, _⟩ => 1.0066
  | ⟨10, _⟩ => 1.0050
  | ⟨11, _⟩ => 1.0042
  | ⟨12, _⟩ => 1.0032
  | ⟨13, _⟩ => 1.0027
  | ⟨14, _⟩ => 1.0021
  | ⟨n + 15, h⟩ => (Nat.not_lt_of_ge (Nat.le_add_left 15 n) h).elim

/-- Every experimental hydrogen pressure in the 15-point dataset is strictly positive. -/
theorem hydrogenExpPressureAtm_pos (i : Fin 15) : 0 < hydrogenExpPressureAtm i := by
  fin_cases i <;> norm_num [hydrogenExpPressureAtm]

/-- Every experimental hydrogen pressure in the 15-point dataset is nonzero. -/
theorem hydrogenExpPressureAtm_ne_zero (i : Fin 15) : hydrogenExpPressureAtm i ≠ 0 :=
  ne_of_gt (hydrogenExpPressureAtm_pos i)

/-- Hydrogen exhibits strictly super-ideal compressibility ($Z_{\mathrm{H}_2} > 1$) across all 15
experimental measurements at $298.15\,\mathrm{K}$. -/
theorem one_lt_hydrogenExpZ (i : Fin 15) : 1 < hydrogenExpZ i := by
  fin_cases i <;> norm_num [hydrogenExpZ]

/-- Experimental hydrogen pressures are ordered in strictly descending sequence across `Fin 15`. -/
theorem strictAnti_hydrogenExpPressureAtm : StrictAnti hydrogenExpPressureAtm := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [hydrogenExpPressureAtm]

/-- Experimental hydrogen compressibility factors are ordered in strictly descending sequence
across `Fin 15`. -/
theorem strictAnti_hydrogenExpZ : StrictAnti hydrogenExpZ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [hydrogenExpZ]

/-- Across all 15 experimental measurements, $Z_{\mathrm{H}_2}$ increases strictly with pressure. -/
theorem hydrogenExpZ_lt_iff_pressure_lt (i j : Fin 15) :
    hydrogenExpZ i < hydrogenExpZ j ↔ hydrogenExpPressureAtm i < hydrogenExpPressureAtm j := by
  rw [strictAnti_hydrogenExpZ.lt_iff_gt, strictAnti_hydrogenExpPressureAtm.lt_iff_gt]

/-- Per-point linear compressibility slope $a_h(p_i) = (Z_i - 1) / (p_i \cdot 101{,}325)$ in
$\mathrm{Pa}^{-1}$ for the $i$-th hydrogen measurement. -/
noncomputable def hydrogenPointSlope (i : Fin 15) : ℝ :=
  compressibilitySlopeFromAtm (hydrogenExpPressureAtm i) (hydrogenExpZ i)

/-- Definitional unfolding of `hydrogenPointSlope`. -/
theorem hydrogenPointSlope_def (i : Fin 15) :
    hydrogenPointSlope i =
      compressibilitySlopeFromAtm (hydrogenExpPressureAtm i) (hydrogenExpZ i) := by rfl

/-- Arithmetic mean of the 15 exact per-point hydrogen compressibility slopes in
$\mathrm{Pa}^{-1}$. -/
noncomputable def hydrogenMeanSlope : ℝ :=
  (∑ i : Fin 15, hydrogenPointSlope i) / 15

/-- Definitional unfolding of `hydrogenMeanSlope`. -/
theorem hydrogenMeanSlope_def :
    hydrogenMeanSlope = (∑ i : Fin 15, hydrogenPointSlope i) / 15 := by rfl

/-- Every per-point hydrogen compressibility slope is strictly positive. -/
theorem hydrogenPointSlope_pos (i : Fin 15) : 0 < hydrogenPointSlope i :=
  compressibilitySlopeFromAtm_pos (hydrogenExpPressureAtm_pos i) (one_lt_hydrogenExpZ i)

/-- Each per-point slope recovers the corresponding experimental $Z_{\mathrm{H}_2}$ value
identically. -/
theorem hydrogenPointSlope_recovery (i : Fin 15) :
    1 + hydrogenPointSlope i * (hydrogenExpPressureAtm i * paPerAtm) = hydrogenExpZ i :=
  compressibilitySlopeFromAtm_recovery (hydrogenExpPressureAtm_ne_zero i) (hydrogenExpZ i)

/-- Tight enclosure of all 15 exact per-point hydrogen slopes: every measurement satisfies
$5.71 \times 10^{-9} < a_h(p_i) < 5.93 \times 10^{-9}\,\mathrm{Pa}^{-1}$. -/
theorem hydrogenPointSlope_mem_Ioo (i : Fin 15) :
    hydrogenPointSlope i ∈ Set.Ioo (5.71e-9 : ℝ) (5.93e-9 : ℝ) := by
  fin_cases i <;>
    norm_num [Set.mem_Ioo, hydrogenPointSlope, compressibilitySlopeFromAtm,
      hydrogenExpPressureAtm, hydrogenExpZ, paPerAtm]

/-- Explicit formula for the lowest-pressure measurement $(3.5129\,\mathrm{atm}, 1.0021)$. -/
theorem hydrogenPointSlope_last_eq :
    hydrogenPointSlope ⟨14, by decide⟩ = (1.0021 - 1) / (3.5129 * paPerAtm) := by rfl

/-- At $(3.5129\,\mathrm{atm}, 1.0021)$, the exact slope $(1.0021 - 1) / (3.5129 \cdot 101{,}325)$
agrees with $5.90 \times 10^{-9}\,\mathrm{Pa}^{-1}$ to within $3 \times 10^{-13}$. -/
theorem hydrogen_worked_example_approx :
    |(1.0021 - 1) / (3.5129 * paPerAtm) - 5.90e-9| < 3e-13 := by
  norm_num [paPerAtm]

/-- Arithmetic counterexample showing that $(1.0021 - 1) / (3.5129 \cdot 101{,}325)$ does not
equal $5.97 \times 10^{-8}$. -/
theorem hydrogen_worked_example_ne_claimed :
    (1.0021 - 1) / (3.5129 * paPerAtm) ≠ 5.97e-8 := by
  norm_num [paPerAtm]

/-- Quantitative separation showing that $(1.0021 - 1) / (3.5129 \cdot 101{,}325)$ differs from
$5.97 \times 10^{-8}$ by more than $5.37 \times 10^{-8}$. -/
theorem hydrogen_worked_example_dist_claimed :
    5.37e-8 < |(1.0021 - 1) / (3.5129 * paPerAtm) - 5.97e-8| := by
  norm_num [paPerAtm]

private lemma sum_fin15_eq (f : Fin 15 → ℝ) :
    (∑ i : Fin 15, f i) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
      f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ := by
  simp [Fin.sum_univ_succ]
  ring

/-- The mean exact hydrogen compressibility slope is strictly positive. -/
theorem hydrogenMeanSlope_pos : 0 < hydrogenMeanSlope := by
  rw [hydrogenMeanSlope_def, sum_fin15_eq]
  norm_num [hydrogenPointSlope, compressibilitySlopeFromAtm,
    hydrogenExpPressureAtm, hydrogenExpZ, paPerAtm]

/-- The mean exact hydrogen compressibility slope lies in $(5.71 \times 10^{-9},
5.93 \times 10^{-9})\,\mathrm{Pa}^{-1}$ and agrees with $5.7964 \times 10^{-9}\,\mathrm{Pa}^{-1}$
to within $10^{-12}$. -/
theorem hydrogenMeanSlope_approx : |hydrogenMeanSlope - 5.7964e-9| < 1e-12 := by
  rw [hydrogenMeanSlope_def, sum_fin15_eq]
  norm_num [hydrogenPointSlope, compressibilitySlopeFromAtm,
    hydrogenExpPressureAtm, hydrogenExpZ, paPerAtm]

/-- Printed $a_h$ column entries from the 15-row hydrogen compressibility table. -/
noncomputable def hydrogenTabulatedSlope : Fin 15 → ℝ
  | ⟨0, _⟩ => 5.999e-8
  | ⟨1, _⟩ => 5.971e-8
  | ⟨2, _⟩ => 5.922e-8
  | ⟨3, _⟩ => 5.906e-8
  | ⟨4, _⟩ => 5.880e-8
  | ⟨5, _⟩ => 5.840e-8
  | ⟨6, _⟩ => 5.806e-8
  | ⟨7, _⟩ => 5.801e-8
  | ⟨8, _⟩ => 5.780e-8
  | ⟨9, _⟩ => 5.830e-8
  | ⟨10, _⟩ => 5.805e-8
  | ⟨11, _⟩ => 5.811e-8
  | ⟨12, _⟩ => 5.815e-8
  | ⟨13, _⟩ => 5.845e-8
  | ⟨14, _⟩ => 5.970e-8
  | ⟨n + 15, h⟩ => (Nat.not_lt_of_ge (Nat.le_add_left 15 n) h).elim

/-- Arithmetic mean of the 15 printed $a_h$ entries `hydrogenTabulatedSlope`. -/
noncomputable def hydrogenTabulatedMeanSlope : ℝ :=
  (∑ i : Fin 15, hydrogenTabulatedSlope i) / 15

/-- Definitional unfolding of `hydrogenTabulatedMeanSlope`. -/
theorem hydrogenTabulatedMeanSlope_def :
    hydrogenTabulatedMeanSlope = (∑ i : Fin 15, hydrogenTabulatedSlope i) / 15 := by rfl

/-- Reported rounded mean $5.865 \times 10^{-8}$ of the printed $a_h$ column. -/
noncomputable def tabulatedHydrogenSlopeApprox : ℝ := 5.865e-8

/-- Definitional unfolding of `tabulatedHydrogenSlopeApprox`. -/
theorem tabulatedHydrogenSlopeApprox_def : tabulatedHydrogenSlopeApprox = 5.865e-8 := by rfl

/-- Every printed $a_h$ entry in `hydrogenTabulatedSlope` lies strictly between
$5.77 \times 10^{-8}$ and $6.01 \times 10^{-8}$. -/
theorem hydrogenTabulatedSlope_mem_Ioo (i : Fin 15) :
    hydrogenTabulatedSlope i ∈ Set.Ioo (5.77e-8 : ℝ) (6.01e-8 : ℝ) := by
  fin_cases i <;> norm_num [Set.mem_Ioo, hydrogenTabulatedSlope]

/-- Every printed $a_h$ entry agrees within $6 \times 10^{-12}$ with $(Z_i - 1) / (p_i \cdot
10{,}013.25)$, accounting for the conversion factor discrepancy relative to $101{,}325$. -/
theorem hydrogenTabulatedSlope_from_scaled_factor (i : Fin 15) :
    |(hydrogenExpZ i - 1) / (hydrogenExpPressureAtm i * 10013.25) -
      hydrogenTabulatedSlope i| < 6e-12 := by
  fin_cases i <;>
    norm_num [hydrogenExpZ, hydrogenExpPressureAtm, hydrogenTabulatedSlope]

/-- Exact rational evaluation of the mean of the 15 printed $a_h$ entries:
`hydrogenTabulatedMeanSlope = 5.8654e-8`. -/
theorem hydrogenTabulatedMeanSlope_eq : hydrogenTabulatedMeanSlope = 5.8654e-8 := by
  rw [hydrogenTabulatedMeanSlope_def, sum_fin15_eq]
  norm_num [hydrogenTabulatedSlope]

/-- The mean of the printed $a_h$ entries agrees with $5.865 \times 10^{-8}$ to within
$5 \times 10^{-12}$ (and in particular within $2 \times 10^{-10}$). -/
theorem hydrogenTabulatedMeanSlope_approx :
    |hydrogenTabulatedMeanSlope - tabulatedHydrogenSlopeApprox| < 5e-12 := by
  rw [hydrogenTabulatedMeanSlope_eq, tabulatedHydrogenSlopeApprox_def]
  norm_num

/-- Hydrogen linear compressibility slope $a_{\mathrm{H}} = 0.59 \times 10^{-8}\,\mathrm{Pa}^{-1}$
used in non-ideal pipeline network simulations. -/
noncomputable def simHydrogenSlope : ℝ := 0.59e-8

/-- Definitional unfolding of `simHydrogenSlope`. -/
theorem simHydrogenSlope_def : simHydrogenSlope = 0.59e-8 := by rfl

/-- Strict positivity of the simulation hydrogen compressibility slope. -/
@[simp]
theorem simHydrogenSlope_pos : 0 < simHydrogenSlope := by
  norm_num [simHydrogenSlope]

/-- Linear compressibility factor approximation $Z_{\mathrm{H}}(p) = 1 + (0.59 \times 10^{-8}) p$
for hydrogen as a function of pressure $p$ in Pascals. -/
noncomputable def simHydrogenZ (p : ℝ) : ℝ := 1 + simHydrogenSlope * p

/-- Definitional unfolding of `simHydrogenZ`. -/
theorem simHydrogenZ_def (p : ℝ) : simHydrogenZ p = 1 + simHydrogenSlope * p := by rfl

/-- Equivalence between `simHydrogenZ` and `linearCompressibility simHydrogenSlope`. -/
theorem simHydrogenZ_eq_linearCompressibility (p : ℝ) :
    simHydrogenZ p = linearCompressibility simHydrogenSlope p := by
  rw [simHydrogenZ_def, linearCompressibility_def]

/-- At zero pressure, `simHydrogenZ` equals the ideal-gas compressibility factor $1$. -/
@[simp]
theorem simHydrogenZ_zero : simHydrogenZ 0 = 1 := by
  simp [simHydrogenZ]

/-- `simHydrogenZ` is strictly increasing in pressure across $\mathbb{R}$. -/
theorem strictMono_simHydrogenZ : StrictMono simHydrogenZ := by
  intro p₁ p₂ hp
  rw [simHydrogenZ_eq_linearCompressibility, simHydrogenZ_eq_linearCompressibility]
  exact strictMono_linearCompressibility simHydrogenSlope_pos hp

/-- For every positive pressure $p > 0$, `simHydrogenZ p` strictly exceeds the ideal-gas value
$1$. -/
theorem one_lt_simHydrogenZ {p : ℝ} (hp : 0 < p) : 1 < simHydrogenZ p := by
  have h := strictMono_simHydrogenZ hp
  simpa using h

/-- For every nonnegative pressure $p \ge 0$, `simHydrogenZ p` is strictly positive. -/
theorem simHydrogenZ_pos {p : ℝ} (hp : 0 ≤ p) : 0 < simHydrogenZ p := by
  unfold simHydrogenZ
  have hmul : 0 ≤ simHydrogenSlope * p := mul_nonneg (le_of_lt simHydrogenSlope_pos) hp
  linarith

/-- The exact experimental mean slope `hydrogenMeanSlope` agrees with the simulation hydrogen
slope `simHydrogenSlope` ($0.59 \times 10^{-8}\,\mathrm{Pa}^{-1}$) to within
$1.1 \times 10^{-10}\,\mathrm{Pa}^{-1}$. -/
theorem hydrogenMeanSlope_close_to_simHydrogenSlope :
    |hydrogenMeanSlope - simHydrogenSlope| < 1.1e-10 := by
  rw [hydrogenMeanSlope_def, sum_fin15_eq]
  norm_num [hydrogenPointSlope, compressibilitySlopeFromAtm,
    hydrogenExpPressureAtm, hydrogenExpZ, paPerAtm, simHydrogenSlope]

/-- Uniform validation of the simulation hydrogen correlation against the experimental dataset:
across all 15 measurements ($3.5129\,\mathrm{atm}$ to $83.731\,\mathrm{atm}$), `simHydrogenZ`
reproduces $Z_{\mathrm{H}_2}$ with absolute error strictly below $4 \times 10^{-4}$. -/
theorem simHydrogenZ_exp_error_lt (i : Fin 15) :
    |simHydrogenZ (hydrogenExpPressureAtm i * paPerAtm) - hydrogenExpZ i| < 4e-4 := by
  fin_cases i <;>
    norm_num [simHydrogenZ, simHydrogenSlope, hydrogenExpPressureAtm, hydrogenExpZ, paPerAtm]

/-! ### 3. Natural Gas Pseudo-Critical & Pseudo-Reduced Compressibility Correlations -/

/-- Pseudo-reduced temperature $T_{pr} = T / T_{pc}$ (Dranchuk, Purvis, and Robinson, 1971), where
$T$ and $T_{pc}$ are expressed in degrees Rankine. -/
noncomputable def pseudoReducedTemp (T Tpc : ℝ) : ℝ := T / Tpc

/-- Definitional unfolding of `pseudoReducedTemp`. -/
theorem pseudoReducedTemp_def (T Tpc : ℝ) : pseudoReducedTemp T Tpc = T / Tpc := by rfl

/-- Pseudo-reduced pressure $P_{pr} = P / P_{pc}$ (Dranchuk, Purvis, and Robinson, 1971), where
$P$ and $P_{pc}$ share common pressure units. -/
noncomputable def pseudoReducedPress (P Ppc : ℝ) : ℝ := P / Ppc

/-- Definitional unfolding of `pseudoReducedPress`. -/
theorem pseudoReducedPress_def (P Ppc : ℝ) : pseudoReducedPress P Ppc = P / Ppc := by rfl

/-- Zero temperature maps to zero pseudo-reduced temperature. -/
@[simp]
theorem pseudoReducedTemp_zero_left (Tpc : ℝ) : pseudoReducedTemp 0 Tpc = 0 := by
  simp [pseudoReducedTemp]

/-- Zero pressure maps to zero pseudo-reduced pressure. -/
@[simp]
theorem pseudoReducedPress_zero_left (Ppc : ℝ) : pseudoReducedPress 0 Ppc = 0 := by
  simp [pseudoReducedPress]

/-- Strict positivity of pseudo-reduced temperature when $T > 0$ and $T_{pc} > 0$. -/
theorem pseudoReducedTemp_pos {T Tpc : ℝ} (hT : 0 < T) (hTpc : 0 < Tpc) :
    0 < pseudoReducedTemp T Tpc :=
  div_pos hT hTpc

/-- Strict positivity of pseudo-reduced pressure when $P > 0$ and $P_{pc} > 0$. -/
theorem pseudoReducedPress_pos {P Ppc : ℝ} (hP : 0 < P) (hPpc : 0 < Ppc) :
    0 < pseudoReducedPress P Ppc :=
  div_pos hP hPpc

/-- Recovering $P_{pr}$ from dimensional pressure $P = P_{pr} \cdot P_{pc}$ when $P_{pc} \neq 0$. -/
theorem pseudoReducedPress_mul_cancel {Ppr Ppc : ℝ} (hPpc : Ppc ≠ 0) :
    pseudoReducedPress (Ppr * Ppc) Ppc = Ppr :=
  mul_div_cancel_right₀ Ppr hPpc

/-- Sutton's (1985) quadratic correlation for natural-gas pseudo-critical temperature (in
${}^\circ\mathrm{R}$) as a function of gas specific gravity $\gamma_g$:
$T_{pc}(\gamma_g) = 169.2 + 349.5\,\gamma_g - 74.0\,\gamma_g^2$. -/
noncomputable def suttonPseudoCriticalTemp (γg : ℝ) : ℝ :=
  169.2 + 349.5 * γg - 74.0 * γg ^ 2

/-- Definitional unfolding of `suttonPseudoCriticalTemp`. -/
theorem suttonPseudoCriticalTemp_def (γg : ℝ) :
    suttonPseudoCriticalTemp γg = 169.2 + 349.5 * γg - 74.0 * γg ^ 2 := by rfl

/-- Sutton's (1985) quadratic correlation for natural-gas pseudo-critical pressure (in
$\mathrm{psi}$) as a function of gas specific gravity $\gamma_g$:
$P_{pc}(\gamma_g) = 756.8 - 131.07\,\gamma_g - 3.6\,\gamma_g^2$. -/
noncomputable def suttonPseudoCriticalPress (γg : ℝ) : ℝ :=
  756.8 - 131.07 * γg - 3.6 * γg ^ 2

/-- Definitional unfolding of `suttonPseudoCriticalPress`. -/
theorem suttonPseudoCriticalPress_def (γg : ℝ) :
    suttonPseudoCriticalPress γg = 756.8 - 131.07 * γg - 3.6 * γg ^ 2 := by rfl

private lemma quad_sub_quad (a b c x y : ℝ) :
    (a + b * y - c * y ^ 2) - (a + b * x - c * x ^ 2) =
      (y - x) * (b - c * (x + y)) := by
  ring

/-- Sutton's pseudo-critical temperature correlation is strictly increasing on the natural-gas
specific-gravity interval $[0.5, 1.0]$ (since $T_{pc}'(\gamma_g) = 349.5 - 148\,\gamma_g > 0$). -/
theorem strictMonoOn_suttonPseudoCriticalTemp :
    StrictMonoOn suttonPseudoCriticalTemp (Set.Icc (0.5 : ℝ) (1.0 : ℝ)) := by
  intro x hx y hy hxy
  rcases hx with ⟨_, hx₂⟩
  rcases hy with ⟨_, hy₂⟩
  unfold suttonPseudoCriticalTemp
  have hxy_le : x + y ≤ 1.0 + 1.0 := add_le_add hx₂ hy₂
  have h148 : 74.0 * (x + y) ≤ 74.0 * (1.0 + 1.0) :=
    mul_le_mul_of_nonneg_left hxy_le (by norm_num)
  have hbound : 74.0 * (1.0 + 1.0) < (349.5 : ℝ) := by norm_num
  have hfac : 0 < 349.5 - 74.0 * (x + y) := sub_pos.mpr (lt_of_le_of_lt h148 hbound)
  have hdiff := quad_sub_quad 169.2 349.5 74.0 x y
  have hpos : 0 < (y - x) * (349.5 - 74.0 * (x + y)) := mul_pos (sub_pos.mpr hxy) hfac
  exact sub_pos.mp (hdiff.symm ▸ hpos)

/-- Sutton's pseudo-critical pressure correlation is strictly decreasing on the natural-gas
specific-gravity interval $[0.5, 1.0]$ (since $P_{pc}'(\gamma_g) = -131.07 - 7.2\,\gamma_g < 0$). -/
theorem strictAntiOn_suttonPseudoCriticalPress :
    StrictAntiOn suttonPseudoCriticalPress (Set.Icc (0.5 : ℝ) (1.0 : ℝ)) := by
  intro x hx y hy hxy
  rcases hx with ⟨hx₁, _⟩
  rcases hy with ⟨hy₁, _⟩
  unfold suttonPseudoCriticalPress
  have hxy_pos : 0 < x + y := add_pos (lt_of_lt_of_le (by norm_num) hx₁)
    (lt_of_lt_of_le (by norm_num) hy₁)
  have hfac : 0 < 131.07 + 3.6 * (x + y) :=
    add_pos (by norm_num) (mul_pos (by norm_num) hxy_pos)
  have hdiff :
      (756.8 - 131.07 * x - 3.6 * x ^ 2) - (756.8 - 131.07 * y - 3.6 * y ^ 2) =
        (y - x) * (131.07 + 3.6 * (x + y)) := by ring
  have hpos : 0 < (y - x) * (131.07 + 3.6 * (x + y)) := mul_pos (sub_pos.mpr hxy) hfac
  exact sub_pos.mp (hdiff.symm ▸ hpos)

/-- Sharp range enclosure for Sutton's pseudo-critical temperature on $\gamma_g \in [0.5, 1.0]$:
$325.45 \le T_{pc}(\gamma_g) \le 444.7$. -/
theorem suttonPseudoCriticalTemp_mem_Icc {γg : ℝ}
    (hγ : γg ∈ Set.Icc (0.5 : ℝ) (1.0 : ℝ)) :
    suttonPseudoCriticalTemp γg ∈ Set.Icc (325.45 : ℝ) (444.7 : ℝ) := by
  have hlo : suttonPseudoCriticalTemp 0.5 ≤ suttonPseudoCriticalTemp γg :=
    strictMonoOn_suttonPseudoCriticalTemp.monotoneOn ⟨by norm_num, by norm_num⟩ hγ hγ.1
  have hhi : suttonPseudoCriticalTemp γg ≤ suttonPseudoCriticalTemp 1.0 :=
    strictMonoOn_suttonPseudoCriticalTemp.monotoneOn hγ ⟨by norm_num, by norm_num⟩ hγ.2
  constructor
  · norm_num [suttonPseudoCriticalTemp] at hlo ⊢
    exact hlo
  · norm_num [suttonPseudoCriticalTemp] at hhi ⊢
    exact hhi

/-- Sharp range enclosure for Sutton's pseudo-critical pressure on $\gamma_g \in [0.5, 1.0]$:
$622.13 \le P_{pc}(\gamma_g) \le 690.365$. -/
theorem suttonPseudoCriticalPress_mem_Icc {γg : ℝ}
    (hγ : γg ∈ Set.Icc (0.5 : ℝ) (1.0 : ℝ)) :
    suttonPseudoCriticalPress γg ∈ Set.Icc (622.13 : ℝ) (690.365 : ℝ) := by
  have hhi : suttonPseudoCriticalPress γg ≤ suttonPseudoCriticalPress 0.5 :=
    strictAntiOn_suttonPseudoCriticalPress.antitoneOn ⟨by norm_num, by norm_num⟩ hγ hγ.1
  have hlo : suttonPseudoCriticalPress 1.0 ≤ suttonPseudoCriticalPress γg :=
    strictAntiOn_suttonPseudoCriticalPress.antitoneOn hγ ⟨by norm_num, by norm_num⟩ hγ.2
  constructor
  · norm_num [suttonPseudoCriticalPress] at hlo ⊢
    exact hlo
  · norm_num [suttonPseudoCriticalPress] at hhi ⊢
    exact hhi

/-- Strict positivity of Sutton's pseudo-critical temperature across $\gamma_g \in [0.5, 1.0]$. -/
theorem suttonPseudoCriticalTemp_pos {γg : ℝ}
    (hγ : γg ∈ Set.Icc (0.5 : ℝ) (1.0 : ℝ)) :
    0 < suttonPseudoCriticalTemp γg :=
  lt_of_lt_of_le (by norm_num) (suttonPseudoCriticalTemp_mem_Icc hγ).1

/-- Strict positivity of Sutton's pseudo-critical pressure across $\gamma_g \in [0.5, 1.0]$. -/
theorem suttonPseudoCriticalPress_pos {γg : ℝ}
    (hγ : γg ∈ Set.Icc (0.5 : ℝ) (1.0 : ℝ)) :
    0 < suttonPseudoCriticalPress γg :=
  lt_of_lt_of_le (by norm_num) (suttonPseudoCriticalPress_mem_Icc hγ).1

/-- Benchmark specific gravity $\gamma_g = 0.7$ for pipeline natural gas. -/
noncomputable def ngSpecificGravity : ℝ := 0.7

/-- Definitional unfolding of `ngSpecificGravity`. -/
theorem ngSpecificGravity_def : ngSpecificGravity = 0.7 := by rfl

/-- The benchmark specific gravity $\gamma_g = 0.7$ lies in the standard interval $[0.5, 1.0]$. -/
theorem ngSpecificGravity_mem_Icc : ngSpecificGravity ∈ Set.Icc (0.5 : ℝ) (1.0 : ℝ) := by
  norm_num [Set.mem_Icc, ngSpecificGravity]

/-- Exact evaluation of Sutton's pseudo-critical temperature at $\gamma_g = 0.7$:
$T_{pc}^{\mathrm{ng}} = 377.59\,{}^\circ\mathrm{R}$. -/
@[simp]
theorem suttonPseudoCriticalTemp_ng :
    suttonPseudoCriticalTemp ngSpecificGravity = 377.59 := by
  norm_num [suttonPseudoCriticalTemp, ngSpecificGravity]

/-- Exact evaluation of Sutton's pseudo-critical pressure at $\gamma_g = 0.7$:
$P_{pc}^{\mathrm{ng}} = 663.287\,\mathrm{psi}$. -/
@[simp]
theorem suttonPseudoCriticalPress_ng :
    suttonPseudoCriticalPress ngSpecificGravity = 663.287 := by
  norm_num [suttonPseudoCriticalPress, ngSpecificGravity]

/-- At $T = 536.67\,{}^\circ\mathrm{R}$ and $\gamma_g = 0.7$, the natural-gas pseudo-reduced
temperature $T_{pr}^{\mathrm{ng}} = 536.67 / 377.59$ agrees with $1.4213$ to within $10^{-4}$
(in fact within $4 \times 10^{-6}$). -/
theorem ng_pseudoReducedTemp_approx :
    |pseudoReducedTemp standardRefTempRankine
        (suttonPseudoCriticalTemp ngSpecificGravity) - 1.4213| < 1e-4 := by
  norm_num [pseudoReducedTemp, standardRefTempRankine, suttonPseudoCriticalTemp, ngSpecificGravity]

/-- Rewriting a linear compressibility approximation $Z(P_{pr}) = 1 + a_1 P_{pr}$ directly in terms
of pressure $p$ via $a_{\mathrm{ng}} = a_1 / P_{pc}$. -/
theorem linearCompressibility_pseudoReduced (a1 p Ppc : ℝ) :
    1 + a1 * pseudoReducedPress p Ppc = 1 + (a1 / Ppc) * p := by
  unfold pseudoReducedPress
  ring

/-- Rewriting a pseudo-reduced linear compressibility correlation in terms of pressure
$p_{\mathrm{Pa}}$ in Pascals using the $\mathrm{psi}/\mathrm{Pa}$ conversion factor `psiPerPa`:
$1 + a_1 \cdot \frac{p_{\mathrm{Pa}} \cdot \mathrm{psiPerPa}}{P_{pc}} =
1 + \left(\frac{a_1}{P_{pc}} \cdot \mathrm{psiPerPa}\right) p_{\mathrm{Pa}}$. -/
theorem linearCompressibility_pseudoReduced_pa (a1 pPa Ppc : ℝ) :
    1 + a1 * pseudoReducedPress (pPa * psiPerPa) Ppc =
      1 + (a1 / Ppc * psiPerPa) * pPa := by
  unfold pseudoReducedPress
  ring

/-- Exact bidirectional conversion between the dimensionless pseudo-reduced slope $a_1$ and the
dimensional slope $a_{\mathrm{ng}}$ (in $\mathrm{Pa}^{-1}$) whenever $P_{pc} \neq 0$. -/
theorem dimensionalSlope_iff_pseudoReducedSlope {a1 aNg Ppc : ℝ} (hPpc : Ppc ≠ 0) :
    aNg = a1 / Ppc * psiPerPa ↔ a1 = aNg * Ppc / psiPerPa := by
  have hpsi : psiPerPa ≠ 0 := psiPerPa_ne_zero
  constructor <;> intro h <;> subst h <;> field_simp [hPpc, hpsi]

/-- Exact evaluation of the Kareem, Iwalewa, and Al-Marhoun (2016) pseudo-reduced natural-gas
slope at $(P_{pr}, Z) = (2, 0.7666)$: $(0.7666 - 1) / 2 = -0.1167$. -/
theorem kareem_pseudoReduced_slope_eq : (0.7666 - 1 : ℝ) / 2 = -0.1167 := by
  norm_num

/-- Connection of the Kareem et al. pseudo-reduced slope to `compressibilitySlopeFromPoint`. -/
@[simp]
theorem compressibilitySlopeFromPoint_kareem :
    compressibilitySlopeFromPoint 2 0.7666 = -0.1167 := by
  norm_num [compressibilitySlopeFromPoint]

/-- Dimensional natural-gas compressibility slope (in $\mathrm{Pa}^{-1}$) derived from the Kareem
et al. calibration point $(P_{pr}, Z) = (2, 0.7666)$ and Sutton's $P_{pc}(0.7) = 663.287$:
$a_{\mathrm{ng}} = (-0.1167 / 663.287) \cdot 0.000145$. -/
noncomputable def kareemNaturalGasSlopePa : ℝ := (-0.1167 / 663.287) * psiPerPa

/-- Definitional unfolding of `kareemNaturalGasSlopePa`. -/
theorem kareemNaturalGasSlopePa_def :
    kareemNaturalGasSlopePa = (-0.1167 / 663.287) * psiPerPa := by rfl

/-- `kareemNaturalGasSlopePa` arises directly from `compressibilitySlopeFromPoint 2 0.7666` divided
by `suttonPseudoCriticalPress ngSpecificGravity` and scaled by `psiPerPa`. -/
theorem kareemNaturalGasSlopePa_eq_sutton :
    kareemNaturalGasSlopePa =
      (compressibilitySlopeFromPoint 2 0.7666 / suttonPseudoCriticalPress ngSpecificGravity) *
        psiPerPa := by
  simp [kareemNaturalGasSlopePa]

/-- Natural-gas linear compressibility slope
$a_{\mathrm{NG}} = -0.25 \times 10^{-7}\,\mathrm{Pa}^{-1}$ used in non-ideal pipeline network
simulations. -/
noncomputable def simNaturalGasSlope : ℝ := -0.25e-7

/-- Definitional unfolding of `simNaturalGasSlope`. -/
theorem simNaturalGasSlope_def : simNaturalGasSlope = -0.25e-7 := by rfl

/-- Strict negativity of the simulation natural-gas compressibility slope. -/
@[simp]
theorem simNaturalGasSlope_neg : simNaturalGasSlope < 0 := by
  norm_num [simNaturalGasSlope]

/-- The calibrated slope `kareemNaturalGasSlopePa` ($\approx -2.5512 \times 10^{-8}$) agrees with
the simulation slope `simNaturalGasSlope` ($-0.25 \times 10^{-7}\,\mathrm{Pa}^{-1}$) to within
$6 \times 10^{-10}\,\mathrm{Pa}^{-1}$. -/
theorem kareemNaturalGasSlopePa_approx :
    |kareemNaturalGasSlopePa - simNaturalGasSlope| < 6e-10 := by
  norm_num [kareemNaturalGasSlopePa, psiPerPa, simNaturalGasSlope]

/-- Linear compressibility factor approximation $Z_{\mathrm{NG}}(p) = 1 - (0.25 \times 10^{-7}) p$
for natural gas as a function of pressure $p$ in Pascals. -/
noncomputable def simNaturalGasZ (p : ℝ) : ℝ := 1 + simNaturalGasSlope * p

/-- Definitional unfolding of `simNaturalGasZ`. -/
theorem simNaturalGasZ_def (p : ℝ) : simNaturalGasZ p = 1 + simNaturalGasSlope * p := by rfl

/-- Equivalence between `simNaturalGasZ` and `linearCompressibility simNaturalGasSlope`. -/
theorem simNaturalGasZ_eq_linearCompressibility (p : ℝ) :
    simNaturalGasZ p = linearCompressibility simNaturalGasSlope p := by
  rw [simNaturalGasZ_def, linearCompressibility_def]

/-- At zero pressure, `simNaturalGasZ` equals the ideal-gas compressibility factor $1$. -/
@[simp]
theorem simNaturalGasZ_zero : simNaturalGasZ 0 = 1 := by
  simp [simNaturalGasZ]

/-- `simNaturalGasZ` is strictly decreasing in pressure across $\mathbb{R}$. -/
theorem strictAnti_simNaturalGasZ : StrictAnti simNaturalGasZ := by
  intro p₁ p₂ hp
  rw [simNaturalGasZ_eq_linearCompressibility, simNaturalGasZ_eq_linearCompressibility]
  exact strictAnti_linearCompressibility simNaturalGasSlope_neg hp

/-- Sub-ideal compressibility of natural gas: for every positive pressure $p > 0$,
`simNaturalGasZ p < 1`. -/
theorem simNaturalGasZ_lt_one {p : ℝ} (hp : 0 < p) : simNaturalGasZ p < 1 := by
  have h := strictAnti_simNaturalGasZ hp
  simpa using h

/-- Exact domain of thermodynamic positivity for the linear natural-gas compressibility factor:
`0 < simNaturalGasZ p` holds iff $p < 4 \times 10^7\,\mathrm{Pa}$ ($40\,\mathrm{MPa}$). -/
theorem simNaturalGasZ_pos_iff (p : ℝ) : 0 < simNaturalGasZ p ↔ p < 4e7 := by
  unfold simNaturalGasZ simNaturalGasSlope
  have hcoef : (-0.25e-7 : ℝ) * p = -(p / 4e7) := by norm_num; ring
  have h4 : (0 : ℝ) < 4e7 := by norm_num
  rw [hcoef, ← sub_eq_add_neg, sub_pos, div_lt_one h4]

/-- Across the pipeline pressure regime $p < 4 \times 10^7\,\mathrm{Pa}$ ($40\,\mathrm{MPa}$),
`simNaturalGasZ p` is strictly positive. -/
theorem simNaturalGasZ_pos {p : ℝ} (hp : p < 4e7) : 0 < simNaturalGasZ p :=
  (simNaturalGasZ_pos_iff p).mpr hp

/-- At every positive pressure $p > 0$, natural gas is strictly more compressible (lower $Z$) than
hydrogen: `simNaturalGasZ p < 1 < simHydrogenZ p`. -/
theorem simNaturalGasZ_lt_simHydrogenZ {p : ℝ} (hp : 0 < p) :
    simNaturalGasZ p < simHydrogenZ p :=
  lt_trans (simNaturalGasZ_lt_one hp) (one_lt_simHydrogenZ hp)

end Papers.arxiv_2404_04451
