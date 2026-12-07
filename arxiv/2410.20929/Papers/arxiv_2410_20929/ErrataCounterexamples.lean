module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20929.DiscretisationAndScaling
public import Papers.arxiv_2410_20929.NumericalQuadrature
public import Papers.arxiv_2410_20929.SpaceTimeFormFactors
public import Papers.arxiv_2410_20929.ThermodynamicLimit
public import Papers.arxiv_2410_20929.TwoSpinonFormFactors
public import Papers.arxiv_2410_20929.XiRegularization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Errata in `arXiv:2410.20929v4`

This module formalizes concrete, non-degenerate counterexamples demonstrating why the literal
formulas written in `main.tex` (`arXiv:2410.20929v4`, formerly Eqs. (411), (521), (569), (588),
(600), (607), (619), (620), (625), (643), (712–740), (734), (805), and (806) in `v1`, plus the
new `main.tex:763`) fail under the paper's standing assumptions, complementing
`eq304_counterexample` in `StrongCouplingFormFactors.lean`.

All declarations are proved using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open Filter Topology
open scoped BigOperators

private lemma prod_fin2_real (f : Fin 2 → ℝ) :
    (∏ j : Fin 2, f j) = f 0 * f 1 :=
  Fin.prod_univ_two f

private lemma prod_fin3_real (f : Fin 3 → ℝ) :
    (∏ j : Fin 3, f j) = f 0 * f 1 * f 2 :=
  Fin.prod_univ_three f

private lemma prod_Iio_fin1_real (f : Fin 1 → Fin 1 → ℝ) :
    (∏ j : Fin 1, ∏ k ∈ Finset.Iio j, f j k) = 1 := by
  have h0 : Finset.Iio (0 : Fin 1) = ∅ := by
    ext x; simp [Fin.eq_zero x]
  simp [h0]

private lemma prod_Iio_fin2_real (f : Fin 2 → Fin 2 → ℝ) :
    (∏ j : Fin 2, ∏ k ∈ Finset.Iio j, f j k) = f 1 0 := by
  rw [Fin.prod_univ_two]
  have h0 : Finset.Iio (0 : Fin 2) = ∅ := by
    ext x; simp
  have h1 : Finset.Iio (1 : Fin 2) = {0} := by
    ext x; fin_cases x <;> simp
  simp [h0, h1]

/-- Concrete `N = 1`, `L = 1` counterexample to the literal prefactor `(2 / L)^(2N - 1)` in
`main.tex:325` of `arXiv:2410.20929v4` (formerly Eq. (521)): for strictly increasing
`barmu = ![-1, 1]` and midpoint `lam = ![0]`, the true prefactor `twoSpinonPrefactor barmu lam 1`
equals `4` (giving `twoSpinonDressedFormFactor barmu lam barmu Fin.elim0 1 = 1`), whereas
`twoSpinonPrefactorPaper barmu lam 1 = 8`. -/
theorem eq521_counterexample :
    let barmu : Fin 2 → ℝ := ![-1, 1]
    let lam : Fin 1 → ℝ := twoSpinonMidpoints barmu
    StrictMono barmu ∧
      twoSpinonPrefactor barmu lam 1 = 4 ∧
      twoSpinonPrefactorPaper barmu lam 1 = 8 ∧
      twoSpinonDressedFormFactor barmu lam barmu Fin.elim0 1 = 1 ∧
      twoSpinonPrefactorPaper barmu lam 1 ≠ twoSpinonPrefactor barmu lam 1 := by
  intro barmu lam
  have hb : StrictMono barmu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [barmu]
  have hlam0 : lam 0 = 0 := by
    simp [lam, twoSpinonMidpoints_apply, barmu]
  have htrue : twoSpinonPrefactor barmu lam 1 = 4 := by
    rw [twoSpinonPrefactor_apply, prod_Iio_fin1_real, prod_Iio_fin2_real, Fin.prod_univ_one,
      prod_fin2_real]
    simp [barmu, hlam0]
    norm_num
  have hpaper : twoSpinonPrefactorPaper barmu lam 1 = 8 := by
    rw [twoSpinonPrefactorPaper_eq_two_mul le_rfl, htrue]; norm_num
  have hf0 : twoSpinonDressedFormFactor barmu lam barmu Fin.elim0 1 = 1 := by
    have hd0 : dotProdDiff barmu (barmu 0) = 4 := by
      rw [dotProdDiff_at_idx hb.injective 0]
      have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by
        ext x; fin_cases x <;> simp
      rw [h0, Finset.prod_singleton]
      simp [barmu]
      norm_num
    have hd1 : dotProdDiff barmu (barmu 1) = 4 := by
      rw [dotProdDiff_at_idx hb.injective 1]
      have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by
        ext x; fin_cases x <;> simp
      rw [h1, Finset.prod_singleton]
      simp [barmu]
      norm_num
    rw [twoSpinonDressedFormFactor_apply, htrue, Fin.prod_univ_two]
    rw [hd0, hd1, Fin.prod_univ_one, Fin.prod_univ_zero, prod_Iio_fin2_real]
    simp [barmu, hlam0]
    norm_num
  refine ⟨hb, htrue, hpaper, hf0, ?_⟩
  rw [htrue, hpaper]; norm_num

/-- Concrete `N = 2` counterexample to the intermediate algebraic identity in `main.tex:373` of
`arXiv:2410.20929v4` (formerly Eq. (569)): for strictly increasing `barmu = ![-1, 0, 1]` and hole
index `h = 0` (`h_{m+3} = barmu 0 = -1`), the left-hand side `holeMidpointRatio barmu 0` equals
`3 / 8`, whereas the right-hand side written in `main.tex:373` evaluates to `3 / 4`. -/
theorem eq569_counterexample :
    let barmu : Fin 3 → ℝ := ![-1, 0, 1]
    let rhsEq569 : ℝ :=
      ((barmu 1 - barmu 0) / (barmu 2 - barmu 0)) *
        ((1 / 2) * (1 + (barmu 2 - barmu 0) / (barmu 1 - barmu 0)))
    StrictMono barmu ∧
      holeMidpointRatio barmu 0 = 3 / 8 ∧
      rhsEq569 = 3 / 4 ∧
      holeMidpointRatio barmu 0 ≠ rhsEq569 := by
  intro barmu rhsEq569
  have hb : StrictMono barmu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [barmu]
  have hlhs : holeMidpointRatio barmu 0 = 3 / 8 := by
    rw [holeMidpointRatio_eq_prod, prod_fin2_real]
    simp [barmu]
    norm_num
  have hrhs : rhsEq569 = 3 / 4 := by
    simp only [rhsEq569, barmu, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hb, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- Concrete `N = 2` counterexample to the uncompensated ratio bound `< 1` in `main.tex:411` of
`arXiv:2410.20929v4` (formerly Eq. (607)): for strictly increasing `barmu = ![-1, 0, 1]`
(`k_F = 1`), interior hole `h_{m+3} = barmu 1 = 0` (`|h_{m+3}| < 1`), and particle
`p_{m+3} = 10` (`|p_{m+3}| > 1`), the ratio written in `main.tex:411` evaluates to
`980100 / 159201 > 1`. -/
theorem eq607_counterexample :
    let barmu : Fin 3 → ℝ := ![-1, 0, 1]
    let lam : Fin 2 → ℝ := twoSpinonMidpoints barmu
    let hNew : ℝ := barmu 1
    let pNew : ℝ := 10
    let ratioEq607 : ℝ :=
      ((∏ j : Fin 2, (lam j - hNew) ^ 2) * (∏ j : Fin 3, (barmu j - pNew) ^ 2)) /
        (dotProdDiff barmu hNew * (∏ j : Fin 2, (lam j - pNew) ^ 2))
    StrictMono barmu ∧ |hNew| < 1 ∧ (1 : ℝ) < |pNew| ∧
      ratioEq607 = 980100 / 159201 ∧ 1 < ratioEq607 := by
  intro barmu lam hNew pNew ratioEq607
  have hb : StrictMono barmu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [barmu]
  have hh_val : hNew = 0 := by simp [hNew, barmu]
  have hlam0 : lam 0 = -(1 / 2) := by
    simp [lam, twoSpinonMidpoints_apply, barmu]; norm_num
  have hlam1 : lam 1 = 1 / 2 := by
    simp [lam, twoSpinonMidpoints_apply, barmu]
  have hdot : dotProdDiff barmu hNew = 1 := by
    change dotProdDiff barmu (barmu 1) = 1
    rw [dotProdDiff_at_idx hb.injective 1]
    have herase : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by
      ext x; fin_cases x <;> simp
    rw [herase, Finset.prod_pair (by decide)]
    simp [barmu]
  have hratio : ratioEq607 = 980100 / 159201 := by
    dsimp only [ratioEq607]
    rw [prod_fin2_real, prod_fin3_real, prod_fin2_real, hdot]
    simp only [hlam0, hlam1, hh_val, pNew, barmu, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  refine ⟨hb, ?_, ?_, hratio, ?_⟩
  · rw [hh_val]; norm_num
  · dsimp only [pNew]; norm_num
  · rw [hratio]; norm_num

/-- Concrete `(L, h₁, h₂) = (1, 1, 2)` counterexample to the spurious `e^{-1/2}` factor in
`main.tex:539` of `arXiv:2410.20929v4` (formerly Eq. (734)): the true limit of
`N^2 * gammaRescaledTwoSpinon 1 1 2 N` is
`C = 1 / (Gamma(1)^2 * Gamma(1/2)^2 * Gamma(2)^2 * Gamma(-1/2)^2) > 0`, whereas `main.tex:539`
predicts `Real.exp (-(1 / 2 : ℝ)) * C ≠ C`. -/
theorem eq734_counterexample :
    let C : ℝ :=
      (((1 : ℝ) - 2) / 1) ^ 2 /
        ((Real.Gamma 1) ^ 2 * (Real.Gamma (3 / 2 - 1)) ^ 2 *
          (Real.Gamma 2) ^ 2 * (Real.Gamma (3 / 2 - 2)) ^ 2)
    0 < C ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * gammaRescaledTwoSpinon 1 1 2 N) atTop (𝓝 C) ∧
      ¬ Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * gammaRescaledTwoSpinon 1 1 2 N) atTop
        (𝓝 (Real.exp (-(1 / 2 : ℝ)) * C)) := by
  intro C
  have hlim := tendsto_sq_mul_gammaRescaledTwoSpinon 1 1 2
  have hG1 : Real.Gamma (1 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGh1 : Real.Gamma (3 / 2 - (1 : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGh2 : Real.Gamma (3 / 2 - (2 : ℝ)) ≠ 0 := by
    have hrec := Real.Gamma_add_one (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by ring] at hrec
    intro h0
    rw [show (3 : ℝ) / 2 - 2 = -(1 / 2 : ℝ) by ring] at h0
    rw [h0, mul_zero] at hrec
    exact (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne' hrec
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨hC_pos, hlim, fun hfalse ↦ ?_⟩
  have heq : C = Real.exp (-(1 / 2 : ℝ)) * C := tendsto_nhds_unique hlim hfalse
  have hexp1 : Real.exp (-(1 / 2 : ℝ)) = 1 :=
    mul_right_cancel₀ hC_pos.ne' (by linarith)
  have hlt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Concrete counterexample to `main.tex:858` in Appendix B of `arXiv:2410.20929v4` (formerly
Eq. (805) in Appendix A): for `L = 1, beta = 1, eta = 0, mu = -1`, the left-hand side
`thermalCountingFn 1 1 0 (-1)` is strictly positive, whereas the right-hand side written in
`main.tex:858`, `-(1 / (4 * π * 1)) * energyIncompleteFermiDirac 1 0 (Real.sqrt 1)`, is strictly
negative. -/
theorem eq805_counterexample :
    let rhsEq805 : ℝ :=
      -(1 / (4 * Real.pi * 1)) * energyIncompleteFermiDirac 1 0 (Real.sqrt 1)
    0 < thermalCountingFn 1 1 0 (-1) ∧
      rhsEq805 < 0 ∧
      thermalCountingFn 1 1 0 (-1) ≠ rhsEq805 := by
  intro rhsEq805
  have hE1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have hpos_int : 0 < energyIncompleteFermiDirac 1 0 1 := by
    rw [energyIncompleteFermiDirac_def,
      MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici fun E hE ↦ by
          have hEpos : (0 : ℝ) < E := lt_of_lt_of_le zero_lt_one hE
          positivity)
        (integrableOn_energyFermiDirac_Ici 1 0 zero_le_one)]
    have hsub : Set.Ioi (1 : ℝ) ⊆
        Function.support (fun E : ℝ ↦ E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - 1 * 0))) ∩
          Set.Ici 1 := by
      intro E hE
      have hE1' : (1 : ℝ) < E := hE
      have hEpos : (0 : ℝ) < E := lt_trans zero_lt_one hE1'
      refine ⟨?_, le_of_lt hE1'⟩
      rw [Function.mem_support]
      positivity
    exact lt_of_lt_of_le (by simp) (MeasureTheory.measure_mono hsub)
  have hlhs : 0 < thermalCountingFn 1 1 0 (-1) := by
    rw [thermalCountingFn_eq_energy_nonpos 1 zero_lt_one 0 (by norm_num)]
    have harg : (1 : ℝ) * (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [harg]
    positivity
  have hrhs : rhsEq805 < 0 := by
    dsimp only [rhsEq805]
    rw [hE1]
    have hc : 0 < 1 / (4 * Real.pi * 1) := by positivity
    nlinarith
  refine ⟨hlhs, hrhs, ?_⟩
  linarith

/-- Concrete `N = 1`, `L = 1`, `λ₀ = 0`, `x = 0`, `η = 0` counterexample to the finite-size
determinant formula written in `main.tex:710–716` of `arXiv:2410.20929v4` (formerly Eq. (411)
and Eq. (416)): for any `t : ℝ`, both the literal `N - 1 = 0` empty intermediate set `M = ∅` and
the reflection-symmetric intermediate set `M = {-1, 1}` make `tgDiscreteXi 1 M 0 t 0 = 0`, so
`tgCorrelatorSumPaper` (including the `det(M(0))` factor multiplying
`(1 / (2π)) * tgDiscreteUpsilon`) evaluates to `0`, contradicting
`tgExactOneParticleCorrelator 1 0 0 t 0 = 1`. -/
theorem eq411_counterexample (t : ℝ) :
    tgCorrelatorSumPaper 1 0 (∅ : Finset ℝ) 0 t ![0] = 0 ∧
      tgCorrelatorSumPaper 1 0 ({-1, 1} : Finset ℝ) 0 t ![0] = 0 ∧
      tgExactOneParticleCorrelator 1 0 0 t 0 = 1 ∧
      tgCorrelatorSumPaper 1 0 (∅ : Finset ℝ) 0 t ![0] ≠
        tgExactOneParticleCorrelator 1 0 0 t 0 ∧
      tgCorrelatorSumPaper 1 0 ({-1, 1} : Finset ℝ) 0 t ![0] ≠
        tgExactOneParticleCorrelator 1 0 0 t 0 := by
  have h0 : tgCorrelatorSumPaper 1 0 (∅ : Finset ℝ) 0 t ![0] = 0 :=
    tgCorrelatorSumPaper_eq_zero_of_neg_mem one_ne_zero 0 (by simp) (fun μ hμ ↦ by simp at hμ) t
  have hsym : ∀ μ ∈ ({-1, 1} : Finset ℝ), -μ ∈ ({-1, 1} : Finset ℝ) := by
    intro μ hμ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hμ ⊢
    rcases hμ with rfl | rfl <;> norm_num
  have h0not : (0 : ℝ) ∉ ({-1, 1} : Finset ℝ) := by norm_num
  have h1 : tgCorrelatorSumPaper 1 0 ({-1, 1} : Finset ℝ) 0 t ![0] = 0 :=
    tgCorrelatorSumPaper_eq_zero_of_neg_mem one_ne_zero 0 h0not hsym t
  have hex : tgExactOneParticleCorrelator 1 0 0 t 0 = 1 :=
    tgExactOneParticleCorrelator_unit_ground t
  refine ⟨h0, h1, hex, ?_, ?_⟩
  · rw [h0, hex]; exact zero_ne_one
  · rw [h1, hex]; exact zero_ne_one

/-- Concrete `N = 2`, `h = 0` (`1`-indexed `h = 1`) counterexample to `main.tex:392` and
`main.tex:404` of `arXiv:2410.20929v4` (formerly Eqs. (588) and (600)): for strictly increasing
`barmu = ![-1, 0, 1]`, omitting the index-pairing reversal for `j > h` leaves only the factor
`j = 1`, where both products evaluate to `3 / 2 > 1` rather than `< 1`. -/
theorem eq588_eq600_counterexample :
    let barmu : Fin 3 → ℝ := ![-1, 0, 1]
    StrictMono barmu ∧
      (∏ j ∈ Finset.univ.erase (0 : Fin 2),
        (1 / 2 : ℝ) * (1 + (barmu j.succ - barmu 0) / (barmu j.castSucc - barmu 0))) =
        3 / 2 ∧
      (∏ j ∈ Finset.univ.erase (0 : Fin 2), (1 + 1 / (2 * ((j.1 : ℝ) - 0)))) = 3 / 2 ∧
      1 < (3 / 2 : ℝ) := by
  intro barmu
  have hb : StrictMono barmu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [barmu]
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by
    ext x; fin_cases x <;> simp
  have hp600 :
      (∏ j ∈ Finset.univ.erase (0 : Fin 2),
        (1 / 2 : ℝ) * (1 + (barmu j.succ - barmu 0) / (barmu j.castSucc - barmu 0))) =
        3 / 2 := by
    rw [herase, Finset.prod_singleton]
    simp [barmu]
    norm_num
  have hp588 :
      (∏ j ∈ Finset.univ.erase (0 : Fin 2), (1 + 1 / (2 * ((j.1 : ℝ) - 0)))) = 3 / 2 := by
    rw [herase, Finset.prod_singleton]
    norm_num
  exact ⟨hb, hp600, hp588, by norm_num⟩

/-- Concrete `N = 2` (`k_F = 1`) counterexample showing that `|pNew| > 2 * k_F` does not suffice
for the unpaired boundary factor `(barmu 0 - pNew)^2 / (barmu idx - pNew)^2 < 4` used to repair
`main.tex:411`: for `barmu = ![-1, 0, 1]`, `hNew = barmu 2 = 1`, and `pNew = 5 / 2`, we have
`|pNew| > 2 * 1` while `((-1) - 5 / 2)^2 / (1 - 5 / 2)^2 = 49 / 9 > 4`, explaining why the
sharp threshold `|pNew| > 3 * k_F` (`pNew > 2 * barmu N - barmu 0` or
`pNew < 2 * barmu 0 - barmu N`) is required. -/
theorem eq607_threshold_2kF_counterexample :
    let barmu : Fin 3 → ℝ := ![-1, 0, 1]
    let pNew : ℝ := 5 / 2
    StrictMono barmu ∧
      (2 : ℝ) * 1 < |pNew| ∧
      (barmu 0 - pNew) ^ 2 / (barmu 2 - pNew) ^ 2 = 49 / 9 ∧
      (4 : ℝ) < 49 / 9 := by
  intro barmu pNew
  have hb : StrictMono barmu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [barmu]
  refine ⟨hb, ?_, ?_, by norm_num⟩
  · dsimp only [pNew]; norm_num
  · simp only [barmu, pNew, Matrix.cons_val_zero, Matrix.cons_val_two]
    norm_num

/-- Concrete counterexample to the hole-product inequality in `main.tex:423` of
`arXiv:2410.20929v4` (formerly Eq. (619)): with `k_F = 1`, holes `h = ![9 / 10, 17 / 20]` and
`hNew = -(9 / 10)` inside `(-1, 1)`, and particle `pNew = 11 / 10` outside `[-1, 1]`, we have
`∏ j : Fin 2, (h j - pNew)^2 = 1 / 400 < 3969 / 400 = ∏ j : Fin 2, (h j - hNew)^2`, opposite
to `main.tex:423`. -/
theorem eq619_counterexample :
    let h : Fin 2 → ℝ := ![9 / 10, 17 / 20]
    let hNew : ℝ := -(9 / 10)
    let pNew : ℝ := 11 / 10
    |h 0| < 1 ∧ |h 1| < 1 ∧ |hNew| < 1 ∧ (1 : ℝ) < |pNew| ∧
      (∏ j : Fin 2, (h j - pNew) ^ 2) < ∏ j : Fin 2, (h j - hNew) ^ 2 := by
  intro h hNew pNew
  rw [prod_fin2_real, prod_fin2_real]
  simp only [h, hNew, pNew, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Concrete counterexample to the particle-product inequality in `main.tex:424` of
`arXiv:2410.20929v4` (formerly Eq. (620)): with `k_F = 1`, `p = ![2]`, `hNew = 0`, and
`pNew = 10`, we have `|hNew| < 1`, `1 < |p 0|`, and `1 < |pNew|`, yet
`∏ j : Fin 1, (p j - hNew)^2 = 4 < 64 = ∏ j : Fin 1, (p j - pNew)^2`, opposite to
`main.tex:424`. -/
theorem eq620_counterexample :
    let p : Fin 1 → ℝ := ![2]
    let hNew : ℝ := 0
    let pNew : ℝ := 10
    |hNew| < 1 ∧ (1 : ℝ) < |p 0| ∧ (1 : ℝ) < |pNew| ∧
      (∏ j : Fin 1, (p j - hNew) ^ 2) < ∏ j : Fin 1, (p j - pNew) ^ 2 := by
  intro p hNew pNew
  rw [Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [p, hNew, pNew, Matrix.cons_val_zero]
  norm_num

private lemma fin2_snoc_props (a b c : ℝ) (ha : |a| < 1) (hb : |b| < 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ j : Fin 2, |(![a, b] : Fin 2 → ℝ) j| < 1) ∧
      Function.Injective (![a, b] : Fin 2 → ℝ) ∧
      Function.Injective (Fin.snoc (![a, b] : Fin 2 → ℝ) c) := by
  have hsnoc : (Fin.snoc (![a, b] : Fin 2 → ℝ) c : Fin 3 → ℝ) = ![a, b, c] := by
    ext i; fin_cases i
    · change (Fin.snoc (![a, b] : Fin 2 → ℝ) c : Fin 3 → ℝ) (0 : Fin 2).castSucc = _
      rw [Fin.snoc_castSucc]; rfl
    · change (Fin.snoc (![a, b] : Fin 2 → ℝ) c : Fin 3 → ℝ) (1 : Fin 2).castSucc = _
      rw [Fin.snoc_castSucc]; rfl
    · change (Fin.snoc (![a, b] : Fin 2 → ℝ) c : Fin 3 → ℝ) (Fin.last 2) = _
      rw [Fin.snoc_last]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [ha, hb]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · rw [hsnoc]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma m0_twoSpinon_lt_of_ratio {N : ℕ} (barmu : Fin (N + 1) → ℝ)
    (h : Fin 2 → ℝ) (hNew pNew : ℝ) (hb : StrictMono barmu)
    (hh_inj : Function.Injective h) (hlh : ∀ j l, twoSpinonMidpoints barmu j ≠ h l)
    (hratio :
      1 < (((∏ j : Fin N, (twoSpinonMidpoints barmu j - hNew) ^ 2) *
            (∏ j : Fin (N + 1), (barmu j - pNew) ^ 2)) /
          ((∏ j ∈ Finset.univ.filter (fun j ↦ barmu j ≠ hNew), (barmu j - hNew) ^ 2) *
            ∏ j : Fin N, (twoSpinonMidpoints barmu j - pNew) ^ 2)) *
        (((∏ j : Fin 2, (h j - hNew) ^ 2) * (∏ j : Fin 0, (Fin.elim0 j - pNew) ^ 2)) /
          ((∏ j : Fin 2, (h j - pNew) ^ 2) * (hNew - pNew) ^ 2))) :
    0 < twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu) h Fin.elim0 1 ∧
      twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu) h Fin.elim0 1 <
        twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu)
          (Fin.snoc h hNew) ![pNew] 1 := by
  have hF0_pos :
      0 < twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu) h Fin.elim0 1 :=
    twoSpinonDressedFormFactor_pos barmu (twoSpinonMidpoints barmu) h Fin.elim0 zero_lt_one
      hb.injective (twoSpinonMidpoints_strictMono hb).injective hh_inj
      (fun i ↦ Fin.elim0 i) (twoSpinonMidpoints_ne_barmu hb) hlh
      (fun _ l ↦ Fin.elim0 l) (fun _ l ↦ Fin.elim0 l) (fun _ l ↦ Fin.elim0 l)
  have hsnoc_p : (Fin.snoc (Fin.elim0 : Fin 0 → ℝ) pNew : Fin 1 → ℝ) = ![pNew] := by
    ext i; rw [Fin.eq_zero i, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]; rfl
  have hF0_lt :
      twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu) h Fin.elim0 1 <
        twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu)
          (Fin.snoc h hNew) ![pNew] 1 := by
    rw [← hsnoc_p, twoSpinonDressedFormFactor_succ, mul_assoc]
    refine lt_mul_of_one_lt_right hF0_pos ?_
    rw [dotProdDiff_apply, hsnoc_p, Fin.prod_univ_one]
    exact hratio
  exact ⟨hF0_pos, hF0_lt⟩

/-- Concrete `m = 0`, `N = 4`, `k_F = 1` counterexample to the unconditional monotonicity claim
`F_{m+1} < F_m` in `main.tex:429` under the paper's stated hypotheses `|h_j| < k_F` and
`|pNew| > k_F`: for `barmu = ![-1, -(9 / 10), 4 / 5, 9 / 10, 1]`, symmetric midpoints
`lam = twoSpinonMidpoints barmu`, holes `h = ![4 / 5, 9 / 10]`, `hNew = -(9 / 10)`, and
`pNew = 21 / 20`, all rapidities satisfy the paper's stated ranges and are injective, yet
`0 < F₀ < F₁`. -/
theorem eq625_counterexample_base :
    let barmu : Fin 5 → ℝ := ![-1, -(9 / 10), 4 / 5, 9 / 10, 1]
    let lam : Fin 4 → ℝ := twoSpinonMidpoints barmu
    let h : Fin 2 → ℝ := ![4 / 5, 9 / 10]
    let hNew : ℝ := -(9 / 10)
    let pNew : ℝ := 21 / 20
    let L : ℝ := 1
    StrictMono barmu ∧
      (∀ j, |h j| < 1) ∧
      |hNew| < 1 ∧
      (1 : ℝ) < |pNew| ∧
      Function.Injective (Fin.snoc h hNew) ∧
      0 < twoSpinonDressedFormFactor barmu lam h Fin.elim0 L ∧
      twoSpinonDressedFormFactor barmu lam h Fin.elim0 L <
        twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) ![pNew] L := by
  intro barmu lam h hNew pNew L
  have hb : StrictMono barmu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [barmu] <;> norm_num at *
  obtain ⟨hh_bd, hh_inj, hsnoc_h_inj⟩ := fin2_snoc_props (4 / 5) (9 / 10) (-(9 / 10))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlam : lam = ![-(19 / 20), -(1 / 20), 17 / 20, 19 / 20] := by
    ext j; fin_cases j <;> simp [lam, twoSpinonMidpoints_apply, barmu] <;> norm_num
  have hlh : ∀ j l, twoSpinonMidpoints barmu j ≠ h l := by
    intro j l; change lam j ≠ h l; rw [hlam]; fin_cases j <;> fin_cases l <;> simp [h] <;> norm_num
  have hratio_gt :
      1 < (((∏ j : Fin 4, (twoSpinonMidpoints barmu j - hNew) ^ 2) *
            (∏ j : Fin 5, (barmu j - pNew) ^ 2)) /
          ((∏ j ∈ Finset.univ.filter (fun j ↦ barmu j ≠ hNew), (barmu j - hNew) ^ 2) *
            ∏ j : Fin 4, (twoSpinonMidpoints barmu j - pNew) ^ 2)) *
        (((∏ j : Fin 2, (h j - hNew) ^ 2) * (∏ j : Fin 0, (Fin.elim0 j - pNew) ^ 2)) /
          ((∏ j : Fin 2, (h j - pNew) ^ 2) * (hNew - pNew) ^ 2)) := by
    change 1 < (((∏ j : Fin 4, (lam j - hNew) ^ 2) * (∏ j : Fin 5, (barmu j - pNew) ^ 2)) /
        ((∏ j ∈ Finset.univ.filter (fun j ↦ barmu j ≠ hNew), (barmu j - hNew) ^ 2) *
          ∏ j : Fin 4, (lam j - pNew) ^ 2)) *
      (((∏ j : Fin 2, (h j - hNew) ^ 2) * (∏ j : Fin 0, (Fin.elim0 j - pNew) ^ 2)) /
        ((∏ j : Fin 2, (h j - pNew) ^ 2) * (hNew - pNew) ^ 2))
    rw [Finset.prod_filter, hlam, Fin.prod_univ_four, Fin.prod_univ_five, Fin.prod_univ_five,
      Fin.prod_univ_four, Fin.prod_univ_two, Fin.prod_univ_zero, Fin.prod_univ_two]
    simp only [barmu, h, hNew, pNew, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    norm_num
  obtain ⟨hF0_pos, hF0_lt⟩ := m0_twoSpinon_lt_of_ratio barmu h hNew pNew hb hh_inj hlh hratio_gt
  refine ⟨hb, hh_bd, ?_, ?_, hsnoc_h_inj, hF0_pos, hF0_lt⟩
  · dsimp only [hNew]; norm_num
  · dsimp only [pNew]; norm_num

/-- Concrete `m = 1`, `N = 5`, `k_F = 1` counterexample to the monotonicity claim `F_{m+1} < F_m`
in `main.tex:429` even when `|pNew| > 3 * k_F`: for
`barmu = ![-1, -(1 / 2), 0, 1 / 2, 999 / 1000, 1]`, `lam = twoSpinonMidpoints barmu`,
`h = ![-(1 / 2), 0, 1 / 2]`, `p = ![1001 / 1000]`, `hNew = 999 / 1000`, and `pNew = 4`, we have
`|pNew| > 3 * 1`, injectivity of the extended hole and particle tuples, and yet `0 < F₁ < F₂`
because `p 0 < pNew` violates the one-sided ordering condition in
`twoSpinonDressedFormFactor_succ_lt`. -/
theorem eq625_counterexample_step :
    let barmu : Fin 6 → ℝ := ![-1, -(1 / 2), 0, 1 / 2, 999 / 1000, 1]
    let lam : Fin 5 → ℝ := twoSpinonMidpoints barmu
    let h : Fin 3 → ℝ := ![-(1 / 2), 0, 1 / 2]
    let p : Fin 1 → ℝ := ![1001 / 1000]
    let hNew : ℝ := 999 / 1000
    let pNew : ℝ := 4
    let L : ℝ := 1
    StrictMono barmu ∧
      (∀ j, |h j| < 1) ∧
      |hNew| < 1 ∧
      (1 : ℝ) < |p 0| ∧
      (3 : ℝ) * 1 < |pNew| ∧
      Function.Injective (Fin.snoc h hNew) ∧
      Function.Injective (Fin.snoc p pNew) ∧
      0 < twoSpinonDressedFormFactor barmu lam h p L ∧
      twoSpinonDressedFormFactor barmu lam h p L <
        twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) (Fin.snoc p pNew) L := by
  intro barmu lam h p hNew pNew L
  have hb : StrictMono barmu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [barmu] <;> norm_num at *
  have hh_bd : ∀ j, |h j| < 1 := by
    intro j; fin_cases j <;> simp [h] <;> norm_num
  have hh_inj : Function.Injective h := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (dsimp only [h] at hab; norm_num at hab)
  have hp_inj : Function.Injective p := fun a b _ ↦ Subsingleton.elim a b
  have hsnoc_h : (Fin.snoc h hNew : Fin 4 → ℝ) = ![-(1 / 2), 0, 1 / 2, 999 / 1000] := by
    ext i; fin_cases i
    · change (Fin.snoc h hNew : Fin 4 → ℝ) (0 : Fin 3).castSucc = _
      rw [Fin.snoc_castSucc]; norm_num [h]
    · change (Fin.snoc h hNew : Fin 4 → ℝ) (1 : Fin 3).castSucc = _
      rw [Fin.snoc_castSucc]; norm_num [h]
    · change (Fin.snoc h hNew : Fin 4 → ℝ) (2 : Fin 3).castSucc = _
      rw [Fin.snoc_castSucc]; norm_num [h]
    · change (Fin.snoc h hNew : Fin 4 → ℝ) (Fin.last 3) = _
      rw [Fin.snoc_last]; norm_num [hNew]
  have hsnoc_h_inj : Function.Injective (Fin.snoc h hNew) := by
    rw [hsnoc_h]
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num at hab)
  have hsnoc_p : (Fin.snoc p pNew : Fin 2 → ℝ) = ![1001 / 1000, 4] := by
    ext i; fin_cases i
    · change (Fin.snoc p pNew : Fin 2 → ℝ) (0 : Fin 1).castSucc = _
      rw [Fin.snoc_castSucc]; norm_num [p]
    · change (Fin.snoc p pNew : Fin 2 → ℝ) (Fin.last 1) = _
      rw [Fin.snoc_last]; norm_num [pNew]
  have hsnoc_p_inj : Function.Injective (Fin.snoc p pNew) := by
    rw [hsnoc_p]
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num at hab)
  have hlam : lam = ![-(3 / 4), -(1 / 4), 1 / 4, 1499 / 2000, 1999 / 2000] := by
    ext j; fin_cases j <;> simp [lam, twoSpinonMidpoints_apply, barmu] <;> norm_num
  have hlh : ∀ j l, lam j ≠ h l := by
    intro j l; rw [hlam]; fin_cases j <;> fin_cases l <;> simp [h] <;> norm_num
  have hlp : ∀ j l, lam j ≠ p l := by
    intro j l; rw [hlam]; fin_cases j <;> fin_cases l <;> simp [p] <;> norm_num
  have hbp : ∀ j l, barmu j ≠ p l := by
    intro j l; fin_cases j <;> fin_cases l <;> simp [barmu, p] <;> norm_num
  have hhp : ∀ j l, h j ≠ p l := by
    intro j l; fin_cases j <;> fin_cases l <;> simp [h, p] <;> norm_num
  have hF1_pos : 0 < twoSpinonDressedFormFactor barmu lam h p L :=
    twoSpinonDressedFormFactor_pos barmu lam h p zero_lt_one hb.injective
      (twoSpinonMidpoints_strictMono hb).injective hh_inj hp_inj
      (twoSpinonMidpoints_ne_barmu hb) hlh hlp hbp hhp
  have hdot : dotProdDiff barmu hNew =
      ∏ j : Fin 6, if barmu j ≠ hNew then (barmu j - hNew) ^ 2 else 1 := by
    rw [dotProdDiff_apply, Finset.prod_filter]
  have hratio_gt :
      1 < (((∏ j : Fin 5, (lam j - hNew) ^ 2) * (∏ j : Fin 6, (barmu j - pNew) ^ 2)) /
          (dotProdDiff barmu hNew * ∏ j : Fin 5, (lam j - pNew) ^ 2)) *
        (((∏ j : Fin 3, (h j - hNew) ^ 2) * (∏ j : Fin 1, (p j - pNew) ^ 2)) /
          ((∏ j : Fin 3, (h j - pNew) ^ 2) *
            ∏ l : Fin 2, (hNew - (Fin.snoc p pNew : Fin 2 → ℝ) l) ^ 2)) := by
    rw [hdot, hlam, hsnoc_p, Fin.prod_univ_five, Fin.prod_univ_six, Fin.prod_univ_six,
      Fin.prod_univ_five, Fin.prod_univ_three, Fin.prod_univ_one, Fin.prod_univ_three,
      Fin.prod_univ_two]
    dsimp only [barmu, h, p, hNew, pNew]
    norm_num
  have hF1_lt :
      twoSpinonDressedFormFactor barmu lam h p L <
        twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) (Fin.snoc p pNew) L := by
    rw [twoSpinonDressedFormFactor_succ, mul_assoc]
    exact lt_mul_of_one_lt_right hF1_pos hratio_gt
  refine ⟨hb, hh_bd, ?_, ?_, ?_, hsnoc_h_inj, hsnoc_p_inj, hF1_pos, hF1_lt⟩
  · dsimp only [hNew]; norm_num
  · dsimp only [p]; norm_num
  · dsimp only [pNew]; norm_num

/-- Reflection-symmetric $\bar{\mu}$ counterexample (`m = 0`, `N = 5`, `k_F = 1`) to the
unconditional monotonicity claim `F_{m+1} < F_m` in `main.tex:429` (`arXiv:2410.20929v4`):
even when `barmu = ![-1, -(19 / 20), -(9 / 10), 9 / 10, 19 / 20, 1]` is reflection-symmetric
(`barmu j.rev = -barmu j`), `h = ![9 / 10, 19 / 20]` and `hNew = -(19 / 20)` lie strictly inside
`(-1, 1)`, and `|pNew| = 101 / 100 > 1`, we still have `0 < F₀ < F₁`. -/
theorem eq429_symmetric_counterexample :
    let barmu : Fin 6 → ℝ := ![-1, -(19 / 20), -(9 / 10), 9 / 10, 19 / 20, 1]
    let lam : Fin 5 → ℝ := twoSpinonMidpoints barmu
    let h : Fin 2 → ℝ := ![9 / 10, 19 / 20]
    let hNew : ℝ := -(19 / 20)
    let pNew : ℝ := 101 / 100
    let L : ℝ := 1
    StrictMono barmu ∧
      (∀ j : Fin 6, barmu j.rev = -barmu j) ∧
      (∀ j, |h j| < 1) ∧
      |hNew| < 1 ∧
      (1 : ℝ) < |pNew| ∧
      Function.Injective (Fin.snoc h hNew) ∧
      0 < twoSpinonDressedFormFactor barmu lam h Fin.elim0 L ∧
      twoSpinonDressedFormFactor barmu lam h Fin.elim0 L <
        twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) ![pNew] L := by
  intro barmu lam h hNew pNew L
  have hb : StrictMono barmu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [barmu] <;> norm_num at *
  have hsym : ∀ j : Fin 6, barmu j.rev = -barmu j := by
    intro j; fin_cases j <;> simp [Fin.rev, barmu]
  obtain ⟨hh_bd, hh_inj, hsnoc_h_inj⟩ := fin2_snoc_props (9 / 10) (19 / 20) (-(19 / 20))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlam : lam = ![-(39 / 40), -(37 / 40), 0, 37 / 40, 39 / 40] := by
    ext j; fin_cases j <;> simp [lam, twoSpinonMidpoints_apply, barmu] <;> norm_num
  have hlh : ∀ j l, twoSpinonMidpoints barmu j ≠ h l := by
    intro j l; change lam j ≠ h l; rw [hlam]; fin_cases j <;> fin_cases l <;> simp [h] <;> norm_num
  have hratio_gt :
      1 < (((∏ j : Fin 5, (twoSpinonMidpoints barmu j - hNew) ^ 2) *
            (∏ j : Fin 6, (barmu j - pNew) ^ 2)) /
          ((∏ j ∈ Finset.univ.filter (fun j ↦ barmu j ≠ hNew), (barmu j - hNew) ^ 2) *
            ∏ j : Fin 5, (twoSpinonMidpoints barmu j - pNew) ^ 2)) *
        (((∏ j : Fin 2, (h j - hNew) ^ 2) * (∏ j : Fin 0, (Fin.elim0 j - pNew) ^ 2)) /
          ((∏ j : Fin 2, (h j - pNew) ^ 2) * (hNew - pNew) ^ 2)) := by
    change 1 < (((∏ j : Fin 5, (lam j - hNew) ^ 2) * (∏ j : Fin 6, (barmu j - pNew) ^ 2)) /
        ((∏ j ∈ Finset.univ.filter (fun j ↦ barmu j ≠ hNew), (barmu j - hNew) ^ 2) *
          ∏ j : Fin 5, (lam j - pNew) ^ 2)) *
      (((∏ j : Fin 2, (h j - hNew) ^ 2) * (∏ j : Fin 0, (Fin.elim0 j - pNew) ^ 2)) /
        ((∏ j : Fin 2, (h j - pNew) ^ 2) * (hNew - pNew) ^ 2))
    rw [Finset.prod_filter, hlam, Fin.prod_univ_five, Fin.prod_univ_six, Fin.prod_univ_six,
      Fin.prod_univ_five, Fin.prod_univ_two, Fin.prod_univ_zero, Fin.prod_univ_two]
    dsimp only [barmu, h, hNew, pNew]
    norm_num
  obtain ⟨hF0_pos, hF0_lt⟩ := m0_twoSpinon_lt_of_ratio barmu h hNew pNew hb hh_inj hlh hratio_gt
  refine ⟨hb, hsym, hh_bd, ?_, ?_, hsnoc_h_inj, hF0_pos, hF0_lt⟩
  · dsimp only [hNew]; norm_num
  · dsimp only [pNew]; norm_num

/-- Concrete `[0, 5]` counterexample to the missing density scaling `((b - a) / N)^2` in
`main.tex:447` of `arXiv:2410.20929v4` (formerly Eq. (643)): on `[0, 5]`,
`∫_0^5 ∫_0^5 log |x - y| dy dx = 25 * (log 5 - 3 / 2) > 0`, and consequently the unscaled
midpoint sum `∑ j, ∑ k ≠ j, log |λ_j - λ_k|` diverges to `+∞` as `N → ∞` rather than
converging to the finite continuum integral. -/
theorem eq643_continuum_scale_discrepancy :
    let I : ℝ := ∫ x in (0 : ℝ)..5, ∫ y in (0 : ℝ)..5, Real.log |x - y|
    0 < I ∧
      Tendsto (fun N : ℕ ↦
        ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
          Real.log |(((j.1 : ℝ) + 1 / 2) * (5 / (N : ℝ)) -
            ((k.1 : ℝ) + 1 / 2) * (5 / (N : ℝ)))|)
        atTop atTop := by
  intro I
  have hI_eq : I = 25 * (Real.log 5 - 3 / 2) := by
    dsimp only [I]
    rw [coulombLog_doubleIntegral (by norm_num : (0 : ℝ) < 5)]
    norm_num
  have hexp3 : Real.exp 3 < 25 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans
      (by norm_num)
  have hexp_half : Real.exp (3 / 2) < 5 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← Real.exp_nat_mul]
    norm_num
    exact hexp3
  have hlog5 : 3 / 2 < Real.log 5 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    exact hexp_half
  have hI_pos : 0 < I := by
    rw [hI_eq]
    linarith
  refine ⟨hI_pos, ?_⟩
  have hlim := tendsto_coulombLog_offDiag_sum (by norm_num : (0 : ℝ) < 5)
  have hN2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 / 25) atTop atTop := by
    have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact hpow.atTop_div_const (by norm_num : (0 : ℝ) < 25)
  have hprod := hN2.atTop_mul_pos hI_pos hlim
  refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  simp only [zero_add, sub_zero]
  rw [show (5 / (N : ℝ)) ^ 2 = 25 / (N : ℝ) ^ 2 by ring, ← mul_assoc,
    show ((N : ℝ) ^ 2 / 25) * (25 / (N : ℝ) ^ 2) = 1 by field_simp [hN_ne], one_mul]

/-- Concrete `N = 1`, `L = 1`, `(h₁, h₂) = (0, 1)` witness to the missing `(2 * π)^2`
normalization factor in `main.tex:517–545` of `arXiv:2410.20929v4` (formerly Eqs. (712–740))
when substituting `main.tex:466`'s `(2π / L)`-spaced Fermi-sea grid (`zeroTempHoleGrid`) rather
than an unrescaled `1 / L` grid: `0 < gammaRescaledTwoSpinon 1 1 2 1`, and
`twoSpinonRescaledFormFactor` on `zeroTempHoleGrid 1 1` equals
`(2 * π)^2 * gammaRescaledTwoSpinon 1 1 2 1`, differing from `gammaRescaledTwoSpinon 1 1 2 1`. -/
theorem eq712_eq734_two_pi_discrepancy :
    0 < gammaRescaledTwoSpinon 1 1 2 1 ∧
      twoSpinonRescaledFormFactor (zeroTempHoleGrid 1 1)
          (twoSpinonMidpoints (zeroTempHoleGrid 1 1))
          (zeroTempHoleGrid 1 1 0) (zeroTempHoleGrid 1 1 1) =
        (2 * Real.pi) ^ 2 * gammaRescaledTwoSpinon 1 1 2 1 ∧
      twoSpinonRescaledFormFactor (zeroTempHoleGrid 1 1)
          (twoSpinonMidpoints (zeroTempHoleGrid 1 1))
          (zeroTempHoleGrid 1 1 0) (zeroTempHoleGrid 1 1 1) ≠
        gammaRescaledTwoSpinon 1 1 2 1 := by
  have hGneg : Real.Gamma (-(1 / 2 : ℝ)) ≠ 0 := by
    have hrec := Real.Gamma_add_one (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by ring] at hrec
    intro h0
    rw [h0, mul_zero] at hrec
    exact (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne' hrec
  have hG1 : 0 < Real.Gamma (1 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG2 : 0 < Real.Gamma (2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hGhalf : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG3half : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hpos : 0 < gammaRescaledTwoSpinon 1 1 2 1 := by
    rw [gammaRescaledTwoSpinon_apply]
    norm_num
    positivity
  have heq :
      twoSpinonRescaledFormFactor (zeroTempHoleGrid 1 1)
          (twoSpinonMidpoints (zeroTempHoleGrid 1 1))
          (zeroTempHoleGrid 1 1 0) (zeroTempHoleGrid 1 1 1) =
        (2 * Real.pi) ^ 2 * gammaRescaledTwoSpinon 1 1 2 1 := by
    simpa using twoSpinonRescaledFormFactor_fermiSea_eq_gamma (N := 1) (0 : Fin 2) (1 : Fin 2)
      one_ne_zero
  have hne :
      twoSpinonRescaledFormFactor (zeroTempHoleGrid 1 1)
          (twoSpinonMidpoints (zeroTempHoleGrid 1 1))
          (zeroTempHoleGrid 1 1 0) (zeroTempHoleGrid 1 1 1) ≠
        gammaRescaledTwoSpinon 1 1 2 1 := by
    rw [heq]
    have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hpi2 : (1 : ℝ) < (2 * Real.pi) ^ 2 := by nlinarith
    intro h0
    nlinarith
  exact ⟨hpos, heq, hne⟩

/-- Concrete `L = 1`, `beta = 4`, `eta = 0`, `mu = 1` counterexample to the literal `main.tex:858`
identity in Appendix B of `arXiv:2410.20929v4` (formerly Eq. (806) in Appendix A): for
`mu = 1 > 0`, `thermalCountingFn 1 4 0 1` is strictly positive, whereas the literal right-hand side
written in `main.tex:858`, `-(1 / (4 * √π * 4)) * incompleteFermiDiracNegHalf (4 * 0) 1`, is
strictly negative. -/
theorem eq806_counterexample :
    let rhsEq806 : ℝ :=
      -(1 / (4 * Real.sqrt Real.pi * 4)) * incompleteFermiDiracNegHalf (4 * 0) 1
    0 < thermalCountingFn 1 4 0 1 ∧
      rhsEq806 < 0 ∧
      thermalCountingFn 1 4 0 1 ≠ rhsEq806 := by
  intro rhsEq806
  have hF0 : 0 < incompleteFermiDiracNegHalf (4 * 0) 0 :=
    incompleteFermiDiracNegHalf_pos (4 * 0) le_rfl
  have hmono :
      incompleteFermiDiracNegHalf (4 * 0) (4 * 1 ^ 2) ≤
        incompleteFermiDiracNegHalf (4 * 0) 0 := by
    rw [incompleteFermiDiracNegHalf_apply, incompleteFermiDiracNegHalf_apply]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by norm_num)).le)
    refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
    · simpa using integrableOn_energyFermiDirac_Ici 1 (4 * 0) le_rfl
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with E hE
      exact div_nonneg (Real.rpow_nonneg hE _) (by positivity)
    · exact Filter.Eventually.of_forall fun E hE ↦
        le_trans (by norm_num : (0 : ℝ) ≤ 4 * 1 ^ 2) hE
  have hlhs : 0 < thermalCountingFn 1 4 0 1 := by
    rw [thermalCountingFn_eq_incompleteFermiDiracNegHalf_nonneg 1 (by norm_num) 0 zero_le_one]
    have hcoeff : 0 < 1 / (4 * Real.sqrt (Real.pi * 4)) := by positivity [Real.pi_pos]
    exact mul_pos hcoeff (by linarith)
  have hF1 : 0 < incompleteFermiDiracNegHalf (4 * 0) 1 :=
    incompleteFermiDiracNegHalf_pos (4 * 0) zero_le_one
  have hrhs : rhsEq806 < 0 := by
    dsimp only [rhsEq806]
    rw [neg_mul]
    have hcoeff : 0 < 1 / (4 * Real.sqrt Real.pi * 4) := by positivity [Real.pi_pos]
    linarith [mul_pos hcoeff hF1]
  exact ⟨hlhs, hrhs, by linarith⟩

/-- Concrete `x = 0`, `t = 1`, `q = 0`, `L = 1` counterexample to the missing square on
`(μ - λ_ℓ)^2` in the middle integral of `main.tex:763` (`arXiv:2410.20929v4`, Appendix A):
with `f(k) = exp (i * k^2)`, the punctured symmetric integral of `(f(k) - f(0)) / k` vanishes
identically for all `0 < ε ≤ R` by odd parity and the regularized middle expression
`(1 / (2 * π)) * tgXi 0 1 0` equals `0`, whereas the right-hand derivative
`(1 / (2 * π)) * deriv (fun q ↦ tgXi 0 1 q) 0` equals `(i / π) * tgUpsilon 0 1` and has
strictly positive norm `(Real.sqrt Real.pi)⁻¹`. -/
theorem eq763_counterexample :
    (∀ {ε R : ℝ}, 0 < ε → ε ≤ R →
      (∫ k in -R..-ε, (Complex.exp (Complex.I * (k : ℂ) ^ 2) - 1) / (k : ℂ)) +
        (∫ k in ε..R, (Complex.exp (Complex.I * (k : ℂ) ^ 2) - 1) / (k : ℂ)) = 0) ∧
      (1 / (2 * (Real.pi : ℂ))) * tgXi 0 1 0 = 0 ∧
      (1 / (2 * (Real.pi : ℂ))) * deriv (fun q ↦ tgXi 0 1 q) 0 =
        (Complex.I / (Real.pi : ℂ)) * tgUpsilon 0 1 ∧
      ‖(1 / (2 * (Real.pi : ℂ))) * deriv (fun q ↦ tgXi 0 1 q) 0‖ = (Real.sqrt Real.pi)⁻¹ ∧
      0 < (Real.sqrt Real.pi)⁻¹ ∧
      (1 / (2 * (Real.pi : ℂ))) * deriv (fun q ↦ tgXi 0 1 q) 0 ≠
        (1 / (2 * (Real.pi : ℂ))) * tgXi 0 1 0 ∧
      (1 / (2 * (Real.pi : ℂ))) * deriv (fun q ↦ tgXi 0 1 q) 0 ≠ 0 := by
  have hpv : ∀ {ε R : ℝ}, 0 < ε → ε ≤ R →
      (∫ k in -R..-ε, (Complex.exp (Complex.I * (k : ℂ) ^ 2) - 1) / (k : ℂ)) +
        (∫ k in ε..R, (Complex.exp (Complex.I * (k : ℂ) ^ 2) - 1) / (k : ℂ)) = 0 := by
    intro ε R _ _
    let f : ℝ → ℂ := fun k ↦ (Complex.exp (Complex.I * (k : ℂ) ^ 2) - 1) / (k : ℂ)
    have hodd : ∀ k : ℝ, f (-k) = (-1 : ℂ) * f k := fun k ↦ by
      dsimp only [f]
      rw [Complex.ofReal_neg, neg_sq, div_neg, neg_one_mul]
    change (∫ k in -R..-ε, f k) + (∫ k in ε..R, f k) = 0
    rw [← intervalIntegral.integral_comp_neg f (a := ε) (b := R)]
    simp_rw [hodd]
    rw [intervalIntegral.integral_const_mul]
    ring
  have hmid : (1 / (2 * (Real.pi : ℂ))) * tgXi 0 1 0 = 0 := by
    rw [tgXi_zero_zero 1, mul_zero]
  have hderiv :
      (1 / (2 * (Real.pi : ℂ))) * deriv (fun q ↦ tgXi 0 1 q) 0 =
        (Complex.I / (Real.pi : ℂ)) * tgUpsilon 0 1 := by
    rw [deriv_tgXi 0 one_ne_zero 0, tgXi_zero_zero 1, mul_zero, zero_add, Complex.ofReal_one,
      mul_one, ← one_div_mul_one_div]
    ring
  have hnorm :
      ‖(1 / (2 * (Real.pi : ℂ))) * deriv (fun q ↦ tgXi 0 1 q) 0‖ = (Real.sqrt Real.pi)⁻¹ := by
    rw [hderiv, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, norm_tgUpsilon one_ne_zero 0, abs_one, div_one, one_div,
      inv_mul_eq_div, Real.sqrt_div_self]
  have hpos : 0 < (Real.sqrt Real.pi)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hne0 : (1 / (2 * (Real.pi : ℂ))) * deriv (fun q ↦ tgXi 0 1 q) 0 ≠ 0 := by
    intro h0
    have hn0 : ‖(1 / (2 * (Real.pi : ℂ))) * deriv (fun q ↦ tgXi 0 1 q) 0‖ = 0 := by
      rw [h0, norm_zero]
    rw [hnorm] at hn0
    linarith
  have hne :
      (1 / (2 * (Real.pi : ℂ))) * deriv (fun q ↦ tgXi 0 1 q) 0 ≠
        (1 / (2 * (Real.pi : ℂ))) * tgXi 0 1 0 := by
    rw [hmid]
    exact hne0
  exact ⟨hpv, hmid, hderiv, hnorm, hpos, hne, hne0⟩

end Papers.arxiv_2410_20929

end
