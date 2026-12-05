module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Interval
public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.MomentTransference
public import Papers.arxiv_2412_12070.BumpSetup

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier Variance Identity and Diophantine Solution Counting (§4.1–§4.2)

This module provides the Fourier-analytic variance difference identity and the partial-rank /
full-rank Diophantine counting estimates underlying Section 4 of Chow–Yu,
*Simultaneous and multiplicative Diophantine approximation on missing-digit fractals*
(`arXiv:2412.12070`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Fourier variance identity (`\eqref{eq: VTP fourier identity}`)**:
   `measureFourierCoeff_unitCubeLebesgue`,
   `momentVN_sub_lebesgue_eq_tsum`, and `abs_momentVN_sub_lebesgue_le`, showing that
   $V_N(\mu) - V_N(\lambda_k)$ equals the off-diagonal Fourier double sum over
   $\boldsymbol{\xi}, \boldsymbol{\xi}', \boldsymbol{\xi} + \boldsymbol{\xi}' \ne \mathbf{0}$.
2. **Diophantine solution counting (§4.1–§4.2)**: finite solution sets `vtpSolutions`,
   `vtpParallelSolutions`, and `vtpFullRankSolutions`, exact rank decomposition
   `card_vtpSolutions_eq` ($N(\mathbf{x}) = N_1(\mathbf{x}) + N_2(\mathbf{x})$), partial-rank
   divisor bound `card_vtpParallelSolutions_le`, and full-rank determinant divisor bound
   `card_vtpFullRankSolutions_le`.

## Main declarations

- `Papers.arxiv_2412_12070.measureFourierCoeff_unitCubeLebesgue`,
  `Papers.arxiv_2412_12070.momentVN_sub_lebesgue_eq_tsum`,
  `Papers.arxiv_2412_12070.abs_momentVN_sub_lebesgue_le`.
- `Papers.arxiv_2412_12070.vtpSolutions`,
  `Papers.arxiv_2412_12070.vtpParallelSolutions`,
  `Papers.arxiv_2412_12070.vtpFullRankSolutions`,
  `Papers.arxiv_2412_12070.mem_vtpSolutions_iff`,
  `Papers.arxiv_2412_12070.mem_vtpParallelSolutions_iff`,
  `Papers.arxiv_2412_12070.mem_vtpFullRankSolutions_iff`,
  `Papers.arxiv_2412_12070.card_vtpSolutions_eq`,
  `Papers.arxiv_2412_12070.card_vtpParallelSolutions_le`,
  `Papers.arxiv_2412_12070.card_vtpFullRankSolutions_le`,
  `Papers.arxiv_2412_12070.vtp_shell_pair_bound`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 1407–1433
(`\eqref{eq: VTP fourier identity}`) and lines 1526–1606 (§4.1 partial-rank counting $N_1$ and
§4.2 full-rank counting $N_2$).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Fourier variance identity (`\eqref{eq: VTP fourier identity}`) -/

private lemma norm_measureFourierCoeff_neg_aux {k : ℕ} (μ : Measure (Fin k → ℝ))
    (ξ : Fin k → ℤ) :
    ‖measureFourierCoeff μ (-ξ)‖ = ‖measureFourierCoeff μ ξ‖ := by
  have hconj : measureFourierCoeff μ (-ξ) = star (measureFourierCoeff μ ξ) := by
    rw [measureFourierCoeff_def, measureFourierCoeff_def, ← starRingEnd_apply, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    have hdot : dotIntReal (-ξ) x = -dotIntReal ξ x := by simp [dotIntReal_def]
    rw [hdot, neg_neg, starRingEnd_apply, stdAddChar_def, stdAddChar_def,
      CircleMethod.star_stdExp, neg_neg]
  rw [hconj, norm_star]

private lemma integral_Icc_stdAddChar_int (m : ℤ) :
    ∫ t in Set.Icc (0 : ℝ) 1, stdAddChar (-(m : ℝ) * t) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp [Measure.real]
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    let c : ℂ := -(2 * Real.pi * Complex.I * (m : ℂ))
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      refine neg_ne_zero.mpr (mul_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm))
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    let F : ℝ → ℂ := fun t ↦ Complex.exp (c * (t : ℂ)) / c
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (stdAddChar (-(m : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
      have h3 : HasDerivAt F ((Complex.exp (c * (t : ℂ)) * c) / c) t := h2.div_const c
      rw [mul_div_cancel_right₀ _ hc_ne] at h3
      convert h3 using 1
      rw [stdAddChar_eq_exp]
      congr 1; dsimp only [c]; push_cast; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ stdAddChar (-(m : ℝ) * t)) volume 0 1 := by
      have hcont : Continuous (fun t : ℝ ↦ stdAddChar (-(m : ℝ) * t)) := by fun_prop
      exact hcont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp c = 1 := by
      have heq : c = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    simp [F, hexp1]

/-- Fourier coefficients of unit-cube Lebesgue measure:
$\widehat{\lambda_k}(\boldsymbol{\xi}) = \mathbf{1}_{\boldsymbol{\xi} = \mathbf{0}}$. -/
theorem measureFourierCoeff_unitCubeLebesgue {k : ℕ} (ξ : Fin k → ℤ) :
    measureFourierCoeff (unitCubeLebesgue k) ξ = if ξ = 0 then 1 else 0 := by
  rw [measureFourierCoeff_eq_integral (unitCubeLebesgue_compl_Icc k), unitCubeLebesgue_def]
  have hprod_char : (fun x : Fin k → ℝ ↦ stdAddChar (-dotIntReal ξ x)) =
      fun x ↦ ∏ j : Fin k, stdAddChar (-(ξ j : ℝ) * x j) := by
    ext x
    induction k with
    | zero => simp [dotIntReal_def]
    | succ k ih =>
      rw [Fin.prod_univ_succ, ← ih (fun i ↦ ξ i.succ) (fun i ↦ x i.succ), ← stdAddChar_add]
      congr 1
      simp only [dotIntReal_def, Fin.sum_univ_succ]
      ring
  have hcube : Set.Icc (0 : Fin k → ℝ) 1 = Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h j ↦ ⟨h.1 j, h.2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  have hvol : (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)) :=
    rfl
  rw [hprod_char, hcube, hvol, Measure.restrict_pi_pi]
  have hprod := MeasureTheory.integral_fin_nat_prod_eq_prod
    (μ := fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
    (fun j t ↦ stdAddChar (-(ξ j : ℝ) * t))
  rw [hprod]
  simp_rw [integral_Icc_stdAddChar_int]
  split_ifs with hξ
  · subst hξ; simp
  · have hex : ∃ j : Fin k, ξ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hξ (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

private lemma summable_norm_finset_sum_periodizedCoeff {k : ℕ} {w : ℝ → ℝ}
    (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n)
    (y : Fin k → ℝ) {ι : Type*} (s : Finset ι) (d : ι → Fin k → ℝ)
    (hd : ∀ i ∈ s, ∀ j : Fin k, 0 < d i j) :
    Summable (fun ξ : Fin k → ℤ ↦ ‖∑ i ∈ s, periodizedCoeff w y n (d i) ξ‖) := by
  have hsum_s : Summable (fun ξ : Fin k → ℤ ↦ ∑ i ∈ s, ‖periodizedCoeff w y n (d i) ξ‖) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [summable_zero]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (summable_norm_periodizedCoeff hw_smooth hw_supp hn
        (hd a (Finset.mem_insert_self a s)) y).add
        (ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _) hsum_s

private lemma finset_sum_periodizedRectBump_sub_lebesgue_eq_tsum {k : ℕ} {w : ℝ → ℝ}
    (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n)
    (y : Fin k → ℝ) {ι : Type*} (s : Finset ι) (d : ι → Fin k → ℝ)
    (hd : ∀ i ∈ s, ∀ j : Fin k, 0 < d i j) (x : Fin k → ℝ) :
    let g : (Fin k → ℝ) → ℝ := fun z ↦ ∑ i ∈ s, periodizedRectBump w y n (d i) z
    let gHat : (Fin k → ℤ) → ℂ := fun ξ ↦ ∑ i ∈ s, periodizedCoeff w y n (d i) ξ
    ((g x - lebesgueCubeIntegral g : ℝ) : ℂ) =
      ∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, gHat ξ.1 * stdAddChar (dotIntReal ξ.1 x) := by
  intro g gHat
  have hsum_i : ∀ i ∈ s, Summable (fun ξ : Fin k → ℤ ↦
      periodizedCoeff w y n (d i) ξ * stdAddChar (dotIntReal ξ x)) := fun i hi ↦ by
    refine Summable.of_norm_bounded (summable_norm_periodizedCoeff hw_smooth hw_supp hn
      (hd i hi) y) fun ξ ↦ ?_
    rw [norm_mul, norm_stdAddChar, mul_one]
  have hpois_g : ((g x : ℝ) : ℂ) =
      ∑' ξ : Fin k → ℤ, gHat ξ * stdAddChar (dotIntReal ξ x) := by
    dsimp only [g, gHat]
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Summable.tsum_finsetSum hsum_i]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact periodizedRectBump_eq_tsum_fourier hw_smooth hw_supp hn (hd i hi) y x
  have hzero_g : gHat 0 = ((lebesgueCubeIntegral g : ℝ) : ℂ) := by
    dsimp only [g, gHat]
    rw [lebesgueCubeIntegral_def, ← unitCubeLebesgue_def]
    have hint : ∀ i ∈ s,
        Integrable (periodizedRectBump w y n (d i)) (unitCubeLebesgue k) := fun i hi ↦
      (memLp_periodizedRectBump hw_smooth.continuous hw_supp hn (hd i hi) y
        (unitCubeLebesgue k)).integrable one_le_two
    rw [integral_finsetSum s hint]
    push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [unitCubeLebesgue_def, periodizedCoeff_zero,
      lebesgueCubeIntegral_periodizedRectBump hw_smooth.continuous hw_supp hn (hd i hi) y]
  have hsum_all : Summable (fun ξ : Fin k → ℤ ↦ gHat ξ * stdAddChar (dotIntReal ξ x)) := by
    refine Summable.of_norm_bounded
      (summable_norm_finset_sum_periodizedCoeff hw_smooth hw_supp hn y s d hd) fun ξ ↦ ?_
    rw [norm_mul, norm_stdAddChar, mul_one]
  have hsplit := hsum_all.tsum_eq_add_tsum_ite (0 : Fin k → ℤ)
  simp only [dotIntReal_zero_left, stdAddChar_zero, mul_one] at hsplit
  push_cast
  rw [hpois_g, hsplit, hzero_g, add_sub_cancel_left]
  refine tsum_eq_tsum_of_ne_zero_bij (fun ξ ↦ ξ.1.1)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) ?_ (fun ξ ↦ by simp [ξ.1.2])
  intro ξ hξ
  simp only [Function.mem_support, ne_eq, ite_eq_left_iff, Classical.not_imp] at hξ
  exact ⟨⟨⟨ξ, hξ.1⟩, hξ.2⟩, rfl⟩

private lemma momentVN_eq_tsum_of_periodized {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (y : Fin k → ℝ) {ι : Type*} (I : ℕ → Finset ι)
    (d : ℕ → ι → Fin k → ℝ) (N : ℕ)
    (hd : ∀ n ∈ Finset.Icc 1 N, ∀ i ∈ I n, ∀ j : Fin k, 0 < d n i j)
    (g : ℕ → (Fin k → ℝ) → ℝ)
    (hg : ∀ n ∈ Finset.Icc 1 N, ∀ x : Fin k → ℝ,
      g n x = ∑ i ∈ I n, periodizedRectBump w y n (d n i) x)
    (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν] :
    ((momentVN ν g N : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ n' ∈ Finset.Icc 1 N,
        ∑' p : {ξ : Fin k → ℤ // ξ ≠ 0} × {ξ' : Fin k → ℤ // ξ' ≠ 0},
          (∑ i ∈ I n, periodizedCoeff w y n (d n i) p.1.1) *
            (∑ i' ∈ I n', periodizedCoeff w y n' (d n' i') p.2.1) *
            measureFourierCoeff ν (-(p.1.1 + p.2.1)) := by
  let ν₀ : Measure (Fin k → ℝ) := ν.restrict (Set.Icc (0 : Fin k → ℝ) 1)
  have hν₀_fin : IsFiniteMeasure ν₀ := inferInstance
  let gHat : ℕ → (Fin k → ℤ) → ℂ := fun n ξ ↦ ∑ i ∈ I n, periodizedCoeff w y n (d n i) ξ
  have hmemLp_sub : ∀ n ∈ Finset.Icc 1 N,
      MemLp (fun x ↦ g n x - lebesgueCubeIntegral (g n)) 2 ν₀ := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hgn : MemLp (g n) 2 ν₀ := by
      have heq : g n = fun x ↦ ∑ i ∈ I n, periodizedRectBump w y n (d n i) x :=
        funext (hg n hn)
      rw [heq]
      exact memLp_finsetSum (I n) fun i hi ↦
        memLp_periodizedRectBump hw_smooth.continuous hw_supp hn1 (hd n hn i hi) y ν₀
    exact hgn.sub (memLp_const _)
  have hint_prod : ∀ n ∈ Finset.Icc 1 N, ∀ n' ∈ Finset.Icc 1 N,
      Integrable (fun x : Fin k → ℝ ↦
        ((g n x - lebesgueCubeIntegral (g n) : ℝ) : ℂ) *
          ((g n' x - lebesgueCubeIntegral (g n') : ℝ) : ℂ)) ν₀ := fun n hn n' hn' ↦ by
    have hreal : Integrable (fun x ↦
        (g n x - lebesgueCubeIntegral (g n)) * (g n' x - lebesgueCubeIntegral (g n'))) ν₀ :=
      (hmemLp_sub n hn).integrable_mul (hmemLp_sub n' hn')
    simpa [Complex.ofReal_mul] using Complex.ofRealCLM.integrable_comp hreal
  rw [momentVN_def, cubeIntegral_def]
  have hcast_lhs : ((∫ x, (∑ n ∈ Finset.Icc 1 N, (g n x - lebesgueCubeIntegral (g n))) ^ 2
      ∂ν₀ : ℝ) : ℂ) =
      ∫ x, (((∑ n ∈ Finset.Icc 1 N, (g n x - lebesgueCubeIntegral (g n))) ^ 2 : ℝ) : ℂ) ∂ν₀ :=
    integral_ofReal.symm
  change ((∫ x, (∑ n ∈ Finset.Icc 1 N, (g n x - lebesgueCubeIntegral (g n))) ^ 2 ∂ν₀ : ℝ) : ℂ) = _
  rw [hcast_lhs]
  have hsq : (fun x : Fin k → ℝ ↦
      (((∑ n ∈ Finset.Icc 1 N, (g n x - lebesgueCubeIntegral (g n))) ^ 2 : ℝ) : ℂ)) =
      fun x ↦ ∑ n ∈ Finset.Icc 1 N, ∑ n' ∈ Finset.Icc 1 N,
        ((g n x - lebesgueCubeIntegral (g n) : ℝ) : ℂ) *
          ((g n' x - lebesgueCubeIntegral (g n') : ℝ) : ℂ) := by
    ext x
    push_cast
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
  rw [hsq, integral_finsetSum _ fun n hn ↦ integrable_finsetSum _ fun n' hn' ↦
    hint_prod n hn n' hn']
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ fun n' hn' ↦ hint_prod n hn n' hn']
  refine Finset.sum_congr rfl fun n' hn' ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn'1 : 1 ≤ n' := (Finset.mem_Icc.mp hn').1
  have hsn : Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦ ‖gHat n ξ.1‖) :=
    (summable_norm_finset_sum_periodizedCoeff hw_smooth hw_supp hn1 y (I n) (d n)
      (hd n hn)).subtype _
  have hsn' : Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦ ‖gHat n' ξ.1‖) :=
    (summable_norm_finset_sum_periodizedCoeff hw_smooth hw_supp hn'1 y (I n') (d n')
      (hd n' hn')).subtype _
  let F : ({ξ : Fin k → ℤ // ξ ≠ 0} × {ξ' : Fin k → ℤ // ξ' ≠ 0}) → (Fin k → ℝ) → ℂ :=
    fun p x ↦ (gHat n p.1.1 * gHat n' p.2.1) * stdAddChar (dotIntReal (p.1.1 + p.2.1) x)
  have hprod_eq : (fun x : Fin k → ℝ ↦
      ((g n x - lebesgueCubeIntegral (g n) : ℝ) : ℂ) *
        ((g n' x - lebesgueCubeIntegral (g n') : ℝ) : ℂ)) =
      fun x ↦ ∑' p, F p x := by
    ext x
    have hgn_eq : g n = fun z ↦ ∑ i ∈ I n, periodizedRectBump w y n (d n i) z := funext (hg n hn)
    have hgn'_eq : g n' = fun z ↦ ∑ i ∈ I n', periodizedRectBump w y n' (d n' i) z :=
      funext (hg n' hn')
    have h1 := finset_sum_periodizedRectBump_sub_lebesgue_eq_tsum hw_smooth hw_supp hn1 y
      (I n) (d n) (hd n hn) x
    have h2 := finset_sum_periodizedRectBump_sub_lebesgue_eq_tsum hw_smooth hw_supp hn'1 y
      (I n') (d n') (hd n' hn') x
    rw [hgn_eq, hgn'_eq, h1, h2]
    have hs1 : Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦
        ‖gHat n ξ.1 * stdAddChar (dotIntReal ξ.1 x)‖) := by
      simpa only [norm_mul, norm_stdAddChar, mul_one] using hsn
    have hs2 : Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦
        ‖gHat n' ξ.1 * stdAddChar (dotIntReal ξ.1 x)‖) := by
      simpa only [norm_mul, norm_stdAddChar, mul_one] using hsn'
    rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
    refine tsum_congr fun p ↦ ?_
    dsimp only [F]
    rw [dotIntReal_add_left, stdAddChar_add]
    ring
  have hF_int : ∀ p, Integrable (F p) ν₀ := fun p ↦ by
    have hcont : Continuous (F p) := by
      dsimp only [F]; simp_rw [dotIntReal_def]; fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ‖gHat n p.1.1 * gHat n' p.2.1‖ (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]; rw [norm_mul, norm_stdAddChar, mul_one]
  have hF_sum : Summable (fun p ↦ ∫ x, ‖F p x‖ ∂ν₀) := by
    have heq : (fun p : {ξ : Fin k → ℤ // ξ ≠ 0} × {ξ' : Fin k → ℤ // ξ' ≠ 0} ↦
        ∫ x, ‖F p x‖ ∂ν₀) =
        fun p ↦ (‖gHat n p.1.1‖ * ‖gHat n' p.2.1‖) * (ν₀ Set.univ).toReal := by
      ext p
      simp only [F, norm_mul, norm_stdAddChar, mul_one, integral_const, Measure.real,
        smul_eq_mul]
      ring
    rw [heq]
    exact (hsn.mul_of_nonneg hsn' (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right _
  rw [hprod_eq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun p ↦ ?_
  dsimp only [F]
  rw [integral_const_mul]
  congr 1
  rw [measureFourierCoeff_def]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  have hdot : dotIntReal (-(p.1.1 + p.2.1)) x = -dotIntReal (p.1.1 + p.2.1) x := by
    simp only [dotIntReal_def, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  rw [hdot, neg_neg]

/-- **Fourier variance identity (`\eqref{eq: VTP fourier identity}`)**: for any finite linear
combination of periodized rectangular bumps and any Borel probability measure $\mu$ supported on
$[0, 1]^k$, $V_N(\mu) - V_N(\lambda_k) = \sum_{n, n' = 1}^N
\sum_{\boldsymbol{\xi}, \boldsymbol{\xi}', \boldsymbol{\xi} + \boldsymbol{\xi}' \ne \mathbf{0}}
\hat{g}_n(\boldsymbol{\xi}) \hat{g}_{n'}(\boldsymbol{\xi}')
\hat{\mu}(-(\boldsymbol{\xi} + \boldsymbol{\xi}'))$. -/
theorem momentVN_sub_lebesgue_eq_tsum {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (y : Fin k → ℝ) {ι : Type*} (I : ℕ → Finset ι)
    (d : ℕ → ι → Fin k → ℝ) (N : ℕ)
    (hd : ∀ n ∈ Finset.Icc 1 N, ∀ i ∈ I n, ∀ j : Fin k, 0 < d n i j)
    (g : ℕ → (Fin k → ℝ) → ℝ)
    (hg : ∀ n ∈ Finset.Icc 1 N, ∀ x : Fin k → ℝ,
      g n x = ∑ i ∈ I n, periodizedRectBump w y n (d n i) x)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) :
    ((momentVN μ g N - momentVN (unitCubeLebesgue k) g N : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ n' ∈ Finset.Icc 1 N,
        ∑' p : {p : (Fin k → ℤ) × (Fin k → ℤ) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0},
          (∑ i ∈ I n, periodizedCoeff w y n (d n i) p.1.1) *
            (∑ i' ∈ I n', periodizedCoeff w y n' (d n' i') p.1.2) *
            measureFourierCoeff μ (-(p.1.1 + p.1.2)) := by
  push_cast
  rw [momentVN_eq_tsum_of_periodized hw_smooth hw_supp y I d N hd g hg μ,
    momentVN_eq_tsum_of_periodized hw_smooth hw_supp y I d N hd g hg (unitCubeLebesgue k),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n' hn' ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn'1 : 1 ≤ n' := (Finset.mem_Icc.mp hn').1
  let gHat : ℕ → (Fin k → ℤ) → ℂ := fun m ξ ↦ ∑ i ∈ I m, periodizedCoeff w y m (d m i) ξ
  have hsn : Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦ ‖gHat n ξ.1‖) :=
    (summable_norm_finset_sum_periodizedCoeff hw_smooth hw_supp hn1 y (I n) (d n)
      (hd n hn)).subtype _
  have hsn' : Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦ ‖gHat n' ξ.1‖) :=
    (summable_norm_finset_sum_periodizedCoeff hw_smooth hw_supp hn'1 y (I n') (d n')
      (hd n' hn')).subtype _
  have hprod_sum : Summable (fun p : {ξ : Fin k → ℤ // ξ ≠ 0} × {ξ' : Fin k → ℤ // ξ' ≠ 0} ↦
      ‖gHat n p.1.1‖ * ‖gHat n' p.2.1‖) :=
    hsn.mul_of_nonneg hsn' (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hsum_ν : ∀ (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν],
      Summable (fun p : {ξ : Fin k → ℤ // ξ ≠ 0} × {ξ' : Fin k → ℤ // ξ' ≠ 0} ↦
        gHat n p.1.1 * gHat n' p.2.1 * measureFourierCoeff ν (-(p.1.1 + p.2.1))) := by
    intro ν _
    refine Summable.of_norm_bounded hprod_sum fun p ↦ ?_
    rw [norm_mul, norm_mul]
    calc ‖gHat n p.1.1‖ * ‖gHat n' p.2.1‖ * ‖measureFourierCoeff ν (-(p.1.1 + p.2.1))‖
        ≤ ‖gHat n p.1.1‖ * ‖gHat n' p.2.1‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_measureFourierCoeff_le_one ν _) (by positivity)
      _ = ‖gHat n p.1.1‖ * ‖gHat n' p.2.1‖ := mul_one _
  rw [← (hsum_ν μ).tsum_sub (hsum_ν (unitCubeLebesgue k))]
  have hμ_cube : (μ (Set.Icc (0 : Fin k → ℝ) 1)).toReal = 1 := by
    have hprob : μ (Set.Icc (0 : Fin k → ℝ) 1) = 1 :=
      (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hμ_supp
    simp [hprob]
  have hdiff : ∀ p : {ξ : Fin k → ℤ // ξ ≠ 0} × {ξ' : Fin k → ℤ // ξ' ≠ 0},
      gHat n p.1.1 * gHat n' p.2.1 * measureFourierCoeff μ (-(p.1.1 + p.2.1)) -
        gHat n p.1.1 * gHat n' p.2.1 *
          measureFourierCoeff (unitCubeLebesgue k) (-(p.1.1 + p.2.1)) =
      if p.1.1 + p.2.1 = 0 then 0
      else gHat n p.1.1 * gHat n' p.2.1 * measureFourierCoeff μ (-(p.1.1 + p.2.1)) := fun p ↦ by
    rw [measureFourierCoeff_unitCubeLebesgue]
    by_cases hsum0 : p.1.1 + p.2.1 = 0
    · have hneg0 : -(p.1.1 + p.2.1) = 0 := by rw [hsum0, neg_zero]
      rw [hneg0, hsum0, measureFourierCoeff_zero, hμ_cube]
      simp
    · have hneg_ne : -(p.1.1 + p.2.1) ≠ 0 := by rwa [neg_ne_zero]
      simp only [hsum0, ↓reduceIte, hneg_ne, mul_zero, sub_zero]
  simp_rw [hdiff]
  let P := {p : (Fin k → ℤ) × (Fin k → ℤ) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0}
  let Q := {ξ : Fin k → ℤ // ξ ≠ 0} × {ξ' : Fin k → ℤ // ξ' ≠ 0}
  let fP : P → ℂ := fun p ↦ gHat n p.1.1 * gHat n' p.1.2 * measureFourierCoeff μ (-(p.1.1 + p.1.2))
  let fQ : Q → ℂ := fun q ↦
    if q.1.1 + q.2.1 = 0 then 0
    else gHat n q.1.1 * gHat n' q.2.1 * measureFourierCoeff μ (-(q.1.1 + q.2.1))
  let emb : P → Q := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩)
  change (∑' q : Q, fQ q) = ∑' p : P, fP p
  refine tsum_eq_tsum_of_ne_zero_bij (fun p : Function.support fP ↦ emb p.1) ?_ ?_ ?_
  · intro a b h
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · exact congrArg (fun q : Q ↦ q.1.1) h
    · exact congrArg (fun q : Q ↦ q.2.1) h
  · intro q hq
    simp only [Function.mem_support, ne_eq, fQ, ite_eq_left_iff, Classical.not_imp] at hq
    refine ⟨⟨⟨(q.1.1, q.2.1), q.1.2, q.2.2, hq.1⟩, hq.2⟩, rfl⟩
  · intro p
    dsimp only [fQ, fP, emb]
    simp [p.1.2.2.2]

/-- Triangle-inequality upper bound from the Fourier variance identity:
$|V_N(\mu) - V_N(\lambda_k)| \le \sum_{n, n' = 1}^N
\sum_{\boldsymbol{\xi}, \boldsymbol{\xi}', \boldsymbol{\xi} + \boldsymbol{\xi}' \ne \mathbf{0}}
|\hat{g}_n(\boldsymbol{\xi})|\, |\hat{g}_{n'}(\boldsymbol{\xi}')|\,
|\hat{\mu}(\boldsymbol{\xi} + \boldsymbol{\xi}')|$. -/
theorem abs_momentVN_sub_lebesgue_le {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (y : Fin k → ℝ) {ι : Type*} (I : ℕ → Finset ι)
    (d : ℕ → ι → Fin k → ℝ) (N : ℕ)
    (hd : ∀ n ∈ Finset.Icc 1 N, ∀ i ∈ I n, ∀ j : Fin k, 0 < d n i j)
    (g : ℕ → (Fin k → ℝ) → ℝ)
    (hg : ∀ n ∈ Finset.Icc 1 N, ∀ x : Fin k → ℝ,
      g n x = ∑ i ∈ I n, periodizedRectBump w y n (d n i) x)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) :
    |momentVN μ g N - momentVN (unitCubeLebesgue k) g N| ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ n' ∈ Finset.Icc 1 N,
        ∑' p : {p : (Fin k → ℤ) × (Fin k → ℤ) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0},
          ‖∑ i ∈ I n, periodizedCoeff w y n (d n i) p.1.1‖ *
            ‖∑ i' ∈ I n', periodizedCoeff w y n' (d n' i') p.1.2‖ *
            ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖ := by
  have hnorm_eq : |momentVN μ g N - momentVN (unitCubeLebesgue k) g N| =
      ‖((momentVN μ g N - momentVN (unitCubeLebesgue k) g N : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, momentVN_sub_lebesgue_eq_tsum hw_smooth hw_supp y I d N hd g hg μ hμ_supp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n' hn' ↦ ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn'1 : 1 ≤ n' := (Finset.mem_Icc.mp hn').1
  let gHat : ℕ → (Fin k → ℤ) → ℂ := fun m ξ ↦ ∑ i ∈ I m, periodizedCoeff w y m (d m i) ξ
  have hsn : Summable (fun ξ : Fin k → ℤ ↦ ‖gHat n ξ‖) :=
    summable_norm_finset_sum_periodizedCoeff hw_smooth hw_supp hn1 y (I n) (d n) (hd n hn)
  have hsn' : Summable (fun ξ : Fin k → ℤ ↦ ‖gHat n' ξ‖) :=
    summable_norm_finset_sum_periodizedCoeff hw_smooth hw_supp hn'1 y (I n') (d n') (hd n' hn')
  have hprod : Summable (fun p : (Fin k → ℤ) × (Fin k → ℤ) ↦ ‖gHat n p.1‖ * ‖gHat n' p.2‖) :=
    hsn.mul_of_nonneg hsn' (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hnorm_sum : Summable (fun p : {p : (Fin k → ℤ) × (Fin k → ℤ) //
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0} ↦
      ‖gHat n p.1.1 * gHat n' p.1.2 * measureFourierCoeff μ (-(p.1.1 + p.1.2))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (hprod.subtype _)
    rw [norm_mul, norm_mul]
    calc ‖gHat n p.1.1‖ * ‖gHat n' p.1.2‖ * ‖measureFourierCoeff μ (-(p.1.1 + p.1.2))‖
        ≤ ‖gHat n p.1.1‖ * ‖gHat n' p.1.2‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_measureFourierCoeff_le_one μ _) (by positivity)
      _ = ‖gHat n p.1.1‖ * ‖gHat n' p.1.2‖ := mul_one _
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans_eq ?_
  refine tsum_congr fun p ↦ ?_
  rw [norm_mul, norm_mul, norm_measureFourierCoeff_neg_aux]

/-! ### Diophantine solution counting ($N_1$ partial-rank and $N_2$ full-rank) -/

private noncomputable def coordBox {k : ℕ} (m : ℕ) (B : Fin k → ℝ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun j ↦
    Finset.Icc (-⌊max 0 (B j / (2 ^ (m - 1) : ℝ))⌋) ⌊max 0 (B j / (2 ^ (m - 1) : ℝ))⌋

private lemma mem_coordBox_of_mul_le {k : ℕ} {m n : ℕ} {B : Fin k → ℝ} {t : Fin k → ℤ}
    (hn : n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m))
    (ht : ∀ j : Fin k, |(t j * (n : ℤ) : ℝ)| ≤ B j) :
    t ∈ coordBox m B := by
  rw [coordBox, Fintype.mem_piFinset]
  intro j
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have hn_ge : (2 : ℝ) ^ (m - 1) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have habs : |(t j : ℝ)| ≤ max 0 (B j / (2 : ℝ) ^ (m - 1)) := by
    refine le_trans ?_ (le_max_right 0 _)
    rw [le_div_iff₀ h2_pos]
    have hj := ht j
    rw [abs_mul, Int.cast_natCast] at hj
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [hn_abs] at hj
    exact (mul_le_mul_of_nonneg_left hn_ge (abs_nonneg _)).trans hj
  rw [Finset.mem_Icc]
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hneg_le : -(t j : ℝ) ≤ max 0 (B j / (2 : ℝ) ^ (m - 1)) := by linarith
  have hneg : -(t j : ℤ) ≤ ⌊max 0 (B j / (2 : ℝ) ^ (m - 1))⌋ :=
    Int.le_floor.mpr (by exact_mod_cast hneg_le)
  exact ⟨by omega, Int.le_floor.mpr hhi⟩

private lemma card_coordBox_eq {k : ℕ} (m : ℕ) {B : Fin k → ℝ} (hB : ∀ j, 0 ≤ B j) :
    (coordBox m B).card = ∏ j : Fin k, (2 * ⌊B j / (2 : ℝ) ^ (m - 1)⌋₊ + 1) := by
  rw [coordBox, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hnn : 0 ≤ B j / (2 : ℝ) ^ (m - 1) := div_nonneg (hB j) (by positivity)
  rw [max_eq_right hnn, Int.card_Icc]
  have hnat : (⌊B j / (2 : ℝ) ^ (m - 1)⌋₊ : ℤ) = ⌊B j / (2 : ℝ) ^ (m - 1)⌋ :=
    Int.natCast_floor_eq_floor hnn
  omega

/-- Finite set of Diophantine solutions $(\mathbf{t}, \mathbf{t}', n, n')$ to
$n \mathbf{t} + n' \mathbf{t}' = \mathbf{x}$ with $n \in D_m$, $n' \in D_{m'}$,
$\mathbf{t}, \mathbf{t}' \ne \mathbf{0}$, and coordinate bounds
$|t_j n| \le B_j$, $|t'_j n'| \le B'_j$. -/
noncomputable def vtpSolutions {k : ℕ} (m m' : ℕ) (B B' : Fin k → ℝ) (x : Fin k → ℤ) :
    Finset ((Fin k → ℤ) × (Fin k → ℤ) × ℕ × ℕ) := by
  classical
  exact (coordBox m B ×ˢ
    (coordBox m' B' ×ˢ (Finset.Ico (2 ^ (m - 1)) (2 ^ m) ×ˢ
      Finset.Ico (2 ^ (m' - 1)) (2 ^ m')))).filter fun p ↦
    p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧
      (∀ j : Fin k, |(p.1 j * (p.2.2.1 : ℤ) : ℝ)| ≤ B j ∧
        |(p.2.1 j * (p.2.2.2 : ℤ) : ℝ)| ≤ B' j) ∧
      (∀ j : Fin k, p.1 j * (p.2.2.1 : ℤ) + p.2.1 j * (p.2.2.2 : ℤ) = x j)

/-- Membership characterization for `vtpSolutions`. -/
theorem mem_vtpSolutions_iff {k : ℕ} {m m' : ℕ} {B B' : Fin k → ℝ} {x : Fin k → ℤ}
    {p : (Fin k → ℤ) × (Fin k → ℤ) × ℕ × ℕ} :
    p ∈ vtpSolutions m m' B B' x ↔
      p.2.2.1 ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m) ∧
      p.2.2.2 ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m') ∧
      p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧
      (∀ j : Fin k, |(p.1 j * (p.2.2.1 : ℤ) : ℝ)| ≤ B j ∧
        |(p.2.1 j * (p.2.2.2 : ℤ) : ℝ)| ≤ B' j) ∧
      (∀ j : Fin k, p.1 j * (p.2.2.1 : ℤ) + p.2.1 j * (p.2.2.2 : ℤ) = x j) := by
  classical
  simp only [vtpSolutions, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨_, _, hn, hn'⟩, ht, ht', hbd, heq⟩
    exact ⟨hn, hn', ht, ht', hbd, heq⟩
  · rintro ⟨hn, hn', ht, ht', hbd, heq⟩
    exact ⟨⟨mem_coordBox_of_mul_le hn fun j ↦ (hbd j).1,
      mem_coordBox_of_mul_le hn' fun j ↦ (hbd j).2, hn, hn'⟩, ht, ht', hbd, heq⟩

/-- Partial-rank (parallel $\mathbf{t}, \mathbf{t}'$) subset of `vtpSolutions` counted by
$N_1(\mathbf{x})$. -/
noncomputable def vtpParallelSolutions {k : ℕ} (m m' : ℕ) (B B' : Fin k → ℝ) (x : Fin k → ℤ) :
    Finset ((Fin k → ℤ) × (Fin k → ℤ) × ℕ × ℕ) := by
  classical
  exact (vtpSolutions m m' B B' x).filter fun p ↦
    ∀ j₁ j₂ : Fin k, p.1 j₁ * p.2.1 j₂ = p.1 j₂ * p.2.1 j₁

/-- Membership characterization for `vtpParallelSolutions`. -/
theorem mem_vtpParallelSolutions_iff {k : ℕ} {m m' : ℕ} {B B' : Fin k → ℝ} {x : Fin k → ℤ}
    {p : (Fin k → ℤ) × (Fin k → ℤ) × ℕ × ℕ} :
    p ∈ vtpParallelSolutions m m' B B' x ↔
      p ∈ vtpSolutions m m' B B' x ∧
        ∀ j₁ j₂ : Fin k, p.1 j₁ * p.2.1 j₂ = p.1 j₂ * p.2.1 j₁ := by
  classical
  simp [vtpParallelSolutions]

/-- Full-rank (linearly independent $\mathbf{t}, \mathbf{t}'$) subset of `vtpSolutions` counted
by $N_2(\mathbf{x})$. -/
noncomputable def vtpFullRankSolutions {k : ℕ} (m m' : ℕ) (B B' : Fin k → ℝ) (x : Fin k → ℤ) :
    Finset ((Fin k → ℤ) × (Fin k → ℤ) × ℕ × ℕ) := by
  classical
  exact (vtpSolutions m m' B B' x).filter fun p ↦
    ∃ j₁ j₂ : Fin k, p.1 j₁ * p.2.1 j₂ ≠ p.1 j₂ * p.2.1 j₁

/-- Membership characterization for `vtpFullRankSolutions`. -/
theorem mem_vtpFullRankSolutions_iff {k : ℕ} {m m' : ℕ} {B B' : Fin k → ℝ} {x : Fin k → ℤ}
    {p : (Fin k → ℤ) × (Fin k → ℤ) × ℕ × ℕ} :
    p ∈ vtpFullRankSolutions m m' B B' x ↔
      p ∈ vtpSolutions m m' B B' x ∧
        ∃ j₁ j₂ : Fin k, p.1 j₁ * p.2.1 j₂ ≠ p.1 j₂ * p.2.1 j₁ := by
  classical
  simp [vtpFullRankSolutions]

/-- Exact rank partition $N(\mathbf{x}) = N_1(\mathbf{x}) + N_2(\mathbf{x})$. -/
theorem card_vtpSolutions_eq {k : ℕ} (m m' : ℕ) (B B' : Fin k → ℝ) (x : Fin k → ℤ) :
    (vtpSolutions m m' B B' x).card =
      (vtpParallelSolutions m m' B B' x).card + (vtpFullRankSolutions m m' B B' x).card := by
  classical
  have hneg : vtpFullRankSolutions m m' B B' x =
      (vtpSolutions m m' B B' x).filter
        (fun p ↦ ¬∀ j₁ j₂ : Fin k, p.1 j₁ * p.2.1 j₂ = p.1 j₂ * p.2.1 j₁) := by
    ext p
    simp [mem_vtpFullRankSolutions_iff]
  rw [hneg, vtpParallelSolutions]
  exact (Finset.card_filter_add_card_filter_not _).symm

/-- **Partial-rank counting bound ($N_1(\mathbf{x})$, §4.1)**: for every $\varepsilon > 0$, there
exists $C_\varepsilon > 0$ such that whenever $x_{j_0} \ne 0$,
$N_1(\mathbf{x}) \le C_\varepsilon \max(1, B_{j_0})^{1 + \varepsilon}
\max(1, B'_{j_0})^\varepsilon$. -/
theorem card_vtpParallelSolutions_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {k : ℕ} (m m' : ℕ) (B B' : Fin k → ℝ) (x : Fin k → ℤ) (j₀ : Fin k),
      x j₀ ≠ 0 →
      ((vtpParallelSolutions m m' B B' x).card : ℝ) ≤
        C * (max 1 (B j₀)) ^ (1 + ε) * (max 1 (B' j₀)) ^ ε := by
  classical
  obtain ⟨C_div, hC_div, hdiv⟩ := divisor_bound hε
  refine ⟨2 * C_div ^ 2, by positivity, fun {k} m m' B B' x j₀ hx₀ ↦ ?_⟩
  rcases (vtpParallelSolutions m m' B B' x).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  have hB0 : 0 ≤ B j₀ := le_trans (abs_nonneg _)
    ((mem_vtpSolutions_iff.mp (mem_vtpParallelSolutions_iff.mp hp₀).1).2.2.2.2.1 j₀).1
  let V : Finset ℤ := ((Finset.Icc (-⌊B j₀⌋) ⌊B j₀⌋).erase 0).filter
    fun v ↦ v ≠ x j₀ ∧ |((x j₀ - v : ℤ) : ℝ)| ≤ B' j₀
  let target : Finset (Σ _v : ℤ, ℕ × ℕ) :=
    V.sigma fun v ↦ Nat.divisors v.natAbs ×ˢ Nat.divisors (x j₀ - v).natAbs
  let φ : ((Fin k → ℤ) × (Fin k → ℤ) × ℕ × ℕ) → (Σ _v : ℤ, ℕ × ℕ) :=
    fun p ↦ ⟨p.1 j₀ * (p.2.2.1 : ℤ), (p.2.2.1, p.2.2.2)⟩
  have hmaps : ∀ p ∈ vtpParallelSolutions m m' B B' x, φ p ∈ target := by
    intro p hp
    obtain ⟨hsol, hpar⟩ := mem_vtpParallelSolutions_iff.mp hp
    obtain ⟨hn, hn', ht, ht', hbd, heq⟩ := mem_vtpSolutions_iff.mp hsol
    have hn_pos : 1 ≤ p.2.2.1 := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
    have hn'_pos : 1 ≤ p.2.2.2 := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn').1
    have htj₀ : p.1 j₀ ≠ 0 := by
      intro h0
      have hex : ∃ j₁ : Fin k, p.1 j₁ ≠ 0 := by
        by_contra hall; push Not at hall; exact ht (funext hall)
      obtain ⟨j₁, hj₁⟩ := hex
      have hmul := hpar j₀ j₁
      rw [h0, zero_mul] at hmul
      have ht'0 : p.2.1 j₀ = 0 := (mul_eq_zero.mp hmul.symm).resolve_left hj₁
      have hx0 := heq j₀
      rw [h0, ht'0, zero_mul, zero_mul, add_zero] at hx0
      exact hx₀ hx0.symm
    have ht'j₀ : p.2.1 j₀ ≠ 0 := by
      intro h0
      have hex : ∃ j₁ : Fin k, p.2.1 j₁ ≠ 0 := by
        by_contra hall; push Not at hall; exact ht' (funext hall)
      obtain ⟨j₁, hj₁⟩ := hex
      have hmul := hpar j₀ j₁
      rw [h0, mul_zero] at hmul
      have ht0 : p.1 j₀ = 0 := (mul_eq_zero.mp hmul).resolve_right hj₁
      exact htj₀ ht0
    let v : ℤ := p.1 j₀ * (p.2.2.1 : ℤ)
    have hv_ne : v ≠ 0 := mul_ne_zero htj₀ (by exact_mod_cast (by omega : p.2.2.1 ≠ 0))
    have hv'_eq : x j₀ - v = p.2.1 j₀ * (p.2.2.2 : ℤ) := by
      dsimp only [v]; linarith [heq j₀]
    have hv'_ne : x j₀ - v ≠ 0 := by
      rw [hv'_eq]; exact mul_ne_zero ht'j₀ (by exact_mod_cast (by omega : p.2.2.2 ≠ 0))
    have hv_mem : v ∈ V := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_Icc.mpr ?_⟩,
        fun h ↦ hv'_ne (sub_eq_zero.mpr h.symm), ?_⟩
      · have habs : |(v : ℝ)| ≤ B j₀ := by
          simpa [v] using (hbd j₀).1
        obtain ⟨hlo, hhi⟩ := abs_le.mp habs
        refine ⟨?_, Int.le_floor.mpr hhi⟩
        have hneg : -v ≤ ⌊B j₀⌋ := Int.le_floor.mpr (by exact_mod_cast (by linarith : -(v : ℝ) ≤ _))
        omega
      · rw [hv'_eq]; simpa using (hbd j₀).2
    refine Finset.mem_sigma.mpr ⟨hv_mem, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · refine Nat.mem_divisors.mpr ⟨?_, Int.natAbs_ne_zero.mpr hv_ne⟩
      refine ⟨(p.1 j₀).natAbs, ?_⟩
      simp only [φ, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    · refine Nat.mem_divisors.mpr ⟨?_, Int.natAbs_ne_zero.mpr hv'_ne⟩
      refine ⟨(p.2.1 j₀).natAbs, ?_⟩
      simp only [φ]
      rw [hv'_eq, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  have hinj : Set.InjOn φ (vtpParallelSolutions m m' B B' x) := by
    intro p₁ hp₁ p₂ hp₂ hφ
    obtain ⟨hsol₁, hpar₁⟩ := mem_vtpParallelSolutions_iff.mp hp₁
    obtain ⟨hsol₂, hpar₂⟩ := mem_vtpParallelSolutions_iff.mp hp₂
    obtain ⟨hn₁, hn'₁, _, _, _, heq₁⟩ := mem_vtpSolutions_iff.mp hsol₁
    obtain ⟨hn₂, hn'₂, _, _, _, heq₂⟩ := mem_vtpSolutions_iff.mp hsol₂
    have hv_eq : p₁.1 j₀ * (p₁.2.2.1 : ℤ) = p₂.1 j₀ * (p₂.2.2.1 : ℤ) := congrArg Sigma.fst hφ
    have hnn'_eq : (p₁.2.2.1, p₁.2.2.2) = (p₂.2.2.1, p₂.2.2.2) :=
      eq_of_heq (Sigma.ext_iff.mp hφ).2
    have hn_eq : p₁.2.2.1 = p₂.2.2.1 := congrArg Prod.fst hnn'_eq
    have hn'_eq : p₁.2.2.2 = p₂.2.2.2 := congrArg Prod.snd hnn'_eq
    have hn1_ne : (p₁.2.2.1 : ℤ) ≠ 0 := by
      have : 1 ≤ p₁.2.2.1 := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn₁).1
      omega
    have hn'1_ne : (p₁.2.2.2 : ℤ) ≠ 0 := by
      have : 1 ≤ p₁.2.2.2 := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn'₁).1
      omega
    have ht_j₀ : p₁.1 j₀ = p₂.1 j₀ := by
      rw [← hn_eq] at hv_eq; exact mul_right_cancel₀ hn1_ne hv_eq
    have ht'_j₀ : p₁.2.1 j₀ = p₂.2.1 j₀ := by
      have h1 : p₁.2.1 j₀ * (p₁.2.2.2 : ℤ) = p₂.2.1 j₀ * (p₁.2.2.2 : ℤ) := by
        have h2 := heq₂ j₀
        rw [← hn'_eq] at h2
        linarith [heq₁ j₀, h2, hv_eq]
      exact mul_right_cancel₀ hn'1_ne h1
    have ht_eq : p₁.1 = p₂.1 := by
      ext j
      have h1 : p₁.1 j * x j₀ = p₁.1 j₀ * x j := by
        rw [← heq₁ j₀, ← heq₁ j]
        have hp := hpar₁ j j₀
        calc p₁.1 j * (p₁.1 j₀ * ↑p₁.2.2.1 + p₁.2.1 j₀ * ↑p₁.2.2.2)
            = p₁.1 j₀ * (p₁.1 j * ↑p₁.2.2.1) + (p₁.1 j * p₁.2.1 j₀) * ↑p₁.2.2.2 := by ring
          _ = p₁.1 j₀ * (p₁.1 j * ↑p₁.2.2.1) + (p₁.1 j₀ * p₁.2.1 j) * ↑p₁.2.2.2 := by rw [hp]
          _ = p₁.1 j₀ * (p₁.1 j * ↑p₁.2.2.1 + p₁.2.1 j * ↑p₁.2.2.2) := by ring
      have h2 : p₂.1 j * x j₀ = p₂.1 j₀ * x j := by
        rw [← heq₂ j₀, ← heq₂ j]
        have hp := hpar₂ j j₀
        calc p₂.1 j * (p₂.1 j₀ * ↑p₂.2.2.1 + p₂.2.1 j₀ * ↑p₂.2.2.2)
            = p₂.1 j₀ * (p₂.1 j * ↑p₂.2.2.1) + (p₂.1 j * p₂.2.1 j₀) * ↑p₂.2.2.2 := by ring
          _ = p₂.1 j₀ * (p₂.1 j * ↑p₂.2.2.1) + (p₂.1 j₀ * p₂.2.1 j) * ↑p₂.2.2.2 := by rw [hp]
          _ = p₂.1 j₀ * (p₂.1 j * ↑p₂.2.2.1 + p₂.2.1 j * ↑p₂.2.2.2) := by ring
      exact mul_right_cancel₀ hx₀ (h1.trans (by rw [ht_j₀, ← h2]))
    have ht'_eq : p₁.2.1 = p₂.2.1 := by
      ext j
      have h1 : p₁.2.1 j * x j₀ = p₁.2.1 j₀ * x j := by
        rw [← heq₁ j₀, ← heq₁ j]
        have hp := hpar₁ j₀ j
        calc p₁.2.1 j * (p₁.1 j₀ * ↑p₁.2.2.1 + p₁.2.1 j₀ * ↑p₁.2.2.2)
            = (p₁.1 j₀ * p₁.2.1 j) * ↑p₁.2.2.1 + p₁.2.1 j₀ * (p₁.2.1 j * ↑p₁.2.2.2) := by ring
          _ = (p₁.1 j * p₁.2.1 j₀) * ↑p₁.2.2.1 + p₁.2.1 j₀ * (p₁.2.1 j * ↑p₁.2.2.2) := by rw [hp]
          _ = p₁.2.1 j₀ * (p₁.1 j * ↑p₁.2.2.1 + p₁.2.1 j * ↑p₁.2.2.2) := by ring
      have h2 : p₂.2.1 j * x j₀ = p₂.2.1 j₀ * x j := by
        rw [← heq₂ j₀, ← heq₂ j]
        have hp := hpar₂ j₀ j
        calc p₂.2.1 j * (p₂.1 j₀ * ↑p₂.2.2.1 + p₂.2.1 j₀ * ↑p₂.2.2.2)
            = (p₂.1 j₀ * p₂.2.1 j) * ↑p₂.2.2.1 + p₂.2.1 j₀ * (p₂.2.1 j * ↑p₂.2.2.2) := by ring
          _ = (p₂.1 j * p₂.2.1 j₀) * ↑p₂.2.2.1 + p₂.2.1 j₀ * (p₂.2.1 j * ↑p₂.2.2.2) := by rw [hp]
          _ = p₂.2.1 j₀ * (p₂.1 j * ↑p₂.2.2.1 + p₂.2.1 j * ↑p₂.2.2.2) := by ring
      exact mul_right_cancel₀ hx₀ (h1.trans (by rw [ht'_j₀, ← h2]))
    exact Prod.ext ht_eq (Prod.ext ht'_eq (Prod.ext hn_eq hn'_eq))
  have hcard_le : (vtpParallelSolutions m m' B B' x).card ≤ target.card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  have htarget_card : (target.card : ℝ) =
      ∑ v ∈ V, ((Nat.divisors v.natAbs).card : ℝ) *
        ((Nat.divisors (x j₀ - v).natAbs).card : ℝ) := by
    dsimp only [target]
    rw [Finset.card_sigma]
    simp_rw [Finset.card_product]
    push_cast; rfl
  have hV_card : (V.card : ℝ) ≤ 2 * max 1 (B j₀) := by
    have hsub : V ⊆ (Finset.Icc (-⌊B j₀⌋) ⌊B j₀⌋).erase 0 := Finset.filter_subset _ _
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-⌊B j₀⌋) ⌊B j₀⌋ := by
      have hfl : (0 : ℤ) ≤ ⌊B j₀⌋ := Int.floor_nonneg.mpr hB0
      exact Finset.mem_Icc.mpr ⟨by omega, hfl⟩
    have hc : ((Finset.Icc (-⌊B j₀⌋) ⌊B j₀⌋).erase 0).card = 2 * ⌊B j₀⌋₊ := by
      rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
      have hnat : (⌊B j₀⌋₊ : ℤ) = ⌊B j₀⌋ := Int.natCast_floor_eq_floor hB0
      omega
    have h1 : (V.card : ℝ) ≤ (2 * ⌊B j₀⌋₊ : ℕ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq hc
    push_cast at h1
    linarith [Nat.floor_le hB0, le_max_right (1 : ℝ) (B j₀)]
  have hterm : ∀ v ∈ V,
      ((Nat.divisors v.natAbs).card : ℝ) * ((Nat.divisors (x j₀ - v).natAbs).card : ℝ) ≤
        C_div ^ 2 * (max 1 (B j₀)) ^ ε * (max 1 (B' j₀)) ^ ε := by
    intro v hv
    obtain ⟨hv1, hv2, hv3⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv_ne, hv_Icc⟩ := Finset.mem_erase.mp hv1
    have hv_pos : 1 ≤ v.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv_ne)
    have hv'_pos : 1 ≤ (x j₀ - v).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hv2.symm))
    have hv_le : (v.natAbs : ℝ) ≤ max 1 (B j₀) := by
      have h1 : (v.natAbs : ℝ) = |(v : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [h1]
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hv_Icc
      have hfl : (⌊B j₀⌋ : ℝ) ≤ B j₀ := Int.floor_le (B j₀)
      have hloR : -(⌊B j₀⌋ : ℝ) ≤ (v : ℝ) := by exact_mod_cast hlo
      have hhiR : (v : ℝ) ≤ (⌊B j₀⌋ : ℝ) := by exact_mod_cast hhi
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_right 1 (B j₀))
    have hv'_le : ((x j₀ - v).natAbs : ℝ) ≤ max 1 (B' j₀) := by
      have h1 : ((x j₀ - v).natAbs : ℝ) = |((x j₀ - v : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [h1]
      exact hv3.trans (le_max_right 1 (B' j₀))
    have hd1 : ((Nat.divisors v.natAbs).card : ℝ) ≤ C_div * (max 1 (B j₀)) ^ ε :=
      (hdiv v.natAbs hv_pos).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hv_le hε.le) hC_div.le)
    have hd2 : ((Nat.divisors (x j₀ - v).natAbs).card : ℝ) ≤ C_div * (max 1 (B' j₀)) ^ ε :=
      (hdiv (x j₀ - v).natAbs hv'_pos).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hv'_le hε.le) hC_div.le)
    calc ((Nat.divisors v.natAbs).card : ℝ) * ((Nat.divisors (x j₀ - v).natAbs).card : ℝ)
        ≤ (C_div * (max 1 (B j₀)) ^ ε) * (C_div * (max 1 (B' j₀)) ^ ε) :=
          mul_le_mul hd1 hd2 (Nat.cast_nonneg _) (by positivity)
      _ = C_div ^ 2 * (max 1 (B j₀)) ^ ε * (max 1 (B' j₀)) ^ ε := by ring
  have hmax_pos : 0 < max 1 (B j₀) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc ((vtpParallelSolutions m m' B B' x).card : ℝ)
      ≤ (target.card : ℝ) := by exact_mod_cast hcard_le
    _ = ∑ v ∈ V, ((Nat.divisors v.natAbs).card : ℝ) *
          ((Nat.divisors (x j₀ - v).natAbs).card : ℝ) := htarget_card
    _ ≤ ∑ _v ∈ V, (C_div ^ 2 * (max 1 (B j₀)) ^ ε * (max 1 (B' j₀)) ^ ε) :=
        Finset.sum_le_sum hterm
    _ = (V.card : ℝ) * (C_div ^ 2 * (max 1 (B j₀)) ^ ε * (max 1 (B' j₀)) ^ ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * max 1 (B j₀)) * (C_div ^ 2 * (max 1 (B j₀)) ^ ε * (max 1 (B' j₀)) ^ ε) :=
        mul_le_mul_of_nonneg_right hV_card (by positivity)
    _ = 2 * C_div ^ 2 * (max 1 (B j₀)) ^ (1 + ε) * (max 1 (B' j₀)) ^ ε := by
        rw [Real.rpow_add hmax_pos, Real.rpow_one]; ring

/-- **Full-rank counting bound ($N_2(\mathbf{x})$, §4.2)**: for every $k \in \mathbb{N}$ and
$\varepsilon > 0$, there exists $C > 0$ such that
$N_2(\mathbf{x}) \le C \left(\prod_j r_j\right) \left(\sum_j r'_j\right)
\max(1, \sum_j (B_j + B'_j))^{2\varepsilon}$, where
$r_j = 2 \lfloor B_j / 2^{m-1} \rfloor + 1$ and $r'_j = 2 \lfloor B'_j / 2^{m'-1} \rfloor + 1$. -/
theorem card_vtpFullRankSolutions_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (m m' : ℕ) (B B' : Fin k → ℝ) (x : Fin k → ℤ),
      ((vtpFullRankSolutions m m' B B' x).card : ℝ) ≤
        C * (∏ j : Fin k, ((2 * ⌊B j / (2 : ℝ) ^ (m - 1)⌋₊ + 1 : ℕ) : ℝ)) *
          (∑ j : Fin k, ((2 * ⌊B' j / (2 : ℝ) ^ (m' - 1)⌋₊ + 1 : ℕ) : ℝ)) *
          (max 1 (∑ j : Fin k, (B j + B' j))) ^ (2 * ε) := by
  classical
  obtain ⟨C_div, hC_div, hdiv⟩ := divisor_bound hε
  refine ⟨((k : ℝ) + 1) * C_div, by positivity, fun m m' B B' x ↦ ?_⟩
  rcases (vtpFullRankSolutions m m' B B' x).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  have hB0 : ∀ j : Fin k, 0 ≤ B j := fun j ↦ le_trans (abs_nonneg _)
    ((mem_vtpSolutions_iff.mp (mem_vtpFullRankSolutions_iff.mp hp₀).1).2.2.2.2.1 j).1
  have hB'0 : ∀ j : Fin k, 0 ≤ B' j := fun j ↦ le_trans (abs_nonneg _)
    ((mem_vtpSolutions_iff.mp (mem_vtpFullRankSolutions_iff.mp hp₀).1).2.2.2.2.1 j).2
  have hx_bd : ∀ j : Fin k, |(x j : ℝ)| ≤ B j + B' j := fun j ↦ by
    obtain ⟨_, _, _, _, hbd, heq⟩ := mem_vtpSolutions_iff.mp (mem_vtpFullRankSolutions_iff.mp hp₀).1
    have hcast : (x j : ℝ) = (p₀.1 j * (p₀.2.2.1 : ℤ) : ℝ) + (p₀.2.1 j * (p₀.2.2.2 : ℤ) : ℝ) := by
      exact_mod_cast (heq j).symm
    rw [hcast]
    exact (abs_add_le _ _).trans (add_le_add (hbd j).1 (hbd j).2)
  let S : Fin k → Fin k → Finset ((Fin k → ℤ) × (Fin k → ℤ) × ℕ × ℕ) := fun j₁ j₂ ↦
    (vtpFullRankSolutions m m' B B' x).filter fun p ↦
      p.1 j₁ ≠ 0 ∧ p.1 j₁ * p.2.1 j₂ ≠ p.1 j₂ * p.2.1 j₁
  have hcov : vtpFullRankSolutions m m' B B' x ⊆
      (Finset.univ : Finset (Fin k)).offDiag.biUnion fun q ↦ S q.1 q.2 := by
    intro p hp
    obtain ⟨_, j₁, j₂, hdet⟩ := mem_vtpFullRankSolutions_iff.mp hp
    have hj_ne : j₁ ≠ j₂ := by
      intro h; subst h; exact hdet rfl
    by_cases ht1 : p.1 j₁ ≠ 0
    · refine Finset.mem_biUnion.mpr ⟨(j₁, j₂), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _, hj_ne⟩, Finset.mem_filter.mpr ⟨hp, ht1, hdet⟩⟩
    · push Not at ht1
      have ht2 : p.1 j₂ ≠ 0 := by
        intro h0; exact hdet (by rw [ht1, h0, zero_mul, zero_mul])
      refine Finset.mem_biUnion.mpr ⟨(j₂, j₁), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _, hj_ne.symm⟩, Finset.mem_filter.mpr ⟨hp, ht2, hdet.symm⟩⟩
  let r : Fin k → ℕ := fun j ↦ 2 * ⌊B j / (2 : ℝ) ^ (m - 1)⌋₊ + 1
  let r' : Fin k → ℕ := fun j ↦ 2 * ⌊B' j / (2 : ℝ) ^ (m' - 1)⌋₊ + 1
  let sumBB' : ℝ := ∑ j : Fin k, (B j + B' j)
  have hS_pair : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      ((S j₁ j₂).card : ℝ) ≤
        C_div * (∏ j : Fin k, (r j : ℝ)) * (r' j₁ : ℝ) * (max 1 sumBB') ^ (2 * ε) := by
    intro j₁ j₂ hj_ne
    let I' : Finset ℤ :=
      Finset.Icc (-⌊B' j₁ / (2 : ℝ) ^ (m' - 1)⌋) ⌊B' j₁ / (2 : ℝ) ^ (m' - 1)⌋
    have hI'_card : I'.card = r' j₁ := by
      dsimp only [I', r']
      have hnn : 0 ≤ B' j₁ / (2 : ℝ) ^ (m' - 1) := div_nonneg (hB'0 j₁) (by positivity)
      rw [Int.card_Icc]
      have hnat : (⌊B' j₁ / (2 : ℝ) ^ (m' - 1)⌋₊ : ℤ) = ⌊B' j₁ / (2 : ℝ) ^ (m' - 1)⌋ :=
        Int.natCast_floor_eq_floor hnn
      omega
    let rhs : (Fin k → ℤ) → ℤ := fun t ↦ t j₂ * x j₁ - t j₁ * x j₂
    let T : Finset (Fin k → ℤ) := (coordBox m B).filter fun t ↦ rhs t ≠ 0
    let target : Finset (Σ _t : Fin k → ℤ, ℤ × ℕ) :=
      T.sigma fun t ↦ I' ×ˢ Nat.divisors (rhs t).natAbs
    let ψ : ((Fin k → ℤ) × (Fin k → ℤ) × ℕ × ℕ) → (Σ _t : Fin k → ℤ, ℤ × ℕ) :=
      fun p ↦ ⟨p.1, (p.2.1 j₁, p.2.2.2)⟩
    have hmaps : ∀ p ∈ S j₁ j₂, ψ p ∈ target := by
      intro p hp
      obtain ⟨hfr, _, hdet⟩ := Finset.mem_filter.mp hp
      obtain ⟨hsol, _⟩ := mem_vtpFullRankSolutions_iff.mp hfr
      obtain ⟨hn, hn', _, _, hbd, heq⟩ := mem_vtpSolutions_iff.mp hsol
      have hn'_pos : 1 ≤ p.2.2.2 := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn').1
      have hrhs_eq : rhs p.1 = (p.1 j₂ * p.2.1 j₁ - p.1 j₁ * p.2.1 j₂) * (p.2.2.2 : ℤ) := by
        dsimp only [rhs]; rw [← heq j₁, ← heq j₂]; ring
      have hdet_ne : p.1 j₂ * p.2.1 j₁ - p.1 j₁ * p.2.1 j₂ ≠ 0 := sub_ne_zero.mpr hdet.symm
      have hrhs_ne : rhs p.1 ≠ 0 := by
        rw [hrhs_eq]; exact mul_ne_zero hdet_ne (by exact_mod_cast (by omega : p.2.2.2 ≠ 0))
      have ht_box : p.1 ∈ coordBox m B := mem_coordBox_of_mul_le hn fun j ↦ (hbd j).1
      have ht'_box : p.2.1 j₁ ∈ I' := by
        have hmem := mem_coordBox_of_mul_le hn' (fun j ↦ (hbd j).2)
        rw [coordBox, Fintype.mem_piFinset] at hmem
        have hnn : 0 ≤ B' j₁ / (2 : ℝ) ^ (m' - 1) := div_nonneg (hB'0 j₁) (by positivity)
        simpa [I', max_eq_right hnn] using hmem j₁
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨ht_box, hrhs_ne⟩,
        Finset.mem_product.mpr ⟨ht'_box, Nat.mem_divisors.mpr ⟨?_, Int.natAbs_ne_zero.mpr hrhs_ne⟩⟩⟩
      refine ⟨(p.1 j₂ * p.2.1 j₁ - p.1 j₁ * p.2.1 j₂).natAbs, ?_⟩
      rw [hrhs_eq, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    have hinj : Set.InjOn ψ (S j₁ j₂) := by
      intro p₁ hp₁ p₂ hp₂ hψ
      obtain ⟨hfr₁, ht1_ne, _⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hfr₂, _, _⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨_, hn'₁, _, _, _, heq₁⟩ := mem_vtpSolutions_iff.mp
        (mem_vtpFullRankSolutions_iff.mp hfr₁).1
      obtain ⟨_, _, _, _, _, heq₂⟩ := mem_vtpSolutions_iff.mp
        (mem_vtpFullRankSolutions_iff.mp hfr₂).1
      have ht_eq : p₁.1 = p₂.1 := congrArg Sigma.fst hψ
      have hpair_eq : (p₁.2.1 j₁, p₁.2.2.2) = (p₂.2.1 j₁, p₂.2.2.2) :=
        eq_of_heq (Sigma.ext_iff.mp hψ).2
      have ht'j₁_eq : p₁.2.1 j₁ = p₂.2.1 j₁ := congrArg (fun q : ℤ × ℕ ↦ q.1) hpair_eq
      have hn'_eq : p₁.2.2.2 = p₂.2.2.2 := congrArg (fun q : ℤ × ℕ ↦ q.2) hpair_eq
      have hn_eq : p₁.2.2.1 = p₂.2.2.1 := by
        have hmul : p₁.1 j₁ * (p₁.2.2.1 : ℤ) = p₁.1 j₁ * (p₂.2.2.1 : ℤ) := by
          have h1 := heq₁ j₁; have h2 := heq₂ j₁
          rw [← ht_eq, ← ht'j₁_eq, ← hn'_eq] at h2
          linarith
        exact Int.ofNat.inj (mul_left_cancel₀ ht1_ne hmul)
      have hn'_ne : (p₁.2.2.2 : ℤ) ≠ 0 := by
        have : 1 ≤ p₁.2.2.2 := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn'₁).1
        omega
      have ht'_eq : p₁.2.1 = p₂.2.1 := by
        ext j
        have hmul : p₁.2.1 j * (p₁.2.2.2 : ℤ) = p₂.2.1 j * (p₁.2.2.2 : ℤ) := by
          have h1 := heq₁ j; have h2 := heq₂ j
          rw [← ht_eq, ← hn_eq, ← hn'_eq] at h2
          linarith
        exact mul_right_cancel₀ hn'_ne hmul
      exact Prod.ext ht_eq (Prod.ext ht'_eq (Prod.ext hn_eq hn'_eq))
    have hcard_le : (S j₁ j₂).card ≤ target.card := Finset.card_le_card_of_injOn ψ hmaps hinj
    have htarget_eq : (target.card : ℝ) =
        ∑ t ∈ T, (r' j₁ : ℝ) * ((Nat.divisors (rhs t).natAbs).card : ℝ) := by
      dsimp only [target]
      rw [Finset.card_sigma]
      simp_rw [Finset.card_product, hI'_card]
      push_cast; rfl
    have hterm_le : ∀ t ∈ T,
        (r' j₁ : ℝ) * ((Nat.divisors (rhs t).natAbs).card : ℝ) ≤
          (r' j₁ : ℝ) * (C_div * (max 1 sumBB') ^ (2 * ε)) := by
      intro t ht
      obtain ⟨ht_box, hrhs_ne⟩ := Finset.mem_filter.mp ht
      have hpos : 1 ≤ (rhs t).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hrhs_ne)
      have ht_le : ∀ j : Fin k, |(t j : ℝ)| ≤ B j := fun j ↦ by
        rw [coordBox, Fintype.mem_piFinset] at ht_box
        have hnn : 0 ≤ B j / (2 : ℝ) ^ (m - 1) := div_nonneg (hB0 j) (by positivity)
        have hm' := ht_box j
        rw [max_eq_right hnn, Finset.mem_Icc] at hm'
        have hfl : (⌊B j / (2 : ℝ) ^ (m - 1)⌋ : ℝ) ≤ B j / (2 : ℝ) ^ (m - 1) := Int.floor_le _
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by exact_mod_cast Nat.one_le_two_pow
        have hdiv_le : B j / (2 : ℝ) ^ (m - 1) ≤ B j := div_le_self (hB0 j) h1
        have hlo : -(⌊B j / (2 : ℝ) ^ (m - 1)⌋ : ℝ) ≤ (t j : ℝ) := by exact_mod_cast hm'.1
        have hhi : (t j : ℝ) ≤ (⌊B j / (2 : ℝ) ^ (m - 1)⌋ : ℝ) := by exact_mod_cast hm'.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hrhs_le : ((rhs t).natAbs : ℝ) ≤ (max 1 sumBB') ^ 2 := by
        have hcast : ((rhs t).natAbs : ℝ) = |(rhs t : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [hcast]
        have htri : |(rhs t : ℝ)| ≤ |(t j₂ : ℝ)| * |(x j₁ : ℝ)| + |(t j₁ : ℝ)| * |(x j₂ : ℝ)| := by
          have hr : (rhs t : ℝ) = (t j₂ : ℝ) * (x j₁ : ℝ) - (t j₁ : ℝ) * (x j₂ : ℝ) := by
            dsimp only [rhs]; push_cast; ring
          rw [hr]
          calc |(t j₂ : ℝ) * (x j₁ : ℝ) - (t j₁ : ℝ) * (x j₂ : ℝ)|
              ≤ |(t j₂ : ℝ) * (x j₁ : ℝ)| + |(t j₁ : ℝ) * (x j₂ : ℝ)| := abs_sub _ _
            _ = |(t j₂ : ℝ)| * |(x j₁ : ℝ)| + |(t j₁ : ℝ)| * |(x j₂ : ℝ)| := by
                rw [abs_mul, abs_mul]
        have hpair_le : B j₁ + B' j₁ + (B j₂ + B' j₂) ≤ sumBB' := by
          dsimp only [sumBB']
          have hsub : ({j₁, j₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
          calc B j₁ + B' j₁ + (B j₂ + B' j₂)
              = ∑ j ∈ ({j₁, j₂} : Finset (Fin k)), (B j + B' j) := by
                rw [Finset.sum_pair hj_ne]
            _ ≤ ∑ j : Fin k, (B j + B' j) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ add_nonneg (hB0 j) (hB'0 j)
        have hsum_ge : B j₁ + B j₂ ≤ sumBB' := by linarith [hB'0 j₁, hB'0 j₂]
        have hle1 : |(t j₂ : ℝ)| * |(x j₁ : ℝ)| ≤ B j₂ * (B j₁ + B' j₁) :=
          mul_le_mul (ht_le j₂) (hx_bd j₁) (abs_nonneg _) (hB0 j₂)
        have hle2 : |(t j₁ : ℝ)| * |(x j₂ : ℝ)| ≤ B j₁ * (B j₂ + B' j₂) :=
          mul_le_mul (ht_le j₁) (hx_bd j₂) (abs_nonneg _) (hB0 j₁)
        have hprod_le : B j₂ * (B j₁ + B' j₁) + B j₁ * (B j₂ + B' j₂) ≤
            (B j₁ + B j₂) * (B j₁ + B' j₁ + (B j₂ + B' j₂)) := by
          nlinarith [hB0 j₁, hB0 j₂, hB'0 j₁, hB'0 j₂]
        have hsq_le : (B j₁ + B j₂) * (B j₁ + B' j₁ + (B j₂ + B' j₂)) ≤ (max 1 sumBB') ^ 2 := by
          have hm1 : B j₁ + B j₂ ≤ max 1 sumBB' := hsum_ge.trans (le_max_right 1 sumBB')
          have hm2 : B j₁ + B' j₁ + (B j₂ + B' j₂) ≤ max 1 sumBB' :=
            hpair_le.trans (le_max_right 1 sumBB')
          rw [sq]
          exact mul_le_mul hm1 hm2 (by linarith [hB0 j₁, hB0 j₂, hB'0 j₁, hB'0 j₂])
            (le_trans zero_le_one (le_max_left 1 sumBB'))
        exact htri.trans ((add_le_add hle1 hle2).trans (hprod_le.trans hsq_le))
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine (hdiv (rhs t).natAbs hpos).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC_div.le
      calc ((rhs t).natAbs : ℝ) ^ ε ≤ ((max 1 sumBB') ^ 2) ^ ε :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hrhs_le hε.le
        _ = (max 1 sumBB') ^ (2 * ε) := by
            rw [← Real.rpow_natCast (max 1 sumBB') 2,
              ← Real.rpow_mul (le_trans zero_le_one (le_max_left 1 sumBB'))]
            norm_num
    have hT_card : (T.card : ℝ) ≤ ∏ j : Fin k, (r j : ℝ) := by
      have h1 : T.card ≤ ∏ j : Fin k, r j :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_coordBox_eq m hB0)
      have hcast : (T.card : ℝ) ≤ ((∏ j : Fin k, r j : ℕ) : ℝ) := by exact_mod_cast h1
      simpa using hcast
    calc ((S j₁ j₂).card : ℝ) ≤ (target.card : ℝ) := by exact_mod_cast hcard_le
      _ = ∑ t ∈ T, (r' j₁ : ℝ) * ((Nat.divisors (rhs t).natAbs).card : ℝ) := htarget_eq
      _ ≤ ∑ _t ∈ T, ((r' j₁ : ℝ) * (C_div * (max 1 sumBB') ^ (2 * ε))) :=
          Finset.sum_le_sum hterm_le
      _ = (T.card : ℝ) * ((r' j₁ : ℝ) * (C_div * (max 1 sumBB') ^ (2 * ε))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∏ j : Fin k, (r j : ℝ)) * ((r' j₁ : ℝ) * (C_div * (max 1 sumBB') ^ (2 * ε))) :=
          mul_le_mul_of_nonneg_right hT_card (by positivity)
      _ = C_div * (∏ j : Fin k, (r j : ℝ)) * (r' j₁ : ℝ) * (max 1 sumBB') ^ (2 * ε) := by ring
  have hoff_sum : ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag, (r' q.1 : ℝ) ≤
      ((k : ℝ) + 1) * ∑ j : Fin k, (r' j : ℝ) := by
    have hsub : (Finset.univ : Finset (Fin k)).offDiag ⊆ Finset.univ ×ˢ Finset.univ := fun q _ ↦
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    calc ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag, (r' q.1 : ℝ)
        ≤ ∑ q ∈ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)), (r' q.1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ = ∑ j₁ : Fin k, ∑ _j₂ : Fin k, (r' j₁ : ℝ) := Finset.sum_product _ _ _
      _ = (k : ℝ) * ∑ j : Fin k, (r' j : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ ((k : ℝ) + 1) * ∑ j : Fin k, (r' j : ℝ) := by
          refine mul_le_mul_of_nonneg_right (by linarith)
            (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hbi : ((vtpFullRankSolutions m m' B B' x).card : ℝ) ≤
      ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag, ((S q.1 q.2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc ((vtpFullRankSolutions m m' B B' x).card : ℝ)
      ≤ ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag, ((S q.1 q.2).card : ℝ) := hbi
    _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag,
          (C_div * (∏ j : Fin k, (r j : ℝ)) * (r' q.1 : ℝ) * (max 1 sumBB') ^ (2 * ε)) :=
        Finset.sum_le_sum fun q hq ↦ hS_pair q.1 q.2 (Finset.mem_offDiag.mp hq).2.2
    _ = C_div * (∏ j : Fin k, (r j : ℝ)) * (max 1 sumBB') ^ (2 * ε) *
          ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag, (r' q.1 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C_div * (∏ j : Fin k, (r j : ℝ)) * (max 1 sumBB') ^ (2 * ε) *
          (((k : ℝ) + 1) * ∑ j : Fin k, (r' j : ℝ)) :=
        mul_le_mul_of_nonneg_left hoff_sum (by positivity)
    _ = ((k : ℝ) + 1) * C_div * (∏ j : Fin k, (r j : ℝ)) *
          (∑ j : Fin k, (r' j : ℝ)) * (max 1 sumBB') ^ (2 * ε) := by ring

/-! ### Dyadic shell-pair combination bound (§4.3) -/

private lemma one_le_mul3 {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    1 ≤ a * b * c :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc

private lemma prod_le_prod_nonneg' {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma r_coord_bound {C_A β b : ℝ} {m u : ℕ} (hCA : 1 ≤ C_A) (hβ : 1 < β)
    (hm : 1 ≤ m) (hb_nn : 0 ≤ b) (hb_le : b ≤ C_A * (2 : ℝ) ^ u * (2 : ℝ) ^ (β * (m : ℝ))) :
    ((2 * ⌊b / (2 : ℝ) ^ (m - 1)⌋₊ + 1 : ℕ) : ℝ) ≤
      6 * C_A * (2 : ℝ) ^ u * (2 : ℝ) ^ ((β - 1) * (m : ℝ)) := by
  push_cast
  have hfl : (⌊b / (2 : ℝ) ^ (m - 1)⌋₊ : ℝ) ≤ b / (2 : ℝ) ^ (m - 1) :=
    Nat.floor_le (div_nonneg hb_nn (by positivity))
  have h2m : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ ((m : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hm, Nat.cast_one]
  have hdiv : b / (2 : ℝ) ^ (m - 1) ≤ 2 * C_A * (2 : ℝ) ^ u * (2 : ℝ) ^ ((β - 1) * (m : ℝ)) := by
    rw [h2m, div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
    refine hb_le.trans_eq ?_
    have h2eq : (2 : ℝ) * (2 : ℝ) ^ ((β - 1) * (m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) - 1) =
        (2 : ℝ) ^ (β * (m : ℝ)) := by
      calc (2 : ℝ) * (2 : ℝ) ^ ((β - 1) * (m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) - 1)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((β - 1) * (m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) - 1) := by
            rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + (β - 1) * (m : ℝ) + ((m : ℝ) - 1)) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        _ = (2 : ℝ) ^ (β * (m : ℝ)) := by congr 1; ring
    calc C_A * (2 : ℝ) ^ u * (2 : ℝ) ^ (β * (m : ℝ))
        = C_A * (2 : ℝ) ^ u *
            ((2 : ℝ) * (2 : ℝ) ^ ((β - 1) * (m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) - 1)) := by rw [h2eq]
      _ = 2 * C_A * (2 : ℝ) ^ u * (2 : ℝ) ^ ((β - 1) * (m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) - 1) := by
          ring
  have hge1 : (1 : ℝ) ≤ 2 * C_A * (2 : ℝ) ^ u * (2 : ℝ) ^ ((β - 1) * (m : ℝ)) :=
    one_le_mul3 (by linarith) (by exact_mod_cast Nat.one_le_two_pow)
      (Real.one_le_rpow one_le_two (mul_nonneg (by linarith) (Nat.cast_nonneg m)))
  linarith

private lemma rpow_prod3 {C_A β a : ℝ} {u m : ℕ} (hCA : 0 < C_A) :
    (C_A * (2 : ℝ) ^ u * (2 : ℝ) ^ (β * (m : ℝ))) ^ a =
      C_A ^ a * (2 : ℝ) ^ (a * (u : ℝ)) * (2 : ℝ) ^ (β * a * (m : ℝ)) := by
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 : ℝ) u, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
    show (u : ℝ) * a = a * (u : ℝ) by ring, show β * (m : ℝ) * a = β * a * (m : ℝ) by ring]

private lemma exp_lin_le {c₁ c₂ u₁ u₂ : ℝ} (hc₁ : c₁ ≤ -1) (hc₂ : c₂ ≤ -1)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) : c₁ * u₁ + c₂ * u₂ ≤ -(u₁ + u₂) := by
  have h1 : c₁ * u₁ ≤ (-1) * u₁ := mul_le_mul_of_nonneg_right hc₁ hu₁
  have h2 : c₂ * u₂ ≤ (-1) * u₂ := mul_le_mul_of_nonneg_right hc₂ hu₂
  linarith

/-- **Dyadic shell-pair combination bound (§4.3)**: combines the $\ell^1$ Fourier box bound with
the partial-rank ($N_1$) and full-rank ($N_2$) solution counts at shell indices $(u, u')$ and
dyadic scales $1 \le m \le m'$, yielding geometric decay $2^{-(u + u')}$ in the shells and
$2^{m + m' - \delta m'}$ in the dyadic scales. -/
theorem vtp_shell_pair_bound {k : ℕ} (hk : 2 ≤ k) {μ : Measure (Fin k → ℝ)}
    {s τ C_A ε δ C_μ C₁ C₂ : ℝ}
    (hs_lt_k : s < (k : ℝ)) (hks_lt1 : (k : ℝ) - s < 1)
    (hτ_pos : 0 < τ) (hCA : 1 ≤ C_A) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (_hδ_pos : 0 < δ)
    (hCμ : 0 < C_μ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hμ_box : ∀ Q : ℝ, 1 ≤ Q →
      ∑ x ∈ freqBox k Q, ‖measureFourierCoeff μ x‖ ≤ C_μ * Q ^ ((k : ℝ) - s))
    (hN₁ : ∀ (m m' : ℕ) (B B' : Fin k → ℝ) (x : Fin k → ℤ) (j₀ : Fin k), x j₀ ≠ 0 →
      ((vtpParallelSolutions m m' B B' x).card : ℝ) ≤
        C₁ * (max 1 (B j₀)) ^ (1 + ε) * (max 1 (B' j₀)) ^ ε)
    (hN₂ : ∀ (m m' : ℕ) (B B' : Fin k → ℝ) (x : Fin k → ℤ),
      ((vtpFullRankSolutions m m' B B' x).card : ℝ) ≤
        C₂ * (∏ j : Fin k, ((2 * ⌊B j / (2 : ℝ) ^ (m - 1)⌋₊ + 1 : ℕ) : ℝ)) *
          (∑ j : Fin k, ((2 * ⌊B' j / (2 : ℝ) ^ (m' - 1)⌋₊ + 1 : ℕ) : ℝ)) *
          (max 1 (∑ j : Fin k, (B j + B' j))) ^ (2 * ε))
    (hE₁ : (1 + (1 + τ) / (k : ℝ) + τ) * (1 + ε) +
        (1 + (1 + τ) / (k : ℝ) + τ) * ε +
        (1 + (1 + τ) / (k : ℝ) + τ) * ((k : ℝ) - s) - 2 ≤ -δ)
    (hE₂ : ((k : ℝ) + 1) * τ + ((1 + τ) / (k : ℝ) + τ) +
        2 * (1 + (1 + τ) / (k : ℝ) + τ) * ε +
        (1 + (1 + τ) / (k : ℝ) + τ) * ((k : ℝ) - s) - 1 ≤ -δ)
    {m m' u u' : ℕ} (hm : 1 ≤ m) (hmm' : m ≤ m')
    {B B' : Fin k → ℝ} (hB_nn : ∀ j, 0 ≤ B j) (hB'_nn : ∀ j, 0 ≤ B' j)
    (hB_le : ∀ j, B j ≤ C_A * (2 : ℝ) ^ u *
      (2 : ℝ) ^ ((1 + (1 + τ) / (k : ℝ) + τ) * (m : ℝ)))
    (hB'_le : ∀ j, B' j ≤ C_A * (2 : ℝ) ^ u' *
      (2 : ℝ) ^ ((1 + (1 + τ) / (k : ℝ) + τ) * (m' : ℝ))) :
    let β : ℝ := 1 + (1 + τ) / (k : ℝ) + τ
    let Q : ℝ := 2 * C_A * (2 : ℝ) ^ (u + u') * (2 : ℝ) ^ (β * (m' : ℝ))
    let K₁ : ℝ := C_μ * (2 * C_A) ^ ((k : ℝ) - s) * (C₁ * C_A ^ (1 + 2 * ε))
    let K₂ : ℝ := C_μ * (2 * C_A) ^ ((k : ℝ) - s) *
      (C₂ * (6 * C_A) ^ k * ((k : ℝ) * (6 * C_A)) * (2 * (k : ℝ) * C_A) ^ (2 * ε))
    (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ)))) *
        ∑ x ∈ (freqBox k Q).erase 0,
          ‖measureFourierCoeff μ x‖ * ((vtpSolutions m m' B B' x).card : ℝ) ≤
      (K₁ + K₂) * ((2 : ℝ)⁻¹) ^ u * ((2 : ℝ)⁻¹) ^ u' *
        (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
  intro β Q K₁ K₂
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hks_pos : 0 < (k : ℝ) - s := sub_pos.mpr hs_lt_k
  have hβ_gt1 : 1 < β := by
    dsimp only [β]
    have hdiv : 0 < (1 + τ) / (k : ℝ) := by positivity
    linarith
  have hβ_pos : 0 < β := by linarith
  have hm_le_m' : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hmm'
  have hCA_pos : 0 < C_A := by linarith
  have hQ_ge1 : 1 ≤ Q :=
    one_le_mul3 (by linarith) (by exact_mod_cast Nat.one_le_two_pow)
      (Real.one_le_rpow one_le_two (by positivity))
  let M₁ : ℝ := C₁ * C_A ^ (1 + 2 * ε) *
    (2 : ℝ) ^ ((1 + ε) * (u : ℝ) + ε * (u' : ℝ)) *
    (2 : ℝ) ^ (β * (1 + ε) * (m : ℝ) + β * ε * (m' : ℝ))
  let M₂ : ℝ := C₂ * (6 * C_A) ^ k * ((k : ℝ) * (6 * C_A)) * (2 * (k : ℝ) * C_A) ^ (2 * ε) *
    (2 : ℝ) ^ ((k : ℝ) * (u : ℝ) + (u' : ℝ) + 2 * ε * ((u : ℝ) + (u' : ℝ))) *
    (2 : ℝ) ^ ((k : ℝ) * (β - 1) * (m : ℝ) + (β - 1) * (m' : ℝ) + 2 * β * ε * (m' : ℝ))
  have hcard_bound : ∀ x ∈ (freqBox k Q).erase 0,
      ((vtpSolutions m m' B B' x).card : ℝ) ≤ M₁ + M₂ := by
    intro x hx
    have hx_ne : x ≠ 0 := (Finset.mem_erase.mp hx).1
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, x j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hx_ne (funext hall)
    rw [card_vtpSolutions_eq, Nat.cast_add]
    refine add_le_add ?_ ?_
    · have hA1 : max 1 (B j₀) ≤ C_A * (2 : ℝ) ^ u * (2 : ℝ) ^ (β * (m : ℝ)) :=
        max_le (one_le_mul3 hCA (by exact_mod_cast Nat.one_le_two_pow)
          (Real.one_le_rpow one_le_two (by positivity))) (hB_le j₀)
      have hA2 : max 1 (B' j₀) ≤ C_A * (2 : ℝ) ^ u' * (2 : ℝ) ^ (β * (m' : ℝ)) :=
        max_le (one_le_mul3 hCA (by exact_mod_cast Nat.one_le_two_pow)
          (Real.one_le_rpow one_le_two (by positivity))) (hB'_le j₀)
      have hp1 : (max 1 (B j₀)) ^ (1 + ε) ≤
          C_A ^ (1 + ε) * (2 : ℝ) ^ ((1 + ε) * (u : ℝ)) * (2 : ℝ) ^ (β * (1 + ε) * (m : ℝ)) :=
        (Real.rpow_le_rpow (by positivity) hA1 (by positivity)).trans_eq (rpow_prod3 hCA_pos)
      have hp2 : (max 1 (B' j₀)) ^ ε ≤
          C_A ^ ε * (2 : ℝ) ^ (ε * (u' : ℝ)) * (2 : ℝ) ^ (β * ε * (m' : ℝ)) :=
        (Real.rpow_le_rpow (by positivity) hA2 hε_pos.le).trans_eq (rpow_prod3 hCA_pos)
      calc ((vtpParallelSolutions m m' B B' x).card : ℝ)
          ≤ C₁ * (max 1 (B j₀)) ^ (1 + ε) * (max 1 (B' j₀)) ^ ε := hN₁ m m' B B' x j₀ hj₀
        _ ≤ C₁ * (C_A ^ (1 + ε) * (2 : ℝ) ^ ((1 + ε) * (u : ℝ)) *
              (2 : ℝ) ^ (β * (1 + ε) * (m : ℝ))) *
            (C_A ^ ε * (2 : ℝ) ^ (ε * (u' : ℝ)) * (2 : ℝ) ^ (β * ε * (m' : ℝ))) := by gcongr
        _ = M₁ := by
            dsimp only [M₁]
            have hCA_mul : C_A ^ (1 + ε) * C_A ^ ε = C_A ^ (1 + 2 * ε) := by
              rw [← Real.rpow_add hCA_pos]; congr 1; ring
            rw [← hCA_mul, Real.rpow_add two_pos, Real.rpow_add two_pos]; ring
    · have hm'_ge1 : 1 ≤ m' := le_trans hm hmm'
      have hprod_r : ∏ j : Fin k, ((2 * ⌊B j / (2 : ℝ) ^ (m - 1)⌋₊ + 1 : ℕ) : ℝ) ≤
          (6 * C_A) ^ k * (2 : ℝ) ^ ((k : ℝ) * (u : ℝ)) *
            (2 : ℝ) ^ ((k : ℝ) * (β - 1) * (m : ℝ)) := by
        calc ∏ j : Fin k, ((2 * ⌊B j / (2 : ℝ) ^ (m - 1)⌋₊ + 1 : ℕ) : ℝ)
            ≤ ∏ _j : Fin k, (6 * C_A * (2 : ℝ) ^ u * (2 : ℝ) ^ ((β - 1) * (m : ℝ))) :=
              prod_le_prod_nonneg' _ _ _ (fun _ _ ↦ Nat.cast_nonneg _)
                (fun j _ ↦ r_coord_bound hCA hβ_gt1 hm (hB_nn j) (hB_le j))
          _ = (6 * C_A) ^ k * ((2 : ℝ) ^ u) ^ k * ((2 : ℝ) ^ ((β - 1) * (m : ℝ))) ^ k := by
              simp [mul_pow]
          _ = (6 * C_A) ^ k * (2 : ℝ) ^ ((k : ℝ) * (u : ℝ)) *
                (2 : ℝ) ^ ((k : ℝ) * (β - 1) * (m : ℝ)) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ u) k, ← Real.rpow_natCast (2 : ℝ) u,
                ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ _) k,
                ← Real.rpow_mul two_pos.le,
                show (u : ℝ) * (k : ℝ) = (k : ℝ) * (u : ℝ) by ring,
                show (β - 1) * (m : ℝ) * (k : ℝ) = (k : ℝ) * (β - 1) * (m : ℝ) by ring]
      have hsum_r' : ∑ j : Fin k, ((2 * ⌊B' j / (2 : ℝ) ^ (m' - 1)⌋₊ + 1 : ℕ) : ℝ) ≤
          ((k : ℝ) * (6 * C_A)) * (2 : ℝ) ^ (u' : ℝ) * (2 : ℝ) ^ ((β - 1) * (m' : ℝ)) := by
        calc ∑ j : Fin k, ((2 * ⌊B' j / (2 : ℝ) ^ (m' - 1)⌋₊ + 1 : ℕ) : ℝ)
            ≤ ∑ _j : Fin k, (6 * C_A * (2 : ℝ) ^ u' * (2 : ℝ) ^ ((β - 1) * (m' : ℝ))) :=
              Finset.sum_le_sum fun j _ ↦ r_coord_bound hCA hβ_gt1 hm'_ge1 (hB'_nn j) (hB'_le j)
          _ = ((k : ℝ) * (6 * C_A)) * (2 : ℝ) ^ (u' : ℝ) * (2 : ℝ) ^ ((β - 1) * (m' : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul, Real.rpow_natCast]; ring
      have hsumBB' : max 1 (∑ j : Fin k, (B j + B' j)) ≤ (k : ℝ) * Q := by
        refine max_le (by nlinarith) ?_
        have hterm : ∀ j : Fin k, B j + B' j ≤ Q := fun j ↦ by
          dsimp only [Q]
          have h1 : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ (u + u') :=
            pow_le_pow_right₀ one_le_two (Nat.le_add_right u u')
          have h2 : (2 : ℝ) ^ u' ≤ (2 : ℝ) ^ (u + u') :=
            pow_le_pow_right₀ one_le_two (Nat.le_add_left u' u)
          have h3 : (2 : ℝ) ^ (β * (m : ℝ)) ≤ (2 : ℝ) ^ (β * (m' : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonneg_left hm_le_m' hβ_pos.le)
          have hb1 : B j ≤ C_A * (2 : ℝ) ^ (u + u') * (2 : ℝ) ^ (β * (m' : ℝ)) :=
            (hB_le j).trans (by gcongr)
          have hb2 : B' j ≤ C_A * (2 : ℝ) ^ (u + u') * (2 : ℝ) ^ (β * (m' : ℝ)) :=
            (hB'_le j).trans (by gcongr)
          linarith
        calc ∑ j : Fin k, (B j + B' j) ≤ ∑ _j : Fin k, Q := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (k : ℝ) * Q := by simp [Finset.sum_const, nsmul_eq_mul]
      have hpow_BB' : (max 1 (∑ j : Fin k, (B j + B' j))) ^ (2 * ε) ≤
          (2 * (k : ℝ) * C_A) ^ (2 * ε) * (2 : ℝ) ^ (2 * ε * ((u : ℝ) + (u' : ℝ))) *
            (2 : ℝ) ^ (2 * β * ε * (m' : ℝ)) := by
        calc (max 1 (∑ j : Fin k, (B j + B' j))) ^ (2 * ε)
            ≤ ((2 * (k : ℝ) * C_A) * (2 : ℝ) ^ (u + u') * (2 : ℝ) ^ (β * (m' : ℝ))) ^ (2 * ε) := by
              refine Real.rpow_le_rpow (by positivity) (hsumBB'.trans_eq ?_) (by positivity)
              dsimp only [Q]; ring
          _ = (2 * (k : ℝ) * C_A) ^ (2 * ε) * (2 : ℝ) ^ (2 * ε * ((u : ℝ) + (u' : ℝ))) *
                (2 : ℝ) ^ (2 * β * ε * (m' : ℝ)) := by
              rw [rpow_prod3 (by positivity), Nat.cast_add,
                show β * (2 * ε) * (m' : ℝ) = 2 * β * ε * (m' : ℝ) by ring]
      calc ((vtpFullRankSolutions m m' B B' x).card : ℝ)
          ≤ C₂ * (∏ j : Fin k, ((2 * ⌊B j / (2 : ℝ) ^ (m - 1)⌋₊ + 1 : ℕ) : ℝ)) *
              (∑ j : Fin k, ((2 * ⌊B' j / (2 : ℝ) ^ (m' - 1)⌋₊ + 1 : ℕ) : ℝ)) *
              (max 1 (∑ j : Fin k, (B j + B' j))) ^ (2 * ε) := hN₂ m m' B B' x
        _ ≤ C₂ * ((6 * C_A) ^ k * (2 : ℝ) ^ ((k : ℝ) * (u : ℝ)) *
              (2 : ℝ) ^ ((k : ℝ) * (β - 1) * (m : ℝ))) *
            (((k : ℝ) * (6 * C_A)) * (2 : ℝ) ^ (u' : ℝ) * (2 : ℝ) ^ ((β - 1) * (m' : ℝ))) *
            ((2 * (k : ℝ) * C_A) ^ (2 * ε) * (2 : ℝ) ^ (2 * ε * ((u : ℝ) + (u' : ℝ))) *
              (2 : ℝ) ^ (2 * β * ε * (m' : ℝ))) := by gcongr
        _ = M₂ := by
            dsimp only [M₂]
            rw [Real.rpow_add two_pos, Real.rpow_add two_pos,
              Real.rpow_add two_pos, Real.rpow_add two_pos]; ring
  have hQ_rpow : Q ^ ((k : ℝ) - s) =
      (2 * C_A) ^ ((k : ℝ) - s) * (2 : ℝ) ^ (((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ))) *
        (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ)) := by
    dsimp only [Q]
    rw [rpow_prod3 (by positivity), Nat.cast_add]
  have hμ_sum : ∑ x ∈ (freqBox k Q).erase 0, ‖measureFourierCoeff μ x‖ ≤
      C_μ * (2 * C_A) ^ ((k : ℝ) - s) * (2 : ℝ) ^ (((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ))) *
        (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ)) := by
    have hsub : ∑ x ∈ (freqBox k Q).erase 0, ‖measureFourierCoeff μ x‖ ≤
        ∑ x ∈ freqBox k Q, ‖measureFourierCoeff μ x‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ norm_nonneg _
    have hbox := hμ_box Q hQ_ge1
    rw [hQ_rpow] at hbox
    exact hsub.trans (hbox.trans_eq (by ring))
  have hsum_split : ∑ x ∈ (freqBox k Q).erase 0,
      ‖measureFourierCoeff μ x‖ * ((vtpSolutions m m' B B' x).card : ℝ) ≤
      (∑ x ∈ (freqBox k Q).erase 0, ‖measureFourierCoeff μ x‖) * (M₁ + M₂) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hcard_bound x hx) (norm_nonneg _)
  have hhalf_eq : ((2 : ℝ)⁻¹) ^ u * ((2 : ℝ)⁻¹) ^ u' = (2 : ℝ) ^ (-((u : ℝ) + (u' : ℝ))) := by
    rw [← Real.rpow_natCast (2 : ℝ)⁻¹ u, ← Real.rpow_natCast (2 : ℝ)⁻¹ u',
      Real.inv_rpow two_pos.le, Real.inv_rpow two_pos.le,
      ← Real.rpow_neg two_pos.le, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
    congr 1; ring
  have hterm1 : (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ)))) *
      (C_μ * (2 * C_A) ^ ((k : ℝ) - s) * (2 : ℝ) ^ (((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ))) *
        (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ)) * M₁) ≤
      K₁ * ((2 : ℝ)⁻¹) ^ u * ((2 : ℝ)⁻¹) ^ u' *
        (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
    have hu_exp : -(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ))) +
        ((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ)) + ((1 + ε) * (u : ℝ) + ε * (u' : ℝ)) ≤
        -((u : ℝ) + (u' : ℝ)) := by
      have hlin := exp_lin_le
        (c₁ := -((k + 5 : ℕ) : ℝ) + ((k : ℝ) - s) + (1 + ε))
        (c₂ := -((k + 5 : ℕ) : ℝ) + ((k : ℝ) - s) + ε)
        (by push_cast; linarith) (by push_cast; linarith)
        (Nat.cast_nonneg u) (Nat.cast_nonneg u')
      linarith
    have hm_exp : β * ((k : ℝ) - s) * (m' : ℝ) + (β * (1 + ε) * (m : ℝ) + β * ε * (m' : ℝ)) ≤
        (m : ℝ) + (m' : ℝ) + -δ * (m' : ℝ) := by
      have hpos : 0 ≤ β * (1 + ε) - 1 := by
        have h1 : 1 * 1 ≤ β * (1 + ε) := mul_le_mul hβ_gt1.le (by linarith) zero_le_one hβ_pos.le
        linarith
      have hstep : (β * (1 + ε) - 1) * (m : ℝ) ≤ (β * (1 + ε) - 1) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_left hm_le_m' hpos
      have hcoef : (β * (1 + ε) - 1 + β * ε + β * ((k : ℝ) - s)) * (m' : ℝ) ≤
          (1 - δ) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp only [β]; linarith) (Nat.cast_nonneg m')
      linarith
    have hpow_u := Real.rpow_le_rpow_of_exponent_le one_le_two hu_exp
    have hpow_m := Real.rpow_le_rpow_of_exponent_le one_le_two hm_exp
    have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
    have hru : (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ)))) *
        (2 : ℝ) ^ (((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ))) *
        (2 : ℝ) ^ ((1 + ε) * (u : ℝ) + ε * (u' : ℝ)) =
        (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ))) +
          ((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ)) + ((1 + ε) * (u : ℝ) + ε * (u' : ℝ))) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    have hrm : (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ)) *
        (2 : ℝ) ^ (β * (1 + ε) * (m : ℝ) + β * ε * (m' : ℝ)) =
        (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ) +
          (β * (1 + ε) * (m : ℝ) + β * ε * (m' : ℝ))) := by
      rw [← Real.rpow_add two_pos]
    calc _ = K₁ *
            (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ))) +
              ((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ)) + ((1 + ε) * (u : ℝ) + ε * (u' : ℝ))) *
            (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ) +
              (β * (1 + ε) * (m : ℝ) + β * ε * (m' : ℝ))) := by
          dsimp only [K₁, M₁]; rw [← hru, ← hrm]; ring
      _ ≤ K₁ * (2 : ℝ) ^ (-((u : ℝ) + (u' : ℝ))) *
            (2 : ℝ) ^ ((m : ℝ) + (m' : ℝ) + -δ * (m' : ℝ)) := by gcongr
      _ = _ := by rw [← hhalf_eq, Real.rpow_add two_pos, Real.rpow_add two_pos]; ring
  have hterm2 : (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ)))) *
      (C_μ * (2 * C_A) ^ ((k : ℝ) - s) * (2 : ℝ) ^ (((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ))) *
        (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ)) * M₂) ≤
      K₂ * ((2 : ℝ)⁻¹) ^ u * ((2 : ℝ)⁻¹) ^ u' *
        (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
    have hu_exp : -(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ))) +
        ((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ)) +
        ((k : ℝ) * (u : ℝ) + (u' : ℝ) + 2 * ε * ((u : ℝ) + (u' : ℝ))) ≤
        -((u : ℝ) + (u' : ℝ)) := by
      have hlin := exp_lin_le
        (c₁ := -((k + 5 : ℕ) : ℝ) + ((k : ℝ) - s) + (k : ℝ) + 2 * ε)
        (c₂ := -((k + 5 : ℕ) : ℝ) + ((k : ℝ) - s) + 1 + 2 * ε)
        (by push_cast; linarith) (by push_cast; linarith)
        (Nat.cast_nonneg u) (Nat.cast_nonneg u')
      linarith
    have hm_exp : β * ((k : ℝ) - s) * (m' : ℝ) +
        ((k : ℝ) * (β - 1) * (m : ℝ) + (β - 1) * (m' : ℝ) + 2 * β * ε * (m' : ℝ)) ≤
        (m : ℝ) + (m' : ℝ) + -δ * (m' : ℝ) := by
      have hkβ : (k : ℝ) * (β - 1) = 1 + ((k : ℝ) + 1) * τ := by
        dsimp only [β]; field_simp [hk_pos.ne']; ring
      have hstep : (((k : ℝ) + 1) * τ) * (m : ℝ) ≤ (((k : ℝ) + 1) * τ) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_left hm_le_m' (by positivity)
      have hβ1 : β - 1 = (1 + τ) / (k : ℝ) + τ := by dsimp only [β]; ring
      have hcoef : (((k : ℝ) + 1) * τ + (β - 1) + 2 * β * ε + β * ((k : ℝ) - s)) * (m' : ℝ) ≤
          (1 - δ) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_right (by rw [hβ1]; dsimp only [β]; linarith) (Nat.cast_nonneg m')
      rw [hkβ]; linarith
    have hpow_u := Real.rpow_le_rpow_of_exponent_le one_le_two hu_exp
    have hpow_m := Real.rpow_le_rpow_of_exponent_le one_le_two hm_exp
    have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂]; positivity
    have hru : (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ)))) *
        (2 : ℝ) ^ (((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ))) *
        (2 : ℝ) ^ ((k : ℝ) * (u : ℝ) + (u' : ℝ) + 2 * ε * ((u : ℝ) + (u' : ℝ))) =
        (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ))) +
          ((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ)) +
          ((k : ℝ) * (u : ℝ) + (u' : ℝ) + 2 * ε * ((u : ℝ) + (u' : ℝ)))) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    have hrm : (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ)) *
        (2 : ℝ) ^ ((k : ℝ) * (β - 1) * (m : ℝ) + (β - 1) * (m' : ℝ) + 2 * β * ε * (m' : ℝ)) =
        (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ) +
          ((k : ℝ) * (β - 1) * (m : ℝ) + (β - 1) * (m' : ℝ) + 2 * β * ε * (m' : ℝ))) := by
      rw [← Real.rpow_add two_pos]
    calc _ = K₂ *
            (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ))) +
              ((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ)) +
              ((k : ℝ) * (u : ℝ) + (u' : ℝ) + 2 * ε * ((u : ℝ) + (u' : ℝ)))) *
            (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ) +
              ((k : ℝ) * (β - 1) * (m : ℝ) + (β - 1) * (m' : ℝ) + 2 * β * ε * (m' : ℝ))) := by
          dsimp only [K₂, M₂]; rw [← hru, ← hrm]; ring
      _ ≤ K₂ * (2 : ℝ) ^ (-((u : ℝ) + (u' : ℝ))) *
            (2 : ℝ) ^ ((m : ℝ) + (m' : ℝ) + -δ * (m' : ℝ)) := by gcongr
      _ = _ := by rw [← hhalf_eq, Real.rpow_add two_pos, Real.rpow_add two_pos]; ring
  have hM_nn : 0 ≤ M₁ + M₂ := by dsimp only [M₁, M₂]; positivity
  calc (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ)))) *
        ∑ x ∈ (freqBox k Q).erase 0,
          ‖measureFourierCoeff μ x‖ * ((vtpSolutions m m' B B' x).card : ℝ)
      ≤ (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ)))) *
          ((∑ x ∈ (freqBox k Q).erase 0, ‖measureFourierCoeff μ x‖) * (M₁ + M₂)) :=
        mul_le_mul_of_nonneg_left hsum_split (by positivity)
    _ ≤ (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ)))) *
          ((C_μ * (2 * C_A) ^ ((k : ℝ) - s) * (2 : ℝ) ^ (((k : ℝ) - s) * ((u : ℝ) + (u' : ℝ))) *
            (2 : ℝ) ^ (β * ((k : ℝ) - s) * (m' : ℝ))) * (M₁ + M₂)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_sum hM_nn) (by positivity)
    _ = _ + _ := by ring
    _ ≤ _ + _ := add_le_add hterm1 hterm2
    _ = (K₁ + K₂) * ((2 : ℝ)⁻¹) ^ u * ((2 : ℝ)⁻¹) ^ u' *
          (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by ring

end Papers.arxiv_2412_12070
