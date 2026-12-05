module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2406_03972.MainTheorems
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Application: Adiabatic Grover Search (Section 4.1 & Appendix C.1)

This module formalizes Section 4.1 (`main.tex:367-402`) and Appendix C.1 (`main.tex:613-658`) of
Cunningham and Roland (`arXiv:2406.03972`): the adiabatic Grover Hamiltonian `H(s)`, exact
four-eigenvalue spectral decomposition, 2D invariant subspace reduction, gap `Δ(s)`, derivative
bound `|Δ'(s)| ≤ 2`, **Lemma 9**, and constant-rate
`O(√(N/M) log(N/M))` and adaptive-rate `O(√(N/M))` complexity corollaries.

## Main definitions

* `Papers.arxiv_2406_03972.groverGap`: Grover spectral gap `√(1 - 4(1 - r)s(1 - s))`.
* `Papers.arxiv_2406_03972.groverHam`: `N`-dimensional Grover interpolation Hamiltonian.
* `Papers.arxiv_2406_03972.groverHam2D`: Reduced 2D Grover Hamiltonian on `span{|m⟩, |m⊥⟩}`.

## Main results

* `Papers.arxiv_2406_03972.lemma_GroverLemma_gt_one`, `lemma_GroverLemma_one`,
  `lemma_GroverLemma_isBigO` (Lemma 9).
* `Papers.arxiv_2406_03972.grover_constantRate_complexity`, `grover_adaptiveRate_complexity`.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators
open MeasureTheory Filter Topology

namespace Papers.arxiv_2406_03972

/-! ### Helper lemmas for elementary `rpow` and `1/u` integrals -/

section IntegralHelpers

private lemma integral_one_div_rpow_le {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 1 < p) :
    ∫ u in a..b, 1 / u ^ p ≤ (1 / (p - 1)) * a ^ (1 - p) := by
  have hcongr : ∀ u ∈ Set.uIcc a b, 1 / u ^ p = u ^ (-p) := fun u _ => by
    rw [one_div, Real.rpow_neg (by
      rw [Set.uIcc_of_le hab] at *; exact le_trans (le_of_lt ha) ‹u ∈ Set.Icc a b›.1)]
  rw [intervalIntegral.integral_congr hcongr]
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.mem_Icc]; intro h; linarith
  have hne : (-p : ℝ) ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hne, h0_not_mem⟩)]
  have hneg : -p + 1 = -(p - 1) := by ring
  have hpos_b : 0 ≤ b ^ (1 - p) := Real.rpow_nonneg (le_trans (le_of_lt ha) hab) _
  have hpos_den : 0 < p - 1 := sub_pos.mpr hp
  calc
    (b ^ (-p + 1) - a ^ (-p + 1)) / (-p + 1)
        = (a ^ (1 - p) - b ^ (1 - p)) / (p - 1) := by
          rw [show -p + 1 = 1 - p by ring, show (1 - p : ℝ) = -(p - 1) by ring, div_neg,
            ← neg_div, neg_sub]
    _ ≤ a ^ (1 - p) / (p - 1) := by
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos_den)
    _ = (1 / (p - 1)) * a ^ (1 - p) := by ring

private lemma integral_one_div_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (1 : ℝ) / u = Real.log (b / a) := by
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.mem_Icc]; intro h; linarith
  simp_rw [one_div]
  exact integral_inv h0_not_mem

private lemma contDiffOn_linear_interp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ H₁ : Matrix ι ι ℂ) :
    ContDiffOn ℝ 2 (fun s : ℝ => ((1 - s : ℝ) : ℂ) • H₀ + (s : ℂ) • H₁) (Set.Icc (0 : ℝ) 1) := by
  have h1 : ContDiff ℝ 2 (fun s : ℝ => (1 - s : ℝ) • H₀ + s • H₁) := by
    have ha : ContDiff ℝ 2 (fun s : ℝ => (1 - s : ℝ)) := contDiff_const.sub contDiff_id
    have hb : ContDiff ℝ 2 (fun s : ℝ => s) := contDiff_id
    exact (ha.smul contDiff_const).add (hb.smul contDiff_const)
  have heq : (fun s : ℝ => ((1 - s : ℝ) : ℂ) • H₀ + (s : ℂ) • H₁) =
      fun s : ℝ => (1 - s : ℝ) • H₀ + s • H₁ := by
    funext s; ext i j; simp [Complex.real_smul]
  rw [heq]
  exact h1.contDiffOn

private lemma pathDeriv_linear_interp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ H₁ : Matrix ι ι ℂ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pathDeriv (fun t : ℝ => ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁) s = H₁ - H₀ := by
  have heq : (fun t : ℝ => ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁) =
      fun t : ℝ => (1 - t : ℝ) • H₀ + t • H₁ := by
    funext t; ext i j; simp [Complex.real_smul]
  rw [heq]
  have hd1 : HasDerivAt (fun t : ℝ => (1 - t : ℝ) • H₀) ((0 - 1 : ℝ) • H₀) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const H₀
  have hd2 : HasDerivAt (fun t : ℝ => t • H₁) ((1 : ℝ) • H₁) s :=
    (hasDerivAt_id s).smul_const H₁
  have hd : HasDerivAt (fun t : ℝ => (1 - t : ℝ) • H₀ + t • H₁) (H₁ - H₀) s := by
    convert hd1.add hd2 using 1
    simp [sub_eq_add_neg, add_comm]
  exact pathDeriv_eq_of_hasDerivAt hs hd

private lemma pathDeriv₂_linear_interp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ H₁ : Matrix ι ι ℂ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pathDeriv₂ (fun t : ℝ => ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁) s = 0 := by
  have hd : HasDerivWithinAt
      (pathDeriv (fun t : ℝ => ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁)) 0 (Set.Icc (0 : ℝ) 1) s :=
    (hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) (H₁ - H₀)).congr
      (fun t ht => pathDeriv_linear_interp H₀ H₁ ht) (pathDeriv_linear_interp H₀ H₁ hs)
  exact pathDeriv₂_eq_of_hasDerivWithinAt hs hd

end IntegralHelpers

/-! ### Section 4.1 & Appendix C.1: Grover Search -/

section GroverSearch

/-- Spectral gap of the adiabatic Grover Hamiltonian (`main.tex:380`, `\eqref{eq:GroverGap}`):
`Δ(s) = √(1 - 4(1 - r) s (1 - s))` where `r = M / N ∈ (0, 1]`. -/
@[expose] public noncomputable def groverGap (r s : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * (1 - r) * s * (1 - s))

/-- At `s = 0`, `groverGap r 0 = 1`. -/
public lemma groverGap_zero (r : ℝ) : groverGap r 0 = 1 := by
  simp [groverGap]

/-- Exact square identity `1 - 4(1 - r)s(1 - s) = r + 4(1 - r)(s - 1/2)²`. -/
private lemma groverGap_radicand_eq (r s : ℝ) :
    1 - 4 * (1 - r) * s * (1 - s) = r + 4 * (1 - r) * (s - 1 / 2) ^ 2 := by
  ring

/-- `groverGap r s ≥ √r` for all `r ≤ 1` and `s : ℝ`. -/
public lemma groverGap_ge_sqrt {r : ℝ} (hr1 : r ≤ 1) (s : ℝ) :
    Real.sqrt r ≤ groverGap r s := by
  unfold groverGap
  rw [groverGap_radicand_eq]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s - 1 / 2)])

/-- Minimum of `groverGap r` is attained at `s = 1 / 2`. -/
public lemma groverGap_half (r : ℝ) : groverGap r (1 / 2) = Real.sqrt r := by
  unfold groverGap
  rw [groverGap_radicand_eq]
  ring_nf

/-- `groverGap r s ≤ 1` for `r ≤ 1` and `s ∈ [0, 1]`. -/
public lemma groverGap_le_one {r s : ℝ} (hr1 : r ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    groverGap r s ≤ 1 := by
  unfold groverGap
  rw [Real.sqrt_le_one]
  have h1 : 0 ≤ 4 * (1 - r) * s * (1 - s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hs.1) (by linarith [hs.2])
  linarith

/-- Symmetry `groverGap r (1 - s) = groverGap r s`. -/
public lemma groverGap_symm (r s : ℝ) : groverGap r (1 - s) = groverGap r s := by
  unfold groverGap; congr 1; ring

/-- Continuity of `groverGap r` on `ℝ`. -/
public lemma groverGap_continuous (r : ℝ) : Continuous (groverGap r) := by
  unfold groverGap
  fun_prop

/-- Exact derivative of `groverGap r` (`main.tex:398`) and bound `|Δ'(s)| ≤ 2` (`main.tex:401`). -/
public lemma groverGap_hasDerivAt {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (s : ℝ) :
    HasDerivAt (groverGap r) (4 * (1 - r) * (s - 1 / 2) / groverGap r s) s := by
  have hrad_pos : 0 < 1 - 4 * (1 - r) * s * (1 - s) := by
    rw [groverGap_radicand_eq]; nlinarith [sq_nonneg (s - 1 / 2)]
  have hg : HasDerivAt (fun t : ℝ => 1 - 4 * (1 - r) * t * (1 - t))
      (8 * (1 - r) * (s - 1 / 2)) s := by
    have h1 : (fun t : ℝ => 1 - 4 * (1 - r) * t * (1 - t)) =
        fun t : ℝ => r + 4 * (1 - r) * (t - 1 / 2) ^ 2 := funext (groverGap_radicand_eq r)
    rw [h1]
    have hd : HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 2) (2 * (s - 1 / 2)) s := by
      have h0 : HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 2)
          ((2 : ℕ) * (s - 1 / 2) ^ (2 - 1) * 1) s :=
        ((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).pow 2
      simpa using h0
    have h2 := (hasDerivAt_const s r).add (hd.const_mul (4 * (1 - r)))
    convert h2 using 1
    ring
  have hsq := hg.sqrt (ne_of_gt hrad_pos)
  unfold groverGap
  convert hsq using 1
  ring

/-- Derivative bound `|Δ'(s)| ≤ 2` for `groverGap r` (`main.tex:397-401`). -/
public theorem groverGap_deriv_abs_le_two {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |pathDeriv (groverGap r) s| ≤ 2 := by
  have hd : pathDeriv (groverGap r) s = 4 * (1 - r) * (s - 1 / 2) / groverGap r s :=
    (groverGap_hasDerivAt hr0 hr1 s).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num) s hs)
  rw [hd]
  have hΔ_pos : 0 < groverGap r s :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hr0) (groverGap_ge_sqrt hr1 s)
  rw [abs_div, abs_of_pos hΔ_pos, div_le_iff₀ hΔ_pos]
  have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have h1r_le1 : 1 - r ≤ 1 := by linarith
  have hsq : (4 * (1 - r) * (s - 1 / 2)) ^ 2 ≤ (2 * groverGap r s) ^ 2 := by
    have hΔsq : groverGap r s ^ 2 = r + 4 * (1 - r) * (s - 1 / 2) ^ 2 := by
      unfold groverGap
      rw [groverGap_radicand_eq, Real.sq_sqrt (by nlinarith [sq_nonneg (s - 1 / 2)])]
    have h1r_sq : (1 - r) ^ 2 ≤ 1 - r := by nlinarith
    calc
      (4 * (1 - r) * (s - 1 / 2)) ^ 2
          = 4 * (4 * (1 - r) ^ 2 * (s - 1 / 2) ^ 2) := by ring
      _ ≤ 4 * (4 * (1 - r) * (s - 1 / 2) ^ 2) := by
            have := sq_nonneg (s - 1 / 2); nlinarith
      _ ≤ 4 * (r + 4 * (1 - r) * (s - 1 / 2) ^ 2) := by linarith
      _ = (2 * groverGap r s) ^ 2 := by rw [← hΔsq]; ring
  nlinarith [sq_abs (4 * (1 - r) * (s - 1 / 2)), abs_nonneg (4 * (1 - r) * (s - 1 / 2)),
    le_of_lt hΔ_pos]

/-- **Lemma 9 (`p > 1` case)** (`\label{lemma:GroverLemma}`, `main.tex:383-387, 620-658`):
For all `p > 1` and `r = M / N ∈ (0, 1]`,
`∫₀¹ Δ(s)^{-p} ds ≤ (2 + 2 / (p - 1)) * (√r)^{1 - p} = (2 + 2 / (p - 1)) * √(1 / r)^{p - 1}`. -/
public theorem lemma_GroverLemma_gt_one {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hp : 1 < p) :
    ∫ s in (0 : ℝ)..1, 1 / groverGap r s ^ p ≤ (2 + 2 / (p - 1)) * (Real.sqrt r) ^ (1 - p) := by
  have hΔ_pos : ∀ s : ℝ, 0 < groverGap r s := fun s =>
    lt_of_lt_of_le (Real.sqrt_pos.mpr hr0) (groverGap_ge_sqrt hr1 s)
  have hf_cont : Continuous (fun s : ℝ => 1 / groverGap r s ^ p) :=
    continuous_const.div ((groverGap_continuous r).rpow_const fun s => Or.inl (ne_of_gt (hΔ_pos s)))
      fun s => ne_of_gt (Real.rpow_pos_of_pos (hΔ_pos s) _)
  -- Fold `[0, 1]` to `2 * ∫₀^{1/2}` by symmetry about `1/2`
  have hfold : ∫ s in (0 : ℝ)..1, 1 / groverGap r s ^ p =
      2 * ∫ u in (0 : ℝ)..(1 / 2), 1 / groverGap r (1 / 2 - u) ^ p := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 2))
      (hf_cont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
    have h2 : ∫ s in (1 / 2 : ℝ)..1, 1 / groverGap r s ^ p =
        ∫ s in (0 : ℝ)..(1 / 2), 1 / groverGap r s ^ p := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun s => 1 / groverGap r s ^ p) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
      have hcongr : ∀ s : ℝ, 1 / groverGap r (1 - s) ^ p = 1 / groverGap r s ^ p := fun s => by
        rw [groverGap_symm]
      simp_rw [hcongr] at hcomp
      rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
      exact hcomp
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun s => 1 / groverGap r s ^ p) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    rw [sub_self, sub_zero] at hsub
    linarith
  rw [hfold]
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  by_cases hr4 : r ≤ 1 / 4
  · have hsqrt_le : Real.sqrt r ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hg_cont : Continuous (fun u : ℝ => 1 / groverGap r (1 / 2 - u) ^ p) :=
      hf_cont.comp (continuous_const.sub continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (Real.sqrt r))
      (hg_cont.intervalIntegrable (Real.sqrt r) (1 / 2))]
    -- First piece `[0, √r]`: integrand `≤ (√r)^{-p}`
    have hI1 : ∫ u in (0 : ℝ)..(Real.sqrt r), 1 / groverGap r (1 / 2 - u) ^ p ≤
        (Real.sqrt r) ^ (1 - p) := by
      calc
        ∫ u in (0 : ℝ)..(Real.sqrt r), 1 / groverGap r (1 / 2 - u) ^ p
            ≤ ∫ _ in (0 : ℝ)..(Real.sqrt r), 1 / (Real.sqrt r) ^ p := by
              refine intervalIntegral.integral_mono_on (le_of_lt hsqrt_pos)
                (hg_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) ?_
              intro u _
              refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hsqrt_pos _) ?_
              exact Real.rpow_le_rpow (le_of_lt hsqrt_pos) (groverGap_ge_sqrt hr1 _) (by linarith)
        _ = Real.sqrt r * (1 / (Real.sqrt r) ^ p) := by simp
        _ = (Real.sqrt r) ^ (1 - p) := by
              rw [mul_one_div]
              calc
                Real.sqrt r / (Real.sqrt r) ^ p = (Real.sqrt r) ^ (1 : ℝ) / (Real.sqrt r) ^ p := by
                  rw [Real.rpow_one]
                _ = (Real.sqrt r) ^ (1 - p) := (Real.rpow_sub hsqrt_pos 1 p).symm
    -- Second piece `[√r, 1/2]`: `4(1 - r) ≥ 3 ≥ 1`, so `groverGap r (1/2 - u) ≥ u`
    have hI2 : ∫ u in (Real.sqrt r)..(1 / 2), 1 / groverGap r (1 / 2 - u) ^ p ≤
        (1 / (p - 1)) * (Real.sqrt r) ^ (1 - p) := by
      have hu_cont : ContinuousOn (fun u : ℝ => 1 / u ^ p) (Set.Icc (Real.sqrt r) (1 / 2)) :=
        continuousOn_const.div
          (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le hsqrt_pos hu.1)))
          fun u hu => ne_of_gt (Real.rpow_pos_of_pos (lt_of_lt_of_le hsqrt_pos hu.1) _)
      calc
        ∫ u in (Real.sqrt r)..(1 / 2), 1 / groverGap r (1 / 2 - u) ^ p
            ≤ ∫ u in (Real.sqrt r)..(1 / 2), 1 / u ^ p := by
              refine intervalIntegral.integral_mono_on hsqrt_le
                (hg_cont.intervalIntegrable _ _)
                ((hu_cont.mono (by rw [Set.uIcc_of_le hsqrt_le])).intervalIntegrable) ?_
              intro u hu
              have hu_pos : 0 < u := lt_of_lt_of_le hsqrt_pos hu.1
              have hge : u ≤ groverGap r (1 / 2 - u) := by
                unfold groverGap
                rw [groverGap_radicand_eq]
                have hrad : u ^ 2 ≤ r + 4 * (1 - r) * (1 / 2 - u - 1 / 2) ^ 2 := by
                  have hsub : (1 / 2 - u - 1 / 2) ^ 2 = u ^ 2 := by ring
                  rw [hsub]; nlinarith [sq_nonneg u]
                calc
                  u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
                  _ ≤ Real.sqrt (r + 4 * (1 - r) * (1 / 2 - u - 1 / 2) ^ 2) :=
                        Real.sqrt_le_sqrt hrad
              refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu_pos _) ?_
              exact Real.rpow_le_rpow (le_of_lt hu_pos) hge (by linarith)
        _ ≤ (1 / (p - 1)) * (Real.sqrt r) ^ (1 - p) :=
              integral_one_div_rpow_le hsqrt_pos hsqrt_le hp
    have hrew : (2 + 2 / (p - 1)) * (Real.sqrt r) ^ (1 - p) =
        2 * ((Real.sqrt r) ^ (1 - p) + (1 / (p - 1)) * (Real.sqrt r) ^ (1 - p)) := by ring
    linarith
  · -- Large `r > 1/4`: `√r > 1/2`, so `Δ^{-p} ≤ (√r)^{-p} = (√r)^{-1} (√r)^{1-p} ≤ 2 (√r)^{1-p}`
    have hsqrt_gt : 1 / 2 < Real.sqrt r := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hg_cont : Continuous (fun u : ℝ => 1 / groverGap r (1 / 2 - u) ^ p) :=
      hf_cont.comp (continuous_const.sub continuous_id)
    have hI : ∫ u in (0 : ℝ)..(1 / 2), 1 / groverGap r (1 / 2 - u) ^ p ≤
        (1 / 2) * (1 / (Real.sqrt r) ^ p) := by
      calc
        ∫ u in (0 : ℝ)..(1 / 2), 1 / groverGap r (1 / 2 - u) ^ p
            ≤ ∫ _ in (0 : ℝ)..(1 / 2), 1 / (Real.sqrt r) ^ p := by
              refine intervalIntegral.integral_mono_on (by norm_num)
                (hg_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) ?_
              intro u _
              refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hsqrt_pos _) ?_
              exact Real.rpow_le_rpow (le_of_lt hsqrt_pos) (groverGap_ge_sqrt hr1 _) (by linarith)
        _ = (1 / 2) * (1 / (Real.sqrt r) ^ p) := by simp
    have hpow : 1 / (Real.sqrt r) ^ p ≤ 2 * (Real.sqrt r) ^ (1 - p) := by
      have hsplit : 1 / (Real.sqrt r) ^ p = (Real.sqrt r)⁻¹ * (Real.sqrt r) ^ (1 - p) := by
        rw [one_div, ← Real.rpow_neg (le_of_lt hsqrt_pos), ← Real.rpow_neg_one,
          ← Real.rpow_add hsqrt_pos]
        congr 1; ring
      rw [hsplit]
      have hinv : (Real.sqrt r)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hsqrt_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (le_of_lt hsqrt_pos) _)
    have hterm_nn : 0 ≤ (2 / (p - 1)) * (Real.sqrt r) ^ (1 - p) :=
      mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr (le_of_lt hp)))
        (Real.rpow_nonneg (le_of_lt hsqrt_pos) _)
    linarith

/-- **Lemma 9 (`p = 1` case)** (`\label{lemma:GroverLemma}`, `main.tex:388-391, 625-628`):
For all `r = M / N ∈ (0, 1]`, `∫₀¹ Δ(s)⁻¹ ds ≤ 2 + log(1 / r)`. -/
public theorem lemma_GroverLemma_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ s in (0 : ℝ)..1, 1 / groverGap r s ≤ 2 + Real.log (1 / r) := by
  have hΔ_pos : ∀ s : ℝ, 0 < groverGap r s := fun s =>
    lt_of_lt_of_le (Real.sqrt_pos.mpr hr0) (groverGap_ge_sqrt hr1 s)
  have hf_cont : Continuous (fun s : ℝ => 1 / groverGap r s) :=
    continuous_const.div (groverGap_continuous r) fun s => ne_of_gt (hΔ_pos s)
  have hfold : ∫ s in (0 : ℝ)..1, 1 / groverGap r s =
      2 * ∫ u in (0 : ℝ)..(1 / 2), 1 / groverGap r (1 / 2 - u) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 2))
      (hf_cont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
    have h2 : ∫ s in (1 / 2 : ℝ)..1, 1 / groverGap r s =
        ∫ s in (0 : ℝ)..(1 / 2), 1 / groverGap r s := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun s => 1 / groverGap r s) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
      have hcongr : ∀ s : ℝ, 1 / groverGap r (1 - s) = 1 / groverGap r s := fun s => by
        rw [groverGap_symm]
      simp_rw [hcongr] at hcomp
      rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
      exact hcomp
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun s => 1 / groverGap r s) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    rw [sub_self, sub_zero] at hsub
    linarith
  rw [hfold]
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr0).mpr hr1)
  by_cases hr4 : r ≤ 1 / 4
  · have hsqrt_le : Real.sqrt r ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hg_cont : Continuous (fun u : ℝ => 1 / groverGap r (1 / 2 - u)) :=
      hf_cont.comp (continuous_const.sub continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (Real.sqrt r))
      (hg_cont.intervalIntegrable (Real.sqrt r) (1 / 2))]
    have hI1 : ∫ u in (0 : ℝ)..(Real.sqrt r), 1 / groverGap r (1 / 2 - u) ≤ 1 := by
      calc
        ∫ u in (0 : ℝ)..(Real.sqrt r), 1 / groverGap r (1 / 2 - u)
            ≤ ∫ _ in (0 : ℝ)..(Real.sqrt r), 1 / Real.sqrt r := by
              refine intervalIntegral.integral_mono_on (le_of_lt hsqrt_pos)
                (hg_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) ?_
              intro u _
              exact one_div_le_one_div_of_le hsqrt_pos (groverGap_ge_sqrt hr1 _)
        _ = 1 := by simp [mul_inv_cancel₀ (ne_of_gt hsqrt_pos)]
    have hI2 : ∫ u in (Real.sqrt r)..(1 / 2), 1 / groverGap r (1 / 2 - u) ≤
        (1 / 2) * Real.log (1 / r) := by
      have hu_cont : ContinuousOn (fun u : ℝ => 1 / u) (Set.Icc (Real.sqrt r) (1 / 2)) :=
        continuousOn_const.div continuousOn_id
          fun u hu => ne_of_gt (lt_of_lt_of_le hsqrt_pos hu.1)
      calc
        ∫ u in (Real.sqrt r)..(1 / 2), 1 / groverGap r (1 / 2 - u)
            ≤ ∫ u in (Real.sqrt r)..(1 / 2), 1 / u := by
              refine intervalIntegral.integral_mono_on hsqrt_le
                (hg_cont.intervalIntegrable _ _)
                ((hu_cont.mono (by rw [Set.uIcc_of_le hsqrt_le])).intervalIntegrable) ?_
              intro u hu
              have hu_pos : 0 < u := lt_of_lt_of_le hsqrt_pos hu.1
              have hge : u ≤ groverGap r (1 / 2 - u) := by
                unfold groverGap
                rw [groverGap_radicand_eq]
                have hrad : u ^ 2 ≤ r + 4 * (1 - r) * (1 / 2 - u - 1 / 2) ^ 2 := by
                  have hsub : (1 / 2 - u - 1 / 2) ^ 2 = u ^ 2 := by ring
                  rw [hsub]; nlinarith [sq_nonneg u]
                calc
                  u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
                  _ ≤ Real.sqrt (r + 4 * (1 - r) * (1 / 2 - u - 1 / 2) ^ 2) :=
                        Real.sqrt_le_sqrt hrad
              exact one_div_le_one_div_of_le hu_pos hge
        _ = Real.log ((1 / 2) / Real.sqrt r) := integral_one_div_eq_log hsqrt_pos hsqrt_le
        _ ≤ Real.log (1 / Real.sqrt r) :=
              Real.log_le_log (div_pos (by norm_num) hsqrt_pos)
                (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hsqrt_pos))
        _ = (1 / 2) * Real.log (1 / r) := by
              rw [Real.log_div one_ne_zero (ne_of_gt hsqrt_pos), Real.log_div one_ne_zero
                (ne_of_gt hr0), Real.log_sqrt (le_of_lt hr0), Real.log_one]; ring
    linarith
  · have hsqrt_gt : 1 / 2 < Real.sqrt r := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hg_cont : Continuous (fun u : ℝ => 1 / groverGap r (1 / 2 - u)) :=
      hf_cont.comp (continuous_const.sub continuous_id)
    have hI : ∫ u in (0 : ℝ)..(1 / 2), 1 / groverGap r (1 / 2 - u) ≤
        (1 / 2) * (1 / Real.sqrt r) := by
      calc
        ∫ u in (0 : ℝ)..(1 / 2), 1 / groverGap r (1 / 2 - u)
            ≤ ∫ _ in (0 : ℝ)..(1 / 2), 1 / Real.sqrt r := by
              refine intervalIntegral.integral_mono_on (by norm_num)
                (hg_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) ?_
              intro u _
              exact one_div_le_one_div_of_le hsqrt_pos (groverGap_ge_sqrt hr1 _)
        _ = (1 / 2) * (1 / Real.sqrt r) := by simp
    have hinv : 1 / Real.sqrt r ≤ 2 := by
      rw [div_le_iff₀ hsqrt_pos]; linarith
    linarith

/-- Asymptotic `IsBigO` formulation of **Lemma 9** as `x = N / M → ∞` (`main.tex:386, 390`). -/
public theorem lemma_GroverLemma_isBigO :
    (∀ p : ℝ, 1 < p →
      (fun x : ℝ => ∫ s in (0 : ℝ)..1, 1 / groverGap x⁻¹ s ^ p) =O[atTop]
        fun x : ℝ => (Real.sqrt x) ^ (p - 1)) ∧
    ((fun x : ℝ => ∫ s in (0 : ℝ)..1, 1 / groverGap x⁻¹ s) =O[atTop]
      fun x : ℝ => Real.log x) := by
  constructor
  · intro p hp
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 + 2 / (p - 1), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have hinv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, 1 / groverGap x⁻¹ s ^ p :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ =>
        div_nonneg zero_le_one (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    have hle := lemma_GroverLemma_gt_one hinv_pos hinv_le hp
    have hpow_eq : (Real.sqrt x⁻¹) ^ (1 - p) = (Real.sqrt x) ^ (p - 1) := by
      rw [Real.sqrt_inv, Real.inv_rpow (Real.sqrt_nonneg x), ← Real.rpow_neg (Real.sqrt_nonneg x)]
      congr 1; ring
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg x) _),
      ← hpow_eq]
    exact hle
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hge1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hge1
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have hinv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, 1 / groverGap x⁻¹ s :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ =>
        div_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hle := lemma_GroverLemma_one hinv_pos hinv_le
    rw [one_div, inv_inv] at hle
    have hlog_ge1 : 1 ≤ Real.log x := by
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by linarith)]
    linarith

/-- Uniform superposition ket `|u⟩ = (1 / √N) ∑_i |i⟩` (`main.tex:368`). -/
@[expose] public noncomputable def groverUniformKet (ι : Type*) [Fintype ι] : ι → ℂ :=
  fun _ => ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ)

/-- Initial Grover Hamiltonian `H₀ = 𝟙 - |u⟩⟨u|` (`main.tex:368`). -/
@[expose] public noncomputable def groverH0 (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ :=
  1 - Matrix.vecMulVec (groverUniformKet ι) (star (groverUniformKet ι))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Oracle Grover Hamiltonian `H₁ = 𝟙 - P_ℳ` (`main.tex:368`). -/
@[expose] public def groverH1 (S : Finset ι) : Matrix ι ι ℂ :=
  1 - Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0)

/-- Interpolated Grover Hamiltonian `H(s) = (1 - s) H₀ + s H₁` (`main.tex:368`). -/
@[expose] public noncomputable def groverHam (S : Finset ι) (s : ℝ) : Matrix ι ι ℂ :=
  ((1 - s : ℝ) : ℂ) • groverH0 ι + (s : ℂ) • groverH1 S

/-- Reduced 2D Grover Hamiltonian on `span{|m⟩, |m⊥⟩}` with `r = M / N` (`main.tex:372-376`). -/
@[expose] public noncomputable def groverHam2D (r s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 - s) * (1 - r) : ℝ) : ℂ), ((-(1 - s) * Real.sqrt (r * (1 - r)) : ℝ) : ℂ);
     ((-(1 - s) * Real.sqrt (r * (1 - r)) : ℝ) : ℂ), (((1 - s) * r + s : ℝ) : ℂ)]

/-- Evaluation of `groverHam2D r` at `s = 0`. -/
public lemma groverHam2D_zero (r : ℝ) :
    groverHam2D r 0 =
      !![((1 - r : ℝ) : ℂ), ((-Real.sqrt (r * (1 - r)) : ℝ) : ℂ);
         ((-Real.sqrt (r * (1 - r)) : ℝ) : ℂ), (r : ℂ)] := by
  simp [groverHam2D]

/-- Isometric embedding `V : ℂ² → ℂ^N` sending `e₀ ↦ |m⟩` and `e₁ ↦ |m⊥⟩`. -/
@[expose] public noncomputable def groverSubspaceIsometry (S : Finset ι) :
    Matrix ι (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match j with
    | ⟨0, _⟩ => if i ∈ S then ((1 / Real.sqrt S.card : ℝ) : ℂ) else 0
    | ⟨1, _⟩ => if i ∉ S then ((1 / Real.sqrt ((Fintype.card ι - S.card : ℕ)) : ℝ) : ℂ) else 0

/-- Exact eigenvalue `λ₃ = 1 - s` for marked vectors orthogonal to `|u⟩` (`main.tex:373, 376`). -/
public theorem groverHam_markedOrth_eigenvector (S : Finset ι) (s : ℝ) {v : ι → ℂ}
    (hsupp : ∀ i, i ∉ S → v i = 0) (horth : ∑ i ∈ S, v i = 0) :
    (groverHam S s).mulVec v = ((1 - s : ℝ) : ℂ) • v := by
  have hsum0 : ∑ i : ι, v i = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact horth
    · intro i _ hi; exact hsupp i hi
  rw [groverHam, groverH0, groverH1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  have hinner : ((Matrix.vecMulVec (groverUniformKet ι) (star (groverUniformKet ι))).mulVec v) i =
      0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, groverUniformKet, Pi.star_apply]
    rw [← Finset.mul_sum, hsum0, mul_zero]
  rw [hinner, sub_zero]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, hsupp i hi]

/-- Exact eigenvalue `λ₄ = 1` for unmarked vectors orthogonal to `|u⟩` (`main.tex:374, 376`). -/
public theorem groverHam_unmarkedOrth_eigenvector (S : Finset ι) (s : ℝ) {v : ι → ℂ}
    (hsupp : ∀ i, i ∈ S → v i = 0) (horth : ∑ i ∈ Sᶜ, v i = 0) :
    (groverHam S s).mulVec v = v := by
  have hsum0 : ∑ i : ι, v i = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ Sᶜ)]
    · exact horth
    · intro i _ hi; exact hsupp i (by simpa using hi)
  rw [groverHam, groverH0, groverH1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  have hinner : ((Matrix.vecMulVec (groverUniformKet ι) (star (groverUniformKet ι))).mulVec v) i =
      0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, groverUniformKet, Pi.star_apply]
    rw [← Finset.mul_sum, hsum0, mul_zero]
  rw [hinner, sub_zero]
  by_cases hi : i ∈ S
  · simp [hi, hsupp i hi]
  · simp only [hi, ↓reduceIte, zero_mul, sub_zero]; push_cast; ring

/-- Exact 2D invariant subspace reduction `Vᴴ V = 1` and `H(s) V = V H_{2D}(s)`
(`main.tex:372-376`). -/
public theorem groverHam_subspace_reduction (S : Finset ι)
    (hM0 : 0 < S.card) (hMN : S.card < Fintype.card ι) (s : ℝ) :
    let V := groverSubspaceIsometry S
    let r : ℝ := (S.card : ℝ) / (Fintype.card ι : ℝ)
    Vᴴ * V = 1 ∧ groverHam S s * V = V * groverHam2D r s := by
  dsimp only
  let V := groverSubspaceIsometry S
  let M : ℕ := S.card
  let N : ℕ := Fintype.card ι
  let r : ℝ := (M : ℝ) / (N : ℝ)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM0
  have hNM_pos : (0 : ℝ) < (N - M : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hMN)
  have hN_pos : (0 : ℝ) < N := lt_trans hM_pos (Nat.cast_lt.mpr hMN)
  have hNM_cast : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub (le_of_lt hMN)
  have hcard_compl : Sᶜ.card = N - M := by
    rw [Finset.card_compl]
  have h1r : 1 - r = ((N - M : ℕ) : ℝ) / (N : ℝ) := by
    dsimp only [r]; rw [hNM_cast]; field_simp [ne_of_gt hN_pos]
  have hVV : Vᴴ * V = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> dsimp only
    · simp only [V, groverSubspaceIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply_eq]
      have hterm : ∀ i : ι,
          star (if i ∈ S then ((1 / Real.sqrt M : ℝ) : ℂ) else 0) *
            (if i ∈ S then ((1 / Real.sqrt M : ℝ) : ℂ) else 0) =
          if i ∈ S then ((1 / (M : ℝ) : ℝ) : ℂ) else 0 := fun i => by
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
          congr 1; rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hM_pos)]
        · simp [hi]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      exact_mod_cast mul_one_div_cancel (ne_of_gt hM_pos)
    · simp only [V, groverSubspaceIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply,
        Matrix.one_apply_ne (by decide : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩)]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi]
    · simp only [V, groverSubspaceIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply,
        Matrix.one_apply_ne (by decide : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩)]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi]
    · simp only [V, groverSubspaceIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply_eq]
      have hterm : ∀ i : ι,
          star (if i ∉ S then ((1 / Real.sqrt (N - M : ℕ) : ℝ) : ℂ) else 0) *
            (if i ∉ S then ((1 / Real.sqrt (N - M : ℕ) : ℝ) : ℂ) else 0) =
          if i ∈ Sᶜ then ((1 / ((N - M : ℕ) : ℝ) : ℝ) : ℂ) else 0 := fun i => by
        by_cases hi : i ∈ S
        · simp [hi]
        · simp only [hi, not_false_eq_true, ↓reduceIte, Finset.mem_compl, Complex.star_def,
            Complex.conj_ofReal, ← Complex.ofReal_mul]
          congr 1; rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hNM_pos)]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcard_compl]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      exact_mod_cast mul_one_div_cancel (ne_of_gt hNM_pos)
  refine ⟨hVV, ?_⟩
  -- Compute `groverHam S s * V = V * groverHam2D r s` entrywise
  have hsum_V0 : ∑ k : ι, V k 0 = ((Real.sqrt M : ℝ) : ℂ) := by
    simp only [V, groverSubspaceIsometry, Matrix.of_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    rw [mul_one_div, div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hM_pos)),
      Real.mul_self_sqrt (le_of_lt hM_pos)]
  have hsum_V1 : ∑ k : ι, V k 1 = ((Real.sqrt (N - M : ℕ) : ℝ) : ℂ) := by
    have hcongr : ∀ k : ι, V k 1 =
        if k ∈ Sᶜ then ((1 / Real.sqrt (N - M : ℕ) : ℝ) : ℂ) else 0 := fun k => by
      change (if k ∉ S then ((1 / Real.sqrt (Fintype.card ι - S.card : ℕ) : ℝ) : ℂ) else 0) = _
      by_cases hk : k ∈ S <;> simp [hk, N, M]
    simp_rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      hcard_compl, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    rw [mul_one_div, div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hNM_pos)),
      Real.mul_self_sqrt (le_of_lt hNM_pos)]
  have hsqrt_prod : Real.sqrt (r * (1 - r)) =
      Real.sqrt M * Real.sqrt (N - M : ℕ) / (N : ℝ) := by
    rw [h1r]
    dsimp only [r]
    rw [div_mul_div_comm, Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hM_pos),
      Real.sqrt_mul_self (le_of_lt hN_pos)]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hH0_mul : ∀ c : Fin 2, (∑ k : ι, groverH0 ι i k * V k c) =
      V i c - ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : ι, V k c := fun c => by
    simp only [groverH0, groverUniformKet, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    have hc : ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) *
        star ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) = ((1 / (N : ℝ) : ℝ) : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hN_pos)]
    simp_rw [hc, ← Finset.mul_sum]
  have hH1_mul : ∀ c : Fin 2, (∑ k : ι, groverH1 S i k * V k c) =
      (if i ∈ S then (0 : ℂ) else V i c) := fun c => by
    simp only [groverH1, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    by_cases hi : i ∈ S <;> simp [hi]
  have hLHS : ∑ k : ι, groverHam S s i k * V k j =
      ((1 - s : ℝ) : ℂ) * (V i j - ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : ι, V k j) +
      (s : ℂ) * (if i ∈ S then 0 else V i j) := by
    simp only [groverHam, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hH0_mul j, hH1_mul j]
  rw [hLHS]
  dsimp only [r, M, N] at hsqrt_prod hNM_cast
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [hsum_V0]
    simp only [groverHam2D, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    by_cases hi : i ∈ S
    · simp only [V, groverSubspaceIsometry, Matrix.of_apply, hi, ↓reduceIte, not_true_eq_false,
        zero_mul, add_zero, mul_zero]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      dsimp only [M, N]
      have hsq : Real.sqrt (S.card : ℝ) ^ 2 = (S.card : ℝ) := Real.sq_sqrt (le_of_lt hM_pos)
      field_simp [ne_of_gt hN_pos, ne_of_gt (Real.sqrt_pos.mpr hM_pos)]
      ring_nf; rw [hsq]; ring
    · simp only [V, groverSubspaceIsometry, Matrix.of_apply, hi, ↓reduceIte, not_false_eq_true,
        zero_sub, mul_zero, add_zero, zero_mul, zero_add]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      dsimp only [M, N]
      rw [hsqrt_prod]
      have hsqNM : Real.sqrt ((Fintype.card ι - S.card : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hNM_pos)
      have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hN_pos
      field_simp [hN_ne, hsqNM]
  · rw [hsum_V1]
    simp only [groverHam2D, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    by_cases hi : i ∈ S
    · simp only [V, groverSubspaceIsometry, Matrix.of_apply, hi, ↓reduceIte, not_true_eq_false,
        zero_sub, mul_zero, add_zero, zero_mul]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      dsimp only [M, N]
      rw [hsqrt_prod]
      have hsqM : Real.sqrt (S.card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM_pos)
      have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hN_pos
      field_simp [hN_ne, hsqM]
    · simp only [V, groverSubspaceIsometry, Matrix.of_apply, hi, ↓reduceIte, not_false_eq_true,
        zero_mul, zero_add]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1
      dsimp only [M, N]
      have hsqNM : Real.sqrt ((Fintype.card ι - S.card : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hNM_pos)
      have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hN_pos
      have hsq : Real.sqrt ((Fintype.card ι - S.card : ℕ) : ℝ) ^ 2 =
          ((Fintype.card ι - S.card : ℕ) : ℝ) := Real.sq_sqrt (le_of_lt hNM_pos)
      field_simp [hN_ne, hsqNM]
      ring_nf; rw [hsq, hNM_cast]; ring

/-- `groverHam2D r s` is Hermitian and satisfies `SpectralAssumptions` with ground energy
`ω₀(s) = (1 - groverGap r s) / 2`, gap `Δ(s) = groverGap r s`, `Δ_m = √r`, `‖H'‖ ≤ 1`, and
`H'' = 0` (`main.tex:372-401`). -/
public theorem groverHam2D_spectralAssumptions {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    SpectralAssumptions (groverHam2D r) (fun s => (1 - groverGap r s) / 2)
      (groverGap r) (Real.sqrt r) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv (groverHam2D r) s‖ ≤ 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv₂ (groverHam2D r) s = 0) := by
  let H₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((1 - r : ℝ) : ℂ), ((-Real.sqrt (r * (1 - r)) : ℝ) : ℂ);
       ((-Real.sqrt (r * (1 - r)) : ℝ) : ℂ), (r : ℂ)]
  let H₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; 0, 1]
  have hlin : groverHam2D r = fun s : ℝ => ((1 - s : ℝ) : ℂ) • H₀ + (s : ℂ) • H₁ := by
    funext s; ext i j
    fin_cases i <;> fin_cases j <;> simp [groverHam2D, H₀, H₁] <;> ring
  have hherm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (groverHam2D r s).IsHermitian := fun s _ => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [groverHam2D, Matrix.conjTranspose_apply]
  have hchar : ∀ s : ℝ, ∀ μ : ℝ,
      (groverHam2D r s - (μ : ℂ) • 1).det =
        (((μ - (1 - groverGap r s) / 2) * (μ - (1 + groverGap r s) / 2) : ℝ) : ℂ) := by
    intro s μ
    simp only [groverHam2D, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_one, ↓reduceIte, Fin.isValue]
    have hsq1 : Real.sqrt (r * (1 - r)) * Real.sqrt (r * (1 - r)) = r * (1 - r) :=
      Real.mul_self_sqrt (by nlinarith)
    have hsq2 : groverGap r s ^ 2 = 1 - 4 * (1 - r) * s * (1 - s) := by
      unfold groverGap
      rw [Real.sq_sqrt (by rw [groverGap_radicand_eq]; nlinarith [sq_nonneg (s - 1 / 2)])]
    push_cast
    have h1 : (((Real.sqrt (r * (1 - r)) : ℝ) : ℂ)) ^ 2 = ((r * (1 - r) : ℝ) : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, hsq1]
    have h2 : (((groverGap r s : ℝ) : ℂ)) ^ 2 =
        ((1 - 4 * (1 - r) * s * (1 - s) : ℝ) : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, ← sq, hsq2]
    push_cast at h1 h2
    linear_combination -((1 - (s : ℂ)) ^ 2) * h1 + (1 / 4 : ℂ) * h2
  have heig_mem : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), ∀ i : Fin 2,
      (hherm s hs).eigenvalues i = (1 - groverGap r s) / 2 ∨
      (hherm s hs).eigenvalues i = (1 + groverGap r s) / 2 := by
    intro s hs i
    have hdet0 : (groverHam2D r s - ((hherm s hs).eigenvalues i : ℂ) • 1).det = 0 := by
      have hv := (hherm s hs).mulVec_eigenvectorBasis i
      have hv_ne : (fun k => (hherm s hs).eigenvectorBasis i k) ≠ 0 := by
        intro h0
        have hnorm := (hherm s hs).eigenvectorBasis.orthonormal.1 i
        have : ‖(hherm s hs).eigenvectorBasis i‖ = 0 := by
          rw [show (hherm s hs).eigenvectorBasis i =
            WithLp.toLp 2 (fun k => (hherm s hs).eigenvectorBasis i k) from rfl, h0]; simp
        linarith
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv_ne, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hv' : (groverHam2D r s).mulVec (fun k => (hherm s hs).eigenvectorBasis i k) =
          ((hherm s hs).eigenvalues i : ℂ) • (fun k => (hherm s hs).eigenvectorBasis i k) := by
        ext k
        have hk := congrFun hv k
        simpa [RCLike.real_smul_eq_coe_mul] using hk
      rw [hv', sub_self]
    rw [hchar s ((hherm s hs).eigenvalues i)] at hdet0
    have hreal := Complex.ofReal_injective hdet0
    rcases mul_eq_zero.mp hreal with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have htrace_eq : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1),
      (hherm s hs).eigenvalues 0 + (hherm s hs).eigenvalues 1 = 1 := by
    intro s hs
    have htr := (hherm s hs).trace_eq_sum_eigenvalues
    have htr1 : Matrix.trace (groverHam2D r s) = 1 := by
      simp only [groverHam2D, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Complex.ofReal_add]; norm_cast; ring
    rw [htr1, Fin.sum_univ_two] at htr
    exact Complex.ofReal_injective (by simpa using htr.symm)
  have hSA : SpectralAssumptions (groverHam2D r) (fun s => (1 - groverGap r s) / 2)
      (groverGap r) (Real.sqrt r) := {
    hermitian := hherm
    contDiff_H := by rw [hlin]; exact contDiffOn_linear_interp H₀ H₁
    continuous_ω₀ := ((continuous_const.sub (groverGap_continuous r)).div_const 2).continuousOn
    Δ_m_pos := Real.sqrt_pos.mpr hr0
    Δ_ge := fun s _ => groverGap_ge_sqrt hr1 s
    Δ_le_one := fun _ hs => groverGap_le_one hr1 hs
    isEigenvalue := fun s hs => by
      have h0 := heig_mem s hs 0
      have h1 := heig_mem s hs 1
      have hsum := htrace_eq s hs
      have hΔ_pos : 0 < groverGap r s :=
        lt_of_lt_of_le (Real.sqrt_pos.mpr hr0) (groverGap_ge_sqrt hr1 s)
      rcases h0 with h0 | h0
      · exact ⟨0, h0⟩
      · rcases h1 with h1 | h1
        · exact ⟨1, h1⟩
        · linarith
    gap_isolated := fun s hs i hlt => by
      rcases heig_mem s hs i with h | h
      · exact h
      · exfalso
        rw [h] at hlt
        have hdiff : (1 + groverGap r s) / 2 - (1 - groverGap r s) / 2 = groverGap r s := by ring
        rw [hdiff] at hlt
        have hΔ_pos : 0 < groverGap r s :=
          lt_of_lt_of_le (Real.sqrt_pos.mpr hr0) (groverGap_ge_sqrt hr1 s)
        rw [abs_of_pos hΔ_pos] at hlt
        exact lt_irrefl _ hlt
  }
  have hderiv_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv (groverHam2D r) s‖ ≤ 1 := by
    intro s hs
    rw [hlin, pathDeriv_linear_interp H₀ H₁ hs]
    have hD_herm : (H₁ - H₀).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H₀, H₁, Matrix.conjTranspose_apply]
    rw [l2_opNorm_hermitian_le_iff hD_herm zero_le_one]
    intro i
    have hsq_eq : (H₁ - H₀) * (H₁ - H₀) = ((1 - r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hsq1 : (((Real.sqrt (r * (1 - r)) : ℝ) : ℂ)) ^ 2 = ((r * (1 - r) : ℝ) : ℂ) := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith)]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp only [H₀, H₁, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.sum_univ_two, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
          Fin.reduceEq] <;>
        push_cast at hsq1 ⊢
      · linear_combination hsq1
      · ring
      · ring
      · linear_combination hsq1
    have hv := hD_herm.mulVec_eigenvectorBasis i
    have hv_ne : (fun k => hD_herm.eigenvectorBasis i k) ≠ 0 := by
      intro h0
      have hnorm := hD_herm.eigenvectorBasis.orthonormal.1 i
      have : ‖hD_herm.eigenvectorBasis i‖ = 0 := by
        rw [show hD_herm.eigenvectorBasis i =
          WithLp.toLp 2 (fun k => hD_herm.eigenvectorBasis i k) from rfl, h0]; simp
      linarith
    have hv' : (H₁ - H₀).mulVec (fun k => hD_herm.eigenvectorBasis i k) =
        (hD_herm.eigenvalues i : ℂ) • (fun k => hD_herm.eigenvectorBasis i k) := by
      ext k; simpa [RCLike.real_smul_eq_coe_mul] using congrFun hv k
    have hv2 : ((H₁ - H₀) * (H₁ - H₀)).mulVec (fun k => hD_herm.eigenvectorBasis i k) =
        ((hD_herm.eigenvalues i : ℂ) ^ 2) • (fun k => hD_herm.eigenvectorBasis i k) := by
      rw [← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul, hv', smul_smul, sq]
    rw [hsq_eq, Matrix.smul_mulVec, Matrix.one_mulVec] at hv2
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, hD_herm.eigenvectorBasis i k ≠ 0 := Function.ne_iff.mp hv_ne
    have hcomp := congrFun hv2 k
    simp only [Pi.smul_apply, smul_eq_mul] at hcomp
    have heq_c : ((1 - r : ℝ) : ℂ) = (hD_herm.eigenvalues i : ℂ) ^ 2 := mul_right_cancel₀ hk hcomp
    have heq_r : 1 - r = hD_herm.eigenvalues i ^ 2 := by
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using heq_c)
    have hsq_le : hD_herm.eigenvalues i ^ 2 ≤ 1 := by linarith
    nlinarith [sq_abs (hD_herm.eigenvalues i), abs_nonneg (hD_herm.eigenvalues i)]
  have hderiv2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv₂ (groverHam2D r) s = 0 := fun s hs => by
    rw [hlin]; exact pathDeriv₂_linear_interp H₀ H₁ hs
  exact ⟨hSA, hderiv_norm, hderiv2⟩

/-- **Grover constant-rate complexity** (`main.tex:394`):
Applying Theorem 4 and Lemma 9 to `groverHam2D r` yields fidelity `≥ 1 - ε` and expected time
`T ≤ 36 ε⁻¹ √(1 / r) (2 + log(1 / r))` (`O(√(N / M) log(N / M))`). -/
public theorem grover_constantRate_complexity {r ε : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε)
    {ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hODE : SatisfiesPhaseRandomisationODE (groverHam2D r)
      (fun s => (1 - groverGap r s) / 2) (groverGap r) (Real.sqrt r)
      (groverHam2D_spectralAssumptions hr0 hr1).1
      (fun _ => ε⁻¹ * constantRateBound (groverHam2D r) (groverGap r)) ρ) :
    1 - ε ≤ (Matrix.trace ((groverHam2D_spectralAssumptions hr0 hr1).1.projector 1 * ρ 1)).re ∧
    expectedTime (fun _ => ε⁻¹ * constantRateBound (groverHam2D r) (groverGap r)) (groverGap r) ≤
      36 * ε⁻¹ * (Real.sqrt r)⁻¹ * (2 + Real.log (1 / r)) := by
  have ⟨hSA, hH'_le, hH''_eq⟩ := groverHam2D_spectralAssumptions hr0 hr1
  have hΔ_cont : ContinuousOn (groverGap r) (Set.Icc 0 1) := (groverGap_continuous r).continuousOn
  have hthm := theorem_constantRate hSA hΔ_cont hε le_rfl hODE
  refine ⟨hthm.1, ?_⟩
  rw [hthm.2]
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hsqrt_le1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr1
  have hB_le : constantRateBound (groverHam2D r) (groverGap r) ≤ 36 * (Real.sqrt r)⁻¹ := by
    rw [constantRateBound_eq]
    have hΔ0 : groverGap r 0 = 1 := by simp [groverGap]
    have hΔ1 : groverGap r 1 = 1 := by simp [groverGap]
    have h0 : ‖pathDeriv (groverHam2D r) 0‖ / groverGap r 0 ≤ 1 := by
      rw [hΔ0, div_one]; exact hH'_le 0 ⟨le_refl 0, zero_le_one⟩
    have h1 : ‖pathDeriv (groverHam2D r) 1‖ / groverGap r 1 ≤ 1 := by
      rw [hΔ1, div_one]; exact hH'_le 1 ⟨zero_le_one, le_refl 1⟩
    have hint_le : ∫ s in (0 : ℝ)..1,
        (4 * ‖pathDeriv (groverHam2D r) s‖ ^ 2 / groverGap r s ^ 2 +
          ‖pathDeriv₂ (groverHam2D r) s‖ / groverGap r s) ≤
        16 * (Real.sqrt r)⁻¹ := by
      have hH1_cd : ContDiffOn ℝ 1 (pathDeriv (groverHam2D r)) (Set.Icc 0 1) :=
        hSA.contDiff_H.derivWithin (uniqueDiffOn_Icc (by norm_num)) (by norm_num)
      have hH_cont : ContinuousOn (pathDeriv (groverHam2D r)) (Set.Icc 0 1) := hH1_cd.continuousOn
      have hH2_cont : ContinuousOn (pathDeriv₂ (groverHam2D r)) (Set.Icc 0 1) :=
        hH1_cd.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by norm_num)
      have hI1 : IntervalIntegrable (fun s =>
          4 * ‖pathDeriv (groverHam2D r) s‖ ^ 2 / groverGap r s ^ 2 +
            ‖pathDeriv₂ (groverHam2D r) s‖ / groverGap r s) volume 0 1 := by
        refine (ContinuousOn.mono (ContinuousOn.add ?_ ?_)
          (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
        · exact (continuousOn_const.mul (hH_cont.norm.pow 2)).div (hΔ_cont.pow 2)
            fun s hs => pow_ne_zero 2 (ne_of_gt (hSA.Δ_pos hs))
        · exact hH2_cont.norm.div hΔ_cont fun s hs => ne_of_gt (hSA.Δ_pos hs)
      have hI2 : IntervalIntegrable (fun s => 4 * (1 / groverGap r s ^ (2 : ℝ))) volume 0 1 := by
        have hc : Continuous (fun s => 4 * (1 / groverGap r s ^ (2 : ℝ))) :=
          continuous_const.mul (continuous_const.div
            ((groverGap_continuous r).rpow_const fun s =>
              Or.inl (ne_of_gt (lt_of_lt_of_le hsqrt_pos (groverGap_ge_sqrt hr1 s))))
            fun s => ne_of_gt (Real.rpow_pos_of_pos
              (lt_of_lt_of_le hsqrt_pos (groverGap_ge_sqrt hr1 s)) _))
        exact hc.intervalIntegrable _ _
      have hle1 : ∫ s in (0 : ℝ)..1,
          (4 * ‖pathDeriv (groverHam2D r) s‖ ^ 2 / groverGap r s ^ 2 +
            ‖pathDeriv₂ (groverHam2D r) s‖ / groverGap r s) ≤
          ∫ s in (0 : ℝ)..1, 4 * (1 / groverGap r s ^ (2 : ℝ)) := by
        refine intervalIntegral.integral_mono_on zero_le_one hI1 hI2 fun s hs => ?_
        rw [hH''_eq s hs, norm_zero, zero_div, add_zero, Real.rpow_two, mul_one_div]
        have hsq : ‖pathDeriv (groverHam2D r) s‖ ^ 2 ≤ 1 := by
          have := hH'_le s hs; nlinarith [norm_nonneg (pathDeriv (groverHam2D r) s)]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hle1
      have hL9 := lemma_GroverLemma_gt_one hr0 hr1 (by norm_num : (1 : ℝ) < 2)
      have hpow : (Real.sqrt r) ^ ((1 : ℝ) - 2) = (Real.sqrt r)⁻¹ := by
        rw [show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]
      rw [hpow] at hL9
      linarith
    have h1_le_inv : (1 : ℝ) ≤ (Real.sqrt r)⁻¹ := (one_le_inv₀ hsqrt_pos).mpr hsqrt_le1
    linarith
  have hL9_1 := lemma_GroverLemma_one hr0 hr1
  have hinv_eq : ∫ s in (0 : ℝ)..1, (groverGap r s)⁻¹ =
      ∫ s in (0 : ℝ)..1, 1 / groverGap r s := by simp_rw [one_div]
  rw [hinv_eq]
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, 1 / groverGap r s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ =>
      div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hB_nn : 0 ≤ ε⁻¹ * constantRateBound (groverHam2D r) (groverGap r) :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt hε)) (constantRateBound_nonneg fun _ hs => hSA.Δ_pos hs)
  calc
    ε⁻¹ * constantRateBound (groverHam2D r) (groverGap r) *
        ∫ s in (0 : ℝ)..1, 1 / groverGap r s
        ≤ (ε⁻¹ * (36 * (Real.sqrt r)⁻¹)) * (2 + Real.log (1 / r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB_le (inv_nonneg.mpr (le_of_lt hε))) hL9_1
            hint_nn (mul_nonneg (inv_nonneg.mpr (le_of_lt hε)) (by positivity))
    _ = 36 * ε⁻¹ * (Real.sqrt r)⁻¹ * (2 + Real.log (1 / r)) := by ring

/-- **Grover adaptive-rate complexity** (`main.tex:396-401`):
For every `0 < q < 1`, applying Corollary 5.1 and Lemma 9 gives an instance-independent constant
`K_q ≥ 0` such that the gap-adaptive schedule achieves fidelity `≥ 1 - ε` in expected time
`T ≤ K_q ε⁻¹ √(1 / r)` (`O(ε⁻¹ √(N / M))`). -/
public theorem grover_adaptiveRate_complexity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ Kq : ℝ, 0 ≤ Kq ∧ ∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) {ε : ℝ}, 0 < ε →
      ∀ {ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ},
      SatisfiesPhaseRandomisationODE (groverHam2D r)
        (fun s => (1 - groverGap r s) / 2) (groverGap r) (Real.sqrt r)
        (groverHam2D_spectralAssumptions hr0 hr1).1
        (adaptiveRate (groverHam2D r) (groverGap r) (Real.sqrt r) q (2 + 2 / (2 - q - 1)) ε) ρ →
      1 - ε ≤ (Matrix.trace ((groverHam2D_spectralAssumptions hr0 hr1).1.projector 1 * ρ 1)).re ∧
      expectedTime
        (adaptiveRate (groverHam2D r) (groverGap r) (Real.sqrt r) q (2 + 2 / (2 - q - 1)) ε)
        (groverGap r) ≤ Kq * ε⁻¹ * (Real.sqrt r)⁻¹ := by
  let α := { r : ℝ // 0 < r ∧ r ≤ 1 }
  have hcor := corollary_adaptiveRate (α := α) (ι := fun _ => Fin 2)
    (fun a => groverHam2D a.1)
    (fun a s => (1 - groverGap a.1 s) / 2)
    (fun a => groverGap a.1)
    (fun a => Real.sqrt a.1)
    (fun a => (groverHam2D_spectralAssumptions a.2.1 a.2.2).1)
    (fun a => (groverGap_continuous a.1).continuousOn)
    (K := fun p => 2 + 2 / (p - 1))
    (fun p hp a => lemma_GroverLemma_gt_one a.2.1 a.2.2 hp)
    (MΔ := 2) (M₁ := 1) (M₂ := 0) (by norm_num) (by norm_num) (le_refl 0)
    (fun a s hs => groverGap_deriv_abs_le_two a.2.1 a.2.2 hs)
    (fun a s hs => (groverHam2D_spectralAssumptions a.2.1 a.2.2).2.1 s hs)
    (fun a s hs => by rw [(groverHam2D_spectralAssumptions a.2.1 a.2.2).2.2 s hs, norm_zero])
    hq0 hq1
  rcases hcor with ⟨Kq, hKq_nn, hKq⟩
  exact ⟨Kq, hKq_nn, fun r hr0 hr1 ε hε ρ hODE => hKq ⟨r, hr0, hr1⟩ hε hODE⟩

end GroverSearch

end Papers.arxiv_2406_03972
