module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Combinatorial sums, series and integrals involving odd harmonic numbers", arXiv:2401.02470,
   https://arxiv.org/abs/2401.02470v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunle Adegoke, Robert Frontczak, and Taras Goy, "Combinatorial sums, series and integrals involving
odd harmonic numbers", arXiv:2401.02470 (arXiv:2401.02470v1), https://arxiv.org/abs/2401.02470v1.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_02470/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2401_02470.SeriesTools

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Logarithmic-Square, Dilogarithm, and Arcsine-Square-Root Generating Series

This module establishes the auxiliary real generating functions needed across Sections 2 and 5 of
Adegoke, Frontczak, and Goy (*Combinatorial sums, series and integrals involving odd harmonic
numbers*, `arXiv:2401.02470v1`), proved entirely under standard Lean axioms:
* logarithmic-square convolution `\eqref{Sn_id}` (`L391`):
  $\sum_{n=1}^\infty 4^n \left(\sum_{m=1}^n \frac{H_{n-m}}{m}\right) x^n =
    $\frac{\ln^2(1 - 4x)}{1 - 4x}$;
* logarithmic-square power series $\sum_{n=1}^\infty \frac{H_{n-1}}{n} x^n =
  \frac{1}{2}\ln^2(1 - x)$ and Furdui's dilogarithm generating series (`L302`):
  $\sum_{n=1}^\infty \frac{H_n}{n} x^n = \mathrm{Re}\mathrm{Li}_2(x) + \frac{1}{2}\ln^2(1 - x)$;
* analytic continuation `arcsinSqrtRatio` of $\frac{\arcsin(2\sqrt{x})}{2\sqrt{x}}$ on
  $(-1/4, 1/4)$ and the odd-denominator central-binomial generating series (`L693–694`):
  $\sum_{n=0}^\infty \binom{2n}{n} \frac{x^n}{2n + 1} = \mathrm{arcsinSqrtRatio}(x)$.

## Main declarations

* `Papers.arxiv_2401_02470.hasSum_sum_harmonic_div_mul_pow`
* `Papers.arxiv_2401_02470.hasSum_harmonic_sub_one_div_mul_pow`,
  `Papers.arxiv_2401_02470.hasSum_harmonic_div_mul_pow`
* `Papers.arxiv_2401_02470.arcsinSqrtRatio`,
  `Papers.arxiv_2401_02470.arcsinSqrtRatio_zero`,
  `Papers.arxiv_2401_02470.arcsinSqrtRatio_of_pos`,
  `Papers.arxiv_2401_02470.arcsinSqrtRatio_of_neg`,
  `Papers.arxiv_2401_02470.arcsinSqrtRatio_neg_of_pos`,
  `Papers.arxiv_2401_02470.hasSum_centralBinom_div_two_mul_add_one`

## Source correspondence

* Section 2 (`\eqref{Sn_id}`, L302, L391) and Section 5 (L693–694) of `arXiv:2401.02470v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_02470

open Filter Finset Real
open scoped BigOperators Topology

/-- `S_n` generating series (`Section 2`, `\eqref{Sn_id}`, L391):
$-\frac{\ln^2(1 - 4x)}{1 - 4x} =
-\sum_{n=1}^\infty 4^n \left(\sum_{m=1}^n \frac{H_{n-m}}{m}\right) x^n$
on $|x| < 1/4$. -/
theorem hasSum_sum_harmonic_div_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (4 : ℝ) ^ n * (∑ m ∈ Icc 1 n, (harmonic (n - m) : ℝ) / (m : ℝ)) * x ^ n)
      (Real.log (1 - 4 * x) ^ 2 / (1 - 4 * x)) := by
  have h4x : |4 * x| < 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hlog : HasSum (fun m : ℕ ↦ ((4 : ℝ) ^ m / (m : ℝ)) * x ^ m) (-Real.log (1 - 4 * x)) := by
    refine (Real.hasSum_pow_div_natCast h4x).congr_fun fun m ↦ ?_
    rw [mul_pow]; ring
  have hharm := hasSum_four_pow_mul_harmonic_mul_pow hx
  have hcp := hasSum_pow_cauchy_product hlog hharm
  rw [show (-Real.log (1 - 4 * x)) * (-Real.log (1 - 4 * x) / (1 - 4 * x)) =
      Real.log (1 - 4 * x) ^ 2 / (1 - 4 * x) by ring] at hcp
  refine hcp.congr_fun fun n ↦ ?_
  congr 1
  rw [sum_range_succ']
  simp only [pow_zero, Nat.cast_zero, div_zero, zero_mul, add_zero]
  have hreidx :
      ∑ k ∈ range n,
          ((4 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
            ((4 : ℝ) ^ (n - (k + 1)) * (harmonic (n - (k + 1)) : ℝ)) =
        ∑ m ∈ Icc 1 n,
          ((4 : ℝ) ^ m / (m : ℝ)) * ((4 : ℝ) ^ (n - m) * (harmonic (n - m) : ℝ)) := by
    refine sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_) (fun m hm ↦ ?_)
      (fun _ _ ↦ rfl)
    · rw [mem_range] at hk; rw [mem_Icc]; omega
    · omega
    · rw [mem_Icc] at hm; exact ⟨m - 1, mem_range.mpr (by omega), by omega⟩
  rw [hreidx, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := (mem_Icc.mp hm).2
  have hp : (4 : ℝ) ^ n = (4 : ℝ) ^ m * (4 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hp]
  ring

/-- Logarithmic-square generating series $\sum_{n=1}^\infty \frac{H_{n-1}}{n} x^n =
\frac{1}{2}\ln^2(1 - x)$ on $|x| < 1$. -/
theorem hasSum_harmonic_sub_one_div_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic (n - 1) : ℝ) / (n : ℝ) * x ^ n)
      (1 / 2 * Real.log (1 - x) ^ 2) := by
  let f : ℕ → ℝ → ℝ := fun n y ↦ (harmonic (n - 1) : ℝ) / (n : ℝ) * y ^ n
  let g : ℕ → ℝ → ℝ := fun n y ↦ if n = 0 then 0 else (harmonic (n - 1) : ℝ) * y ^ (n - 1)
  have hsum_f : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, Summable (fun n ↦ f n y) := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have hmaj : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * |y| ^ n) := by
      have hs := hasSum_choose_add_mul_pow 1 (x := |y|) (by simpa using hy_abs)
      exact hs.summable.congr fun n ↦ by simp
    refine hmaj.of_norm_bounded fun n ↦ ?_
    dsimp [f]
    rw [abs_mul, abs_div, abs_of_nonneg (harmonic_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have h1 : (harmonic (n - 1) : ℝ) ≤ (n : ℝ) + 1 := by
      rw [← Harmonic.genHarmonic_one]
      calc Harmonic.genHarmonic (n - 1) 1 ≤ Harmonic.genHarmonic (n - 1) 0 :=
            Harmonic.genHarmonic_anti_right _ zero_le_one
        _ = ((n - 1 : ℕ) : ℝ) := Harmonic.genHarmonic_zero _
        _ ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : n - 1 ≤ n + 1)
    have hdiv : (harmonic (n - 1) : ℝ) / (n : ℝ) ≤ (n : ℝ) + 1 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        exact (div_le_self (harmonic_nonneg _) hn1).trans h1
    gcongr
  let F : ℝ → ℝ := fun y ↦ ∑' n : ℕ, f n y
  have hderiv_F : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt F (-Real.log (1 - y) / (1 - y)) y := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    set r : ℝ := (|y| + 1) / 2
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by simp only [r]; linarith
    have hy_mem : y ∈ Set.Ioo (-r) r := abs_lt.mp (by simp only [r]; linarith)
    let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ) * r ^ (n - 1)
    have hu : Summable u := by
      have hs := hasSum_choose_add_mul_pow 1 (by rw [abs_of_nonneg hr0]; exact hr1)
      have hs1 : Summable (fun m : ℕ ↦ u (m + 1)) := by
        refine hs.summable.congr fun m ↦ ?_
        simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.choose_one_right]
      exact (summable_nat_add_iff 1).mp hs1
    have hd_all : ∀ n z, z ∈ Set.Ioo (-r) r → HasDerivAt (f n) (g n z) z := fun n z _ ↦ by
      dsimp [f, g]
      rcases n with _ | m
      · simpa using hasDerivAt_const z (0 : ℝ)
      · rw [Nat.add_sub_cancel]
        have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hd := ((hasDerivAt_id z).pow (m + 1)).const_mul
          ((harmonic m : ℝ) / ((m + 1 : ℕ) : ℝ))
        refine hd.congr_deriv ?_
        simp only [Nat.add_sub_cancel, id_eq, mul_one]
        push_cast
        field_simp [hm]
    have hbd_all : ∀ n z, z ∈ Set.Ioo (-r) r → ‖g n z‖ ≤ u n := fun n z hz ↦ by
      dsimp [g, u]
      rcases n with _ | m
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hzr : |z| ≤ r := (abs_lt.mpr hz).le
        rw [abs_mul, abs_of_nonneg (harmonic_nonneg _), abs_pow]
        have hHm : (harmonic m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          rw [← Harmonic.genHarmonic_one]
          calc Harmonic.genHarmonic m 1 ≤ Harmonic.genHarmonic m 0 :=
                Harmonic.genHarmonic_anti_right m zero_le_one
            _ = (m : ℝ) := Harmonic.genHarmonic_zero m
            _ ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        gcongr
    have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hd_all hbd_all
      hy_mem (hsum_f y hy) hy_mem
    have hsum_g : HasSum (fun n ↦ g n y) (-Real.log (1 - y) / (1 - y)) := by
      have hH := hasSum_harmonic_mul_pow (abs_lt.mpr hy)
      refine (hasSum_nat_add_iff' 1).mp ?_
      simpa [g] using hH
    rwa [hsum_g.tsum_eq] at hderiv
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  let G : ℝ → ℝ := fun z ↦ F z - 1 / 2 * Real.log (1 - z) ^ 2
  have hG_deriv : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G 0 y := by
    intro y hy
    have hy_pos : 0 < 1 - y := by linarith [hy.2]
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub 1
    have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (1 - z)) (-1 / (1 - y)) y := by
      simpa [div_eq_mul_inv] using hlin.log hy_pos.ne'
    have hsq : HasDerivAt (fun z : ℝ ↦ 1 / 2 * Real.log (1 - z) ^ 2)
        (-Real.log (1 - y) / (1 - y)) y := by
      refine ((hlog.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    exact ((hderiv_F y hy).sub hsq).congr_deriv (sub_self _)
  have hconst : G x = G 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy ↦ (hG_deriv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hG_deriv y hy).deriv) hx_mem ⟨by norm_num, by norm_num⟩
  have hF0 : F 0 = 0 := by
    refine (hasSum_zero.congr_fun fun n ↦ ?_).tsum_eq
    rcases n with _ | m
    · simp [f]
    · simp [f, zero_pow (Nat.succ_ne_zero m)]
  have hFx : F x = 1 / 2 * Real.log (1 - x) ^ 2 := by
    dsimp [G] at hconst
    rw [hF0] at hconst
    simp only [sub_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] at hconst
    linarith
  rw [← hFx]
  exact (hsum_f x hx_mem).hasSum

/-- Furdui dilogarithm generating series (`Section 2`, L302):
$\sum_{n=1}^\infty \frac{H_n}{n} x^n = \mathrm{Re}\mathrm{Li}_2(x) + \frac{1}{2}\ln^2(1 - x)$
on $|x| < 1$. -/
theorem hasSum_harmonic_div_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) / (n : ℝ) * x ^ n)
      ((TauCeti.Polylog.polylog 2 (x : ℂ)).re + 1 / 2 * Real.log (1 - x) ^ 2) := by
  have h1 := hasSum_harmonic_sub_one_div_mul_pow hx
  have hli : HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      (TauCeti.Polylog.polylog 2 (x : ℂ)).re := by
    have hcx : ‖(x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.le
    have hc := Complex.reCLM.hasSum (TauCeti.Polylog.hasSum_polylog_two hcx)
    refine hc.congr_fun fun n ↦ ?_
    have hcast : ((x : ℂ) ^ (n + 1) / ((n : ℂ) + 1) ^ 2).re =
        x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by norm_cast
    rw [Complex.reCLM_apply]
    exact hcast.symm
  have hli0 : HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else x ^ n / ((n : ℝ) ^ 2))
      (TauCeti.Polylog.polylog 2 (x : ℂ)).re := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [sum_range_one, ↓reduceIte, sub_zero]
    refine hli.congr_fun fun n ↦ ?_
    rw [ite_eq_right (Nat.add_one_ne_zero n), add_comm n 1]
    push_cast; ring
  refine (hli0.add h1).congr_fun fun n ↦ ?_
  rcases n with _ | m
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm]
    ring

/-- Analytic continuation of $\frac{\arcsin(2\sqrt{x})}{2\sqrt{x}}$ on $(-1/4, 1/4)$, taking value
$1$ at $x = 0$ and $\frac{\mathrm{arsinh}(2\sqrt{-x})}{2\sqrt{-x}}$ for $x < 0$. -/
@[expose] noncomputable def arcsinSqrtRatio (x : ℝ) : ℝ :=
  if x = 0 then 1
  else if 0 < x then Real.arcsin (2 * Real.sqrt x) / (2 * Real.sqrt x)
  else Real.arsinh (2 * Real.sqrt (-x)) / (2 * Real.sqrt (-x))

/-- Definitional expansion of `arcsinSqrtRatio`. -/
theorem arcsinSqrtRatio_def (x : ℝ) :
    arcsinSqrtRatio x =
      if x = 0 then 1
      else if 0 < x then Real.arcsin (2 * Real.sqrt x) / (2 * Real.sqrt x)
      else Real.arsinh (2 * Real.sqrt (-x)) / (2 * Real.sqrt (-x)) := rfl

@[simp, grind =]
theorem arcsinSqrtRatio_zero : arcsinSqrtRatio 0 = 1 := by simp [arcsinSqrtRatio_def]

@[simp, grind =]
theorem arcsinSqrtRatio_of_pos {x : ℝ} (hx : 0 < x) :
    arcsinSqrtRatio x = Real.arcsin (2 * Real.sqrt x) / (2 * Real.sqrt x) := by
  simp [arcsinSqrtRatio_def, hx.ne', hx]

@[simp, grind =]
theorem arcsinSqrtRatio_of_neg {x : ℝ} (hx : x < 0) :
    arcsinSqrtRatio x = Real.arsinh (2 * Real.sqrt (-x)) / (2 * Real.sqrt (-x)) := by
  simp [arcsinSqrtRatio_def, hx.ne, hx.not_gt]

/-- For $x > 0$, `arcsinSqrtRatio (-x)` equals
$\frac{\ln(2\sqrt{x} + \sqrt{1 + 4x})}{2\sqrt{x}}$. -/
theorem arcsinSqrtRatio_neg_of_pos {x : ℝ} (hx : 0 < x) :
    arcsinSqrtRatio (-x) =
      Real.log (2 * Real.sqrt x + Real.sqrt (1 + 4 * x)) / (2 * Real.sqrt x) := by
  rw [arcsinSqrtRatio_of_neg (neg_lt_zero.mpr hx), neg_neg]
  simp only [Real.arsinh]
  congr 2
  rw [mul_pow, Real.sq_sqrt hx.le]
  ring_nf

/-- Central-binomial odd-denominator generating series (`Section 5`, L693–694):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{x^n}{2n + 1} = \mathrm{arcsinSqrtRatio}(x)$ for all
$|x| < 1/4$ (and hence replacing $x$ by $-x$ yields the alternating companion). -/
theorem hasSum_centralBinom_div_two_mul_add_one {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) / (2 * (n : ℝ) + 1) * x ^ n)
      (arcsinSqrtRatio x) := by
  have hF_pos : ∀ u : ℝ, |u| < 1 →
      HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n) * u ^ (2 * n + 1))
        (Real.arcsin u) := by
    intro u hu
    let f : ℕ → ℝ → ℝ := fun n t ↦
      (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n) * t ^ (2 * n + 1)
    let g : ℕ → ℝ → ℝ := fun n t ↦ (Nat.centralBinom n : ℝ) / 4 ^ n * t ^ (2 * n)
    have hsum_f : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, Summable (fun n ↦ f n t) := by
      intro t ht
      have ht_abs : |t| < 1 := abs_lt.mpr ht
      have hgeo := summable_geometric_of_lt_one (sq_nonneg t) (by nlinarith [ht.1, ht.2])
      refine hgeo.of_norm_bounded fun n ↦ ?_
      dsimp [f]
      rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (by positivity), abs_pow]
      have hcb : (Nat.centralBinom n : ℝ) ≤ 4 ^ n := by
        exact_mod_cast Nat.centralBinom_le_four_pow n
      have h1 : (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [show (1 : ℝ) ≤ 2 * (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]]
      have htp : |t| ^ (2 * n + 1) ≤ (t ^ 2) ^ n := by
        rw [pow_succ', pow_mul, sq_abs]
        exact mul_le_of_le_one_left (by positivity) ht_abs.le
      calc (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n) * |t| ^ (2 * n + 1)
          ≤ 1 * (t ^ 2) ^ n := by gcongr
        _ = (t ^ 2) ^ n := one_mul _
    let F : ℝ → ℝ := fun t ↦ ∑' n : ℕ, f n t
    have hderiv_F : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (1 / Real.sqrt (1 - t ^ 2)) t := by
      intro t ht
      have ht_abs : |t| < 1 := abs_lt.mpr ht
      set r : ℝ := (|t| + 1) / 2
      have hr1 : r < 1 := by simp only [r]; linarith
      have ht_mem : t ∈ Set.Ioo (-r) r := abs_lt.mp (by simp only [r]; linarith)
      let u_bd : ℕ → ℝ := fun n ↦ (r ^ 2) ^ n
      have hu_bd : Summable u_bd :=
        summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith [show 0 ≤ r by positivity])
      have hd_all : ∀ n z, z ∈ Set.Ioo (-r) r → HasDerivAt (f n) (g n z) z := fun n z _ ↦ by
        dsimp [f, g]
        have hd := ((hasDerivAt_id z).pow (2 * n + 1)).const_mul
          ((Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n))
        refine hd.congr_deriv ?_
        have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, id_eq, mul_one]
        push_cast; field_simp [hden, h4]
      have hbd_all : ∀ n z, z ∈ Set.Ioo (-r) r → ‖g n z‖ ≤ u_bd n := fun n z hz ↦ by
        dsimp [g, u_bd]
        have hzr : |z| ≤ r := (abs_lt.mpr hz).le
        rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (by positivity), abs_pow]
        have hcb : (Nat.centralBinom n : ℝ) ≤ 4 ^ n := by
          exact_mod_cast Nat.centralBinom_le_four_pow n
        have h1 : (Nat.centralBinom n : ℝ) / 4 ^ n ≤ 1 :=
          (div_le_one (by positivity)).mpr hcb
        have hzpow : |z| ^ (2 * n) ≤ (r ^ 2) ^ n := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg z) hzr 2) n
        calc (Nat.centralBinom n : ℝ) / 4 ^ n * |z| ^ (2 * n) ≤ 1 * (r ^ 2) ^ n := by gcongr
          _ = (r ^ 2) ^ n := one_mul _
      have hd := hasDerivAt_tsum_of_isPreconnected hu_bd isOpen_Ioo isPreconnected_Ioo
        hd_all hbd_all ht_mem (hsum_f t ht) ht_mem
      have hg_sum : HasSum (fun n ↦ g n t) (1 / Real.sqrt (1 - t ^ 2)) := by
        have ht2 : |t ^ 2 / 4| < 1 / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, sq_abs]
          have : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
          linarith
        have hcb := hasSum_centralBinom_mul_pow ht2
        rw [show 1 - 4 * (t ^ 2 / 4) = 1 - t ^ 2 by ring] at hcb
        refine hcb.congr_fun fun n ↦ ?_
        dsimp [g]
        rw [div_pow, pow_mul]
        ring
      rwa [hg_sum.tsum_eq] at hd
    have hconst : F u - Real.arcsin u = F 0 - Real.arcsin 0 := by
      refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht ↦ ((hderiv_F t ht).sub (Real.hasDerivAt_arcsin (by linarith [ht.1])
          (by linarith [ht.2]))).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_) (abs_lt.mp hu) ⟨by norm_num, by norm_num⟩
      exact ((hderiv_F t ht).sub (Real.hasDerivAt_arcsin (by linarith [ht.1])
        (by linarith [ht.2]))).deriv.trans (sub_self _)
    have hF0 : F 0 = 0 := by
      dsimp [F, f]; simp [tsum_zero]
    rw [hF0, Real.arcsin_zero, sub_zero] at hconst
    have heq : F u = Real.arcsin u := by linarith
    rw [← heq]
    exact (hsum_f u (abs_lt.mp hu)).hasSum
  have hG_neg : ∀ v : ℝ, |v| < 1 →
      HasSum (fun n : ℕ ↦
          (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n) * v ^ (2 * n + 1))
        (Real.arsinh v) := by
    intro v hv
    let f : ℕ → ℝ → ℝ := fun n t ↦
      (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n) * t ^ (2 * n + 1)
    let g : ℕ → ℝ → ℝ := fun n t ↦ (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) / 4 ^ n * t ^ (2 * n)
    have hsum_f : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, Summable (fun n ↦ f n t) := by
      intro t ht
      have ht_abs : |t| < 1 := abs_lt.mpr ht
      have hgeo := summable_geometric_of_lt_one (sq_nonneg t) (by nlinarith [ht.1, ht.2])
      refine hgeo.of_norm_bounded fun n ↦ ?_
      dsimp [f]
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity), abs_pow]
      have hcb : (Nat.centralBinom n : ℝ) ≤ 4 ^ n := by
        exact_mod_cast Nat.centralBinom_le_four_pow n
      have h1 : (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [show (1 : ℝ) ≤ 2 * (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]]
      have htp : |t| ^ (2 * n + 1) ≤ (t ^ 2) ^ n := by
        rw [pow_succ', pow_mul, sq_abs]
        exact mul_le_of_le_one_left (by positivity) ht_abs.le
      calc (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n) * |t| ^ (2 * n + 1)
          ≤ 1 * (t ^ 2) ^ n := by gcongr
        _ = (t ^ 2) ^ n := one_mul _
    let G : ℝ → ℝ := fun t ↦ ∑' n : ℕ, f n t
    have hderiv_G : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G (1 / Real.sqrt (1 + t ^ 2)) t := by
      intro t ht
      have ht_abs : |t| < 1 := abs_lt.mpr ht
      set r : ℝ := (|t| + 1) / 2
      have hr1 : r < 1 := by simp only [r]; linarith
      have ht_mem : t ∈ Set.Ioo (-r) r := abs_lt.mp (by simp only [r]; linarith)
      let u_bd : ℕ → ℝ := fun n ↦ (r ^ 2) ^ n
      have hu_bd : Summable u_bd :=
        summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith [show 0 ≤ r by positivity])
      have hd_all : ∀ n z, z ∈ Set.Ioo (-r) r → HasDerivAt (f n) (g n z) z := fun n z _ ↦ by
        dsimp [f, g]
        have hd := ((hasDerivAt_id z).pow (2 * n + 1)).const_mul
          ((-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n))
        refine hd.congr_deriv ?_
        have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, id_eq, mul_one]
        push_cast; field_simp [hden, h4]
      have hbd_all : ∀ n z, z ∈ Set.Ioo (-r) r → ‖g n z‖ ≤ u_bd n := fun n z hz ↦ by
        dsimp [g, u_bd]
        have hzr : |z| ≤ r := (abs_lt.mpr hz).le
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity), abs_pow]
        have hcb : (Nat.centralBinom n : ℝ) ≤ 4 ^ n := by
          exact_mod_cast Nat.centralBinom_le_four_pow n
        have h1 : (Nat.centralBinom n : ℝ) / 4 ^ n ≤ 1 := (div_le_one (by positivity)).mpr hcb
        have hzpow : |z| ^ (2 * n) ≤ (r ^ 2) ^ n := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg z) hzr 2) n
        calc (Nat.centralBinom n : ℝ) / 4 ^ n * |z| ^ (2 * n) ≤ 1 * (r ^ 2) ^ n := by gcongr
          _ = (r ^ 2) ^ n := one_mul _
      have hd := hasDerivAt_tsum_of_isPreconnected hu_bd isOpen_Ioo isPreconnected_Ioo
        hd_all hbd_all ht_mem (hsum_f t ht) ht_mem
      have hg_sum : HasSum (fun n ↦ g n t) (1 / Real.sqrt (1 + t ^ 2)) := by
        have ht2 : |-(t ^ 2 / 4)| < 1 / 4 := by
          rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, sq_abs]
          have : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
          linarith
        have hcb := hasSum_centralBinom_mul_pow ht2
        rw [show 1 - 4 * -(t ^ 2 / 4) = 1 + t ^ 2 by ring] at hcb
        refine hcb.congr_fun fun n ↦ ?_
        dsimp [g]
        rw [show -(t ^ 2 / 4) = (-1 : ℝ) * t ^ 2 / 4 by ring, div_pow, mul_pow, pow_mul]
        ring
      rwa [hg_sum.tsum_eq] at hd
    have hconst : G v - Real.arsinh v = G 0 - Real.arsinh 0 := by
      refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht ↦ ((hderiv_G t ht).sub
          ((Real.hasDerivAt_arsinh t).congr_deriv
            (one_div _).symm)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_) (abs_lt.mp hv) ⟨by norm_num, by norm_num⟩
      exact ((hderiv_G t ht).sub
        ((Real.hasDerivAt_arsinh t).congr_deriv (one_div _).symm)).deriv.trans (sub_self _)
    have hG0 : G 0 = 0 := by
      dsimp [G, f]; simp [tsum_zero]
    rw [hG0, Real.arsinh_zero, sub_zero] at hconst
    have heq : G v = Real.arsinh v := by linarith
    rw [← heq]
    exact (hsum_f v (abs_lt.mp hv)).hasSum
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hrt_pos : 0 < 2 * Real.sqrt (-x) := by
      have hx0 : 0 < -x := neg_pos.mpr hx_neg
      positivity
    have hv_lt : |2 * Real.sqrt (-x)| < 1 := by
      rw [abs_of_pos hrt_pos]
      have hsq : (2 * Real.sqrt (-x)) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        linarith [abs_lt.mp hx]
      nlinarith
    have hv := (hG_neg (2 * Real.sqrt (-x)) hv_lt).div_const (2 * Real.sqrt (-x))
    rw [← arcsinSqrtRatio_of_neg hx_neg] at hv
    refine hv.congr_fun fun n ↦ ?_
    have hsq : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt (by linarith)
    have hx_eq : (2 * Real.sqrt (-x)) ^ (2 * n + 1) =
        (2 * Real.sqrt (-x)) * (4 * -x) ^ n := by
      rw [pow_succ', mul_pow, pow_mul 2 2 n, pow_mul (Real.sqrt (-x)) 2 n, hsq, ← mul_pow]
      norm_num
    rw [hx_eq]
    have hpow : (-1 : ℝ) ^ n * (4 * -x) ^ n = 4 ^ n * x ^ n := by
      rw [show (4 * -x : ℝ) = (-1 : ℝ) * (4 * x) by ring, mul_pow, ← mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_mul, mul_pow]
    have hden1 : (2 * Real.sqrt (-x)) ≠ 0 := hrt_pos.ne'
    have hden2 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hden3 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hrt_x : Real.sqrt (-x) ≠ 0 := Real.sqrt_ne_zero'.mpr (neg_pos.mpr hx_neg)
    symm
    field_simp [hden1, hden2, hden3, hrt_x]
    rw [mul_right_comm ((-1 : ℝ) ^ n), ← mul_pow]
    ring
  · rw [arcsinSqrtRatio_zero]
    have h0 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1 :=
      hasSum_single 0 fun n hn ↦ ite_eq_right hn
    refine h0.congr_fun fun n ↦ ?_
    rcases n with _ | m
    · norm_num
    · simp
  · have hrt_pos : 0 < 2 * Real.sqrt x := by positivity
    have hu_lt : |2 * Real.sqrt x| < 1 := by
      rw [abs_of_pos hrt_pos]
      have hsq : (2 * Real.sqrt x) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hx_pos.le]
        linarith [abs_lt.mp hx]
      nlinarith
    have hu := (hF_pos (2 * Real.sqrt x) hu_lt).div_const (2 * Real.sqrt x)
    rw [← arcsinSqrtRatio_of_pos hx_pos] at hu
    refine hu.congr_fun fun n ↦ ?_
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hx_eq : (2 * Real.sqrt x) ^ (2 * n + 1) = (2 * Real.sqrt x) * (4 * x) ^ n := by
      rw [pow_succ', mul_pow, pow_mul 2 2 n, pow_mul (Real.sqrt x) 2 n, hsq, ← mul_pow]
      norm_num
    rw [hx_eq]
    have hden1 : (2 * Real.sqrt x) ≠ 0 := hrt_pos.ne'
    have hden2 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hden3 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_pow]
    field_simp [hden1, hden2, hden3]

end Papers.arxiv_2401_02470
