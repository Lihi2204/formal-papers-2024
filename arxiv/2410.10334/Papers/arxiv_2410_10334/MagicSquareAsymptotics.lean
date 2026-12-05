module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2410_10334.MagicSquare

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2410_10334.MagicSquareDefectBounds
import Papers.arxiv_2410_10334.MagicSquareMatching

/-!
# Asymptotics of $H(n, r)$, Zero Radius of Convergence, and Shift Ratios

Formalizes Equation `\label{asymp}` and its corollaries from Sections 1–2 (`main.tex` L179–183,
L256, L300) of Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*
(`arXiv:2410.10334v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
combining `MagicSquareMatching.matchingSum_asymptotic` and
`MagicSquareDefectBounds.sum_derangWeight_defect_le`:

* **Equation `\label{asymp}` & corollaries**: establishes the factorial-ratio bound, limit,
  Stirling asymptotic and quantitative `(1 + O(1/n))` ratio bound, `H(n, r) / (n!)^2` asymptotic,
  exponential lower bound / zero radius of convergence for `3 ≤ r`, `r = 2` scaling
  `√n * H(n, 2) / (n!)^2 → √(e / π)`, and the shift asymptotic (`main.tex` L256).

## Main declarations

* `\label{asymp}`: `MagicSquare.magicSquareCount_factorial_ratio_bound`,
  `MagicSquare.tendsto_magicSquareCount_factorial_ratio`,
  `MagicSquare.magicSquareCount_isEquivalent_stirling`,
  `MagicSquare.magicSquareCount_stirling_ratio_bound`,
  `MagicSquare.magicSquareCount_div_sq_factorial_isEquivalent`.
* Zero radius of convergence & `r = 2` / shift scaling:
  `MagicSquare.eventually_exp_lt_magicSquareCount_div_sq_factorial`,
  `MagicSquare.not_summable_magicSquareCount_div_sq_factorial_mul_pow`,
  `MagicSquare.tendsto_sqrt_mul_magicSquareCount_two_div_sq_factorial`,
  `MagicSquare.tendsto_magicSquareCount_div_shift`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`):

* `\label{asymp}` (Section 1, L180–181): `magicSquareCount_factorial_ratio_bound`,
  `tendsto_magicSquareCount_factorial_ratio`, `magicSquareCount_isEquivalent_stirling`,
  `magicSquareCount_stirling_ratio_bound`.
* Section 1, L182–183: `eventually_exp_lt_magicSquareCount_div_sq_factorial`,
  `not_summable_magicSquareCount_div_sq_factorial_mul_pow`,
  `tendsto_sqrt_mul_magicSquareCount_two_div_sq_factorial`.
* Section 2, L256: `tendsto_magicSquareCount_div_shift`.
* Section 2, L300: `magicSquareCount_div_sq_factorial_isEquivalent`.

## Formalization Notes

None.
-/

public section

open Filter Asymptotics
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2410_10334.MagicSquare

/-! ### Equation `\label{asymp}` and Corollaries -/

section MainAsymptotics

/-- **Equation `\label{asymp}` (quantitative factorial-ratio bound)**: for `2 ≤ r`, there exists
`C > 0` such that
$$\left|\frac{(r!)^{2n}}{(nr)!} H(n, r) - \exp\left(\frac{(r-1)^2}{2}\right)\right|
  \le \frac{C}{n}$$
for all `n ≥ 1`. -/
theorem magicSquareCount_factorial_ratio_bound {r : ℕ} (hr : 2 ≤ r) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |(((r ! : ℕ) : ℝ) ^ (2 * n) / (((n * r)! : ℕ) : ℝ)) * (magicSquareCount n r : ℝ) -
        Real.exp (((r : ℝ) - 1) ^ 2 / 2)| ≤ C / (n : ℝ) := by
  obtain ⟨C₁, hC₁, hmatch⟩ := matchingSum_asymptotic hr
  obtain ⟨C₂, hC₂, hdef⟩ := sum_derangWeight_defect_le hr
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun n hn ↦ ?_⟩
  rw [magicSquareCount_ratio_eq_sum_derangWeight n r,
    sum_derangWeight_eq_matchingSum_add_defectWeightSum n hr]
  calc |matchingSum n r + defectWeightSum n r - Real.exp (((r : ℝ) - 1) ^ 2 / 2)|
      = |(matchingSum n r - Real.exp (((r : ℝ) - 1) ^ 2 / 2)) + defectWeightSum n r| := by
        ring_nf
    _ ≤ |matchingSum n r - Real.exp (((r : ℝ) - 1) ^ 2 / 2)| + defectWeightSum n r := by
        simpa only [abs_of_nonneg (defectWeightSum_nonneg n r)] using abs_add_le
          (matchingSum n r - Real.exp (((r : ℝ) - 1) ^ 2 / 2)) (defectWeightSum n r)
    _ ≤ (C₁ + C₂) / (n : ℝ) :=
        (add_le_add (hmatch n hn) (hdef n hn)).trans_eq (add_div _ _ _).symm

/-- **Equation `\label{asymp}` (limit form)**: for `2 ≤ r`,
$\frac{(r!)^{2n}}{(nr)!} H(n, r) \to \exp((r - 1)^2 / 2)$ as $n \to \infty$. -/
theorem tendsto_magicSquareCount_factorial_ratio {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (((r ! : ℕ) : ℝ) ^ (2 * n) / (((n * r)! : ℕ) : ℝ)) *
        (magicSquareCount n r : ℝ))
      atTop (𝓝 (Real.exp (((r : ℝ) - 1) ^ 2 / 2))) := by
  obtain ⟨C, _, hC⟩ := magicSquareCount_factorial_ratio_bound hr
  have hlim : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using
      (tendsto_const_nhds (x := Real.exp (((r : ℝ) - 1) ^ 2 / 2))).sub hlim)
    (by simpa only [add_zero] using
      (tendsto_const_nhds (x := Real.exp (((r : ℝ) - 1) ^ 2 / 2))).add hlim)
    ((eventually_ge_atTop 1).mono fun n hn ↦ by linarith [(abs_sub_le_iff.mp (hC n hn)).2])
    ((eventually_ge_atTop 1).mono fun n hn ↦ by linarith [(abs_sub_le_iff.mp (hC n hn)).1])

private lemma stirling_term_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    Real.sqrt (2 * ((n * r : ℕ) : ℝ) * Real.pi) *
        (((n * r : ℕ) : ℝ) / Real.exp 1) ^ (n * r) *
        Real.exp (((r : ℝ) - 1) ^ 2 / 2) / (((r ! : ℕ) : ℝ) ^ (2 * n)) =
      Real.sqrt (2 * Real.pi) * (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) *
        (n : ℝ) ^ ((n : ℝ) * r + 1 / 2) *
        Real.exp (-(n : ℝ) * r + ((r : ℝ) - 1) ^ 2 / 2) / (((r ! : ℕ) : ℝ) ^ (2 * n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < r := by positivity
  have hsqrt : Real.sqrt (2 * ((n * r : ℕ) : ℝ) * Real.pi) =
      Real.sqrt (2 * Real.pi) * Real.sqrt r * Real.sqrt n := by
    rw [Nat.cast_mul, show 2 * ((n : ℝ) * r) * Real.pi = (2 * Real.pi) * (r : ℝ) * (n : ℝ) by
      ring, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hexp_nr : (Real.exp 1) ^ (n * r) = Real.exp ((n : ℝ) * r) := by
    rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
  have hr_pow : (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) = (r : ℝ) ^ (n * r) * Real.sqrt r := by
    rw [Real.rpow_add hr_pos, Real.sqrt_eq_rpow,
      show (n : ℝ) * r = ((n * r : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hn_pow : (n : ℝ) ^ ((n : ℝ) * r + 1 / 2) = (n : ℝ) ^ (n * r) * Real.sqrt n := by
    rw [Real.rpow_add hn_pos, Real.sqrt_eq_rpow,
      show (n : ℝ) * r = ((n * r : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hexp_sum : Real.exp (-(n : ℝ) * r + ((r : ℝ) - 1) ^ 2 / 2) =
      Real.exp (((r : ℝ) - 1) ^ 2 / 2) / Real.exp ((n : ℝ) * r) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hrfac : (((r ! : ℕ) : ℝ) ^ (2 * n)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hexp_ne : Real.exp ((n : ℝ) * r) ≠ 0 := Real.exp_ne_zero _
  rw [hsqrt, div_pow, Nat.cast_mul, mul_pow, hexp_nr, hr_pow, hn_pow, hexp_sum]
  field_simp [hrfac, hexp_ne]

/-- **Equation `\label{asymp}` (Stirling asymptotic)**: for `2 ≤ r`,
$$H(n, r) \sim \frac{\sqrt{2\pi}\, r^{nr + 1/2} n^{nr + 1/2} e^{-nr + (r - 1)^2 / 2}}{(r!)^{2n}}$$
as $n \to \infty$. -/
theorem magicSquareCount_isEquivalent_stirling {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ ↦ (magicSquareCount n r : ℝ)) ~[atTop]
      fun n : ℕ ↦
        Real.sqrt (2 * Real.pi) * (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) *
          (n : ℝ) ^ ((n : ℝ) * r + 1 / 2) *
          Real.exp (-(n : ℝ) * r + ((r : ℝ) - 1) ^ 2 / 2) / (((r ! : ℕ) : ℝ) ^ (2 * n)) := by
  have hratio : (fun n : ℕ ↦ (((r ! : ℕ) : ℝ) ^ (2 * n) / (((n * r)! : ℕ) : ℝ)) *
        (magicSquareCount n r : ℝ)) ~[atTop]
      fun _ ↦ Real.exp (((r : ℝ) - 1) ^ 2 / 2) :=
    (isEquivalent_const_iff_tendsto (Real.exp_ne_zero _)).mpr
      (tendsto_magicSquareCount_factorial_ratio hr)
  have hnr_atTop : Tendsto (fun n : ℕ ↦ n * r) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_right n (by omega))⟩
  have hstirl : (fun n : ℕ ↦ (((n * r)! : ℕ) : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.sqrt (2 * ((n * r : ℕ) : ℝ) * Real.pi) *
        (((n * r : ℕ) : ℝ) / Real.exp 1) ^ (n * r) :=
    Stirling.factorial_isEquivalent_stirling.comp_tendsto hnr_atTop
  have hprod := (hratio.mul hstirl).div
    (IsEquivalent.refl (u := fun n : ℕ ↦ ((r ! : ℕ) : ℝ) ^ (2 * n)))
  refine (hprod.congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  · have hrfac : (((r ! : ℕ) : ℝ) ^ (2 * n)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
    have hnrfac : (((n * r)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Pi.mul_apply, Pi.div_apply]; field_simp [hrfac, hnrfac]
  · simp only [Pi.mul_apply, Pi.div_apply]
    rw [← stirling_term_eq hn hr]
    ring

private lemma stirlingSeq_div_sqrt_pi_bound {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ Stirling.stirlingSeq m / Real.sqrt Real.pi ∧
      Stirling.stirlingSeq m / Real.sqrt Real.pi ≤ 1 + 1 / (6 * (m : ℝ)) := by
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hst_ge := Stirling.sqrt_pi_le_stirlingSeq (by omega : m ≠ 0)
  have hst_pos : 0 < Stirling.stirlingSeq m := lt_of_lt_of_le hpi_pos hst_ge
  refine ⟨(one_le_div hpi_pos).mpr hst_ge, ?_⟩
  have hK (K : ℕ) :
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + K)) ≤
        1 / (12 * (m : ℝ)) := by
    let f (j : ℕ) : ℝ := Real.log (Stirling.stirlingSeq (m + j))
    let g (j : ℕ) : ℝ := 1 / (12 * ((m + j : ℕ) : ℝ))
    have hstep : ∀ j ∈ Finset.range K, f j - f (j + 1) ≤ g j - g (j + 1) := fun j _ ↦ by
      have h1 : ((m + j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((m + j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      calc f j - f (j + 1)
          = Real.log (Stirling.stirlingSeq (m + j)) -
              Real.log (Stirling.stirlingSeq ((m + j) + 1)) := rfl
        _ ≤ 1 / (12 * ((m + j : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) + 1)) :=
            Stirling.log_stirlingSeq_sdiff_le (m + j)
        _ = g j - g (j + 1) := by dsimp only [g]; push_cast; field_simp [h1, h2]; ring
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub' f K, Finset.sum_range_sub' g K] at hsum
    have hgK : 0 ≤ g K := by dsimp only [g]; positivity
    dsimp only [f, g] at hsum
    simp only [Nat.add_zero] at hsum
    linarith
  have hadd : Tendsto (fun K : ℕ ↦ m + K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ by omega⟩
  have hlim : Tendsto (fun K : ℕ ↦ Real.log (Stirling.stirlingSeq m) -
      Real.log (Stirling.stirlingSeq (m + K))) atTop
      (𝓝 (Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub
      ((Real.continuousAt_log hpi_pos.ne').tendsto.comp
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hadd))
  have hlog : Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi) ≤ 1 / (12 * (m : ℝ)) := by
    rw [Real.log_div hst_pos.ne' hpi_pos.ne']
    exact le_of_tendsto hlim (Eventually.of_forall hK)
  have hexp := (Real.log_le_iff_le_exp (div_pos hst_pos hpi_pos)).mp hlog
  let t : ℝ := 1 / (12 * (m : ℝ))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht_le : t ≤ 1 / 12 := by
    dsimp only [t]; rw [div_le_iff₀ (by positivity)]; linarith
  have hneg : 1 - t ≤ (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-t)]
  have hmul_le : (1 - t) * Real.exp t ≤ 1 :=
    (mul_le_mul_of_nonneg_right hneg (Real.exp_pos t).le).trans_eq
      (inv_mul_cancel₀ (Real.exp_ne_zero t))
  have hmul_ge : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hexp_ub : Real.exp t ≤ 1 + 2 * t :=
    le_of_mul_le_mul_left (hmul_le.trans hmul_ge) (by linarith)
  exact hexp.trans (hexp_ub.trans_eq (by dsimp only [t]; ring))

/-- **Equation `\label{asymp}` (quantitative Stirling ratio bound)**: for `2 ≤ r`, there exists
`C > 0` such that
$$\left|\frac{H(n, r)}{\sqrt{2\pi}\, r^{nr + 1/2} n^{nr + 1/2} e^{-nr + (r - 1)^2 / 2} / (r!)^{2n}}
  - 1\right| \le \frac{C}{n}$$
for all `n ≥ 1`. -/
theorem magicSquareCount_stirling_ratio_bound {r : ℕ} (hr : 2 ≤ r) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |(magicSquareCount n r : ℝ) /
          (Real.sqrt (2 * Real.pi) * (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) *
            (n : ℝ) ^ ((n : ℝ) * r + 1 / 2) *
            Real.exp (-(n : ℝ) * r + ((r : ℝ) - 1) ^ 2 / 2) /
            (((r ! : ℕ) : ℝ) ^ (2 * n))) - 1| ≤ C / (n : ℝ) := by
  obtain ⟨C₁, hC₁, hfac⟩ := magicSquareCount_factorial_ratio_bound hr
  let E : ℝ := Real.exp (((r : ℝ) - 1) ^ 2 / 2)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨2 * C₁ / E + 1 / 12, by positivity, fun n hn ↦ ?_⟩
  have hnr1 : 1 ≤ n * r := Nat.mul_pos hn (by omega)
  obtain ⟨hv1, hv2⟩ := stirlingSeq_div_sqrt_pi_bound hnr1
  let u : ℝ :=
    ((((r ! : ℕ) : ℝ) ^ (2 * n) / (((n * r)! : ℕ) : ℝ)) * (magicSquareCount n r : ℝ)) / E
  let v : ℝ := Stirling.stirlingSeq (n * r) / Real.sqrt Real.pi
  have hratio : (magicSquareCount n r : ℝ) /
      (Real.sqrt (2 * Real.pi) * (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) *
        (n : ℝ) ^ ((n : ℝ) * r + 1 / 2) *
        Real.exp (-(n : ℝ) * r + ((r : ℝ) - 1) ^ 2 / 2) / (((r ! : ℕ) : ℝ) ^ (2 * n))) =
      u * v := by
    rw [← stirling_term_eq hn hr]
    dsimp only [u, v, E, Stirling.stirlingSeq]
    rw [show Real.sqrt (2 * ((n * r : ℕ) : ℝ) * Real.pi) =
        Real.sqrt Real.pi * Real.sqrt (2 * ((n * r : ℕ) : ℝ)) by
      rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring]
    have h1 : (((r ! : ℕ) : ℝ) ^ (2 * n)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
    have h2 : (((n * r)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : Real.sqrt (2 * ((n * r : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h4 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h5 : (((n * r : ℕ) : ℝ) / Real.exp 1) ^ (n * r) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h5, hE.ne']
  have hu : |u - 1| ≤ (C₁ / E) / (n : ℝ) := by
    rw [show u - 1 = ((((r ! : ℕ) : ℝ) ^ (2 * n) / (((n * r)! : ℕ) : ℝ)) *
        (magicSquareCount n r : ℝ) - E) / E by dsimp only [u]; field_simp [hE.ne'],
      abs_div, abs_of_pos hE, div_right_comm C₁ E (n : ℝ)]
    exact div_le_div_of_nonneg_right (hfac n hn) hE.le
  have hv_sub : |v - 1| ≤ (1 / 12 : ℝ) / (n : ℝ) := by
    have h6r : 12 * (n : ℝ) ≤ 6 * ((n * r : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      rw [Nat.cast_mul]; nlinarith
    have hv_n : v ≤ 1 + 1 / (12 * (n : ℝ)) := hv2.trans (by gcongr)
    rw [abs_of_nonneg (sub_nonneg.mpr hv1)]
    linarith [show 1 / (12 * (n : ℝ)) = (1 / 12 : ℝ) / (n : ℝ) by ring]
  have hv_abs : |v| ≤ 2 := by
    have hle1 : 1 / (6 * ((n * r : ℕ) : ℝ)) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      have hnr_real : (1 : ℝ) ≤ ((n * r : ℕ) : ℝ) := by exact_mod_cast hnr1
      linarith
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [hratio]
  calc |u * v - 1| = |(u - 1) * v + (v - 1)| := by ring_nf
    _ ≤ |(u - 1) * v| + |v - 1| := abs_add_le _ _
    _ = |u - 1| * |v| + |v - 1| := by rw [abs_mul]
    _ ≤ ((C₁ / E) / (n : ℝ)) * 2 + (1 / 12 : ℝ) / (n : ℝ) := by gcongr
    _ = (2 * C₁ / E + 1 / 12) / (n : ℝ) := by ring

/-- **Intermediate Stirling quotient asymptotic (`main.tex` L300)**: for `2 ≤ r`,
$$\frac{H(n, r)}{(n!)^2} \sim
  \frac{r^{nr + 1/2} n^{n(r - 2) - 1/2} e^{(r - 1)^2 / 2}}{\sqrt{2\pi}\, (r!)^{2n} e^{n(r - 2)}}$$
as $n \to \infty$. -/
theorem magicSquareCount_div_sq_factorial_isEquivalent {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ ↦ (magicSquareCount n r : ℝ) / (((n ! : ℕ) : ℝ) ^ 2)) ~[atTop]
      fun n : ℕ ↦
        (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) * (n : ℝ) ^ ((n : ℝ) * ((r : ℝ) - 2) - 1 / 2) *
          Real.exp (((r : ℝ) - 1) ^ 2 / 2) /
          (Real.sqrt (2 * Real.pi) * ((r ! : ℕ) : ℝ) ^ (2 * n) *
            Real.exp ((n : ℝ) * ((r : ℝ) - 2))) := by
  have hstirl2 :=
    Stirling.factorial_isEquivalent_stirling.mul Stirling.factorial_isEquivalent_stirling
  have hdiv := (magicSquareCount_isEquivalent_stirling hr).div hstirl2
  refine (hdiv.congr_left (Eventually.of_forall fun n ↦ by
    simp only [Pi.div_apply, Pi.mul_apply]; ring)).congr_right
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_pos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpi2 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hsqrt_prod :
      (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) *
        (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) =
      2 * Real.pi * (n : ℝ) ^ (2 * n + 1) * Real.exp (-(2 * (n : ℝ))) := by
    have hsq : Real.sqrt (2 * (n : ℝ) * Real.pi) * Real.sqrt (2 * (n : ℝ) * Real.pi) =
        2 * (n : ℝ) * Real.pi := Real.mul_self_sqrt (by positivity)
    have hexp2 : ((Real.exp 1) ^ n)⁻¹ * ((Real.exp 1) ^ n)⁻¹ = Real.exp (-(2 * (n : ℝ))) := by
      rw [← mul_inv, ← pow_add, ← two_mul, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
      push_cast; rfl
    rw [div_pow, div_eq_mul_inv, show Real.sqrt (2 * (n : ℝ) * Real.pi) *
        ((n : ℝ) ^ n * ((Real.exp 1) ^ n)⁻¹) *
        (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) ^ n * ((Real.exp 1) ^ n)⁻¹)) =
        (Real.sqrt (2 * (n : ℝ) * Real.pi) * Real.sqrt (2 * (n : ℝ) * Real.pi)) *
        ((n : ℝ) ^ n * (n : ℝ) ^ n) * (((Real.exp 1) ^ n)⁻¹ * ((Real.exp 1) ^ n)⁻¹) by ring,
      hsq, ← pow_add, ← two_mul, hexp2, pow_succ]
    ring
  have hn_rpow : (n : ℝ) ^ ((n : ℝ) * r + 1 / 2) / ((n : ℝ) ^ (2 * n + 1)) =
      (n : ℝ) ^ ((n : ℝ) * ((r : ℝ) - 2) - 1 / 2) := by
    rw [← Real.rpow_natCast (n : ℝ) (2 * n + 1), ← Real.rpow_sub hn_pos]; congr 1; push_cast; ring
  have hexp_quot : Real.exp (-(n : ℝ) * r + ((r : ℝ) - 1) ^ 2 / 2) / Real.exp (-(2 * (n : ℝ))) =
      Real.exp (((r : ℝ) - 1) ^ 2 / 2) / Real.exp ((n : ℝ) * ((r : ℝ) - 2)) := by
    rw [← Real.exp_sub, ← Real.exp_sub]; congr 1; ring
  have hr_ne : ((r ! : ℕ) : ℝ) ^ (2 * n) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hpi_ne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hn_pow_ne : (n : ℝ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
  have hsqrt_div : Real.sqrt (2 * Real.pi) / (2 * Real.pi) = 1 / Real.sqrt (2 * Real.pi) := by
    rw [div_eq_div_iff hpi_ne hpi_pos.ne', one_mul, hpi2]
  simp only [Pi.div_apply, Pi.mul_apply]
  rw [hsqrt_prod, div_div]
  calc _ = (Real.sqrt (2 * Real.pi) / (2 * Real.pi)) *
          ((r : ℝ) ^ ((n : ℝ) * r + 1 / 2) / ((r ! : ℕ) : ℝ) ^ (2 * n)) *
          ((n : ℝ) ^ ((n : ℝ) * r + 1 / 2) / (n : ℝ) ^ (2 * n + 1)) *
          (Real.exp (-(n : ℝ) * r + ((r : ℝ) - 1) ^ 2 / 2) / Real.exp (-(2 * (n : ℝ)))) := by
        field_simp [hr_ne, hpi_ne, hn_pow_ne]
    _ = _ := by rw [hsqrt_div, hn_rpow, hexp_quot]; ring

/-- **Exponential growth lower bound (`main.tex` L182)**: for `3 ≤ r` and any `c : ℝ`,
eventually $e^{cn} < H(n, r) / (n!)^2$. -/
theorem eventually_exp_lt_magicSquareCount_div_sq_factorial {r : ℕ} (hr : 3 ≤ r) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (c * (n : ℝ)) < (magicSquareCount n r : ℝ) / (((n ! : ℕ) : ℝ) ^ 2) := by
  let g : ℕ → ℝ := fun n ↦
    (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) * (n : ℝ) ^ ((n : ℝ) * ((r : ℝ) - 2) - 1 / 2) *
      Real.exp (((r : ℝ) - 1) ^ 2 / 2) /
      (Real.sqrt (2 * Real.pi) * ((r ! : ℕ) : ℝ) ^ (2 * n) * Real.exp ((n : ℝ) * ((r : ℝ) - 2)))
  have heq := magicSquareCount_div_sq_factorial_isEquivalent (r := r) (by omega)
  have hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n := (eventually_ge_atTop 1).mono fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; dsimp only [g]; positivity
  have hhalf : ∀ᶠ n : ℕ in atTop,
      g n / 2 < (magicSquareCount n r : ℝ) / (((n ! : ℕ) : ℝ) ^ 2) := by
    have ht := (isEquivalent_iff_tendsto_one (hg_pos.mono fun _ h ↦ h.ne')).mp heq
    have hgt := (tendsto_order.mp ht).1 (1 / 2) (by norm_num)
    filter_upwards [hgt, hg_pos] with n h12 hg0
    dsimp only [Pi.div_apply] at h12; rw [lt_div_iff₀ hg0] at h12; linarith
  let K : ℝ := (r : ℝ) ^ (1 / 2 : ℝ) * Real.exp (((r : ℝ) - 1) ^ 2 / 2) /
    (2 * Real.sqrt (2 * Real.pi))
  let A : ℝ := (r : ℝ) ^ r / (((r ! : ℕ) : ℝ) ^ 2 * Real.exp ((r : ℝ) - 2 + c))
  have hK : 0 < K := by positivity
  have hA : 0 < A := by positivity
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp (tendsto_natCast_atTop_atTop : Tendsto Nat.cast atTop
    (atTop : Filter ℝ)) (max 2 (2 / A))
  have hpow2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n - 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
  obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp hpow2 (2 / (K * A))
  filter_upwards [hhalf, eventually_ge_atTop (max 2 (max N₁ N₂))] with n hn_half hn_ge
  have hn1 : 1 ≤ n := by omega
  have hr_pos : (0 : ℝ) < r := by positivity
  have hAn2 : 2 ≤ A * (n : ℝ) := by
    have h2A := le_trans (le_max_right _ _) (hN₁ n (by omega))
    rwa [div_le_iff₀ hA, mul_comm] at h2A
  have hK2 : 1 < K * A * (2 : ℝ) ^ (n - 1) := by
    have h := hN₂ n (by omega); rw [div_le_iff₀ (mul_pos hK hA)] at h; linarith
  have hg_gt : Real.exp (c * (n : ℝ)) < g n / 2 := by
    have hrpow_r : (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) =
        ((r : ℝ) ^ r) ^ n * (r : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_add hr_pos, show (n : ℝ) * r = ((n * r : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast, mul_comm n r, pow_mul]
    have hrpow_n : (n : ℝ) ^ (n - 1) ≤ (n : ℝ) ^ ((n : ℝ) * ((r : ℝ) - 2) - 1 / 2) := by
      rw [← Real.rpow_natCast (n : ℝ) (n - 1)]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
      have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      rw [Nat.cast_sub hn1, Nat.cast_one]; nlinarith
    have hexp_n : Real.exp ((n : ℝ) * ((r : ℝ) - 2)) * Real.exp (c * (n : ℝ)) =
        (Real.exp ((r : ℝ) - 2 + c)) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    have hg_div : g n / 2 / Real.exp (c * (n : ℝ)) =
        K * A ^ n * (n : ℝ) ^ ((n : ℝ) * ((r : ℝ) - 2) - 1 / 2) := by
      dsimp only [g, K, A]
      rw [hrpow_r, div_pow, mul_pow, pow_mul (((r ! : ℕ) : ℝ)) 2 n, ← hexp_n]
      have hrf : ((r ! : ℕ) : ℝ) ^ (2 * n) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
      have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hrf, Real.exp_ne_zero _, hpi]
    have hAn : (2 : ℝ) ^ (n - 1) ≤ (A * (n : ℝ)) ^ (n - 1) := pow_le_pow_left₀ zero_le_two hAn2 _
    have hgt1 : 1 < g n / 2 / Real.exp (c * (n : ℝ)) := by
      rw [hg_div]
      calc 1 < K * A * (2 : ℝ) ^ (n - 1) := hK2
        _ ≤ K * (A * A ^ (n - 1)) * (n : ℝ) ^ (n - 1) := by
            have := mul_le_mul_of_nonneg_left hAn (mul_pos hK hA).le
            rw [mul_pow] at this; linarith
        _ = K * A ^ n * (n : ℝ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn1]
        _ ≤ K * A ^ n * (n : ℝ) ^ ((n : ℝ) * ((r : ℝ) - 2) - 1 / 2) := by gcongr
    rwa [one_lt_div (Real.exp_pos _)] at hgt1
  exact hg_gt.trans hn_half

/-- **Zero radius of convergence (`main.tex` L182–183)**: for `3 ≤ r` and any `x ≠ 0`, the power
series $\sum_{n \ge 0} \frac{H(n, r)}{(n!)^2} x^n$ diverges. -/
theorem not_summable_magicSquareCount_div_sq_factorial_mul_pow {r : ℕ} (hr : 3 ≤ r)
    {x : ℝ} (hx : x ≠ 0) :
    ¬ Summable (fun n : ℕ ↦ ((magicSquareCount n r : ℝ) / (((n ! : ℕ) : ℝ) ^ 2)) * x ^ n) := by
  intro hs
  have hlt1 : ∀ᶠ n : ℕ in atTop,
      ‖((magicSquareCount n r : ℝ) / (((n ! : ℕ) : ℝ) ^ 2)) * x ^ n‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_atTop_zero).eventually_lt_const one_pos
  let c : ℝ := abs (Real.log (abs x)) + 1
  obtain ⟨n, h1, h2⟩ := (hlt1.and (eventually_exp_lt_magicSquareCount_div_sq_factorial hr c)).exists
  have hlog : -c ≤ Real.log (abs x) := by dsimp only [c]; linarith [neg_abs_le (Real.log (abs x))]
  have hpow_ge : Real.exp (-c * (n : ℝ)) ≤ (abs x) ^ n := by
    rw [mul_comm (-c), Real.exp_nat_mul, ← Real.exp_log (abs_pos.mpr hx)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hlog) n
  have hge1 : 1 ≤ ‖((magicSquareCount n r : ℝ) / (((n ! : ℕ) : ℝ) ^ 2)) * x ^ n‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    have hprod1 : Real.exp (c * (n : ℝ)) * Real.exp (-c * (n : ℝ)) = 1 := by
      rw [← Real.exp_add, show c * (n : ℝ) + -c * (n : ℝ) = 0 by ring, Real.exp_zero]
    exact hprod1.symm.trans_le (mul_le_mul h2.le hpow_ge (Real.exp_pos _).le (by positivity))
  linarith

/-- **Stirling scaling for `r = 2` (`main.tex` L183)**:
$\sqrt{n}\, H(n, 2) / (n!)^2 \to \sqrt{e / \pi}$ as $n \to \infty$. -/
theorem tendsto_sqrt_mul_magicSquareCount_two_div_sq_factorial :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ((magicSquareCount n 2 : ℝ) / (((n ! : ℕ) : ℝ) ^ 2)))
      atTop (𝓝 (Real.sqrt (Real.exp 1 / Real.pi))) := by
  have heq := (IsEquivalent.refl (u := fun n : ℕ ↦ Real.sqrt (n : ℝ))).mul
    (magicSquareCount_div_sq_factorial_isEquivalent (r := 2) (by norm_num))
  refine IsEquivalent.tendsto_const (heq.congr_right ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2pow : (2 : ℝ) ^ ((n : ℝ) * 2 + 1 / 2) = (2 : ℝ) ^ (2 * n) * Real.sqrt 2 := by
    rw [Real.rpow_add zero_lt_two, Real.sqrt_eq_rpow,
      show (n : ℝ) * 2 = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hn_rpow : Real.sqrt (n : ℝ) * (n : ℝ) ^ ((n : ℝ) * ((2 : ℝ) - 2) - 1 / 2) = 1 := by
    rw [sub_self, mul_zero, zero_sub, Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  have hexp_half : Real.exp (((2 : ℝ) - 1) ^ 2 / 2) = Real.sqrt (Real.exp 1) := by
    symm; rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
    norm_num
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h2n : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [Pi.mul_apply, Nat.cast_ofNat, Function.const_apply]
  rw [show Real.sqrt (n : ℝ) * ((2 : ℝ) ^ ((n : ℝ) * 2 + 1 / 2) *
      (n : ℝ) ^ ((n : ℝ) * ((2 : ℝ) - 2) - 1 / 2) * Real.exp (((2 : ℝ) - 1) ^ 2 / 2) /
      (Real.sqrt (2 * Real.pi) * ((2 ! : ℕ) : ℝ) ^ (2 * n) *
        Real.exp ((n : ℝ) * ((2 : ℝ) - 2)))) =
      (Real.sqrt (n : ℝ) * (n : ℝ) ^ ((n : ℝ) * ((2 : ℝ) - 2) - 1 / 2)) *
        (((2 : ℝ) ^ (2 * n) / ((2 ! : ℕ) : ℝ) ^ (2 * n)) * (Real.sqrt 2 / Real.sqrt 2) *
          (Real.sqrt (Real.exp 1) / Real.sqrt Real.pi)) by
      rw [h2pow, Real.sqrt_mul zero_le_two Real.pi, hexp_half, sub_self, mul_zero,
        Real.exp_zero, mul_one]; ring,
    hn_rpow, show ((2 ! : ℕ) : ℝ) ^ (2 * n) = (2 : ℝ) ^ (2 * n) by norm_num,
    div_self h2n, div_self hs2, ← Real.sqrt_div (Real.exp_pos 1).le]
  ring

/-- **Shift asymptotic (`main.tex` L256)**: for `2 ≤ r` and `m : ℕ`,
$$\frac{H(n, r)}{(n!)^2} \sim \frac{H(n - m, r)}{((n - m)!)^2} \frac{r^{mr}}{(r!)^{2m}}
  n^{m(r - 2)}$$
as $n \to \infty$. -/
theorem tendsto_magicSquareCount_div_shift {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    Tendsto (fun n : ℕ ↦
        ((magicSquareCount n r : ℝ) / (((n ! : ℕ) : ℝ) ^ 2)) /
          (((magicSquareCount (n - m) r : ℝ) / ((((n - m)! : ℕ) : ℝ) ^ 2)) *
            ((r : ℝ) ^ (m * r) / (((r ! : ℕ) : ℝ) ^ (2 * m))) *
            (n : ℝ) ^ ((m : ℝ) * ((r : ℝ) - 2))))
      atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun n ↦ (magicSquareCount n r : ℝ) / (((n ! : ℕ) : ℝ) ^ 2)
  let g : ℕ → ℝ := fun n ↦
    (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) * (n : ℝ) ^ ((n : ℝ) * ((r : ℝ) - 2) - 1 / 2) *
      Real.exp (((r : ℝ) - 1) ^ 2 / 2) /
      (Real.sqrt (2 * Real.pi) * ((r ! : ℕ) : ℝ) ^ (2 * n) * Real.exp ((n : ℝ) * ((r : ℝ) - 2)))
  let cm : ℝ := (r : ℝ) ^ (m * r) / (((r ! : ℕ) : ℝ) ^ (2 * m))
  have ha_eq : a ~[atTop] g := magicSquareCount_div_sq_factorial_isEquivalent hr
  have ham_eq : (fun n : ℕ ↦ a (n - m)) ~[atTop] (fun n : ℕ ↦ g (n - m)) :=
    ha_eq.comp_tendsto (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + m, fun n hn ↦ by omega⟩)
  have hquot_eq := ha_eq.div ((ham_eq.mul (IsEquivalent.refl (u := fun _ : ℕ ↦ cm))).mul
    (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ) ^ ((m : ℝ) * ((r : ℝ) - 2)))))
  have hlim_g : Tendsto
      (fun n : ℕ ↦ g n / (g (n - m) * cm * (n : ℝ) ^ ((m : ℝ) * ((r : ℝ) - 2)))) atTop (𝓝 1) := by
    have hpow_exp : Tendsto (fun n : ℕ ↦ ((1 + (-m : ℝ) / (n : ℝ)) ^ n) ^ (-((r : ℝ) - 2)))
        atTop (𝓝 (Real.exp ((m : ℝ) * ((r : ℝ) - 2)))) := by
      have h2 := (Real.tendsto_one_add_div_pow_exp (-m : ℝ)).rpow_const
        (p := -((r : ℝ) - 2)) (Or.inl (Real.exp_pos _).ne')
      rwa [← Real.exp_mul, show (-m : ℝ) * -((r : ℝ) - 2) = (m : ℝ) * ((r : ℝ) - 2) by ring] at h2
    have hrem : Tendsto (fun n : ℕ ↦ (1 - (m : ℝ) / (n : ℝ)) ^ ((m : ℝ) * ((r : ℝ) - 2) + 1 / 2))
        atTop (𝓝 1) := by
      have hbase : Tendsto (fun n : ℕ ↦ 1 - (m : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using hbase.rpow_const (Or.inl one_ne_zero)
    have hprod : Tendsto (fun n : ℕ ↦ Real.exp (-((m : ℝ) * ((r : ℝ) - 2))) *
        ((1 + (-m : ℝ) / (n : ℝ)) ^ n) ^ (-((r : ℝ) - 2)) *
        (1 - (m : ℝ) / (n : ℝ)) ^ ((m : ℝ) * ((r : ℝ) - 2) + 1 / 2)) atTop (𝓝 1) := by
      have hlim := ((tendsto_const_nhds (x := Real.exp (-((m : ℝ) * ((r : ℝ) - 2))))).mul
        hpow_exp).mul hrem
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hlim
    refine hprod.congr' ((eventually_ge_atTop (m + 1)).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < r := by positivity
    have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub (by omega)
    have h1mn_pos : 0 < 1 - (m : ℝ) / (n : ℝ) := by
      rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast (by omega : m < n)
    have h1mn_eq : 1 - (m : ℝ) / (n : ℝ) = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
      rw [hnm_cast, one_sub_div hn_pos.ne']
    have hr_canc : (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) /
        ((r : ℝ) ^ (((n - m : ℕ) : ℝ) * r + 1 / 2) * (r : ℝ) ^ (m * r)) = 1 := by
      rw [← Real.rpow_natCast (r : ℝ) (m * r), ← Real.rpow_add hr_pos, hnm_cast,
        show ((n : ℝ) - m) * r + 1 / 2 + ((m * r : ℕ) : ℝ) = (n : ℝ) * r + 1 / 2 by
          push_cast; ring, div_self (Real.rpow_pos_of_pos hr_pos _).ne']
    have hrfac_canc : (((r ! : ℕ) : ℝ) ^ (2 * (n - m)) * ((r ! : ℕ) : ℝ) ^ (2 * m)) /
        ((r ! : ℕ) : ℝ) ^ (2 * n) = 1 := by
      rw [← pow_add, show 2 * (n - m) + 2 * m = 2 * n by omega,
        div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)))]
    have hexp_canc : Real.exp (((n - m : ℕ) : ℝ) * ((r : ℝ) - 2)) /
        Real.exp ((n : ℝ) * ((r : ℝ) - 2)) = Real.exp (-((m : ℝ) * ((r : ℝ) - 2))) := by
      rw [← Real.exp_sub, hnm_cast]; congr 1; ring
    have hn_pow_eq : (n : ℝ) ^ ((n : ℝ) * ((r : ℝ) - 2) - 1 / 2) /
        (((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℝ) * ((r : ℝ) - 2) - 1 / 2) *
          (n : ℝ) ^ ((m : ℝ) * ((r : ℝ) - 2))) =
        ((1 + (-m : ℝ) / (n : ℝ)) ^ n) ^ (-((r : ℝ) - 2)) *
          (1 - (m : ℝ) / (n : ℝ)) ^ ((m : ℝ) * ((r : ℝ) - 2) + 1 / 2) := by
      have hsub_n : (n : ℝ) ^ ((n : ℝ) * ((r : ℝ) - 2) - 1 / 2) /
          (n : ℝ) ^ ((m : ℝ) * ((r : ℝ) - 2)) =
          (n : ℝ) ^ (((n - m : ℕ) : ℝ) * ((r : ℝ) - 2) - 1 / 2) := by
        rw [← Real.rpow_sub hn_pos, hnm_cast]; congr 1; ring
      have hq : (n : ℝ) ^ (((n - m : ℕ) : ℝ) * ((r : ℝ) - 2) - 1 / 2) /
          ((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℝ) * ((r : ℝ) - 2) - 1 / 2) =
          (1 - (m : ℝ) / (n : ℝ)) ^ (-(((n - m : ℕ) : ℝ) * ((r : ℝ) - 2) - 1 / 2)) := by
        rw [← Real.div_rpow hn_pos.le hnm_pos.le, Real.rpow_neg h1mn_pos.le,
          ← Real.inv_rpow h1mn_pos.le, h1mn_eq, inv_div]
      rw [mul_comm (((n - m : ℕ) : ℝ) ^ _), ← div_div, hsub_n, hq,
        show 1 + (-m : ℝ) / (n : ℝ) = 1 - (m : ℝ) / (n : ℝ) by ring,
        ← Real.rpow_natCast (1 - (m : ℝ) / (n : ℝ)) n, ← Real.rpow_mul h1mn_pos.le,
        ← Real.rpow_add h1mn_pos]
      congr 1; rw [hnm_cast]; ring
    dsimp only [g, cm]
    have hrf : ((r ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrp : (r : ℝ) ^ (((n - m : ℕ) : ℝ) * r + 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hr_pos _).ne'
    have hnp1 : ((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℝ) * ((r : ℝ) - 2) - 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hnm_pos _).ne'
    have hnp2 : (n : ℝ) ^ ((m : ℝ) * ((r : ℝ) - 2)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    symm
    rw [show g n / (g (n - m) * cm * (n : ℝ) ^ ((m : ℝ) * ((r : ℝ) - 2))) =
        ((r : ℝ) ^ ((n : ℝ) * r + 1 / 2) /
          ((r : ℝ) ^ (((n - m : ℕ) : ℝ) * r + 1 / 2) * (r : ℝ) ^ (m * r))) *
        (((r ! : ℕ) : ℝ) ^ (2 * (n - m)) * ((r ! : ℕ) : ℝ) ^ (2 * m) /
          ((r ! : ℕ) : ℝ) ^ (2 * n)) *
        (Real.exp (((n - m : ℕ) : ℝ) * ((r : ℝ) - 2)) / Real.exp ((n : ℝ) * ((r : ℝ) - 2))) *
        ((n : ℝ) ^ ((n : ℝ) * ((r : ℝ) - 2) - 1 / 2) /
          (((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℝ) * ((r : ℝ) - 2) - 1 / 2) *
            (n : ℝ) ^ ((m : ℝ) * ((r : ℝ) - 2)))) by
        dsimp only [g, cm]
        field_simp [hsqrt_ne, Real.exp_ne_zero _, hrp, hnp1, hnp2, pow_ne_zero _ hrf,
          pow_ne_zero _ hr_pos.ne'],
      hr_canc, hrfac_canc, hexp_canc, hn_pow_eq]
    ring
  have hres := hquot_eq.tendsto_nhds_iff.mpr hlim_g
  dsimp only [a, cm] at hres
  exact hres

end MainAsymptotics

end Papers.arxiv_2410_10334.MagicSquare
