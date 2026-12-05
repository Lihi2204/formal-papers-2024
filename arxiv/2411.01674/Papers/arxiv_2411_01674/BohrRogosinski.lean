module

/-
Source paper attribution (adapted work):
Title: Bohr type inequality for certain integral operators and Fourier transform on shifted disks
Authors: Vasudevarao Allu, Raju Biswas, and Rajib Mandal
Source: arXiv:2411.01674v1, https://arxiv.org/abs/2411.01674v1;
  Anal. Math. Phys. 16 (2026), article no. 15, https://doi.org/10.1007/s13324-026-01163-0
Copyright © 2024 Vasudevarao Allu, Raju Biswas, and Rajib Mandal.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties (see Section 5 disclaimer of warranties in CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
  no endorsement by the authors is implied. See Papers/arxiv_2411_01674/README.md.
-/

public import Papers.arxiv_2411_01674.Preliminaries

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Classical Bohr, Rogosinski, Bohr--Rogosinski, and Shifted-Disk Bohr Radii

This module formalizes the classical and shifted-disk Bohr phenomena together with the Rogosinski
and Bohr--Rogosinski radii for bounded analytic functions:

1. **Majorant series and the classical Bohr theorem**: for $f \in \mathcal{B}(\mathbb{D})$ with
   Maclaurin expansion $f(z) = \sum_{n=0}^\infty a_n z^n$, the majorant series
   $M_f(\rho) = \sum_{n=0}^\infty |a_n| \rho^n$ satisfies $M_f(\rho) \le 1$ for every
   $0 \le \rho \le 1 / 3$, the extremal Möbius family $\varphi_r(z) = (r - z) / (1 - r z)$ satisfies
   $M_{\varphi_r}(\rho) > 1 \iff \rho > 1 / (1 + 2 r)$ for $r, \rho \in [0, 1)$, and the Bohr
   radius $B_{\mathbb{D}}$ equals $1 / 3$ (while the origin-centered Bohr radius on the shifted
   disk $\Omega_\gamma$ equals $(1 + \gamma) / (3 + \gamma)$ for $\gamma \in [0, 1)$).
2. **Rogosinski partial sums and the Bohr--Rogosinski sum**: for $f \in \mathcal{B}(\mathbb{D})$,
   the Taylor partial sums $S_N(z) = \sum_{n=0}^{N-1} a_n z^n$ satisfy $\|S_N(z)\| \le 1$ for
   $\|z\| \le 1 / 2$ (strictly $< 1$ on $\|z\| < 1 / 2$ whenever $\|f(0)\| < 1$) with sharp
   Rogosinski radius $1 / 2$, and the Kayumov--Ponnusamy Bohr--Rogosinski sum
   $R_N^f(z) = \|f(z)\| + \sum_{n=N}^\infty |a_n| \|z\|^n$ dominates $\|S_N(z)\|$ on $\mathbb{D}$
   with first Bohr--Rogosinski radius $\sqrt{5} - 2$.
3. **Shifted-disk majorant series and Bohr radius $R_{\Omega_\gamma}$**: for $\gamma \in [0, 1)$
   (and more generally $\gamma < 1$), expanding $f \in \mathcal{B}(\Omega_\gamma)$ around the
   center $-\gamma / (1 - \gamma)$ of $\Omega_\gamma$, the shifted majorant series
   $\sum_{n=0}^\infty |a_n| (\rho / (1 - \gamma))^n$ is at most $1$ for $0 \le \rho \le 1 / 3$, and
   the shifted Bohr radius $R_{\Omega_\gamma}$ equals $1 / 3$.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2411_01674`:

* `majorantSeries`, `majorantSeriesCoeff`, `bohrRadius`: origin Maclaurin majorant series
  $M_f(\rho)$ and domain Bohr radius $B_\Omega$.
* `majorantSeries_le_one`, `one_lt_majorantSeries_diskAutomorphismReal_iff`,
  `exists_one_lt_majorantSeries`, `bohrRadius_unitDisk`, `bohrRadius_shiftedDisk`: the classical
  Bohr inequality, Möbius sharpness equivalence, optimality of $1 / 3$, $B_{\mathbb{D}} = 1 / 3$,
  and $B_{\Omega_\gamma} = (1 + \gamma) / (3 + \gamma)$.
* `taylorPartialSum`, `norm_taylorPartialSum_le_one`, `norm_taylorPartialSum_lt_one`,
  `rogosinskiRadius`, `rogosinskiRadius_eq_one_half`: Taylor partial sums $S_N(z)$ and the sharp
  Rogosinski radius $1 / 2$.
* `bohrRogosinskiSum`, `norm_taylorPartialSum_le_bohrRogosinskiSum`, `bohrRogosinskiRadius`,
  `bohrRogosinskiRadius_one`: the Bohr--Rogosinski sum $R_N^f(z)$, domination
  $\|S_N(z)\| \le R_N^f(z)$, and exact radius $\sqrt{5} - 2$ at $N = 1$.
* `shiftedMajorantSeries`, `shiftedMajorantSeriesCoeff`, `shiftedBohrRadius`,
  `shiftedMajorantSeries_le_one`, `shiftedMajorantSeriesCoeff_le_one`,
  `exists_one_lt_shiftedMajorantSeries`, `shiftedBohrRadius_eq_one_third`,
  `shiftedBohrRadius_zero`: shifted-disk majorant series, sharp shifted-disk Bohr inequality, and
  $R_{\Omega_\gamma} = 1 / 3$.

## Source correspondence

Corresponds to Section 1 (`Allu-Biswas-Mandal.tex`, lines 87--119) and Section 2 (lines 175--180)
of `arXiv:2411.01674v1`:
* Lines 88--91 ($B_\Omega$, $M_f(\rho)$, $B_{\mathbb{D}} = 1 / 3$): `majorantSeries`,
  `majorantSeriesCoeff`, `bohrRadius`, `bohrRadius_unitDisk`, `bohrRadius_shiftedDisk`.
* Theorem A (lines 92--95): `majorantSeries_le_one`, `majorantSeriesCoeff_le_one`,
  `majorantSeries_diskAutomorphismReal`, `one_lt_majorantSeries_diskAutomorphismReal_iff`,
  `exists_one_lt_majorantSeries`.
* Lines 112--119 ($S_N(z)$, Rogosinski radius $1 / 2$, $R_N^f(z)$, Bohr--Rogosinski radius):
  `taylorPartialSum`, `norm_taylorPartialSum_le_one`, `norm_taylorPartialSum_lt_one`,
  `rogosinskiRadius`, `rogosinskiRadius_eq_one_half`, `bohrRogosinskiSum`,
  `norm_taylorPartialSum_le_bohrRogosinskiSum`, `bohrRogosinskiRadius`,
  `bohrRogosinskiRadius_one`.
* Lines 175--180 ($R_{\Omega_\gamma}$ and shifted majorant series): `shiftedMajorantSeries`,
  `shiftedMajorantSeriesCoeff`, `shiftedBohrRadius`, `shiftedMajorantSeries_le_one`,
  `shiftedMajorantSeriesCoeff_le_one`, `exists_one_lt_shiftedMajorantSeries`,
  `shiftedBohrRadius_eq_one_third`, `shiftedBohrRadius_zero`.
-/

public section

open scoped Topology ComplexConjugate

namespace Papers.arxiv_2411_01674

open Complex

private lemma csSup_Ioo_eq {P : ℝ → Prop} {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (h_mem : P r₀) (h_not : ∀ r, r₀ < r → r < 1 → ¬ P r) :
    sSup {r : ℝ | r ∈ Set.Ioo 0 1 ∧ P r} = r₀ := by
  have hr₀_in : r₀ ∈ {r : ℝ | r ∈ Set.Ioo 0 1 ∧ P r} := ⟨⟨hr₀_pos, hr₀_lt⟩, h_mem⟩
  have hbdd : BddAbove {r : ℝ | r ∈ Set.Ioo 0 1 ∧ P r} := ⟨1, fun _ hr ↦ hr.1.2.le⟩
  refine le_antisymm (csSup_le ⟨r₀, hr₀_in⟩ fun r hr ↦ ?_) (le_csSup hbdd hr₀_in)
  by_contra! hlt
  exact h_not r hlt hr.1.2 hr.2

/-! ### Majorant series $M_f(\rho)$ and the classical Bohr theorem -/

/-- The origin Maclaurin majorant series $M_f(\rho) = \sum_{n=0}^\infty \|f^{(n)}(0) / n!\| \rho^n$
associated with $f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def majorantSeries (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, ‖taylorCoeff f 0 n‖ * ρ ^ n

theorem majorantSeries_def (f : ℂ → ℂ) (ρ : ℝ) :
    majorantSeries f ρ = ∑' n : ℕ, ‖taylorCoeff f 0 n‖ * ρ ^ n := by
  rfl

@[simp, grind =]
theorem majorantSeries_zero (f : ℂ → ℂ) : majorantSeries f 0 = ‖f 0‖ := by
  rw [majorantSeries_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp

/-- The majorant series $\sum_{n=0}^\infty \|a_n\| \rho^n$ of a complex coefficient sequence
$a : \mathbb{N} \to \mathbb{C}$. -/
noncomputable def majorantSeriesCoeff (a : ℕ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ * ρ ^ n

theorem majorantSeriesCoeff_def (a : ℕ → ℂ) (ρ : ℝ) :
    majorantSeriesCoeff a ρ = ∑' n : ℕ, ‖a n‖ * ρ ^ n := by
  rfl

@[simp, grind =]
theorem majorantSeriesCoeff_zero (a : ℕ → ℂ) : majorantSeriesCoeff a 0 = ‖a 0‖ := by
  rw [majorantSeriesCoeff_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp

/-- If $\sum_{n=0}^\infty a_n z^n = f(z)$ throughout the open unit disk $\mathbb{D}$, then
`majorantSeriesCoeff a ρ` agrees with `majorantSeries f ρ` for every $\rho \in \mathbb{R}$. -/
theorem majorantSeriesCoeff_eq_majorantSeries {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) (ρ : ℝ) :
    majorantSeriesCoeff a ρ = majorantSeries f ρ := by
  have ha' : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * (z - 0) ^ n) (f z) :=
    fun z hz ↦ (ha z hz).congr_fun fun n ↦ by rw [sub_zero]
  obtain ⟨_, hcoeff⟩ := eq_taylorCoeff_of_hasSum_ball zero_lt_one ha'
  simp only [majorantSeriesCoeff_def, majorantSeries_def, hcoeff]

/-- For any power series $\sum_{n=0}^\infty a_n z^n = f(z)$ converging on $\mathbb{D}$ and any
$\rho \in [0, 1)$, the majorant series $\sum_{n=0}^\infty \|a_n\| \rho^n$ is summable. -/
theorem summable_majorantSeriesCoeff {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦ ‖a n‖ * ρ ^ n) := by
  set r : ℝ := (ρ + 1) / 2 with hr_def
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 := by linarith
  have hρr_nonneg : 0 ≤ ρ / r := div_nonneg hρ₀ hr_pos.le
  have hρr_lt : ρ / r < 1 := (div_lt_one hr_pos).mpr (by linarith)
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have htend : Filter.Tendsto (fun n ↦ ‖a n * (r : ℂ) ^ n‖) Filter.atTop (𝓝 0) := by
    simpa using (ha (r : ℂ) hr_mem).summable.tendsto_atTop_zero.norm
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ₀ _))
    (fun k ↦ ?_) ((summable_nat_add_iff M).mpr (summable_geometric_of_lt_one hρr_nonneg hρr_lt))
  have hk : ‖a (k + M)‖ * r ^ (k + M) ≤ 1 := by
    have hlt : ‖a (k + M) * (r : ℂ) ^ (k + M)‖ < 1 := hM (k + M) (Nat.le_add_left M k)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hlt
    exact hlt.le
  have hmul : ‖a (k + M)‖ * ρ ^ (k + M) = (‖a (k + M)‖ * r ^ (k + M)) * (ρ / r) ^ (k + M) := by
    rw [div_pow ρ r, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hr_pos.ne')]
  calc
    ‖a (k + M)‖ * ρ ^ (k + M)
      = (‖a (k + M)‖ * r ^ (k + M)) * (ρ / r) ^ (k + M) := hmul
    _ ≤ 1 * (ρ / r) ^ (k + M) :=
          mul_le_mul_of_nonneg_right hk (pow_nonneg hρr_nonneg _)
    _ = (ρ / r) ^ (k + M) := one_mul _

/-- For every $f \in \mathcal{B}(\mathbb{D})$ and $\rho \in [0, 1)$, the Maclaurin majorant series
$\sum_{n=0}^\infty \|f^{(n)}(0) / n!\| \rho^n$ is summable. -/
theorem summable_majorantSeries {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeff f 0 n‖ * ρ ^ n) := by
  refine summable_majorantSeriesCoeff (f := f) (fun z hz ↦ ?_) hρ₀ hρ₁
  exact (hasSum_taylorCoeff_of_mem_boundedAnalyticOn_ball hf hz).congr_fun fun n ↦ by rw [sub_zero]

/-- For any domain $\Omega \subseteq \mathbb{C}$ containing $\mathbb{D}$, every
$f \in \mathcal{B}(\Omega)$, and every $\rho \in [0, 1)$, the Maclaurin majorant series of $f$ is
summable. -/
theorem summable_majorantSeries_of_subset {Ω : Set ℂ} (hΩ : Metric.ball (0 : ℂ) 1 ⊆ Ω)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeff f 0 n‖ * ρ ^ n) :=
  summable_majorantSeries (boundedAnalyticOn_mono hΩ hf) hρ₀ hρ₁

/-- The Bohr radius $B_\Omega = \sup \{\rho \in (0, 1) : \forall f \in \mathcal{B}(\Omega),\,
M_f(\rho) \le 1\}$ associated with the bounded analytic class $\mathcal{B}(\Omega)$. -/
noncomputable def bohrRadius (Ω : Set ℂ) : ℝ :=
  sSup {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ ∀ f ∈ boundedAnalyticOn Ω, majorantSeries f ρ ≤ 1}

theorem bohrRadius_def (Ω : Set ℂ) :
    bohrRadius Ω =
      sSup {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ ∀ f ∈ boundedAnalyticOn Ω, majorantSeries f ρ ≤ 1} := by
  rfl

/-- Classical Bohr inequality on the open unit disk: for every $f \in \mathcal{B}(\mathbb{D})$ and
every $\rho \in [0, 1 / 3]$, $M_f(\rho) \le 1$. -/
theorem majorantSeries_le_one {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 3) :
    majorantSeries f ρ ≤ 1 := by
  have hρ₁ : ρ < 1 := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  set a₀ : ℝ := ‖f 0‖
  have ha₀_le : a₀ ≤ 1 :=
    norm_le_one_of_mem_boundedAnalyticOn hf (Metric.mem_ball_self zero_lt_one)
  have hs := summable_majorantSeries hf hρ₀ hρ₁
  have hgeom : HasSum (fun k : ℕ ↦ (1 - a₀ ^ 2) * ρ ^ (k + 1))
      ((1 - a₀ ^ 2) * (ρ / (1 - ρ))) := by
    rw [show (1 - a₀ ^ 2) * (ρ / (1 - ρ)) = ((1 - a₀ ^ 2) * ρ) * (1 - ρ)⁻¹ by ring]
    exact ((hasSum_geometric_of_lt_one hρ₀ hρ₁).mul_left ((1 - a₀ ^ 2) * ρ)).congr_fun
      fun k ↦ by rw [pow_succ]; ring
  rw [majorantSeries_def, hs.tsum_eq_zero_add]
  simp only [taylorCoeff_zero, pow_zero, mul_one]
  have htail_le : ∑' k : ℕ, ‖taylorCoeff f 0 (k + 1)‖ * ρ ^ (k + 1) ≤
      (1 - a₀ ^ 2) * (ρ / (1 - ρ)) := by
    rw [← hgeom.tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff 1).mpr hs) hgeom.summable
    exact mul_le_mul_of_nonneg_right
      (norm_taylorCoeff_zero_le_one_sub_norm_sq hf (Nat.succ_pos k)) (pow_nonneg hρ₀ _)
  have hquad : 1 * a₀ + (ρ / (1 - ρ)) * (1 - a₀ ^ 2) ≤ 1 := by
    refine quadratic_majorant_le ha₀_le (div_nonneg hρ₀ h1ρ.le) ?_
    rw [mul_div_assoc', div_le_iff₀ h1ρ]
    linarith
  linarith

/-- Coefficient form of the classical Bohr inequality: if $f \in \mathcal{B}(\mathbb{D})$ has
Maclaurin series $\sum_{n=0}^\infty a_n z^n$ on $\mathbb{D}$, then
$\sum_{n=0}^\infty \|a_n\| \rho^n \le 1$ for every $\rho \in [0, 1 / 3]$. -/
theorem majorantSeriesCoeff_le_one {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) :
    majorantSeriesCoeff a ρ ≤ 1 := by
  rw [majorantSeriesCoeff_eq_majorantSeries ha]
  exact majorantSeries_le_one hf hρ₀ hρ

/-- Closed-form majorant series of the real Möbius disk automorphism
$\varphi_r(z) = (r - z) / (1 - r z)$: for $r \in [0, 1]$ and $\rho \in [0, 1)$,
$M_{\varphi_r}(\rho) = r + (1 - r^2) \rho / (1 - r \rho)$. -/
theorem majorantSeries_diskAutomorphismReal {r ρ : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    majorantSeries (diskAutomorphismReal r) ρ = r + (1 - r ^ 2) * ρ / (1 - r * ρ) := by
  have hr_abs : |r| ≤ 1 := by rwa [abs_of_nonneg hr₀]
  have ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, _ := fun w hw ↦ hasSum_diskAutomorphismReal hr_abs hw
  rw [← majorantSeriesCoeff_eq_majorantSeries ha, majorantSeriesCoeff_def]
  have hs := summable_majorantSeriesCoeff ha hρ₀ hρ₁
  rw [hs.tsum_eq_zero_add, norm_diskAutomorphismCoeff_zero hr₀, pow_zero, mul_one]
  congr 1
  have hrρ_nonneg : 0 ≤ r * ρ := mul_nonneg hr₀ hρ₀
  have hrρ_lt : r * ρ < 1 := by nlinarith
  have hgeom : HasSum (fun k : ℕ ↦ ((1 - r ^ 2) * ρ) * (r * ρ) ^ k)
      ((1 - r ^ 2) * ρ / (1 - r * ρ)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hrρ_nonneg hrρ_lt).mul_left ((1 - r ^ 2) * ρ)
  rw [← hgeom.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [norm_diskAutomorphismCoeff_succ hr₀ hr₁, pow_succ, mul_pow]
  ring

/-- For $r \in [0, 1)$ and $\rho \in [0, 1)$, the Möbius automorphism
$\varphi_r(z) = (r - z) / (1 - r z)$ satisfies $M_{\varphi_r}(\rho) > 1$ if and only if
$\rho > 1 / (1 + 2 r)$. -/
theorem one_lt_majorantSeries_diskAutomorphismReal_iff {r ρ : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    1 < majorantSeries (diskAutomorphismReal r) ρ ↔ 1 / (1 + 2 * r) < ρ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have h1rρ : 0 < 1 - r * ρ := by nlinarith
  have h12r : 0 < 1 + 2 * r := by linarith
  rw [majorantSeries_diskAutomorphismReal hr₀ hr₁.le hρ₀ hρ₁, div_lt_iff₀ h12r]
  have hdiff : r + (1 - r ^ 2) * ρ / (1 - r * ρ) - 1 =
      (1 - r) * ((1 + 2 * r) * ρ - 1) / (1 - r * ρ) := by
    field_simp [h1rρ.ne']
    ring
  constructor <;> intro h
  · have hpos : 0 < (1 - r) * ((1 + 2 * r) * ρ - 1) / (1 - r * ρ) := by linarith
    rw [div_pos_iff_of_pos_right h1rρ, mul_pos_iff_of_pos_left h1r] at hpos
    linarith
  · have hpos : 0 < (1 - r) * ((1 + 2 * r) * ρ - 1) / (1 - r * ρ) :=
      div_pos (mul_pos h1r (by linarith)) h1rρ
    linarith

/-- Sharpness of the Bohr constant $1 / 3$: for every $\rho \in (1 / 3, 1)$, there exists
$f \in \mathcal{B}(\mathbb{D})$ such that $M_f(\rho) > 1$. -/
theorem exists_one_lt_majorantSeries {ρ : ℝ} (hρ₁ : 1 / 3 < ρ) (hρ₂ : ρ < 1) :
    ∃ f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1), 1 < majorantSeries f ρ := by
  have hρ_pos : 0 < ρ := by linarith
  set r : ℝ := (1 + ρ) / (4 * ρ)
  have hr₀ : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr₁ : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr₀]
  refine ⟨diskAutomorphismReal r, diskAutomorphismReal_mem_boundedAnalyticOn hr_abs, ?_⟩
  rw [one_lt_majorantSeries_diskAutomorphismReal_iff hr₀ hr₁ hρ_pos.le hρ₂,
    div_lt_iff₀ (by linarith)]
  have h2rρ : 2 * r * ρ = (1 + ρ) / 2 := by simp only [r]; field_simp [hρ_pos.ne']; ring
  linarith

/-- The Bohr radius of the open unit disk $\mathbb{D}$ equals $1 / 3$. -/
theorem bohrRadius_unitDisk : bohrRadius (Metric.ball (0 : ℂ) 1) = 1 / 3 := by
  rw [bohrRadius_def]
  refine csSup_Ioo_eq (by norm_num) (by norm_num)
    (fun f hf ↦ majorantSeries_le_one hf (by norm_num) le_rfl) (fun ρ hρ₁ hρ₂ h ↦ ?_)
  obtain ⟨f, hf, hgt⟩ := exists_one_lt_majorantSeries hρ₁ hρ₂
  linarith [h f hf]

/-- Fournier--Ruscheweyh origin-centered Bohr radius on the shifted disk $\Omega_\gamma$: for every
$\gamma \in [0, 1)$, $B_{\Omega_\gamma} = (1 + \gamma) / (3 + \gamma)$. -/
theorem bohrRadius_shiftedDisk {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bohrRadius (shiftedDisk γ) = (1 + γ) / (3 + γ) := by
  have h1γ : 0 < 1 + γ := by linarith
  have h3γ : 0 < 3 + γ := by linarith
  set r₀ : ℝ := (1 + γ) / (3 + γ)
  have hr₀_pos : 0 < r₀ := div_pos h1γ h3γ
  have hr₀_lt : r₀ < 1 := (div_lt_one h3γ).mpr (by linarith)
  rw [bohrRadius_def]
  refine csSup_Ioo_eq hr₀_pos hr₀_lt ?_ ?_
  · intro f hf
    have hf_unit : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
      boundedAnalyticOn_mono (unitDisk_subset_shiftedDisk hγ₀ hγ₁) hf
    have ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ taylorCoeff f 0 n * z ^ n) (f z) :=
      fun z hz ↦ (hasSum_taylorCoeff_of_mem_boundedAnalyticOn_ball hf_unit hz).congr_fun
        fun n ↦ by rw [sub_zero]
    set a₀ : ℝ := ‖f 0‖
    have ha₀_le : a₀ ≤ 1 :=
      norm_le_one_of_mem_boundedAnalyticOn hf_unit (Metric.mem_ball_self zero_lt_one)
    have hs := summable_majorantSeries hf_unit hr₀_pos.le hr₀_lt
    have hgeom : HasSum (fun k : ℕ ↦ ((1 - a₀ ^ 2) / (1 + γ)) * r₀ ^ (k + 1))
        (((1 - a₀ ^ 2) / (1 + γ)) * (r₀ / (1 - r₀))) := by
      rw [show ((1 - a₀ ^ 2) / (1 + γ)) * (r₀ / (1 - r₀)) =
        (((1 - a₀ ^ 2) / (1 + γ)) * r₀) * (1 - r₀)⁻¹ by ring]
      exact ((hasSum_geometric_of_lt_one hr₀_pos.le hr₀_lt).mul_left
        (((1 - a₀ ^ 2) / (1 + γ)) * r₀)).congr_fun fun k ↦ by rw [pow_succ]; ring
    rw [majorantSeries_def, hs.tsum_eq_zero_add]
    simp only [taylorCoeff_zero, pow_zero, mul_one]
    have htail_le : ∑' k : ℕ, ‖taylorCoeff f 0 (k + 1)‖ * r₀ ^ (k + 1) ≤
        ((1 - a₀ ^ 2) / (1 + γ)) * (r₀ / (1 - r₀)) := by
      rw [← hgeom.tsum_eq]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff 1).mpr hs) hgeom.summable
      have hcoeff := norm_coeff_origin_of_mem_shiftedDisk_le hγ₀ hγ₁ hf ha (Nat.succ_pos k)
      rw [taylorCoeff_zero] at hcoeff
      exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hr₀_pos.le _)
    have hc₂_eq : r₀ / ((1 + γ) * (1 - r₀)) = 1 / 2 := by
      simp only [r₀]
      field_simp [h1γ.ne', h3γ.ne']
      ring
    have hquad : 1 * a₀ + (r₀ / ((1 + γ) * (1 - r₀))) * (1 - a₀ ^ 2) ≤ 1 := by
      refine quadratic_majorant_le ha₀_le ?_ ?_ <;> linarith
    have hrew : ((1 - a₀ ^ 2) / (1 + γ)) * (r₀ / (1 - r₀)) =
        (r₀ / ((1 + γ) * (1 - r₀))) * (1 - a₀ ^ 2) := by
      have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt
      field_simp [h1γ.ne', h1r₀.ne']
    linarith
  · intro ρ hρ₁ hρ₂ h
    have hρ_pos : 0 < ρ := lt_trans hr₀_pos hρ₁
    have hgt_3γ : 1 + γ < (3 + γ) * ρ := by linarith [(div_lt_iff₀ h3γ).mp hρ₁]
    set a : ℝ := ((1 + γ) * (1 - ρ) + 2 * ρ) / (4 * ρ)
    have ha_pos : 0 < a := div_pos (by nlinarith) (by linarith)
    have ha_lt : a < 1 := (div_lt_one (by linarith)).mpr (by nlinarith)
    have hf_mem := originShiftedExtremal_mem_boundedAnalyticOn hγ₀ hγ₁ ha_pos.le ha_lt
    have ha_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, _ :=
      fun z hz ↦ hasSum_originShiftedExtremal hγ₀ hγ₁ ha_pos.le ha_lt.le hz
    set q : ℝ := (γ + a) / (1 + γ)
    have hq_nonneg : 0 ≤ q := div_nonneg (by linarith) h1γ.le
    have hq_le : q ≤ 1 := (div_le_one h1γ).mpr (by linarith)
    have hqρ_nonneg : 0 ≤ q * ρ := mul_nonneg hq_nonneg hρ_pos.le
    have hqρ_lt : q * ρ < 1 := by nlinarith
    have hs := summable_majorantSeriesCoeff ha_sum hρ_pos.le hρ₂
    have hgeom : HasSum (fun k : ℕ ↦ (((1 - a ^ 2) / (1 + γ)) * ρ) * (q * ρ) ^ k)
        ((((1 - a ^ 2) / (1 + γ)) * ρ) / (1 - q * ρ)) := by
      rw [div_eq_mul_inv (((1 - a ^ 2) / (1 + γ)) * ρ) (1 - q * ρ)]
      exact (hasSum_geometric_of_lt_one hqρ_nonneg hqρ_lt).mul_left (((1 - a ^ 2) / (1 + γ)) * ρ)
    have hval : majorantSeries (originShiftedExtremal γ a) ρ =
        a + (((1 - a ^ 2) / (1 + γ)) * ρ) / (1 - q * ρ) := by
      rw [← majorantSeriesCoeff_eq_majorantSeries ha_sum, majorantSeriesCoeff_def,
        hs.tsum_eq_zero_add, norm_originShiftedExtremalCoeff_zero γ ha_pos.le, pow_zero, mul_one]
      congr 1
      rw [← hgeom.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      rw [norm_originShiftedExtremalCoeff_succ hγ₀ ha_pos.le ha_lt.le, pow_succ, mul_pow]
      ring
    have heq_den : 1 - q * ρ = (1 + γ - (γ + a) * ρ) / (1 + γ) := by
      simp only [q]; field_simp [h1γ.ne']
    have hden_pos : 0 < 1 + γ - (γ + a) * ρ := by
      have h1 : 0 < 1 - q * ρ := by linarith
      rw [heq_den, div_pos_iff_of_pos_right h1γ] at h1
      exact h1
    have hdiff : a + (((1 - a ^ 2) / (1 + γ)) * ρ) / (1 - q * ρ) - 1 =
        (1 - a) * ((1 + γ + 2 * a) * ρ - (1 + γ)) / (1 + γ - (γ + a) * ρ) := by
      rw [heq_den, div_mul_eq_mul_div, div_div_div_cancel_right₀ h1γ.ne',
        eq_div_iff hden_pos.ne', sub_mul, add_mul, div_mul_cancel₀ _ hden_pos.ne']
      ring
    have h2aρ : 2 * a * ρ = ((1 + γ) * (1 - ρ) + 2 * ρ) / 2 := by
      simp only [a]; field_simp [hρ_pos.ne']; ring
    have hnum_pos : 0 < (1 + γ + 2 * a) * ρ - (1 + γ) := by nlinarith
    have hgt : 1 < majorantSeries (originShiftedExtremal γ a) ρ := by
      have hpos : 0 < (1 - a) * ((1 + γ + 2 * a) * ρ - (1 + γ)) / (1 + γ - (γ + a) * ρ) :=
        div_pos (mul_pos (by linarith) hnum_pos) hden_pos
      linarith
    linarith [h _ hf_mem]

/-! ### Rogosinski partial sums $S_N(z)$ and Bohr--Rogosinski sum $R_N^f(z)$ -/

/-- The $N$-th Maclaurin partial sum $S_N(z) = \sum_{n=0}^{N-1} (f^{(n)}(0) / n!) z^n$ of
$f : \mathbb{C} \to \mathbb{C}$ around the origin. -/
noncomputable def taylorPartialSum (f : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, taylorCoeff f 0 n * z ^ n

theorem taylorPartialSum_def (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    taylorPartialSum f N z = ∑ n ∈ Finset.range N, taylorCoeff f 0 n * z ^ n := by
  rfl

@[simp, grind =]
theorem taylorPartialSum_zero (f : ℂ → ℂ) (z : ℂ) : taylorPartialSum f 0 z = 0 := by
  simp [taylorPartialSum_def]

@[simp, grind =]
theorem taylorPartialSum_succ (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    taylorPartialSum f (N + 1) z = taylorPartialSum f N z + taylorCoeff f 0 N * z ^ N := by
  rw [taylorPartialSum_def, taylorPartialSum_def, Finset.sum_range_succ]

/-- If $\sum_{n=0}^\infty a_n w^n = f(w)$ on $\mathbb{D}$, then `taylorPartialSum f N z` equals
$\sum_{n=0}^{N-1} a_n z^n$ for all $N$ and $z$. -/
theorem taylorPartialSum_eq_sum_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * w ^ n) (f w)) (N : ℕ) (z : ℂ) :
    taylorPartialSum f N z = ∑ n ∈ Finset.range N, a n * z ^ n := by
  have ha' : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * (w - 0) ^ n) (f w) :=
    fun w hw ↦ (ha w hw).congr_fun fun n ↦ by rw [sub_zero]
  obtain ⟨_, hcoeff⟩ := eq_taylorCoeff_of_hasSum_ball zero_lt_one ha'
  simp only [taylorPartialSum_def, hcoeff]

private lemma taylorPartialSum_apply_zero_of_pos (f : ℂ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    taylorPartialSum f N 0 = f 0 := by
  rw [taylorPartialSum_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
  have hrest : ∑ n ∈ Finset.Ico 1 N, taylorCoeff f 0 n * (0 : ℂ) ^ n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hn0 : n ≠ 0 := by linarith [(Finset.mem_Ico.mp hn).1]
      simp [zero_pow hn0]
  simp [hrest]

private lemma sum_sub_mul_sum_range (a b : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (a k - a (k + 1)) * (∑ j ∈ Finset.range (k + 1), b j) =
      (∑ k ∈ Finset.range N, a k * b k) -
        if N = 0 then 0 else a N * ∑ j ∈ Finset.range N, b j := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rcases eq_or_ne m 0 with rfl | hm
    · simp; ring
    · simp only [hm, Nat.succ_ne_zero, ↓reduceIte]
      rw [Finset.sum_range_succ (f := fun k ↦ a k * b k)]
      ring

private lemma fejer_norm_sq_eq_sum_dirichlet {ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℕ) :
    ((‖∑ l ∈ Finset.range (k + 1), ζ ^ l‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (k + 1),
        ∑ n ∈ Finset.range (j + 1),
          if n = 0 then (1 : ℂ) else ζ ^ n + (conj ζ) ^ n := by
  have hζc : ζ * conj ζ = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hζ, one_pow, ofReal_one]
  induction k with
  | zero => simp
  | succ m ih =>
    have hnorm_conj : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := fun w ↦ by
      rw [mul_conj, normSq_eq_norm_sq]
    rw [hnorm_conj] at ih ⊢
    set S : ℂ := ∑ l ∈ Finset.range (m + 1), ζ ^ l
    rw [Finset.sum_range_succ (f := fun l ↦ ζ ^ l), map_add, map_pow]
    have hprod : (S + ζ ^ (m + 1)) * (conj S + conj ζ ^ (m + 1)) =
        S * conj S + (ζ ^ (m + 1) * conj ζ ^ (m + 1) +
          (S * conj ζ ^ (m + 1) + ζ ^ (m + 1) * conj S)) := by ring
    rw [hprod, ih]; symm; rw [Finset.sum_range_succ]; symm; congr 1
    have h1 : ζ ^ (m + 1) * conj ζ ^ (m + 1) = 1 := by rw [← mul_pow, hζc, one_pow]
    have hS_conj : S * conj ζ ^ (m + 1) = ∑ p ∈ Finset.range (m + 1), (conj ζ) ^ (p + 1) := by
      simp only [S, Finset.sum_mul]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_lt : p < m + 1 := Finset.mem_range.mp hp
      have hpm : m - p + (p + 1) = m + 1 := by omega
      calc
        ζ ^ (m - p) * conj ζ ^ (m + 1)
          = ζ ^ (m - p) * (conj ζ ^ (m - p) * conj ζ ^ (p + 1)) := by rw [← pow_add, hpm]
        _ = (ζ * conj ζ) ^ (m - p) * conj ζ ^ (p + 1) := by rw [mul_pow]; ring
        _ = conj ζ ^ (p + 1) := by rw [hζc, one_pow, one_mul]
    have hconj_S : ζ ^ (m + 1) * conj S = ∑ p ∈ Finset.range (m + 1), ζ ^ (p + 1) := by
      have hc := congrArg conj hS_conj
      simpa [map_mul, map_pow, map_sum, conj_conj, mul_comm] using hc
    have hrhs : ∑ n ∈ Finset.range (m + 1 + 1),
        (if n = 0 then (1 : ℂ) else ζ ^ n + (conj ζ) ^ n) =
        1 + ∑ p ∈ Finset.range (m + 1), ((conj ζ) ^ (p + 1) + ζ ^ (p + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦ add_comm _ _
    rw [h1, hS_conj, hconj_S, ← Finset.sum_add_distrib, ← hrhs]

private lemma rogosinski_kernel_eq (N : ℕ) (r : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    let c : ℕ → ℝ := fun k ↦ if k < N then r ^ k else 0
    let d : ℕ → ℝ := fun k ↦ c k - 2 * c (k + 1) + c (k + 2)
    ((∑ k ∈ Finset.range N, d k * ‖∑ l ∈ Finset.range (k + 1), ζ ^ l‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, (r : ℂ) ^ n *
        (if n = 0 then (1 : ℂ) else ζ ^ n + (conj ζ) ^ n) := by
  intro c d
  let cc : ℕ → ℂ := fun k ↦ (c k : ℂ)
  let s₁ : ℕ → ℂ := fun k ↦ cc k - cc (k + 1)
  let b₀ : ℕ → ℂ := fun n ↦ if n = 0 then (1 : ℂ) else ζ ^ n + (conj ζ) ^ n
  let U : ℕ → ℂ := fun j ↦ ∑ n ∈ Finset.range (j + 1), b₀ n
  have hccN : cc N = 0 := by simp [cc, c]
  have hs₁N : s₁ N = 0 := by simp [s₁, cc, c]
  calc
    ((∑ k ∈ Finset.range N, d k * ‖∑ l ∈ Finset.range (k + 1), ζ ^ l‖ ^ 2 : ℝ) : ℂ)
      = ∑ k ∈ Finset.range N, (s₁ k - s₁ (k + 1)) * ∑ j ∈ Finset.range (k + 1), U j := by
          push_cast
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← ofReal_pow, fejer_norm_sq_eq_sum_dirichlet hζ k]
          simp only [d, s₁, cc, U, b₀]; push_cast; ring
    _ = ∑ k ∈ Finset.range N, (cc k - cc (k + 1)) * ∑ n ∈ Finset.range (k + 1), b₀ n := by
          rw [sum_sub_mul_sum_range s₁ U N, hs₁N]
          simp [s₁, U]
    _ = ∑ n ∈ Finset.range N, cc n * b₀ n := by
          rw [sum_sub_mul_sum_range cc b₀ N, hccN]
          simp
    _ = ∑ n ∈ Finset.range N, (r : ℂ) ^ n * b₀ n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp [cc, c, Finset.mem_range.mp hn]

private lemma rogosinski_kernel_nonneg {N : ℕ} {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) (ζ : ℂ) :
    let c : ℕ → ℝ := fun k ↦ if k < N then r ^ k else 0
    let d : ℕ → ℝ := fun k ↦ c k - 2 * c (k + 1) + c (k + 2)
    0 ≤ ∑ k ∈ Finset.range N, d k * ‖∑ l ∈ Finset.range (k + 1), ζ ^ l‖ ^ 2 := by
  intro c d
  refine Finset.sum_nonneg fun k hk ↦ mul_nonneg ?_ (sq_nonneg _)
  have hkN : k < N := Finset.mem_range.mp hk
  simp only [d, c, hkN, ↓reduceIte]
  split_ifs with hk1 hk2
  · have h : r ^ k - 2 * r ^ (k + 1) + r ^ (k + 2) = r ^ k * (1 - r) ^ 2 := by ring
    rw [h]; exact mul_nonneg (pow_nonneg hr₀ k) (sq_nonneg _)
  · have h : r ^ k - 2 * r ^ (k + 1) + 0 = r ^ k * (1 - 2 * r) := by ring
    rw [h]; exact mul_nonneg (pow_nonneg hr₀ k) (by linarith)
  · exfalso; omega
  · linarith [pow_nonneg hr₀ k]

private lemma rootOfUnity_avg_pow_eq_zero {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k < M) :
    ∑ j ∈ Finset.range M, (exp (2 * Real.pi * I / (M : ℂ)) ^ k) ^ j = 0 := by
  have hM0 : M ≠ 0 := by omega
  set ω : ℂ := exp (2 * Real.pi * I / (M : ℂ))
  have hprim : IsPrimitiveRoot ω M := isPrimitiveRoot_exp M hM0
  have hndvd : ¬ (M ∣ k) := Nat.not_dvd_of_pos_of_lt hk1 hkM
  have hωk : ω ^ k ≠ 1 := mt (hprim.pow_eq_one_iff_dvd k).mp hndvd
  rw [geom_sum_eq hωk, ← pow_mul, mul_comm k M, pow_mul, hprim.pow_eq_one, one_pow,
    sub_self, zero_div]

private lemma rogosinski_fourier_coeff {N M : ℕ} (hN : 1 ≤ N) (hM : 2 * N ≤ M) (r : ℝ)
    {n : ℕ} (hnM : n ≤ M - N) :
    let ω : ℂ := exp (2 * Real.pi * I / (M : ℂ))
    let c : ℕ → ℝ := fun k ↦ if k < N then r ^ k else 0
    let d : ℕ → ℝ := fun k ↦ c k - 2 * c (k + 1) + c (k + 2)
    let K : ℂ → ℝ := fun ζ ↦ ∑ k ∈ Finset.range N, d k * ‖∑ l ∈ Finset.range (k + 1), ζ ^ l‖ ^ 2
    (M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, (ω ^ n) ^ j * (K (ω ^ j) : ℂ) =
      if n < N then (r : ℂ) ^ n else 0 := by
  intro ω c d K
  have hM0 : M ≠ 0 := by omega
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
  have hprim : IsPrimitiveRoot ω M := isPrimitiveRoot_exp M hM0
  have hω_norm : ‖ω‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hM0).mp
      (by rw [← norm_pow, hprim.pow_eq_one, norm_one])
  have hωc : ω * conj ω = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hω_norm, one_pow, ofReal_one]
  have hrew : ∑ j ∈ Finset.range M, (ω ^ n) ^ j * (K (ω ^ j) : ℂ) =
      ∑ m ∈ Finset.range N, (r : ℂ) ^ m *
        ∑ j ∈ Finset.range M, (ω ^ n) ^ j *
          (if m = 0 then (1 : ℂ) else (ω ^ j) ^ m + (conj (ω ^ j)) ^ m) := by
    trans ∑ j ∈ Finset.range M, ∑ m ∈ Finset.range N,
        (r : ℂ) ^ m * ((ω ^ n) ^ j *
          (if m = 0 then (1 : ℂ) else (ω ^ j) ^ m + (conj (ω ^ j)) ^ m))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hKj : (K (ω ^ j) : ℂ) = ∑ m ∈ Finset.range N, (r : ℂ) ^ m *
          (if m = 0 then (1 : ℂ) else (ω ^ j) ^ m + (conj (ω ^ j)) ^ m) :=
        rogosinski_kernel_eq N r (by rw [norm_pow, hω_norm, one_pow])
      rw [hKj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hrew, Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.range N,
      (M : ℂ)⁻¹ * ((r : ℂ) ^ m * ∑ j ∈ Finset.range M, (ω ^ n) ^ j *
        (if m = 0 then (1 : ℂ) else (ω ^ j) ^ m + (conj (ω ^ j)) ^ m)) =
        if m = n then (r : ℂ) ^ n else 0 := by
    intro m hm
    have hmN : m < N := Finset.mem_range.mp hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [↓reduceIte, mul_one, pow_zero, one_mul]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [inv_mul_cancel₀ hMc]
      · have h0 : ∑ j ∈ Finset.range M, (ω ^ n) ^ j = 0 :=
          rootOfUnity_avg_pow_eq_zero (by omega) (by omega)
        rw [h0, mul_zero]
        simp [hn0.symm]
    · simp only [hm0, ↓reduceIte]
      have hconj_pow : ∀ j : ℕ, (conj (ω ^ j)) ^ m = ((conj ω) ^ m) ^ j := fun j ↦ by
        rw [map_pow, ← pow_mul, mul_comm j m, pow_mul]
      have hplus : ∑ j ∈ Finset.range M, (ω ^ n) ^ j * (ω ^ j) ^ m = 0 := by
        have hcongr : ∑ j ∈ Finset.range M, (ω ^ n) ^ j * (ω ^ j) ^ m =
            ∑ j ∈ Finset.range M, (ω ^ (n + m)) ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [← pow_mul, ← pow_mul, mul_comm j m, ← pow_add, ← add_mul, pow_mul]
        rw [hcongr]
        exact rootOfUnity_avg_pow_eq_zero (by omega) (by omega)
      have hsplit : ∑ j ∈ Finset.range M, (ω ^ n) ^ j * ((ω ^ j) ^ m + (conj (ω ^ j)) ^ m) =
          (∑ j ∈ Finset.range M, (ω ^ n) ^ j * (ω ^ j) ^ m) +
            ∑ j ∈ Finset.range M, (ω ^ n) ^ j * (conj (ω ^ j)) ^ m := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _
      rw [hsplit, hplus, zero_add]
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · have hcongr : ∑ j ∈ Finset.range M, (ω ^ n) ^ j * (conj (ω ^ j)) ^ m =
            ∑ j ∈ Finset.range M, (ω ^ (n - m)) ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hωn : ω ^ n = ω ^ m * ω ^ (n - m) := by
              rw [← pow_add, show m + (n - m) = n by omega]
            calc
              (ω ^ n) ^ j * (conj (ω ^ j)) ^ m
                = (ω ^ m * ω ^ (n - m)) ^ j * ((conj ω) ^ m) ^ j := by rw [hωn, hconj_pow j]
              _ = ((ω * conj ω) ^ m) ^ j * (ω ^ (n - m)) ^ j := by rw [mul_pow, mul_pow]; ring
              _ = (ω ^ (n - m)) ^ j := by rw [hωc, one_pow, one_pow, one_mul]
        rw [hcongr]
        have h0 : ∑ j ∈ Finset.range M, (ω ^ (n - m)) ^ j = 0 :=
          rootOfUnity_avg_pow_eq_zero (by omega) (by omega)
        rw [h0, mul_zero, mul_zero]
        simp [hmn.ne]
      · have hcongr : ∑ j ∈ Finset.range M, (ω ^ m) ^ j * (conj (ω ^ j)) ^ m = (M : ℂ) := by
          have heq : ∑ j ∈ Finset.range M, (ω ^ m) ^ j * (conj (ω ^ j)) ^ m =
              ∑ _j ∈ Finset.range M, (1 : ℂ) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hconj_pow j, ← mul_pow, ← mul_pow, hωc, one_pow, one_pow]
          rw [heq]; simp
        rw [hcongr, ← mul_assoc, mul_comm (M : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hMc, mul_one]
        simp
      · have hcongr : ∑ j ∈ Finset.range M, (ω ^ n) ^ j * (conj (ω ^ j)) ^ m =
            conj (∑ j ∈ Finset.range M, (ω ^ (m - n)) ^ j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hωm : (conj ω) ^ m = (conj ω) ^ n * (conj ω) ^ (m - n) := by
            rw [← pow_add, show n + (m - n) = m by omega]
          calc
            (ω ^ n) ^ j * (conj (ω ^ j)) ^ m
              = (ω ^ n) ^ j * ((conj ω) ^ n * (conj ω) ^ (m - n)) ^ j := by rw [hconj_pow j, hωm]
              _ = ((ω * conj ω) ^ n) ^ j * ((conj ω) ^ (m - n)) ^ j := by
                  rw [mul_pow, mul_pow]; ring
              _ = conj ((ω ^ (m - n)) ^ j) := by
                  rw [hωc, one_pow, one_pow, one_mul, map_pow, map_pow]
        rw [hcongr]
        have h0 : ∑ j ∈ Finset.range M, (ω ^ (m - n)) ^ j = 0 :=
          rootOfUnity_avg_pow_eq_zero (by omega) (by omega)
        rw [h0, map_zero, mul_zero, mul_zero]
        simp [hnm.ne']
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hnN
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [hmn]
    · intro hn_not; exact absurd (Finset.mem_range.mpr hnN) hn_not
  · exact Finset.sum_eq_zero fun m hm ↦ by
      have hm_ne : m ≠ n := by linarith [Finset.mem_range.mp hm]
      simp [hm_ne]

private lemma norm_taylorPartialSum_le_one_of_lt {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {N : ℕ} (hN1 : 1 ≤ N)
    {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    ‖taylorPartialSum f N w‖ ≤ 1 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [taylorPartialSum_apply_zero_of_pos f hN1]
    exact norm_le_one_of_mem_boundedAnalyticOn hf (Metric.mem_ball_self zero_lt_one)
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set ρ : ℝ := ‖w‖ + 1 / 2 with hρ_def
    have hρ_pos : 0 < ρ := by linarith
    have hρ_lt : ρ < 1 := by linarith
    set r : ℝ := ‖w‖ / ρ with hr_def
    have hr_pos : 0 < r := div_pos hw_pos hρ_pos
    have hr_le : r ≤ 1 / 2 := (div_le_iff₀ hρ_pos).mpr (by linarith)
    let u : ℂ := w / (‖w‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
        div_self hw_pos.ne']
    have hw_eq : w = ((ρ : ℂ) * u) * (r : ℂ) := by
      simp only [u, r]; push_cast; field_simp [hw_pos.ne', hρ_pos.ne']
    set b : ℕ → ℂ := fun n ↦ taylorCoeff f 0 n * ((ρ : ℂ) * u) ^ n
    have hb_sum : ∑ n ∈ Finset.range N, b n * (r : ℂ) ^ n = taylorPartialSum f N w := by
      rw [taylorPartialSum_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [b, hw_eq, mul_pow]; ring
    have hb_summable : Summable (fun n ↦ ‖b n‖) := by
      refine (summable_majorantSeries hf hρ_pos.le hρ_lt).congr fun n ↦ ?_
      simp only [b, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        hu_norm, mul_one]
    let c : ℕ → ℝ := fun k ↦ if k < N then r ^ k else 0
    let d : ℕ → ℝ := fun k ↦ c k - 2 * c (k + 1) + c (k + 2)
    let K : ℂ → ℝ := fun ζ ↦
      ∑ k ∈ Finset.range N, d k * ‖∑ l ∈ Finset.range (k + 1), ζ ^ l‖ ^ 2
    have hK_nonneg : ∀ ζ : ℂ, 0 ≤ K ζ := fun ζ ↦ rogosinski_kernel_nonneg hr_pos.le hr_le ζ
    have hbound_L : ∀ L : ℕ,
        ‖taylorPartialSum f N w‖ ≤ 1 + ∑' k : ℕ, ‖b (k + (N + L))‖ := by
      intro L
      set M : ℕ := 2 * N + L with hM_def
      have h2N : 2 * N ≤ M := Nat.le_add_right _ _
      have hM0 : M ≠ 0 := by omega
      set ω : ℂ := exp (2 * Real.pi * I / (M : ℂ))
      have hω_norm : ‖ω‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hM0).mp
          (by rw [← norm_pow, (isPrimitiveRoot_exp M hM0).pow_eq_one, norm_one])
      have hK_avg_c : (M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, (K (ω ^ j) : ℂ) = 1 := by
        have h0 := rogosinski_fourier_coeff hN1 h2N r (n := 0) (Nat.zero_le _)
        have hN_pos : 0 < N := hN1
        simpa [ω, K, d, c, hN_pos] using h0
      have hK_avg : (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, K (ω ^ j) = 1 := by
        have hcast : (((M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, K (ω ^ j) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
          push_cast; exact hK_avg_c
        exact Complex.ofReal_injective hcast
      let wgt : ℕ → ℂ := fun n ↦
        (M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, (ω ^ n) ^ j * (K (ω ^ j) : ℂ)
      have hwgt_norm : ∀ n : ℕ, ‖wgt n‖ ≤ 1 := fun n ↦ by
        simp only [wgt, norm_mul, norm_inv, Complex.norm_natCast]
        calc
          (M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, (ω ^ n) ^ j * (K (ω ^ j) : ℂ)‖
            ≤ (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, ‖(ω ^ n) ^ j * (K (ω ^ j) : ℂ)‖ := by
                gcongr; exact norm_sum_le _ _
          _ = (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, K (ω ^ j) := by
                congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [norm_mul, norm_pow, norm_pow, hω_norm, one_pow, one_pow, one_mul,
                  Complex.norm_real, Real.norm_of_nonneg (hK_nonneg _)]
          _ = 1 := hK_avg
      have hpt_mem : ∀ j : ℕ, (ρ : ℂ) * u * ω ^ j ∈ Metric.ball (0 : ℂ) 1 := fun j ↦ by
        rw [mem_ball_zero_iff, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ_pos.le, hu_norm, norm_pow, hω_norm, one_pow, mul_one, mul_one]
        exact hρ_lt
      have hpt_sum : ∀ j ∈ Finset.range M,
          HasSum (fun n ↦ b n * (ω ^ n) ^ j * (K (ω ^ j) : ℂ))
            (f ((ρ : ℂ) * u * ω ^ j) * (K (ω ^ j) : ℂ)) := fun j _ ↦ by
        refine ((hasSum_taylorCoeff_of_mem_boundedAnalyticOn_ball hf
          (hpt_mem j)).mul_right (K (ω ^ j) : ℂ)).congr_fun fun n ↦ ?_
        rw [sub_zero]; simp only [b, mul_pow, ← pow_mul, mul_comm j n]; ring
      have havg_sum : HasSum (fun n ↦ b n * wgt n)
          ((M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, f ((ρ : ℂ) * u * ω ^ j) * (K (ω ^ j) : ℂ)) := by
        refine ((hasSum_sum hpt_sum).mul_left (M : ℂ)⁻¹).congr_fun fun n ↦ ?_
        simp only [wgt, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      set val : ℂ := (M : ℂ)⁻¹ * ∑ j ∈ Finset.range M,
        f ((ρ : ℂ) * u * ω ^ j) * (K (ω ^ j) : ℂ)
      have hval_le : ‖val‖ ≤ 1 := by
        simp only [val, norm_mul, norm_inv, Complex.norm_natCast]
        calc
          (M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, f ((ρ : ℂ) * u * ω ^ j) * (K (ω ^ j) : ℂ)‖
            ≤ (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M,
                ‖f ((ρ : ℂ) * u * ω ^ j) * (K (ω ^ j) : ℂ)‖ := by
                  gcongr; exact norm_sum_le _ _
          _ ≤ (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, K (ω ^ j) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_nonneg _)]
                exact mul_le_of_le_one_left (hK_nonneg _)
                  (norm_le_one_of_mem_boundedAnalyticOn hf (hpt_mem j))
          _ = 1 := hK_avg
      have hinit_eq : ∑ n ∈ Finset.range (N + L), b n * wgt n = taylorPartialSum f N w := by
        rw [← Finset.sum_subset (Finset.range_mono (Nat.le_add_right N L))]
        · rw [← hb_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnN : n < N := Finset.mem_range.mp hn
          have hwgt_n := rogosinski_fourier_coeff hN1 h2N r (n := n) (by omega)
          simp only [wgt, ω, K, d, c]; rw [hwgt_n]; simp [hnN]
        · intro n hnL hnN
          have hn_lt : n < N + L := Finset.mem_range.mp hnL
          have hn_not : ¬ (n < N) := by simpa using hnN
          have hwgt_n := rogosinski_fourier_coeff hN1 h2N r (n := n) (by omega)
          simp only [wgt, ω, K, d, c]; rw [hwgt_n]; simp [hn_not]
      have htail_sum : HasSum (fun k ↦ b (k + (N + L)) * wgt (k + (N + L)))
          (val - taylorPartialSum f N w) := by
        rw [← hinit_eq]; exact (hasSum_nat_add_iff' (N + L)).mpr havg_sum
      have htail_norm_summable :
          Summable (fun k ↦ ‖b (k + (N + L)) * wgt (k + (N + L))‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          ((summable_nat_add_iff (N + L)).mpr hb_summable)
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hwgt_norm _)
      have hdiff_le : ‖val - taylorPartialSum f N w‖ ≤ ∑' k : ℕ, ‖b (k + (N + L))‖ := by
        rw [← htail_sum.tsum_eq]
        refine (norm_tsum_le_tsum_norm htail_norm_summable).trans
          (Summable.tsum_le_tsum (fun k ↦ ?_) htail_norm_summable
            ((summable_nat_add_iff (N + L)).mpr hb_summable))
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hwgt_norm _)
      have htri : ‖taylorPartialSum f N w‖ ≤ ‖val‖ + ‖val - taylorPartialSum f N w‖ := by
        calc
          ‖taylorPartialSum f N w‖ = ‖val - (val - taylorPartialSum f N w)‖ := by ring_nf
          _ ≤ ‖val‖ + ‖val - taylorPartialSum f N w‖ := norm_sub_le _ _
      linarith
    have htend_tail : Filter.Tendsto (fun L : ℕ ↦ 1 + ∑' k : ℕ, ‖b (k + (N + L))‖)
        Filter.atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hrem : ∀ L : ℕ, ∑' k : ℕ, ‖b (k + (N + L))‖ =
          (∑' n : ℕ, ‖b n‖) - ∑ n ∈ Finset.range (L + N), ‖b n‖ := fun L ↦ by
        rw [Nat.add_comm N L]
        exact ((hasSum_nat_add_iff' (L + N)).mpr hb_summable.hasSum).tsum_eq
      simp_rw [hrem]
      rw [show (0 : ℝ) = (∑' n : ℕ, ‖b n‖) - ∑' n : ℕ, ‖b n‖ by ring]
      exact tendsto_const_nhds.sub
        (hb_summable.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat N))
    simpa using ge_of_tendsto htend_tail (Filter.Eventually.of_forall hbound_L)

/-- Rogosinski's partial-sum inequality on the open unit disk: for every
$f \in \mathcal{B}(\mathbb{D})$, every $N \in \mathbb{N}$, and every $z \in \mathbb{C}$ with
$\|z\| \le 1 / 2$, $\|S_N(z)\| \le 1$. -/
theorem norm_taylorPartialSum_le_one {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖taylorPartialSum f N z‖ ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact norm_taylorPartialSum_le_one_of_lt hf hN1 hlt
  · let seq : ℕ → ℂ := fun k ↦ ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * z
    have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 z) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2))
          Filter.atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        have hsh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        exact hsh.congr fun k ↦ by simp [Function.comp_apply]; ring_nf
      rw [sub_zero] at h1
      simpa [seq] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul
        tendsto_const_nhds
    have hcont : Continuous fun w : ℂ ↦ ‖taylorPartialSum f N w‖ := by
      rw [funext (taylorPartialSum_def f N)]
      exact continuous_norm.comp
        ((Differentiable.fun_sum (𝕜 := ℂ) fun n _ ↦
          (differentiable_const (𝕜 := ℂ) _).mul (differentiable_id.pow n)).continuous)
    have hev : ∀ᶠ k : ℕ in Filter.atTop, ‖taylorPartialSum f N (seq k)‖ ≤ 1 := by
      refine Filter.Eventually.of_forall fun k ↦ norm_taylorPartialSum_le_one_of_lt hf hN1 ?_
      have hk_nonneg : 0 ≤ (1 : ℝ) - 1 / ((k : ℝ) + 2) := by
        have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact sub_nonneg.mpr (div_le_one_of_le₀ hk2 (by positivity))
      have hk_lt : (1 : ℝ) - 1 / ((k : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
      have hnorm_seq : ‖seq k‖ = (1 - 1 / ((k : ℝ) + 2)) * ‖z‖ := by
        simp only [seq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_nonneg]
      rw [hnorm_seq, heq]
      nlinarith
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hseq_tend) hev

/-- Strict Rogosinski inequality on $\|z\| < 1 / 2$: if $f \in \mathcal{B}(\mathbb{D})$ satisfies
$\|f(0)\| < 1$ (for instance whenever $f$ is non-constant), then $\|S_N(z)\| < 1$ for every
$N \ge 1$ and every $z \in B(0, 1 / 2)$. -/
theorem norm_taylorPartialSum_lt_one {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) (hf₀ : ‖f 0‖ < 1)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    ‖taylorPartialSum f N z‖ < 1 := by
  have hz_lt : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
  have hle : ‖taylorPartialSum f N z‖ ≤ 1 := norm_taylorPartialSum_le_one hf N hz_lt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdiff : DifferentiableOn ℂ (taylorPartialSum f N) (Metric.ball (0 : ℂ) (1 / 2)) := by
    rw [funext (taylorPartialSum_def f N)]
    exact DifferentiableOn.fun_sum fun n _ ↦
      (differentiableOn_const _).mul (differentiableOn_id.pow n)
  have hisMax : IsMaxOn (norm ∘ taylorPartialSum f N) (Metric.ball (0 : ℂ) (1 / 2)) z :=
    fun w hw ↦ by
      simp only [Function.comp_apply, heq]
      exact norm_taylorPartialSum_le_one hf N (mem_ball_zero_iff.mp hw).le
  have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) (1 / 2)).isPreconnected Metric.isOpen_ball hdiff hz hisMax
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := Metric.mem_ball_self (by norm_num)
  have hf0_eq : ‖f 0‖ = 1 := by
    rw [← taylorPartialSum_apply_zero_of_pos f hN, hconst h0_mem]
    simpa using heq
  linarith

/-- Sharpness of the Rogosinski constant $1 / 2$: for every $r \in (1 / 2, 1)$, there exist
$f \in \mathcal{B}(\mathbb{D})$ and $z \in B(0, r)$ such that $\|S_2(z)\| > 1$. -/
theorem exists_one_lt_norm_taylorPartialSum {r : ℝ} (hr₁ : 1 / 2 < r) (hr₂ : r < 1) :
    ∃ f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1),
      ∃ z ∈ Metric.ball (0 : ℂ) r, 1 < ‖taylorPartialSum f 2 z‖ := by
  set ρ : ℝ := (1 / 2 + r) / 2 with hρ_def
  have hρ_gt : 1 / 2 < ρ := by linarith
  have hρ_lt_r : ρ < r := by linarith
  have hρ_pos : 0 < ρ := by linarith
  set a : ℝ := 1 / (2 * ρ)
  have ha_pos : 0 < a := div_pos one_pos (by linarith)
  have ha_lt : a < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ha_abs : |a| < 1 := by rwa [abs_of_nonneg ha_pos.le]
  refine ⟨diskAutomorphismReal a, diskAutomorphismReal_mem_boundedAnalyticOn ha_abs,
    -(ρ : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    exact hρ_lt_r
  · have hsum := taylorPartialSum_eq_sum_of_hasSum
      (fun w hw ↦ hasSum_diskAutomorphismReal ha_abs.le hw) 2 (-(ρ : ℂ))
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [diskAutomorphismCoeff_zero, pow_zero, mul_one, diskAutomorphismCoeff_succ, pow_one]
    have hval : (a : ℂ) + -((1 * (1 - a ^ 2) : ℝ) : ℂ) * -(ρ : ℂ) =
        ((a + (1 - a ^ 2) * ρ : ℝ) : ℂ) := by push_cast; ring
    have hgt : 1 < a + (1 - a ^ 2) * ρ := by
      have heq : a + (1 - a ^ 2) * ρ - 1 = (2 * ρ - 1) ^ 2 / (4 * ρ) := by
        simp only [a]; field_simp [hρ_pos.ne']; ring
      have hpos : 0 < (2 * ρ - 1) ^ 2 / (4 * ρ) :=
        div_pos (sq_pos_of_pos (by linarith)) (by linarith)
      linarith
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hgt

/-- The Rogosinski radius of $\mathcal{B}(\mathbb{D})$, defined as the supremum of $r \in (0, 1)$
such that $\|S_N(z)\| \le 1$ for all $f \in \mathcal{B}(\mathbb{D})$, $N \ge 1$, and
$z \in B(0, r)$. -/
noncomputable def rogosinskiRadius : ℝ :=
  sSup {r : ℝ | r ∈ Set.Ioo 0 1 ∧
    ∀ f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1), ∀ N : ℕ, 1 ≤ N →
      ∀ z ∈ Metric.ball (0 : ℂ) r, ‖taylorPartialSum f N z‖ ≤ 1}

theorem rogosinskiRadius_def :
    rogosinskiRadius =
      sSup {r : ℝ | r ∈ Set.Ioo 0 1 ∧
        ∀ f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1), ∀ N : ℕ, 1 ≤ N →
          ∀ z ∈ Metric.ball (0 : ℂ) r, ‖taylorPartialSum f N z‖ ≤ 1} := by
  rfl

/-- The Rogosinski radius of $\mathcal{B}(\mathbb{D})$ equals $1 / 2$. -/
theorem rogosinskiRadius_eq_one_half : rogosinskiRadius = 1 / 2 := by
  rw [rogosinskiRadius_def]
  refine csSup_Ioo_eq (by norm_num) (by norm_num)
    (fun f hf N _ z hz ↦ norm_taylorPartialSum_le_one hf N (mem_ball_zero_iff.mp hz).le)
    (fun r hr₁ hr₂ h ↦ ?_)
  obtain ⟨f, hf, z, hz, hgt⟩ := exists_one_lt_norm_taylorPartialSum hr₁ hr₂
  linarith [h f hf 2 (by norm_num) z hz]

/-- The Kayumov--Ponnusamy Bohr--Rogosinski sum
$R_N^f(z) = \|f(z)\| + \sum_{k=0}^\infty \|f^{(N+k)}(0) / (N+k)!\| \|z\|^{N+k}$. -/
noncomputable def bohrRogosinskiSum (f : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℝ :=
  ‖f z‖ + ∑' k : ℕ, ‖taylorCoeff f 0 (N + k)‖ * ‖z‖ ^ (N + k)

theorem bohrRogosinskiSum_def (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    bohrRogosinskiSum f N z = ‖f z‖ + ∑' k : ℕ, ‖taylorCoeff f 0 (N + k)‖ * ‖z‖ ^ (N + k) := by
  rfl

@[simp, grind =]
theorem bohrRogosinskiSum_zero (f : ℂ → ℂ) (z : ℂ) :
    bohrRogosinskiSum f 0 z = ‖f z‖ + majorantSeries f ‖z‖ := by
  simp [bohrRogosinskiSum_def, majorantSeries_def]

/-- For every $f \in \mathcal{B}(\mathbb{D})$, $N \in \mathbb{N}$, and $z \in \mathbb{D}$, the
Bohr--Rogosinski tail series $\sum_{k=0}^\infty \|f^{(N+k)}(0) / (N+k)!\| \|z\|^{N+k}$ is
summable. -/
theorem summable_bohrRogosinskiTail {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun k : ℕ ↦ ‖taylorCoeff f 0 (N + k)‖ * ‖z‖ ^ (N + k)) := by
  have hs := summable_majorantSeries hf (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  exact ((summable_nat_add_iff N).mpr hs).congr fun k ↦ by rw [Nat.add_comm]

/-- Tail-subtraction identity $S_N(z) = f(z) - \sum_{k=0}^\infty a_{N+k} z^{N+k}$ for
$f \in \mathcal{B}(\mathbb{D})$ and $z \in \mathbb{D}$. -/
theorem taylorPartialSum_eq_sub_tsum {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    taylorPartialSum f N z = f z - ∑' k : ℕ, taylorCoeff f 0 (N + k) * z ^ (N + k) := by
  have hf_sum : HasSum (fun n ↦ taylorCoeff f 0 n * z ^ n) (f z) :=
    (hasSum_taylorCoeff_of_mem_boundedAnalyticOn_ball hf hz).congr_fun fun n ↦ by rw [sub_zero]
  have htail : HasSum (fun k ↦ taylorCoeff f 0 (N + k) * z ^ (N + k))
      (f z - taylorPartialSum f N z) := by
    rw [taylorPartialSum_def]
    exact ((hasSum_nat_add_iff' N).mpr hf_sum).congr_fun fun k ↦ by rw [Nat.add_comm]
  rw [htail.tsum_eq]
  ring

/-- The Bohr--Rogosinski sum dominates the modulus of the $N$-th partial sum throughout the open
unit disk: $\|S_N(z)\| \le R_N^f(z)$ for every $f \in \mathcal{B}(\mathbb{D})$,
$N \in \mathbb{N}$, and $z \in \mathbb{D}$. -/
theorem norm_taylorPartialSum_le_bohrRogosinskiSum {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖taylorPartialSum f N z‖ ≤ bohrRogosinskiSum f N z := by
  have hs_norm : Summable (fun k : ℕ ↦ ‖taylorCoeff f 0 (N + k) * z ^ (N + k)‖) := by
    refine (summable_bohrRogosinskiTail hf N hz).congr fun k ↦ ?_
    rw [norm_mul, norm_pow]
  rw [taylorPartialSum_eq_sub_tsum hf N hz, bohrRogosinskiSum_def]
  calc
    ‖f z - ∑' k : ℕ, taylorCoeff f 0 (N + k) * z ^ (N + k)‖
      ≤ ‖f z‖ + ‖∑' k : ℕ, taylorCoeff f 0 (N + k) * z ^ (N + k)‖ := norm_sub_le _ _
    _ ≤ ‖f z‖ + ∑' k : ℕ, ‖taylorCoeff f 0 (N + k) * z ^ (N + k)‖ := by
          gcongr; exact norm_tsum_le_tsum_norm hs_norm
    _ = ‖f z‖ + ∑' k : ℕ, ‖taylorCoeff f 0 (N + k)‖ * ‖z‖ ^ (N + k) := by
          congr 1; exact tsum_congr fun k ↦ by rw [norm_mul, norm_pow]

/-- The $N$-th Bohr--Rogosinski radius of $\mathcal{B}(\mathbb{D})$, defined as the supremum of
$r \in (0, 1)$ such that $R_N^f(z) \le 1$ for all $f \in \mathcal{B}(\mathbb{D})$ and
$z \in B(0, r)$. -/
noncomputable def bohrRogosinskiRadius (N : ℕ) : ℝ :=
  sSup {r : ℝ | r ∈ Set.Ioo 0 1 ∧
    ∀ f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1),
      ∀ z ∈ Metric.ball (0 : ℂ) r, bohrRogosinskiSum f N z ≤ 1}

theorem bohrRogosinskiRadius_def (N : ℕ) :
    bohrRogosinskiRadius N =
      sSup {r : ℝ | r ∈ Set.Ioo 0 1 ∧
        ∀ f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1),
          ∀ z ∈ Metric.ball (0 : ℂ) r, bohrRogosinskiSum f N z ≤ 1} := by
  rfl

private lemma norm_le_lindelof_of_mem_boundedAnalyticOn {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) := by
  set α : ℂ := f 0
  have hα_le : ‖α‖ ≤ 1 :=
    norm_le_one_of_mem_boundedAnalyticOn hf (Metric.mem_ball_self zero_lt_one)
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rcases eq_or_lt_of_le hα_le with hα_eq | hα_lt
  · rw [hα_eq, one_mul, div_self (by linarith [norm_nonneg z])]
    exact norm_le_one_of_mem_boundedAnalyticOn hf hz
  · obtain ⟨hf_diff, hf_le⟩ :=
      (mem_boundedAnalyticOn_iff_differentiableOn Metric.isOpen_ball).mp hf
    have hden_ne : ∀ w : ℂ, ‖w‖ ≤ 1 → 1 - conj α * w ≠ 0 := fun w hw h0 ↦ by
      have hlt : ‖conj α * w‖ < 1 := by
        rw [norm_mul, norm_conj]
        nlinarith [norm_nonneg w, norm_nonneg α]
      have h1 := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_one] at h1; linarith
    let h : ℂ → ℂ := fun w ↦ (f w - α) / (1 - conj α * f w)
    have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
      DifferentiableOn.div (hf_diff.sub (differentiableOn_const α))
        ((differentiableOn_const 1).sub ((differentiableOn_const (conj α)).mul hf_diff))
        fun w hw ↦ hden_ne (f w) (hf_le w hw)
    have hh_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h w‖ ≤ 1 := fun w hw ↦ by
      have hfw : ‖f w‖ ≤ 1 := hf_le w hw
      have hsq : ‖f w - α‖ ^ 2 ≤ ‖1 - conj α * f w‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
        have hre : (conj α * f w).re = (f w * conj α).re := by rw [mul_comm]
        have hsub1 : normSq (1 - conj α * f w) =
            1 + normSq α * normSq (f w) - 2 * (conj α * f w).re := by
          rw [normSq_sub, normSq_one, normSq_mul, normSq_conj]
          simp [mul_comm]
        have hsub2 : normSq (f w - α) =
            normSq (f w) + normSq α - 2 * (f w * conj α).re := by
          rw [normSq_sub]
        have hprod : 0 ≤ (1 - normSq α) * (1 - normSq (f w)) := by
          rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
          exact mul_nonneg (by nlinarith [norm_nonneg α]) (by nlinarith [norm_nonneg (f w)])
        linarith
      have hden_pos : 0 < ‖1 - conj α * f w‖ := norm_pos_iff.mpr (hden_ne (f w) hfw)
      rw [norm_div, div_le_one hden_pos]
      nlinarith [norm_nonneg (f w - α)]
    have hh_mem : h ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
      (mem_boundedAnalyticOn_iff_differentiableOn Metric.isOpen_ball).mpr ⟨hh_diff, hh_le⟩
    have hh0 : h 0 = 0 := by simp [h, α]
    have hh_shift_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k ↦ taylorCoeff h 0 (1 + k) * w ^ (1 + k)) (h w) := fun w hw ↦ by
      have hs : HasSum (fun n ↦ taylorCoeff h 0 n * w ^ n) (h w) :=
        (hasSum_taylorCoeff_of_mem_boundedAnalyticOn_ball hh_mem hw).congr_fun
          fun n ↦ by rw [sub_zero]
      have hs1 := (hasSum_nat_add_iff' 1).mpr hs
      simp only [Finset.sum_range_one, taylorCoeff_zero, hh0, zero_mul, sub_zero] at hs1
      exact hs1.congr_fun fun k ↦ by rw [Nat.add_comm]
    obtain ⟨hg_mem, hg_sum, _, _⟩ := zero_order_factorization hh_mem hh_shift_sum
    have hhz_le : ‖h z‖ ≤ ‖z‖ := by
      have hhz_eq : h z = z * ∑' k, taylorCoeff h 0 (1 + k) * z ^ k :=
        (hh_shift_sum z hz).unique
          (((hg_sum z hz).mul_left z).congr_fun fun k ↦ by
            rw [Nat.add_comm 1 k, pow_succ']; ring)
      rw [hhz_eq, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg z) (norm_le_one_of_mem_boundedAnalyticOn hg_mem hz)
    set u : ℂ := h z
    have hα_nn : 0 ≤ ‖α‖ := norm_nonneg α
    have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
    have hu_lt : ‖u‖ < 1 := lt_of_le_of_lt hhz_le hz_lt
    have h1αu_ne : 1 + conj α * u ≠ 0 := fun h0 ↦ by
      have hlt : ‖conj α * u‖ < 1 := by
        rw [norm_mul, norm_conj]; nlinarith
      have h1 := congrArg norm (eq_neg_of_add_eq_zero_right h0)
      rw [norm_neg, norm_one] at h1; linarith
    have hfz_eq : f z = (u + α) / (1 + conj α * u) := by
      have hden_fz : 1 - conj α * f z ≠ 0 := hden_ne (f z) (hf_le z hz)
      have hu_def : u * (1 - conj α * f z) = f z - α := div_mul_cancel₀ _ hden_fz
      have hlin : (1 + conj α * u) * f z = u + α := by
        calc
          (1 + conj α * u) * f z = f z - u * (1 - conj α * f z) + u := by ring
          _ = u + α := by rw [hu_def]; ring
      rw [← hlin, mul_div_cancel_left₀ _ h1αu_ne]
    have hmob_le : ‖(u + α) / (1 + conj α * u)‖ ≤ (‖u‖ + ‖α‖) / (1 + ‖α‖ * ‖u‖) := by
      have hden1_pos : 0 < ‖1 + conj α * u‖ := norm_pos_iff.mpr h1αu_ne
      have hden2_pos : 0 < 1 + ‖α‖ * ‖u‖ := by positivity
      rw [norm_div, div_le_div_iff₀ hden1_pos hden2_pos]
      have hsq : (‖u + α‖ * (1 + ‖α‖ * ‖u‖)) ^ 2 ≤ ((‖u‖ + ‖α‖) * ‖1 + conj α * u‖) ^ 2 := by
        rw [mul_pow, mul_pow, ← normSq_eq_norm_sq (u + α), ← normSq_eq_norm_sq (1 + conj α * u)]
        have hns1 : normSq (u + α) = ‖u‖ ^ 2 + ‖α‖ ^ 2 + 2 * (u * conj α).re := by
          rw [normSq_add, normSq_eq_norm_sq, normSq_eq_norm_sq]
        have hns2 : normSq (1 + conj α * u) = 1 + ‖α‖ ^ 2 * ‖u‖ ^ 2 + 2 * (u * conj α).re := by
          rw [normSq_add, normSq_one, normSq_mul, normSq_conj, normSq_eq_norm_sq,
            normSq_eq_norm_sq]
          simp [mul_comm]
        have hre_le : (u * conj α).re ≤ ‖u‖ * ‖α‖ :=
          (re_le_norm _).trans (by rw [norm_mul, norm_conj])
        rw [hns1, hns2]
        have hfac : 0 ≤ (1 - ‖α‖ ^ 2) * (1 - ‖u‖ ^ 2) * (‖u‖ * ‖α‖ - (u * conj α).re) :=
          mul_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (by linarith)
        nlinarith
      have hrhs_nn : 0 ≤ (‖u‖ + ‖α‖) * ‖1 + conj α * u‖ := by positivity
      nlinarith
    have hmono : (‖u‖ + ‖α‖) / (1 + ‖α‖ * ‖u‖) ≤ (‖α‖ + ‖z‖) / (1 + ‖α‖ * ‖z‖) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac : 0 ≤ (1 - ‖α‖ ^ 2) * (‖z‖ - ‖u‖) :=
        mul_nonneg (by nlinarith) (sub_nonneg.mpr hhz_le)
      nlinarith
    rw [hfz_eq]
    exact hmob_le.trans hmono

private lemma sqrt_five_bounds :
    2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 ∧ Real.sqrt 5 ^ 2 = 5 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  exact ⟨by nlinarith, by nlinarith, hsq⟩

/-- Kayumov--Ponnusamy inequality for $N = 1$: for every $f \in \mathcal{B}(\mathbb{D})$ and every
$z \in \mathbb{C}$ with $\|z\| \le \sqrt{5} - 2$, $R_1^f(z) \le 1$. -/
theorem bohrRogosinskiSum_one_le_one {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : ‖z‖ ≤ Real.sqrt 5 - 2) :
    bohrRogosinskiSum f 1 z ≤ 1 := by
  obtain ⟨_, hsqrt5_lt, hsqrt5_sq⟩ := sqrt_five_bounds
  set ρ : ℝ := ‖z‖
  have hρ₀ : 0 ≤ ρ := norm_nonneg z
  have hρ₁ : ρ < 1 := by linarith
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hρ₁
  set a : ℝ := ‖f 0‖
  have ha₀ : 0 ≤ a := norm_nonneg (f 0)
  have ha₁ : a ≤ 1 := norm_le_one_of_mem_boundedAnalyticOn hf (Metric.mem_ball_self zero_lt_one)
  have hlind : ‖f z‖ ≤ (a + ρ) / (1 + a * ρ) := norm_le_lindelof_of_mem_boundedAnalyticOn hf hz_mem
  have hgeom : HasSum (fun k : ℕ ↦ (1 - a ^ 2) * ρ ^ (1 + k))
      ((1 - a ^ 2) * (ρ / (1 - ρ))) := by
    rw [show (1 - a ^ 2) * (ρ / (1 - ρ)) = ((1 - a ^ 2) * ρ) * (1 - ρ)⁻¹ by ring]
    exact ((hasSum_geometric_of_lt_one hρ₀ hρ₁).mul_left ((1 - a ^ 2) * ρ)).congr_fun
      fun k ↦ by rw [Nat.add_comm 1 k, pow_succ]; ring
  have htail_le : ∑' k : ℕ, ‖taylorCoeff f 0 (1 + k)‖ * ρ ^ (1 + k) ≤
      (1 - a ^ 2) * (ρ / (1 - ρ)) := by
    rw [← hgeom.tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_bohrRogosinskiTail hf 1 hz_mem)
      hgeom.summable
    exact mul_le_mul_of_nonneg_right
      (norm_taylorCoeff_zero_le_one_sub_norm_sq hf (by omega)) (pow_nonneg hρ₀ _)
  have hpoly : ρ ^ 2 + 4 * ρ - 1 ≤ 0 := by
    have hle : (ρ + 2) ^ 2 ≤ 5 := by
      rw [← hsqrt5_sq]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1aρ : 0 < 1 + a * ρ := by positivity
  have hcomb : (a + ρ) / (1 + a * ρ) + (1 - a ^ 2) * (ρ / (1 - ρ)) ≤ 1 := by
    have hdiff : 1 - ((a + ρ) / (1 + a * ρ) + (1 - a ^ 2) * (ρ / (1 - ρ))) =
        (1 - a) * ((1 - ρ) ^ 2 - (1 + a) * (1 + a * ρ) * ρ) / ((1 + a * ρ) * (1 - ρ)) := by
      field_simp [h1aρ.ne', h1ρ.ne']; ring
    have hnum_nonneg : 0 ≤ (1 - ρ) ^ 2 - (1 + a) * (1 + a * ρ) * ρ := by
      have hprod_le : (1 + a) * (1 + a * ρ) * ρ ≤ 2 * (1 + ρ) * ρ := by
        have h1 : (1 + a) * (1 + a * ρ) ≤ 2 * (1 + ρ) := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 hρ₀
      nlinarith
    have hquot : 0 ≤ (1 - a) * ((1 - ρ) ^ 2 - (1 + a) * (1 + a * ρ) * ρ) /
        ((1 + a * ρ) * (1 - ρ)) :=
      div_nonneg (mul_nonneg (by linarith) hnum_nonneg) (mul_pos h1aρ h1ρ).le
    linarith
  rw [bohrRogosinskiSum_def]
  linarith

/-- Sharpness of $\sqrt{5} - 2$ for the first Bohr--Rogosinski sum: for every
$r \in (\sqrt{5} - 2, 1)$, there exist $f \in \mathcal{B}(\mathbb{D})$ and $z \in B(0, r)$ such
that $R_1^f(z) > 1$. -/
theorem exists_one_lt_bohrRogosinskiSum_one {r : ℝ} (hr₁ : Real.sqrt 5 - 2 < r) (hr₂ : r < 1) :
    ∃ f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1),
      ∃ z ∈ Metric.ball (0 : ℂ) r, 1 < bohrRogosinskiSum f 1 z := by
  obtain ⟨hsqrt5_gt, _, hsqrt5_sq⟩ := sqrt_five_bounds
  set ρ : ℝ := (Real.sqrt 5 - 2 + r) / 2 with hρ_def
  have hρ_gt : Real.sqrt 5 - 2 < ρ := by linarith
  have hρ_lt_r : ρ < r := by linarith
  have hρ_lt_1 : ρ < 1 := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hpoly_pos : 0 < ρ ^ 2 + 4 * ρ - 1 := by
    have hgt : 5 < (ρ + 2) ^ 2 := by
      rw [← hsqrt5_sq]
      exact pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    nlinarith
  set δ : ℝ := min (1 / 2) ((ρ ^ 2 + 4 * ρ - 1) / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_poly : 8 * δ ≤ ρ ^ 2 + 4 * ρ - 1 := by
    have h := min_le_right (1 / 2) ((ρ ^ 2 + 4 * ρ - 1) / 8)
    linarith
  set a : ℝ := 1 - δ
  have ha_pos : 0 < a := by linarith
  have ha_lt : a < 1 := by linarith
  have ha_abs : |a| < 1 := by rwa [abs_of_nonneg ha_pos.le]
  refine ⟨diskAutomorphismReal a, diskAutomorphismReal_mem_boundedAnalyticOn ha_abs,
    -(ρ : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    exact hρ_lt_r
  · have hz_norm : ‖-(ρ : ℂ)‖ = ρ := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hfz_norm : ‖diskAutomorphismReal a (-(ρ : ℂ))‖ = (a + ρ) / (1 + a * ρ) := by
      rw [diskAutomorphismReal_def,
        show ((a : ℂ) - -(ρ : ℂ)) / (1 - (a : ℂ) * -(ρ : ℂ)) =
          (((a + ρ) / (1 + a * ρ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity))]
    have ha_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1, _ :=
      fun w hw ↦ hasSum_diskAutomorphismReal ha_abs.le hw
    have ha_eq : ∀ n, taylorCoeff (diskAutomorphismReal a) 0 n = diskAutomorphismCoeff a n := by
      obtain ⟨_, hcoeff⟩ := eq_taylorCoeff_of_hasSum_ball zero_lt_one
        (fun w hw ↦ (ha_sum w hw).congr_fun fun n ↦ by rw [sub_zero])
      exact fun n ↦ (hcoeff n).symm
    have haρ_lt : a * ρ < 1 := by nlinarith
    have hgeom : HasSum (fun k : ℕ ↦ ((1 - a ^ 2) * ρ) * (a * ρ) ^ k)
        ((1 - a ^ 2) * ρ / (1 - a * ρ)) := by
      simpa [div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one (mul_nonneg ha_pos.le hρ_pos.le) haρ_lt).mul_left
          ((1 - a ^ 2) * ρ)
    have htail_eq : ∑' k : ℕ, ‖taylorCoeff (diskAutomorphismReal a) 0 (1 + k)‖ * ρ ^ (1 + k) =
        (1 - a ^ 2) * ρ / (1 - a * ρ) := by
      rw [← hgeom.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      rw [ha_eq, Nat.add_comm, norm_diskAutomorphismCoeff_succ ha_pos.le ha_lt.le, pow_succ,
        mul_pow]
      ring
    rw [bohrRogosinskiSum_def, hz_norm, hfz_norm, htail_eq]
    have h1aρ_pos : 0 < 1 + a * ρ := by positivity
    have h1_sub_aρ_pos : 0 < 1 - a * ρ := by linarith
    have hdiff : (a + ρ) / (1 + a * ρ) + (1 - a ^ 2) * ρ / (1 - a * ρ) - 1 =
        (1 - a) * ((1 + a) * ρ * (1 + a * ρ) - (1 - ρ) * (1 - a * ρ)) /
          ((1 + a * ρ) * (1 - a * ρ)) := by
      field_simp [h1aρ_pos.ne', h1_sub_aρ_pos.ne']; ring
    have hnum_pos : 0 < (1 + a) * ρ * (1 + a * ρ) - (1 - ρ) * (1 - a * ρ) := by
      have hexp : (1 + a) * ρ * (1 + a * ρ) - (1 - ρ) * (1 - a * ρ) =
          (ρ ^ 2 + 4 * ρ - 1) - δ * ρ * (2 * ρ + 2 - δ * ρ) := by
        simp only [a]; ring
      have hquad_lt : ρ * (2 * ρ + 2 - δ * ρ) < 4 := by nlinarith
      have hbound : δ * ρ * (2 * ρ + 2 - δ * ρ) < 4 * δ := by
        linarith [mul_lt_mul_of_pos_left hquad_lt hδ_pos]
      linarith
    have hpos : 0 < (1 - a) * ((1 + a) * ρ * (1 + a * ρ) - (1 - ρ) * (1 - a * ρ)) /
        ((1 + a * ρ) * (1 - a * ρ)) :=
      div_pos (mul_pos (by linarith) hnum_pos) (mul_pos h1aρ_pos h1_sub_aρ_pos)
    linarith

/-- The first Bohr--Rogosinski radius of $\mathcal{B}(\mathbb{D})$ equals $\sqrt{5} - 2$. -/
theorem bohrRogosinskiRadius_one : bohrRogosinskiRadius 1 = Real.sqrt 5 - 2 := by
  obtain ⟨hsqrt5_gt, hsqrt5_lt, _⟩ := sqrt_five_bounds
  rw [bohrRogosinskiRadius_def]
  refine csSup_Ioo_eq (by linarith) (by linarith)
    (fun f hf z hz ↦ bohrRogosinskiSum_one_le_one hf (mem_ball_zero_iff.mp hz).le)
    (fun r hr₁ hr₂ h ↦ ?_)
  obtain ⟨f, hf, z, hz, hgt⟩ := exists_one_lt_bohrRogosinskiSum_one hr₁ hr₂
  linarith [h f hf z hz]

/-! ### Shifted-disk majorant series and Bohr radius $R_{\Omega_\gamma}$ -/

/-- The shifted-disk majorant series
$M_f(\rho) = \sum_{n=0}^\infty \|f^{(n)}(-\gamma / (1 - \gamma)) / n!\| (\rho / (1 - \gamma))^n$
associated with a function $f$ around the center $-\gamma / (1 - \gamma)$ of $\Omega_\gamma$. -/
noncomputable def shiftedMajorantSeries (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, ‖taylorCoeff f (-(γ : ℂ) / (1 - (γ : ℂ))) n‖ * (ρ / (1 - γ)) ^ n

theorem shiftedMajorantSeries_def (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedMajorantSeries γ f ρ =
      ∑' n : ℕ, ‖taylorCoeff f (-(γ : ℂ) / (1 - (γ : ℂ))) n‖ * (ρ / (1 - γ)) ^ n := by
  rfl

@[simp, grind =]
theorem shiftedMajorantSeries_zero_left (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedMajorantSeries 0 f ρ = majorantSeries f ρ := by
  simp [shiftedMajorantSeries_def, majorantSeries_def]

@[simp, grind =]
theorem shiftedMajorantSeries_zero_right (γ : ℝ) (f : ℂ → ℂ) :
    shiftedMajorantSeries γ f 0 = ‖f (-(γ : ℂ) / (1 - (γ : ℂ)))‖ := by
  rw [shiftedMajorantSeries_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp

/-- The shifted-disk majorant series $\sum_{n=0}^\infty \|a_n\| (\rho / (1 - \gamma))^n$ of a
shifted coefficient sequence $a : \mathbb{N} \to \mathbb{C}$. -/
noncomputable def shiftedMajorantSeriesCoeff (γ : ℝ) (a : ℕ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ * (ρ / (1 - γ)) ^ n

theorem shiftedMajorantSeriesCoeff_def (γ : ℝ) (a : ℕ → ℂ) (ρ : ℝ) :
    shiftedMajorantSeriesCoeff γ a ρ = ∑' n : ℕ, ‖a n‖ * (ρ / (1 - γ)) ^ n := by
  rfl

@[simp, grind =]
theorem shiftedMajorantSeriesCoeff_zero_left (a : ℕ → ℂ) (ρ : ℝ) :
    shiftedMajorantSeriesCoeff 0 a ρ = majorantSeriesCoeff a ρ := by
  simp [shiftedMajorantSeriesCoeff_def, majorantSeriesCoeff_def]

@[simp, grind =]
theorem shiftedMajorantSeriesCoeff_zero_right (γ : ℝ) (a : ℕ → ℂ) :
    shiftedMajorantSeriesCoeff γ a 0 = ‖a 0‖ := by
  rw [shiftedMajorantSeriesCoeff_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp

/-- If $\sum_{n=0}^\infty a_n (z + \gamma / (1 - \gamma))^n = f(z)$ on $\Omega_\gamma$ with
$\gamma < 1$, then `shiftedMajorantSeriesCoeff γ a ρ` equals `shiftedMajorantSeries γ f ρ`. -/
theorem shiftedMajorantSeriesCoeff_eq_shiftedMajorantSeries {γ : ℝ} (hγ : γ < 1)
    {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z))
    (ρ : ℝ) :
    shiftedMajorantSeriesCoeff γ a ρ = shiftedMajorantSeries γ f ρ := by
  obtain ⟨_, hcoeff⟩ := eq_taylorCoeff_of_hasSum_shiftedDisk hγ ha
  simp only [shiftedMajorantSeriesCoeff_def, shiftedMajorantSeries_def, hcoeff]

private lemma norm_taylorCoeff_shiftedDisk_eq {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (n : ℕ) :
    ‖taylorCoeff f (-(γ : ℂ) / (1 - (γ : ℂ))) n‖ / (1 - γ) ^ n =
      ‖taylorCoeff (f ∘ unitToShifted γ) 0 n‖ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hg_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k ↦ (taylorCoeff f (-(γ : ℂ) / (1 - (γ : ℂ))) k / (1 - (γ : ℂ)) ^ k) *
        (w - 0) ^ k) ((f ∘ unitToShifted γ) w) := fun w hw ↦ by
    refine (hasSum_taylorCoeff_shiftedDisk hf (mapsTo_unitToShifted hγ hw)).congr_fun fun k ↦ ?_
    rw [unitToShifted_add_div hγ.ne, div_pow, sub_zero]
    ring
  obtain ⟨_, hcoeff⟩ := eq_taylorCoeff_of_hasSum_ball zero_lt_one hg_sum
  rw [← hcoeff n, norm_div, norm_pow,
    show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg h1γ.le]

/-- Affine pullback identity: for $\gamma < 1$ and $f$ complex differentiable on $\Omega_\gamma$,
`shiftedMajorantSeries γ f ρ` coincides with the unit-disk majorant series of
$f \circ \Phi_\gamma$. -/
theorem shiftedMajorantSeries_eq_majorantSeries_comp {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (ρ : ℝ) :
    shiftedMajorantSeries γ f ρ = majorantSeries (f ∘ unitToShifted γ) ρ := by
  rw [shiftedMajorantSeries_def, majorantSeries_def]
  refine tsum_congr fun n ↦ ?_
  rw [div_pow, ← norm_taylorCoeff_shiftedDisk_eq hγ hf n]
  ring

/-- Summability of the shifted-disk majorant series for $\gamma < 1$,
$f \in \mathcal{B}(\Omega_\gamma)$, and $\rho \in [0, 1)$. -/
theorem summable_shiftedMajorantSeries {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦
      ‖taylorCoeff f (-(γ : ℂ) / (1 - (γ : ℂ))) n‖ * (ρ / (1 - γ)) ^ n) := by
  have hg : f ∘ unitToShifted γ ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
    comp_mem_boundedAnalyticOn_of_differentiableOn Metric.isOpen_ball hf
      (differentiable_unitToShifted γ).differentiableOn (mapsTo_unitToShifted hγ)
  refine (summable_majorantSeries hg hρ₀ hρ₁).congr fun n ↦ ?_
  rw [← norm_taylorCoeff_shiftedDisk_eq hγ (differentiableOn_of_mem_boundedAnalyticOn hf) n,
    div_pow]
  ring

/-- Summability of the coefficient shifted-disk majorant series for any power series converging on
$\Omega_\gamma$ ($\gamma < 1$) and $\rho \in [0, 1)$. -/
theorem summable_shiftedMajorantSeriesCoeff {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ ↦ ‖a n‖ * (ρ / (1 - γ)) ^ n) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hg_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n ↦ (a n / (1 - (γ : ℂ)) ^ n) * w ^ n) (f (unitToShifted γ w)) := fun w hw ↦
    (ha (unitToShifted γ w) (mapsTo_unitToShifted hγ hw)).congr_fun fun n ↦ by
      rw [unitToShifted_add_div hγ.ne, div_pow]; ring
  refine (summable_majorantSeriesCoeff hg_sum hρ₀ hρ₁).congr fun n ↦ ?_
  rw [norm_div, norm_pow,
    show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg h1γ.le, div_pow]
  ring

/-- The shifted-disk Bohr radius $R_{\Omega_\gamma} = \sup \{\rho \in (0, 1) : \forall f \in
\mathcal{B}(\Omega_\gamma),\, M_f(\rho) \le 1\}$. -/
noncomputable def shiftedBohrRadius (γ : ℝ) : ℝ :=
  sSup {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧
    ∀ f ∈ boundedAnalyticOn (shiftedDisk γ), shiftedMajorantSeries γ f ρ ≤ 1}

theorem shiftedBohrRadius_def (γ : ℝ) :
    shiftedBohrRadius γ =
      sSup {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧
        ∀ f ∈ boundedAnalyticOn (shiftedDisk γ), shiftedMajorantSeries γ f ρ ≤ 1} := by
  rfl

/-- Sharp Bohr inequality on the shifted disk $\Omega_\gamma$: for $\gamma < 1$, every
$f \in \mathcal{B}(\Omega_\gamma)$, and every $\rho \in [0, 1 / 3]$,
`shiftedMajorantSeries γ f ρ ≤ 1`. -/
theorem shiftedMajorantSeries_le_one {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) :
    shiftedMajorantSeries γ f ρ ≤ 1 := by
  have hg : f ∘ unitToShifted γ ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
    comp_mem_boundedAnalyticOn_of_differentiableOn Metric.isOpen_ball hf
      (differentiable_unitToShifted γ).differentiableOn (mapsTo_unitToShifted hγ)
  rw [shiftedMajorantSeries_eq_majorantSeries_comp hγ
    (differentiableOn_of_mem_boundedAnalyticOn hf)]
  exact majorantSeries_le_one hg hρ₀ hρ

/-- Coefficient form of the shifted-disk Bohr inequality at $|\gamma + (1 - \gamma) z| = \rho$:
for $\gamma < 1$, $f \in \mathcal{B}(\Omega_\gamma)$ with shifted expansion
$f(w) = \sum_{n=0}^\infty a_n (w + \gamma / (1 - \gamma))^n$ on $\Omega_\gamma$, and
$\|\gamma + (1 - \gamma) z\| = \rho \le 1 / 3$,
$\sum_{n=0}^\infty \|a_n\| (\rho / (1 - \gamma))^n \le 1$. -/
theorem shiftedMajorantSeriesCoeff_le_one {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ w ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (w + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f w))
    {z : ℂ} {ρ : ℝ} (hz : ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ = ρ) (hρ : ρ ≤ 1 / 3) :
    shiftedMajorantSeriesCoeff γ a ρ ≤ 1 := by
  have hρ₀ : 0 ≤ ρ := hz ▸ norm_nonneg _
  rw [shiftedMajorantSeriesCoeff_eq_shiftedMajorantSeries hγ ha]
  exact shiftedMajorantSeries_le_one hγ hf hρ₀ hρ

/-- Closed-form shifted majorant series of `shiftedExtremal γ r`: for $\gamma < 1$,
$r \in [0, 1]$, and $\rho \in [0, 1)$,
`shiftedMajorantSeries γ (shiftedExtremal γ r) ρ = r + (1 - r^2) ρ / (1 - r ρ)`. -/
theorem shiftedMajorantSeries_shiftedExtremal {γ r ρ : ℝ} (hγ : γ < 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    shiftedMajorantSeries γ (shiftedExtremal γ r) ρ = r + (1 - r ^ 2) * ρ / (1 - r * ρ) := by
  have hr_abs : |r| ≤ 1 := by rwa [abs_of_nonneg hr₀]
  have ha : ∀ z ∈ shiftedDisk γ, _ := fun z hz ↦ hasSum_shiftedExtremal hγ hr_abs hz
  obtain ⟨hf_diff, _⟩ := eq_taylorCoeff_of_hasSum_shiftedDisk hγ ha
  rw [shiftedMajorantSeries_eq_majorantSeries_comp hγ hf_diff]
  have hcomp : shiftedExtremal γ r ∘ unitToShifted γ = diskAutomorphismReal r := by
    ext w
    rw [Function.comp_apply, shiftedExtremal_def, shiftedToUnit_unitToShifted hγ.ne]
  rw [hcomp]
  exact majorantSeries_diskAutomorphismReal hr₀ hr₁ hρ₀ hρ₁

/-- Sharpness of $1 / 3$ on the shifted disk $\Omega_\gamma$: for $\gamma < 1$ and every
$\rho \in (1 / 3, 1)$, there exists $f \in \mathcal{B}(\Omega_\gamma)$ such that
`1 < shiftedMajorantSeries γ f ρ`. -/
theorem exists_one_lt_shiftedMajorantSeries {γ : ℝ} (hγ : γ < 1) {ρ : ℝ} (hρ₁ : 1 / 3 < ρ)
    (hρ₂ : ρ < 1) :
    ∃ f ∈ boundedAnalyticOn (shiftedDisk γ), 1 < shiftedMajorantSeries γ f ρ := by
  have hρ_pos : 0 < ρ := by linarith
  set r : ℝ := (1 + ρ) / (4 * ρ)
  have hr₀ : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr₁ : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr₀]
  refine ⟨shiftedExtremal γ r, shiftedExtremal_mem_boundedAnalyticOn hγ hr_abs, ?_⟩
  rw [shiftedMajorantSeries_shiftedExtremal hγ hr₀ hr₁.le hρ_pos.le hρ₂,
    ← majorantSeries_diskAutomorphismReal hr₀ hr₁.le hρ_pos.le hρ₂,
    one_lt_majorantSeries_diskAutomorphismReal_iff hr₀ hr₁ hρ_pos.le hρ₂,
    div_lt_iff₀ (by linarith)]
  have h2rρ : 2 * r * ρ = (1 + ρ) / 2 := by
    simp only [r]; field_simp [hρ_pos.ne']; ring
  linarith

/-- For every $\gamma < 1$ (in particular all $\gamma \in [0, 1)$), the shifted-disk Bohr radius
$R_{\Omega_\gamma}$ equals $1 / 3$. -/
theorem shiftedBohrRadius_eq_one_third {γ : ℝ} (hγ : γ < 1) : shiftedBohrRadius γ = 1 / 3 := by
  rw [shiftedBohrRadius_def]
  refine csSup_Ioo_eq (by norm_num) (by norm_num)
    (fun f hf ↦ shiftedMajorantSeries_le_one hγ hf (by norm_num) le_rfl)
    (fun ρ hρ₁ hρ₂ h ↦ ?_)
  obtain ⟨f, hf, hgt⟩ := exists_one_lt_shiftedMajorantSeries hγ hρ₁ hρ₂
  linarith [h f hf]

@[simp]
theorem shiftedBohrRadius_zero : shiftedBohrRadius 0 = 1 / 3 :=
  shiftedBohrRadius_eq_one_third zero_lt_one

end Papers.arxiv_2411_01674
