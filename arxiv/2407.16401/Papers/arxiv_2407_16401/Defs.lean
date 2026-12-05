module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "Some remarks on regularized Shannon sampling formulas", arXiv:2407.16401,
   https://arxiv.org/abs/2407.16401, DOI: https://doi.org/10.1007/s10543-025-01081-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import PaperLib.Analysis.SpecialFunctions.SinhWindow
public import PaperLib.Analysis.WaveletMRA.ShannonSampling
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Regularized Shannon Sampling Definitions, Error Constants, and Window Functions

Formalizes the shared Section 1 and Section 2 objects of Kircheis, Potts, and Tasche
(*Some remarks on regularized Shannon sampling formulas*, `arXiv:2407.16401`):

* The regularized Shannon sampling operator `regShannon`, its interpolation property at the
  integers, finite-sum localizations on `(0, 1)` and `[-1, 1]`, and its continuous
  vanishing-at-infinity packaging `approxErrorC0 : C₀(ℝ, ℂ)`.
* The general window-function predicate `IsWindowFunction`.
* The Gaussian window `gaussWindow`, modified Gaussian window `modGaussWindow`, $\sinh$-type
  window (`Real.sinhWindow`), and continuous Kaiser–Bessel window `cKBWindow`, together with
  `IsWindowFunction` proofs for the three main window families.
* The Section 2 error constants `errorConstE1L2`, `errorConstE1`, `errorConstE1Alias`, and
  `errorConstE2`.

## Main declarations

* `Papers.arxiv_2407_16401.IsWindowFunction`: even continuous $L^2(\mathbb{R})$ windows
  with range in $[0, 1]$, antitone on $[0, \infty)$, and $\varphi(0) = 1$.
* `Papers.arxiv_2407_16401.regShannon`,
  `Papers.arxiv_2407_16401.regShannon_intCast`,
  `Papers.arxiv_2407_16401.regShannon_eq_sum_Ioo`,
  `Papers.arxiv_2407_16401.regShannon_eq_sum_Icc_neg_one_one`.
* `Papers.arxiv_2407_16401.bandLimitedZeroAtInfty`,
  `Papers.arxiv_2407_16401.regShannonZeroAtInfty`,
  `Papers.arxiv_2407_16401.approxErrorC0`.
* `Papers.arxiv_2407_16401.gaussWindow`, `Papers.arxiv_2407_16401.modGaussWindow`,
  `Papers.arxiv_2407_16401.cKBWindow`, and `IsWindowFunction` proofs.
* `Papers.arxiv_2407_16401.errorConstE1L2`, `Papers.arxiv_2407_16401.errorConstE1`,
  `Papers.arxiv_2407_16401.errorConstE1Alias`, `Papers.arxiv_2407_16401.errorConstE2`.

## Source correspondence

* `arxiv.tex`:
  - Section 1 (`eq:regShannonformula`, `eq:interpolprop`, `eq:err_approx`,
    `Example:windows`, `eq:Gaussfunction`, `eq:varphisinh`, `eq:varphicKB`).
  - Section 2 (`eq:E1`, `eq:E2`) and Section 3 (`eq:modGaussfunction`).

## Formalization Notes

None in this definitions module.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology FourierTransform

namespace Real

/-- Normalized cardinal sine `sincPi x = sinc (π * x)`. -/
def sincPi (x : ℝ) : ℝ := Real.sinc (Real.pi * x)

/-- Definitional unfolding of `Real.sincPi`. -/
theorem sincPi_def (x : ℝ) : sincPi x = Real.sinc (Real.pi * x) := by
  unfold sincPi; rfl

/-- Evaluation of `Real.sincPi` at zero. -/
@[simp]
theorem sincPi_zero : sincPi 0 = 1 := by
  simp [sincPi]

/-- Even symmetry of `Real.sincPi`. -/
@[simp]
theorem sincPi_neg (x : ℝ) : sincPi (-x) = sincPi x := by
  simp [sincPi, mul_neg]

/-- `Real.sincPi` vanishes at nonzero integers. -/
theorem sincPi_intCast_of_ne_zero {n : ℤ} (hn : n ≠ 0) : sincPi (n : ℝ) = 0 := by
  have hne : Real.pi * (n : ℝ) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
  rw [sincPi, Real.sinc_of_ne_zero hne, mul_comm, Real.sin_int_mul_pi, zero_div]

/-- Global continuity of `Real.sincPi`. -/
theorem continuous_sincPi : Continuous sincPi :=
  Real.continuous_sinc.comp (continuous_const.mul continuous_id)

/-- Global unit bound `|sincPi x| ≤ 1`. -/
theorem abs_sincPi_le_one (x : ℝ) : |sincPi x| ≤ 1 :=
  Real.abs_sinc_le_one (Real.pi * x)

/-- Decay bound `|sincPi x| ≤ (π * |x|)⁻¹` for `x ≠ 0`. -/
theorem abs_sincPi_le_inv_pi_mul_abs {x : ℝ} (hx : x ≠ 0) :
    |sincPi x| ≤ (Real.pi * |x|)⁻¹ := by
  have hne : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  rw [sincPi, Real.sinc_of_ne_zero hne, abs_div, abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)

end Real

namespace Papers.arxiv_2407_16401

/-! ### Auxiliary real/Bessel helpers -/

/-- Rewrites `(2 * π) ^ (-1 / 2)` as `(√(2 * π))⁻¹`. -/
theorem two_pi_rpow_neg_half_eq_inv_sqrt :
    (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow]

/-- `Real.besselI 0` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_besselI_zero : StrictMonoOn (Real.besselI 0) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (by simpa using (Real.continuous_besselI_natCast 0).continuousOn) fun x hx ↦ ?_
  have hxpos : 0 < x := by simpa [interior_Ici] using hx
  have hderiv : HasDerivAt (Real.besselI 0) (Real.besselI 1 x) x := by
    have h0 := Real.hasDerivAt_besselI_int 0 x
    have hneg : Real.besselI ((-1 : ℤ) : ℝ) x = Real.besselI ((1 : ℤ) : ℝ) x := by
      simpa using Real.besselI_neg_int 1 x
    simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_sub, zero_add] at h0 hneg ⊢
    rw [hneg, add_self_div_two] at h0
    exact h0
  rw [hderiv.deriv]
  exact Real.besselI_pos (by norm_num) hxpos

/-- `Real.besselI 0` is strictly greater than `1` for `0 < β`. -/
theorem one_lt_besselI_zero {β : ℝ} (hβ : 0 < β) : 1 < Real.besselI 0 β := by
  have h0 : Real.besselI 0 0 = 1 := by simp [Real.besselI_zero]
  rw [← h0]
  exact strictMonoOn_besselI_zero (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hβ.le) hβ

/-! ### Window functions -/

/-- An admissible spatial window function `φ : ℝ → ℝ`: even, continuous, square-integrable,
taking values in `[0, 1]`, antitone on `[0, ∞)`, with `φ 0 = 1`. -/
class IsWindowFunction (φ : ℝ → ℝ) : Prop where
  /-- Nonnegativity `0 ≤ φ t`. -/
  nonneg : ∀ t : ℝ, 0 ≤ φ t
  /-- Unit peak bound `φ t ≤ 1`. -/
  le_one : ∀ t : ℝ, φ t ≤ 1
  /-- Even symmetry `φ (-t) = φ t`. -/
  even : Function.Even φ
  /-- Square-integrability `φ ∈ L²(ℝ)`. -/
  memLp_two : MemLp φ 2 volume
  /-- Global continuity on `ℝ`. -/
  continuous : Continuous φ
  /-- Monotone decrease on `[0, ∞)`. -/
  antitoneOn_nonneg : AntitoneOn φ (Set.Ici (0 : ℝ))
  /-- Peak normalization `φ 0 = 1`. -/
  map_zero : φ 0 = 1

namespace IsWindowFunction

variable {φ : ℝ → ℝ}

/-- Membership of `φ t` in `[0, 1]`. -/
theorem mem_Icc (hφ : IsWindowFunction φ) (t : ℝ) : φ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hφ.nonneg t, hφ.le_one t⟩

/-- Pointwise modulus bound `|φ t| ≤ 1`. -/
theorem abs_le_one (hφ : IsWindowFunction φ) (t : ℝ) : |φ t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hφ.nonneg t], hφ.le_one t⟩

/-- Evenness evaluation `φ (-t) = φ t`. -/
theorem neg (hφ : IsWindowFunction φ) (t : ℝ) : φ (-t) = φ t :=
  hφ.even t

/-- Monotone comparison using absolute values: `|x| ≤ |y| → φ y ≤ φ x`. -/
theorem le_of_abs_le (hφ : IsWindowFunction φ) {x y : ℝ} (hxy : |x| ≤ |y|) : φ y ≤ φ x := by
  have hx : φ |x| = φ x := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_nonpos hx0, hφ.neg x]
  have hy : φ |y| = φ y := by
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0]
    · rw [abs_of_nonpos hy0, hφ.neg y]
  rw [← hx, ← hy]
  exact hφ.antitoneOn_nonneg (abs_nonneg x) (abs_nonneg y) hxy

/-- Square-integrability of `t ↦ (φ t : ℂ)`. -/
theorem memLp_two_ofReal (hφ : IsWindowFunction φ) :
    MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume :=
  hφ.memLp_two.ofReal

/-- Integrability of `t ↦ φ t ^ 2` on `ℝ`. -/
theorem integrable_sq (hφ : IsWindowFunction φ) : Integrable (fun t : ℝ ↦ φ t ^ 2) volume :=
  hφ.memLp_two.integrable_sq

end IsWindowFunction

/-! ### Regularized Shannon sampling operator and `C₀(ℝ, ℂ)` error carrier -/

/-- The `φ`-regularized Shannon sampling formula `R_{φ, m} f` with truncation parameter `m`:
`(R_{φ, m} f)(t) = ∑_{k ∈ ℤ} f(k) sinc(π(t - k)) φ(t - k) 1_{[-m, m]}(t - k)`. -/
def regShannon (φ : ℝ → ℝ) (m : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℤ,
    f k *
      (((Real.sincPi (t - k) * φ (t - k) *
        Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) : ℂ)

/-- Unfolding lemma for `regShannon`. -/
theorem regShannon_def (φ : ℝ → ℝ) (m : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    regShannon φ m f t =
      ∑' k : ℤ,
        f k *
          (((Real.sincPi (t - k) * φ (t - k) *
            Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) : ℂ) := by
  unfold regShannon; rfl

/-- Evaluation formula for `regShannon`. -/
theorem regShannon_apply (φ : ℝ → ℝ) (m : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    regShannon φ m f t =
      ∑' k : ℤ,
        f k *
          (((Real.sincPi (t - k) * φ (t - k) *
            Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) : ℂ) := by
  unfold regShannon; rfl

private lemma regShannon_term_eq_zero_of_not_mem (φ : ℝ → ℝ) (m : ℕ) (f : ℝ → ℂ) {t : ℝ} {k : ℤ}
    (hk : k ∉ Finset.Icc ⌈t - (m : ℝ)⌉ ⌊t + (m : ℝ)⌋) :
    f k *
        (((Real.sincPi (t - k) * φ (t - k) *
          Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) : ℂ) =
      0 := by
  have hnot : (t - (k : ℝ)) ∉ Set.Icc (-(m : ℝ)) (m : ℝ) := by
    intro hmem
    apply hk
    rw [Finset.mem_Icc]
    refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩ <;> linarith [hmem.1, hmem.2]
  simp [Set.indicator_of_notMem hnot]

/-- Finite-sum representation of `regShannon φ m f t` over `Finset.Icc ⌈t - m⌉ ⌊t + m⌋`. -/
theorem regShannon_eq_sum (φ : ℝ → ℝ) (m : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    regShannon φ m f t =
      ∑ k ∈ Finset.Icc ⌈t - (m : ℝ)⌉ ⌊t + (m : ℝ)⌋,
        f k *
          (((Real.sincPi (t - k) * φ (t - k) *
            Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) : ℂ) := by
  rw [regShannon_def, tsum_eq_sum (fun k hk ↦ regShannon_term_eq_zero_of_not_mem φ m f hk)]

/-- Explicit localized sum for `t ∈ (0, 1)`:
`(R_{φ, m} f)(t) = ∑_{k=1-m}^m f(k) sinc(t-k) φ(t-k)`. -/
theorem regShannon_eq_sum_Ioo (φ : ℝ → ℝ) (m : ℕ) (f : ℝ → ℂ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    regShannon φ m f t =
      ∑ k ∈ Finset.Icc (1 - (m : ℤ)) (m : ℤ),
        f k * (((Real.sincPi (t - k) * φ (t - k)) : ℝ) : ℂ) := by
  rw [regShannon_def, tsum_eq_sum (s := Finset.Icc (1 - (m : ℤ)) (m : ℤ))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hlo : -(m : ℝ) ≤ t - (k : ℝ) := by
      have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.2
      linarith [ht.1]
    have hhi : t - (k : ℝ) ≤ (m : ℝ) := by
      have hk_ge : 1 - (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith [ht.2]
    have hmem : (t - (k : ℝ)) ∈ Set.Icc (-(m : ℝ)) (m : ℝ) := ⟨hlo, hhi⟩
    rw [Set.indicator_of_mem hmem, mul_one]
  · intro k hk
    have hnot : (t - (k : ℝ)) ∉ Set.Icc (-(m : ℝ)) (m : ℝ) := by
      intro hmem
      apply hk
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · have hgt : (-(m : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith [ht.1, hmem.2]
        have hlt : -(m : ℤ) < k := by exact_mod_cast hgt
        omega
      · have hgt : (k : ℝ) < ((m : ℤ) + 1 : ℝ) := by push_cast; linarith [ht.2, hmem.1]
        have hlt : k < (m : ℤ) + 1 := by exact_mod_cast hgt
        omega
    simp [Set.indicator_of_notMem hnot]

/-- Explicit localized sum for `t ∈ [-1, 1]`, used in numerical error comparisons. -/
theorem regShannon_eq_sum_Icc_neg_one_one (φ : ℝ → ℝ) (m : ℕ) (f : ℝ → ℂ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    regShannon φ m f t =
      ∑ k ∈ Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1),
        f k *
          (((Real.sincPi (t - k) * φ (t - k) *
            Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) : ℂ) := by
  rw [regShannon_def, tsum_eq_sum (s := Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1))]
  intro k hk
  have hnot : (t - (k : ℝ)) ∉ Set.Icc (-(m : ℝ)) (m : ℝ) := by
    intro hmem
    apply hk
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have hk_ge : ((-(m : ℤ) - 1 : ℤ) : ℝ) ≤ (k : ℝ) := by
        push_cast; linarith [ht.1, hmem.2]
      exact_mod_cast hk_ge
    · have hk_le : (k : ℝ) ≤ (((m : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; linarith [ht.2, hmem.1]
      exact_mod_cast hk_le
  simp [Set.indicator_of_notMem hnot]

/-- Interpolation property: if `φ 0 = 1`, then `(R_{φ, m} f)(n) = f(n)` for every `n ∈ ℤ`. -/
@[simp, grind =]
theorem regShannon_intCast (φ : ℝ → ℝ) (hφ0 : φ 0 = 1) (m : ℕ) (f : ℝ → ℂ) (n : ℤ) :
    regShannon φ m f n = f n := by
  rw [regShannon_def, tsum_eq_single n]
  · simp [Real.sincPi_zero, hφ0]
  · intro k hk
    have hdiff : ((n : ℤ) - k : ℤ) ≠ 0 := sub_ne_zero.mpr hk.symm
    have hs : Real.sincPi ((n : ℝ) - k) = 0 := by
      rw [show (n : ℝ) - k = (((n - k : ℤ) : ℝ)) by push_cast; ring]
      exact Real.sincPi_intCast_of_ne_zero hdiff
    simp [hs]

private lemma continuous_regShannon_kernel {φ : ℝ → ℝ} (hφ : Continuous φ) {m : ℕ}
    (hm : 1 ≤ m) :
    Continuous fun u : ℝ ↦
      Real.sincPi u * φ u *
        Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) u := by
  have hfn :
      (fun u : ℝ ↦
        Real.sincPi u * φ u *
          Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) u) =
      fun u : ℝ ↦ if |u| ≤ (m : ℝ) then Real.sincPi u * φ u else 0 := by
    ext u
    by_cases hu : |u| ≤ (m : ℝ)
    · have hmem : u ∈ Set.Icc (-(m : ℝ)) (m : ℝ) := abs_le.mp hu
      simp [Set.indicator_of_mem hmem, hu]
    · have hnot : u ∉ Set.Icc (-(m : ℝ)) (m : ℝ) := fun hmem ↦ hu (abs_le.mpr hmem)
      simp [Set.indicator_of_notMem hnot, hu]
  rw [hfn]
  refine Continuous.if_le (Real.continuous_sincPi.mul hφ) continuous_const continuous_abs
    continuous_const fun u hu ↦ ?_
  rcases abs_eq (by positivity : (0 : ℝ) ≤ (m : ℝ)) |>.mp hu with rfl | hneg
  · have hpos : (((m : ℤ) : ℝ)) = (m : ℝ) := by push_cast; rfl
    rw [← hpos, Real.sincPi_intCast_of_ne_zero (by omega), zero_mul]
  · have hneg' : u = ((-(m : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    rw [hneg', Real.sincPi_intCast_of_ne_zero (by omega), zero_mul]

/-- Continuity of `regShannon φ m f` on `ℝ` whenever `φ` is continuous and `1 ≤ m`. -/
@[fun_prop]
theorem continuous_regShannon {φ : ℝ → ℝ} (hφ : Continuous φ) {m : ℕ} (hm : 1 ≤ m)
    (f : ℝ → ℂ) : Continuous (regShannon φ m f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let s : Finset ℤ := Finset.Icc ⌈t₀ - 1 - (m : ℝ)⌉ ⌊t₀ + 1 + (m : ℝ)⌋
  have hev :
      regShannon φ m f =ᶠ[𝓝 t₀]
        fun t : ℝ ↦ ∑ k ∈ s,
          f k *
            (((Real.sincPi (t - k) * φ (t - k) *
              Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with t ht
    rw [regShannon_def, tsum_eq_sum (s := s)]
    intro k hk
    have hnot : (t - (k : ℝ)) ∉ Set.Icc (-(m : ℝ)) (m : ℝ) := by
      intro hmem
      apply hk
      rw [Finset.mem_Icc]
      refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩ <;> linarith [ht.1, ht.2, hmem.1, hmem.2]
    simp [Set.indicator_of_notMem hnot]
  have hsum_cont :
      Continuous fun t : ℝ ↦
        ∑ k ∈ s,
          f k *
            (((Real.sincPi (t - k) * φ (t - k) *
              Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) : ℂ) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_regShannon_kernel hφ hm).comp (continuous_id.sub continuous_const)))).add ih
  exact (by convert ContinuousAt.congr hsum_cont.continuousAt (Filter.EventuallyEq.symm hev))

/-- Every continuous `δ`-band-limited function `f : ℝ → ℂ` vanishes at infinity. -/
theorem tendsto_cocompact_of_isBandLimited {δ : ℝ} {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) :
    Tendsto f (cocompact ℝ) (𝓝 0) := by
  let fHat := (Lp.bochnerPlancherelEquiv ℝ ℂ (hf_bl.memLp_two.toLp f) : ℝ → ℂ)
  let g : ℝ → ℂ := (Set.Icc (-δ) δ).indicator fHat
  have hfact : Fact (volume (Set.Icc (-δ) δ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hg_on : IntegrableOn fHat (Set.Icc (-δ) δ) volume :=
    ((Lp.memLp (Lp.bochnerPlancherelEquiv ℝ ℂ (hf_bl.memLp_two.toLp f))).restrict
      (Set.Icc (-δ) δ)).integrable one_le_two
  have hg_int : Integrable g volume := hg_on.integrable_indicator measurableSet_Icc
  have hfourier : Tendsto (𝓕 g) (cocompact ℝ) (𝓝 0) := Real.zero_at_infty_fourier g
  have hcomp : Tendsto (fun t : ℝ ↦ (-(2 * Real.pi)⁻¹ : ℝ) * t) (cocompact ℝ) (cocompact ℝ) := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro S hS
    obtain ⟨K, hKc, hKS⟩ := Filter.mem_cocompact.mp hS
    refine Filter.mem_cocompact.mpr
      ⟨(fun t : ℝ ↦ (-(2 * Real.pi)⁻¹ : ℝ) * t) ⁻¹' K, ?_, fun t ht ↦ hKS ht⟩
    have himg : (fun t : ℝ ↦ (-(2 * Real.pi)⁻¹ : ℝ) * t) ⁻¹' K =
        (fun y : ℝ ↦ (-(2 * Real.pi) : ℝ) * y) '' K := by
      ext t
      constructor
      · intro ht
        refine ⟨-(2 * Real.pi)⁻¹ * t, ht, ?_⟩
        dsimp only
        field_simp [Real.pi_ne_zero]
      · rintro ⟨y, hy, rfl⟩
        simp only [Set.mem_preimage]
        have hy_eq : -(2 * Real.pi)⁻¹ * (-(2 * Real.pi) * y) = y := by
          field_simp [Real.pi_ne_zero]
        rwa [hy_eq]
    rw [himg]
    exact hKc.image (continuous_const.mul continuous_id)
  have hlim : Tendsto (fun t : ℝ ↦ ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
      𝓕 g (-(2 * Real.pi)⁻¹ * t)) (cocompact ℝ) (𝓝 0) := by
    have hsmul := (tendsto_const_nhds (x := ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ))).smul
      (hfourier.comp hcomp)
    rwa [smul_zero] at hsmul
  refine hlim.congr fun t ↦ ?_
  have heq_f : f t = bandLimitedContRep δ (hf_bl.memLp_two.toLp f) t :=
    hf_bl.eq_bandLimitedContRep_of_continuous hf_cont t
  have h1 : bandLimitedContRep δ (hf_bl.memLp_two.toLp f) t = bochnerFourierInv g t := by
    rw [bandLimitedContRep_apply, bochnerFourierInv_def, Module.finrank_self ℝ, Nat.cast_one,
      ← integral_indicator measurableSet_Icc]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Set.Icc (-δ) δ
    · simp only [g, Set.indicator_of_mem hξ, RCLike.inner_apply, conj_trivial, smul_eq_mul,
        mul_comm, fHat]
    · simp [g, Set.indicator_of_notMem hξ]
  have h2 : bochnerFourierInv g t =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • 𝓕 g (-(2 * Real.pi)⁻¹ * t) := by
    rw [bochnerFourierInv_eq_bochnerFourier_neg, bochnerFourier_eq_smul_fourier,
      Module.finrank_self ℝ, Nat.cast_one]
    simp [mul_neg]
  rw [heq_f, h1, h2]

private lemma tendsto_regShannon_cocompact {φ : ℝ → ℝ} (hφ : Continuous φ) (m : ℕ)
    {δ : ℝ} {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) :
    Tendsto (regShannon φ m f) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (-(m : ℝ)) (m : ℝ), |φ u| ≤ M := by
    obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, by simp⟩ : (Set.Icc (-(m : ℝ)) (m : ℝ)).Nonempty) hφ.abs.continuousOn
    exact ⟨max 0 |φ u₀|, le_max_left _ _, fun u hu ↦ (hu₀ hu).trans (le_max_right _ _)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / ((2 * (m : ℝ) + 2) * (M + 1))
  have hη : 0 < η := by positivity
  have hf_lim : ∀ᶠ x in cocompact ℝ, dist (f x) 0 < η :=
    Metric.tendsto_nhds.mp (tendsto_cocompact_of_isBandLimited hf_cont hf_bl) η hη
  obtain ⟨K, hKc, hK⟩ := Filter.mem_cocompact.mp hf_lim
  obtain ⟨R, hKR⟩ := hKc.isBounded.subset_closedBall (0 : ℝ)
  have hRf : ∀ x : ℝ, R < |x| → ‖f x‖ < η := fun x hx ↦ by
    have hxK : x ∈ Kᶜ := fun hmem ↦ by
      have hxb := hKR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxb
      linarith
    simpa [dist_zero_right] using hK hxK
  refine Filter.mem_cocompact.mpr
    ⟨Metric.closedBall (0 : ℝ) (R + (m : ℝ)), isCompact_closedBall 0 _, fun t ht ↦ ?_⟩
  have ht_abs : R + (m : ℝ) < |t| := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
    exact lt_of_not_ge ht
  change dist (regShannon φ m f t) 0 < ε
  rw [dist_zero_right, regShannon_eq_sum]
  let s := Finset.Icc ⌈t - (m : ℝ)⌉ ⌊t + (m : ℝ)⌋
  have hs_card : (s.card : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    have hcard : s.card = (⌊t + (m : ℝ)⌋ + 1 - ⌈t - (m : ℝ)⌉).toNat := by
      simp [s]
    rw [hcard]
    by_cases hle : (0 : ℤ) ≤ ⌊t + (m : ℝ)⌋ + 1 - ⌈t - (m : ℝ)⌉
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hle]
      push_cast
      linarith [Int.floor_le (t + (m : ℝ)), Int.le_ceil (t - (m : ℝ))]
    · rw [Int.toNat_of_nonpos (not_le.mp hle).le, Nat.cast_zero]
      positivity
  have hterm : ∀ k ∈ s,
      ‖f k *
        (((Real.sincPi (t - k) * φ (t - k) *
          Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) : ℂ)‖ ≤
        η * M := fun k hk ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hmem : (t - (k : ℝ)) ∈ Set.Icc (-(m : ℝ)) (m : ℝ)
    · rw [Set.indicator_of_mem hmem, mul_one, abs_mul]
      have hk_abs : R < |(k : ℝ)| := by
        have htk : |t - (k : ℝ)| ≤ (m : ℝ) := abs_le.mpr hmem
        linarith [abs_sub_abs_le_abs_sub t (k : ℝ)]
      have hfk : ‖f k‖ ≤ η := (hRf k hk_abs).le
      have hprod : |Real.sincPi (t - k)| * |φ (t - k)| ≤ 1 * M :=
        mul_le_mul (Real.abs_sincPi_le_one _) (hM _ hmem) (abs_nonneg _) zero_le_one
      rw [one_mul] at hprod
      exact mul_le_mul hfk hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hη.le
    · rw [Set.indicator_of_notMem hmem, mul_zero, abs_zero, mul_zero]
      positivity
  calc ‖∑ k ∈ s,
        f k *
          (((Real.sincPi (t - k) * φ (t - k) *
            Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) : ℂ)‖
      ≤ ∑ k ∈ s,
          ‖f k *
            (((Real.sincPi (t - k) * φ (t - k) *
              Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ))
                (t - k)) : ℝ) : ℂ)‖ := norm_sum_le s _
    _ ≤ ∑ _k ∈ s, (η * M) := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * (η * M) := by simp
    _ ≤ (2 * (m : ℝ) + 1) * (η * M) := by gcongr
    _ < (2 * (m : ℝ) + 2) * (η * (M + 1)) := by
        have hpos1 : 0 ≤ η * M := mul_nonneg hη.le hM0
        have hlt1 : η * M < η * (M + 1) := mul_lt_mul_of_pos_left (by linarith) hη
        have hpos2 : 0 < (2 * (m : ℝ) + 2) := by positivity
        nlinarith
    _ = ε := by
        dsimp [η]
        field_simp [(by positivity : (2 * (m : ℝ) + 2) ≠ 0), (by positivity : M + 1 ≠ 0)]

/-- Packages a continuous `δ`-band-limited function `f` as a `ZeroAtInftyContinuousMap ℝ ℂ`. -/
def bandLimitedZeroAtInfty (δ : ℝ) (f : ℝ → ℂ) (hf_cont : Continuous f)
    (hf_bl : IsBandLimited δ f) : ZeroAtInftyContinuousMap ℝ ℂ where
  toFun := f
  continuous_toFun := hf_cont
  zero_at_infty' := tendsto_cocompact_of_isBandLimited hf_cont hf_bl

@[simp, grind =]
theorem bandLimitedZeroAtInfty_apply (δ : ℝ) (f : ℝ → ℂ) (hf_cont : Continuous f)
    (hf_bl : IsBandLimited δ f) (t : ℝ) :
    bandLimitedZeroAtInfty δ f hf_cont hf_bl t = f t := by
  rfl

/-- Packages the regularized Shannon sampling formula `regShannon φ m f` as an element of
`C₀(ℝ, ℂ)` whenever `φ` is continuous, `1 ≤ m`, and `f` is continuous and `δ`-band-limited. -/
def regShannonZeroAtInfty (φ : ℝ → ℝ) (hφ_cont : Continuous φ) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) :
    ZeroAtInftyContinuousMap ℝ ℂ where
  toFun := regShannon φ m f
  continuous_toFun := continuous_regShannon hφ_cont hm f
  zero_at_infty' := tendsto_regShannon_cocompact hφ_cont m hf_cont hf_bl

@[simp, grind =]
theorem regShannonZeroAtInfty_apply (φ : ℝ → ℝ) (hφ_cont : Continuous φ) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) (t : ℝ) :
    regShannonZeroAtInfty φ hφ_cont hm f hf_cont hf_bl t = regShannon φ m f t := by
  rfl

/-- The uniform approximation error function `f - R_{φ, m} f` in `C₀(ℝ, ℂ)`. -/
def approxErrorC0 (φ : ℝ → ℝ) (hφ_cont : Continuous φ) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) :
    ZeroAtInftyContinuousMap ℝ ℂ :=
  bandLimitedZeroAtInfty δ f hf_cont hf_bl -
    regShannonZeroAtInfty φ hφ_cont hm f hf_cont hf_bl

@[simp, grind =]
theorem approxErrorC0_apply (φ : ℝ → ℝ) (hφ_cont : Continuous φ) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) (t : ℝ) :
    approxErrorC0 φ hφ_cont hm f hf_cont hf_bl t = f t - regShannon φ m f t := by
  rfl

/-- Pointwise bound implies `C₀(ℝ, ℂ)` norm bound on `approxErrorC0`. -/
theorem norm_approxErrorC0_le {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f)
    {C : ℝ} (hC : 0 ≤ C) (hpt : ∀ t : ℝ, ‖f t - regShannon φ m f t‖ ≤ C) :
    ‖approxErrorC0 φ hφ_cont hm f hf_cont hf_bl‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hC]
  intro t
  simpa using hpt t

/-- The `C₀(ℝ, ℂ)` norm of `approxErrorC0` bounds every pointwise residual
`‖f t - R_{φ, m} f t‖`. -/
theorem norm_sub_regShannon_le_norm_approxErrorC0 {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bl : IsBandLimited δ f) (t : ℝ) :
    ‖f t - regShannon φ m f t‖ ≤ ‖approxErrorC0 φ hφ_cont hm f hf_cont hf_bl‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  simpa using BoundedContinuousFunction.norm_coe_le_norm
    (approxErrorC0 φ hφ_cont hm f hf_cont hf_bl).toBCF t

/-! ### Section 2 error constants -/

/-- The general $L^2$-Fourier regularization error constant `E_1` defined directly on `φ ∈ L²(ℝ)`
without assuming `φ ∈ L¹(ℝ)`. -/
def errorConstE1L2 (φ : ℝ → ℝ)
    (hφ : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume) (δ : ℝ) : ℝ :=
  sSup ((fun ω : ℝ ↦
    ‖(1 : ℂ) - (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ τ in (ω - Real.pi)..(ω + Real.pi),
        (Lp.bochnerPlancherelEquiv ℝ ℂ (hφ.toLp fun t : ℝ ↦ (φ t : ℂ)) : ℝ → ℂ) τ‖) ''
    Set.Icc (-δ) δ)

/-- Unfolding lemma for `errorConstE1L2`. -/
theorem errorConstE1L2_def (φ : ℝ → ℝ)
    (hφ : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume) (δ : ℝ) :
    errorConstE1L2 φ hφ δ =
      sSup ((fun ω : ℝ ↦
        ‖(1 : ℂ) - (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ τ in (ω - Real.pi)..(ω + Real.pi),
            (Lp.bochnerPlancherelEquiv ℝ ℂ (hφ.toLp fun t : ℝ ↦ (φ t : ℂ)) : ℝ → ℂ) τ‖) ''
        Set.Icc (-δ) δ) := by
  unfold errorConstE1L2; rfl

/-- The pointwise Bochner–Fourier regularization error constant `E_1`. -/
def errorConstE1 (φ : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun ω : ℝ ↦
    ‖(1 : ℂ) - (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ τ in (ω - Real.pi)..(ω + Real.pi),
        bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ‖) ''
    Set.Icc (-δ) δ)

/-- Unfolding lemma for `errorConstE1`. -/
theorem errorConstE1_def (φ : ℝ → ℝ) (δ : ℝ) :
    errorConstE1 φ δ =
      sSup ((fun ω : ℝ ↦
        ‖(1 : ℂ) - (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ τ in (ω - Real.pi)..(ω + Real.pi),
            bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ‖) ''
        Set.Icc (-δ) δ) := by
  unfold errorConstE1; rfl

/-- Agreement between `errorConstE1L2` and `errorConstE1` whenever `φ ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem errorConstE1L2_eq_errorConstE1 {φ : ℝ → ℝ}
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_two : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume) (δ : ℝ) :
    errorConstE1L2 φ hφ_two δ = errorConstE1 φ δ := by
  rw [errorConstE1L2_def, errorConstE1_def]
  congr 1
  refine Set.image_congr fun ω _ ↦ ?_
  have hae := hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ_two
  have hint :
      (∫ τ in (ω - Real.pi)..(ω + Real.pi),
        (Lp.bochnerPlancherelEquiv ℝ ℂ (hφ_two.toLp fun t : ℝ ↦ (φ t : ℂ)) : ℝ → ℂ) τ) =
      (∫ τ in (ω - Real.pi)..(ω + Real.pi), bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ) :=
    intervalIntegral.integral_congr_ae (hae.mono fun _ h _ ↦ h)
  rw [hint]

/-- Aliasing frequency coefficient at shift `2π n`:
`(2π)^{-1/2} ∫_{ω + 2π n - π}^{ω + 2π n + π} \hat{φ}(τ) dτ`. -/
def aliasingCoeff (φ : ℝ → ℝ) (ω : ℝ) (n : ℤ) : ℂ :=
  (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
    ∫ τ in (ω + 2 * Real.pi * (n : ℝ) - Real.pi)..(ω + 2 * Real.pi * (n : ℝ) + Real.pi),
      bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ

/-- Unfolding lemma for `aliasingCoeff`. -/
theorem aliasingCoeff_def (φ : ℝ → ℝ) (ω : ℝ) (n : ℤ) :
    aliasingCoeff φ ω n =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ τ in (ω + 2 * Real.pi * (n : ℝ) - Real.pi)..(ω + 2 * Real.pi * (n : ℝ) + Real.pi),
          bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ := by
  unfold aliasingCoeff; rfl

/-- Aliasing regularization error constant
`E_{1, \mathrm{alias}} = max_{|ω| ≤ δ} ∑_{n ≠ 0} |c_n(ω)|`. -/
def errorConstE1Alias (φ : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun ω : ℝ ↦ ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖) '' Set.Icc (-δ) δ)

/-- Unfolding lemma for `errorConstE1Alias`. -/
theorem errorConstE1Alias_def (φ : ℝ → ℝ) (δ : ℝ) :
    errorConstE1Alias φ δ =
      sSup ((fun ω : ℝ ↦ ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖) '' Set.Icc (-δ) δ) := by
  unfold errorConstE1Alias; rfl

/-- The truncation error constant `E_2(m) = (√2 / (π m)) √(φ(m)^2 + ∫_m^∞ φ(t)^2 dt)`. -/
def errorConstE2 (φ : ℝ → ℝ) (m : ℕ) : ℝ :=
  Real.sqrt 2 / (Real.pi * (m : ℝ)) * Real.sqrt (φ m ^ 2 + ∫ t in Set.Ioi (m : ℝ), φ t ^ 2)

/-- Unfolding lemma for `errorConstE2`. -/
theorem errorConstE2_def (φ : ℝ → ℝ) (m : ℕ) :
    errorConstE2 φ m =
      Real.sqrt 2 / (Real.pi * (m : ℝ)) *
        Real.sqrt (φ m ^ 2 + ∫ t in Set.Ioi (m : ℝ), φ t ^ 2) := by
  unfold errorConstE2; rfl

/-- Nonnegativity of `errorConstE2`. -/
theorem errorConstE2_nonneg (φ : ℝ → ℝ) (m : ℕ) : 0 ≤ errorConstE2 φ m := by
  rw [errorConstE2_def]
  positivity

/-- Vanishing of `errorConstE2` whenever `φ t = 0` for all `t ≥ m`. -/
theorem errorConstE2_eq_zero_of_support {φ : ℝ → ℝ} {m : ℕ}
    (hsupp : ∀ t : ℝ, (m : ℝ) ≤ t → φ t = 0) :
    errorConstE2 φ m = 0 := by
  rw [errorConstE2_def, hsupp m le_rfl]
  have hint : ∫ t in Set.Ioi (m : ℝ), φ t ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [hsupp t (Set.mem_Ioi.mp ht).le, zero_pow two_ne_zero]
  simp [hint]

/-! ### Window function families: Gaussian, modified Gaussian, sinh-type, and cKB -/

/-- The Gaussian window function `φ_Gauss(t) = exp (-t^2 / (2 σ^2))`. -/
def gaussWindow (σ t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / (2 * σ ^ 2))

/-- Unfolding lemma for `gaussWindow`. -/
theorem gaussWindow_def (σ t : ℝ) :
    gaussWindow σ t = Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussWindow; rfl

/-- Evaluation formula for `gaussWindow`. -/
@[simp, grind =]
theorem gaussWindow_apply (σ t : ℝ) :
    gaussWindow σ t = Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussWindow; rfl

/-- Global continuity of `gaussWindow σ`. -/
@[fun_prop]
theorem continuous_gaussWindow (σ : ℝ) : Continuous (gaussWindow σ) := by
  unfold gaussWindow; fun_prop

/-- The Gaussian window `gaussWindow σ` is an admissible `IsWindowFunction` for every `σ > 0`. -/
theorem isWindowFunction_gaussWindow {σ : ℝ} (hσ : 0 < σ) :
    IsWindowFunction (gaussWindow σ) where
  nonneg t := (Real.exp_pos _).le
  le_one t := by
    rw [gaussWindow_apply, Real.exp_le_one_iff, neg_div, Left.neg_nonpos_iff]
    positivity
  even := fun t ↦ by simp [gaussWindow_apply]
  memLp_two := by
    have hint : Integrable (fun t : ℝ ↦ ‖gaussWindow σ t‖ ^ 2) volume := by
      have heq : (fun t : ℝ ↦ ‖gaussWindow σ t‖ ^ 2) =
          fun t : ℝ ↦ Real.exp (-(1 / σ ^ 2) * t ^ 2) := by
        ext t
        rw [gaussWindow_apply, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 1; ring
      rw [heq]
      exact integrable_exp_neg_mul_sq (by positivity)
    exact (memLp_two_iff_integrable_sq_norm
      (continuous_gaussWindow σ).aestronglyMeasurable).mpr hint
  continuous := continuous_gaussWindow σ
  antitoneOn_nonneg := fun x hx y hy hxy ↦ by
    rw [gaussWindow_apply, gaussWindow_apply, Real.exp_le_exp]
    have hx0 : 0 ≤ x := hx
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  map_zero := by simp [gaussWindow_apply]

/-- The modified Gaussian window function `φ_modGauss(t) = exp (-t^2 / (2 σ^2)) cos(λ t)`. -/
def modGaussWindow (σ lam t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / (2 * σ ^ 2)) * Real.cos (lam * t)

/-- Unfolding lemma for `modGaussWindow`. -/
theorem modGaussWindow_def (σ lam t : ℝ) :
    modGaussWindow σ lam t = Real.exp (-t ^ 2 / (2 * σ ^ 2)) * Real.cos (lam * t) := by
  unfold modGaussWindow; rfl

/-- Evaluation formula for `modGaussWindow`. -/
theorem modGaussWindow_apply (σ lam t : ℝ) :
    modGaussWindow σ lam t = Real.exp (-t ^ 2 / (2 * σ ^ 2)) * Real.cos (lam * t) := by
  unfold modGaussWindow; rfl

/-- Global continuity of `modGaussWindow σ lam`. -/
@[fun_prop]
theorem continuous_modGaussWindow (σ lam : ℝ) : Continuous (modGaussWindow σ lam) := by
  unfold modGaussWindow; fun_prop

/-- Evenness of `modGaussWindow σ lam`. -/
theorem even_modGaussWindow (σ lam : ℝ) : Function.Even (modGaussWindow σ lam) := fun t ↦ by
  simp [modGaussWindow_apply]

/-- Peak value `modGaussWindow σ lam 0 = 1`. -/
@[simp, grind =]
theorem modGaussWindow_zero (σ lam : ℝ) : modGaussWindow σ lam 0 = 1 := by
  simp [modGaussWindow_apply]

/-- Pointwise dominance `|modGaussWindow σ lam t| ≤ gaussWindow σ t`. -/
theorem abs_modGaussWindow_le_gaussWindow (σ lam t : ℝ) :
    |modGaussWindow σ lam t| ≤ gaussWindow σ t := by
  rw [modGaussWindow_apply, gaussWindow_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- Monotone decrease of `Real.sinhWindow β m` on `[0, ∞)` for `0 ≤ β` and `0 < m`. -/
theorem antitoneOn_nonneg_sinhWindow {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 < m) :
    AntitoneOn (Real.sinhWindow β m) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  by_cases hym : m < y
  · rw [Real.sinhWindow_eq_zero_of_lt (by rwa [abs_of_nonneg hy0])]
    exact Real.sinhWindow_nonneg hβ hm.le x
  · have hy_le : y ≤ m := not_lt.mp hym
    have hx_le : x ≤ m := hxy.trans hy_le
    rw [Real.sinhWindow_of_le (by rw [abs_of_nonneg hy0]; exact hy_le),
      Real.sinhWindow_of_le (by rw [abs_of_nonneg hx0]; exact hx_le)]
    refine div_le_div_of_nonneg_right
      (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hβ))
      (Real.sinh_nonneg_iff.mpr hβ)
    have hsq : (x / m) ^ 2 ≤ (y / m) ^ 2 := by
      have hdiv : x / m ≤ y / m := div_le_div_of_nonneg_right hxy hm.le
      have h0 : 0 ≤ x / m := div_nonneg hx0 hm.le
      nlinarith
    linarith

/-- The `sinh`-type window `Real.sinhWindow β m` satisfies `IsWindowFunction` for
`β > 0` and `m ≥ 1`. -/
theorem isWindowFunction_sinhWindow {β : ℝ} (hβ : 0 < β) {m : ℕ} (_hm : 1 ≤ m) :
    IsWindowFunction (Real.sinhWindow β (m : ℝ)) where
  nonneg t := Real.sinhWindow_nonneg hβ.le (by positivity) t
  le_one t := Real.sinhWindow_le_one hβ (by positivity) t
  even := Real.even_sinhWindow β (m : ℝ)
  memLp_two := Real.memLp_two_sinhWindow β (by positivity)
  continuous := Real.continuous_sinhWindow β (by positivity)
  antitoneOn_nonneg := antitoneOn_nonneg_sinhWindow hβ.le (by positivity)
  map_zero := Real.sinhWindow_zero hβ (by positivity)

/-- The continuous Kaiser–Bessel window function:
`(I_0(β √(1 - (t/m)^2)) - 1) / (I_0(β) - 1)` for `|t| ≤ m` and `0` otherwise. -/
def cKBWindow (β m t : ℝ) : ℝ :=
  if |t| ≤ m then (Real.besselI 0 (β * Real.sqrt (1 - (t / m) ^ 2)) - 1) /
    (Real.besselI 0 β - 1) else 0

/-- Unfolding lemma for `cKBWindow`. -/
theorem cKBWindow_def (β m t : ℝ) :
    cKBWindow β m t =
      if |t| ≤ m then (Real.besselI 0 (β * Real.sqrt (1 - (t / m) ^ 2)) - 1) /
        (Real.besselI 0 β - 1) else 0 := by
  unfold cKBWindow; rfl

/-- Evaluation formula for `cKBWindow`. -/
theorem cKBWindow_apply (β m t : ℝ) :
    cKBWindow β m t =
      if |t| ≤ m then (Real.besselI 0 (β * Real.sqrt (1 - (t / m) ^ 2)) - 1) /
        (Real.besselI 0 β - 1) else 0 := by
  unfold cKBWindow; rfl

/-- Evaluation of `cKBWindow` on `|t| ≤ m`. -/
theorem cKBWindow_of_le {β m t : ℝ} (ht : |t| ≤ m) :
    cKBWindow β m t =
      (Real.besselI 0 (β * Real.sqrt (1 - (t / m) ^ 2)) - 1) / (Real.besselI 0 β - 1) := by
  rw [cKBWindow_def, ite_eq_left ht]

/-- Vanishing of `cKBWindow` outside `[-m, m]`. -/
theorem cKBWindow_eq_zero_of_lt {β m t : ℝ} (ht : m < |t|) : cKBWindow β m t = 0 := by
  rw [cKBWindow_def, ite_eq_right (not_le_of_gt ht)]

/-- Vanishing of `cKBWindow` on the boundary `|t| = m` (`m ≠ 0`). -/
theorem cKBWindow_eq_zero_of_abs_eq {β m t : ℝ} (hm : m ≠ 0) (ht : |t| = m) :
    cKBWindow β m t = 0 := by
  have hsq : (t / m) ^ 2 = 1 := by
    rw [div_pow, ← sq_abs, ht, div_self (pow_ne_zero 2 hm)]
  rw [cKBWindow_of_le ht.le, hsq, sub_self, Real.sqrt_zero, mul_zero,
    show Real.besselI 0 0 = 1 by simp [Real.besselI_zero], sub_self, zero_div]

/-- Peak value `cKBWindow β m 0 = 1` for `0 < β` and `0 < m`. -/
@[simp, grind =]
theorem cKBWindow_zero {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) : cKBWindow β m 0 = 1 := by
  have h0 : |(0 : ℝ)| ≤ m := by rw [abs_zero]; exact hm.le
  have hden : Real.besselI 0 β - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_besselI_zero hβ).ne'
  rw [cKBWindow_of_le h0, zero_div, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, mul_one,
    div_self hden]

/-- Even symmetry `cKBWindow β m (-t) = cKBWindow β m t`. -/
@[simp]
theorem cKBWindow_neg (β m t : ℝ) : cKBWindow β m (-t) = cKBWindow β m t := by
  simp only [cKBWindow_def, abs_neg, neg_div, neg_sq]

/-- Evenness predicate for `cKBWindow`. -/
theorem even_cKBWindow (β m : ℝ) : Function.Even (cKBWindow β m) :=
  fun t ↦ cKBWindow_neg β m t

/-- Nonnegativity `0 ≤ cKBWindow β m t` for `0 < β` and `0 ≤ m`. -/
theorem cKBWindow_nonneg {β m : ℝ} (hβ : 0 < β) (_hm : 0 ≤ m) (t : ℝ) :
    0 ≤ cKBWindow β m t := by
  by_cases ht : |t| ≤ m
  · rw [cKBWindow_of_le ht]
    have hden : 0 < Real.besselI 0 β - 1 := sub_pos.mpr (one_lt_besselI_zero hβ)
    have hnum : 0 ≤ Real.besselI 0 (β * Real.sqrt (1 - (t / m) ^ 2)) - 1 :=
      sub_nonneg.mpr (Real.one_le_besselI_zero_left _)
    exact div_nonneg hnum hden.le
  · rw [cKBWindow_eq_zero_of_lt (not_le.mp ht)]

/-- Global upper bound `cKBWindow β m t ≤ 1` for `0 < β` and `0 < m`. -/
theorem cKBWindow_le_one {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (t : ℝ) :
    cKBWindow β m t ≤ 1 := by
  by_cases ht : |t| ≤ m
  · rw [cKBWindow_of_le ht, div_le_one (sub_pos.mpr (one_lt_besselI_zero hβ))]
    refine sub_le_sub_right ?_ 1
    have hdiv : |t / m| ≤ 1 := by rw [abs_div, abs_of_pos hm]; exact (div_le_one hm).mpr ht
    have hrad : 1 - (t / m) ^ 2 ≤ 1 := by linarith [sq_nonneg (t / m)]
    have harg : β * Real.sqrt (1 - (t / m) ^ 2) ≤ β := by
      have hsq1 : Real.sqrt (1 - (t / m) ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt hrad).trans_eq Real.sqrt_one
      nlinarith
    exact strictMonoOn_besselI_zero.monotoneOn
      (Set.mem_Ici.mpr (mul_nonneg hβ.le (Real.sqrt_nonneg _)))
      (Set.mem_Ici.mpr hβ.le) harg
  · rw [cKBWindow_eq_zero_of_lt (not_le.mp ht)]; exact zero_le_one

/-- Continuity of `cKBWindow β m` on `ℝ` for `0 < m`. -/
@[fun_prop]
theorem continuous_cKBWindow (β : ℝ) {m : ℝ} (hm : 0 < m) : Continuous (cKBWindow β m) := by
  rw [funext (cKBWindow_def β m)]
  have hcb0 : Continuous (Real.besselI 0) := by
    simpa using Real.continuous_besselI_natCast 0
  refine Continuous.if_le (((hcb0.comp (by fun_prop)).sub continuous_const).div_const _)
    continuous_const continuous_abs continuous_const fun t ht ↦ ?_
  have hsq : (t / m) ^ 2 = 1 := by
    rw [div_pow, ← sq_abs, ht, div_self (pow_ne_zero 2 hm.ne')]
  rw [hsq, sub_self, Real.sqrt_zero, mul_zero,
    show Real.besselI 0 0 = 1 by simp [Real.besselI_zero], sub_self, zero_div]

/-- Compact support of `cKBWindow β m` for `0 ≤ m`. -/
theorem hasCompactSupport_cKBWindow (β : ℝ) {m : ℝ} (_hm : 0 ≤ m) :
    HasCompactSupport (cKBWindow β m) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -m) (b := m)) fun t ht ↦ ?_
  have hnot : ¬ |t| ≤ m := fun hle ↦ ht (abs_le.mp hle)
  exact cKBWindow_eq_zero_of_lt (not_le.mp hnot)

/-- Integrability of `cKBWindow β m` for `0 < m`. -/
theorem integrable_cKBWindow (β : ℝ) {m : ℝ} (hm : 0 < m) : Integrable (cKBWindow β m) volume :=
  (continuous_cKBWindow β hm).integrable_of_hasCompactSupport (hasCompactSupport_cKBWindow β hm.le)

/-- Square-integrability of `cKBWindow β m` for `0 < m`. -/
theorem memLp_two_cKBWindow (β : ℝ) {m : ℕ} (hm : 0 < (m : ℝ)) :
    MemLp (cKBWindow β (m : ℝ)) 2 volume :=
  (continuous_cKBWindow β hm).memLp_of_hasCompactSupport (hasCompactSupport_cKBWindow β hm.le)

/-- Square-integrability of `cKBWindow β m` for real `0 < m`. -/
theorem memLp_two_cKBWindow_real (β : ℝ) {m : ℝ} (hm : 0 < m) : MemLp (cKBWindow β m) 2 volume :=
  (continuous_cKBWindow β hm).memLp_of_hasCompactSupport (hasCompactSupport_cKBWindow β hm.le)

/-- Monotone decrease of `cKBWindow β m` on `[0, ∞)` for `0 < β` and `0 < m`. -/
theorem antitoneOn_nonneg_cKBWindow {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    AntitoneOn (cKBWindow β m) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  by_cases hym : m < y
  · rw [cKBWindow_eq_zero_of_lt (by rwa [abs_of_nonneg hy0])]
    exact cKBWindow_nonneg hβ hm.le x
  · have hy_le : y ≤ m := not_lt.mp hym
    have hx_le : x ≤ m := hxy.trans hy_le
    rw [cKBWindow_of_le (by rw [abs_of_nonneg hy0]; exact hy_le),
      cKBWindow_of_le (by rw [abs_of_nonneg hx0]; exact hx_le)]
    refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ 1)
      (sub_pos.mpr (one_lt_besselI_zero hβ)).le
    have hsq : (x / m) ^ 2 ≤ (y / m) ^ 2 := by
      have hdiv : x / m ≤ y / m := div_le_div_of_nonneg_right hxy hm.le
      have h0 : 0 ≤ x / m := div_nonneg hx0 hm.le
      nlinarith
    have harg : β * Real.sqrt (1 - (y / m) ^ 2) ≤ β * Real.sqrt (1 - (x / m) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hβ.le
    exact strictMonoOn_besselI_zero.monotoneOn
      (Set.mem_Ici.mpr (mul_nonneg hβ.le (Real.sqrt_nonneg _)))
      (Set.mem_Ici.mpr (mul_nonneg hβ.le (Real.sqrt_nonneg _))) harg

/-- The `cKBWindow β m` satisfies `IsWindowFunction` for every `β > 0` and `m ≥ 1`. -/
theorem isWindowFunction_cKBWindow {β : ℝ} (hβ : 0 < β) {m : ℕ} (_hm : 1 ≤ m) :
    IsWindowFunction (cKBWindow β (m : ℝ)) where
  nonneg t := cKBWindow_nonneg hβ (by positivity) t
  le_one t := cKBWindow_le_one hβ (by positivity) t
  even := even_cKBWindow β (m : ℝ)
  memLp_two := memLp_two_cKBWindow_real β (by positivity)
  continuous := continuous_cKBWindow β (by positivity)
  antitoneOn_nonneg := antitoneOn_nonneg_cKBWindow hβ (by positivity)
  map_zero := cKBWindow_zero hβ (by positivity)

end Papers.arxiv_2407_16401
