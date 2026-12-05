module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofeng Lin, Yanqi Qiu, Kai Wang, "Number
   rigid determinantal point processes induced by generalized Cantor sets", arXiv:2407.14168,
   https://arxiv.org/abs/2407.14168. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2407_14168.CantorSet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier Decay of Generalized Cantor Set Indicators

This module formalizes Section 2 (`\label{proof-lem-Fourier}`) and **Lemma C**
(`\label{lem-Fourier}`) of Zhaofeng Lin, Yanqi Qiu, and Kai Wang, *Number rigid determinantal
point processes induced by generalized Cantor sets* (`arXiv:2407.14168`), establishing logarithmic
Fourier decay bounds for the indicator functions of a generalized Cantor set $C \subset [0, 1]$
and its open complement $I = [0, 1] \setminus C$ under a super-exponential gap-length summability
hypothesis.

## Main declarations

- `Papers.«arxiv-2407.14168».fourier_indicator_Ioo`,
  `Papers.«arxiv-2407.14168».norm_fourier_indicator_Ioo`: explicit Fourier transform and modulus
  formula $|\widehat{\chi_{(a,b)}}(\xi)| = |\sin(\pi(b-a)\xi)| / (\pi|\xi|)$ for $\xi \neq 0$.
- `Papers.«arxiv-2407.14168».norm_fourier_indicator_cantorRemovedInterval`: modulus of the Fourier
  transform of each removed middle interval indicator $\chi_{I_{n,k}}$.
- `Papers.«arxiv-2407.14168».norm_fourier_indicator_cantorComplement_le`: countable decomposition
  of $\widehat{\chi_I}(\xi)$ into removed middle intervals and the sine-series upper bound.
- `Papers.«arxiv-2407.14168».tsum_two_pow_mul_abs_sin_le`: dyadic cutoff estimate bounding
  $\sum_{n=0}^{\infty} 2^n |\sin(\pi l_n \xi)|$ by $\kappa (1 + \log^{\delta/2}(1 + |\xi|))$.
- `Papers.«arxiv-2407.14168».fourier_decay_cantorComplement`: quadratic logarithmic Fourier decay
  bound for $\widehat{\chi_I}(\xi)$.
- `Papers.«arxiv-2407.14168».norm_fourier_indicator_Icc_zero_one_le`: unit interval bound
  $|\widehat{\chi_{[0,1]}}(\xi)| \le (\pi|\xi|)^{-1}$.
- `Papers.«arxiv-2407.14168».fourier_decay_generalizedCantorSet`: simultaneous quadratic
  logarithmic Fourier decay bounds for $\widehat{\chi_C}(\xi)$ and $\widehat{\chi_I}(\xi)$.

## Source correspondence

- `main.tex` (`arXiv:2407.14168`):
  - **Lemma C** (`\label{lem-Fourier}`, lines 315–324) and Section 2.3 (lines 497–499):
    `fourier_decay_generalizedCantorSet`.
  - Section 2.1 (`\label{proof-lem-Fourier}`, lines 373–471):
    - Interval Fourier transform (lines 378–385): `fourier_indicator_Ioo`,
      `norm_fourier_indicator_Ioo`, `norm_fourier_indicator_cantorRemovedInterval`.
    - Countable decomposition of $\widehat{\chi_I}$ (lines 386–389):
      `norm_fourier_indicator_cantorComplement_le`.
    - Dyadic cutoff estimate at $a(\xi)$ (lines 390–467): `tsum_two_pow_mul_abs_sin_le`.
    - Complement decay estimate `\eqref{estimate-widehatchiI}` (lines 468–471):
      `fourier_decay_cantorComplement`.
  - Section 2.2 (lines 474–494), `\eqref{estimate-widehatchiC}`:
    `norm_fourier_indicator_Icc_zero_one_le`, `fourier_decay_generalizedCantorSet`.
-/

public section

namespace Papers.arxiv_2407_14168

open Filter MeasureTheory Set Topology
open scoped FourierTransform RealInnerProductSpace

section IntervalFourier

private lemma cantorLevelLength_pos' {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n : ℕ) :
    0 < cantorLevelLength α n := by
  rw [cantorLevelLength_def]
  exact mul_pos (by positivity) (Finset.prod_pos fun j _ ↦ sub_pos.mpr (hα j).2)

private lemma cantorGapLength_pos' {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n : ℕ) :
    0 < cantorGapLength α n := by
  rw [cantorGapLength_def]
  exact mul_pos (cantorLevelLength_pos' hα n) (hα n).1

private lemma abs_sin_pi_cantorGapLength_le {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    (n : ℕ) (ξ : ℝ) :
    |Real.sin (Real.pi * cantorGapLength α n * ξ)| ≤ Real.pi * |ξ| * cantorGapLength α n := by
  calc
    |Real.sin (Real.pi * cantorGapLength α n * ξ)|
      ≤ |Real.pi * cantorGapLength α n * ξ| := Real.abs_sin_le_abs
    _ = Real.pi * |ξ| * cantorGapLength α n := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (cantorGapLength_pos' hα n)]
      ring

private lemma hasDerivAt_cexp_linear {c : ℂ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * ↑t) / c) (Complex.exp (c * ↑x)) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (Complex.exp (c * (x : ℂ)) * c) x :=
    (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hd1
  simpa [mul_div_cancel_right₀ _ hc] using hd2.div_const c

/-- Exact Fourier transform of the indicator of an open bounded interval `(a, b)` at `ξ ≠ 0`. -/
theorem fourier_indicator_Ioo {a b : ℝ} (hab : a ≤ b) {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 ((Set.Ioo a b).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ =
      (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑b * ↑ξ) -
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑a * ↑ξ)) /
        (-2 * ↑Real.pi * Complex.I * ↑ξ) := by
  let c : ℂ := -2 * ↑Real.pi * Complex.I * ↑ξ
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hξ)
  have hfreq : ∀ x : ℝ,
      Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) •
        (Set.Ioo a b).indicator (fun _ : ℝ ↦ (1 : ℂ)) x =
      (Set.Ioo a b).indicator (fun t : ℝ ↦ Complex.exp (c * ↑t)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo a b
    · simp only [hx, Set.indicator_of_mem, smul_eq_mul, mul_one, RCLike.inner_apply,
        conj_trivial, c]
      congr 1; push_cast; ring
    · simp [hx]
  rw [Real.fourier_eq']
  simp_rw [hfreq]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * ↑t)) volume a b :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_cexp_linear hc x) hint]
  dsimp only [c]
  ring_nf

/-- Modulus of the Fourier transform of the indicator of `(a, b)` for `a ≤ b` and `ξ ≠ 0`. -/
theorem norm_fourier_indicator_Ioo {a b : ℝ} (hab : a ≤ b) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 ((Set.Ioo a b).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ =
      |Real.sin (Real.pi * (b - a) * ξ)| / (Real.pi * |ξ|) := by
  rw [fourier_indicator_Ioo hab hξ, norm_div]
  let z : ℂ := ↑Real.pi * ↑(b - a) * ↑ξ
  have hb_exp : -2 * ↑Real.pi * Complex.I * ↑b * ↑ξ = ↑(-Real.pi * (a + b) * ξ) * Complex.I +
      (-z * Complex.I) := by dsimp only [z]; push_cast; ring
  have ha_exp : -2 * ↑Real.pi * Complex.I * ↑a * ↑ξ = ↑(-Real.pi * (a + b) * ξ) * Complex.I +
      z * Complex.I := by dsimp only [z]; push_cast; ring
  have hnum_eq :
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑b * ↑ξ) -
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑a * ↑ξ) =
      Complex.exp (↑(-Real.pi * (a + b) * ξ) * Complex.I) *
        (-2 * Complex.I * ↑(Real.sin (Real.pi * (b - a) * ξ))) := by
    rw [hb_exp, ha_exp, Complex.exp_add, Complex.exp_add]
    have hsin : Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I) =
        -2 * Complex.I * Complex.sin z := by
      rw [Complex.sin]
      calc
        Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)
          = -((-1) * (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I))) := by ring
        _ = -(Complex.I ^ 2 * (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I))) := by
            rw [Complex.I_sq]
        _ = -2 * Complex.I * ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
              Complex.I / 2) := by ring
    have hz_real : Complex.sin z = ↑(Real.sin (Real.pi * (b - a) * ξ)) := by
      have : z = ↑(Real.pi * (b - a) * ξ) := by dsimp only [z]; push_cast; ring
      rw [this, Complex.ofReal_sin]
    calc
      Complex.exp (↑(-Real.pi * (a + b) * ξ) * Complex.I) * Complex.exp (-z * Complex.I) -
          Complex.exp (↑(-Real.pi * (a + b) * ξ) * Complex.I) * Complex.exp (z * Complex.I)
        = Complex.exp (↑(-Real.pi * (a + b) * ξ) * Complex.I) *
            (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) := by ring
      _ = Complex.exp (↑(-Real.pi * (a + b) * ξ) * Complex.I) *
            (-2 * Complex.I * ↑(Real.sin (Real.pi * (b - a) * ξ))) := by rw [hsin, hz_real]
  have htwo_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hnum_norm :
      ‖Complex.exp (-2 * ↑Real.pi * Complex.I * ↑b * ↑ξ) -
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑a * ↑ξ)‖ =
      2 * |Real.sin (Real.pi * (b - a) * ξ)| := by
    rw [hnum_eq, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_neg, htwo_norm, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hden_norm : ‖-2 * ↑Real.pi * Complex.I * ↑ξ‖ = 2 * (Real.pi * |ξ|) := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, htwo_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    ring
  rw [hnum_norm, hden_norm, mul_div_mul_left _ _ two_ne_zero]

/-- Modulus of the Fourier transform of the indicator of a removed middle interval `I_{n, k}`. -/
theorem norm_fourier_indicator_cantorRemovedInterval {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n k : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 ((cantorRemovedInterval α n k).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ =
      |Real.sin (Real.pi * cantorGapLength α n * ξ)| / (Real.pi * |ξ|) := by
  rw [cantorRemovedInterval_def]
  have hlen :
      (cantorBlockLeft α n k + cantorLevelLength α n * (1 + α n) / 2) -
        (cantorBlockLeft α n k + cantorLevelLength α n * (1 - α n) / 2) =
      cantorGapLength α n := by rw [cantorGapLength_def]; ring
  have hab :
      cantorBlockLeft α n k + cantorLevelLength α n * (1 - α n) / 2 ≤
        cantorBlockLeft α n k + cantorLevelLength α n * (1 + α n) / 2 := by
    linarith [cantorGapLength_pos' hα n]
  rw [norm_fourier_indicator_Ioo hab hξ, hlen]

end IntervalFourier

section ComplementDecomposition

private abbrev RemovedIdx : Type := {p : ℕ × ℕ // p.2 < 2 ^ p.1}

private def removedIdxEquivSigma : RemovedIdx ≃ (n : ℕ) × Fin (2 ^ n) where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun s := ⟨⟨s.1, s.2.1⟩, s.2.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv s := by cases s; rfl

private lemma indicator_iUnion_eq_tsum_of_pairwiseDisjoint {ι : Type*} {s : ι → Set ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j)) (f : ℝ → ℂ) (x : ℝ) :
    (⋃ i : ι, s i).indicator f x = ∑' i : ι, (s i).indicator f x := by
  by_cases hx : x ∈ ⋃ i : ι, s i
  · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx
    rw [Set.indicator_of_mem hx, tsum_eq_single i₀]
    · exact (Set.indicator_of_mem hi₀ f).symm
    · intro i hi
      exact Set.indicator_of_notMem (fun hxi ↦ Set.disjoint_left.mp (hdisj hi) hxi hi₀) f
  · rw [Set.indicator_of_notMem hx]
    have hzero : ∀ i, (s i).indicator f x = 0 := fun i ↦
      Set.indicator_of_notMem (fun hxi ↦ hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)) f
    simp_rw [hzero]
    exact (tsum_zero (α := ℂ) (β := ι)).symm

private lemma summable_two_pow_mul_cantorGapLength {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    Summable (fun n : ℕ ↦ (2 : ℝ) ^ n * cantorGapLength α n) := by
  refine summable_of_sum_range_le (c := 1)
    (fun n ↦ mul_nonneg (by positivity) (cantorGapLength_pos' hα n).le) (fun N ↦ ?_)
  have hsum_id : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 : ℝ) ^ j * cantorGapLength α j =
      1 - ∏ j ∈ Finset.range m, (1 - α j) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, cantorGapLength_eq_sub_prod]
      have hpow : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      linear_combination
        ((∏ j ∈ Finset.range m, (1 - α j)) - ∏ j ∈ Finset.range (m + 1), (1 - α j)) * hpow
  rw [hsum_id N]
  linarith [Finset.prod_nonneg (s := Finset.range N) fun j _ ↦ sub_nonneg.mpr (hα j).2.le]

private lemma summable_removedIdx_cantorGapLength {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1) :
    Summable (fun p : RemovedIdx ↦ cantorGapLength α p.1.1) := by
  have hsig : Summable (fun s : (n : ℕ) × Fin (2 ^ n) ↦ cantorGapLength α s.1) := by
    refine (summable_sigma_of_nonneg (fun s ↦ (cantorGapLength_pos' hα s.1).le)).mpr
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      summable_two_pow_mul_cantorGapLength hα
  exact removedIdxEquivSigma.summable_iff.mpr hsig

private lemma measurableSet_cantorRemovedInterval (α : ℕ → ℝ) (n k : ℕ) :
    MeasurableSet (cantorRemovedInterval α n k) := by
  rw [cantorRemovedInterval_def]; exact measurableSet_Ioo

private lemma volume_real_cantorRemovedInterval {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) (n k : ℕ) :
    volume.real (cantorRemovedInterval α n k) = cantorGapLength α n := by
  have hle :
      cantorBlockLeft α n k + cantorLevelLength α n * (1 - α n) / 2 ≤
        cantorBlockLeft α n k + cantorLevelLength α n * (1 + α n) / 2 := by
    nlinarith [cantorLevelLength_pos' hα n, (hα n).1]
  rw [cantorRemovedInterval_def, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hle),
    cantorGapLength_def]
  ring

private lemma volume_cantorRemovedInterval_lt_top (α : ℕ → ℝ) (n k : ℕ) :
    volume (cantorRemovedInterval α n k) < ⊤ := by
  rw [cantorRemovedInterval_def, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top

/-- Countable decomposition of `𝓕 χ_I` over the removed middle intervals and the sine-series
modulus upper bound for `ξ ≠ 0`. -/
theorem norm_fourier_indicator_cantorComplement_le {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ioo 0 1) {ξ : ℝ} (hξ : ξ ≠ 0) :
    Summable (fun n : ℕ ↦ (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)|) ∧
      ‖𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ≤
        (1 / (Real.pi * |ξ|)) *
          ∑' n : ℕ, (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)| := by
  have hpiξ_pos : 0 < Real.pi * |ξ| := mul_pos Real.pi_pos (abs_pos.mpr hξ)
  have hsin_sum :
      Summable (fun n : ℕ ↦ (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (abs_nonneg _))
      (fun n ↦ ?_) ((summable_two_pow_mul_cantorGapLength hα).mul_left (Real.pi * |ξ|))
    calc
      (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)|
        ≤ (2 : ℝ) ^ n * (Real.pi * |ξ| * cantorGapLength α n) :=
          mul_le_mul_of_nonneg_left (abs_sin_pi_cantorGapLength_le hα n ξ) (by positivity)
      _ = (Real.pi * |ξ|) * ((2 : ℝ) ^ n * cantorGapLength α n) := by ring
  refine ⟨hsin_sum, ?_⟩
  let J : RemovedIdx → Set ℝ := fun p ↦ cantorRemovedInterval α p.1.1 p.1.2
  have hdisj : Pairwise fun p q ↦ Disjoint (J p) (J q) := fun p q hpq ↦
    pairwiseDisjoint_cantorRemovedInterval hα p.2 q.2 (Subtype.coe_ne_coe.mpr hpq)
  have hunion : cantorComplement α = ⋃ p : RemovedIdx, J p := by
    rw [cantorComplement_eq_iUnion_removedInterval hα]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, J, Subtype.exists, Prod.exists]
  let F : RemovedIdx → ℝ → ℂ := fun p x ↦
    Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) •
      (J p).indicator (fun _ : ℝ ↦ (1 : ℂ)) x
  have hF_int : ∀ p : RemovedIdx, Integrable (F p) volume := by
    intro p
    have hchar : F p = fun x : ℝ ↦ 𝐞 (-⟪x, ξ⟫) • (J p).indicator (fun _ : ℝ ↦ (1 : ℂ)) x := by
      ext x
      simp [F, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul]
    rw [hchar, Real.fourierIntegral_convergent_iff ξ]
    exact (integrableOn_const (C := (1 : ℂ))
      (hs := (volume_cantorRemovedInterval_lt_top α p.1.1 p.1.2).ne)).integrable_indicator
      (measurableSet_cantorRemovedInterval α p.1.1 p.1.2)
  have hF_norm_int : ∀ p : RemovedIdx, ∫ x : ℝ, ‖F p x‖ = cantorGapLength α p.1.1 := by
    intro p
    have hnorm : (fun x : ℝ ↦ ‖F p x‖) = (J p).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : x ∈ J p
      · simp only [F, hx, Set.indicator_of_mem, norm_smul, Complex.norm_exp_ofReal_mul_I,
          one_mul, norm_one]
      · simp [F, hx]
    rw [hnorm, MeasureTheory.integral_indicator_const (1 : ℝ)
      (measurableSet_cantorRemovedInterval α p.1.1 p.1.2), smul_eq_mul, mul_one]
    exact volume_real_cantorRemovedInterval hα p.1.1 p.1.2
  have hF_norm_sum : Summable (fun p : RemovedIdx ↦ ∫ x : ℝ, ‖F p x‖) := by
    simp_rw [hF_norm_int]; exact summable_removedIdx_cantorGapLength hα
  have hpoint : ∀ x : ℝ,
      Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) •
        (cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ)) x =
      ∑' p : RemovedIdx, F p x := by
    intro x
    have hsum_ind : Summable (fun p : RemovedIdx ↦ (J p).indicator (fun _ : ℝ ↦ (1 : ℂ)) x) := by
      by_cases hx : x ∈ ⋃ p : RemovedIdx, J p
      · obtain ⟨p₀, hp₀⟩ := Set.mem_iUnion.mp hx
        refine summable_of_ne_finset_zero (s := {p₀}) fun p hp ↦ Set.indicator_of_notMem
          (fun hxp ↦ Set.disjoint_left.mp (hdisj (Finset.notMem_singleton.mp hp)) hxp hp₀) _
      · refine summable_of_ne_finset_zero (s := ∅) fun p _ ↦
          Set.indicator_of_notMem (fun hxp ↦ hx (Set.mem_iUnion.mpr ⟨p, hxp⟩)) _
    rw [hunion, indicator_iUnion_eq_tsum_of_pairwiseDisjoint hdisj, hsum_ind.tsum_const_smul]
  have hf_eq :
      𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ =
        ∑' p : RemovedIdx, 𝓕 ((J p).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ := by
    simp_rw [Real.fourier_eq', hpoint]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum).symm
  have hterm_norm : ∀ p : RemovedIdx,
      ‖𝓕 ((J p).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ =
        |Real.sin (Real.pi * cantorGapLength α p.1.1 * ξ)| / (Real.pi * |ξ|) := fun p ↦
    norm_fourier_indicator_cantorRemovedInterval hα p.1.1 p.1.2 hξ
  have hnorm_sum :
      Summable (fun p : RemovedIdx ↦ ‖𝓕 ((J p).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖) := by
    simp_rw [hterm_norm]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
      (summable_removedIdx_cantorGapLength hα)
    rw [div_le_iff₀ hpiξ_pos]
    linarith [abs_sin_pi_cantorGapLength_le hα p.1.1 ξ]
  have htsum_group :
      (∑' p : RemovedIdx, |Real.sin (Real.pi * cantorGapLength α p.1.1 * ξ)| / (Real.pi * |ξ|)) =
        (1 / (Real.pi * |ξ|)) *
          ∑' n : ℕ, (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)| := by
    have hbij :
        (∑' p : RemovedIdx, |Real.sin (Real.pi * cantorGapLength α p.1.1 * ξ)| / (Real.pi * |ξ|)) =
          ∑' s : (n : ℕ) × Fin (2 ^ n),
            |Real.sin (Real.pi * cantorGapLength α s.1 * ξ)| / (Real.pi * |ξ|) :=
      removedIdxEquivSigma.tsum_eq
        (fun s : (n : ℕ) × Fin (2 ^ n) ↦
          |Real.sin (Real.pi * cantorGapLength α s.1 * ξ)| / (Real.pi * |ξ|))
    have hsum_sigma :
        Summable (fun s : (n : ℕ) × Fin (2 ^ n) ↦
          |Real.sin (Real.pi * cantorGapLength α s.1 * ξ)| / (Real.pi * |ξ|)) :=
      removedIdxEquivSigma.summable_iff.mp
        (by convert hnorm_sum using 1; ext p; exact (hterm_norm p).symm)
    rw [hbij, Summable.tsum_sigma' (fun _ ↦ Summable.of_finite) hsum_sigma]
    simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← tsum_mul_left]
    exact tsum_congr fun b ↦ by push_cast; ring
  calc
    ‖𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖
      = ‖∑' p : RemovedIdx, 𝓕 ((J p).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ := by rw [hf_eq]
    _ ≤ ∑' p : RemovedIdx, ‖𝓕 ((J p).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' p : RemovedIdx,
          |Real.sin (Real.pi * cantorGapLength α p.1.1 * ξ)| / (Real.pi * |ξ|) := by
      simp_rw [hterm_norm]
    _ = (1 / (Real.pi * |ξ|)) *
          ∑' n : ℕ, (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)| := htsum_group

end ComplementDecomposition

section DyadicCutoffEstimate

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

private lemma nat_le_four_pow (m : ℕ) : m ≤ 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    rw [pow_succ']
    omega

private lemma dyadicExponent_pos (δ : ℝ) (t : ℝ) (ht : 0 < t) :
    0 < t / (4 : ℝ) ^ (t / δ) :=
  div_pos ht (Real.rpow_pos_of_pos (by norm_num) _)

private lemma dyadicExponent_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / δ) ≤ 1 := by
  have hm_pos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hm_le_div : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / δ :=
    (le_div_iff₀ hδ0).mpr (mul_le_of_le_one_right (by positivity) hδ1.le)
  have hm_le_pow : ((m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ)) := by
    have hnat : ((m + 1 : ℕ) : ℝ) ≤ ((4 : ℝ) ^ (m + 1)) := by exact_mod_cast nat_le_four_pow (m + 1)
    rw [← Real.rpow_natCast] at hnat
    exact hnat
  have hpow_le : (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ)) ≤ (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / δ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le_div
  exact (div_le_one (Real.rpow_pos_of_pos (by norm_num) _)).mpr (hm_le_pow.trans hpow_le)

private lemma dyadicExponent_antitone {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) :
    t₂ / (4 : ℝ) ^ (t₂ / δ) ≤ t₁ / (4 : ℝ) ^ (t₁ / δ) := by
  let s : ℝ := t₂ - t₁
  have hs0 : 0 ≤ s := sub_nonneg.mpr ht
  have ht₂ : t₂ = t₁ + s := by dsimp only [s]; ring
  have hlin : t₂ ≤ t₁ * (1 + s) := by nlinarith
  have hexp1 : 1 + s ≤ (4 : ℝ) ^ s := by
    have h1 : 1 + s ≤ 1 + s * Real.log 4 := by nlinarith [one_le_log_four]
    have h2 : 1 + s * Real.log 4 ≤ Real.exp (s * Real.log 4) := by
      linarith [Real.add_one_le_exp (s * Real.log 4)]
    have h3 : Real.exp (s * Real.log 4) = (4 : ℝ) ^ s := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    linarith
  have hexp2 : (4 : ℝ) ^ s ≤ (4 : ℝ) ^ (s / δ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((le_div_iff₀ hδ0).mpr (mul_le_of_le_one_right hs0 hδ1.le))
  have hpow_split : (4 : ℝ) ^ (t₂ / δ) = (4 : ℝ) ^ (t₁ / δ) * (4 : ℝ) ^ (s / δ) := by
    rw [← Real.rpow_add (by norm_num), ht₂, add_div]
  have hp1 : 0 < (4 : ℝ) ^ (t₁ / δ) := Real.rpow_pos_of_pos (by norm_num) _
  have hp2 : 0 < (4 : ℝ) ^ (t₂ / δ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_le_div_iff₀ hp2 hp1, hpow_split]
  calc
    t₂ * (4 : ℝ) ^ (t₁ / δ) ≤ (t₁ * (1 + s)) * (4 : ℝ) ^ (t₁ / δ) :=
      mul_le_mul_of_nonneg_right hlin hp1.le
    _ = t₁ * ((4 : ℝ) ^ (t₁ / δ) * (1 + s)) := by ring
    _ ≤ t₁ * ((4 : ℝ) ^ (t₁ / δ) * (4 : ℝ) ^ (s / δ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hexp1.trans hexp2) hp1.le) (by linarith)

private lemma rpow_le_rpow_of_le_one_of_le {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hq1 : q ≤ 1) : x ≤ x ^ q := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · exact Real.rpow_nonneg le_rfl q
  · conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hq1

private noncomputable def cutoffConstA : ℝ := max 2 (1 / Real.log 2)

private lemma two_le_cutoffConstA : (2 : ℝ) ≤ cutoffConstA := le_max_left _ _

private lemma inv_log_two_le_cutoffConstA : 1 / Real.log 2 ≤ cutoffConstA := le_max_right _ _

private lemma cutoffConstA_pos : 0 < cutoffConstA := by linarith [two_le_cutoffConstA]

private noncomputable def cutoffInner (δ : ℝ) (ξ : ℝ) : ℝ :=
  1 + cutoffConstA * (1 + (Real.log (1 + |ξ|)) ^ (δ / 2))

private noncomputable def cutoffLevel (δ : ℝ) (ξ : ℝ) : ℝ :=
  Real.log (cutoffInner δ ξ) / Real.log 2

private lemma one_lt_cutoffLevel (δ : ℝ) (ξ : ℝ) : 1 < cutoffLevel δ ξ := by
  have hrpow_nonneg : 0 ≤ (Real.log (1 + |ξ|)) ^ (δ / 2) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg ξ])) _
  have hB : 2 < cutoffInner δ ξ := by dsimp only [cutoffInner]; nlinarith [two_le_cutoffConstA]
  dsimp only [cutoffLevel]
  rw [one_lt_div (Real.log_pos one_lt_two)]
  exact Real.log_lt_log zero_lt_two hB

private lemma rpow_cutoffLevel_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ξ : ℝ) :
    (1 + |ξ|) ^ (cutoffLevel δ ξ / (4 : ℝ) ^ (cutoffLevel δ ξ / δ)) ≤
      (cutoffConstA + 1) * (1 + (Real.log (1 + |ξ|)) ^ (δ / 2)) := by
  let L : ℝ := Real.log (1 + |ξ|)
  let B : ℝ := cutoffInner δ ξ
  let a : ℝ := cutoffLevel δ ξ
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [abs_nonneg ξ])
  have hLrpow0 : 0 ≤ L ^ (δ / 2) := Real.rpow_nonneg hL0 _
  have hA2 : (2 : ℝ) ≤ cutoffConstA := two_le_cutoffConstA
  have hB3 : 3 ≤ B := by dsimp only [B, cutoffInner]; nlinarith
  have hB_pos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4pow : (4 : ℝ) ^ (a / δ) = B ^ ((2 : ℝ) / δ) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hB_pos]
    congr 1; dsimp only [a, cutoffLevel, B]; rw [hlog4]; field_simp [hδ0.ne', hlog2_pos.ne']
  have hB_ge : cutoffConstA * L ^ (δ / 2) ≤ B := by dsimp only [B, cutoffInner]; linarith
  have hB_rpow : cutoffConstA ^ ((2 : ℝ) / δ) * L ≤ B ^ ((2 : ℝ) / δ) := by
    have h1 : (cutoffConstA * L ^ (δ / 2)) ^ ((2 : ℝ) / δ) ≤ B ^ ((2 : ℝ) / δ) :=
      Real.rpow_le_rpow (mul_nonneg cutoffConstA_pos.le hLrpow0) hB_ge (by positivity)
    rw [Real.mul_rpow cutoffConstA_pos.le hLrpow0, ← Real.rpow_mul hL0,
      show (δ / 2) * ((2 : ℝ) / δ) = 1 by field_simp [hδ0.ne'], Real.rpow_one] at h1
    exact h1
  have hA_rpow : 1 ≤ cutoffConstA ^ ((2 : ℝ) / δ) * Real.log 2 := by
    have hexp_ge : 1 ≤ (2 : ℝ) / δ := (one_le_div hδ0).mpr (by linarith)
    have hA_pow_ge : cutoffConstA ≤ cutoffConstA ^ ((2 : ℝ) / δ) := by
      conv_lhs => rw [← Real.rpow_one cutoffConstA]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge
    have hA_log : 1 ≤ cutoffConstA * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp inv_log_two_le_cutoffConstA
    nlinarith [hlog2_pos.le]
  have hexp_arg : L * Real.log B / (B ^ ((2 : ℝ) / δ) * Real.log 2) ≤ Real.log B := by
    rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hB_pos _) hlog2_pos)]
    have hL_le : L ≤ B ^ ((2 : ℝ) / δ) * Real.log 2 := by
      calc
        L = 1 * L := (one_mul L).symm
        _ ≤ (cutoffConstA ^ ((2 : ℝ) / δ) * Real.log 2) * L :=
          mul_le_mul_of_nonneg_right hA_rpow hL0
        _ = (cutoffConstA ^ ((2 : ℝ) / δ) * L) * Real.log 2 := by ring
        _ ≤ B ^ ((2 : ℝ) / δ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hB_rpow hlog2_pos.le
    calc
      L * Real.log B ≤ (B ^ ((2 : ℝ) / δ) * Real.log 2) * Real.log B :=
        mul_le_mul_of_nonneg_right hL_le hlogB_pos.le
      _ = Real.log B * (B ^ ((2 : ℝ) / δ) * Real.log 2) := by ring
  have hmain : (1 + |ξ|) ^ (a / (4 : ℝ) ^ (a / δ)) ≤ B := by
    rw [Real.rpow_def_of_pos (by linarith [abs_nonneg ξ]), h4pow]
    have harg_eq : Real.log (1 + |ξ|) * (a / B ^ ((2 : ℝ) / δ)) =
        L * Real.log B / (B ^ ((2 : ℝ) / δ) * Real.log 2) := by
      dsimp only [L, a, cutoffLevel, B]; ring
    rw [harg_eq]
    exact (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log hB_pos)
  have hB_le : B ≤ (cutoffConstA + 1) * (1 + L ^ (δ / 2)) := by
    dsimp only [B, cutoffInner]; linarith
  exact hmain.trans hB_le

private lemma summable_two_mul_rpow_pow {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    (δ : ℝ)
    (hsum : Summable (fun n : ℕ ↦
      (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ)))) :
    Summable (fun n : ℕ ↦
      (2 * (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ))) ^ (n + 1)) := by
  let r : ℕ → ℝ := fun n ↦
    (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ))
  have hr_nonneg : ∀ n, 0 ≤ r n := fun n ↦ Real.rpow_nonneg (cantorGapLength_pos' hα n).le _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_nonneg_of_le
    (fun k ↦ pow_nonneg (mul_nonneg zero_le_two (hr_nonneg (k + N₀))) _) (fun k ↦ ?_)
    ((hsum.mul_left 2).comp_injective (add_left_injective N₀))
  have hle_one : 2 * r (k + N₀) ≤ 1 := by linarith [hN₀ (k + N₀) (Nat.le_add_left N₀ k)]
  have hpow_le : (2 * r (k + N₀)) ^ (k + N₀ + 1) ≤ (2 * r (k + N₀)) ^ (1 : ℕ) :=
    pow_le_pow_of_le_one (mul_nonneg zero_le_two (hr_nonneg (k + N₀))) hle_one
      (Nat.le_add_left 1 (k + N₀))
  rw [pow_one] at hpow_le
  exact hpow_le

/-- Key dyadic cutoff estimate bounding `∑' n, 2^n * |sin (π * l_n * ξ)|` uniformly in `ξ : ℝ`. -/
theorem tsum_two_pow_mul_abs_sin_le {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsum : Summable (fun n : ℕ ↦
      (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ)))) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ξ : ℝ,
      ∑' n : ℕ, (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)| ≤
        κ * (1 + (Real.log (1 + |ξ|)) ^ (δ / 2)) := by
  let r : ℕ → ℝ := fun n ↦
    (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ))
  have hr_sum : Summable (fun n : ℕ ↦ (2 * r n) ^ (n + 1)) :=
    summable_two_mul_rpow_pow hα δ hsum
  let κ : ℝ := cutoffConstA + (Real.pi * (cutoffConstA + 1) / 2) * ∑' n : ℕ, (2 * r n) ^ (n + 1)
  have hκ_pos : 0 < κ := by
    have htsum_nonneg : 0 ≤ ∑' n : ℕ, (2 * r n) ^ (n + 1) :=
      tsum_nonneg fun n ↦ pow_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg (cantorGapLength_pos' hα n).le _)) _
    have hpi_pos := Real.pi_pos; have hA_pos := cutoffConstA_pos
    dsimp only [κ]; positivity
  refine ⟨κ, hκ_pos, fun ξ ↦ ?_⟩
  let a : ℝ := cutoffLevel δ ξ
  have ha_gt_one : 1 < a := one_lt_cutoffLevel δ ξ
  have ha_pos : 0 < a := by linarith
  let N : ℕ := Nat.floor a
  let M : ℝ := 1 + (Real.log (1 + |ξ|)) ^ (δ / 2)
  have hM_pos : 0 < M := by
    have : 0 ≤ (Real.log (1 + |ξ|)) ^ (δ / 2) :=
      Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg ξ])) _
    dsimp only [M]; linarith
  have htail_bound : ∀ n : ℕ, N ≤ n →
      (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)| ≤
        (Real.pi * (cutoffConstA + 1) / 2 * M) * (2 * r n) ^ (n + 1) := by
    intro n hn
    let q : ℝ := ((n + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ)
    have hq0 : 0 < q := dyadicExponent_pos δ _ (by positivity)
    have hq1 : q ≤ 1 := dyadicExponent_le_one hδ0 hδ1 n
    have hl_nonneg : 0 ≤ cantorGapLength α n := (cantorGapLength_pos' hα n).le
    have h1ξ_nonneg : 0 ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
    have hsin_lin : |Real.sin (Real.pi * cantorGapLength α n * ξ)| ≤
        Real.pi * cantorGapLength α n * (1 + |ξ|) := by
      have h1 := abs_sin_pi_cantorGapLength_le hα n ξ
      nlinarith [Real.pi_pos, cantorGapLength_pos' hα n]
    have hpi_rpow : Real.pi ^ q ≤ Real.pi := by
      conv_rhs => rw [← Real.rpow_one Real.pi]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) hq1
    have hl_rpow : (cantorGapLength α n) ^ q = (r n) ^ (n + 1) := by
      dsimp only [r, q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hl_nonneg]; congr 1; ring
    have ha_lt_n1 : a < ((n + 1 : ℕ) : ℝ) := by
      have hfloor : a < (N : ℝ) + 1 := Nat.lt_floor_add_one a
      have hn_cast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    have hξ_rpow : (1 + |ξ|) ^ q ≤ (cutoffConstA + 1) * M :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg ξ])
        (dyadicExponent_antitone hδ0 hδ1 ha_gt_one.le ha_lt_n1.le)).trans
        (rpow_cutoffLevel_bound hδ0 hδ1 ξ)
    have hcombined : |Real.sin (Real.pi * cantorGapLength α n * ξ)| ≤
        Real.pi * (r n) ^ (n + 1) * ((cutoffConstA + 1) * M) := by
      calc
        |Real.sin (Real.pi * cantorGapLength α n * ξ)|
          ≤ |Real.sin (Real.pi * cantorGapLength α n * ξ)| ^ q :=
            rpow_le_rpow_of_le_one_of_le (abs_nonneg _) (Real.abs_sin_le_one _) hq1
        _ ≤ (Real.pi * cantorGapLength α n * (1 + |ξ|)) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) hsin_lin hq0.le
        _ = Real.pi ^ q * (cantorGapLength α n) ^ q * (1 + |ξ|) ^ q := by
            rw [Real.mul_rpow (mul_nonneg Real.pi_pos.le hl_nonneg) h1ξ_nonneg,
              Real.mul_rpow Real.pi_pos.le hl_nonneg]
        _ ≤ Real.pi * (r n) ^ (n + 1) * ((cutoffConstA + 1) * M) := by
            rw [hl_rpow]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right hpi_rpow (pow_nonneg (Real.rpow_nonneg hl_nonneg _) _))
              hξ_rpow (Real.rpow_nonneg h1ξ_nonneg _)
              (mul_nonneg Real.pi_pos.le (pow_nonneg (Real.rpow_nonneg hl_nonneg _) _))
    calc
      (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)|
        ≤ (2 : ℝ) ^ n * (Real.pi * (r n) ^ (n + 1) * ((cutoffConstA + 1) * M)) :=
          mul_le_mul_of_nonneg_left hcombined (by positivity)
      _ = (Real.pi * (cutoffConstA + 1) / 2 * M) * (2 * r n) ^ (n + 1) := by
          rw [mul_pow, pow_succ']; ring
  have hterm_sum :
      Summable (fun n : ℕ ↦ (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)|) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (abs_nonneg _))
      (fun k ↦ htail_bound (k + N) (Nat.le_add_left N k))
      ((hr_sum.mul_left (Real.pi * (cutoffConstA + 1) / 2 * M)).comp_injective
        (add_left_injective N))
  have hhead_le :
      ∑ n ∈ Finset.range N, (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)| ≤
        cutoffConstA * M := by
    have hsum_pow : ∑ n ∈ Finset.range N, (2 : ℝ) ^ n = (2 : ℝ) ^ N - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) N; linarith
    have h2N_le : (2 : ℝ) ^ N ≤ cutoffInner δ ξ := by
      have h1 : (2 : ℝ) ^ (N : ℝ) ≤ (2 : ℝ) ^ a :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le ha_pos.le)
      have h2 : (2 : ℝ) ^ a = cutoffInner δ ξ := by
        have hB_pos : 0 < cutoffInner δ ξ := by
          dsimp only [cutoffInner]; nlinarith [cutoffConstA_pos]
        rw [Real.rpow_def_of_pos zero_lt_two]
        dsimp only [a, cutoffLevel]
        rw [mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hB_pos]
      simpa [Real.rpow_natCast] using h1.trans_eq h2
    calc
      ∑ n ∈ Finset.range N, (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)|
        ≤ ∑ n ∈ Finset.range N, (2 : ℝ) ^ n := Finset.sum_le_sum fun n _ ↦ by
          simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg zero_le_two n)
      _ = (2 : ℝ) ^ N - 1 := hsum_pow
      _ ≤ cutoffInner δ ξ - 1 := by linarith
      _ = cutoffConstA * M := by dsimp only [cutoffInner, M]; ring
  have htail_le :
      ∑' k : ℕ, (2 : ℝ) ^ (k + N) * |Real.sin (Real.pi * cantorGapLength α (k + N) * ξ)| ≤
        (Real.pi * (cutoffConstA + 1) / 2 * M) * ∑' n : ℕ, (2 * r n) ^ (n + 1) := by
    have h1 :
        ∑' k : ℕ, (2 : ℝ) ^ (k + N) * |Real.sin (Real.pi * cantorGapLength α (k + N) * ξ)| ≤
          ∑' k : ℕ, (Real.pi * (cutoffConstA + 1) / 2 * M) * (2 * r (k + N)) ^ (k + N + 1) :=
      Summable.tsum_le_tsum (fun k ↦ htail_bound (k + N) (Nat.le_add_left N k))
        ((summable_nat_add_iff N).mpr hterm_sum)
        ((summable_nat_add_iff N).mpr (hr_sum.mul_left (Real.pi * (cutoffConstA + 1) / 2 * M)))
    have h2 :
        ∑' k : ℕ, (2 * r (k + N)) ^ (k + N + 1) ≤ ∑' n : ℕ, (2 * r n) ^ (n + 1) :=
      Summable.tsum_le_tsum_of_inj (fun k ↦ k + N) (add_left_injective N)
        (fun _ _ ↦ pow_nonneg (mul_nonneg zero_le_two
          (Real.rpow_nonneg (cantorGapLength_pos' hα _).le _)) _)
        (fun _ ↦ le_rfl) ((summable_nat_add_iff N).mpr hr_sum) hr_sum
    have hpref_nonneg : 0 ≤ Real.pi * (cutoffConstA + 1) / 2 * M := by
      have hpi_pos := Real.pi_pos; have hA_pos := cutoffConstA_pos; positivity
    calc
      ∑' k : ℕ, (2 : ℝ) ^ (k + N) * |Real.sin (Real.pi * cantorGapLength α (k + N) * ξ)|
        ≤ (Real.pi * (cutoffConstA + 1) / 2 * M) *
            ∑' k : ℕ, (2 * r (k + N)) ^ (k + N + 1) := by simpa [tsum_mul_left] using h1
      _ ≤ (Real.pi * (cutoffConstA + 1) / 2 * M) * ∑' n : ℕ, (2 * r n) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left h2 hpref_nonneg
  rw [← Summable.sum_add_tsum_nat_add N hterm_sum]
  calc
    (∑ n ∈ Finset.range N, (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)|) +
        ∑' k : ℕ, (2 : ℝ) ^ (k + N) * |Real.sin (Real.pi * cantorGapLength α (k + N) * ξ)|
      ≤ cutoffConstA * M +
          (Real.pi * (cutoffConstA + 1) / 2 * M) * ∑' n : ℕ, (2 * r n) ^ (n + 1) :=
        add_le_add hhead_le htail_le
    _ = κ * (1 + (Real.log (1 + |ξ|)) ^ (δ / 2)) := by dsimp only [κ, M]; ring

end DyadicCutoffEstimate

section MainFourierEstimates

/-- Quadratic logarithmic Fourier decay estimate for the open complement `I = [0, 1] \ C`. -/
theorem fourier_decay_cantorComplement {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsum : Summable (fun n : ℕ ↦
      (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ)))) :
    ∃ lamI : ℝ, 0 < lamI ∧ ∀ ξ : ℝ, ξ ≠ 0 →
      ‖𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤
        lamI * ((1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2) := by
  obtain ⟨κ, hκ_pos, hκ⟩ := tsum_two_pow_mul_abs_sin_le hα hδ0 hδ1 hsum
  refine ⟨2 * κ ^ 2 / Real.pi ^ 2, by positivity, fun ξ hξ ↦ ?_⟩
  have hpiξ_pos : 0 < Real.pi * |ξ| := mul_pos Real.pi_pos (abs_pos.mpr hξ)
  let L : ℝ := Real.log (1 + |ξ|)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [abs_nonneg ξ])
  let u : ℝ := L ^ (δ / 2)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hL0 _
  have hbound1 :
      ‖𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ≤
        κ * (1 + u) / (Real.pi * |ξ|) := by
    calc
      ‖𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖
        ≤ (1 / (Real.pi * |ξ|)) *
            ∑' n : ℕ, (2 : ℝ) ^ n * |Real.sin (Real.pi * cantorGapLength α n * ξ)| :=
          (norm_fourier_indicator_cantorComplement_le hα hξ).2
      _ ≤ (1 / (Real.pi * |ξ|)) * (κ * (1 + u)) :=
          mul_le_mul_of_nonneg_left (hκ ξ) (by positivity)
      _ = κ * (1 + u) / (Real.pi * |ξ|) := by ring
  have hu_sq : u ^ 2 = L ^ δ := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; congr 1; ring
  have h1u_sq : (1 + u) ^ 2 ≤ 2 * (1 + L ^ δ) := by nlinarith [sq_nonneg (u - 1), hu_sq]
  calc
    ‖𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2
      ≤ (κ * (1 + u) / (Real.pi * |ξ|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound1 2
    _ = (κ ^ 2 / (Real.pi ^ 2 * |ξ| ^ 2)) * (1 + u) ^ 2 := by ring
    _ ≤ (κ ^ 2 / (Real.pi ^ 2 * |ξ| ^ 2)) * (2 * (1 + L ^ δ)) :=
        mul_le_mul_of_nonneg_left h1u_sq (by positivity)
    _ = (2 * κ ^ 2 / Real.pi ^ 2) * ((1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2) := by
        dsimp only [L]; ring

/-- Modulus bound `|𝓕 χ_{[0, 1]}(ξ)| ≤ (π |ξ|)⁻¹` for `ξ ≠ 0`. -/
theorem norm_fourier_indicator_Icc_zero_one_le {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ≤
      1 / (Real.pi * |ξ|) := by
  have hae :
      (Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[volume]
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) := by
    filter_upwards [MeasureTheory.Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)] with x hx
    by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hmem, show x ∈ Set.Ioo (0 : ℝ) 1 from hx.mpr hmem]
    · simp [hmem, show x ∉ Set.Ioo (0 : ℝ) 1 from fun h ↦ hmem (hx.mp h)]
  rw [Real.fourier_congr_ae hae ξ, norm_fourier_indicator_Ioo zero_le_one hξ]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
    (mul_pos Real.pi_pos (abs_pos.mpr hξ)).le

/-- **Lemma C** (`\label{lem-Fourier}`): simultaneous quadratic logarithmic Fourier decay bounds
for the indicators of the generalized Cantor set `C` and its open complement `I = [0, 1] \ C`. -/
theorem fourier_decay_generalizedCantorSet {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsum : Summable (fun n : ℕ ↦
      (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ)))) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : ℝ, ξ ≠ 0 →
      ‖𝓕 ((generalizedCantorSet α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤
        lam * ((1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2) ∧
      ‖𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤
        lam * ((1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2) := by
  obtain ⟨lamI, hlamI_pos, hlamI⟩ := fourier_decay_cantorComplement hα hδ0 hδ1 hsum
  refine ⟨2 / Real.pi ^ 2 + 2 * lamI, by positivity, fun ξ hξ ↦ ?_⟩
  have hC_eq : generalizedCantorSet α = Set.Icc (0 : ℝ) 1 \ cantorComplement α := by
    rw [cantorComplement_def, Set.sdiff_sdiff_cancel_left (generalizedCantorSet_subset_Icc α)]
  have hI_sub : cantorComplement α ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [cantorComplement_def]; exact Set.sdiff_subset
  have hind_eq :
      (generalizedCantorSet α).indicator (fun _ : ℝ ↦ (1 : ℂ)) =
        (Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) -
          (cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ)) := by
    ext x
    by_cases hx1 : x ∈ Set.Icc (0 : ℝ) 1 <;> by_cases hx2 : x ∈ cantorComplement α
    · simp [hC_eq, hx1, hx2]
    · simp [hC_eq, hx1, hx2]
    · exact absurd (hI_sub hx2) hx1
    · simp [hC_eq, hx1, hx2]
  have hint_Icc :
      Integrable (fun x : ℝ ↦
        𝐞 (-⟪x, ξ⟫) • (Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) x) volume := by
    rw [Real.fourierIntegral_convergent_iff ξ]
    have hfin : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Icc (a := (0 : ℝ)) (b := 1)]
      exact ENNReal.ofReal_ne_top
    exact (integrableOn_const (C := (1 : ℂ)) (hs := hfin)).integrable_indicator
      measurableSet_Icc
  have hint_comp :
      Integrable (fun x : ℝ ↦
        𝐞 (-⟪x, ξ⟫) • (cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ)) x) volume := by
    rw [Real.fourierIntegral_convergent_iff ξ]
    have hfin : volume (cantorComplement α) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hI_sub)
        (by rw [Real.volume_Icc (a := (0 : ℝ)) (b := 1)]; exact ENNReal.ofReal_lt_top)).ne
    exact (integrableOn_const (C := (1 : ℂ)) (hs := hfin)).integrable_indicator
      (measurableSet_cantorComplement α)
  have hfourier_sub :
      𝓕 ((generalizedCantorSet α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ =
        𝓕 ((Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ -
          𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ := by
    rw [hind_eq, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    simp_rw [Pi.sub_apply, smul_sub]
    exact integral_sub hint_Icc hint_comp
  have hnorm_sq :
      ‖𝓕 ((generalizedCantorSet α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤
        2 * ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2 +
          2 * ‖𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hfourier_sub ▸ norm_sub_le _ _) 2
    nlinarith [sq_nonneg
      (‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ -
        ‖𝓕 ((cantorComplement α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖)]
  have hlog_pow_nonneg : 0 ≤ (Real.log (1 + |ξ|)) ^ δ :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg ξ])) _
  have hIcc_sq :
      ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤
        (1 / Real.pi ^ 2) * ((1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2) := by
    calc
      ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2
        ≤ (1 / (Real.pi * |ξ|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_indicator_Icc_zero_one_le hξ) 2
      _ = (1 / Real.pi ^ 2) * (1 / |ξ| ^ 2) := by ring
      _ ≤ (1 / Real.pi ^ 2) * ((1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith) (sq_nonneg |ξ|)) (by positivity)
  have hcomp_bound := hlamI ξ hξ
  have hfac_nonneg : 0 ≤ (1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2 := by positivity
  have hpi_nonneg : 0 ≤ 2 / Real.pi ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · calc
      ‖𝓕 ((generalizedCantorSet α).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2
        ≤ 2 * ((1 / Real.pi ^ 2) * ((1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2)) +
            2 * (lamI * ((1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2)) := by linarith
      _ = (2 / Real.pi ^ 2 + 2 * lamI) * ((1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2) := by ring
  · exact hcomp_bound.trans (mul_le_mul_of_nonneg_right (by linarith) hfac_nonneg)

end MainFourierEstimates

end Papers.arxiv_2407_14168
