module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikun Cui, Dmitry E. Pelinovsky,
   "Stability of standing periodic waves in the massive Thirring model", arXiv:2409.02755 (v1),
   https://arxiv.org/abs/2409.02755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02755.ConstantAmplitudeSpectra
public import Papers.arxiv_2409_02755.Defs
public import Papers.arxiv_2409_02755.LaxSpectrumProperties
public import Papers.arxiv_2409_02755.PeriodicWaveRoots
public import Papers.arxiv_2409_02755.PeriodicWaveSolutions
public import Papers.arxiv_2409_02755.SquaredEigenfunctions

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Stability and Instability Criteria Across Existence Regions

Synthesizes the squared-eigenfunction instability bridge (`SquaredEigenfunctions`), the
Lax-spectrum symmetry/axis propositions (`LaxSpectrumProperties`), and the Kamchatnov root
characterizations (`PeriodicWaveRoots`) into analytical regional stability/instability criteria.

## Main declarations

- `characteristicP_unitCircle_eq`, `characteristicP_unitCircle_neg_regionIIA`,
  `characteristicP_unitCircle_neg_regionIIB`: negativity of $P(e^{i\phi})$ along the open
  unit-circle arcs between roots in $\mathrm{RegionIIA}$ and $\mathrm{RegionIIB}$.
- `isSpectrallyUnstable_of_unitCircle_laxSpectrum_regionIIA`,
  `isSpectrallyUnstable_of_unitCircle_laxSpectrum_regionIIB`: analytical instability from any
  Lax eigenvalue on the open unit-circle arc in $\mathrm{RegionIIA}$ / $\mathrm{RegionIIB}$.
- `characteristicP_regionI_diagonal_nonneg`, `characteristicP_regionI_omega_nonzero_off_axis`,
  `characteristicP_regionIII_spectralBands_nonneg`: analytical sign properties of $P(\lambda)$ on
  the spectral bands of $\mathrm{RegionI}$ and $\mathrm{RegionIII}$.
- `constantAmplitude_stability_summary`, `periodicWave_rootLocus_and_band_summary`: end-to-end
  synthesis theorems combining constant-amplitude stability/instability, standing periodic-wave
  existence, and squared-eigenfunction spectral criteria.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_02755

open Complex

private lemma exp_I_mul_sq_add_inv_sq (phi : ℝ) :
    let lam : ℂ := Complex.exp (I * (phi : ℂ))
    lam ^ 2 + 1 / lam ^ 2 = ((2 * Real.cos (2 * phi) : ℝ) : ℂ) := by
  intro lam
  have h1 : lam ^ 2 = Complex.exp (I * ((2 * phi : ℝ) : ℂ)) := by
    dsimp only [lam]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : 1 / lam ^ 2 = Complex.exp (-I * ((2 * phi : ℝ) : ℂ)) := by
    dsimp only [lam]; rw [one_div, ← inv_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have he1 : Complex.exp (I * ((2 * phi : ℝ) : ℂ)) =
      (Real.cos (2 * phi) : ℂ) + (Real.sin (2 * phi) : ℂ) * I := by
    rw [mul_comm I]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (2 * phi)
  have he2 : Complex.exp (-I * ((2 * phi : ℝ) : ℂ)) =
      (Real.cos (2 * phi) : ℂ) - (Real.sin (2 * phi) : ℂ) * I := by
    rw [show -I * ((2 * phi : ℝ) : ℂ) = (((-(2 * phi) : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h2, h1, he1, he2]; push_cast; ring

/-- Exact real evaluation of `characteristicP` along the unit circle `\lambda = e^{i\phi}`:
`P(e^{i\phi}) = (\cos(2\phi) - \omega)^2 - b`. -/
theorem characteristicP_unitCircle_eq (omega b phi : ℝ) :
    characteristicP omega b (Complex.exp (I * (phi : ℂ))) =
      ((((Real.cos (2 * phi) - omega) ^ 2 - b : ℝ)) : ℂ) := by
  rw [characteristicP_def, exp_I_mul_sq_add_inv_sq]; push_cast; ring

private lemma characteristicP_unitCircle_neg_of_cos_between {omega b phi : ℝ} (hb : 0 ≤ b)
    (hlo : omega - Real.sqrt b < Real.cos (2 * phi))
    (hhi : Real.cos (2 * phi) < omega + Real.sqrt b) :
    (characteristicP omega b (Complex.exp (I * (phi : ℂ)))).re < 0 ∧
    (characteristicP omega b (Complex.exp (I * (phi : ℂ)))).im = 0 := by
  rw [characteristicP_unitCircle_eq, Complex.ofReal_re, Complex.ofReal_im]
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have h1 : (Real.cos (2 * phi) - omega) ^ 2 < Real.sqrt b ^ 2 := by nlinarith
  exact ⟨by linarith, rfl⟩

/-- In `RegionIIA`, every point `\lambda = e^{i\phi}` on the open unit-circle spectral arc
`\omega - \sqrt{b} < \cos(2\phi) < \omega + \sqrt{b}` satisfies `P(\lambda) < 0`. -/
theorem characteristicP_unitCircle_neg_regionIIA {b omega phi : ℝ} (hIIA : RegionIIA b omega)
    (hlo : omega - Real.sqrt b < Real.cos (2 * phi))
    (hhi : Real.cos (2 * phi) < omega + Real.sqrt b) :
    (characteristicP omega b (Complex.exp (I * (phi : ℂ)))).re < 0 ∧
    (characteristicP omega b (Complex.exp (I * (phi : ℂ)))).im = 0 :=
  characteristicP_unitCircle_neg_of_cos_between ((regionIIA_def b omega).mp hIIA).1.le hlo hhi

/-- In `RegionIIB`, every point `\lambda = e^{i\phi}` on the open unit-circle spectral arc
`\cos(2\phi) < \omega + \sqrt{b}` satisfies `P(\lambda) < 0`. -/
theorem characteristicP_unitCircle_neg_regionIIB {b omega phi : ℝ} (hIIB : RegionIIB b omega)
    (hhi : Real.cos (2 * phi) < omega + Real.sqrt b) :
    (characteristicP omega b (Complex.exp (I * (phi : ℂ)))).re < 0 ∧
    (characteristicP omega b (Complex.exp (I * (phi : ℂ)))).im = 0 := by
  rcases (regionIIB_def b omega).mp hIIB with ⟨h1p, _, _⟩
  have hb : 0 < b := lt_of_le_of_lt (sq_nonneg _) h1p
  have hlo_lt : omega - Real.sqrt b < -1 := by
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) h1p
    rcases le_total 0 (1 + omega) with h0 | h0
    · rw [Real.sqrt_sq h0] at hlt; linarith
    · linarith [Real.sqrt_pos.mpr hb]
  exact characteristicP_unitCircle_neg_of_cos_between hb.le
    (lt_of_lt_of_le hlo_lt (Real.neg_one_le_cos (2 * phi))) hhi

/-- In `RegionIIA`, any bounded standing wave `(U, V)` with `H = b, F = 0` admitting a Lax
eigenvalue `e^{i\phi}` with `\omega - \sqrt{b} < \cos(2\phi) < \omega + \sqrt{b}` is
spectrally unstable by squared eigenfunctions. -/
theorem isSpectrallyUnstable_of_unitCircle_laxSpectrum_regionIIA {b omega phi : ℝ}
    {U V : ℝ → ℂ} (hIIA : RegionIIA b omega) (hode : IsStandingWaveODE omega U V)
    (hbUV : IsBoundedSpinor U V) (hH : ∀ x, spatialHamiltonian omega (U x) (V x) = b)
    (hF : ∀ x, spatialMomentum (U x) (V x) = 0)
    (hlo : omega - Real.sqrt b < Real.cos (2 * phi))
    (hhi : Real.cos (2 * phi) < omega + Real.sqrt b)
    (hLax : IsInLaxSpectrum U V (Complex.exp (I * (phi : ℂ)))) :
    IsSpectrallyUnstable omega U V := by
  have hneg := characteristicP_unitCircle_neg_regionIIA hIIA hlo hhi
  exact isSpectrallyUnstable_of_isInLaxSpectrum hode hbUV hH hF hLax fun ⟨hre, _⟩ ↦ by linarith

/-- In `RegionIIB`, any bounded standing wave `(U, V)` with `H = b, F = 0` admitting a Lax
eigenvalue `e^{i\phi}` with `\cos(2\phi) < \omega + \sqrt{b}` is spectrally unstable. -/
theorem isSpectrallyUnstable_of_unitCircle_laxSpectrum_regionIIB {b omega phi : ℝ}
    {U V : ℝ → ℂ} (hIIB : RegionIIB b omega) (hode : IsStandingWaveODE omega U V)
    (hbUV : IsBoundedSpinor U V) (hH : ∀ x, spatialHamiltonian omega (U x) (V x) = b)
    (hF : ∀ x, spatialMomentum (U x) (V x) = 0)
    (hhi : Real.cos (2 * phi) < omega + Real.sqrt b)
    (hLax : IsInLaxSpectrum U V (Complex.exp (I * (phi : ℂ)))) :
    IsSpectrallyUnstable omega U V := by
  have hneg := characteristicP_unitCircle_neg_regionIIB hIIB hhi
  exact isSpectrallyUnstable_of_isInLaxSpectrum hode hbUV hH hF hLax fun ⟨hre, _⟩ ↦ by linarith

/-- In `RegionI` with `\omega = 0`, all roots of `P(\lambda)` lie on the diagonals, so every
point along the real axis, imaginary axis, and finite diagonal band between roots maps to
`P(\lambda) \ge 0` (hence `\mathrm{Re}(\Lambda) = 0` whenever `\Lambda^2 = -P(\lambda)`). -/
theorem characteristicP_regionI_diagonal_nonneg {b : ℝ} (hI : RegionI b 0) :
    (∀ r : ℝ, r ≠ 0 → 0 < (characteristicP 0 b (r : ℂ)).re ∧
      (characteristicP 0 b (r : ℂ)).im = 0) ∧
    (∀ beta : ℝ, beta ≠ 0 → 0 ≤ (characteristicP 0 b (I * (beta : ℂ))).re ∧
      (characteristicP 0 b (I * (beta : ℂ))).im = 0) ∧
    (∃ alpha1 : ℝ, 1 < alpha1 ∧
      ∀ alpha s1 s2 : ℝ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
        alpha1⁻¹ ≤ alpha → alpha ≤ alpha1 →
        let lam := (s1 : ℂ) * (alpha : ℂ) *
          Complex.exp ((s2 : ℂ) * I * ((Real.pi / 4 : ℝ) : ℂ))
        0 ≤ (characteristicP 0 b lam).re ∧ (characteristicP 0 b lam).im = 0 ∧
        ∀ Lambda : ℂ, Lambda ^ 2 = -characteristicP 0 b lam → Lambda.re = 0) := by
  have hb : b < 0 := (regionI_def b 0).mp hI
  have hr : ∀ r : ℝ, r ≠ 0 → 0 < (characteristicP 0 b (r : ℂ)).re ∧
      (characteristicP 0 b (r : ℂ)).im = 0 := fun r _ ↦ by
    have hP : characteristicP 0 b (r : ℂ) =
        (((1 / 4 : ℝ) * (r ^ 2 + 1 / r ^ 2) ^ 2 - b : ℝ) : ℂ) := by
      rw [characteristicP_def]; push_cast; ring
    rw [hP, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [show 0 ≤ (1 / 4 : ℝ) * (r ^ 2 + 1 / r ^ 2) ^ 2 by positivity], rfl⟩
  have him : ∀ beta : ℝ, beta ≠ 0 → 0 ≤ (characteristicP 0 b (I * (beta : ℂ))).re ∧
      (characteristicP 0 b (I * (beta : ℂ))).im = 0 := fun beta hb0 ↦ by
    have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
    have hP : characteristicP 0 b (I * (beta : ℂ)) =
        (((1 / 4 : ℝ) * (beta ^ 2 + 1 / beta ^ 2) ^ 2 - b : ℝ) : ℂ) := by
      rw [characteristicP_def]; push_cast; field_simp [hb0, I_ne_zero]; rw [hI4, Complex.I_sq]; ring
    rw [hP, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [show 0 ≤ (1 / 4 : ℝ) * (beta ^ 2 + 1 / beta ^ 2) ^ 2 by positivity], rfl⟩
  refine ⟨hr, him, ?_⟩
  set sb : ℝ := Real.sqrt (-b)
  have hsb_pos : 0 < sb := Real.sqrt_pos.mpr (by linarith)
  have hsb_sq : sb ^ 2 = -b := Real.sq_sqrt (by linarith)
  set a : ℝ := Real.sqrt (Real.sqrt (1 + sb ^ 2) + sb)
  have ha_gt : 1 < a := by
    have h1 : 1 < Real.sqrt (1 + sb ^ 2) + sb := by
      have : 1 ≤ Real.sqrt (1 + sb ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg sb])
      linarith
    exact Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one h1
  have ha_sq : a ^ 2 = Real.sqrt (1 + sb ^ 2) + sb := Real.sq_sqrt (by positivity)
  have hainv_sq : a⁻¹ ^ 2 = Real.sqrt (1 + sb ^ 2) - sb := by
    have hprod : (Real.sqrt (1 + sb ^ 2) + sb) * (Real.sqrt (1 + sb ^ 2) - sb) = 1 := by
      have hsq : Real.sqrt (1 + sb ^ 2) ^ 2 = 1 + sb ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    rw [inv_pow, ha_sq]; exact (eq_inv_of_mul_eq_one_right hprod).symm
  have hdiff_sq : a ^ 2 - a⁻¹ ^ 2 = 2 * sb := by rw [ha_sq, hainv_sq]; ring
  set lam1 : ℂ := (a : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))
  set lam2 : ℂ := (a : ℂ) * Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ))
  have hpi4 : Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)) ^ 2 = I := by
    rw [sq, ← Complex.exp_add, show I * ((Real.pi / 4 : ℝ) : ℂ) + I * ((Real.pi / 4 : ℝ) : ℂ) =
      (((Real.pi / 2 : ℝ) : ℂ)) * I by push_cast; ring, Complex.exp_ofReal_mul_I,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hm_pi4 : Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) ^ 2 = -I := by
    rw [sq, ← Complex.exp_add, show -I * ((Real.pi / 4 : ℝ) : ℂ) + -I * ((Real.pi / 4 : ℝ) : ℂ) =
      (((-(Real.pi / 2) : ℝ) : ℂ)) * I by push_cast; ring, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hdiff_C : (a : ℂ) ^ 2 - (a : ℂ)⁻¹ ^ 2 = ((2 * sb : ℝ) : ℂ) := by
    exact_mod_cast hdiff_sq
  have hsb_sq_C : (sb : ℂ) ^ 2 = -(b : ℂ) := by exact_mod_cast hsb_sq
  have hS1 : lam1 ^ 2 + lam1⁻¹ ^ 2 = ((2 * sb : ℝ) : ℂ) * I := by
    have h1 : lam1 ^ 2 = (a : ℂ) ^ 2 * I := by dsimp only [lam1]; rw [mul_pow, hpi4]
    have h2 : lam1⁻¹ ^ 2 = -((a : ℂ)⁻¹ ^ 2 * I) := by
      rw [inv_pow, h1]; field_simp [ha_ne, I_ne_zero]; rw [Complex.I_sq]; ring
    rw [h1, h2]; linear_combination hdiff_C * I
  have hS2 : lam2 ^ 2 + lam2⁻¹ ^ 2 = -(((2 * sb : ℝ) : ℂ) * I) := by
    have h1 : lam2 ^ 2 = (a : ℂ) ^ 2 * (-I) := by dsimp only [lam2]; rw [mul_pow, hm_pi4]
    have h2 : lam2⁻¹ ^ 2 = (a : ℂ)⁻¹ ^ 2 * I := by
      rw [inv_pow, h1]; field_simp [ha_ne, I_ne_zero]; rw [Complex.I_sq]
    rw [h1, h2]; linear_combination -hdiff_C * I
  have hv1 : 4 * ((0 : ℝ) : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 := by
    rw [show lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) + (lam2 ^ 2 + lam2⁻¹ ^ 2) by ring, hS1, hS2]; simp
  have hv2 : 4 * ((0 : ℝ) : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) := by
    rw [hS1, hS2]; push_cast
    calc 4 * (0 : ℂ) ^ 2 - 4 * (b : ℂ) = -4 * (b : ℂ) := by ring
      _ = 4 * (sb : ℂ) ^ 2 := by rw [hsb_sq_C]; ring
      _ = ((2 * (sb : ℂ)) * I) * (-((2 * (sb : ℂ)) * I)) := by
          linear_combination (4 : ℂ) * (sb : ℂ) ^ 2 * Complex.I_sq
  refine ⟨a, ha_gt, fun alpha s1 s2 hs1 hs2 hlo hhi ↦ ?_⟩
  exact prop_diag ha_gt rfl rfl hv1 hv2 hs1 hs2 ⟨hlo, hhi⟩ rfl

/-- In `RegionI` with `\omega \neq 0`, along both `b < 0` axes `P(\lambda) > 0`, whereas any
Lax eigenvalue `\lambda` with `P(\lambda) \notin [0, \infty)` — in particular any Lax eigenvalue
on a spectral band connecting non-diagonal roots where `P(\lambda) \notin [0, \infty)` —
forces spectral instability of any bounded standing wave `(U, V)` with `H = b, F = 0`. -/
theorem characteristicP_regionI_omega_nonzero_off_axis {b omega : ℝ} (hI : RegionI b omega) :
    (∀ r : ℝ, r ≠ 0 → 0 < (characteristicP omega b (r : ℂ)).re ∧
      (characteristicP omega b (r : ℂ)).im = 0) ∧
    (∀ beta : ℝ, beta ≠ 0 → 0 < (characteristicP omega b (I * (beta : ℂ))).re ∧
      (characteristicP omega b (I * (beta : ℂ))).im = 0) ∧
    (∀ {U V : ℝ → ℂ} {lam : ℂ}, IsStandingWaveODE omega U V → IsBoundedSpinor U V →
      (∀ x, spatialHamiltonian omega (U x) (V x) = b) →
      (∀ x, spatialMomentum (U x) (V x) = 0) →
      IsInLaxSpectrum U V lam →
      ¬ (0 ≤ (characteristicP omega b lam).re ∧ (characteristicP omega b lam).im = 0) →
      IsSpectrallyUnstable omega U V) := by
  have hb : b < 0 := (regionI_def b omega).mp hI
  refine ⟨fun r _ ↦ ?_, fun beta hbeta ↦ ?_,
    fun hode hbUV hH hF hLax hP ↦ isSpectrallyUnstable_of_isInLaxSpectrum hode hbUV hH hF hLax hP⟩
  · have hP : characteristicP omega b (r : ℂ) =
        (((1 / 4 : ℝ) * (r ^ 2 + 1 / r ^ 2 - 2 * omega) ^ 2 - b : ℝ) : ℂ) := by
      rw [characteristicP_def]; push_cast; ring
    rw [hP, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [show 0 ≤ (1 / 4 : ℝ) * (r ^ 2 + 1 / r ^ 2 - 2 * omega) ^ 2 by positivity],
      rfl⟩
  · have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
    have hP : characteristicP omega b (I * (beta : ℂ)) =
        (((1 / 4 : ℝ) * (beta ^ 2 + 1 / beta ^ 2 + 2 * omega) ^ 2 - b : ℝ) : ℂ) := by
      rw [characteristicP_def]; push_cast; field_simp [hbeta, I_ne_zero]
      rw [hI4, Complex.I_sq]; ring
    rw [hP, Complex.ofReal_re, Complex.ofReal_im]
    have hsq : 0 ≤ (1 / 4 : ℝ) * (beta ^ 2 + 1 / beta ^ 2 + 2 * omega) ^ 2 := by positivity
    exact ⟨by linarith, rfl⟩

/-- In `RegionIII`, every point on the real axis `\mathbb{R} \setminus \{0\}` and every point on
the five imaginary-axis intervals of restriction `(4.6)` (`|\beta| \ge \beta_2`, `\beta_1^{-1} \le
|\beta| \le \beta_1`, `0 < |\beta| \le \beta_2^{-1}`) satisfies `P(\lambda) \ge 0` and hence
`\mathrm{Re}(\Lambda) = 0` whenever `\Lambda^2 = -P(\lambda)`. -/
theorem characteristicP_regionIII_spectralBands_nonneg {b omega : ℝ} (hIII : RegionIII b omega) :
    let beta1 := Real.sqrt (-(omega + Real.sqrt b + 1) / 2) +
      Real.sqrt (-(omega + Real.sqrt b - 1) / 2)
    let beta2 := Real.sqrt (-(omega - Real.sqrt b + 1) / 2) +
      Real.sqrt (-(omega - Real.sqrt b - 1) / 2)
    (∀ r : ℝ, r ≠ 0 → 0 < (characteristicP omega b (r : ℂ)).re ∧
      (characteristicP omega b (r : ℂ)).im = 0 ∧
      ∀ Lambda : ℂ, Lambda ^ 2 = -characteristicP omega b (r : ℂ) → Lambda.re = 0) ∧
    (∀ beta : ℝ, beta ≠ 0 →
      (beta2 ≤ |beta| ∨ (beta1⁻¹ ≤ |beta| ∧ |beta| ≤ beta1) ∨ |beta| ≤ beta2⁻¹) →
      0 ≤ (characteristicP omega b (I * (beta : ℂ))).re ∧
      (characteristicP omega b (I * (beta : ℂ))).im = 0 ∧
      ∀ Lambda : ℂ, Lambda ^ 2 = -characteristicP omega b (I * (beta : ℂ)) → Lambda.re = 0) := by
  intro beta1 beta2
  rcases prop_roots_regionIII hIII with
    ⟨hb1, hb12, hre1, him1, _, hre2, him2, _, hv1, hv2, _⟩
  set lam1 : ℂ := I * (beta1 : ℂ); set lam2 : ℂ := I * (beta2 : ℂ)
  have h1 : 4 * (omega : ℂ) = lam2 ^ 2 + lam2⁻¹ ^ 2 + lam1 ^ 2 + lam1⁻¹ ^ 2 := by
    linear_combination hv1
  have h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam2 ^ 2 + lam2⁻¹ ^ 2) * (lam1 ^ 2 + lam1⁻¹ ^ 2) := by
    linear_combination hv2
  exact ⟨fun r hr ↦ prop_real (by rw [him1]; linarith) (by rw [him2]; linarith) hv1 hv2 hr,
    fun beta hbeta hrest ↦ prop_imag_case3 rfl rfl hb1.le hb12.le h1 h2 hbeta hrest⟩

/-- Complete synthesis of the constant-amplitude stability results (Section 5 of
`arXiv:2409.02755v1`): `(constAmpUMinus, constAmpVMinus)` at `P_-` is spectrally unstable for
`\omega < 1`, whereas `(constAmpUPlus, constAmpVPlus)` at `P_+` (`\omega \le -1`) and the zero
background (`0, 0`) (`\omega \in \mathbb{R}`) are spectrally stable. -/
theorem constantAmplitude_stability_summary (omega : ℝ) :
    (omega < 1 → IsSpectrallyUnstable omega (constAmpUMinus omega) (constAmpVMinus omega)) ∧
    (omega ≤ -1 → IsSpectrallyStable omega (constAmpUPlus omega) (constAmpVPlus omega)) ∧
    IsSpectrallyStable omega (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨fun hw ↦ constAmpMinus_isSpectrallyUnstable hw,
   fun hw ↦ constAmpPlus_isSpectrallyStable hw,
   zeroBackground_isSpectrallyStable omega⟩

/-- End-to-end synthesis of standing periodic wave existence (`Section 6`) with the root-locus
disjunction (`Section 1`) and spectral band signs (`Sections 3 & 4`) across the existence regions
`\mathrm{RegionI}`, `\mathrm{RegionIIA}`, `\mathrm{RegionIIB}`, and `\mathrm{RegionIII}`. -/
theorem periodicWave_rootLocus_and_band_summary (b omega : ℝ) :
    (RegionI b omega →
      (∃ (L : ℝ) (xi theta : ℝ → ℝ), 0 < L ∧ (∀ x, 0 < xi x) ∧ xi 0 ≠ xi (L / 2) ∧
        Function.Periodic xi L ∧ IsXiThetaODE omega xi theta ∧
        StrictMono theta ∧
        IsMTMSolution (standingWaveField omega (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta))
          (standingWaveField omega (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta))) ∧
      (omega = 0 → RootsOnDiagonals 0 b ∧
        ∀ r : ℝ, r ≠ 0 → 0 < (characteristicP 0 b (r : ℂ)).re)) ∧
    (RegionIIA b omega →
      (∃ (L : ℝ) (xi theta : ℝ → ℝ), 0 < L ∧ (∀ x, 0 < xi x) ∧ xi 0 ≠ xi (L / 2) ∧
        Function.Periodic xi L ∧ Function.Periodic theta L ∧
        IsMTMSolution (standingWaveField omega (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta))
          (standingWaveField omega (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta))) ∧
      (¬ RootsGlobalDisjunction omega b) ∧
      ∀ phi : ℝ, omega - Real.sqrt b < Real.cos (2 * phi) →
        Real.cos (2 * phi) < omega + Real.sqrt b →
        (characteristicP omega b (Complex.exp (I * (phi : ℂ)))).re < 0) ∧
    (RegionIIB b omega →
      (∃ (L : ℝ) (xi theta : ℝ → ℝ), 0 < L ∧ (∀ x, 0 < xi x) ∧ xi 0 ≠ xi (L / 2) ∧
        Function.Periodic xi L ∧ Function.Periodic theta L ∧
        IsMTMSolution (standingWaveField omega (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta))
          (standingWaveField omega (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta))) ∧
      (¬ RootsGlobalDisjunction omega b) ∧
      ∀ phi : ℝ, Real.cos (2 * phi) < omega + Real.sqrt b →
        (characteristicP omega b (Complex.exp (I * (phi : ℂ)))).re < 0) ∧
    (RegionIII b omega →
      (∃ (L : ℝ) (xiUp thetaUp xiLo thetaLo : ℝ → ℝ), 0 < L ∧
        (∀ x, Real.sqrt b < xiUp x) ∧ (∀ x, 0 < xiLo x ∧ xiLo x < Real.sqrt b) ∧
        Function.Periodic xiUp L ∧ Function.Periodic xiLo L ∧
        StrictMono thetaUp ∧ StrictAnti thetaLo ∧
        IsMTMSolution
          (standingWaveField omega (polarProfileU (fun x ↦ Real.sqrt (xiUp x)) thetaUp))
          (standingWaveField omega (polarProfileV (fun x ↦ Real.sqrt (xiUp x)) thetaUp)) ∧
        IsMTMSolution
          (standingWaveField omega (polarProfileU (fun x ↦ Real.sqrt (xiLo x)) thetaLo))
          (standingWaveField omega (polarProfileV (fun x ↦ Real.sqrt (xiLo x)) thetaLo))) ∧
      RootsOnImagAxis omega b) := by
  refine ⟨fun hI ↦ ⟨?_, fun hw0 ↦ ?_⟩, fun hIIA ↦ ⟨?_, ?_, fun phi hlo hhi ↦ ?_⟩,
    fun hIIB ↦ ⟨?_, ?_, fun phi hhi ↦ ?_⟩, fun hIII ↦ ⟨?_, ?_⟩⟩
  · rcases exists_periodicStandingWave_regionI hI with
      ⟨L, xi, theta, hL, hpos, hne, hper, hode, _, _, hmono, _, hmtm⟩
    exact ⟨L, xi, theta, hL, hpos, hne, hper, hode, hmono, hmtm⟩
  · subst hw0
    exact ⟨(rootsOnDiagonals_iff_of_periodicRegion (Or.inl hI)).mpr ⟨hI, rfl⟩,
      fun r hr ↦ (characteristicP_regionI_diagonal_nonneg hI).1 r hr |>.1⟩
  · rcases exists_periodicStandingWave_regionIIA hIIA with
      ⟨L, xi, theta, hL, hpos, hne, hper, hperth, _, _, _, _, _, hmtm⟩
    exact ⟨L, xi, theta, hL, hpos, hne, hper, hperth, hmtm⟩
  · intro hdisj
    rcases (rootsGlobalDisjunction_iff_of_periodicRegion (Or.inr (Or.inl hIIA))).mp hdisj with
      hIII | ⟨hI, _⟩
    · exact (regions_pairwise_disjoint b omega).2.2.2.2.2.1 hIIA hIII
    · exact (regions_pairwise_disjoint b omega).1 hI hIIA
  · exact (characteristicP_unitCircle_neg_regionIIA hIIA hlo hhi).1
  · rcases exists_periodicStandingWave_regionIIB hIIB with
      ⟨L, xi, theta, hL, hpos, hne, hper, hperth, _, _, _, _, _, hmtm⟩
    exact ⟨L, xi, theta, hL, hpos, hne, hper, hperth, hmtm⟩
  · intro hdisj
    rcases (rootsGlobalDisjunction_iff_of_periodicRegion (Or.inr (Or.inr (Or.inl hIIB)))).mp
        hdisj with hIII | ⟨hI, _⟩
    · exact (regions_pairwise_disjoint b omega).2.2.2.2.2.2.2.1 hIIB hIII
    · exact (regions_pairwise_disjoint b omega).2.1 hI hIIB
  · exact (characteristicP_unitCircle_neg_regionIIB hIIB hhi).1
  · rcases exists_two_periodicStandingWaves_regionIII hIII with
      ⟨L, xiU, thU, xiL, thL, hL, hgt, hlo, _, _, hperU, hperL, _, _, _, hmonoU, hantiL,
        hmtmU, hmtmL⟩
    exact ⟨L, xiU, thU, xiL, thL, hL, hgt, hlo, hperU, hperL, hmonoU, hantiL, hmtmU, hmtmL⟩
  · exact (rootsOnImagAxis_iff_of_periodicRegion (Or.inr (Or.inr (Or.inr hIII)))).mpr hIII

end Papers.arxiv_2409_02755

end
