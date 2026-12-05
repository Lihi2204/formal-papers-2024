module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v1), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20570.QuasicrystalBlockReduction

import Mathlib.Topology.Order.IntermediateValue

/-!
# Cubic Routh–Hurwitz Criteria and $9 \times 9$ Quasicrystal Stability Dichotomies

Exact Routh–Hurwitz stability criteria for monic real cubics and `quasicrystalModeBlock`, real-root
localization and quadratic deflation for modal eigenvalue calculations, complete and dissipative
$9 \times 9$ spectral/Hurwitz stability thresholds independent of phason friction $\varsigma > 0$,
high-viscosity $\phi \to +\infty$ spectral-abscissa convergence, and Vieta lower bounds on the
spectral radius (Sections 7.3–7.4 and Errata Note 4) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_20570.cubicCharPoly`, `cubicCharPoly_all_re_lt_zero_iff`,
  `cubicCharPoly_exists_real_root_in_Ioo_of_neg_pos`, `cubicCharPoly_factor`: cubic characteristic
  polynomial API, IVT root localization, quadratic deflation, and Routh–Hurwitz criterion.
- `Papers.arxiv_2410_20570.quasicrystalModeBlock_isHurwitzStable_iff`,
  `quasicrystalModeBlock_isSpectrallyStable_iff`, `quasicrystalModeBlock_real_root_in_Ioo`,
  `quasicrystalModeBlock_deflated_roots_of_real_root`: exact stability and modal eigenvalue
  splitting for $3 \times 3$ longitudinal and transverse blocks.
- `Papers.arxiv_2410_20570.waveMatrix9Complete_isHurwitzStable_iff`,
  `waveMatrix9Dissipative_isHurwitzStable_iff`,
  `waveMatrix9Complete_isSpectrallyStable_iff`,
  `waveMatrix9Complete_isSpectrallyUnstable_iff`: sharp $9 \times 9$ stability thresholds showing
  dissipative friction $\varsigma > 0$ does not widen the stable $(\chi, \alpha)$ range.
- `Papers.arxiv_2410_20570.tendsto_spectralAbscissa_waveMatrix9Complete_phi_atTop`,
  `quasicrystalModeBlock_exists_mem_spectrum_norm_ge`: asymptotic $\varsigma = e^\phi \to \infty$
  spectral-abscissa vanishing and spectral-radius lower bound (`MB_DLP_PMM.tex` line 1044).

## Source correspondence

- `MB_DLP_PMM.tex` (`arXiv:2410.20570v1`), Sections 7.3–7.4 (lines 983–1201, Eqs.
  `\label{A-dissipative}`), and `README.md#formalization-notes` Note 4 (line
  1044).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20570

open Filter Matrix Polynomial Set
open scoped Topology

/-! ### Cubic Characteristic Polynomials, Root Localization, and Routh–Hurwitz Criterion -/

/-- Monic real cubic polynomial $X^3 + p_3 X^2 + p_1 X + p_0$. -/
def cubicCharPoly (p₃ p₁ p₀ : ℝ) : ℝ[X] :=
  X ^ 3 + C p₃ * X ^ 2 + C p₁ * X + C p₀

theorem cubicCharPoly_def (p₃ p₁ p₀ : ℝ) :
    cubicCharPoly p₃ p₁ p₀ = X ^ 3 + C p₃ * X ^ 2 + C p₁ * X + C p₀ := by rfl

@[simp]
theorem eval_cubicCharPoly (p₃ p₁ p₀ x : ℝ) :
    (cubicCharPoly p₃ p₁ p₀).eval x = x ^ 3 + p₃ * x ^ 2 + p₁ * x + p₀ := by
  simp [cubicCharPoly]

@[simp]
theorem aeval_cubicCharPoly (p₃ p₁ p₀ : ℝ) (z : ℂ) :
    aeval z (cubicCharPoly p₃ p₁ p₀) = z ^ 3 + (p₃ : ℂ) * z ^ 2 + (p₁ : ℂ) * z + (p₀ : ℂ) := by
  simp [cubicCharPoly]

/-- Characteristic polynomial of `quasicrystalModeBlock` expressed as `cubicCharPoly`. -/
theorem charpoly_quasicrystalModeBlock_eq_cubicCharPoly (c₁ c₂ c₃ rho ς : ℝ) :
    (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly =
      cubicCharPoly (-c₃) (-c₁) (c₁ * c₃ - c₂ ^ 2 / (rho * ς)) := by
  rw [charpoly_quasicrystalModeBlock, cubicCharPoly_def]
  simp only [map_neg]
  ring

/-- Quadratic deflation of `cubicCharPoly p₃ p₁ p₀` at any real root `r`. -/
theorem cubicCharPoly_factor (p₃ p₁ p₀ r : ℝ) (hr : (cubicCharPoly p₃ p₁ p₀).eval r = 0) :
    cubicCharPoly p₃ p₁ p₀ =
      (X - C r) * (X ^ 2 + C (p₃ + r) * X + C (p₁ + r * (p₃ + r))) := by
  rw [eval_cubicCharPoly] at hr
  have hp₀ : p₀ = -(r ^ 3 + p₃ * r ^ 2 + p₁ * r) := by linarith
  rw [cubicCharPoly_def, hp₀]
  simp only [map_neg, map_add, map_mul, map_pow]
  ring

/-- Open-interval IVT real-root existence whenever `eval a < 0 < eval b` and `a < b`. -/
theorem cubicCharPoly_exists_real_root_in_Ioo_of_neg_pos {p₃ p₁ p₀ a b : ℝ} (hab : a < b)
    (ha : (cubicCharPoly p₃ p₁ p₀).eval a < 0) (hb : 0 < (cubicCharPoly p₃ p₁ p₀).eval b) :
    ∃ r ∈ Set.Ioo a b, (cubicCharPoly p₃ p₁ p₀).eval r = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + p₃ * x ^ 2 + p₁ * x + p₀
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := by
    simp only [f]
    exact ⟨(eval_cubicCharPoly p₃ p₁ p₀ a ▸ ha).le, (eval_cubicCharPoly p₃ p₁ p₀ b ▸ hb).le⟩
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc hab.le hf_cont.continuousOn hmem
  have hr_ne_a : r ≠ a := fun h ↦ by
    subst h; dsimp [f] at hr_eq; rw [← eval_cubicCharPoly] at hr_eq; linarith
  have hr_ne_b : r ≠ b := fun h ↦ by
    subst h; dsimp [f] at hr_eq; rw [← eval_cubicCharPoly] at hr_eq; linarith
  refine ⟨r, ⟨lt_of_le_of_ne hr_icc.1 (Ne.symm hr_ne_a), lt_of_le_of_ne hr_icc.2 hr_ne_b⟩, ?_⟩
  rw [eval_cubicCharPoly]; exact hr_eq

/-- Every monic real cubic polynomial has at least one real root. -/
theorem cubicCharPoly_exists_real_root (p₃ p₁ p₀ : ℝ) :
    ∃ r : ℝ, (cubicCharPoly p₃ p₁ p₀).eval r = 0 := by
  let R : ℝ := 1 + |p₃| + |p₁| + |p₀|
  have hR1 : 1 ≤ R := by linarith [abs_nonneg p₃, abs_nonneg p₁, abs_nonneg p₀]
  have hRpos : 0 < R := by linarith
  have hbound (x : ℝ) (hx : |x| = R) : |p₃ * x ^ 2 + p₁ * x + p₀| < R ^ 3 := by
    have hx1 : R ≤ R ^ 2 := by nlinarith
    have hx2 : 1 ≤ R ^ 2 := by nlinarith
    have hx3 : x ^ 2 = R ^ 2 := by rw [← sq_abs, hx]
    calc |p₃ * x ^ 2 + p₁ * x + p₀|
        ≤ |p₃ * x ^ 2 + p₁ * x| + |p₀| := abs_add_le _ _
      _ ≤ |p₃ * x ^ 2| + |p₁ * x| + |p₀| := by gcongr; exact abs_add_le _ _
      _ = |p₃| * R ^ 2 + |p₁| * R + |p₀| := by simp [abs_mul, hx3, hx]
      _ ≤ |p₃| * R ^ 2 + |p₁| * R ^ 2 + |p₀| * R ^ 2 := by
          gcongr; nlinarith [abs_nonneg p₁, abs_nonneg p₀]
      _ = (|p₃| + |p₁| + |p₀|) * R ^ 2 := by ring
      _ < R * R ^ 2 := by nlinarith [sq_pos_of_pos hRpos]
      _ = R ^ 3 := by ring
  have hneg : (cubicCharPoly p₃ p₁ p₀).eval (-R) < 0 := by
    have hb := (abs_lt.mp (hbound (-R) (by simp [abs_of_pos hRpos]))).2
    rw [eval_cubicCharPoly]; linarith [show (-R) ^ 3 = -(R ^ 3) by ring]
  have hpos : 0 < (cubicCharPoly p₃ p₁ p₀).eval R := by
    have hb := (abs_lt.mp (hbound R (abs_of_pos hRpos))).1
    rw [eval_cubicCharPoly]; linarith
  obtain ⟨r, _, hr⟩ := cubicCharPoly_exists_real_root_in_Ioo_of_neg_pos (by linarith) hneg hpos
  exact ⟨r, hr⟩

private lemma quad_re_lt_zero_of_pos {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {w : ℂ}
    (hw : w ^ 2 + (B : ℂ) * w + (C : ℂ) = 0) : w.re < 0 := by
  have him : (2 * w.re + B) * w.im = 0 := by
    have h := congrArg Complex.im hw
    rw [pow_two] at h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at h
    linarith
  have hre : w.re ^ 2 - w.im ^ 2 + B * w.re + C = 0 := by
    have h := congrArg Complex.re hw
    rw [pow_two] at h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at h
    linarith
  rcases mul_eq_zero.mp him with h1 | h2
  · linarith
  · rw [h2] at hre
    by_contra! hge
    nlinarith [sq_nonneg w.re]

private lemma quad_re_le_zero_of_nonneg {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) {w : ℂ}
    (hw : w ^ 2 + (B : ℂ) * w + (C : ℂ) = 0) : w.re ≤ 0 := by
  rcases eq_or_lt_of_le hC with rfl | hCp
  · have hmul : w * (w + (B : ℂ)) = 0 := by
      calc w * (w + (B : ℂ)) = w ^ 2 + (B : ℂ) * w + ((0 : ℝ) : ℂ) := by
            simp only [pow_two, mul_add, mul_comm w (B : ℂ), Complex.ofReal_zero, add_zero]
        _ = 0 := hw
    rcases mul_eq_zero.mp hmul with rfl | h2
    · simp
    · have hre := congrArg Complex.re h2
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
  · exact (quad_re_lt_zero_of_pos hB hCp hw).le

private lemma quad_pos_of_all_re_lt_zero {B C : ℝ}
    (hroots : ∀ w : ℂ, w ^ 2 + (B : ℂ) * w + (C : ℂ) = 0 → w.re < 0) : 0 < B ∧ 0 < C := by
  set D : ℝ := B ^ 2 - 4 * C
  by_cases hD : 0 ≤ D
  · let x : ℝ := (-B + Real.sqrt D) / 2
    have hx : (x : ℂ) ^ 2 + (B : ℂ) * (x : ℂ) + (C : ℂ) = 0 := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, Complex.zero_re, ← Complex.ofReal_pow]
        have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
        dsimp [x, D] at *; nlinarith
      · simp [← Complex.ofReal_pow]
    have hxre : x < 0 := by simpa using hroots (x : ℂ) hx
    have hsqrt_lt : Real.sqrt D < B := by dsimp [x] at hxre; linarith
    have hB : 0 < B := lt_of_le_of_lt (Real.sqrt_nonneg D) hsqrt_lt
    have hC : 0 < C := by
      have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg D) two_ne_zero
      rw [Real.sq_sqrt hD] at hsq
      dsimp [D] at hsq; linarith
    exact ⟨hB, hC⟩
  · push Not at hD
    let w : ℂ := ⟨-B / 2, Real.sqrt (-D) / 2⟩
    have hw : w ^ 2 + (B : ℂ) * w + (C : ℂ) = 0 := by
      have hs : Real.sqrt (-D) ^ 2 = -D := Real.sq_sqrt (neg_pos.mpr hD).le
      apply Complex.ext
      · rw [pow_two]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re, w]
        dsimp [D] at hs; nlinarith
      · rw [pow_two]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero, Complex.zero_im, w]
        ring
    have hwre : w.re < 0 := hroots w hw
    have hB : 0 < B := by change -B / 2 < 0 at hwre; linarith
    have hC : 0 < C := by dsimp [D] at hD; nlinarith [sq_nonneg B]
    exact ⟨hB, hC⟩

/-- Real root in `(-p₃, 0)` under Routh–Hurwitz conditions $p_3 > 0, p_0 > 0, p_0 < p_3 p_1$. -/
theorem cubicCharPoly_exists_real_root_in_Ioo {p₃ p₁ p₀ : ℝ} (hp₃ : 0 < p₃) (hp₀ : 0 < p₀)
    (hrouth : p₀ < p₃ * p₁) :
    ∃ r ∈ Set.Ioo (-p₃) 0, (cubicCharPoly p₃ p₁ p₀).eval r = 0 := by
  refine cubicCharPoly_exists_real_root_in_Ioo_of_neg_pos (neg_lt_zero.mpr hp₃) ?_ ?_
  · rw [eval_cubicCharPoly]; linarith
  · rw [eval_cubicCharPoly]; simpa

/-- **Routh–Hurwitz criterion for monic real cubics**: all complex roots of
$X^3 + p_3 X^2 + p_1 X + p_0$ lie in the open left half-plane iff $p_3 > 0$, $p_0 > 0$, and
$p_0 < p_3 p_1$. -/
theorem cubicCharPoly_all_re_lt_zero_iff (p₃ p₁ p₀ : ℝ) :
    (∀ z : ℂ, aeval z (cubicCharPoly p₃ p₁ p₀) = 0 → z.re < 0) ↔
      0 < p₃ ∧ 0 < p₀ ∧ p₀ < p₃ * p₁ := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := cubicCharPoly_exists_real_root p₃ p₁ p₀
    have hrC : aeval (r : ℂ) (cubicCharPoly p₃ p₁ p₀) = 0 := by
      have hev : (cubicCharPoly p₃ p₁ p₀).eval r = 0 := hr
      rw [eval_cubicCharPoly] at hev
      rw [aeval_cubicCharPoly]
      exact_mod_cast hev
    have hr_neg : r < 0 := by simpa using h (r : ℂ) hrC
    set B : ℝ := p₃ + r
    set C : ℝ := p₁ + r * (p₃ + r)
    have hfac := cubicCharPoly_factor p₃ p₁ p₀ r hr
    have hquad : ∀ w : ℂ, w ^ 2 + (B : ℂ) * w + (C : ℂ) = 0 → w.re < 0 := by
      intro w hw
      refine h w ?_
      rw [hfac, map_mul, mul_eq_zero]
      right
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
      simpa [B, C, add_assoc] using hw
    obtain ⟨hB, hC⟩ := quad_pos_of_all_re_lt_zero hquad
    have hr_poly := eval_cubicCharPoly p₃ p₁ p₀ r ▸ hr
    have hp₀_eq : p₀ = -r * C := by dsimp [C]; linarith
    have hp₃_eq : p₃ = B - r := by dsimp [B]; ring
    have hp₁_eq : p₁ = C - r * B := by dsimp [B, C]; ring
    refine ⟨by linarith, ?_, ?_⟩
    · rw [hp₀_eq]; exact mul_pos (neg_pos.mpr hr_neg) hC
    · rw [hp₃_eq, hp₁_eq, hp₀_eq]
      have hdiff : (B - r) * (C - r * B) - (-r * C) =
          B * C + (-r) * B ^ 2 + r ^ 2 * B := by ring
      have h1 : 0 < B * C := mul_pos hB hC
      have h2 : 0 ≤ (-r) * B ^ 2 := mul_nonneg (neg_pos.mpr hr_neg).le (sq_nonneg B)
      have h3 : 0 ≤ r ^ 2 * B := mul_nonneg (sq_nonneg r) hB.le
      linarith
  · rintro ⟨hp₃, hp₀, hrouth⟩ z hz
    obtain ⟨r, ⟨hr_gt, hr_lt⟩, hr⟩ := cubicCharPoly_exists_real_root_in_Ioo hp₃ hp₀ hrouth
    set B : ℝ := p₃ + r
    set C : ℝ := p₁ + r * (p₃ + r)
    have hB : 0 < B := by dsimp [B]; linarith
    have hr_poly := eval_cubicCharPoly p₃ p₁ p₀ r ▸ hr
    have hrC : -r * C = p₀ := by dsimp [C]; linarith
    have hC : 0 < C := by nlinarith
    rw [cubicCharPoly_factor p₃ p₁ p₀ r hr, map_mul, mul_eq_zero] at hz
    rcases hz with hzr | hzw
    · have hzeq : z = (r : ℂ) := sub_eq_zero.mp (by simpa using hzr)
      simpa [hzeq] using hr_lt
    · refine quad_re_lt_zero_of_pos hB hC ?_
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at hzw
      simpa [B, C, add_assoc] using hzw

private lemma cubicCharPoly_all_re_le_zero_of_nonneg {p₃ p₁ p₀ : ℝ} (hp₃ : 0 < p₃) (hp₁ : 0 ≤ p₁)
    (hp₀ : 0 ≤ p₀) (hrouth : p₀ ≤ p₃ * p₁) :
    ∀ z : ℂ, aeval z (cubicCharPoly p₃ p₁ p₀) = 0 → z.re ≤ 0 := by
  intro z hz
  rcases eq_or_lt_of_le hp₀ with rfl | hp₀_pos
  · rw [cubicCharPoly_def, map_zero, add_zero] at hz
    have hfac : X ^ 3 + C p₃ * X ^ 2 + C p₁ * X = X * (X ^ 2 + C p₃ * X + C p₁) := by ring
    rw [hfac, map_mul, mul_eq_zero] at hz
    rcases hz with hz0 | hzw
    · have : z = 0 := by simpa using hz0
      simp [this]
    · refine quad_re_le_zero_of_nonneg hp₃ hp₁ ?_
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at hzw
      simpa [add_assoc] using hzw
  · rcases eq_or_lt_of_le hrouth with hr_eq | hr_lt
    · have hfac : cubicCharPoly p₃ p₁ p₀ = (X + C p₃) * (X ^ 2 + C p₁) := by
        rw [cubicCharPoly_def, hr_eq]; simp only [map_mul]; ring
      rw [hfac, map_mul, mul_eq_zero] at hz
      rcases hz with hzp | hzw
      · have hzeq : z = (-p₃ : ℂ) := eq_neg_of_add_eq_zero_left (by simpa using hzp)
        simp [hzeq, hp₃.le]
      · have hw : z ^ 2 = (-(p₁ : ℂ)) := eq_neg_of_add_eq_zero_left (by simpa using hzw)
        have him : (z ^ 2).im = 0 := by rw [hw]; simp
        have hre : (z ^ 2).re = -p₁ := by rw [hw]; simp
        rw [sq, Complex.mul_im] at him; rw [sq, Complex.mul_re] at hre
        rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with h | h
        · rw [h]
        · exfalso; rw [h] at hre; nlinarith [sq_nonneg z.re]
    · exact ((cubicCharPoly_all_re_lt_zero_iff p₃ p₁ p₀).mpr
        ⟨hp₃, hp₀_pos, hr_lt⟩ z hz).le

/-! ### Modal Block Stability, Localization, and Deflation API -/

/-- Exact Hurwitz stability criterion for `quasicrystalModeBlock c₁ c₂ c₃ rho ς` when `rho, ς > 0`:
$c_3 < 0$, $c_2 \neq 0$, and $c_2^2 / (\rho \varsigma) < c_1 c_3$. -/
theorem quasicrystalModeBlock_isHurwitzStable_iff {c₁ c₂ c₃ rho ς : ℝ} (hrho : 0 < rho)
    (hς : 0 < ς) :
    (quasicrystalModeBlock c₁ c₂ c₃ rho ς).IsHurwitzStable ↔
      c₃ < 0 ∧ c₂ ≠ 0 ∧ c₂ ^ 2 / (rho * ς) < c₁ * c₃ := by
  rw [Matrix.isHurwitzStable_iff]
  simp_rw [charpoly_quasicrystalModeBlock_eq_cubicCharPoly]
  rw [cubicCharPoly_all_re_lt_zero_iff]
  have hrς : 0 < rho * ς := mul_pos hrho hς
  have hdiff : (-c₃) * (-c₁) - (c₁ * c₃ - c₂ ^ 2 / (rho * ς)) = c₂ ^ 2 / (rho * ς) := by ring
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have hpos : 0 < c₂ ^ 2 / (rho * ς) := by linarith
    have hc₂ : c₂ ≠ 0 := fun hc0 ↦ by simp [hc0] at hpos
    exact ⟨by linarith, hc₂, by linarith⟩
  · have hpos : 0 < c₂ ^ 2 / (rho * ς) := div_pos (sq_pos_of_ne_zero h2) hrς
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A negative constant term $c_1 c_3 - c_2^2 / (\rho \varsigma) < 0$ yields a strictly positive
real eigenvalue of `quasicrystalModeBlock`. -/
theorem quasicrystalModeBlock_exists_pos_root_of_neg_const {c₁ c₂ c₃ rho ς : ℝ}
    (hc : c₁ * c₃ - c₂ ^ 2 / (rho * ς) < 0) :
    ∃ r : ℝ, 0 < r ∧
      (r : ℂ) ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex := by
  set p₀ : ℝ := c₁ * c₃ - c₂ ^ 2 / (rho * ς)
  let R : ℝ := 1 + |-c₃| + |-c₁| + |p₀|
  have hR1 : 1 ≤ R := by linarith [abs_nonneg (-c₃), abs_nonneg (-c₁), abs_nonneg p₀]
  have hRpos : 0 < R := by linarith
  have h0 : (cubicCharPoly (-c₃) (-c₁) p₀).eval 0 < 0 := by rw [eval_cubicCharPoly]; simpa
  have hR : 0 < (cubicCharPoly (-c₃) (-c₁) p₀).eval R := by
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR2_1 : 1 ≤ R ^ 2 := by nlinarith
    have hb : |(-c₃) * R ^ 2 + (-c₁) * R + p₀| < R ^ 3 := by
      calc |(-c₃) * R ^ 2 + (-c₁) * R + p₀|
          ≤ |(-c₃) * R ^ 2 + (-c₁) * R| + |p₀| := abs_add_le _ _
        _ ≤ |(-c₃) * R ^ 2| + |(-c₁) * R| + |p₀| := by gcongr; exact abs_add_le _ _
        _ = |-c₃| * R ^ 2 + |-c₁| * R + |p₀| := by
            simp [abs_mul, abs_of_pos hRpos, abs_of_nonneg (sq_nonneg R)]
        _ ≤ |-c₃| * R ^ 2 + |-c₁| * R ^ 2 + |p₀| * R ^ 2 := by
            gcongr; nlinarith [abs_nonneg (-c₁), abs_nonneg p₀]
        _ = (|-c₃| + |-c₁| + |p₀|) * R ^ 2 := by ring
        _ < R * R ^ 2 := by nlinarith [sq_pos_of_pos hRpos]
        _ = R ^ 3 := by ring
    rw [eval_cubicCharPoly]; linarith [(abs_lt.mp hb).1]
  obtain ⟨r, ⟨hr0, _⟩, hr⟩ := cubicCharPoly_exists_real_root_in_Ioo_of_neg_pos hRpos h0 hR
  refine ⟨r, hr0, ?_⟩
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
    charpoly_quasicrystalModeBlock_eq_cubicCharPoly]
  rw [eval_cubicCharPoly] at hr
  rw [aeval_cubicCharPoly]
  exact_mod_cast hr

/-- Exact spectral stability criterion for `quasicrystalModeBlock` when $c_1 \le 0, c_3 < 0$, and
$\rho, \varsigma > 0$. -/
theorem quasicrystalModeBlock_isSpectrallyStable_iff {c₁ c₂ c₃ rho ς : ℝ} (hrho : 0 < rho)
    (hς : 0 < ς) (hc₁ : c₁ ≤ 0) (hc₃ : c₃ < 0) :
    IsSpectrallyStable (quasicrystalModeBlock c₁ c₂ c₃ rho ς) ↔
      c₂ ^ 2 / (rho * ς) ≤ c₁ * c₃ := by
  have hrς : 0 < rho * ς := mul_pos hrho hς
  rw [isSpectrallyStable_iff]
  constructor
  · intro h
    by_contra! hgt
    obtain ⟨r, hr_pos, hr_spec⟩ := quasicrystalModeBlock_exists_pos_root_of_neg_const
      (by linarith : c₁ * c₃ - c₂ ^ 2 / (rho * ς) < 0)
    have hle := h (r : ℂ) hr_spec
    simp only [Complex.ofReal_re] at hle
    linarith
  · intro hle z hz
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
      charpoly_quasicrystalModeBlock_eq_cubicCharPoly] at hz
    have hrouth : c₁ * c₃ - c₂ ^ 2 / (rho * ς) ≤ (-c₃) * (-c₁) := by
      have hnn : 0 ≤ c₂ ^ 2 / (rho * ς) := div_nonneg (sq_nonneg c₂) hrς.le
      linarith
    exact cubicCharPoly_all_re_le_zero_of_nonneg
      (by linarith) (by linarith) (by linarith) hrouth z hz

/-- Interval root localization on `(a, b)` for `quasicrystalModeBlock`. -/
theorem quasicrystalModeBlock_real_root_in_Ioo {c₁ c₂ c₃ rho ς a b : ℝ} (hab : a < b)
    (ha : a ^ 3 - c₃ * a ^ 2 - c₁ * a + (c₁ * c₃ - c₂ ^ 2 / (rho * ς)) < 0)
    (hb : 0 < b ^ 3 - c₃ * b ^ 2 - c₁ * b + (c₁ * c₃ - c₂ ^ 2 / (rho * ς))) :
    ∃ r ∈ Set.Ioo a b,
      (cubicCharPoly (-c₃) (-c₁) (c₁ * c₃ - c₂ ^ 2 / (rho * ς))).eval r = 0 ∧
      (r : ℂ) ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex := by
  have ha' : (cubicCharPoly (-c₃) (-c₁) (c₁ * c₃ - c₂ ^ 2 / (rho * ς))).eval a < 0 := by
    rw [eval_cubicCharPoly]; linarith
  have hb' : 0 < (cubicCharPoly (-c₃) (-c₁) (c₁ * c₃ - c₂ ^ 2 / (rho * ς))).eval b := by
    rw [eval_cubicCharPoly]; linarith
  obtain ⟨r, hr_mem, hr⟩ := cubicCharPoly_exists_real_root_in_Ioo_of_neg_pos hab ha' hb'
  refine ⟨r, hr_mem, hr, ?_⟩
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
    charpoly_quasicrystalModeBlock_eq_cubicCharPoly, aeval_cubicCharPoly]
  rw [eval_cubicCharPoly] at hr
  exact_mod_cast hr

/-- Quadratic deflation of `quasicrystalModeBlock` at a real root `r`, yielding the deflated
complex-conjugate pair when `B ^ 2 < 4 * C` where $B = r - c_3$ and $C = -c_1 + r (r - c_3)$. -/
theorem quasicrystalModeBlock_deflated_roots_of_real_root {c₁ c₂ c₃ rho ς r : ℝ}
    (hr : (cubicCharPoly (-c₃) (-c₁) (c₁ * c₃ - c₂ ^ 2 / (rho * ς))).eval r = 0) :
    let B : ℝ := r - c₃
    let C : ℝ := -c₁ + r * (r - c₃)
    (∀ z : ℂ, z ^ 2 + (B : ℂ) * z + (C : ℂ) = 0 →
      z ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex) ∧
    (B ^ 2 < 4 * C →
      let zPlus : ℂ := ⟨-B / 2, Real.sqrt (4 * C - B ^ 2) / 2⟩
      let zMinus : ℂ := ⟨-B / 2, -(Real.sqrt (4 * C - B ^ 2) / 2)⟩
      zPlus ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex ∧
      zMinus ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex) := by
  dsimp only
  set p₀ : ℝ := c₁ * c₃ - c₂ ^ 2 / (rho * ς)
  set B : ℝ := r - c₃
  set C : ℝ := -c₁ + r * (r - c₃)
  have hmem : ∀ z : ℂ, z ^ 2 + (B : ℂ) * z + (C : ℂ) = 0 →
      z ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex := by
    intro z hz
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
      charpoly_quasicrystalModeBlock_eq_cubicCharPoly,
      cubicCharPoly_factor (-c₃) (-c₁) p₀ r hr, map_mul, mul_eq_zero]
    right
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
    convert hz using 1
    simp only [B, C]; push_cast; ring
  refine ⟨hmem, fun hdisc ↦ ?_⟩
  have hnn : 0 ≤ 4 * C - B ^ 2 := by linarith
  have hs : Real.sqrt (4 * C - B ^ 2) ^ 2 = 4 * C - B ^ 2 := Real.sq_sqrt hnn
  have hsolve (s : ℝ) (hs_sq : s ^ 2 = 4 * C - B ^ 2) :
      (⟨-B / 2, s / 2⟩ : ℂ) ^ 2 + (B : ℂ) * (⟨-B / 2, s / 2⟩ : ℂ) + (C : ℂ) = 0 := by
    apply Complex.ext <;> rw [pow_two]
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re]
      nlinarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.zero_im]
      ring
  refine ⟨hmem _ (hsolve _ hs), hmem _ ?_⟩
  simpa [neg_div] using hsolve (-Real.sqrt (4 * C - B ^ 2)) (by rw [neg_sq]; exact hs)

/-! ### $9 \times 9$ Quasicrystal Hurwitz and Spectral Stability Thresholds -/

/-- Exact Hurwitz stability criterion for `waveMatrix9Complete`: independent of $\varsigma > 0$,
`waveMatrix9Complete` is Hurwitz stable iff $\chi \neq 0$, $\chi + \alpha \neq 0$,
$\chi^2 < \mu (\zeta + k_0 / k^2)$, and $(\alpha + \chi)^2 < (\lambda + 2\mu)(\zeta + \gamma +
k_0 / k^2)$. -/
theorem waveMatrix9Complete_isHurwitzStable_iff
    {lam mu zeta gamma chi alpha k0 rho ς k : ℝ} (hrho : 0 < rho) (hς : 0 < ς) (hk : k ≠ 0)
    (hzT : 0 < zeta + k0 / k ^ 2) (hzL : 0 < zeta + gamma + k0 / k ^ 2)
    {n : Vec3} (hn : ‖n‖ = 1) :
    (waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n).IsHurwitzStable ↔
      chi ≠ 0 ∧ chi + alpha ≠ 0 ∧ chi ^ 2 < mu * (zeta + k0 / k ^ 2) ∧
        (alpha + chi) ^ 2 < (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hk4 : 0 < k ^ 4 := by positivity
  have hk4rς : 0 < k ^ 4 / (rho * ς) := div_pos hk4 (mul_pos hrho hς)
  have hsplit := (waveMatrix9Complete_spectral_and_pseudospectrum_split
    lam mu zeta gamma chi alpha k0 rho ς k hn 1).2.2.2.1
  rw [hsplit, quasicrystalModeBlock_isHurwitzStable_iff hrho hς,
    quasicrystalModeBlock_isHurwitzStable_iff hrho hς]
  have hc3L : -(k ^ 2) * ((zeta + gamma + k0 / k ^ 2) / ς) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk2) (div_pos hzL hς)
  have hc3T : -(k ^ 2) * ((zeta + k0 / k ^ 2) / ς) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk2) (div_pos hzT hς)
  have hc2L : -(k ^ 2) * (chi + alpha) ≠ 0 ↔ chi + alpha ≠ 0 := by simp [hk2.ne']
  have hc2T : -(k ^ 2) * chi ≠ 0 ↔ chi ≠ 0 := by simp [hk2.ne']
  have hqL :
      (-(k ^ 2) * ((lam + 2 * mu) / rho)) * (-(k ^ 2) * ((zeta + gamma + k0 / k ^ 2) / ς)) -
        (-(k ^ 2) * (chi + alpha)) ^ 2 / (rho * ς) =
      (k ^ 4 / (rho * ς)) * ((lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) - (alpha + chi) ^ 2) := by
    ring
  have hqT :
      (-(k ^ 2) * (mu / rho)) * (-(k ^ 2) * ((zeta + k0 / k ^ 2) / ς)) -
        (-(k ^ 2) * chi) ^ 2 / (rho * ς) =
      (k ^ 4 / (rho * ς)) * (mu * (zeta + k0 / k ^ 2) - chi ^ 2) := by
    ring
  have hineqL :
      (-(k ^ 2) * (chi + alpha)) ^ 2 / (rho * ς) <
        (-(k ^ 2) * ((lam + 2 * mu) / rho)) * (-(k ^ 2) * ((zeta + gamma + k0 / k ^ 2) / ς)) ↔
      (alpha + chi) ^ 2 < (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) := by
    rw [← sub_pos, hqL, mul_pos_iff_of_pos_left hk4rς, sub_pos]
  have hineqT :
      (-(k ^ 2) * chi) ^ 2 / (rho * ς) <
        (-(k ^ 2) * (mu / rho)) * (-(k ^ 2) * ((zeta + k0 / k ^ 2) / ς)) ↔
      chi ^ 2 < mu * (zeta + k0 / k ^ 2) := by
    rw [← sub_pos, hqT, mul_pos_iff_of_pos_left hk4rς, sub_pos]
  rw [hc2L, hc2T, hineqL, hineqT]
  exact ⟨fun ⟨⟨_, hca, hL⟩, ⟨_, hc, hT⟩⟩ ↦ ⟨hc, hca, hT, hL⟩,
    fun ⟨hc, hca, hT, hL⟩ ↦ ⟨⟨hc3L, hca, hL⟩, ⟨hc3T, hc, hT⟩⟩⟩

/-- Exact Hurwitz stability criterion for `waveMatrix9Dissipative` ($k_0 = 0$). -/
theorem waveMatrix9Dissipative_isHurwitzStable_iff
    {lam mu zeta gamma chi alpha rho ς k : ℝ} (hrho : 0 < rho) (hς : 0 < ς) (hk : k ≠ 0)
    (hzeta : 0 < zeta) (hzg : 0 < zeta + gamma) {n : Vec3} (hn : ‖n‖ = 1) :
    (waveMatrix9Dissipative lam mu zeta gamma chi alpha rho ς k n).IsHurwitzStable ↔
      chi ≠ 0 ∧ chi + alpha ≠ 0 ∧ chi ^ 2 < mu * zeta ∧
        (alpha + chi) ^ 2 < (lam + 2 * mu) * (zeta + gamma) := by
  rw [← waveMatrix9Complete_zero]
  simpa only [zero_div, add_zero] using
    waveMatrix9Complete_isHurwitzStable_iff (k0 := 0) hrho hς hk
      (by simpa only [zero_div, add_zero] using hzeta)
      (by simpa only [zero_div, add_zero] using hzg) hn

/-- Exact spectral stability criterion for `waveMatrix9Complete` matching `waveMatrix6
(stiffnessConservative ...)`: stable iff $\chi^2 \le \mu(\zeta + k_0/k^2)$ and $(\alpha+\chi)^2
\le (\lambda+2\mu)(\zeta+\gamma+k_0/k^2)$, independently of $\varsigma > 0$. -/
theorem waveMatrix9Complete_isSpectrallyStable_iff
    {lam mu zeta gamma chi alpha k0 rho ς k : ℝ} (hrho : 0 < rho) (hς : 0 < ς) (hk : k ≠ 0)
    (hmu : 0 < mu) (hlam : 0 < lam + 2 * mu) (hzT : 0 < zeta + k0 / k ^ 2)
    (hzL : 0 < zeta + gamma + k0 / k ^ 2) {n : Vec3} (hn : ‖n‖ = 1) :
    IsSpectrallyStable (waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n) ↔
      chi ^ 2 ≤ mu * (zeta + k0 / k ^ 2) ∧
        (alpha + chi) ^ 2 ≤ (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hk4 : 0 < k ^ 4 := by positivity
  have hk4rς : 0 < k ^ 4 / (rho * ς) := div_pos hk4 (mul_pos hrho hς)
  have hsplit := waveMatrix9Complete_spectral_and_pseudospectrum_split
    lam mu zeta gamma chi alpha k0 rho ς k hn 1
  set M_L := quasicrystalModeBlock
    (-(k ^ 2) * ((lam + 2 * mu) / rho)) (-(k ^ 2) * (chi + alpha))
    (-(k ^ 2) * ((zeta + gamma + k0 / k ^ 2) / ς)) rho ς
  set M_T := quasicrystalModeBlock
    (-(k ^ 2) * (mu / rho)) (-(k ^ 2) * chi) (-(k ^ 2) * ((zeta + k0 / k ^ 2) / ς)) rho ς
  have hss : IsSpectrallyStable (waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n) ↔
      IsSpectrallyStable M_L ∧ IsSpectrallyStable M_T := by
    rw [isSpectrallyStable_iff_spectralAbscissa_nonpos,
      isSpectrallyStable_iff_spectralAbscissa_nonpos,
      isSpectrallyStable_iff_spectralAbscissa_nonpos, hsplit.2.2.1, max_le_iff]
  have hc1L : -(k ^ 2) * ((lam + 2 * mu) / rho) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk2.le) (div_nonneg hlam.le hrho.le)
  have hc1T : -(k ^ 2) * (mu / rho) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk2.le) (div_nonneg hmu.le hrho.le)
  have hc3L : -(k ^ 2) * ((zeta + gamma + k0 / k ^ 2) / ς) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk2) (div_pos hzL hς)
  have hc3T : -(k ^ 2) * ((zeta + k0 / k ^ 2) / ς) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk2) (div_pos hzT hς)
  rw [hss, quasicrystalModeBlock_isSpectrallyStable_iff hrho hς hc1L hc3L,
    quasicrystalModeBlock_isSpectrallyStable_iff hrho hς hc1T hc3T]
  have hqL :
      (-(k ^ 2) * ((lam + 2 * mu) / rho)) * (-(k ^ 2) * ((zeta + gamma + k0 / k ^ 2) / ς)) -
        (-(k ^ 2) * (chi + alpha)) ^ 2 / (rho * ς) =
      (k ^ 4 / (rho * ς)) * ((lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) - (alpha + chi) ^ 2) := by
    ring
  have hqT :
      (-(k ^ 2) * (mu / rho)) * (-(k ^ 2) * ((zeta + k0 / k ^ 2) / ς)) -
        (-(k ^ 2) * chi) ^ 2 / (rho * ς) =
      (k ^ 4 / (rho * ς)) * (mu * (zeta + k0 / k ^ 2) - chi ^ 2) := by
    ring
  have hineqL :
      (-(k ^ 2) * (chi + alpha)) ^ 2 / (rho * ς) ≤
        (-(k ^ 2) * ((lam + 2 * mu) / rho)) * (-(k ^ 2) * ((zeta + gamma + k0 / k ^ 2) / ς)) ↔
      (alpha + chi) ^ 2 ≤ (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) := by
    rw [← sub_nonneg, hqL, mul_nonneg_iff_of_pos_left hk4rς, sub_nonneg]
  have hineqT :
      (-(k ^ 2) * chi) ^ 2 / (rho * ς) ≤
        (-(k ^ 2) * (mu / rho)) * (-(k ^ 2) * ((zeta + k0 / k ^ 2) / ς)) ↔
      chi ^ 2 ≤ mu * (zeta + k0 / k ^ 2) := by
    rw [← sub_nonneg, hqT, mul_nonneg_iff_of_pos_left hk4rς, sub_nonneg]
  rw [hineqL, hineqT, and_comm]

/-- Exact spectral instability criterion for `waveMatrix9Complete`. -/
theorem waveMatrix9Complete_isSpectrallyUnstable_iff
    {lam mu zeta gamma chi alpha k0 rho ς k : ℝ} (hrho : 0 < rho) (hς : 0 < ς) (hk : k ≠ 0)
    (hmu : 0 < mu) (hlam : 0 < lam + 2 * mu) (hzT : 0 < zeta + k0 / k ^ 2)
    (hzL : 0 < zeta + gamma + k0 / k ^ 2) {n : Vec3} (hn : ‖n‖ = 1) :
    IsSpectrallyUnstable (waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n) ↔
      mu * (zeta + k0 / k ^ 2) < chi ^ 2 ∨
        (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) < (alpha + chi) ^ 2 := by
  rw [← not_isSpectrallyStable_iff,
    waveMatrix9Complete_isSpectrallyStable_iff hrho hς hk hmu hlam hzT hzL hn]
  simp only [not_and_or, not_le]

/-! ### High-Viscosity Asymptotics ($\varsigma = e^\phi \to +\infty$) and Spectral-Radius Bound -/

/-- As $\phi \to +\infty$ with $\varsigma = e^\phi$, the spectral abscissa of any Hurwitz-stable
`waveMatrix9Complete` converges to $0$ (correcting the spectral-radius confusion at
`MB_DLP_PMM.tex` line 1044). -/
theorem tendsto_spectralAbscissa_waveMatrix9Complete_phi_atTop
    {lam mu zeta gamma chi alpha k0 rho k : ℝ} (hrho : 0 < rho) (hk : k ≠ 0)
    (hzT : 0 < zeta + k0 / k ^ 2) (hzL : 0 < zeta + gamma + k0 / k ^ 2)
    {n : Vec3} (hn : ‖n‖ = 1) (hchi : chi ≠ 0) (hca : chi + alpha ≠ 0)
    (hT : chi ^ 2 < mu * (zeta + k0 / k ^ 2))
    (hL : (alpha + chi) ^ 2 < (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2)) :
    Tendsto
      (fun phi : ℝ ↦ (waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho
        (Real.exp phi) k n).spectralAbscissa)
      atTop (𝓝 0) := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hk4 : 0 < k ^ 4 := by positivity
  let d₃T : ℝ := -(k ^ 2) * (zeta + k0 / k ^ 2)
  let d₃L : ℝ := -(k ^ 2) * (zeta + gamma + k0 / k ^ 2)
  let dmin : ℝ := min d₃T d₃L
  have hlower (phi : ℝ) :
      dmin / Real.exp phi ≤ (waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho
        (Real.exp phi) k n).spectralAbscissa := by
    have hς : 0 < Real.exp phi := Real.exp_pos phi
    set M_T := quasicrystalModeBlock (-(k ^ 2) * (mu / rho)) (-(k ^ 2) * chi)
      (-(k ^ 2) * ((zeta + k0 / k ^ 2) / Real.exp phi)) rho (Real.exp phi)
    have hp₃ : 0 < -(-(k ^ 2) * ((zeta + k0 / k ^ 2) / Real.exp phi)) := by
      rw [neg_mul, neg_neg]; exact mul_pos hk2 (div_pos hzT hς)
    have hp₀ : 0 < (-(k ^ 2) * (mu / rho)) * (-(k ^ 2) * ((zeta + k0 / k ^ 2) / Real.exp phi)) -
        (-(k ^ 2) * chi) ^ 2 / (rho * Real.exp phi) := by
      have hid :
          (-(k ^ 2) * (mu / rho)) * (-(k ^ 2) * ((zeta + k0 / k ^ 2) / Real.exp phi)) -
            (-(k ^ 2) * chi) ^ 2 / (rho * Real.exp phi) =
          (k ^ 4 / (rho * Real.exp phi)) * (mu * (zeta + k0 / k ^ 2) - chi ^ 2) := by ring
      rw [hid]; exact mul_pos (div_pos hk4 (mul_pos hrho hς)) (sub_pos.mpr hT)
    have hrouth :
        (-(k ^ 2) * (mu / rho)) * (-(k ^ 2) * ((zeta + k0 / k ^ 2) / Real.exp phi)) -
            (-(k ^ 2) * chi) ^ 2 / (rho * Real.exp phi) <
          (-(-(k ^ 2) * ((zeta + k0 / k ^ 2) / Real.exp phi))) * (-(-(k ^ 2) * (mu / rho))) := by
      have hpos : 0 < (-(k ^ 2) * chi) ^ 2 / (rho * Real.exp phi) :=
        div_pos (sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk2.ne') hchi)) (mul_pos hrho hς)
      linarith
    obtain ⟨r, ⟨hr_gt, _⟩, hr⟩ := cubicCharPoly_exists_real_root_in_Ioo hp₃ hp₀ hrouth
    have hr_spec : (r : ℂ) ∈ spectrum ℂ M_T.toComplex := by
      rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
        charpoly_quasicrystalModeBlock_eq_cubicCharPoly, aeval_cubicCharPoly]
      rw [eval_cubicCharPoly] at hr
      exact_mod_cast hr
    have hsplit := waveMatrix9Complete_spectral_and_pseudospectrum_split
      lam mu zeta gamma chi alpha k0 rho (Real.exp phi) k hn 1
    have hre_le : r ≤ M_T.spectralAbscissa := by
      simpa only [Complex.ofReal_re] using Matrix.re_le_spectralAbscissa hr_spec
    have hm_le : M_T.spectralAbscissa ≤
        (waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho
          (Real.exp phi) k n).spectralAbscissa := by
      rw [hsplit.2.2.1]; exact le_max_right _ _
    have hd_le : dmin / Real.exp phi ≤ d₃T / Real.exp phi :=
      div_le_div_of_nonneg_right (min_le_left _ _) hς.le
    have hdt_eq : d₃T / Real.exp phi = -(-(-(k ^ 2) * ((zeta + k0 / k ^ 2) / Real.exp phi))) := by
      dsimp [d₃T]; ring
    linarith [hd_le, hdt_eq, hr_gt, hre_le, hm_le]
  have hupper (phi : ℝ) :
      (waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho (Real.exp phi) k n).spectralAbscissa ≤
        0 := by
    have hH := (waveMatrix9Complete_isHurwitzStable_iff hrho (Real.exp_pos phi) hk
      hzT hzL hn).mpr ⟨hchi, hca, hT, hL⟩
    exact ((Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero _).mp hH).le
  have hlim_lo : Tendsto (fun phi : ℝ ↦ dmin / Real.exp phi) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo tendsto_const_nhds hlower hupper

/-- Vieta lower bound on eigenvalues of `quasicrystalModeBlock`: whenever $c_1 < 0$, the modal
block has an eigenvalue $z$ with $\sqrt{-c_1 / 3} \le \|z\|$. -/
theorem quasicrystalModeBlock_exists_mem_spectrum_norm_ge {c₁ c₂ c₃ rho ς : ℝ} (hc₁ : c₁ < 0) :
    ∃ z ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex,
      Real.sqrt (-c₁ / 3) ≤ ‖z‖ := by
  set p₃ : ℝ := -c₃
  set p₁ : ℝ := -c₁
  set p₀ : ℝ := c₁ * c₃ - c₂ ^ 2 / (rho * ς)
  obtain ⟨r, hr⟩ := cubicCharPoly_exists_real_root p₃ p₁ p₀
  set B : ℝ := p₃ + r
  set C : ℝ := p₁ + r * (p₃ + r)
  let D : ℝ := B ^ 2 - 4 * C
  have hex_quad : ∃ w : ℂ, w ^ 2 + (B : ℂ) * w + (C : ℂ) = 0 := by
    by_cases hD : 0 ≤ D
    · let x : ℝ := (-B + Real.sqrt D) / 2
      refine ⟨(x : ℂ), ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, Complex.zero_re, ← Complex.ofReal_pow]
        have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
        dsimp [x, D] at *; nlinarith
      · simp [← Complex.ofReal_pow]
    · push Not at hD
      refine ⟨⟨-B / 2, Real.sqrt (-D) / 2⟩, ?_⟩
      have hs : Real.sqrt (-D) ^ 2 = -D := Real.sq_sqrt (neg_pos.mpr hD).le
      apply Complex.ext <;> rw [pow_two]
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re]
        dsimp [D] at hs; nlinarith
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero, Complex.zero_im]
        ring
  obtain ⟨w, hw⟩ := hex_quad
  let w' : ℂ := -(B : ℂ) - w
  have hw' : w' ^ 2 + (B : ℂ) * w' + (C : ℂ) = 0 := by
    dsimp [w']; linear_combination hw
  have hmem_r : (r : ℂ) ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex := by
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
      charpoly_quasicrystalModeBlock_eq_cubicCharPoly, aeval_cubicCharPoly]
    rw [eval_cubicCharPoly] at hr; exact_mod_cast hr
  have hmem_q (u : ℂ) (hu : u ^ 2 + (B : ℂ) * u + (C : ℂ) = 0) :
      u ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex := by
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
      charpoly_quasicrystalModeBlock_eq_cubicCharPoly,
      cubicCharPoly_factor p₃ p₁ p₀ r hr, map_mul, mul_eq_zero]
    right
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
    simpa [B, C, add_assoc] using hu
  have hmem_w : w ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex := hmem_q w hw
  have hmem_w' : w' ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex := hmem_q w' hw'
  have hww' : w * w' = (C : ℂ) := by dsimp [w']; linear_combination -hw
  have hvieta : (r : ℂ) * w + w * w' + w' * (r : ℂ) = (p₁ : ℂ) := by
    rw [hww']; dsimp [w', C, B]; push_cast; ring
  have hnorm_sum : p₁ ≤ ‖(r : ℂ)‖ * ‖w‖ + ‖w‖ * ‖w'‖ + ‖w'‖ * ‖(r : ℂ)‖ := by
    have hp₁_nn : 0 ≤ p₁ := by dsimp [p₁]; linarith
    have h1 : ‖(p₁ : ℂ)‖ = p₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hp₁_nn]
    rw [← h1, ← hvieta]
    calc ‖(r : ℂ) * w + w * w' + w' * (r : ℂ)‖
        ≤ ‖(r : ℂ) * w + w * w'‖ + ‖w' * (r : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(r : ℂ) * w‖ + ‖w * w'‖ + ‖w' * (r : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖(r : ℂ)‖ * ‖w‖ + ‖w‖ * ‖w'‖ + ‖w'‖ * ‖(r : ℂ)‖ := by simp only [norm_mul]
  let M : ℝ := max ‖(r : ℂ)‖ (max ‖w‖ ‖w'‖)
  have hM3 : p₁ ≤ 3 * M ^ 2 := by
    have hrM : ‖(r : ℂ)‖ ≤ M := le_max_left _ _
    have hwM : ‖w‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hw'M : ‖w'‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith [norm_nonneg (r : ℂ), norm_nonneg w, norm_nonneg w']
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (r : ℂ)) (le_max_left _ _)
  have hsqrt : Real.sqrt (-c₁ / 3) ≤ M := by
    rw [← Real.sqrt_sq hM_nn]
    exact Real.sqrt_le_sqrt (by dsimp [p₁] at hM3; linarith)
  rcases le_total ‖(r : ℂ)‖ (max ‖w‖ ‖w'‖) with hrm | hrm
  · rcases le_total ‖w‖ ‖w'‖ with hww | hww
    · refine ⟨w', hmem_w', hsqrt.trans ?_⟩
      simp only [M, max_eq_right hrm, max_eq_right hww, le_refl]
    · refine ⟨w, hmem_w, hsqrt.trans ?_⟩
      simp only [M, max_eq_right hrm, max_eq_left hww, le_refl]
  · refine ⟨(r : ℂ), hmem_r, hsqrt.trans ?_⟩
    simp only [M, max_eq_left hrm, le_refl]

end Papers.arxiv_2410_20570

end
