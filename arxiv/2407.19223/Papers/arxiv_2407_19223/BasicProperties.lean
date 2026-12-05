module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iaroslav V. Blagouchine, "On a
   generalization of Watson's trigonometric sum (on Dowker's sum of order one half)",
   arXiv:2407.19223, https://arxiv.org/abs/2407.19223, DOI:
   https://doi.org/10.5281/zenodo.15091086. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19223.Defs
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.FermiDiracMoments
import PaperLib.Analysis.SpecialFunctions.GaussDigamma
import PaperLib.NumberTheory.GaussSum.CotangentSum

/-!
# Basic Properties, Pólya–Vinogradov Series, and Digamma Identities for Generalized Watson Sums

This module formalizes the identities and inequalities in Section I and Section II of Blagouchine
(2024/2025) on generalized Watson trigonometric sums $C_n(\nu)$ and $C_n$:

1. **Euler's shifted and unshifted cosecant-square sums and odd sine-cosecant vanishing**:
   $\sum_{l=0}^{n-1} \csc^2(\theta + \pi l / n) = n^2 \csc^2(n\theta)$,
   $\sum_{l=1}^{n-1} \csc^2(\pi l / n) = (n^2 - 1) / 3$, and
   $\sum_{l=1}^{n-1} \sin(2\pi\nu l / n)\csc(\pi l / n) = 0$.
2. **Fourier cosine expansion of $|\sin x|$ and the Pólya–Vinogradov series**:
   $|\sin x| = \frac{2}{\pi} - \frac{4}{\pi}\sum_{r=1}^\infty \frac{\cos(2rx)}{4r^2 - 1}$ for all
   $x \in \mathbb{R}$, yielding
   $f(n, k) = \frac{2 S_n}{\pi} - \frac{4}{\pi}\sum_{r=1}^\infty \frac{C_n(rk)}{4r^2 - 1}$.
3. **Cotangent first-difference recurrences, telescoping differences, and extremal bounds**:
   $C_n(\nu + 1) = C_n(\nu) - 2\cot((2\nu + 1)\pi / (2n))$, multi-step shifts, duplication,
   $-C_{2n} \le C_{2n}(\nu)$, $0 < C_{2n}$ ($n \ge 1$), the $n = 1$ boundary equality $C_2 = S_2$,
   and the sharp strict bound $C_{2n} < S_{2n}$ for $n \ge 2$.
4. **Finite orthogonality, Parseval, and first-moment sums** for $C_n(\nu)$ over
   $\nu \in \{1, \dots, n - 1\}$.
5. **Digamma, log-Gamma, and cosecant-power product summation formulas** connecting $C_n(\nu)$ and
   $S_n$ to $\psi(\nu / n)$, $\log\Gamma(\nu / n)$, and
   $\prod_{\nu=1}^{n-1} (\csc(\pi\nu / n))^{\csc(\pi\nu / n)}$.

## Main declarations

* `sum_csc_sq_add_pi_mul_div`, `sum_csc_sq_pi_mul_div`,
  `sum_sin_two_pi_mul_csc_eq_zero`: Euler cosecant-square identities and odd
  sine-cosecant vanishing.
* `hasSum_fourier_abs_sin`, `hasSum_polyaVinogradovTrigSum`,
  `polyaVinogradovTrigSum_eq_tsum`: Fourier cosine series of $|\sin x|$ and infinite
  series expansion of $f(n, k)$ in terms of $S_n$ and $C_n(rk)$.
* `genWatsonSum_add_one`, `genWatsonSum_add_nat`,
  `genWatsonSum_eq_watsonSum_sub_two_sum_cot`,
  `genWatsonSum_add_comm_cot`, `genWatsonSum_two_mul`,
  `genWatsonSum_sub_genWatsonSum_of_le`,
  `genWatsonSum_sub_genWatsonSum`: cotangent shift, duplication, and difference
  identities.
* `neg_altWatsonSum_le_genWatsonSum`, `altWatsonSum_two_mul_pos`,
  `altWatsonSum_two_eq_watsonSum_two`,
  `not_altWatsonSum_two_mul_lt_watsonSum_all`,
  `altWatsonSum_two_mul_le_watsonSum`,
  `altWatsonSum_two_mul_lt_watsonSum`: lower bound $-C_{2n} \le C_{2n}(\nu)$,
  positivity $0 < C_{2n}$, boundary witness $C_2 = S_2$, and strict upper bound $C_{2n} < S_{2n}$
  for $n \ge 2$.
* `sum_genWatsonSum_Icc`, `sum_genWatsonSum_mul_cos`,
  `sum_genWatsonSum_sq_Icc`, `sum_genWatsonSum_mul_sin`,
  `sum_genWatsonSum_mul_cot`, `sum_mul_genWatsonSum`: finite moments and
  Fourier-cosine/sine/cotangent sums of $C_n(\nu)$.
* `sum_genWatsonSum_mul_log_sin`,
  `sum_digamma_div_mul_csc_eq_log_csc`,
  `sum_genWatsonSum_mul_log_Gamma`,
  `sum_digamma_div_mul_csc_eq_log_Gamma`,
  `sum_genWatsonSum_mul_digamma`,
  `sum_digamma_mul_genWatsonSum_eq_log_prod`: digamma, log-Gamma, and cosecant-product
  identities.

## Source correspondence

* `article.tex`:
  - `\label{89ybwetv3}`: `sum_csc_sq_add_pi_mul_div`.
  - `\label{89ybwetv3b}`: `sum_csc_sq_pi_mul_div`.
  - `\label{984ycbn492v2}`: `sum_sin_two_pi_mul_csc_eq_zero`.
  - `\label{08undx3409}`: `hasSum_fourier_abs_sin`,
    `hasSum_polyaVinogradovTrigSum`,
    `polyaVinogradovTrigSum_eq_tsum`.
  - `\label{98743cb38}`: `neg_altWatsonSum_le_genWatsonSum`,
    `altWatsonSum_two_mul_pos`, `altWatsonSum_two_eq_watsonSum_two`,
    `not_altWatsonSum_two_mul_lt_watsonSum_all`,
    `altWatsonSum_two_mul_le_watsonSum`,
    `altWatsonSum_two_mul_lt_watsonSum`.
  - `\label{3984ycbf34y}`: `genWatsonSum_add_one`.
  - `\label{jkhbwc8qfc032}`: `genWatsonSum_add_nat`,
    `genWatsonSum_eq_watsonSum_sub_two_sum_cot`.
  - `\label{834cn384d3f}`: `genWatsonSum_add_comm_cot`.
  - `\label{iwehnc83}`: `genWatsonSum_two_mul`.
  - `\label{iercrwev}`: `genWatsonSum_sub_genWatsonSum_of_le`,
    `genWatsonSum_sub_genWatsonSum`.
  - `\label{4938cn349y}`: `sum_genWatsonSum_Icc`,
    `sum_genWatsonSum_sq_Icc`.
  - `\label{4ouedy2}`: `sum_genWatsonSum_mul_cos`,
    `sum_genWatsonSum_mul_sin`.
  - `\label{4ouedy}`: `sum_genWatsonSum_mul_cot`,
    `sum_mul_genWatsonSum`.
  - `\label{iwytb877}`, `\label{i845nu8}`: `sum_genWatsonSum_mul_log_sin`,
    `sum_digamma_div_mul_csc_eq_log_csc`.
  - `\label{iiytb8t3}`, `\label{iierwtgv}`: `sum_genWatsonSum_mul_log_Gamma`,
    `sum_digamma_div_mul_csc_eq_log_Gamma`.
  - `\label{i56vg23543}`, `\label{45g34g}`: `sum_genWatsonSum_mul_digamma`,
    `sum_digamma_mul_genWatsonSum_eq_log_prod`.

## Formalization Notes

* Equation `\eqref{98743cb38}` states $0 < C_{2n} < S_{2n}$ without excluding $n = 1$. At $n = 1$,
  $C_2 = \csc(\pi / 2) = 1 = S_2$ (`altWatsonSum_two_eq_watsonSum_two`,
  `not_altWatsonSum_two_mul_lt_watsonSum_all`). For all $n \ge 1$, the non-strict
  bound $C_{2n} \le S_{2n}$ holds (`altWatsonSum_two_mul_le_watsonSum`), and for all
  $n \ge 2$, the strict inequality $C_{2n} < S_{2n}$ holds
  (`altWatsonSum_two_mul_lt_watsonSum`) since $S_{2n} - C_{2n} = 2 S_n > 0$.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2407_19223

/-! ### Euler cosecant-square identities and odd sine-cosecant vanishing -/

private lemma sin_shift_pi_div_ne_zero {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : Real.sin ((n : ℝ) * θ) ≠ 0) (l : ℕ) :
    Real.sin (θ + Real.pi * (l : ℝ) / (n : ℝ)) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * θ = (((n : ℤ) * m - (l : ℤ) : ℤ) : ℝ) * Real.pi := by
    have h1 := congrArg ((n : ℝ) * ·) hm
    field_simp [hnR] at h1
    push_cast
    linarith
  exact hθ (hmul ▸ Real.sin_int_mul_pi _)

private lemma sum_cot_add_pi_mul_div {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : Real.sin ((n : ℝ) * θ) ≠ 0) :
    ∑ l ∈ Finset.range n, Real.cot (θ + Real.pi * (l : ℝ) / (n : ℝ)) =
      (n : ℝ) * Real.cot ((n : ℝ) * θ) := by
  have hn0 : 0 < n := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  let w : ℂ := Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hw : w ^ n ≠ 1 := by
    intro h1
    dsimp only [w] at h1
    rw [← Complex.exp_nat_mul] at h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    push_cast at hm
    have hC : 2 * (n : ℂ) * (θ : ℂ) = 2 * (m : ℂ) * (Real.pi : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hm)
    have hR : 2 * (n : ℝ) * θ = 2 * (m : ℝ) * Real.pi := by exact_mod_cast hC
    exact hθ (by rw [show (n : ℝ) * θ = (m : ℝ) * Real.pi by linarith, Real.sin_int_mul_pi])
  have hcay := GaussSum.sum_cayley_primitiveRoot hn0 hζ hw
  have hterm : ∀ l ∈ Finset.range n,
      (ζ ^ l * w + 1) / (ζ ^ l * w - 1) =
        -Complex.I * (Real.cot (θ + Real.pi * (l : ℝ) / (n : ℝ)) : ℂ) := fun l _ ↦ by
    have hζw : ζ ^ l * w =
        Complex.exp (((2 * (θ + Real.pi * (l : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ζ, w]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have harg : (2 * (θ + Real.pi * (l : ℝ) / (n : ℝ))) / 2 =
        θ + Real.pi * (l : ℝ) / (n : ℝ) := by ring
    have hsin : Real.sin ((2 * (θ + Real.pi * (l : ℝ) / (n : ℝ))) / 2) ≠ 0 := by
      rw [harg]; exact sin_shift_pi_div_ne_zero hn hθ l
    rw [hζw, GaussSum.exp_add_one_div_exp_sub_one_eq_neg_I_mul_cot hsin, harg]
  have hrhs : (w ^ n + 1) / (w ^ n - 1) = -Complex.I * (Real.cot ((n : ℝ) * θ) : ℂ) := by
    have hwn : w ^ n = Complex.exp (((2 * ((n : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have harg : (2 * ((n : ℝ) * θ)) / 2 = (n : ℝ) * θ := by ring
    have hsin : Real.sin ((2 * ((n : ℝ) * θ)) / 2) ≠ 0 := by rwa [harg]
    rw [hwn, GaussSum.exp_add_one_div_exp_sub_one_eq_neg_I_mul_cot hsin, harg]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_div_assoc, hrhs] at hcay
  have hcancel : (∑ x ∈ Finset.range n, (Real.cot (θ + Real.pi * (x : ℝ) / (n : ℝ)) : ℂ)) =
      (n : ℂ) * (Real.cot ((n : ℝ) * θ) : ℂ) :=
    mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) (by linear_combination hcay)
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hcancel)

private lemma hasDerivAt_cot {φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    HasDerivAt Real.cot (-(Real.sin φ ^ 2)⁻¹) φ := by
  refine (((Real.hasDerivAt_cos φ).div (Real.hasDerivAt_sin φ) hφ).congr_of_eventuallyEq
    (Eventually.of_forall fun ψ ↦ by simp [Real.cot_eq_cos_div_sin])).congr_deriv ?_
  field_simp [hφ]; linear_combination -Real.cos_sq_add_sin_sq φ

/-- **Euler's shifted cosecant-square summation formula**: for `n ≥ 1` and `θ : ℝ` with
`sin (n * θ) ≠ 0`,
`∑_{l=0}^{n-1} csc² (θ + π l / n) = n² csc² (n θ)`. -/
theorem sum_csc_sq_add_pi_mul_div {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : Real.sin ((n : ℝ) * θ) ≠ 0) :
    ∑ l ∈ Finset.range n, (Real.sin (θ + Real.pi * (l : ℝ) / (n : ℝ)) ^ 2)⁻¹ =
      (n : ℝ) ^ 2 * (Real.sin ((n : ℝ) * θ) ^ 2)⁻¹ := by
  let U : Set ℝ := {ψ : ℝ | Real.sin ((n : ℝ) * ψ) ≠ 0}
  have hopen : IsOpen U :=
    isOpen_compl_singleton.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hev : (fun ψ : ℝ ↦ ∑ l ∈ Finset.range n, Real.cot (ψ + Real.pi * (l : ℝ) / (n : ℝ))) =ᶠ[𝓝 θ]
      fun ψ : ℝ ↦ (n : ℝ) * Real.cot ((n : ℝ) * ψ) := by
    filter_upwards [hopen.mem_nhds hθ] with ψ hψ using sum_cot_add_pi_mul_div hn hψ
  have hd_lhs : HasDerivAt
      (fun ψ : ℝ ↦ ∑ l ∈ Finset.range n, Real.cot (ψ + Real.pi * (l : ℝ) / (n : ℝ)))
      (∑ l ∈ Finset.range n, -(Real.sin (θ + Real.pi * (l : ℝ) / (n : ℝ)) ^ 2)⁻¹) θ := by
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    have hd1 : HasDerivAt (fun ψ : ℝ ↦ ψ + Real.pi * (l : ℝ) / (n : ℝ)) 1 θ := by
      simpa using (hasDerivAt_id θ).add_const (Real.pi * (l : ℝ) / (n : ℝ))
    exact ((hasDerivAt_cot (sin_shift_pi_div_ne_zero hn hθ l)).comp θ hd1).congr_deriv
      (mul_one _)
  have hd_rhs : HasDerivAt (fun ψ : ℝ ↦ (n : ℝ) * Real.cot ((n : ℝ) * ψ))
      (-((n : ℝ) ^ 2 * (Real.sin ((n : ℝ) * θ) ^ 2)⁻¹)) θ := by
    have hd1 : HasDerivAt (fun ψ : ℝ ↦ (n : ℝ) * ψ) (n : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
    exact (((hasDerivAt_cot hθ).comp θ hd1).const_mul (n : ℝ)).congr_deriv (by ring)
  have heq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  rw [Finset.sum_neg_distrib] at heq
  linarith

/-- **Euler's cosecant-square sum**: for `n ≥ 1`,
`∑_{l=1}^{n-1} csc² (π l / n) = (n² - 1) / 3`. -/
theorem sum_csc_sq_pi_mul_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ l ∈ Finset.Icc 1 (n - 1), (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) ^ 2)⁻¹ =
      ((n : ℝ) ^ 2 - 1) / 3 := by
  have hterm : ∀ l ∈ Finset.Icc 1 (n - 1),
      (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) ^ 2)⁻¹ =
        1 + Real.cot (Real.pi * (l : ℝ) / (n : ℝ)) ^ 2 := fun l hl ↦ by
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    have hsin : Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) ≠ 0 := (sin_pi_mul_div_pos hl1 hln).ne'
    rw [Real.cot_eq_cos_div_sin, div_pow]
    field_simp [hsin]
    linear_combination -Real.sin_sq_add_cos_sq (Real.pi * (l : ℝ) / (n : ℝ))
  have hset : Finset.Icc 1 (n - 1) = Finset.Ioo 0 n := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show n - 1 + 1 - 1 = n - 1 by omega, nsmul_one, Nat.cast_sub hn, Nat.cast_one, hset,
    GaussSum.sum_cot_sq_Ioo (by omega : 0 < n)]
  ring

private lemma sum_Icc_sub_reflect (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (n - 1), f (n - k) = ∑ k ∈ Finset.Icc 1 (n - 1), f k := by
  refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · obtain ⟨_, h1⟩ := Finset.mem_Icc.mp hk₁
    obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hk₂
    omega
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma sum_Icc_eq_zero_of_sub_neg (n : ℕ) {f : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.Icc 1 (n - 1), f (n - k) = -f k) :
    ∑ k ∈ Finset.Icc 1 (n - 1), f k = 0 := by
  have h : ∑ k ∈ Finset.Icc 1 (n - 1), f k = -∑ k ∈ Finset.Icc 1 (n - 1), f k := by
    conv_lhs => rw [← sum_Icc_sub_reflect]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hf
  linarith

/-- Odd sine-cosecant vanishing identity `∑_{l=1}^{n-1} sin (2 π ν l / n) csc (π l / n) = 0` for
all `n : ℕ` and `ν : ℤ`. -/
theorem sum_sin_two_pi_mul_csc_eq_zero (n : ℕ) (ν : ℤ) :
    ∑ l ∈ Finset.Icc 1 (n - 1),
      Real.sin (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
        (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ = 0 := by
  refine sum_Icc_eq_zero_of_sub_neg n fun l hl ↦ ?_
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : l ≤ n := by omega
  rw [Nat.cast_sub hle,
    show 2 * Real.pi * (ν : ℝ) * ((n : ℝ) - (l : ℝ)) / (n : ℝ) =
      -(2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) + (ν : ℝ) * (2 * Real.pi) by
      field_simp [hnR]; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_neg,
    show Real.pi * ((n : ℝ) - (l : ℝ)) / (n : ℝ) =
      Real.pi - Real.pi * (l : ℝ) / (n : ℝ) by field_simp [hnR],
    Real.sin_pi_sub, neg_mul]

/-! ### Fourier cosine series of `|sin x|` and the Pólya–Vinogradov series -/

private lemma hasSum_inv_four_mul_sq_sub_one :
    HasSum (fun r : ℕ ↦ 1 / (4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1)) (1 / 2) := by
  have hnonneg (r : ℕ) : 0 ≤ 1 / (4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1) := by
    have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    exact div_nonneg zero_le_one (by nlinarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart (M : ℕ) :
      (∑ r ∈ Finset.range M, 1 / (4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1)) =
        (1 / 2 : ℝ) * (1 - 1 / (2 * (M : ℝ) + 1)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 2 * ((M + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have h3 : 4 * ((M + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by
        have : (4 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2 - 1 =
            (2 * (M : ℝ) + 1) * (2 * ((M + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
        rw [this]; exact mul_ne_zero h1 h2
      push_cast at h2 h3 ⊢
      field_simp [h1, h2, h3]; ring
  simp_rw [hpart]
  have hinv : Tendsto (fun M : ℕ ↦ 1 / (2 * (M : ℝ) + 1)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ)
        (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlin
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul (1 / 2 : ℝ)

private lemma partial_sum_cos_div_four_sq_sub_one (M : ℕ) (x : ℝ) :
    (∑ r ∈ Finset.range M,
        Real.cos (2 * ((r + 1 : ℕ) : ℝ) * x) / (4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1)) =
      1 / 2 - Real.sin x *
          (∑ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * x) / (2 * (j : ℝ) + 1)) -
        Real.cos (2 * (M : ℝ) * x) / (2 * (2 * (M : ℝ) + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, mul_add (Real.sin x)]
    have h1 : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * ((M + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h3 : 4 * ((M + 1 : ℕ) : ℝ) ^ 2 - 1 =
        (2 * (M : ℝ) + 1) * (2 * ((M + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
    have htrig : Real.cos (2 * (M : ℝ) * x) - 2 * Real.sin x * Real.sin ((2 * (M : ℝ) + 1) * x) =
        Real.cos (2 * ((M + 1 : ℕ) : ℝ) * x) := by
      have hc := Real.cos_sub_cos (2 * ((M + 1 : ℕ) : ℝ) * x) (2 * (M : ℝ) * x)
      rw [show (2 * ((M + 1 : ℕ) : ℝ) * x + 2 * (M : ℝ) * x) / 2 =
            (2 * (M : ℝ) + 1) * x by push_cast; ring,
        show (2 * ((M + 1 : ℕ) : ℝ) * x - 2 * (M : ℝ) * x) / 2 = x by push_cast; ring] at hc
      linarith
    have hstep :
        Real.cos (2 * ((M + 1 : ℕ) : ℝ) * x) / (4 * ((M + 1 : ℕ) : ℝ) ^ 2 - 1) +
            Real.cos (2 * ((M + 1 : ℕ) : ℝ) * x) / (2 * (2 * ((M + 1 : ℕ) : ℝ) + 1)) =
          Real.cos (2 * (M : ℝ) * x) / (2 * (2 * (M : ℝ) + 1)) -
            Real.sin x * (Real.sin ((2 * (M : ℝ) + 1) * x) / (2 * (M : ℝ) + 1)) := by
      rw [h3, ← htrig]
      field_simp [h1, h2]
      push_cast
      ring
    linarith

private lemma tendsto_sum_odd_sin_div {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    Tendsto (fun M : ℕ ↦
        ∑ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * x) / (2 * (j : ℝ) + 1))
      atTop (𝓝 (Real.pi / 4)) := by
  have hx2pi : x < 2 * Real.pi := by linarith [Real.pi_pos]
  have hpx0 : 0 < Real.pi - x := sub_pos.mpr hxpi
  have hpx2pi : Real.pi - x < 2 * Real.pi := by linarith [Real.pi_pos]
  have ht1 := (Real.tendsto_sum_sin_div_succ hx0 hx2pi).comp
    (Filter.Tendsto.const_mul_atTop' (by decide : 0 < 2) tendsto_id)
  have ht2 := (Real.tendsto_sum_sin_div_succ hpx0 hpx2pi).comp
    (Filter.Tendsto.const_mul_atTop' (by decide : 0 < 2) tendsto_id)
  have hcomb := (ht1.add ht2).div_const 2
  have hpair (M : ℕ) :
      ((∑ k ∈ Finset.range (2 * M), Real.sin ((k + 1 : ℝ) * x) / ((k : ℝ) + 1)) +
        ∑ k ∈ Finset.range (2 * M), Real.sin ((k + 1 : ℝ) * (Real.pi - x)) / ((k : ℝ) + 1)) / 2 =
        ∑ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * x) / (2 * (j : ℝ) + 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hodd_sin : Real.sin ((((2 * M : ℕ) : ℝ) + 1) * (Real.pi - x)) =
          Real.sin ((((2 * M : ℕ) : ℝ) + 1) * x) := by
        rw [show (((2 * M : ℕ) : ℝ) + 1) * (Real.pi - x) =
            (Real.pi - (((2 * M : ℕ) : ℝ) + 1) * x) + (M : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
      have heven_sin : Real.sin ((((2 * M + 1 : ℕ) : ℝ) + 1) * (Real.pi - x)) =
          -Real.sin ((((2 * M + 1 : ℕ) : ℝ) + 1) * x) := by
        rw [show (((2 * M + 1 : ℕ) : ℝ) + 1) * (Real.pi - x) =
            -((((2 * M + 1 : ℕ) : ℝ) + 1) * x) + ((M + 1 : ℕ) : ℝ) * (2 * Real.pi) by
            push_cast; ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_neg]
      rw [hodd_sin, heven_sin, neg_div]
      push_cast at ih ⊢
      linarith
  rw [show ((Real.pi - x) / 2 + (Real.pi - (Real.pi - x)) / 2) / 2 = Real.pi / 4 by ring] at hcomb
  exact hcomb.congr fun M ↦ by dsimp only [Function.comp_apply, id_eq]; exact hpair M

/-- **Fourier cosine series of `|sin x|`** on `ℝ`:
`∑'_{r=0}^∞ (4 / π) cos (2 (r + 1) x) / (4 (r + 1)² - 1) = 2 / π - |sin x|`. -/
theorem hasSum_fourier_abs_sin (x : ℝ) :
    HasSum
      (fun r : ℕ ↦
        (4 / Real.pi) * Real.cos (2 * ((r + 1 : ℕ) : ℝ) * x) /
          (4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1))
      (2 / Real.pi - |Real.sin x|) := by
  let k : ℤ := ⌊x / Real.pi⌋
  let y : ℝ := x - (k : ℝ) * Real.pi
  have hy0 : 0 ≤ y := by
    have hfl : (k : ℝ) ≤ x / Real.pi := Int.floor_le (x / Real.pi)
    have := mul_le_mul_of_nonneg_right hfl Real.pi_pos.le
    rw [div_mul_cancel₀ _ Real.pi_ne_zero] at this
    dsimp only [y]; linarith
  have hypi : y < Real.pi := by
    have hfl : x / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one (x / Real.pi)
    have := mul_lt_mul_of_pos_right hfl Real.pi_pos
    rw [div_mul_cancel₀ _ Real.pi_ne_zero, add_mul, one_mul] at this
    dsimp only [y]; linarith
  have hcos_eq (r : ℕ) : Real.cos (2 * ((r + 1 : ℕ) : ℝ) * x) =
      Real.cos (2 * ((r + 1 : ℕ) : ℝ) * y) := by
    rw [show x = y + (k : ℝ) * Real.pi by dsimp only [y]; ring,
      show 2 * ((r + 1 : ℕ) : ℝ) * (y + (k : ℝ) * Real.pi) =
        2 * ((r + 1 : ℕ) : ℝ) * y + ((((r + 1 : ℕ) : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hsin_eq : |Real.sin x| = |Real.sin y| := by
    rw [show x = y + (k : ℝ) * Real.pi by dsimp only [y]; ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  simp_rw [hcos_eq, hsin_eq]
  rcases eq_or_lt_of_le hy0 with hy_eq0 | hy_pos
  · rw [← hy_eq0, Real.sin_zero, abs_zero, sub_zero,
      show (2 : ℝ) / Real.pi = (4 / Real.pi) * (1 / 2) by ring]
    exact (hasSum_inv_four_mul_sq_sub_one.mul_left (4 / Real.pi)).congr_fun fun r ↦ by
      rw [mul_zero, Real.cos_zero, mul_one, mul_one_div]
  · have hsum : Summable (fun r : ℕ ↦
        (4 / Real.pi) * Real.cos (2 * ((r + 1 : ℕ) : ℝ) * y) /
          (4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
      refine Summable.of_norm_bounded
        (hasSum_inv_four_mul_sq_sub_one.summable.mul_left (4 / Real.pi)) fun r ↦ ?_
      have hden : 0 < 4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1 := by
        have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        nlinarith
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (div_pos (by positivity) Real.pi_pos),
        abs_of_pos hden, mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) hden.le
    rw [hsum.hasSum_iff_tendsto_nat, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hy_pos hypi)]
    have htail : Tendsto
        (fun M : ℕ ↦ Real.cos (2 * (M : ℝ) * y) / (2 * (2 * (M : ℝ) + 1))) atTop (𝓝 0) := by
      have hmaj : Tendsto (fun M : ℕ ↦ 1 / (2 * (2 * (M : ℝ) + 1))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun M : ℕ ↦ 2 * (2 * (M : ℝ) + 1)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop zero_lt_two
            (tendsto_atTop_add_const_right atTop (1 : ℝ)
              (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop))
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlin
      refine squeeze_zero_norm (fun M ↦ ?_) hmaj
      have hd : 0 < 2 * (2 * (M : ℝ) + 1) := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hd]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hd.le
    have hcore := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((tendsto_sum_odd_sin_div hy_pos hypi).const_mul (Real.sin y))).sub htail).const_mul
      (4 / Real.pi)
    rw [show (4 / Real.pi) * (1 / 2 - Real.sin y * (Real.pi / 4) - 0) =
        2 / Real.pi - Real.sin y by field_simp [Real.pi_ne_zero]; ring] at hcore
    refine hcore.congr fun M ↦ ?_
    rw [← partial_sum_cos_div_four_sq_sub_one M y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (mul_div_assoc _ _ _).symm

/-- **Pólya–Vinogradov generalized-Watson series expansion** (`HasSum` form):
`∑'_{r=0}^∞ (4 / π) C_n((r + 1) k) / (4 (r + 1)² - 1) = 2 S_n / π - f(n, k)`. -/
theorem hasSum_polyaVinogradovTrigSum (n m k : ℕ) :
    HasSum
      (fun r : ℕ ↦
        (4 / Real.pi) * genWatsonSum n (((r + 1) * k : ℕ) : ℤ) /
          (4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1))
      (2 * watsonSum n / Real.pi - polyaVinogradovTrigSum n m k) := by
  have hterm (l : ℕ) :=
    (hasSum_fourier_abs_sin (Real.pi * (l : ℝ) * (k : ℝ) / (n : ℝ))).mul_right
      (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹
  have hsum := hasSum_sum (s := Finset.Icc 1 (n - 1)) fun l _ ↦ hterm l
  have hrhs :
      (∑ l ∈ Finset.Icc 1 (n - 1),
          (2 / Real.pi - |Real.sin (Real.pi * (l : ℝ) * (k : ℝ) / (n : ℝ))|) *
            (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹) =
        2 * watsonSum n / Real.pi - polyaVinogradovTrigSum n m k := by
    rw [polyaVinogradovTrigSum_eq_sum_abs_sin_div_sin, watsonSum_def, mul_div_right_comm,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun r ↦ ?_
  rw [genWatsonSum_natCast_apply, mul_div_right_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have harg : 2 * ((r + 1 : ℕ) : ℝ) * (Real.pi * (l : ℝ) * (k : ℝ) / (n : ℝ)) =
      2 * Real.pi * (((r + 1) * k : ℕ) : ℝ) * (l : ℝ) / (n : ℝ) := by push_cast; ring
  rw [harg]; ring

/-- **Pólya–Vinogradov `tsum` formula**:
`f(n, k) = 2 S_n / π - (4 / π) ∑'_{r=0}^∞ C_n((r + 1) k) / (4 (r + 1)² - 1)`. -/
theorem polyaVinogradovTrigSum_eq_tsum (n m k : ℕ) :
    polyaVinogradovTrigSum n m k =
      2 * watsonSum n / Real.pi -
        (4 / Real.pi) * ∑' r : ℕ,
          genWatsonSum n (((r + 1) * k : ℕ) : ℤ) / (4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1) := by
  have hs := hasSum_polyaVinogradovTrigSum n m k
  have hpull : (∑' r : ℕ,
        (4 / Real.pi) * genWatsonSum n (((r + 1) * k : ℕ) : ℤ) /
          (4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1)) =
      (4 / Real.pi) * ∑' r : ℕ,
        genWatsonSum n (((r + 1) * k : ℕ) : ℤ) / (4 * ((r + 1 : ℕ) : ℝ) ^ 2 - 1) := by
    simp_rw [mul_div_assoc]
    exact tsum_mul_left
  linarith [hs.tsum_eq]

/-! ### Cotangent first-difference recurrences, shifts, and extremal bounds -/

/-- **Single-step cotangent recurrence** (`n ≥ 1`, `ν : ℤ`):
`C_n(ν + 1) = C_n(ν) - 2 cot ((2 ν + 1) π / (2 n))`. -/
theorem genWatsonSum_add_one {n : ℕ} (hn : 1 ≤ n) (ν : ℤ) :
    genWatsonSum n (ν + 1) =
      genWatsonSum n ν - 2 * Real.cot ((2 * (ν : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := by
  have hn0 : 0 < n := by omega
  have hdiff : genWatsonSum n (ν + 1) - genWatsonSum n ν =
      -2 * ∑ l ∈ Finset.Icc 1 (n - 1),
        Real.sin (Real.pi * ((2 * ν + 1 : ℤ) : ℝ) * (l : ℝ) / (n : ℝ)) := by
    rw [genWatsonSum_def, genWatsonSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    have hsin : Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) ≠ 0 := (sin_pi_mul_div_pos hl1 hln).ne'
    have hc := Real.cos_sub_cos
      (2 * Real.pi * ((ν + 1 : ℤ) : ℝ) * (l : ℝ) / (n : ℝ))
      (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ))
    rw [show (2 * Real.pi * ((ν + 1 : ℤ) : ℝ) * (l : ℝ) / (n : ℝ) +
          2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / 2 =
        Real.pi * ((2 * ν + 1 : ℤ) : ℝ) * (l : ℝ) / (n : ℝ) by push_cast; ring,
      show (2 * Real.pi * ((ν + 1 : ℤ) : ℝ) * (l : ℝ) / (n : ℝ) -
          2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / 2 =
        Real.pi * (l : ℝ) / (n : ℝ) by push_cast; ring] at hc
    rw [← sub_mul, hc]
    field_simp [hsin]
  have hsum_sin : (∑ l ∈ Finset.Icc 1 (n - 1),
        Real.sin (Real.pi * ((2 * ν + 1 : ℤ) : ℝ) * (l : ℝ) / (n : ℝ))) =
      Real.cot ((2 * (ν : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := by
    rcases le_or_gt 0 ν with hν0 | hν_neg
    · let r : ℕ := 2 * ν.toNat + 1
      have hr_odd : Odd r := ⟨ν.toNat, rfl⟩
      have hr_eq : ((r : ℕ) : ℝ) = ((2 * ν + 1 : ℤ) : ℝ) := by
        dsimp only [r]
        have : (ν.toNat : ℤ) = ν := Int.toNat_of_nonneg hν0
        exact_mod_cast (by omega : ((2 * ν.toNat + 1 : ℕ) : ℤ) = 2 * ν + 1)
      have hs := Real.sum_sin_pi_mul_div_eq hn0 r
      rw [ite_eq_left hr_odd] at hs
      rw [← hr_eq, hs]
      congr 1; rw [hr_eq]; push_cast; ring
    · let m : ℕ := (-ν - 1).toNat
      let r : ℕ := 2 * m + 1
      have hr_odd : Odd r := ⟨m, rfl⟩
      have hr_eq : ((2 * ν + 1 : ℤ) : ℝ) = -(r : ℝ) := by
        dsimp only [r, m]
        have hm : ((-ν - 1).toNat : ℤ) = -ν - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast (by omega : 2 * ν + 1 = -((2 * (-ν - 1).toNat + 1 : ℕ) : ℤ))
      have hterm_neg (l : ℕ) :
          Real.sin (Real.pi * ((2 * ν + 1 : ℤ) : ℝ) * (l : ℝ) / (n : ℝ)) =
            -Real.sin (Real.pi * (r : ℝ) * (l : ℝ) / (n : ℝ)) := by
        rw [hr_eq, show Real.pi * -(r : ℝ) * (l : ℝ) / (n : ℝ) =
          -(Real.pi * (r : ℝ) * (l : ℝ) / (n : ℝ)) by ring, Real.sin_neg]
      simp_rw [hterm_neg, Finset.sum_neg_distrib]
      have hs := Real.sum_sin_pi_mul_div_eq hn0 r
      rw [ite_eq_left hr_odd] at hs
      rw [hs, show (2 * (ν : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) =
        -(Real.pi * (r : ℝ) / (2 * (n : ℝ))) by
          have : 2 * (ν : ℝ) + 1 = -(r : ℝ) := by push_cast at hr_eq; exact hr_eq
          rw [this]; ring,
        Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
  rw [hsum_sin] at hdiff
  linarith

/-- **Multi-step cotangent recurrence** (`n ≥ 1`, `ν : ℤ`, `κ : ℕ`):
`C_n(ν + κ) = C_n(ν) - 2 ∑_{l=1}^κ cot ((2 ν + 2 l - 1) π / (2 n))`. -/
theorem genWatsonSum_add_nat {n : ℕ} (hn : 1 ≤ n) (ν : ℤ) (κ : ℕ) :
    genWatsonSum n (ν + (κ : ℤ)) =
      genWatsonSum n ν -
        2 * ∑ l ∈ Finset.Icc 1 κ,
          Real.cot ((2 * (ν : ℝ) + 2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) := by
  induction κ with
  | zero => simp
  | succ κ ih =>
    rw [Nat.cast_succ, ← add_assoc, genWatsonSum_add_one hn (ν + (κ : ℤ)), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ κ + 1),
      show (2 * ((ν + (κ : ℤ) : ℤ) : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) =
        (2 * (ν : ℝ) + 2 * ((κ + 1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) by
        push_cast; ring]
    ring

/-- Representation of `C_n(ν)` as `S_n` minus a finite sum of odd-multiple cotangents (`n ≥ 1`). -/
theorem genWatsonSum_eq_watsonSum_sub_two_sum_cot {n : ℕ} (hn : 1 ≤ n) (ν : ℕ) :
    genWatsonSum n (ν : ℤ) =
      watsonSum n -
        2 * ∑ l ∈ Finset.Icc 1 ν, Real.cot ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) := by
  simpa using genWatsonSum_add_nat hn 0 ν

/-- Commuted cotangent shift formula
`C_n(ν + κ) = C_n(κ) - 2 ∑_{l=1}^ν cot ((2 κ + 2 l - 1) π / (2 n))`. -/
theorem genWatsonSum_add_comm_cot {n : ℕ} (hn : 1 ≤ n) (ν κ : ℕ) :
    genWatsonSum n ((ν + κ : ℕ) : ℤ) =
      genWatsonSum n (κ : ℤ) -
        2 * ∑ l ∈ Finset.Icc 1 ν,
          Real.cot ((2 * (κ : ℝ) + 2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) := by
  rw [Nat.add_comm ν κ, Nat.cast_add]
  exact genWatsonSum_add_nat hn (κ : ℤ) ν

/-- Duplication formula `C_n(2 ν) = C_n(ν) - 2 ∑_{l=1}^ν cot ((2 ν + 2 l - 1) π / (2 n))`. -/
theorem genWatsonSum_two_mul {n : ℕ} (hn : 1 ≤ n) (ν : ℕ) :
    genWatsonSum n ((2 * ν : ℕ) : ℤ) =
      genWatsonSum n (ν : ℤ) -
        2 * ∑ l ∈ Finset.Icc 1 ν,
          Real.cot ((2 * (ν : ℝ) + 2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) := by
  rw [two_mul]
  exact genWatsonSum_add_comm_cot hn ν ν

/-- Telescoped difference `C_n(ν) - C_n(κ) = -2 ∑_{l=κ+1}^ν cot ((2 l - 1) π / (2 n))` for `κ ≤ ν`.
-/
theorem genWatsonSum_sub_genWatsonSum_of_le {n : ℕ} (hn : 1 ≤ n) {κ ν : ℕ} (hκν : κ ≤ ν) :
    genWatsonSum n (ν : ℤ) - genWatsonSum n (κ : ℤ) =
      -2 * ∑ l ∈ Finset.Icc (κ + 1) ν,
        Real.cot ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) := by
  have hadd := genWatsonSum_add_nat hn (κ : ℤ) (ν - κ)
  rw [show (κ : ℤ) + ((ν - κ : ℕ) : ℤ) = (ν : ℤ) by omega] at hadd
  have hreindex :
      (∑ j ∈ Finset.Icc 1 (ν - κ),
          Real.cot ((2 * ((κ : ℤ) : ℝ) + 2 * (j : ℝ) - 1) * Real.pi / (2 * (n : ℝ)))) =
        ∑ l ∈ Finset.Icc (κ + 1) ν,
          Real.cot ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) := by
    refine Finset.sum_bij (fun j _ ↦ κ + j)
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ by omega) (fun l hl ↦ ?_) (fun j _ ↦ ?_)
    · obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
      exact ⟨l - κ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · congr 1; push_cast; ring
  rw [hreindex] at hadd
  linarith

/-- Strict-order specialization of `genWatsonSum_sub_genWatsonSum_of_le` (`κ < ν`). -/
theorem genWatsonSum_sub_genWatsonSum {n : ℕ} (hn : 1 ≤ n) {κ ν : ℕ} (hκν : κ < ν) :
    genWatsonSum n (ν : ℤ) - genWatsonSum n (κ : ℤ) =
      -2 * ∑ l ∈ Finset.Icc (κ + 1) ν,
        Real.cot ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) :=
  genWatsonSum_sub_genWatsonSum_of_le hn hκν.le

/-- Global lower bound `-C_{2n} ≤ C_{2n}(ν)` for all `n : ℕ` and `ν : ℤ`. -/
theorem neg_altWatsonSum_le_genWatsonSum (n : ℕ) (ν : ℤ) :
    -altWatsonSum (2 * n) ≤ genWatsonSum (2 * n) ν := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := by omega
    have h2n_pos : (0 : ℤ) < 2 * (n : ℤ) := by omega
    let r : ℕ := (ν % (2 * (n : ℤ))).toNat
    have hr_cast : (r : ℤ) = ν % (2 * (n : ℤ)) :=
      Int.toNat_of_nonneg (Int.emod_nonneg ν h2n_pos.ne')
    have hr_lt : r < 2 * n := by
      have hlt : ν % (2 * (n : ℤ)) < 2 * (n : ℤ) := Int.emod_lt_of_pos ν h2n_pos
      omega
    have heq_r : genWatsonSum (2 * n) ν = genWatsonSum (2 * n) (r : ℤ) := by
      rw [← genWatsonSum_emod (2 * n) ν, Nat.cast_mul, Nat.cast_ofNat, ← hr_cast]
    let m : ℕ := if r ≤ n then r else 2 * n - r
    have hm_le : m ≤ n := by dsimp only [m]; split_ifs <;> omega
    have heq_m : genWatsonSum (2 * n) (r : ℤ) = genWatsonSum (2 * n) (m : ℤ) := by
      dsimp only [m]
      split_ifs with hle
      · rfl
      · exact (genWatsonSum_nat_sub (by omega : r ≤ 2 * n)).symm
    rw [heq_r, heq_m, ← genWatsonSum_two_mul_half n]
    have hdiff := genWatsonSum_sub_genWatsonSum_of_le (by omega : 1 ≤ 2 * n) hm_le
    have hcot_nonneg : 0 ≤ ∑ l ∈ Finset.Icc (m + 1) n,
        Real.cot ((2 * (l : ℝ) - 1) * Real.pi / (2 * ((2 * n : ℕ) : ℝ))) := by
      refine Finset.sum_nonneg fun l hl ↦ ?_
      obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
      have hnR_pos : (0 : ℝ) < 2 * ((2 * n : ℕ) : ℝ) := by positivity
      have hl1R : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr (by omega)
      have hnum_pos : 0 < (2 * (l : ℝ) - 1) * Real.pi := mul_pos (by linarith) Real.pi_pos
      have harg_pos : 0 < (2 * (l : ℝ) - 1) * Real.pi / (2 * ((2 * n : ℕ) : ℝ)) :=
        div_pos hnum_pos hnR_pos
      have harg_lt : (2 * (l : ℝ) - 1) * Real.pi / (2 * ((2 * n : ℕ) : ℝ)) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hnR_pos two_pos]
        have hlR : (l : ℝ) ≤ n := by exact_mod_cast hln
        push_cast
        nlinarith [Real.pi_pos]
      rw [Real.cot_eq_cos_div_sin]
      exact div_nonneg
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩).le
        (Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])).le
    linarith

/-- Strict positivity `0 < C_{2n}` of the even-index alternating Watson sum for all `n ≥ 1`. -/
theorem altWatsonSum_two_mul_pos {n : ℕ} (hn : 1 ≤ n) : 0 < altWatsonSum (2 * n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rw [← watsonSum_two_mul_sub_two_mul hn]
    have hsplit : watsonSum (2 * n) =
        (∑ m ∈ Finset.range n,
            (Real.sin (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹) +
          watsonSum n := by
      have hsub := watsonSum_two_mul_sub_two_mul hn
      have hsum : watsonSum (2 * n) + altWatsonSum (2 * n) =
          2 * ∑ m ∈ Finset.range n,
            (Real.sin (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ := by
        rw [watsonSum_def, altWatsonSum_def, ← Finset.sum_add_distrib, Finset.mul_sum]
        have hterm (l : ℕ) :
            (Real.sin (Real.pi * (l : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ +
              (-1 : ℝ) ^ (l + 1) * (Real.sin (Real.pi * (l : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ =
            (1 + (-1 : ℝ) ^ (l + 1)) * (Real.sin (Real.pi * (l : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ := by
          ring
        simp_rw [hterm]
        have hfilt :
            (∑ l ∈ Finset.Icc 1 (2 * n - 1),
                (1 + (-1 : ℝ) ^ (l + 1)) *
                  (Real.sin (Real.pi * (l : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹) =
              ∑ l ∈ (Finset.Icc 1 (2 * n - 1)).filter Odd,
                (1 + (-1 : ℝ) ^ (l + 1)) *
                  (Real.sin (Real.pi * (l : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot ↦ ?_).symm
          rw [Finset.mem_filter] at hnot
          have heven : Even l := Nat.not_odd_iff_even.mp (fun ho ↦ hnot ⟨hl, ho⟩)
          obtain ⟨j, rfl⟩ := heven
          have hpow : (-1 : ℝ) ^ (j + j + 1) = -1 := by
            rw [show j + j + 1 = 2 * j + 1 by omega, pow_add, pow_mul]; norm_num
          rw [hpow]; ring
        rw [hfilt]
        symm
        refine Finset.sum_bij (fun m _ ↦ 2 * m + 1)
          (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ by omega) (fun l hl ↦ ?_) (fun m _ ↦ ?_)
        · have hm' := Finset.mem_range.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨m, rfl⟩⟩
        · obtain ⟨hl_mem, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hl
          obtain ⟨_, hlm⟩ := Finset.mem_Icc.mp hl_mem
          exact ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
        · have hpow : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
            rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
          rw [hpow]; ring
      linarith
    have hpairs : 2 * watsonSum n <
        2 * ∑ m ∈ Finset.range n,
          (Real.sin (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ := by
      have hterm_lt : ∀ j ∈ Finset.Icc 1 (n - 1),
          2 * (Real.sin (Real.pi * (j : ℝ) / (n : ℝ)))⁻¹ <
            (Real.sin (Real.pi * ((2 * j - 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ +
              (Real.sin (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ := fun j hj ↦ by
        obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
        set a : ℝ := Real.sin (Real.pi * ((2 * j - 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ))
        set b : ℝ := Real.sin (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ))
        have ha : 0 < a := sin_pi_mul_div_pos (by omega) (by omega)
        have hb : 0 < b := sin_pi_mul_div_pos (by omega) (by omega)
        have hsin_j : 0 < Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) := sin_pi_mul_div_pos hj1 hjn
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hab_sum : a + b =
            2 * Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) *
              Real.cos (Real.pi / (2 * (n : ℝ))) := by
          have hs := Real.sin_add_sin
            (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ))
            (Real.pi * ((2 * j - 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ))
          have hj_le : 1 ≤ 2 * j := by omega
          rw [show (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) +
                Real.pi * ((2 * j - 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) / 2 =
              Real.pi * (j : ℝ) / (n : ℝ) by
              rw [Nat.cast_sub hj_le]; push_cast; field_simp [hnR]; ring,
            show (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) -
                Real.pi * ((2 * j - 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) / 2 =
              Real.pi / (2 * (n : ℝ)) by
              rw [Nat.cast_sub hj_le]; push_cast; field_simp [hnR]; ring] at hs
          dsimp only [a, b]; linarith
        have hcos_lt1 : Real.cos (Real.pi / (2 * (n : ℝ))) < 1 := by
          have harg_pos : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
          have harg_lt : Real.pi / (2 * (n : ℝ)) < Real.pi / 2 := by
            have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
          have hsin_d : 0 < Real.sin (Real.pi / (2 * (n : ℝ))) :=
            Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
          nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * (n : ℝ))), sq_pos_of_pos hsin_d]
        have hab_lt : a + b < 2 * Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) := by
          rw [hab_sum]; nlinarith
        have hamgm : 4 / (a + b) ≤ a⁻¹ + b⁻¹ := by
          have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
          have hpos : 0 < a * b * (a + b) := by positivity
          rw [inv_add_inv ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (mul_pos ha hb)]
          nlinarith
        calc
          2 * (Real.sin (Real.pi * (j : ℝ) / (n : ℝ)))⁻¹
            = 4 / (2 * Real.sin (Real.pi * (j : ℝ) / (n : ℝ))) := by ring
          _ < 4 / (a + b) := div_lt_div_of_pos_left (by norm_num) (by positivity) hab_lt
          _ ≤ a⁻¹ + b⁻¹ := hamgm
      have hsum_lt := Finset.sum_lt_sum_of_nonempty
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ hterm_lt
      rw [← Finset.mul_sum, ← watsonSum_def, Finset.sum_add_distrib] at hsum_lt
      have hs1 : (∑ j ∈ Finset.Icc 1 (n - 1),
            (Real.sin (Real.pi * ((2 * j - 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹) ≤
          ∑ m ∈ Finset.range n,
            (Real.sin (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ := by
        have hrew : (∑ j ∈ Finset.Icc 1 (n - 1),
              (Real.sin (Real.pi * ((2 * j - 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹) =
            ∑ m ∈ Finset.range (n - 1),
              (Real.sin (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ := by
          refine Finset.sum_bij (fun j _ ↦ j - 1)
            (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun m hm ↦ ?_) (fun j hj ↦ ?_)
          · obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
            exact Finset.mem_range.mpr (by omega)
          · obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hj₁
            obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hj₂
            omega
          · have hm' := Finset.mem_range.mp hm
            exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
            have hidx : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
            rw [hidx]
        rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : n - 1 ≤ n)) fun m hm _ ↦ ?_
        have hm' := Finset.mem_range.mp hm
        exact inv_nonneg.mpr (sin_pi_mul_div_pos (by omega) (by omega)).le
      have hs2 : (∑ j ∈ Finset.Icc 1 (n - 1),
            (Real.sin (Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹) ≤
          ∑ m ∈ Finset.range n,
            (Real.sin (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)))⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m hm _ ↦ ?_
        · obtain ⟨_, hmn⟩ := Finset.mem_Icc.mp hm
          exact Finset.mem_range.mpr (by omega)
        · have hm' := Finset.mem_range.mp hm
          exact inv_nonneg.mpr (sin_pi_mul_div_pos (by omega) (by omega)).le
      linarith
    linarith

/-- Boundary witness `C_2 = S_2 = 1` at `n = 1`. -/
theorem altWatsonSum_two_eq_watsonSum_two : altWatsonSum 2 = watsonSum 2 := by
  simp

/-- Counterexample showing `C_{2n} < S_{2n}` does not hold at `n = 1`. -/
theorem not_altWatsonSum_two_mul_lt_watsonSum_all :
    ¬ ∀ n : ℕ, 1 ≤ n → altWatsonSum (2 * n) < watsonSum (2 * n) := by
  intro h
  have h1 := h 1 le_rfl
  simp at h1

/-- Non-strict upper bound `C_{2n} ≤ S_{2n}` for all `n : ℕ`. -/
theorem altWatsonSum_two_mul_le_watsonSum (n : ℕ) :
    altWatsonSum (2 * n) ≤ watsonSum (2 * n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · linarith [watsonSum_two_mul_sub_two_mul (Nat.pos_of_ne_zero hn0), watsonSum_nonneg n]

/-- Sharp strict upper bound `C_{2n} < S_{2n}` for all `n ≥ 2`. -/
theorem altWatsonSum_two_mul_lt_watsonSum {n : ℕ} (hn : 2 ≤ n) :
    altWatsonSum (2 * n) < watsonSum (2 * n) := by
  linarith [watsonSum_two_mul_sub_two_mul (by omega : 1 ≤ n), watsonSum_pos hn]

/-! ### Finite orthogonality, Parseval, and first-moment sums -/

/-- Zero-frequency sum `∑_{ν=1}^{n-1} C_n(ν) = -S_n` for all `n : ℕ`. -/
theorem sum_genWatsonSum_Icc (n : ℕ) :
    ∑ ν ∈ Finset.Icc 1 (n - 1), genWatsonSum n (ν : ℤ) = -watsonSum n := by
  rcases n with _ | _ | m
  · simp
  · simp
  · set n := m + 2
    simp_rw [genWatsonSum_natCast_apply]
    rw [Finset.sum_comm, watsonSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    rw [← Finset.sum_mul]
    have hcos_sum : (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ))) = -1 := by
      have hn0 : 0 < n := by omega
      have hset : Finset.Icc 1 (n - 1) = (Finset.range n).erase 0 := by
        ext ν; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
      have hall := Real.sum_cos_two_pi_mul_div_eq_ite hn0 (l : ℤ)
      have hndvd : ¬ ((n : ℤ) ∣ (l : ℤ)) := fun ⟨q, hq⟩ ↦ by
        rcases le_or_gt q 0 with hq0 | hq0
        · have : (l : ℤ) ≤ 0 := by nlinarith
          omega
        · have : (n : ℤ) ≤ (l : ℤ) := by nlinarith
          omega
      rw [ite_eq_right hndvd, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn0)] at hall
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, Int.cast_natCast] at hall
      rw [hset, show (∑ ν ∈ (Finset.range n).erase 0,
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ))) =
          ∑ ν ∈ (Finset.range n).erase 0,
            Real.cos (2 * Real.pi * (l : ℝ) * (ν : ℝ) / (n : ℝ)) from
        Finset.sum_congr rfl fun ν _ ↦ by congr 1; ring]
      linarith
    rw [hcos_sum, neg_one_mul]

/-- Finite Fourier-cosine inversion `∑_{ν=1}^{n-1} C_n(ν) cos (2 π ν k / n) = n csc (π k / n) - S_n`
for `1 ≤ k < n`. -/
theorem sum_genWatsonSum_mul_cos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
        genWatsonSum n (ν : ℤ) * Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ)) =
      (n : ℝ) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))⁻¹ - watsonSum n := by
  have hn0 : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  simp_rw [genWatsonSum_natCast_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ l ∈ Finset.Icc 1 (n - 1),
      (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ *
            Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ))) =
        ((n : ℝ) / 2 * (if l = k then (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ else 0) +
          (n : ℝ) / 2 * (if l = n - k then (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ else 0)) -
          (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ := fun l hl ↦ by
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    have hl_lt : l < n := by omega
    have hrew : (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ *
            Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ))) =
        (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ *
          ∑ ν ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ)) *
              Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    have hset : Finset.Icc 1 (n - 1) = (Finset.range n).erase 0 := by
      ext ν; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
    have horth := Real.sum_cos_mul_cos_two_pi_div hk1 hkn hl1 hl_lt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn0)] at horth
    norm_num at horth
    have hsum_erase :
        (∑ ν ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ)) *
              Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ))) =
          (n : ℝ) / 2 * ((if l = k then 1 else 0) + (if l = n - k then 1 else 0)) - 1 := by
      rw [hset]
      have hiff : (k = n - l) ↔ (l = n - k) := by omega
      simp only [eq_comm (a := k) (b := l), hiff] at horth
      linarith
    rw [hrew, hsum_erase]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← watsonSum_def,
    Finset.sum_ite_eq' (Finset.Icc 1 (n - 1)) k,
    Finset.sum_ite_eq' (Finset.Icc 1 (n - 1)) (n - k),
    ite_eq_left (Finset.mem_Icc.mpr ⟨hk1, by omega⟩),
    ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  have hsin_nk : Real.sin (Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ)) =
      Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
    rw [Nat.cast_sub hkn.le,
      show Real.pi * ((n : ℝ) - (k : ℝ)) / (n : ℝ) =
        Real.pi - Real.pi * (k : ℝ) / (n : ℝ) by field_simp [hnR],
      Real.sin_pi_sub]
  rw [hsin_nk]; ring

/-- **Parseval identity for `C_n(ν)`** (`n ≥ 1`):
`∑_{ν=1}^{n-1} C_n(ν)² = n (n² - 1) / 3 - S_n²`. -/
theorem sum_genWatsonSum_sq_Icc {n : ℕ} (hn : 1 ≤ n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1), genWatsonSum n (ν : ℤ) ^ 2 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3 - watsonSum n ^ 2 := by
  have hexp (ν : ℕ) : genWatsonSum n (ν : ℤ) ^ 2 =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))⁻¹ *
          (genWatsonSum n (ν : ℤ) * Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ))) := by
    rw [sq, genWatsonSum_natCast_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
      (∑ ν ∈ Finset.Icc 1 (n - 1),
          (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))⁻¹ *
            (genWatsonSum n (ν : ℤ) * Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ)))) =
        (n : ℝ) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2)⁻¹ -
          watsonSum n * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))⁻¹ := fun k hk ↦ by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [← Finset.mul_sum, sum_genWatsonSum_mul_cos hk1 (by omega : k < n), sq, mul_inv]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_csc_sq_pi_mul_div hn, ← watsonSum_def]
  ring

/-- Odd Fourier-sine vanishing `∑_{ν=1}^{n-1} C_n(ν) sin (2 π ν k / n) = 0` for all `n : ℕ` and
`k : ℤ`. -/
theorem sum_genWatsonSum_mul_sin (n : ℕ) (k : ℤ) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
      genWatsonSum n (ν : ℤ) * Real.sin (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ)) = 0 := by
  refine sum_Icc_eq_zero_of_sub_neg n fun ν hν ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hν
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : ν ≤ n := by omega
  rw [genWatsonSum_nat_sub hle, Nat.cast_sub hle,
    show 2 * Real.pi * ((n : ℝ) - (ν : ℝ)) * (k : ℝ) / (n : ℝ) =
      -(2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ)) + (k : ℝ) * (2 * Real.pi) by
      field_simp [hnR]; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_neg, mul_neg]

/-- Cotangent-weighted vanishing `∑_{ν=1}^{n-1} C_n(ν) cot (π ν / n) = 0` for all `n : ℕ`. -/
theorem sum_genWatsonSum_mul_cot (n : ℕ) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
      genWatsonSum n (ν : ℤ) * Real.cot (Real.pi * (ν : ℝ) / (n : ℝ)) = 0 := by
  refine sum_Icc_eq_zero_of_sub_neg n fun ν hν ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hν
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : ν ≤ n := by omega
  rw [genWatsonSum_nat_sub hle, Nat.cast_sub hle,
    show Real.pi * ((n : ℝ) - (ν : ℝ)) / (n : ℝ) =
      Real.pi - Real.pi * (ν : ℝ) / (n : ℝ) by field_simp [hnR],
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    neg_div, mul_neg]

/-- First discrete moment `∑_{ν=1}^{n-1} ν C_n(ν) = -n S_n / 2` for all `n : ℕ`. -/
theorem sum_mul_genWatsonSum (n : ℕ) :
    ∑ ν ∈ Finset.Icc 1 (n - 1), (ν : ℝ) * genWatsonSum n (ν : ℤ) =
      -(n : ℝ) * watsonSum n / 2 := by
  set S : ℝ := ∑ ν ∈ Finset.Icc 1 (n - 1), (ν : ℝ) * genWatsonSum n (ν : ℤ)
  have href : S = (n : ℝ) * (∑ ν ∈ Finset.Icc 1 (n - 1), genWatsonSum n (ν : ℤ)) - S := by
    have hbij : S = ∑ ν ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (ν : ℝ)) * genWatsonSum n (ν : ℤ) := by
      dsimp only [S]
      rw [← sum_Icc_sub_reflect]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hν
      have hle : ν ≤ n := by omega
      rw [genWatsonSum_nat_sub hle, Nat.cast_sub hle]
    conv_lhs => rw [hbij]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [sum_genWatsonSum_Icc] at href
  linarith

/-! ### Digamma, log-Gamma, and cosecant-product summation identities -/

private lemma sum_cot_mul_csc_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ r ∈ Finset.Icc 1 (n - 1),
      Real.cot (Real.pi * (r : ℝ) / (n : ℝ)) * (Real.sin (Real.pi * (r : ℝ) / (n : ℝ)))⁻¹ = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine sum_Icc_eq_zero_of_sub_neg n fun r hr ↦ ?_
  obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hr
  have hle : r ≤ n := by omega
  rw [Nat.cast_sub hle,
    show Real.pi * ((n : ℝ) - (r : ℝ)) / (n : ℝ) =
      Real.pi - Real.pi * (r : ℝ) / (n : ℝ) by field_simp [hnR],
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    neg_div, neg_mul]

/-- **Log-sine summation identity for `C_n(ν)`** (`n ≥ 2`):
`∑_{ν=1}^{n-1} C_n(ν) log (sin (π ν / n)) =
  (γ + log (2 n)) S_n + ∑_{r=1}^{n-1} ψ(r / n) csc (π r / n)`. -/
theorem sum_genWatsonSum_mul_log_sin {n : ℕ} (hn : 2 ≤ n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
        genWatsonSum n (ν : ℤ) * Real.log (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) =
      (Real.eulerMascheroniConstant + Real.log (2 * (n : ℝ))) * watsonSum n +
        ∑ r ∈ Finset.Icc 1 (n - 1),
          Real.digamma ((r : ℝ) / (n : ℝ)) * (Real.sin (Real.pi * (r : ℝ) / (n : ℝ)))⁻¹ := by
  simp_rw [genWatsonSum_natCast_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.Icc 1 (n - 1),
      (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (r : ℝ) / (n : ℝ)) *
            (Real.sin (Real.pi * (r : ℝ) / (n : ℝ)))⁻¹ *
            Real.log (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))) =
        (Real.eulerMascheroniConstant + Real.log (2 * (n : ℝ))) *
            (Real.sin (Real.pi * (r : ℝ) / (n : ℝ)))⁻¹ +
          Real.digamma ((r : ℝ) / (n : ℝ)) * (Real.sin (Real.pi * (r : ℝ) / (n : ℝ)))⁻¹ +
          (Real.pi / 2) *
            (Real.cot (Real.pi * (r : ℝ) / (n : ℝ)) *
              (Real.sin (Real.pi * (r : ℝ) / (n : ℝ)))⁻¹) := fun r hr ↦ by
    obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
    have hgauss := Real.digamma_rat_eq_gauss hn hr1 (by omega : r < n)
    have hpull : (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (r : ℝ) / (n : ℝ)) *
            (Real.sin (Real.pi * (r : ℝ) / (n : ℝ)))⁻¹ *
            Real.log (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))) =
        (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (r : ℝ) / (n : ℝ)) *
            Real.log (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))) *
          (Real.sin (Real.pi * (r : ℝ) / (n : ℝ)))⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hpull]
    have hsum_eq : (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (r : ℝ) / (n : ℝ)) *
            Real.log (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))) =
        Real.digamma ((r : ℝ) / (n : ℝ)) + Real.eulerMascheroniConstant +
          Real.log (2 * (n : ℝ)) + Real.pi / 2 * Real.cot (Real.pi * (r : ℝ) / (n : ℝ)) := by
      linarith
    rw [hsum_eq]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← watsonSum_def, ← Finset.mul_sum, sum_cot_mul_csc_eq_zero hn,
    mul_zero, add_zero]

/-- **Digamma-cosecant summation formula via `log csc`** (`n ≥ 2`):
`∑_{ν=1}^{n-1} ψ(ν / n) csc (π ν / n) =
  -(γ + log (2 n)) S_n - ∑_{ν=1}^{n-1} C_n(ν) log (csc (π ν / n))`. -/
theorem sum_digamma_div_mul_csc_eq_log_csc {n : ℕ} (hn : 2 ≤ n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
        Real.digamma ((ν : ℝ) / (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹ =
      -(Real.eulerMascheroniConstant + Real.log (2 * (n : ℝ))) * watsonSum n -
        ∑ ν ∈ Finset.Icc 1 (n - 1),
          genWatsonSum n (ν : ℤ) * Real.log ((Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹) := by
  have hlog : (∑ ν ∈ Finset.Icc 1 (n - 1),
        genWatsonSum n (ν : ℤ) * Real.log ((Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹)) =
      -∑ ν ∈ Finset.Icc 1 (n - 1),
        genWatsonSum n (ν : ℤ) * Real.log (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [Real.log_inv, mul_neg]
  linarith [sum_genWatsonSum_mul_log_sin hn, hlog]

/-- **Log-Gamma summation identity for `C_n(ν)`** (`n ≥ 2`):
`∑_{ν=1}^{n-1} C_n(ν) log Γ(ν / n) =
  -(γ + log (2 π n)) S_n / 2 - (1 / 2) ∑_{ν=1}^{n-1} ψ(ν / n) csc (π ν / n)`. -/
theorem sum_genWatsonSum_mul_log_Gamma {n : ℕ} (hn : 2 ≤ n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
        genWatsonSum n (ν : ℤ) * Real.log (Real.Gamma ((ν : ℝ) / (n : ℝ))) =
      -(Real.eulerMascheroniConstant + Real.log (2 * Real.pi * (n : ℝ))) * watsonSum n / 2 -
        (1 / 2 : ℝ) * ∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.digamma ((ν : ℝ) / (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹ := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [genWatsonSum_natCast_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ l ∈ Finset.Icc 1 (n - 1),
      (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ *
            Real.log (Real.Gamma ((ν : ℝ) / (n : ℝ)))) =
        (-(Real.eulerMascheroniConstant + Real.log (2 * Real.pi * (n : ℝ))) / 2) *
            (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ -
          (1 / 4 : ℝ) *
            (Real.digamma ((l : ℝ) / (n : ℝ)) * (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹) -
          (1 / 4 : ℝ) *
            (Real.digamma (1 - (l : ℝ) / (n : ℝ)) *
              (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹) := fun l hl ↦ by
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    have hpull : (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ *
            Real.log (Real.Gamma ((ν : ℝ) / (n : ℝ)))) =
        (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            Real.log (Real.Gamma ((ν : ℝ) / (n : ℝ)))) *
          (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hpull, Real.sum_cos_two_pi_mul_log_Gamma_div hn hl1 (by omega : l < n)]
    ring
  have hrefl : (∑ l ∈ Finset.Icc 1 (n - 1),
        Real.digamma (1 - (l : ℝ) / (n : ℝ)) * (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹) =
      ∑ l ∈ Finset.Icc 1 (n - 1),
        Real.digamma ((l : ℝ) / (n : ℝ)) * (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ := by
    rw [← sum_Icc_sub_reflect]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hl
    have hle : l ≤ n := by omega
    rw [Nat.cast_sub hle,
      show 1 - ((n : ℝ) - (l : ℝ)) / (n : ℝ) = (l : ℝ) / (n : ℝ) by field_simp [hnR]; ring,
      show Real.pi * ((n : ℝ) - (l : ℝ)) / (n : ℝ) =
        Real.pi - Real.pi * (l : ℝ) / (n : ℝ) by field_simp [hnR],
      Real.sin_pi_sub]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← watsonSum_def, ← Finset.mul_sum, ← Finset.mul_sum, hrefl]
  ring

/-- **Digamma-cosecant summation formula via `log Γ`** (`n ≥ 2`):
`∑_{ν=1}^{n-1} ψ(ν / n) csc (π ν / n) =
  -(γ + log (2 π n)) S_n - 2 ∑_{ν=1}^{n-1} log Γ(ν / n) C_n(ν)`. -/
theorem sum_digamma_div_mul_csc_eq_log_Gamma {n : ℕ} (hn : 2 ≤ n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
        Real.digamma ((ν : ℝ) / (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹ =
      -(Real.eulerMascheroniConstant + Real.log (2 * Real.pi * (n : ℝ))) * watsonSum n -
        2 * ∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.log (Real.Gamma ((ν : ℝ) / (n : ℝ))) * genWatsonSum n (ν : ℤ) := by
  have hcomm : (∑ ν ∈ Finset.Icc 1 (n - 1),
        Real.log (Real.Gamma ((ν : ℝ) / (n : ℝ))) * genWatsonSum n (ν : ℤ)) =
      ∑ ν ∈ Finset.Icc 1 (n - 1),
        genWatsonSum n (ν : ℤ) * Real.log (Real.Gamma ((ν : ℝ) / (n : ℝ))) :=
    Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _
  linarith [sum_genWatsonSum_mul_log_Gamma hn, hcomm]

/-- **Digamma-weighted `C_n(ν)` summation identity** (`n ≥ 2`):
`∑_{ν=1}^{n-1} C_n(ν) ψ(ν / n) =
  (γ + n log 2) S_n - n ∑_{ν=1}^{n-1} csc (π ν / n) log (csc (π ν / n))`. -/
theorem sum_genWatsonSum_mul_digamma {n : ℕ} (hn : 2 ≤ n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
        genWatsonSum n (ν : ℤ) * Real.digamma ((ν : ℝ) / (n : ℝ)) =
      (Real.eulerMascheroniConstant + (n : ℝ) * Real.log 2) * watsonSum n -
        (n : ℝ) * ∑ ν ∈ Finset.Icc 1 (n - 1),
          (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹ *
            Real.log ((Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp : ∀ ν ∈ Finset.Icc 1 (n - 1),
      genWatsonSum n (ν : ℤ) * Real.digamma ((ν : ℝ) / (n : ℝ)) =
        (-Real.eulerMascheroniConstant - Real.log (2 * (n : ℝ))) * genWatsonSum n (ν : ℤ) -
          (Real.pi / 2) * (genWatsonSum n (ν : ℤ) * Real.cot (Real.pi * (ν : ℝ) / (n : ℝ))) +
          ∑ k ∈ Finset.Icc 1 (n - 1),
            Real.log (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) *
              (genWatsonSum n (ν : ℤ) *
                Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ))) := fun ν hν ↦ by
    obtain ⟨hν1, hνn⟩ := Finset.mem_Icc.mp hν
    rw [Real.digamma_rat_eq_gauss hn hν1 (by omega : ν < n)]
    have hcos_comm : (∑ k ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (k : ℝ) * (ν : ℝ) / (n : ℝ)) *
            Real.log (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ)) *
            Real.log (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 2; ring
    rw [hcos_comm, mul_add, Finset.mul_sum]
    have hsum_rew : (∑ k ∈ Finset.Icc 1 (n - 1),
          genWatsonSum n (ν : ℤ) *
            (Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ)) *
              Real.log (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))))) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          Real.log (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) *
            (genWatsonSum n (ν : ℤ) *
              Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ))) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_rew]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_genWatsonSum_Icc, ← Finset.mul_sum, sum_genWatsonSum_mul_cot,
    mul_zero, sub_zero, Finset.sum_comm]
  have hinner_k : ∀ k ∈ Finset.Icc 1 (n - 1),
      (∑ ν ∈ Finset.Icc 1 (n - 1),
          Real.log (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) *
            (genWatsonSum n (ν : ℤ) *
              Real.cos (2 * Real.pi * (ν : ℝ) * (k : ℝ) / (n : ℝ)))) =
        -(n : ℝ) * ((Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))⁻¹ *
            Real.log ((Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))⁻¹)) -
          watsonSum n * Real.log (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) := fun k hk ↦ by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [← Finset.mul_sum, sum_genWatsonSum_mul_cos hk1 (by omega : k < n), Real.log_inv]
    ring
  have hsum_log_sin : (∑ k ∈ Finset.Icc 1 (n - 1),
        Real.log (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))) =
      Real.log (n : ℝ) - ((n : ℝ) - 1) * Real.log 2 := by
    have heuler := Real.sum_log_two_mul_sin_pi_div (by omega : 0 < n)
    have hsplit : (∑ k ∈ Finset.Icc 1 (n - 1),
          Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))) =
        ((n : ℝ) - 1) * Real.log 2 +
          ∑ k ∈ Finset.Icc 1 (n - 1), Real.log (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) := by
      have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
          Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) =
            Real.log 2 + Real.log (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) := fun k hk ↦ by
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        exact Real.log_mul two_ne_zero (sin_pi_mul_div_pos hk1 hkn).ne'
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one]
    linarith
  rw [Finset.sum_congr rfl hinner_k, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hsum_log_sin, Real.log_mul two_ne_zero hn_pos.ne']
  ring

/-- **Cosecant self-power product identity** (`n ≥ 2`):
`∑_{ν=1}^{n-1} ψ(ν / n) C_n(ν) =
  (γ + n log 2) S_n - n log ∏_{ν=1}^{n-1} (csc (π ν / n))^{csc (π ν / n)}`. -/
theorem sum_digamma_mul_genWatsonSum_eq_log_prod {n : ℕ} (hn : 2 ≤ n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
        Real.digamma ((ν : ℝ) / (n : ℝ)) * genWatsonSum n (ν : ℤ) =
      (Real.eulerMascheroniConstant + (n : ℝ) * Real.log 2) * watsonSum n -
        (n : ℝ) * Real.log (∏ ν ∈ Finset.Icc 1 (n - 1),
          ((Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹) ^
            ((Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹)) := by
  have hcomm : (∑ ν ∈ Finset.Icc 1 (n - 1),
        Real.digamma ((ν : ℝ) / (n : ℝ)) * genWatsonSum n (ν : ℤ)) =
      ∑ ν ∈ Finset.Icc 1 (n - 1),
        genWatsonSum n (ν : ℤ) * Real.digamma ((ν : ℝ) / (n : ℝ)) :=
    Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _
  have hprod_log : Real.log (∏ ν ∈ Finset.Icc 1 (n - 1),
        ((Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹) ^
          ((Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹)) =
      ∑ ν ∈ Finset.Icc 1 (n - 1),
        (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹ *
          Real.log ((Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹) := by
    rw [Real.log_prod fun ν hν ↦ ?_]
    · refine Finset.sum_congr rfl fun ν hν ↦ ?_
      obtain ⟨hν1, hνn⟩ := Finset.mem_Icc.mp hν
      exact Real.log_rpow (inv_pos.mpr (sin_pi_mul_div_pos hν1 hνn)) _
    · obtain ⟨hν1, hνn⟩ := Finset.mem_Icc.mp hν
      exact (Real.rpow_pos_of_pos (inv_pos.mpr (sin_pi_mul_div_pos hν1 hνn)) _).ne'
  rw [hcomm, sum_genWatsonSum_mul_digamma hn, hprod_log]

end Papers.arxiv_2407_19223
