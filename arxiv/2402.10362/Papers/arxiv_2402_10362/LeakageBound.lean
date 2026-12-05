module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Hejazi, Modjtaba Shokrian Zini, Juan
   Miguel Arrazola, "Better bounds for low-energy product formulas", arXiv:2402.10362,
   https://arxiv.org/abs/2402.10362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10362.HadamardExpansion
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Product-Formula Energy Leakage Bound

This module proves the main product-formula energy leakage theorem of Section II (Eqs. (5)–(6))
and Supplemental Material Section III (Eqs. (23)–(25)) unconditionally under standard Lean axioms:

1. **Imaginary-time conjugation automorphism** `\Phi(A) = e^{\lambda H} A e^{-\lambda H}`:
   applying Arad–Kuwahara–Landau Theorem 2.1 to the Table II decomposition of any order-`n`
   nested commutator (`n \ge 1`) yields `\|\Phi(C)\| \le \ell_n`.
2. **Dyson-series norm bound**: since `\Phi` is a continuous algebra automorphism, it transforms
   the interaction-picture Dyson series of `-i \mathcal{E}^I(\sigma)` into the Dyson series of
   `\Phi(-i \mathcal{E}^I(\sigma))`, whose integrand norm is bounded by the derivative
   `g(\sigma) = \frac{d}{d\sigma} (\lambda R^{\mathcal{W}}(\sigma))`. Term-by-term integration gives
   `\|\Phi(\mathcal{W}(s) - e^{-iHs})\| \le e^{\lambda R^{\mathcal{W}}(s)} - 1` and
   `\|\Phi(\mathcal{W}(s))\| \le e^{\lambda R^{\mathcal{W}}(s)}`.
3. **Product-formula energy leakage bound** (Main Eq. (5), SM Eq. (23)):
   `\|\Pi_{>\Lambda'} \mathcal{W}(s) \Pi_{\le \Lambda}\|` is at most
   `e^{-\lambda(\Lambda' - \Lambda - 2 R^{\mathcal{W}}(s))}`
   for all `\Lambda, \Lambda' \in \mathbb{R}`, together with the sharper
   `(e^{\lambda R^{\mathcal{W}}(s)} - 1) e^{-\lambda(\Lambda' - \Lambda)}` bound for
   `\Lambda \le \Lambda'`.
4. **Convergence and leading-order expansion of `R^{\mathcal{W}}(s)`** (Main Eq. (6),
   SM Eqs. (24)–(25)): `R^{\mathcal{W}}(s) = \alpha L s^{p+1} + \mathcal{O}(L s^{p+2})` with
   explicit geometric-series tail bound.

## Main results

- `scaledLeakageRadius_le_geom`: geometric-series upper bound on `\lambda R^{\mathcal{W}}(s)`.
- `leakageRadius_eq_leading_add_tail`, `leakageRadius_sub_leading_le`: Main Eq. (6) / SM Eq. (25).
- `leakage_productFormula_le_exp_sub_one`: sharp SM Eq. (23) bound for `\Lambda \le \Lambda'`.
- `leakage_productFormula_le_sharp`, `leakage_productFormula_le`: Main Eq. (5) / SM Eq. (23).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10362

open scoped Nat
open intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Convergence, Monotonicity, and Leading-Order Expansion of `R^{\mathcal{W}}(s)` -/

section LeakageRadiusProperties

/-- Convergence rate constant `J k d e (M + A)` controlling the radius of convergence of
`\lambda R^{\mathcal{W}}(s)`. -/
def leakageConvRate (H : LocalHamiltonian E V) (W : ProductFormula H.M) : ℝ :=
  H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1 * ((H.M : ℝ) + W.weightNorm)

/-- Nonnegativity of `leakageConvRate`. -/
theorem leakageConvRate_nonneg (H : LocalHamiltonian E V) (W : ProductFormula H.M) :
    0 ≤ leakageConvRate H W := by
  unfold leakageConvRate
  have hJ := H.J_pos.le
  have hA := W.weightNorm_nonneg
  positivity

/-- Explicit formula for `leakageConvRate`. -/
theorem leakageConvRate_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) :
    leakageConvRate H W =
      H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1 * ((H.M : ℝ) + W.weightNorm) := by rfl

/-- Derivative series `g(\sigma) = \sum_{d=0}^{\infty} \ell_{p+d} \sigma^{p+d} \sum |f^I_{p+d}|`
of `\lambda R^{\mathcal{W}}(\sigma)`. -/
def leakageRate (H : LocalHamiltonian E V) (W : ProductFormula H.M) (p : ℕ) (σ : ℝ) : ℝ :=
  ∑' d : ℕ, H.ell (p + d) * σ ^ (p + d) * W.fWeightSumI p (p + d)

/-- Cancellation of `n!` in `\ell_n \cdot \sum |f^I_n|`:
`\ell_n \sum |f^I_n| \le L e J A \cdot (J k d e (M + A))^n`. -/
theorem ell_mul_fWeightSumI_le (H : LocalHamiltonian E V) (W : ProductFormula H.M) (p n : ℕ) :
    H.ell n * W.fWeightSumI p n ≤
      (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ n := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc H.ell n * W.fWeightSumI p n
      ≤ H.ell n * (W.weightNorm * ((H.M : ℝ) + W.weightNorm) ^ n / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (fWeightSumI_le W p n) (H.ell_nonneg n)
    _ = (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ n := by
        rw [H.ell_eq, leakageConvRate_eq, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        field_simp [hfac]
        ring

/-- Summability of the rate series `leakageRate` whenever `|σ| * leakageConvRate H W < 1`. -/
theorem summable_leakageRate_terms (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {σ : ℝ} (hσ : |σ| * leakageConvRate H W < 1) :
    Summable fun d : ℕ ↦ H.ell (p + d) * σ ^ (p + d) * W.fWeightSumI p (p + d) := by
  set r : ℝ := |σ| * leakageConvRate H W
  have hr0 : 0 ≤ r := mul_nonneg (abs_nonneg _) (leakageConvRate_nonneg H W)
  have hgeom : Summable fun d : ℕ ↦
      (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * r ^ p * r ^ d :=
    (summable_geometric_of_lt_one hr0 hσ).mul_left _
  refine Summable.of_norm_bounded hgeom fun d ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (H.ell_nonneg _),
    abs_of_nonneg (W.fWeightSumI_nonneg _ _), abs_pow]
  calc H.ell (p + d) * |σ| ^ (p + d) * W.fWeightSumI p (p + d)
      = (H.ell (p + d) * W.fWeightSumI p (p + d)) * |σ| ^ (p + d) := by ring
    _ ≤ ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ (p + d)) *
          |σ| ^ (p + d) :=
        mul_le_mul_of_nonneg_right (ell_mul_fWeightSumI_le H W p (p + d)) (by positivity)
    _ = (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * r ^ p * r ^ d := by
        simp only [r]
        rw [pow_add, mul_pow, mul_pow]
        ring

/-- Summability of the terms defining `W.scaledLeakageRadius H p s` when
`|s| * leakageConvRate H W < 1`. -/
theorem summable_scaledLeakageRadius_terms (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s : ℝ} (hs : |s| * leakageConvRate H W < 1) :
    Summable fun n : ℕ ↦
      H.ell (p + n) * (s ^ (p + n + 1) / ((p + n + 1 : ℕ) : ℝ)) * W.fWeightSumI p (p + n) := by
  set r : ℝ := |s| * leakageConvRate H W
  have hr0 : 0 ≤ r := mul_nonneg (abs_nonneg _) (leakageConvRate_nonneg H W)
  have hgeom : Summable fun n : ℕ ↦
      (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * |s| * r ^ p * r ^ n :=
    (summable_geometric_of_lt_one hr0 hs).mul_left _
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_of_nonneg (H.ell_nonneg _),
    abs_of_nonneg (W.fWeightSumI_nonneg _ _), Nat.abs_cast]
  have hden : (1 : ℝ) ≤ ((p + n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (p + n)
  have hdiv : |s| ^ (p + n + 1) / ((p + n + 1 : ℕ) : ℝ) ≤ |s| ^ (p + n + 1) :=
    div_le_self (by positivity) hden
  calc H.ell (p + n) * (|s| ^ (p + n + 1) / ((p + n + 1 : ℕ) : ℝ)) * W.fWeightSumI p (p + n)
      ≤ H.ell (p + n) * |s| ^ (p + n + 1) * W.fWeightSumI p (p + n) := by
        have h1 := H.ell_nonneg (p + n)
        have h2 := W.fWeightSumI_nonneg p (p + n)
        gcongr
    _ = (H.ell (p + n) * W.fWeightSumI p (p + n)) * |s| ^ (p + n + 1) := by ring
    _ ≤ ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ (p + n)) *
          |s| ^ (p + n + 1) :=
        mul_le_mul_of_nonneg_right (ell_mul_fWeightSumI_le H W p (p + n)) (by positivity)
    _ = (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * |s| * r ^ p * r ^ n := by
        simp only [r]
        rw [pow_succ', pow_add, pow_add, mul_pow, mul_pow]
        ring

/-- At `s = 0`, `W.scaledLeakageRadius H p 0 = 0`. -/
@[simp]
theorem scaledLeakageRadius_zero (H : LocalHamiltonian E V) (W : ProductFormula H.M) (p : ℕ) :
    W.scaledLeakageRadius H p 0 = 0 := by
  rw [W.scaledLeakageRadius_eq]
  simp

/-- Monotonicity of `W.scaledLeakageRadius H p` on `[0, s₂]` inside the convergence radius. -/
theorem scaledLeakageRadius_mono (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    (hconv : s₂ * leakageConvRate H W < 1) :
    W.scaledLeakageRadius H p s₁ ≤ W.scaledLeakageRadius H p s₂ := by
  have hs₂ : 0 ≤ s₂ := hs₁.trans hle
  have hconv₁ : |s₁| * leakageConvRate H W < 1 := by
    rw [abs_of_nonneg hs₁]
    exact (mul_le_mul_of_nonneg_right hle (leakageConvRate_nonneg H W)).trans_lt hconv
  have hconv₂ : |s₂| * leakageConvRate H W < 1 := by
    rw [abs_of_nonneg hs₂]
    exact hconv
  rw [W.scaledLeakageRadius_eq, W.scaledLeakageRadius_eq]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (summable_scaledLeakageRadius_terms H W p hconv₁)
    (summable_scaledLeakageRadius_terms H W p hconv₂)
  have h1 := H.ell_nonneg (p + n)
  have h2 := W.fWeightSumI_nonneg p (p + n)
  gcongr

/-- Monotonicity of `W.leakageRadius H p` on `[0, s₂]` inside the convergence radius. -/
theorem leakageRadius_mono (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    (hconv : s₂ * leakageConvRate H W < 1) :
    W.leakageRadius H p s₁ ≤ W.leakageRadius H p s₂ := by
  rw [W.leakageRadius_eq, W.leakageRadius_eq]
  exact div_le_div_of_nonneg_right (scaledLeakageRadius_mono H W p hs₁ hle hconv) H.lambda_pos.le

/-- Explicit geometric-series upper bound on `\lambda R^{\mathcal{W}}(s)`
(Supplemental Material Eq. (24)). -/
theorem scaledLeakageRadius_le_geom (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1) :
    W.scaledLeakageRadius H p s ≤
      (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * (s * leakageConvRate H W) ^ p /
        (((p + 1 : ℕ) : ℝ) * (1 - s * leakageConvRate H W)) := by
  set r : ℝ := s * leakageConvRate H W
  have hr0 : 0 ≤ r := mul_nonneg hs0 (leakageConvRate_nonneg H W)
  have hconv_abs : |s| * leakageConvRate H W < 1 := by
    rw [abs_of_nonneg hs0]
    exact hconv
  have hgeom : Summable fun n : ℕ ↦
      ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ p / ((p + 1 : ℕ) : ℝ)) * r ^ n :=
    (summable_geometric_of_lt_one hr0 hconv).mul_left _
  rw [W.scaledLeakageRadius_eq]
  have hle : ∀ n : ℕ,
      H.ell (p + n) * (s ^ (p + n + 1) / ((p + n + 1 : ℕ) : ℝ)) * W.fWeightSumI p (p + n) ≤
        ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ p / ((p + 1 : ℕ) : ℝ)) * r ^ n := by
    intro n
    have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos p)
    have hden_le : ((p + 1 : ℕ) : ℝ) ≤ ((p + n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p + 1 ≤ p + n + 1)
    have hdiv : s ^ (p + n + 1) / ((p + n + 1 : ℕ) : ℝ) ≤
        s ^ (p + n + 1) / ((p + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg hs0 _) hp1_pos hden_le
    calc H.ell (p + n) * (s ^ (p + n + 1) / ((p + n + 1 : ℕ) : ℝ)) * W.fWeightSumI p (p + n)
        ≤ H.ell (p + n) * (s ^ (p + n + 1) / ((p + 1 : ℕ) : ℝ)) * W.fWeightSumI p (p + n) := by
          have h1 := H.ell_nonneg (p + n)
          have h2 := W.fWeightSumI_nonneg p (p + n)
          gcongr
      _ = (H.ell (p + n) * W.fWeightSumI p (p + n)) * (s ^ (p + n + 1) / ((p + 1 : ℕ) : ℝ)) := by
          ring
      _ ≤ ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ (p + n)) *
            (s ^ (p + n + 1) / ((p + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (ell_mul_fWeightSumI_le H W p (p + n)) (by positivity)
      _ = ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ p / ((p + 1 : ℕ) : ℝ)) *
            r ^ n := by
          simp only [r]
          rw [pow_succ', pow_add, pow_add, mul_pow, mul_pow]
          ring
  calc ∑' n : ℕ, H.ell (p + n) * (s ^ (p + n + 1) / ((p + n + 1 : ℕ) : ℝ)) *
          W.fWeightSumI p (p + n)
      ≤ ∑' n : ℕ, ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ p / ((p + 1 : ℕ) : ℝ)) *
          r ^ n :=
        Summable.tsum_le_tsum hle (summable_scaledLeakageRadius_terms H W p hconv_abs) hgeom
    _ = ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ p / ((p + 1 : ℕ) : ℝ)) *
          (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hconv]
    _ = (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ p /
          (((p + 1 : ℕ) : ℝ) * (1 - r)) := by
        rw [← div_eq_mul_inv, div_div]

/-- Leading-order decomposition of `R^{\mathcal{W}}(s)` (Section II Eq. (6),
Supplemental Material Eq. (25)):
`R^{\mathcal{W}}(s) = \frac{\ell_p}{\lambda (p+1)} (\sum |f_p|) s^{p+1} + \mathcal{O}(L s^{p+2})`.
-/
theorem leakageRadius_eq_leading_add_tail (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1) :
    W.leakageRadius H p s =
      W.leadingLeakageCoeff H p * s ^ (p + 1) +
        (∑' n : ℕ, H.ell (p + (n + 1)) * (s ^ (p + (n + 1) + 1) / ((p + (n + 1) + 1 : ℕ) : ℝ)) *
          W.fWeightSumI p (p + (n + 1))) / H.lambda := by
  have hconv_abs : |s| * leakageConvRate H W < 1 := by
    rw [abs_of_nonneg hs0]
    exact hconv
  have hsum := summable_scaledLeakageRadius_terms H W p hconv_abs
  rw [W.leakageRadius_eq, W.scaledLeakageRadius_eq, hsum.tsum_eq_zero_add, add_div]
  congr 1
  rw [W.leadingLeakageCoeff_eq, Nat.add_zero, W.fWeightSumI_eq_fWeightSum_at_order]
  ring

/-- Explicit `\mathcal{O}(L s^{p+2})` tail bound for `R^{\mathcal{W}}(s)` beyond leading order
(Section II Eq. (6), Supplemental Material Eq. (25)). -/
theorem leakageRadius_sub_leading_le (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1) :
    W.leakageRadius H p s - W.leadingLeakageCoeff H p * s ^ (p + 1) ≤
      (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * (s * leakageConvRate H W) ^ (p + 1) /
        (H.lambda * ((p + 2 : ℕ) : ℝ) * (1 - s * leakageConvRate H W)) := by
  rw [leakageRadius_eq_leading_add_tail H W p hs0 hconv, add_sub_cancel_left]
  set r : ℝ := s * leakageConvRate H W
  have hr0 : 0 ≤ r := mul_nonneg hs0 (leakageConvRate_nonneg H W)
  have hconv_abs : |s| * leakageConvRate H W < 1 := by
    rw [abs_of_nonneg hs0]
    exact hconv
  have hsum_tail : Summable fun n : ℕ ↦
      H.ell (p + (n + 1)) * (s ^ (p + (n + 1) + 1) / ((p + (n + 1) + 1 : ℕ) : ℝ)) *
        W.fWeightSumI p (p + (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_scaledLeakageRadius_terms H W p hconv_abs)
  have hgeom : Summable fun n : ℕ ↦
      ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ (p + 1) / ((p + 2 : ℕ) : ℝ)) *
        r ^ n :=
    (summable_geometric_of_lt_one hr0 hconv).mul_left _
  have hle : ∀ n : ℕ,
      H.ell (p + (n + 1)) * (s ^ (p + (n + 1) + 1) / ((p + (n + 1) + 1 : ℕ) : ℝ)) *
        W.fWeightSumI p (p + (n + 1)) ≤
        ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ (p + 1) / ((p + 2 : ℕ) : ℝ)) *
          r ^ n := by
    intro n
    have hp2_pos : (0 : ℝ) < ((p + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (p + 1))
    have hden_le : ((p + 2 : ℕ) : ℝ) ≤ ((p + (n + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p + 2 ≤ p + (n + 1) + 1)
    have hdiv : s ^ (p + (n + 1) + 1) / ((p + (n + 1) + 1 : ℕ) : ℝ) ≤
        s ^ (p + (n + 1) + 1) / ((p + 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg hs0 _) hp2_pos hden_le
    calc H.ell (p + (n + 1)) * (s ^ (p + (n + 1) + 1) / ((p + (n + 1) + 1 : ℕ) : ℝ)) *
            W.fWeightSumI p (p + (n + 1))
        ≤ H.ell (p + (n + 1)) * (s ^ (p + (n + 1) + 1) / ((p + 2 : ℕ) : ℝ)) *
            W.fWeightSumI p (p + (n + 1)) := by
          have h1 := H.ell_nonneg (p + (n + 1))
          have h2 := W.fWeightSumI_nonneg p (p + (n + 1))
          gcongr
      _ = (H.ell (p + (n + 1)) * W.fWeightSumI p (p + (n + 1))) *
            (s ^ (p + (n + 1) + 1) / ((p + 2 : ℕ) : ℝ)) := by ring
      _ ≤ ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ (p + (n + 1))) *
            (s ^ (p + (n + 1) + 1) / ((p + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (ell_mul_fWeightSumI_le H W p (p + (n + 1))) (by positivity)
      _ = ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ (p + 1) / ((p + 2 : ℕ) : ℝ)) *
            r ^ n := by
          simp only [r]
          have hpow1 : p + (n + 1) = (p + 1) + n := by omega
          rw [hpow1, pow_succ', pow_add, pow_add, mul_pow, mul_pow]
          ring
  have htsum :
      (∑' n : ℕ, H.ell (p + (n + 1)) * (s ^ (p + (n + 1) + 1) / ((p + (n + 1) + 1 : ℕ) : ℝ)) *
          W.fWeightSumI p (p + (n + 1))) ≤
      (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ (p + 1) /
        (((p + 2 : ℕ) : ℝ) * (1 - r)) := by
    calc _ ≤ ∑' n : ℕ,
            ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ (p + 1) / ((p + 2 : ℕ) : ℝ)) *
              r ^ n := Summable.tsum_le_tsum hle hsum_tail hgeom
      _ = ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ (p + 1) / ((p + 2 : ℕ) : ℝ)) *
            (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hconv]
      _ = (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ (p + 1) /
            (((p + 2 : ℕ) : ℝ) * (1 - r)) := by rw [← div_eq_mul_inv, div_div]
  calc (∑' n : ℕ, H.ell (p + (n + 1)) * (s ^ (p + (n + 1) + 1) / ((p + (n + 1) + 1 : ℕ) : ℝ)) *
            W.fWeightSumI p (p + (n + 1))) / H.lambda
      ≤ ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ (p + 1) /
          (((p + 2 : ℕ) : ℝ) * (1 - r))) / H.lambda :=
        div_le_div_of_nonneg_right htsum H.lambda_pos.le
    _ = (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * r ^ (p + 1) /
          (H.lambda * ((p + 2 : ℕ) : ℝ) * (1 - r)) := by
        rw [div_div]
        congr 1
        ring

/-- Derivative of `W.scaledLeakageRadius H p` on `[0, s]` inside the convergence radius:
`\frac{d}{d\sigma} (\lambda R^{\mathcal{W}}(\sigma)) = \mathrm{leakageRate}(\sigma)`. -/
theorem hasDerivAt_scaledLeakageRadius (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) s) :
    HasDerivAt (W.scaledLeakageRadius H p) (leakageRate H W p σ) σ := by
  have hexR : ∃ R : ℝ, s < R ∧ R * leakageConvRate H W < 1 := by
    by_cases hcr : leakageConvRate H W = 0
    · exact ⟨s + 1, by linarith, by simp [hcr]⟩
    · have hcr_pos : 0 < leakageConvRate H W :=
        lt_of_le_of_ne (leakageConvRate_nonneg H W) (Ne.symm hcr)
      refine ⟨(s + 1 / leakageConvRate H W) / 2, ?_, ?_⟩
      · have : s < 1 / leakageConvRate H W := (lt_div_iff₀ hcr_pos).mpr hconv
        linarith
      · have h1 : (s + 1 / leakageConvRate H W) / 2 * leakageConvRate H W =
            (s * leakageConvRate H W + 1) / 2 := by field_simp [hcr_pos.ne']
        linarith
  obtain ⟨R, hsR, hRconv⟩ := hexR
  have hRpos : 0 < R := lt_of_le_of_lt hs0 hsR
  set rR : ℝ := R * leakageConvRate H W
  have hrR0 : 0 ≤ rR := mul_nonneg hRpos.le (leakageConvRate_nonneg H W)
  have hu : Summable fun d : ℕ ↦
      (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * rR ^ p * rR ^ d :=
    (summable_geometric_of_lt_one hrR0 hRconv).mul_left _
  have hderiv : ∀ (d : ℕ) (x : ℝ), x ∈ Metric.ball (0 : ℝ) R →
      HasDerivAt
        (fun t : ℝ ↦ H.ell (p + d) * (t ^ (p + d + 1) / ((p + d + 1 : ℕ) : ℝ)) *
          W.fWeightSumI p (p + d))
        (H.ell (p + d) * x ^ (p + d) * W.fWeightSumI p (p + d)) x := by
    intro d x _
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (p + d + 1) / ((p + d + 1 : ℕ) : ℝ))
        (x ^ (p + d)) x := by
      have h1 := (hasDerivAt_pow (p + d + 1) x).div_const (((p + d + 1 : ℕ) : ℝ))
      refine h1.congr_deriv ?_
      have hne : ((p + d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (p + d))
      simp only [Nat.add_sub_cancel]
      field_simp [hne]
    exact ((hpow.const_mul (H.ell (p + d))).mul_const (W.fWeightSumI p (p + d)))
  have hbound : ∀ (d : ℕ) (x : ℝ), x ∈ Metric.ball (0 : ℝ) R →
      ‖H.ell (p + d) * x ^ (p + d) * W.fWeightSumI p (p + d)‖ ≤
        (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * rR ^ p * rR ^ d := by
    intro d x hx
    have hxR : |x| ≤ R := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hx).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (H.ell_nonneg _),
      abs_of_nonneg (W.fWeightSumI_nonneg _ _), abs_pow]
    calc H.ell (p + d) * |x| ^ (p + d) * W.fWeightSumI p (p + d)
        ≤ H.ell (p + d) * R ^ (p + d) * W.fWeightSumI p (p + d) := by
          have h1 := H.ell_nonneg (p + d)
          have h2 := W.fWeightSumI_nonneg p (p + d)
          gcongr
      _ = (H.ell (p + d) * W.fWeightSumI p (p + d)) * R ^ (p + d) := by ring
      _ ≤ ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ (p + d)) *
            R ^ (p + d) :=
          mul_le_mul_of_nonneg_right (ell_mul_fWeightSumI_le H W p (p + d)) (by positivity)
      _ = (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * rR ^ p * rR ^ d := by
          simp only [rR]
          rw [pow_add, mul_pow, mul_pow]
          ring
  have hσ_ball : σ ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
    exact lt_of_le_of_lt hσ.2 hsR
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := by simp [hRpos]
  have h0_sum : Summable fun d : ℕ ↦
      H.ell (p + d) * ((0 : ℝ) ^ (p + d + 1) / ((p + d + 1 : ℕ) : ℝ)) *
        W.fWeightSumI p (p + d) := by
    simp [summable_zero]
  have hfun : W.scaledLeakageRadius H p = fun t : ℝ ↦
      ∑' d : ℕ, H.ell (p + d) * (t ^ (p + d + 1) / ((p + d + 1 : ℕ) : ℝ)) *
        W.fWeightSumI p (p + d) :=
    funext fun t ↦ W.scaledLeakageRadius_eq H p t
  rw [hfun, leakageRate]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hderiv hbound h0_ball h0_sum hσ_ball

/-- Continuity of `leakageRate` on `[0, s]` inside the convergence radius. -/
theorem continuousOn_leakageRate (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1) :
    ContinuousOn (leakageRate H W p) (Set.Icc (0 : ℝ) s) := by
  set r : ℝ := s * leakageConvRate H W
  have hr0 : 0 ≤ r := mul_nonneg hs0 (leakageConvRate_nonneg H W)
  have hu : Summable fun d : ℕ ↦
      (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * r ^ p * r ^ d :=
    (summable_geometric_of_lt_one hr0 hconv).mul_left _
  unfold leakageRate
  refine continuousOn_tsum (fun d ↦ ?_) hu fun d x hx ↦ ?_
  · exact ((continuous_const.mul (continuous_pow (p + d))).mul continuous_const).continuousOn
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (H.ell_nonneg _),
      abs_of_nonneg (W.fWeightSumI_nonneg _ _), abs_pow, abs_of_nonneg hx.1]
    calc H.ell (p + d) * x ^ (p + d) * W.fWeightSumI p (p + d)
        ≤ H.ell (p + d) * s ^ (p + d) * W.fWeightSumI p (p + d) := by
          have h1 := H.ell_nonneg (p + d)
          have h2 := W.fWeightSumI_nonneg p (p + d)
          have hx0 := hx.1
          have hxs := hx.2
          gcongr
      _ = (H.ell (p + d) * W.fWeightSumI p (p + d)) * s ^ (p + d) := by ring
      _ ≤ ((H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ (p + d)) *
            s ^ (p + d) :=
          mul_le_mul_of_nonneg_right (ell_mul_fWeightSumI_le H W p (p + d)) (by positivity)
      _ = (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * r ^ p * r ^ d := by
          simp only [r]
          rw [pow_add, mul_pow, mul_pow]
          ring

end LeakageRadiusProperties

/-! ### Imaginary-Time Conjugation and Dyson-Series Leakage Bound -/

section ProductFormulaLeakage

/-- The imaginary-time conjugation continuous linear map `A ↦ e^{\lambda H} A e^{-\lambda H}`
on `E →L[ℂ] E`. -/
private def imagConjCLM (H : LocalHamiltonian E V) : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
  ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip
      (NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp))).comp
    ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E))
      (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp)))

private theorem imagConjCLM_apply (H : LocalHamiltonian E V) (A : E →L[ℂ] E) :
    imagConjCLM H A =
      NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * A *
        NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) := rfl

private theorem exp_lambda_mul_neg (H : LocalHamiltonian E V) :
    NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) *
      NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) = 1 := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hcomm : Commute ((H.lambda : ℂ) • H.totalOp) ((-(H.lambda : ℂ)) • H.totalOp) :=
    (Commute.refl H.totalOp).smul_left _ |>.smul_right _
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

private theorem exp_neg_lambda_mul (H : LocalHamiltonian E V) :
    NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) *
      NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) = 1 := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hcomm : Commute ((-(H.lambda : ℂ)) • H.totalOp) ((H.lambda : ℂ) • H.totalOp) :=
    (Commute.refl H.totalOp).smul_left _ |>.smul_right _
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

private theorem imagConjCLM_one (H : LocalHamiltonian E V) :
    imagConjCLM H 1 = 1 := by
  rw [imagConjCLM_apply, mul_one, exp_lambda_mul_neg]

private theorem imagConjCLM_mul (H : LocalHamiltonian E V) (A B : E →L[ℂ] E) :
    imagConjCLM H (A * B) = imagConjCLM H A * imagConjCLM H B := by
  rw [imagConjCLM_apply, imagConjCLM_apply, imagConjCLM_apply]
  calc NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * (A * B) *
          NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)
      = NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * A * 1 * B *
          NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) := by simp only [mul_one, mul_assoc]
    _ = NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * A *
          (NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) *
            NormedSpace.exp ((H.lambda : ℂ) • H.totalOp)) * B *
          NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) := by rw [exp_neg_lambda_mul]
    _ = (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * A *
          NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
        (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * B *
          NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) := by simp only [mul_assoc]

/-- Imaginary-time conjugation bound on a single supported operator:
`\|e^{\lambda H} u e^{-\lambda H}\| \le \|u\| e^{2 \lambda |S| d J}`. -/
private theorem norm_imagConj_supportedOp_le (H : LocalHamiltonian E V) (u : SupportedOp H) :
    ‖imagConjCLM H u.op‖ ≤
      ‖u.op‖ * Real.exp (2 * H.lambda * ((u.supp.card : ℝ) * (H.d : ℝ) * H.J)) := by
  rw [imagConjCLM_apply]
  exact norm_exp_conj_le_of_supp H u.op u.supp u.comm_outside

/-- Imaginary-time conjugation bound on any order-`n` nested commutator (`n ≥ 1`):
`\|e^{\lambda H} [H_{m_n}, \dots, [H_{m_1}, H_m]\dots] e^{-\lambda H}\| \le \ell_n`. -/
theorem norm_imagConj_nestedCommFin_le (H : LocalHamiltonian E V) {n : ℕ} (hn : 1 ≤ n)
    (seq : Fin n → Fin H.M) (m : Fin H.M) :
    ‖NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * nestedCommFin H.groupOp seq m *
        NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)‖ ≤ H.ell n := by
  change ‖imagConjCLM H (nestedCommFin H.groupOp seq m)‖ ≤ H.ell n
  obtain ⟨ts, hsum, hlen, hsupp, hnorm⟩ := exists_supportedOp_decomp_nestedCommFin H hn seq m
  rw [← hsum]
  have hlist : ∀ l : List (SupportedOp H),
      (∀ u ∈ l, u.supp.card ≤ (n + 1) * H.k) →
      (∀ u ∈ l, ‖u.op‖ ≤ H.J ^ (n + 1)) →
      ‖imagConjCLM H (l.map (·.op)).sum‖ ≤
        (l.length : ℝ) * H.J ^ (n + 1) * Real.exp ((n + 1 : ℕ) : ℝ) := by
    intro l hs hn'
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, map_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha_supp : (a.supp.card : ℝ) ≤ (((n + 1) * H.k : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hs a (List.mem_cons_self ..))
      have ha_norm : ‖a.op‖ ≤ H.J ^ (n + 1) := hn' a (List.mem_cons_self ..)
      have ha_exp : Real.exp (2 * H.lambda * ((a.supp.card : ℝ) * (H.d : ℝ) * H.J)) ≤
          Real.exp ((n + 1 : ℕ) : ℝ) := by
        rw [← two_mul_lambda_mul_supp_eq H n]
        apply Real.exp_le_exp.mpr
        have hlam := H.lambda_pos.le
        have hd : (0 : ℝ) ≤ H.d := Nat.cast_nonneg _
        have hJ := H.J_pos.le
        gcongr
      have ha : ‖imagConjCLM H a.op‖ ≤ H.J ^ (n + 1) * Real.exp ((n + 1 : ℕ) : ℝ) :=
        (norm_imagConj_supportedOp_le H a).trans
          (mul_le_mul ha_norm ha_exp (Real.exp_pos _).le (pow_nonneg H.J_pos.le _))
      have ht := ih (fun u hu ↦ hs u (List.mem_cons_of_mem a hu))
        (fun u hu ↦ hn' u (List.mem_cons_of_mem a hu))
      calc ‖imagConjCLM H a.op + imagConjCLM H (t.map (·.op)).sum‖
          ≤ ‖imagConjCLM H a.op‖ + ‖imagConjCLM H (t.map (·.op)).sum‖ := norm_add_le _ _
        _ ≤ H.J ^ (n + 1) * Real.exp ((n + 1 : ℕ) : ℝ) +
              (t.length : ℝ) * H.J ^ (n + 1) * Real.exp ((n + 1 : ℕ) : ℝ) := add_le_add ha ht
        _ = ((t.length : ℝ) + 1) * H.J ^ (n + 1) * Real.exp ((n + 1 : ℕ) : ℝ) := by ring
  have hlen_cast : (ts.length : ℝ) ≤
      (H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ) := by
    exact_mod_cast hlen
  have hJ := H.J_pos.le
  calc ‖imagConjCLM H (ts.map (·.op)).sum‖
      ≤ (ts.length : ℝ) * H.J ^ (n + 1) * Real.exp ((n + 1 : ℕ) : ℝ) := hlist ts hsupp hnorm
    _ ≤ ((H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ)) *
          H.J ^ (n + 1) * Real.exp ((n + 1 : ℕ) : ℝ) := by gcongr
    _ = H.ell n := ell_eq_table_prod H n

/-- Imaginary-time conjugation bound on the interaction-picture error `\mathcal{E}^I(\sigma)`:
`\|e^{\lambda H} \mathcal{E}^I(\sigma) e^{-\lambda H}\| \le \mathrm{leakageRate}(\sigma)`. -/
private theorem norm_imagConj_interactionErrorOp_le (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσconv : σ * leakageConvRate H W < 1) :
    ‖imagConjCLM H ((-Complex.I) • W.interactionErrorOp H σ)‖ ≤ leakageRate H W p σ := by
  rw [map_smul, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hhas := (interactionErrorOp_hasSum_of_isOrder H W hp σ).map (imagConjCLM H)
    (imagConjCLM H).continuous
  have hσconv_abs : |σ| * leakageConvRate H W < 1 := by
    rw [abs_of_nonneg hσ0]
    exact hσconv
  have hdom := summable_leakageRate_terms H W p hσconv_abs
  have hterm : ∀ d : ℕ,
      ‖imagConjCLM H (((-Complex.I * (σ : ℂ)) ^ (p + d)) • W.interactionErrorCoeff H p (p + d))‖ ≤
        H.ell (p + d) * σ ^ (p + d) * W.fWeightSumI p (p + d) := by
    intro d
    rw [map_smul, norm_smul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ0]
    have hcoeff : ‖imagConjCLM H (W.interactionErrorCoeff H p (p + d))‖ ≤
        H.ell (p + d) * W.fWeightSumI p (p + d) := by
      rw [W.interactionErrorCoeff_eq, map_sum]
      calc ‖∑ m : Fin H.M, imagConjCLM H (∑ seq : Fin (p + d) → Fin H.M,
              (W.fCoeffI p (p + d) seq m : ℂ) • nestedCommFin H.groupOp seq m)‖
          ≤ ∑ m : Fin H.M, ‖∑ seq : Fin (p + d) → Fin H.M,
              (W.fCoeffI p (p + d) seq m : ℂ) • imagConjCLM H (nestedCommFin H.groupOp seq m)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
            simp only [map_sum, map_smul, le_rfl]
        _ ≤ ∑ m : Fin H.M, ∑ seq : Fin (p + d) → Fin H.M,
              |W.fCoeffI p (p + d) seq m| * H.ell (p + d) := by
            refine Finset.sum_le_sum fun m _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun seq _ ↦ ?_)
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : 1 ≤ p + d := by have := hp.one_le; omega
            exact mul_le_mul_of_nonneg_left (norm_imagConj_nestedCommFin_le H h1 seq m)
              (abs_nonneg _)
        _ = H.ell (p + d) * W.fWeightSumI p (p + d) := by
            rw [W.fWeightSumI_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun seq _ ↦ mul_comm _ _
    calc σ ^ (p + d) * ‖imagConjCLM H (W.interactionErrorCoeff H p (p + d))‖
        ≤ σ ^ (p + d) * (H.ell (p + d) * W.fWeightSumI p (p + d)) :=
          mul_le_mul_of_nonneg_left hcoeff (pow_nonneg hσ0 _)
      _ = H.ell (p + d) * σ ^ (p + d) * W.fWeightSumI p (p + d) := by ring
  have hnorm_sum := hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [← hhas.tsum_eq, leakageRate]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (Summable.tsum_le_tsum hterm hnorm_sum hdom)

/-- The imaginary-time conjugation automorphism maps the left Dyson series of `q` to the left
Dyson series of `imagConjCLM H ∘ q`. -/
private theorem imagConj_dysonSeriesLeft (H : LocalHamiltonian E V)
    {q : ℝ → E →L[ℂ] E} (hq : Continuous q) (s : ℝ) :
    imagConjCLM H (TauCeti.dysonSeriesLeft q s) =
      TauCeti.dysonSeriesLeft (fun t ↦ imagConjCLM H (q t)) s := by
  have hq' : Continuous fun t ↦ imagConjCLM H (q t) := (imagConjCLM H).continuous.comp hq
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun τ ↦ imagConjCLM H (TauCeti.dysonSeriesLeft q τ))
        (imagConjCLM H (q t) * imagConjCLM H (TauCeti.dysonSeriesLeft q t)) t := by
    intro t
    have hfun : (fun τ ↦ imagConjCLM H (TauCeti.dysonSeriesLeft q τ)) =
        fun τ ↦ NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * TauCeti.dysonSeriesLeft q τ *
          NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) := rfl
    rw [hfun]
    have h1 := ((TauCeti.hasDerivAt_dysonSeriesLeft hq t).const_mul
      (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp))).mul_const
      (NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp))
    refine h1.congr_deriv ?_
    rw [← imagConjCLM_apply, ← imagConjCLM_mul]
  have h := TauCeti.eq_dysonSeriesLeft_mul hq' hderiv s
  simpa [imagConjCLM_one] using h

/-- The `j`-th term of the left Dyson series of a path `q`. -/
private def leftDysonTerm (q : ℝ → E →L[ℂ] E) (j : ℕ) (t : ℝ) : E →L[ℂ] E :=
  MulOpposite.unop (TauCeti.dysonTerm (fun σ ↦ MulOpposite.op (q σ)) j t)

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
private theorem leftDysonTerm_zero (q : ℝ → E →L[ℂ] E) (t : ℝ) :
    leftDysonTerm q 0 t = 1 := by
  simp [leftDysonTerm]

omit [FiniteDimensional ℂ E] in
private theorem leftDysonTerm_succ {q : ℝ → E →L[ℂ] E} (hq : Continuous q) (j : ℕ) (t : ℝ) :
    leftDysonTerm q (j + 1) t = ∫ σ in (0 : ℝ)..t, q σ * leftDysonTerm q j σ := by
  unfold leftDysonTerm
  rw [TauCeti.dysonTerm_succ]
  have hop : Continuous fun σ ↦ MulOpposite.op (q σ) := MulOpposite.continuous_op.comp hq
  have hint : IntervalIntegrable
      (fun σ ↦ TauCeti.dysonTerm (fun τ ↦ MulOpposite.op (q τ)) j σ * MulOpposite.op (q σ))
      MeasureTheory.volume 0 t :=
    ((TauCeti.continuous_dysonTerm hop j).mul hop).intervalIntegrable 0 t
  let unopCLM : MulOpposite (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
    (MulOpposite.opContinuousLinearEquiv ℝ).symm.toContinuousLinearMap
  have hcomm := unopCLM.intervalIntegral_comp_comm hint
  simpa [unopCLM] using hcomm.symm

omit [FiniteDimensional ℂ E] in
private theorem hasSum_leftDysonTerm {q : ℝ → E →L[ℂ] E} (hq : Continuous q) (t : ℝ) :
    HasSum (fun j : ℕ ↦ leftDysonTerm q j t) (TauCeti.dysonSeriesLeft q t) := by
  have hop : Continuous fun σ ↦ MulOpposite.op (q σ) := MulOpposite.continuous_op.comp hq
  let unopCLM : MulOpposite (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
    (MulOpposite.opContinuousLinearEquiv ℝ).symm.toContinuousLinearMap
  have h := (TauCeti.hasSum_dysonSeries hop t).map unopCLM unopCLM.continuous
  have htarget : unopCLM (TauCeti.dysonSeries (fun σ ↦ MulOpposite.op (q σ)) t) =
      TauCeti.dysonSeriesLeft q t := by
    rw [← TauCeti.op_dysonSeriesLeft]
    rfl
  rw [htarget] at h
  exact h.congr_fun fun j ↦ rfl

/-- Inductive norm bound on each term of the imaginary-time-conjugated interaction Dyson series:
`\|leftDysonTerm (\Phi \circ (-i \mathcal{E}^I)) j t\| \le (\lambda R^{\mathcal{W}}(t))^j / j!`. -/
private theorem norm_leftDysonTerm_imagConj_le (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1) :
    ∀ (j : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) s →
      ‖leftDysonTerm (fun τ ↦ imagConjCLM H ((-Complex.I) • W.interactionErrorOp H τ)) j t‖ ≤
        W.scaledLeakageRadius H p t ^ j / (j.factorial : ℝ) := by
  set qConj : ℝ → E →L[ℂ] E := fun τ ↦ imagConjCLM H ((-Complex.I) • W.interactionErrorOp H τ)
  have hqConj : Continuous qConj :=
    (imagConjCLM H).continuous.comp ((continuous_interactionErrorOp H W).const_smul (-Complex.I))
  intro j
  induction j with
  | zero =>
    intro t _
    rw [leftDysonTerm_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    intro t ht
    rw [leftDysonTerm_succ hqConj j t]
    have hcont_G : ContinuousOn (W.scaledLeakageRadius H p) (Set.Icc (0 : ℝ) t) := by
      intro x hx
      exact (hasDerivAt_scaledLeakageRadius H W p hs0 hconv
        ⟨hx.1, hx.2.trans ht.2⟩).continuousAt.continuousWithinAt
    have hcont_g : ContinuousOn (leakageRate H W p) (Set.Icc (0 : ℝ) t) :=
      (continuousOn_leakageRate H W p hs0 hconv).mono (Set.Icc_subset_Icc_right ht.2)
    have hint_rhs : IntervalIntegrable
        (fun σ ↦ leakageRate H W p σ * (W.scaledLeakageRadius H p σ ^ j / (j.factorial : ℝ)))
        MeasureTheory.volume 0 t :=
      (hcont_g.mul ((hcont_G.pow j).div_const _)).intervalIntegrable_of_Icc ht.1
    have hpt : ∀ σ ∈ Set.Ioc (0 : ℝ) t,
        ‖qConj σ * leftDysonTerm qConj j σ‖ ≤
          leakageRate H W p σ * (W.scaledLeakageRadius H p σ ^ j / (j.factorial : ℝ)) := by
      intro σ hσ
      have hσ_mem : σ ∈ Set.Icc (0 : ℝ) s := ⟨hσ.1.le, hσ.2.trans ht.2⟩
      have hσ_conv : σ * leakageConvRate H W < 1 :=
        (mul_le_mul_of_nonneg_right hσ_mem.2 (leakageConvRate_nonneg H W)).trans_lt hconv
      calc ‖qConj σ * leftDysonTerm qConj j σ‖
          ≤ ‖qConj σ‖ * ‖leftDysonTerm qConj j σ‖ := norm_mul_le _ _
        _ ≤ leakageRate H W p σ * (W.scaledLeakageRadius H p σ ^ j / (j.factorial : ℝ)) :=
            mul_le_mul (norm_imagConj_interactionErrorOp_le H W hp hσ_mem.1 hσ_conv)
              (ih hσ_mem) (norm_nonneg _)
              (tsum_nonneg fun d ↦ by
                have h1 := H.ell_nonneg (p + d)
                have h2 := W.fWeightSumI_nonneg p (p + d)
                have hσ0 := hσ_mem.1
                positivity)
    have hint_le : ‖∫ σ in (0 : ℝ)..t, qConj σ * leftDysonTerm qConj j σ‖ ≤
        ∫ σ in (0 : ℝ)..t,
          leakageRate H W p σ * (W.scaledLeakageRadius H p σ ^ j / (j.factorial : ℝ)) :=
      intervalIntegral.norm_integral_le_of_norm_le ht.1
        (MeasureTheory.ae_of_all _ hpt)
        hint_rhs
    have hftc :
        (∫ σ in (0 : ℝ)..t,
          leakageRate H W p σ * (W.scaledLeakageRadius H p σ ^ j / (j.factorial : ℝ))) =
        W.scaledLeakageRadius H p t ^ (j + 1) / ((j + 1).factorial : ℝ) := by
      have hderiv_pow : ∀ σ ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun τ ↦ W.scaledLeakageRadius H p τ ^ (j + 1) / ((j + 1).factorial : ℝ))
            (leakageRate H W p σ * (W.scaledLeakageRadius H p σ ^ j / (j.factorial : ℝ))) σ := by
        intro σ hσ
        rw [Set.uIcc_of_le ht.1] at hσ
        have hG := hasDerivAt_scaledLeakageRadius H W p hs0 hconv ⟨hσ.1, hσ.2.trans ht.2⟩
        have h1 := (hG.pow (j + 1)).div_const (((j + 1).factorial : ℝ))
        refine h1.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        have hfne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp [hne, hfne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_pow hint_rhs,
        scaledLeakageRadius_zero, zero_pow (Nat.succ_ne_zero j), zero_div, sub_zero]
    exact hint_le.trans_eq hftc

/-- Sharp imaginary-time conjugation bound on `e^{iHs} \mathcal{W}(s) - 1`:
`\|e^{\lambda H} (e^{iHs} \mathcal{W}(s) - 1) e^{-\lambda H}\|` is at most
`e^{\lambda R^{\mathcal{W}}(s)} - 1`. -/
theorem norm_imagConj_interactionDyson_sub_one_le (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1) :
    ‖NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * (H.timeEvolution (-s) * W.eval H s - 1) *
        NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)‖ ≤
      Real.exp (W.scaledLeakageRadius H p s) - 1 := by
  change ‖imagConjCLM H (H.timeEvolution (-s) * W.eval H s - 1)‖ ≤ _
  set q : ℝ → E →L[ℂ] E := fun τ ↦ (-Complex.I) • W.interactionErrorOp H τ
  set qConj : ℝ → E →L[ℂ] E := fun τ ↦ imagConjCLM H (q τ)
  have hq : Continuous q := (continuous_interactionErrorOp H W).const_smul (-Complex.I)
  have hqConj : Continuous qConj := (imagConjCLM H).continuous.comp hq
  rw [timeEvolution_neg_mul_eval_eq_dysonSeriesLeft H W s, map_sub, imagConjCLM_one,
    imagConj_dysonSeriesLeft H hq s]
  have hsum := hasSum_leftDysonTerm hqConj s
  have htail :
      HasSum (fun j : ℕ ↦ leftDysonTerm qConj (j + 1) s) (TauCeti.dysonSeriesLeft qConj s - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsum
    simpa [leftDysonTerm_zero, add_comm] using h
  have hexp_tail : HasSum (fun j : ℕ ↦
      W.scaledLeakageRadius H p s ^ (j + 1) / ((j + 1).factorial : ℝ))
      (Real.exp (W.scaledLeakageRadius H p s) - 1) := by
    have h0 : HasSum (fun j : ℕ ↦ W.scaledLeakageRadius H p s ^ j / (j.factorial : ℝ))
        (Real.exp (W.scaledLeakageRadius H p s)) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [div_eq_inv_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (W.scaledLeakageRadius H p s)
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    simpa [add_comm] using h1
  have hpt : ∀ j : ℕ, ‖leftDysonTerm qConj (j + 1) s‖ ≤
      W.scaledLeakageRadius H p s ^ (j + 1) / ((j + 1).factorial : ℝ) := fun j ↦
    norm_leftDysonTerm_imagConj_le H W hp hs0 hconv (j + 1) ⟨hs0, le_rfl⟩
  have hnorm_sum := hexp_tail.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  rw [← htail.tsum_eq, ← hexp_tail.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    (Summable.tsum_le_tsum hpt hnorm_sum hexp_tail.summable)

/-- Imaginary-time conjugation norm bound on `\mathcal{W}(s)` itself:
`\|e^{\lambda H} \mathcal{W}(s) e^{-\lambda H}\| \le e^{\lambda R^{\mathcal{W}}(s)}`. -/
theorem norm_imagConj_eval_le (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1) :
    ‖NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * W.eval H s *
        NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)‖ ≤
      Real.exp (W.scaledLeakageRadius H p s) := by
  change ‖imagConjCLM H (W.eval H s)‖ ≤ _
  set q : ℝ → E →L[ℂ] E := fun τ ↦ (-Complex.I) • W.interactionErrorOp H τ
  set qConj : ℝ → E →L[ℂ] E := fun τ ↦ imagConjCLM H (q τ)
  have hq : Continuous q := (continuous_interactionErrorOp H W).const_smul (-Complex.I)
  have hqConj : Continuous qConj := (imagConjCLM H).continuous.comp hq
  have hcomm_U : Commute (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp)) (H.timeEvolution s) := by
    rw [LocalHamiltonian.timeEvolution_eq]
    have h1 : Commute H.totalOp (H.timeEvolution s) := by
      rw [LocalHamiltonian.timeEvolution_eq]
      exact (commute_exp_smul_of_commute (Commute.refl H.totalOp) _).symm
    rw [← LocalHamiltonian.timeEvolution_eq]
    exact commute_exp_smul_of_commute h1 _
  have hconj_U : imagConjCLM H (H.timeEvolution s) = H.timeEvolution s := by
    rw [imagConjCLM_apply, hcomm_U.eq, mul_assoc, exp_lambda_mul_neg, mul_one]
  rw [eval_eq_timeEvolution_mul_interactionDyson H W s, imagConjCLM_mul, hconj_U,
    norm_unitary_mul (H.timeEvolution_mem_unitary s), imagConj_dysonSeriesLeft H hq s]
  have hsum := hasSum_leftDysonTerm hqConj s
  have hexp : HasSum (fun j : ℕ ↦ W.scaledLeakageRadius H p s ^ j / (j.factorial : ℝ))
      (Real.exp (W.scaledLeakageRadius H p s)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_inv_mul] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (W.scaledLeakageRadius H p s)
  have hpt : ∀ j : ℕ, ‖leftDysonTerm qConj j s‖ ≤
      W.scaledLeakageRadius H p s ^ j / (j.factorial : ℝ) := fun j ↦
    norm_leftDysonTerm_imagConj_le H W hp hs0 hconv j ⟨hs0, le_rfl⟩
  have hnorm_sum := hexp.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  rw [← hsum.tsum_eq, ← hexp.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    (Summable.tsum_le_tsum hpt hnorm_sum hexp.summable)

/-- Sharp product-formula energy leakage bound for `\Lambda \le \Lambda'`
(Supplemental Material Eq. (23) intermediate form):
`\|\Pi_{>\Lambda'} \mathcal{W}(s) \Pi_{\le \Lambda}\|` is at most
`(e^{\lambda R^{\mathcal{W}}(s)} - 1) e^{-\lambda(\Lambda' - \Lambda)}`. -/
theorem leakage_productFormula_le_exp_sub_one (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1)
    {Λ Λ' : ℝ} (hΛ : Λ ≤ Λ') :
    W.leakageError H Λ Λ' s ≤
      (Real.exp (W.scaledLeakageRadius H p s) - 1) * Real.exp (-H.lambda * (Λ' - Λ)) := by
  rw [W.leakageError_eq]
  have hcomm_hi : Commute (H.timeEvolution s) (highEnergyProj H.totalOp Λ') := by
    rw [LocalHamiltonian.timeEvolution_eq]
    exact commute_exp_highEnergyProj H.isSelfAdjoint_totalOp _ Λ'
  have hdrop : highEnergyProj H.totalOp Λ' * W.eval H s * lowEnergyProj H.totalOp Λ =
      H.timeEvolution s *
        (highEnergyProj H.totalOp Λ' * (H.timeEvolution (-s) * W.eval H s - 1) *
          lowEnergyProj H.totalOp Λ) := by
    have hmul : H.timeEvolution s * H.timeEvolution (-s) = 1 := by
      rw [← H.timeEvolution_add, add_neg_cancel, H.timeEvolution_eq]
      simp
    rw [mul_sub, sub_mul, mul_one,
      highEnergyProj_mul_lowEnergyProj_of_le H.isSelfAdjoint_totalOp hΛ, sub_zero,
      ← mul_assoc, ← mul_assoc, hcomm_hi.eq]
    calc highEnergyProj H.totalOp Λ' * W.eval H s * lowEnergyProj H.totalOp Λ
        = highEnergyProj H.totalOp Λ' * (1 * W.eval H s) * lowEnergyProj H.totalOp Λ := by simp
      _ = highEnergyProj H.totalOp Λ' *
            ((H.timeEvolution s * H.timeEvolution (-s)) * W.eval H s) *
            lowEnergyProj H.totalOp Λ := by rw [hmul]
      _ = highEnergyProj H.totalOp Λ' * H.timeEvolution s *
            (H.timeEvolution (-s) * W.eval H s) * lowEnergyProj H.totalOp Λ := by
          simp only [mul_assoc]
  rw [hdrop, norm_unitary_mul (H.timeEvolution_mem_unitary s)]
  set D := H.timeEvolution (-s) * W.eval H s - 1
  have hfactor :
      highEnergyProj H.totalOp Λ' * D * lowEnergyProj H.totalOp Λ =
      (highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
        (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * D *
          NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
        (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ) := by
    calc highEnergyProj H.totalOp Λ' * D * lowEnergyProj H.totalOp Λ
        = highEnergyProj H.totalOp Λ' * 1 * D * 1 * lowEnergyProj H.totalOp Λ := by simp
      _ = highEnergyProj H.totalOp Λ' *
            (NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) *
              NormedSpace.exp ((H.lambda : ℂ) • H.totalOp)) * D *
            (NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) *
              NormedSpace.exp ((H.lambda : ℂ) • H.totalOp)) * lowEnergyProj H.totalOp Λ := by
          rw [exp_neg_lambda_mul]
      _ = _ := by simp only [mul_assoc]
  rw [hfactor]
  have h1 := norm_highEnergyProj_mul_exp_neg_le H.isSelfAdjoint_totalOp H.lambda_pos.le Λ'
  have h2 := norm_imagConj_interactionDyson_sub_one_le H W hp hs0 hconv
  have h3 := norm_exp_mul_lowEnergyProj_le H.isSelfAdjoint_totalOp H.lambda_pos.le Λ
  have hsub_nn : 0 ≤ Real.exp (W.scaledLeakageRadius H p s) - 1 := by
    linarith [Real.one_le_exp (W.scaledLeakageRadius_nonneg H p hs0)]
  calc ‖(highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
          (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * D *
            NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
          (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ)‖
      ≤ ‖highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)‖ *
          ‖NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * D *
            NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)‖ *
          ‖NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ‖ := by
        calc _ ≤ ‖(highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
                (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * D *
                  NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp))‖ *
              ‖NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ‖ :=
              norm_mul_le _ _
          _ ≤ _ := by gcongr; exact norm_mul_le _ _
    _ ≤ Real.exp (-H.lambda * Λ') * (Real.exp (W.scaledLeakageRadius H p s) - 1) *
          Real.exp (H.lambda * Λ) := by gcongr
    _ = (Real.exp (W.scaledLeakageRadius H p s) - 1) *
          (Real.exp (-H.lambda * Λ') * Real.exp (H.lambda * Λ)) := by ring
    _ = (Real.exp (W.scaledLeakageRadius H p s) - 1) * Real.exp (-H.lambda * (Λ' - Λ)) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- Sharp product-formula energy leakage bound valid for all `\Lambda, \Lambda' \in \mathbb{R}`:
`\|\Pi_{>\Lambda'} \mathcal{W}(s) \Pi_{\le \Lambda}\|` is at most
`e^{-\lambda(\Lambda' - \Lambda - R^{\mathcal{W}}(s))}`. -/
theorem leakage_productFormula_le_sharp (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1)
    (Λ Λ' : ℝ) :
    W.leakageError H Λ Λ' s ≤
      Real.exp (-H.lambda * (Λ' - Λ - W.leakageRadius H p s)) := by
  rw [W.leakageError_eq]
  have hfactor :
      highEnergyProj H.totalOp Λ' * W.eval H s * lowEnergyProj H.totalOp Λ =
      (highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
        (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * W.eval H s *
          NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
        (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ) := by
    calc highEnergyProj H.totalOp Λ' * W.eval H s * lowEnergyProj H.totalOp Λ
        = highEnergyProj H.totalOp Λ' * 1 * W.eval H s * 1 * lowEnergyProj H.totalOp Λ := by simp
      _ = highEnergyProj H.totalOp Λ' *
            (NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) *
              NormedSpace.exp ((H.lambda : ℂ) • H.totalOp)) * W.eval H s *
            (NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp) *
              NormedSpace.exp ((H.lambda : ℂ) • H.totalOp)) * lowEnergyProj H.totalOp Λ := by
          rw [exp_neg_lambda_mul]
      _ = _ := by simp only [mul_assoc]
  rw [hfactor]
  have h1 := norm_highEnergyProj_mul_exp_neg_le H.isSelfAdjoint_totalOp H.lambda_pos.le Λ'
  have h2 := norm_imagConj_eval_le H W hp hs0 hconv
  have h3 := norm_exp_mul_lowEnergyProj_le H.isSelfAdjoint_totalOp H.lambda_pos.le Λ
  calc ‖(highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
          (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * W.eval H s *
            NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
          (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ)‖
      ≤ ‖highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)‖ *
          ‖NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * W.eval H s *
            NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)‖ *
          ‖NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ‖ := by
        calc _ ≤ ‖(highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)) *
                (NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * W.eval H s *
                  NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp))‖ *
              ‖NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ‖ :=
              norm_mul_le _ _
          _ ≤ _ := by gcongr; exact norm_mul_le _ _
    _ ≤ Real.exp (-H.lambda * Λ') * Real.exp (W.scaledLeakageRadius H p s) *
          Real.exp (H.lambda * Λ) := by gcongr
    _ = Real.exp (-H.lambda * (Λ' - Λ - W.leakageRadius H p s)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have hlr := W.lambda_mul_leakageRadius H p s
        linarith

/-- Product-formula energy leakage bound (Section II Eq. (5) and Supplemental Material Eq. (23)):
for any order-`p` product formula `W`, `s \ge 0` within the convergence radius
`s \cdot J k d e (M + A) < 1`, and any energy cutoffs `\Lambda, \Lambda' \in \mathbb{R}`,
`\|\Pi_{>\Lambda'} \mathcal{W}(s) \Pi_{\le \Lambda}\|` is at most
`e^{-\lambda(\Lambda' - \Lambda - 2 R^{\mathcal{W}}(s))}`. -/
theorem leakage_productFormula_le (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1)
    (Λ Λ' : ℝ) :
    W.leakageError H Λ Λ' s ≤
      Real.exp (-H.lambda * (Λ' - Λ - 2 * W.leakageRadius H p s)) := by
  refine (leakage_productFormula_le_sharp H W hp hs0 hconv Λ Λ').trans ?_
  apply Real.exp_le_exp.mpr
  have hlam := H.lambda_pos.le
  have hR := W.leakageRadius_nonneg H p hs0
  nlinarith

end ProductFormulaLeakage

end Papers.arxiv_2402_10362
