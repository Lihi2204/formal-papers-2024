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

public import Papers.arxiv_2402_10362.CommutatorResolution
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Low-Energy Trotter Cost Scaling and System-Size Exponent Comparisons

This module formalizes Section IV (Eq. (13), Table 1, and Fig. 1) of arXiv:2402.10362:

1. **System-size exponent comparisons** (Section I, Section IV, Table 1, Fig. 1):
   comparing the present work's system-size exponent `(p + 1) / ((p + 1)^2 + p)` against the
   general product-formula exponent `1 / p` (Childs et al. 2021) and the previous low-energy
   exponent `1 / 2 + 1 / (4p + 2)` (Şahinoğlu–Somma 2021), proving that:
   - the present exponent strictly beats both for every order `p \ge 1`, and
   - the previous low-energy exponent beats the general exponent if and only if `p = 1`.
2. **Explicit Trotter-number cost scaling theorem** (Main Eq. (13)):
   for any positive-semidefinite grouped local Hamiltonian `H`, order-`p` product formula `W`,
   simulation time `T > 0`, error tolerance `\epsilon > 0`, and cutoff `\Delta \ge 0`,
   an explicit Trotter number `r \ge 1` achieves
   `\|(\mathcal{W}(T/r)^r - e^{-iHT}) \Pi_{\le \Delta}\| \le \epsilon`
   with `r` bounded by the exact Main Eq. (13) scaling
   `(T\Delta)^{1 + 1/p} / \epsilon^{1/p} + T (T L^{p+1} / \epsilon)^{1 / ((p+1)^2 + p)}`
   up to an explicit degree-4 polylogarithmic factor.
3. **Table 1 specializations** for `p = 1, 2, 3` with exact exponents
   `(2, 6/5, 2/5, 1/5)`, `(3/2, 12/11, 3/11, 1/11)`, and `(4/3, 20/19, 4/19, 1/19)`.

## Main results

- `presentSystemExponent_lt_general`, `presentSystemExponent_lt_previous`,
  `previousLowEnergyExponent_lt_general_iff`: asymptotic system-size exponent comparisons (Fig. 1).
- `trotter_cost_scaling`: explicit Trotter-number bound matching Main Eq. (13).
- `trotter_cost_order_one`, `trotter_cost_order_two`, `trotter_cost_order_three`: Table 1 bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10362

open scoped Nat

/-! ### System-Size Cost Exponents (Section IV, Table 1, and Fig. 1) -/

section ExponentComparisons

/-- Present work's system-size exponent in the Trotter number for an order-`p` product formula
(Section IV Eq. (13) and Fig. 1): `\frac{p + 1}{(p + 1)^2 + p} = \frac{1}{p + 1 + p/(p+1)}`. -/
def presentSystemExponent (p : ℕ) : ℝ :=
  ((p + 1 : ℕ) : ℝ) / (((p + 1 : ℕ) : ℝ) ^ 2 + (p : ℝ))

/-- General (full-space) product-formula system-size exponent `1 / p` (Childs et al. 2021). -/
def generalSystemExponent (p : ℕ) : ℝ :=
  1 / (p : ℝ)

/-- Previous low-energy product-formula system-size exponent `1 / 2 + 1 / (4p + 2)`
(Şahinoğlu–Somma 2021). -/
def previousLowEnergyExponent (p : ℕ) : ℝ :=
  1 / 2 + 1 / (4 * (p : ℝ) + 2)

/-- Equivalent reciprocal form `1 / (p + 1 + p / (p + 1))` from Section IV. -/
theorem presentSystemExponent_eq_inv_form (p : ℕ) :
    presentSystemExponent p = 1 / ((p : ℝ) + 1 + (p : ℝ) / ((p : ℝ) + 1)) := by
  unfold presentSystemExponent
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hden : ((p : ℝ) + 1) ^ 2 + (p : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hp1, hden]

/-- Closed-form ratio `(p + 1) / (2p + 1)` for `previousLowEnergyExponent`. -/
theorem previousLowEnergyExponent_eq (p : ℕ) :
    previousLowEnergyExponent p = ((p : ℝ) + 1) / (2 * (p : ℝ) + 1) := by
  unfold previousLowEnergyExponent
  have h1 : 4 * (p : ℝ) + 2 ≠ 0 := by positivity
  have h2 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- The present work's system-size exponent strictly improves on the general `1 / p` bound
for every product-formula order `p ≥ 1` (Section IV and Fig. 1). -/
theorem presentSystemExponent_lt_general {p : ℕ} (hp : 1 ≤ p) :
    presentSystemExponent p < generalSystemExponent p := by
  unfold presentSystemExponent generalSystemExponent
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hden_pos : 0 < (((p + 1 : ℕ) : ℝ) ^ 2 + (p : ℝ)) := by positivity
  rw [div_lt_div_iff₀ hden_pos hp_pos]
  push_cast
  nlinarith

/-- The present work's system-size exponent strictly improves on the previous low-energy bound
`1 / 2 + 1 / (4p + 2)` for every order `p ≥ 1` (Section IV and Fig. 1). -/
theorem presentSystemExponent_lt_previous {p : ℕ} (hp : 1 ≤ p) :
    presentSystemExponent p < previousLowEnergyExponent p := by
  rw [previousLowEnergyExponent_eq]
  unfold presentSystemExponent
  have hp_ge : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have h1 : 0 < (((p + 1 : ℕ) : ℝ) ^ 2 + (p : ℝ)) := by positivity
  have h2 : 0 < 2 * (p : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  push_cast
  nlinarith

/-- The previous low-energy bound improves on the general `1 / p` scaling if and only if
`p = 1` (Section I, Section IV, and Section V). -/
theorem previousLowEnergyExponent_lt_general_iff {p : ℕ} (hp : 1 ≤ p) :
    previousLowEnergyExponent p < generalSystemExponent p ↔ p = 1 := by
  rw [previousLowEnergyExponent_eq]
  unfold generalSystemExponent
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have h2 : 0 < 2 * (p : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ h2 hp_pos]
  constructor
  · intro hlt
    have hlt' : (p : ℝ) ^ 2 - (p : ℝ) - 1 < 0 := by linarith
    have hlt_nat : p < 2 := by
      by_contra hge
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
      nlinarith
    omega
  · rintro rfl
    norm_num

/-- Table 1 system-size exponent for `p = 1`: `2 / 5`. -/
theorem presentSystemExponent_one : presentSystemExponent 1 = 2 / 5 := by
  unfold presentSystemExponent
  norm_num

/-- Table 1 system-size exponent for `p = 2`: `3 / 11`. -/
theorem presentSystemExponent_two : presentSystemExponent 2 = 3 / 11 := by
  unfold presentSystemExponent
  norm_num

/-- Table 1 system-size exponent for `p = 3`: `4 / 19`. -/
theorem presentSystemExponent_three : presentSystemExponent 3 = 4 / 19 := by
  unfold presentSystemExponent
  norm_num

end ExponentComparisons

/-! ### Explicit Trotter Cost Scaling Theorem (Main Eq. (13) and Table 1) -/

section TrotterCostScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Elementary fourth-power convexity inequality `(a + b)^4 ≤ 8 (a^4 + b^4)` for `a, b ≥ 0`. -/
private theorem add_pow_four_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : 0 ≤ (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Elementary logarithm growth bound `Real.log Q ≤ 8 * Q ^ (1 / 8 : ℝ)` for `0 < Q`. -/
private theorem log_le_eight_mul_rpow {Q : ℝ} (hQ : 0 < Q) :
    Real.log Q ≤ 8 * Q ^ (1 / 8 : ℝ) := by
  have hpos : 0 < Q ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hQ _
  have h1 : Real.log (Q ^ (1 / 8 : ℝ)) ≤ Q ^ (1 / 8 : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow hQ] at h1
  linarith

/-- Three-term power inequality `(a + b + c)^m ≤ (3 a)^m + (3 b)^m + (3 c)^m` for `a, b, c ≥ 0`. -/
private theorem add_add_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (m : ℕ) :
    (a + b + c) ^ m ≤ (3 * a) ^ m + (3 * b) ^ m + (3 * c) ^ m := by
  set M := max (max a b) c
  have hMa : a ≤ M := le_trans (le_max_left a b) (le_max_left _ c)
  have hMb : b ≤ M := le_trans (le_max_right a b) (le_max_left _ c)
  have hMc : c ≤ M := le_max_right _ c
  have hsum : a + b + c ≤ 3 * M := by linarith
  have hpow : (a + b + c) ^ m ≤ (3 * M) ^ m := pow_le_pow_left₀ (by linarith) hsum m
  refine hpow.trans ?_
  have hcases : M = a ∨ M = b ∨ M = c := by
    rcases max_choice (max a b) c with h1 | h2
    · rcases max_choice a b with h3 | h4
      · exact Or.inl (h1.trans h3)
      · exact Or.inr (Or.inl (h1.trans h4))
    · exact Or.inr (Or.inr h2)
  rcases hcases with hM | hM | hM
  · rw [hM]
    have h2 : 0 ≤ (3 * b) ^ m := by positivity
    have h3 : 0 ≤ (3 * c) ^ m := by positivity
    linarith
  · rw [hM]
    have h1 : 0 ≤ (3 * a) ^ m := by positivity
    have h3 : 0 ≤ (3 * c) ^ m := by positivity
    linarith
  · rw [hM]
    have h1 : 0 ≤ (3 * a) ^ m := by positivity
    have h2 : 0 ≤ (3 * b) ^ m := by positivity
    linarith

/-- Leading leakage-radius slope constant
`\alpha_R = \frac{4 e J A (\mathrm{leakageConvRate})^p}{\lambda (p + 1)}` such that
`2 R^{\mathcal{W}}(s) \le \alpha_R L s^{p + 1}` whenever `s \cdot \mathrm{leakageConvRate} \le 1/2`.
-/
def leakageSlopeConst (H : LocalHamiltonian E V) (W : ProductFormula H.M) (p : ℕ) : ℝ :=
  4 * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ p /
    (H.lambda * ((p + 1 : ℕ) : ℝ))

/-- Nonnegativity of `leakageSlopeConst`. -/
theorem leakageSlopeConst_nonneg (H : LocalHamiltonian E V) (W : ProductFormula H.M) (p : ℕ) :
    0 ≤ leakageSlopeConst H W p := by
  unfold leakageSlopeConst
  have hJ := H.J_pos.le
  have hA := W.weightNorm_nonneg
  have hcr := leakageConvRate_nonneg H W
  have hlam := H.lambda_pos.le
  positivity

/-- Linear-in-`L` bound `2 R^{\mathcal{W}}(s) \le \alpha_R L s^{p+1}` for
`s \cdot \mathrm{leakageConvRate} \le 1 / 2`. -/
theorem two_mul_leakageRadius_le_slope (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs_half : s * leakageConvRate H W ≤ 1 / 2) :
    2 * W.leakageRadius H p s ≤ leakageSlopeConst H W p * (H.L : ℝ) * s ^ (p + 1) := by
  have hconv : s * leakageConvRate H W < 1 := by linarith
  have hgeom := scaledLeakageRadius_le_geom H W p hs0 hconv
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - s * leakageConvRate H W := by linarith
  have hlam := H.lambda_pos
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos p)
  have hJ := H.J_pos.le
  have hA := W.weightNorm_nonneg
  have hcr := leakageConvRate_nonneg H W
  rw [W.leakageRadius_eq, leakageSlopeConst]
  have h1 : W.scaledLeakageRadius H p s ≤
      2 * (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ p * s ^ (p + 1) /
        ((p + 1 : ℕ) : ℝ) := by
    refine hgeom.trans ?_
    have hnum_eq :
        (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * s * (s * leakageConvRate H W) ^ p =
        (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ p * s ^ (p + 1) := by
      rw [pow_succ', mul_pow]
      ring
    rw [hnum_eq]
    have hden_mul : ((p + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤
        ((p + 1 : ℕ) : ℝ) * (1 - s * leakageConvRate H W) :=
      mul_le_mul_of_nonneg_left hden_ge hp1_pos.le
    calc _ ≤ (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ p * s ^ (p + 1) /
            (((p + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_mul
      _ = _ := by ring
  calc 2 * (W.scaledLeakageRadius H p s / H.lambda)
      ≤ 2 * ((2 * (H.L : ℝ) * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ p *
          s ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) / H.lambda) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hlam.le) (by norm_num)
    _ = 4 * Real.exp 1 * H.J * W.weightNorm * leakageConvRate H W ^ p /
          (H.lambda * ((p + 1 : ℕ) : ℝ)) * (H.L : ℝ) * s ^ (p + 1) := by
        field_simp [hlam.ne', hp1_pos.ne']
        ring

/-- Uniform `r`-independent bound `K_leak, K_inter, K_tail ≤ K₀` whenever
`s * leakageConvRate H W ≤ 1 / 2`. -/
private theorem uniform_K_bounds (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs_half : s * leakageConvRate H W ≤ 1 / 2) :
    let K₀ : ℝ := (1 + (H.L : ℝ)) ^ 2 * Real.exp (2 + 2 * W.weightNorm)
    max 1 (1 + errorIntegralBound H W p s) ≤ K₀ ∧
    max 1 (intermediateLeakageCoeff H W s) ≤ K₀ ∧
    max 1 (2 * (H.L : ℝ) * W.weightNorm * H.J * s) ≤ K₀ := by
  intro K₀
  have hL0 : (0 : ℝ) ≤ (H.L : ℝ) := Nat.cast_nonneg _
  have hA : 0 ≤ W.weightNorm := W.weightNorm_nonneg
  have hJ : 0 ≤ H.J := H.J_pos.le
  have hexp_ge : 1 ≤ Real.exp (2 + 2 * W.weightNorm) := Real.one_le_exp (by linarith only [hA])
  have hK0_ge1 : 1 ≤ K₀ := by
    dsimp only [K₀]
    have h1 : (1 : ℝ) ≤ (1 + (H.L : ℝ)) ^ 2 := by nlinarith only [hL0]
    nlinarith only [h1, hexp_ge]
  have hs_step_half : s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J ≤ 1 / 2 := by
    have h1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J ≤ s * leakageConvRate H W := by
      rw [leakageConvRate_eq]
      have hM : (0 : ℝ) ≤ (H.M : ℝ) := Nat.cast_nonneg _
      have hk : (0 : ℝ) ≤ (H.k : ℝ) := Nat.cast_nonneg _
      have hd : (0 : ℝ) ≤ (H.d : ℝ) := Nat.cast_nonneg _
      have hMA : W.weightNorm ≤ (H.M : ℝ) + W.weightNorm := by linarith only [hM]
      have heA : W.weightNorm ≤ Real.exp 1 * ((H.M : ℝ) + W.weightNorm) :=
        hMA.trans (le_mul_of_one_le_left (by linarith only [hM, hA]) h1)
      calc s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J
          = (s * H.J * (H.k : ℝ) * (H.d : ℝ)) * W.weightNorm := by ring
        _ ≤ (s * H.J * (H.k : ℝ) * (H.d : ℝ)) * (Real.exp 1 * ((H.M : ℝ) + W.weightNorm)) :=
            mul_le_mul_of_nonneg_left heA (by positivity)
        _ = s * (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1 * ((H.M : ℝ) + W.weightNorm)) := by ring
    linarith only [hle, hs_half]
  have hAJ_le : W.weightNorm * H.J * s ≤ 1 / 2 := by
    have hk1 : (1 : ℝ) ≤ (H.k : ℝ) := Nat.one_le_cast.mpr H.k_pos
    have hd1 : (1 : ℝ) ≤ (H.d : ℝ) := Nat.one_le_cast.mpr H.d_pos
    have h1 : 1 ≤ (H.k : ℝ) * (H.d : ℝ) := by nlinarith only [hk1, hd1]
    calc W.weightNorm * H.J * s
        ≤ (W.weightNorm * H.J * s) * ((H.k : ℝ) * (H.d : ℝ)) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by ring
      _ ≤ 1 / 2 := hs_step_half
  refine ⟨?_, ?_, ?_⟩
  · refine max_le hK0_ge1 ?_
    have herr_le : errorIntegralBound H W p s ≤ (H.L : ℝ) := by
      rw [errorIntegralBound_eq]
      set r_s := s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J
      have hr_nn : 0 ≤ r_s := by positivity
      have hnum_eq :
          (H.L : ℝ) * W.weightNorm * H.J *
            (W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ p * s ^ (p + 1) =
          (H.L : ℝ) * (W.weightNorm * H.J * s) * r_s ^ p := by
        simp only [r_s]
        rw [pow_succ', mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        ring
      rw [hnum_eq]
      have hrp : r_s ^ p ≤ 1 := pow_le_one₀ hr_nn (by linarith only [hs_step_half])
      have hden_ge : (1 / 2 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) * (1 - r_s) := by
        have h1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
        have h2 : (1 / 2 : ℝ) ≤ 1 - r_s := by linarith only [hs_step_half]
        nlinarith only [h1, h2]
      calc (H.L : ℝ) * (W.weightNorm * H.J * s) * r_s ^ p / (((p + 1 : ℕ) : ℝ) * (1 - r_s))
          ≤ (H.L : ℝ) * (1 / 2 : ℝ) * 1 / (1 / 2 : ℝ) := by
            refine (div_le_div_of_nonneg_right ?_ (by linarith only [hden_ge])).trans
              (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge)
            gcongr
        _ = (H.L : ℝ) := by ring
    have hLsq : 1 + (H.L : ℝ) ≤ (1 + (H.L : ℝ)) ^ 2 := by nlinarith only [hL0]
    have h1 : 1 + errorIntegralBound H W p s ≤ (1 + (H.L : ℝ)) ^ 2 := by
      linarith only [herr_le, hLsq]
    exact h1.trans (le_mul_of_one_le_right (sq_nonneg _) hexp_ge)
  · refine max_le hK0_ge1 ?_
    rw [intermediateLeakageCoeff_eq]
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - s * leakageConvRate H W := by linarith only [hs_half]
    have hsq : (W.weightNorm * H.J * s) ^ 2 ≤ 1 / 4 := by
      have hnn : 0 ≤ W.weightNorm * H.J * s := by positivity
      nlinarith only [hnn, hAJ_le]
    have hexp_eq : Real.exp 1 ^ 2 * Real.exp (2 * W.weightNorm) =
        Real.exp (2 + 2 * W.weightNorm) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    have hnum_eq :
        2 * (H.L : ℝ) ^ 2 * (Real.exp 1 * H.J) ^ 2 * (W.weightNorm * s) ^ 2 *
          Real.exp (2 * W.weightNorm) =
        2 * (H.L : ℝ) ^ 2 * (W.weightNorm * H.J * s) ^ 2 * Real.exp (2 + 2 * W.weightNorm) := by
      rw [mul_pow, mul_pow, ← hexp_eq]
      ring
    rw [hnum_eq]
    calc 2 * (H.L : ℝ) ^ 2 * (W.weightNorm * H.J * s) ^ 2 * Real.exp (2 + 2 * W.weightNorm) /
            (1 - s * leakageConvRate H W)
        ≤ 2 * (H.L : ℝ) ^ 2 * (1 / 4 : ℝ) * Real.exp (2 + 2 * W.weightNorm) / (1 / 2 : ℝ) := by
          refine (div_le_div_of_nonneg_right ?_ (by linarith only [hden_ge])).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge)
          gcongr
      _ = (H.L : ℝ) ^ 2 * Real.exp (2 + 2 * W.weightNorm) := by ring
      _ ≤ K₀ := by
          dsimp only [K₀]
          have hLsq : (H.L : ℝ) ^ 2 ≤ (1 + (H.L : ℝ)) ^ 2 := by nlinarith only [hL0]
          exact mul_le_mul_of_nonneg_right hLsq (Real.exp_pos _).le
  · refine max_le hK0_ge1 ?_
    have h1 : 2 * (H.L : ℝ) * W.weightNorm * H.J * s ≤ (H.L : ℝ) := by
      have heq : 2 * (H.L : ℝ) * W.weightNorm * H.J * s =
          2 * (H.L : ℝ) * (W.weightNorm * H.J * s) := by ring
      rw [heq]
      nlinarith only [hL0, hAJ_le]
    have hLsq : (H.L : ℝ) ≤ (1 + (H.L : ℝ)) ^ 2 := by nlinarith only [hL0]
    exact (h1.trans hLsq).trans (le_mul_of_one_le_right (sq_nonneg _) hexp_ge)

/-- Algebraic closure of the self-referential polylogarithmic factor `Q`:
from `Λ_log ≤ A_log * (1 + L_r)^2` and `r ≤ 1 + B₀ + R_T * Q`, we obtain
`Λ_log ^ (1 + 1 / p) ≤ Q`. -/
private theorem polylog_Q_bound {p : ℕ} (hp1 : 1 ≤ p)
    {A_log B₀ R_T K₀ ε r Λ_log : ℝ}
    (hAlog : 1 ≤ A_log) (hB0 : 1 ≤ B₀) (hRT : 0 < R_T) (hK0 : 1 ≤ K₀) (hε : 0 < ε)
    (hr_pos : 0 < r) (hΛ0 : 0 ≤ Λ_log)
    (hΛ_le : Λ_log ≤ A_log * (1 + max 0 (Real.log (6 * r * K₀ / ε))) ^ 2)
    (hr_le : r ≤ 1 + B₀ + R_T *
      max 1 (max (16 * A_log ^ 2 * (1 + max 0 (Real.log (12 * K₀ * (B₀ + R_T) / ε))) ^ 4)
        ((16 * A_log ^ 2 * (8 : ℝ) ^ 4) ^ 2))) :
    Λ_log ^ (1 + 1 / (p : ℝ)) ≤
      max 1 (max (16 * A_log ^ 2 * (1 + max 0 (Real.log (12 * K₀ * (B₀ + R_T) / ε))) ^ 4)
        ((16 * A_log ^ 2 * (8 : ℝ) ^ 4) ^ 2)) := by
  set L_base : ℝ := max 0 (Real.log (12 * K₀ * (B₀ + R_T) / ε))
  set Q : ℝ := max 1 (max (16 * A_log ^ 2 * (1 + L_base) ^ 4) ((16 * A_log ^ 2 * (8 : ℝ) ^ 4) ^ 2))
  set L_r : ℝ := max 0 (Real.log (6 * r * K₀ / ε))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  have hQ_ge1 : 1 ≤ Q := le_max_left _ _
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ_ge1
  have hLr_nn : 0 ≤ L_r := le_max_left _ _
  have hLbase_nn : 0 ≤ L_base := le_max_left _ _
  have hbase_ge1 : 1 ≤ A_log * (1 + L_r) ^ 2 := by nlinarith only [hAlog, hLr_nn]
  have hexp_le2 : 1 + 1 / (p : ℝ) ≤ 2 := by
    have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hp1) hp_pos.le
    linarith only [this]
  have hstep1 : Λ_log ^ (1 + 1 / (p : ℝ)) ≤ A_log ^ 2 * (1 + L_r) ^ 4 := by
    calc Λ_log ^ (1 + 1 / (p : ℝ))
        ≤ (A_log * (1 + L_r) ^ 2) ^ (1 + 1 / (p : ℝ)) :=
          Real.rpow_le_rpow hΛ0 hΛ_le (by positivity)
      _ ≤ (A_log * (1 + L_r) ^ 2) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le2
      _ = (A_log * (1 + L_r) ^ 2) ^ (2 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
      _ = A_log ^ 2 * (1 + L_r) ^ 4 := by ring
  have hr_le_2UQ : r ≤ 2 * (B₀ + R_T) * Q := by
    calc r ≤ 1 + B₀ + R_T * Q := hr_le
      _ ≤ B₀ * Q + B₀ * Q + R_T * Q := by nlinarith only [hB0, hQ_ge1]
      _ ≤ 2 * (B₀ + R_T) * Q := by nlinarith only [hRT, hQ_ge1]
  have hLr_le_sum : L_r ≤ L_base + Real.log Q := by
    have harg_le : 6 * r * K₀ / ε ≤ (12 * K₀ * (B₀ + R_T) / ε) * Q := by
      calc 6 * r * K₀ / ε
          ≤ 6 * (2 * (B₀ + R_T) * Q) * K₀ / ε := by
            have hK0_nn : 0 ≤ K₀ := by linarith only [hK0]
            gcongr
        _ = (12 * K₀ * (B₀ + R_T) / ε) * Q := by ring
    have hlog_Q_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
    refine max_le (add_nonneg hLbase_nn hlog_Q_nn) ?_
    calc Real.log (6 * r * K₀ / ε)
        ≤ Real.log ((12 * K₀ * (B₀ + R_T) / ε) * Q) :=
          Real.log_le_log (by positivity) harg_le
      _ = Real.log (12 * K₀ * (B₀ + R_T) / ε) + Real.log Q :=
          Real.log_mul (by positivity) hQ_pos.ne'
      _ ≤ L_base + Real.log Q := add_le_add (le_max_right _ _) le_rfl
  have hlogQ_le : Real.log Q ≤ 8 * Q ^ (1 / 8 : ℝ) := log_le_eight_mul_rpow hQ_pos
  have hlogQ_pow4 : Real.log Q ^ 4 ≤ (8 : ℝ) ^ 4 * Q ^ (1 / 2 : ℝ) := by
    have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
    have h1 : Real.log Q ^ 4 ≤ (8 * Q ^ (1 / 8 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hlogQ_nn hlogQ_le 4
    refine h1.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (Q ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hQ_pos.le]
    norm_num
  have h4 : (1 + L_r) ^ 4 ≤ 8 * (1 + L_base) ^ 4 + 8 * (8 : ℝ) ^ 4 * Q ^ (1 / 2 : ℝ) := by
    have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
    calc (1 + L_r) ^ 4 ≤ ((1 + L_base) + Real.log Q) ^ 4 :=
          pow_le_pow_left₀ (by linarith only [hLr_nn]) (by linarith only [hLr_le_sum]) 4
      _ ≤ 8 * ((1 + L_base) ^ 4 + Real.log Q ^ 4) :=
          add_pow_four_le (by linarith only [hLbase_nn]) hlogQ_nn
      _ ≤ 8 * ((1 + L_base) ^ 4 + (8 : ℝ) ^ 4 * Q ^ (1 / 2 : ℝ)) := by gcongr
      _ = 8 * (1 + L_base) ^ 4 + 8 * (8 : ℝ) ^ 4 * Q ^ (1 / 2 : ℝ) := by ring
  have hQ1 : 16 * A_log ^ 2 * (1 + L_base) ^ 4 ≤ Q :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hQ2 : (16 * A_log ^ 2 * (8 : ℝ) ^ 4) ^ 2 ≤ Q :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hQ2_sqrt : 16 * A_log ^ 2 * (8 : ℝ) ^ 4 ≤ Q ^ (1 / 2 : ℝ) := by
    have h1 : ((16 * A_log ^ 2 * (8 : ℝ) ^ 4) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) ≤ Q ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hQ2 (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    simpa using h1
  have hQ_split : Q ^ (1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ) = Q := by
    rw [← Real.rpow_add hQ_pos]
    norm_num
  have hterm2 : 8 * A_log ^ 2 * (8 : ℝ) ^ 4 * Q ^ (1 / 2 : ℝ) ≤ Q / 2 := by
    calc 8 * A_log ^ 2 * (8 : ℝ) ^ 4 * Q ^ (1 / 2 : ℝ)
        = (16 * A_log ^ 2 * (8 : ℝ) ^ 4) * Q ^ (1 / 2 : ℝ) / 2 := by ring
      _ ≤ (Q ^ (1 / 2 : ℝ)) * Q ^ (1 / 2 : ℝ) / 2 := by
          have : 0 ≤ Q ^ (1 / 2 : ℝ) := by positivity
          gcongr
      _ = Q / 2 := by rw [hQ_split]
  calc Λ_log ^ (1 + 1 / (p : ℝ))
      ≤ A_log ^ 2 * (1 + L_r) ^ 4 := hstep1
    _ ≤ A_log ^ 2 * (8 * (1 + L_base) ^ 4 + 8 * (8 : ℝ) ^ 4 * Q ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = (16 * A_log ^ 2 * (1 + L_base) ^ 4) / 2 +
          8 * A_log ^ 2 * (8 : ℝ) ^ 4 * Q ^ (1 / 2 : ℝ) := by ring
    _ ≤ Q / 2 + Q / 2 := add_le_add (by linarith only [hQ1]) hterm2
    _ = Q := by ring

/-- Explicit Trotter-number cost scaling theorem for positive-semidefinite grouped local
Hamiltonians (Section IV Eq. (13)):
for any order-`p` product formula `W`, simulation time `T > 0`, error tolerance `\epsilon > 0`,
and energy cutoff `\Delta \ge 0`, there exists an explicit Trotter number `r \ge 1` achieving
multi-step low-energy error `\|(\mathcal{W}(T/r)^r - e^{-iHT}) \Pi_{\le \Delta}\| \le \epsilon`
whose size satisfies the exact Main Eq. (13) scaling up to an explicit degree-4 polylogarithmic
factor `Q` (with no polynomial dependence on `L, T, \Delta, 1/\epsilon`). -/
theorem trotter_cost_scaling (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (hpos : H.IsPosSemidefGroups) {p : ℕ} (hp : W.IsOrder H p)
    {T ε Δ : ℝ} (hT : 0 < T) (hε : 0 < ε) (hΔ : 0 ≤ Δ) :
    let C_p : ℝ := retainedMainCoeff W p
    let α_R : ℝ := leakageSlopeConst H W p
    let q_p : ℝ := ((p + 1 : ℕ) : ℝ) ^ 2 + (p : ℝ)
    let R_conv : ℝ := 2 * T * leakageConvRate H W
    let R_Δ : ℝ :=
      (6 * C_p) ^ (1 / (p : ℝ)) * (3 * T * Δ) ^ (1 + 1 / (p : ℝ)) / ε ^ (1 / (p : ℝ))
    let R_L : ℝ :=
      (6 * C_p) ^ (1 / q_p) * (3 * α_R) ^ (((p + 1 : ℕ) : ℝ) / q_p) * T *
        (T * (H.L : ℝ) ^ (p + 1) / ε) ^ (1 / q_p)
    let R_T : ℝ :=
      (6 * C_p) ^ (1 / (p : ℝ)) * (3 * T) ^ (1 + 1 / (p : ℝ)) / ε ^ (1 / (p : ℝ))
    let K₀ : ℝ := (1 + (H.L : ℝ)) ^ 2 * Real.exp (2 + 2 * W.weightNorm)
    let A_log : ℝ :=
      max 1 (1 / H.lambda + ((p : ℝ) + 1) / (2 * H.lambda) + 1 / (2 * H.lambda * Real.log 2))
    let B₀ : ℝ := max 1 (max R_conv (max R_Δ R_L))
    let L_base : ℝ := max 0 (Real.log (12 * K₀ * (B₀ + R_T) / ε))
    let Q : ℝ :=
      max 1 (max (16 * A_log ^ 2 * (1 + L_base) ^ 4) ((16 * A_log ^ 2 * (8 : ℝ) ^ 4) ^ 2))
    ∃ r : ℕ, 1 ≤ r ∧
      (r : ℝ) ≤ 1 + B₀ + R_T * Q ∧
      ‖(W.eval H (T / (r : ℝ)) ^ r - H.timeEvolution T) * lowEnergyProj H.totalOp Δ‖ ≤ ε := by
  intro C_p α_R q_p R_conv R_Δ R_L R_T K₀ A_log B₀ L_base Q
  have hp1 : 1 ≤ p := hp.one_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  have hCp_ge : (2 : ℝ) ≤ C_p := two_le_retainedMainCoeff W p
  have hCp_pos : 0 < C_p := by linarith
  have hαR_nn : 0 ≤ α_R := leakageSlopeConst_nonneg H W p
  have hqp_pos : 0 < q_p := by
    dsimp only [q_p]
    positivity
  have hqp_eq : ((p + 1 : ℕ) : ℝ) * ((p + 2 : ℕ) : ℝ) = q_p + 1 := by
    dsimp only [q_p]
    push_cast
    ring
  have hB0_ge1 : 1 ≤ B₀ := le_max_left _ _
  have hRT_pos : 0 < R_T := by
    dsimp only [R_T]
    positivity
  have hQ_ge1 : 1 ≤ Q := le_max_left _ _
  have hAlog_ge1 : 1 ≤ A_log := le_max_left _ _
  have hK0_ge1 : 1 ≤ K₀ := by
    dsimp only [K₀]
    have h1 : (1 : ℝ) ≤ (1 + (H.L : ℝ)) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + (H.L : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) H.L]
      nlinarith
    have h2 : 1 ≤ Real.exp (2 + 2 * W.weightNorm) :=
      Real.one_le_exp (by linarith [W.weightNorm_nonneg])
    nlinarith
  have hU_ge1 : 1 ≤ B₀ + R_T := by linarith
  let r : ℕ := Nat.ceil (B₀ + R_T * Q)
  have hr_ge : B₀ + R_T * Q ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ 1 + B₀ + R_T * Q := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ B₀ + R_T * Q by positivity)
    linarith
  have hr_ge1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by nlinarith
    exact_mod_cast this
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_ge1
  refine ⟨r, hr_ge1, hr_le, ?_⟩
  set s : ℝ := T / (r : ℝ)
  have hs0 : 0 ≤ s := div_nonneg hT.le hr_pos.le
  have hs_mul_r : (r : ℝ) * s = T := mul_div_cancel₀ T hr_pos.ne'
  have hr_ge_B0 : B₀ ≤ (r : ℝ) := by
    have : 0 ≤ R_T * Q := by positivity
    linarith
  have hr_ge_conv : R_conv ≤ (r : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr_ge_B0
  have hr_ge_Δ : R_Δ ≤ (r : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hr_ge_B0
  have hr_ge_L : R_L ≤ (r : ℝ) :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hr_ge_B0
  have hr_ge_RQ : R_T * Q ≤ (r : ℝ) := by linarith
  have hs_half : s * leakageConvRate H W ≤ 1 / 2 := by
    dsimp only [s, R_conv] at hr_ge_conv ⊢
    rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
    linarith
  have hconv : s * leakageConvRate H W < 1 := by linarith
  -- Apply multi-step bound and polylogarithmic single-step bound with `ϑ = ε / (6 r)`.
  set ϑ : ℝ := ε / (6 * (r : ℝ))
  have hϑ_pos : 0 < ϑ := by positivity
  have hmulti := multiStep_lowEnergyError_le H W Δ s r
  rw [hs_mul_r] at hmulti
  have hsingle := lowEnergyError_posSemidef_polylog_bound H W hpos hp hs0 hs_half hΔ hϑ_pos
  dsimp only at hsingle
  set K_leak : ℝ := max 1 (1 + errorIntegralBound H W p s)
  set K_inter : ℝ := max 1 (intermediateLeakageCoeff H W s)
  set K_tail : ℝ := max 1 (2 * (H.L : ℝ) * W.weightNorm * H.J * s)
  set Δ' : ℝ := Δ + 2 * W.leakageRadius H p s + max 0 (Real.log (K_leak / ϑ) / H.lambda)
  set δ : ℝ := max 0 (Real.log (K_inter / ϑ) / (2 * H.lambda))
  set n₀ : ℕ := max p (Nat.ceil (max 0 (Real.log (K_tail / ϑ) / Real.log 2)))
  -- Bound `K_leak, K_inter, K_tail ≤ K₀` uniformly in `r`.
  obtain ⟨hKleak_le, hKinter_le, hKtail_le⟩ := uniform_K_bounds H W p hs0 hs_half
  -- Bound the polylogarithmic cutoff shift `Λ_log`.
  set Λ_log : ℝ := max 0 (Real.log (K_leak / ϑ) / H.lambda) + (n₀ : ℝ) * δ
  have hΛlog_nn : 0 ≤ Λ_log := by
    dsimp only [Λ_log]
    have h1 : 0 ≤ max 0 (Real.log (K_leak / ϑ) / H.lambda) := le_max_left _ _
    have h2 : 0 ≤ δ := le_max_left _ _
    positivity
  set L_r : ℝ := max 0 (Real.log (6 * (r : ℝ) * K₀ / ε))
  have hLr_nn : 0 ≤ L_r := le_max_left _ _
  have hdiv_K0 : K₀ / ϑ = 6 * (r : ℝ) * K₀ / ε := by
    dsimp only [ϑ]
    field_simp [hε.ne', hr_pos.ne']
  have hlog_le_Lr : ∀ K : ℝ, 0 < K → K ≤ K₀ → Real.log (K / ϑ) ≤ L_r := by
    intro K hK hKK0
    calc Real.log (K / ϑ) ≤ Real.log (K₀ / ϑ) :=
          Real.log_le_log (div_pos hK hϑ_pos) (div_le_div_of_nonneg_right hKK0 hϑ_pos.le)
      _ = Real.log (6 * (r : ℝ) * K₀ / ε) := by rw [hdiv_K0]
      _ ≤ L_r := le_max_right _ _
  have hΛlog_le : Λ_log ≤ A_log * (1 + L_r) ^ 2 := by
    have hlam := H.lambda_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : max 0 (Real.log (K_leak / ϑ) / H.lambda) ≤ L_r / H.lambda :=
      max_le (div_nonneg hLr_nn hlam.le)
        (div_le_div_of_nonneg_right
          (hlog_le_Lr K_leak (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hKleak_le) hlam.le)
    have hδ_le : δ ≤ L_r / (2 * H.lambda) :=
      max_le (div_nonneg hLr_nn (by positivity))
        (div_le_div_of_nonneg_right
          (hlog_le_Lr K_inter (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hKinter_le)
          (by positivity))
    have hn0_le : (n₀ : ℝ) ≤ ((p : ℝ) + 1) + L_r / Real.log 2 := by
      have hceil_le :
          (Nat.ceil (max 0 (Real.log (K_tail / ϑ) / Real.log 2)) : ℝ) ≤
          L_r / Real.log 2 + 1 := by
        have hlt := Nat.ceil_lt_add_one
          (show 0 ≤ max 0 (Real.log (K_tail / ϑ) / Real.log 2) from le_max_left _ _)
        have hm : max 0 (Real.log (K_tail / ϑ) / Real.log 2) ≤ L_r / Real.log 2 :=
          max_le (div_nonneg hLr_nn hlog2.le)
            (div_le_div_of_nonneg_right
              (hlog_le_Lr K_tail (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hKtail_le)
              hlog2.le)
        linarith only [hlt, hm]
      have hmax : (n₀ : ℝ) = max (p : ℝ)
          (Nat.ceil (max 0 (Real.log (K_tail / ϑ) / Real.log 2)) : ℝ) := by
        dsimp only [n₀]
        exact Nat.cast_max _ _
      rw [hmax]
      refine max_le (by linarith only [div_nonneg hLr_nn hlog2.le]) ?_
      linarith only [hceil_le, Nat.cast_nonneg (α := ℝ) p]
    have hLr_le_sq : L_r ≤ (1 + L_r) ^ 2 := by nlinarith only [hLr_nn]
    have hLr_sq_le : L_r ^ 2 ≤ (1 + L_r) ^ 2 := by nlinarith only [hLr_nn]
    have hA_ge : 1 / H.lambda + ((p : ℝ) + 1) / (2 * H.lambda) + 1 / (2 * H.lambda * Real.log 2) ≤
        A_log := le_max_right _ _
    have hprod_le : (n₀ : ℝ) * δ ≤
        (((p : ℝ) + 1) / (2 * H.lambda) + 1 / (2 * H.lambda * Real.log 2)) * (1 + L_r) ^ 2 := by
      calc (n₀ : ℝ) * δ
          ≤ (((p : ℝ) + 1) + L_r / Real.log 2) * (L_r / (2 * H.lambda)) :=
            mul_le_mul hn0_le hδ_le (le_max_left _ _) (by positivity)
        _ = ((p : ℝ) + 1) / (2 * H.lambda) * L_r +
              1 / (2 * H.lambda * Real.log 2) * L_r ^ 2 := by
            field_simp [hlam.ne', hlog2.ne']
        _ ≤ ((p : ℝ) + 1) / (2 * H.lambda) * (1 + L_r) ^ 2 +
              1 / (2 * H.lambda * Real.log 2) * (1 + L_r) ^ 2 := by
            gcongr
        _ = (((p : ℝ) + 1) / (2 * H.lambda) + 1 / (2 * H.lambda * Real.log 2)) * (1 + L_r) ^ 2 := by
            ring
    have h1' : L_r / H.lambda ≤ (1 / H.lambda) * (1 + L_r) ^ 2 := by
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hLr_le_sq hlam.le
    calc Λ_log ≤ L_r / H.lambda + (n₀ : ℝ) * δ := add_le_add h1 le_rfl
      _ ≤ (1 / H.lambda) * (1 + L_r) ^ 2 +
            (((p : ℝ) + 1) / (2 * H.lambda) + 1 / (2 * H.lambda * Real.log 2)) * (1 + L_r) ^ 2 :=
          add_le_add h1' hprod_le
      _ = (1 / H.lambda + ((p : ℝ) + 1) / (2 * H.lambda) + 1 / (2 * H.lambda * Real.log 2)) *
            (1 + L_r) ^ 2 := by ring
      _ ≤ A_log * (1 + L_r) ^ 2 := mul_le_mul_of_nonneg_right hA_ge (sq_nonneg _)
  -- Show `Λ_log ^ (1 + 1 / p) ≤ Q`.
  have hΛlog_rpow_le_Q : Λ_log ^ (1 + 1 / (p : ℝ)) ≤ Q :=
    polylog_Q_bound hp1 hAlog_ge1 hB0_ge1 hRT_pos hK0_ge1 hε hr_pos hΛlog_nn hΛlog_le hr_le
  -- From `r ≥ (6 C_p)^(1/p) * (3 T X)^(1 + 1/p) / ε^(1/p)` deduce `r C_p (3 s X)^{p+1} ≤ ε/6`.
  have hpiece_p : ∀ X : ℝ, 0 ≤ X →
      (6 * C_p) ^ (1 / (p : ℝ)) * (3 * T * X) ^ (1 + 1 / (p : ℝ)) / ε ^ (1 / (p : ℝ)) ≤ (r : ℝ) →
      (r : ℝ) * (C_p * (3 * (s * X)) ^ (p + 1)) ≤ ε / 6 := by
    intro X hX hreq
    have hrpow :
        ((6 * C_p) ^ (1 / (p : ℝ)) * (3 * T * X) ^ (1 + 1 / (p : ℝ)) /
          ε ^ (1 / (p : ℝ))) ^ (p : ℝ) ≤ (r : ℝ) ^ (p : ℝ) :=
      Real.rpow_le_rpow (by positivity) hreq hp_pos.le
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hε.le] at hrpow
    have hinv : 1 / (p : ℝ) * (p : ℝ) = 1 := div_mul_cancel₀ 1 hp_pos.ne'
    have h1p : (1 + 1 / (p : ℝ)) * (p : ℝ) = ((p + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hp_pos.ne']
    rw [hinv, h1p, Real.rpow_one, Real.rpow_one, Real.rpow_natCast, Real.rpow_natCast] at hrpow
    have hmul : 6 * C_p * (3 * T * X) ^ (p + 1) ≤ (r : ℝ) ^ p * ε := (div_le_iff₀ hε).mp hrpow
    have hsX : 3 * (s * X) = (3 * T * X) / (r : ℝ) := by simp only [s]; ring
    rw [hsX, div_pow]
    have hr_pow_eq : (r : ℝ) ^ (p + 1) = (r : ℝ) * (r : ℝ) ^ p := by rw [pow_succ']
    rw [hr_pow_eq]
    have hrp_pos : 0 < (r : ℝ) ^ p := pow_pos hr_pos p
    calc (r : ℝ) * (C_p * ((3 * T * X) ^ (p + 1) / ((r : ℝ) * (r : ℝ) ^ p)))
        = (6 * C_p * (3 * T * X) ^ (p + 1)) / (6 * (r : ℝ) ^ p) := by
          field_simp [hr_pos.ne', hrp_pos.ne']
      _ ≤ ((r : ℝ) ^ p * ε) / (6 * (r : ℝ) ^ p) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = ε / 6 := by field_simp [hrp_pos.ne']
  -- Term 1 (`Δ`):
  have hE1 : (r : ℝ) * (C_p * (3 * (s * Δ)) ^ (p + 1)) ≤ ε / 6 := hpiece_p Δ hΔ hr_ge_Δ
  -- Term 3 (`Λ_log`):
  have hE3 : (r : ℝ) * (C_p * (3 * (s * Λ_log)) ^ (p + 1)) ≤ ε / 6 := by
    refine hpiece_p Λ_log hΛlog_nn ?_
    have hfactor :
        (6 * C_p) ^ (1 / (p : ℝ)) * (3 * T * Λ_log) ^ (1 + 1 / (p : ℝ)) / ε ^ (1 / (p : ℝ)) =
        R_T * Λ_log ^ (1 + 1 / (p : ℝ)) := by
      dsimp only [R_T]
      rw [Real.mul_rpow (by positivity) hΛlog_nn]
      ring
    rw [hfactor]
    exact (mul_le_mul_of_nonneg_left hΛlog_rpow_le_Q hRT_pos.le).trans hr_ge_RQ
  -- Term 2 (`2 * R^W(s)`):
  have hE2 : (r : ℝ) * (C_p * (3 * (s * (2 * W.leakageRadius H p s))) ^ (p + 1)) ≤ ε / 6 := by
    have hslope := two_mul_leakageRadius_le_slope H W p hs0 hs_half
    have hR0 := W.leakageRadius_nonneg H p hs0
    have hstep_le :
        (r : ℝ) * (C_p * (3 * (s * (2 * W.leakageRadius H p s))) ^ (p + 1)) ≤
        (r : ℝ) * (C_p * (3 * (s * (α_R * (H.L : ℝ) * s ^ (p + 1)))) ^ (p + 1)) := by
      gcongr
    refine hstep_le.trans ?_
    have hrpow : R_L ^ q_p ≤ (r : ℝ) ^ q_p := Real.rpow_le_rpow (by positivity) hr_ge_L hqp_pos.le
    have hRL_pow : R_L ^ q_p =
        6 * C_p * (3 * α_R) ^ (p + 1) * T ^ ((p + 1) * (p + 2)) * (H.L : ℝ) ^ (p + 1) / ε := by
      dsimp only [R_L]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hT.le,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]
      have h1 : 1 / q_p * q_p = 1 := div_mul_cancel₀ 1 hqp_pos.ne'
      have h2 : ((p + 1 : ℕ) : ℝ) / q_p * q_p = ((p + 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hqp_pos.ne'
      rw [h1, h2, Real.rpow_one, Real.rpow_one, Real.rpow_natCast]
      have hT_pow : T ^ q_p * T = T ^ ((p + 1) * (p + 2)) := by
        calc T ^ q_p * T = T ^ q_p * T ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = T ^ (q_p + 1) := (Real.rpow_add hT _ _).symm
          _ = T ^ ((p + 1) * (p + 2)) := by rw [← hqp_eq, ← Nat.cast_mul, Real.rpow_natCast]
      calc 6 * C_p * (3 * α_R) ^ (p + 1) * T ^ q_p * (T * (H.L : ℝ) ^ (p + 1) / ε)
          = 6 * C_p * (3 * α_R) ^ (p + 1) * (T ^ q_p * T) * (H.L : ℝ) ^ (p + 1) / ε := by ring
        _ = _ := by rw [hT_pow]
    rw [hRL_pow] at hrpow
    have hmul : 6 * C_p * (3 * α_R) ^ (p + 1) * T ^ ((p + 1) * (p + 2)) * (H.L : ℝ) ^ (p + 1) ≤
        (r : ℝ) ^ q_p * ε := (div_le_iff₀ hε).mp hrpow
    have hr_pow_eq : (r : ℝ) ^ ((p + 1) * (p + 2)) = (r : ℝ) * (r : ℝ) ^ q_p := by
      rw [← Real.rpow_natCast (r : ℝ) ((p + 1) * (p + 2)), Nat.cast_mul, hqp_eq,
        Real.rpow_add hr_pos, Real.rpow_one, mul_comm]
    have hprod_s : 3 * (s * (α_R * (H.L : ℝ) * s ^ (p + 1))) =
        (3 * α_R * (H.L : ℝ)) * (T / (r : ℝ)) ^ (p + 2) := by
      simp only [s, pow_succ']
      ring
    rw [hprod_s, mul_pow, mul_pow, ← pow_mul, div_pow, mul_comm (p + 2) (p + 1), hr_pow_eq]
    have hrqp_pos : 0 < (r : ℝ) ^ q_p := Real.rpow_pos_of_pos hr_pos q_p
    calc (r : ℝ) * (C_p * ((3 * α_R) ^ (p + 1) * (H.L : ℝ) ^ (p + 1) *
            (T ^ ((p + 1) * (p + 2)) / ((r : ℝ) * (r : ℝ) ^ q_p))))
        = (6 * C_p * (3 * α_R) ^ (p + 1) * T ^ ((p + 1) * (p + 2)) * (H.L : ℝ) ^ (p + 1)) /
            (6 * (r : ℝ) ^ q_p) := by
          field_simp [hr_pos.ne', hrqp_pos.ne']
      _ ≤ ((r : ℝ) ^ q_p * ε) / (6 * (r : ℝ) ^ q_p) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = ε / 6 := by field_simp [hrqp_pos.ne']
  -- Combine the 3 retained pieces + `r * 3 * ϑ = ε / 2`.
  have hΔf_eq : s * (Δ' + (n₀ : ℝ) * δ) = s * Δ + s * (2 * W.leakageRadius H p s) + s * Λ_log := by
    dsimp only [Δ', Λ_log]
    ring
  have hmain_le : (r : ℝ) * (C_p * (s * (Δ' + (n₀ : ℝ) * δ)) ^ (p + 1)) ≤ ε / 2 := by
    rw [hΔf_eq]
    have h3pow := add_add_pow_le (mul_nonneg hs0 hΔ)
      (mul_nonneg hs0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (W.leakageRadius_nonneg H p hs0)))
      (mul_nonneg hs0 hΛlog_nn) (p + 1)
    have hmul_le := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3pow hCp_pos.le) hr_pos.le
    linarith
  have hrem_eq : (r : ℝ) * (3 * ϑ) = ε / 2 := by
    dsimp only [ϑ]
    field_simp [hr_pos.ne']
    ring
  calc ‖(W.eval H s ^ r - H.timeEvolution T) * lowEnergyProj H.totalOp Δ‖
      ≤ (r : ℝ) * W.lowEnergyError H Δ s := hmulti
    _ ≤ (r : ℝ) * (C_p * (s * (Δ' + (n₀ : ℝ) * δ)) ^ (p + 1) + 3 * ϑ) :=
        mul_le_mul_of_nonneg_left hsingle hr_pos.le
    _ = (r : ℝ) * (C_p * (s * (Δ' + (n₀ : ℝ) * δ)) ^ (p + 1)) + (r : ℝ) * (3 * ϑ) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hmain_le hrem_eq.le
    _ = ε := by ring

/-- Explicit degree-4 polylogarithmic factor `Q(H, W, p, T, \epsilon, \Delta)` entering the
Trotter-number cost scaling bounds (`trotter_cost_scaling` and Table 1 specializations
`trotter_cost_order_one`, `trotter_cost_order_two`, `trotter_cost_order_three`). -/
def costPolylogFactor (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) (T ε Δ : ℝ) : ℝ :=
  let C_p : ℝ := retainedMainCoeff W p
  let α_R : ℝ := leakageSlopeConst H W p
  let q_p : ℝ := ((p + 1 : ℕ) : ℝ) ^ 2 + (p : ℝ)
  let R_conv : ℝ := 2 * T * leakageConvRate H W
  let R_Δ : ℝ :=
    (6 * C_p) ^ (1 / (p : ℝ)) * (3 * T * Δ) ^ (1 + 1 / (p : ℝ)) / ε ^ (1 / (p : ℝ))
  let R_L : ℝ :=
    (6 * C_p) ^ (1 / q_p) * (3 * α_R) ^ (((p + 1 : ℕ) : ℝ) / q_p) * T *
      (T * (H.L : ℝ) ^ (p + 1) / ε) ^ (1 / q_p)
  let R_T : ℝ :=
    (6 * C_p) ^ (1 / (p : ℝ)) * (3 * T) ^ (1 + 1 / (p : ℝ)) / ε ^ (1 / (p : ℝ))
  let K₀ : ℝ := (1 + (H.L : ℝ)) ^ 2 * Real.exp (2 + 2 * W.weightNorm)
  let A_log : ℝ :=
    max 1 (1 / H.lambda + ((p : ℝ) + 1) / (2 * H.lambda) + 1 / (2 * H.lambda * Real.log 2))
  let B₀ : ℝ := max 1 (max R_conv (max R_Δ R_L))
  let L_base : ℝ := max 0 (Real.log (12 * K₀ * (B₀ + R_T) / ε))
  max 1 (max (16 * A_log ^ 2 * (1 + L_base) ^ 4) ((16 * A_log ^ 2 * (8 : ℝ) ^ 4) ^ 2))

/-- Defining formula for `costPolylogFactor`. -/
theorem costPolylogFactor_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) (T ε Δ : ℝ) :
    costPolylogFactor H W p T ε Δ =
      let C_p : ℝ := retainedMainCoeff W p
      let α_R : ℝ := leakageSlopeConst H W p
      let q_p : ℝ := ((p + 1 : ℕ) : ℝ) ^ 2 + (p : ℝ)
      let R_conv : ℝ := 2 * T * leakageConvRate H W
      let R_Δ : ℝ :=
        (6 * C_p) ^ (1 / (p : ℝ)) * (3 * T * Δ) ^ (1 + 1 / (p : ℝ)) / ε ^ (1 / (p : ℝ))
      let R_L : ℝ :=
        (6 * C_p) ^ (1 / q_p) * (3 * α_R) ^ (((p + 1 : ℕ) : ℝ) / q_p) * T *
          (T * (H.L : ℝ) ^ (p + 1) / ε) ^ (1 / q_p)
      let R_T : ℝ :=
        (6 * C_p) ^ (1 / (p : ℝ)) * (3 * T) ^ (1 + 1 / (p : ℝ)) / ε ^ (1 / (p : ℝ))
      let K₀ : ℝ := (1 + (H.L : ℝ)) ^ 2 * Real.exp (2 + 2 * W.weightNorm)
      let A_log : ℝ :=
        max 1 (1 / H.lambda + ((p : ℝ) + 1) / (2 * H.lambda) + 1 / (2 * H.lambda * Real.log 2))
      let B₀ : ℝ := max 1 (max R_conv (max R_Δ R_L))
      let L_base : ℝ := max 0 (Real.log (12 * K₀ * (B₀ + R_T) / ε))
      max 1 (max (16 * A_log ^ 2 * (1 + L_base) ^ 4) ((16 * A_log ^ 2 * (8 : ℝ) ^ 4) ^ 2)) := by
  rfl

/-- Four-way nonnegative `max` bound used in the Table 1 specializations. -/
private theorem max_four_le_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    max 1 (max a (max b c)) ≤ 1 + a + b + c :=
  max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))

/-- Helper collapsing `T * (T * L^m / ε)^(1/q)` into `T^((q+1)/q) * L^(m/q) / ε^(1/q)`. -/
private theorem system_term_rpow_eq {T L ε a b q : ℝ} {m : ℕ}
    (hT : 0 < T) (hL : 0 ≤ L) (hε : 0 < ε) :
    a * b * T * (T * L ^ m / ε) ^ (1 / q) =
      (a * b) * (T ^ (1 + 1 / q) * L ^ ((m : ℝ) * (1 / q)) / ε ^ (1 / q)) := by
  rw [Real.div_rpow (by positivity) hε.le, Real.mul_rpow hT.le (by positivity),
    ← Real.rpow_natCast L m, ← Real.rpow_mul hL]
  have hTq : T * T ^ (1 / q) = T ^ (1 + 1 / q) := by
    calc T * T ^ (1 / q) = T ^ (1 : ℝ) * T ^ (1 / q) := by rw [Real.rpow_one]
      _ = T ^ (1 + 1 / q) := (Real.rpow_add hT _ _).symm
  calc a * b * T * (T ^ (1 / q) * L ^ ((m : ℝ) * (1 / q)) / ε ^ (1 / q))
      = (a * b) * ((T * T ^ (1 / q)) * L ^ ((m : ℝ) * (1 / q)) / ε ^ (1 / q)) := by ring
    _ = _ := by rw [hTq]

/-- Table 1 specialization for first-order product formulas (`p = 1`):
`r = \tilde{\mathcal{O}}((T\Delta)^2 / \epsilon + T^{6/5} L^{2/5} / \epsilon^{1/5})`,
with explicit non-asymptotic constants and degree-4 polylogarithmic factor `costPolylogFactor`. -/
theorem trotter_cost_order_one (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (hpos : H.IsPosSemidefGroups) (hp : W.IsOrder H 1)
    {T ε Δ : ℝ} (hT : 0 < T) (hε : 0 < ε) (hΔ : 0 ≤ Δ) :
    ∃ r : ℕ, 1 ≤ r ∧
      ‖(W.eval H (T / (r : ℝ)) ^ r - H.timeEvolution T) * lowEnergyProj H.totalOp Δ‖ ≤ ε ∧
      (r : ℝ) ≤ 2 + 2 * T * leakageConvRate H W +
        (54 * retainedMainCoeff W 1) * ((T * Δ) ^ 2 / ε) +
        ((6 * retainedMainCoeff W 1) ^ (1 / 5 : ℝ) *
          (3 * leakageSlopeConst H W 1) ^ (2 / 5 : ℝ)) *
          (T ^ (6 / 5 : ℝ) * (H.L : ℝ) ^ (2 / 5 : ℝ) / ε ^ (1 / 5 : ℝ)) +
        (54 * retainedMainCoeff W 1) * costPolylogFactor H W 1 T ε Δ * (T ^ 2 / ε) := by
  obtain ⟨r, hr1, hrle, herr⟩ := trotter_cost_scaling H W hpos hp hT hε hΔ
  refine ⟨r, hr1, herr, ?_⟩
  set C_p := retainedMainCoeff W 1
  set α_R := leakageSlopeConst H W 1
  set R_conv := 2 * T * leakageConvRate H W
  set R_Δ := (6 * C_p) ^ (1 / (1 : ℝ)) * (3 * T * Δ) ^ (1 + 1 / (1 : ℝ)) / ε ^ (1 / (1 : ℝ))
  set R_L := (6 * C_p) ^ (1 / (((1 + 1 : ℕ) : ℝ) ^ 2 + (1 : ℝ))) *
    (3 * α_R) ^ (((1 + 1 : ℕ) : ℝ) / (((1 + 1 : ℕ) : ℝ) ^ 2 + (1 : ℝ))) * T *
    (T * (H.L : ℝ) ^ (1 + 1) / ε) ^ (1 / (((1 + 1 : ℕ) : ℝ) ^ 2 + (1 : ℝ)))
  set R_T := (6 * C_p) ^ (1 / (1 : ℝ)) * (3 * T) ^ (1 + 1 / (1 : ℝ)) / ε ^ (1 / (1 : ℝ))
  have hCp_pos : 0 < C_p := by linarith [two_le_retainedMainCoeff W 1]
  have hαR_nn : 0 ≤ α_R := leakageSlopeConst_nonneg H W 1
  have hRΔ_eq : R_Δ = (54 * C_p) * ((T * Δ) ^ 2 / ε) := by dsimp only [R_Δ]; norm_num; ring
  have hRT_eq : R_T = (54 * C_p) * (T ^ 2 / ε) := by dsimp only [R_T]; norm_num; ring
  have hRL_eq : R_L = ((6 * C_p) ^ (1 / 5 : ℝ) * (3 * α_R) ^ (2 / 5 : ℝ)) *
      (T ^ (6 / 5 : ℝ) * (H.L : ℝ) ^ (2 / 5 : ℝ) / ε ^ (1 / 5 : ℝ)) := by
    dsimp only [R_L]
    have h5 : (((1 + 1 : ℕ) : ℝ) ^ 2 + (1 : ℝ)) = 5 := by norm_num
    have h2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [h5, h2, system_term_rpow_eq hT (Nat.cast_nonneg _) hε]
    norm_num
  have hB0_le : max 1 (max R_conv (max R_Δ R_L)) ≤ 1 + R_conv + R_Δ + R_L :=
    max_four_le_sum (mul_nonneg (by positivity) (leakageConvRate_nonneg H W))
      (by rw [hRΔ_eq]; positivity) (by rw [hRL_eq]; positivity)
  have hrle' :
      (r : ℝ) ≤ 1 + max 1 (max R_conv (max R_Δ R_L)) + R_T * costPolylogFactor H W 1 T ε Δ := by
    rw [costPolylogFactor_eq]
    simpa only [Nat.cast_one] using hrle
  have hstep :
      (r : ℝ) ≤ 2 + R_conv + R_Δ + R_L + R_T * costPolylogFactor H W 1 T ε Δ := by linarith
  rw [hRΔ_eq, hRL_eq, hRT_eq] at hstep
  linarith

/-- Table 1 specialization for second-order product formulas (`p = 2`):
`r = \tilde{\mathcal{O}}((T\Delta)^{3/2} / \epsilon^{1/2} + T^{12/11} L^{3/11} / \epsilon^{1/11})`,
with explicit non-asymptotic constants and degree-4 polylogarithmic factor `costPolylogFactor`. -/
theorem trotter_cost_order_two (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (hpos : H.IsPosSemidefGroups) (hp : W.IsOrder H 2)
    {T ε Δ : ℝ} (hT : 0 < T) (hε : 0 < ε) (hΔ : 0 ≤ Δ) :
    ∃ r : ℕ, 1 ≤ r ∧
      ‖(W.eval H (T / (r : ℝ)) ^ r - H.timeEvolution T) * lowEnergyProj H.totalOp Δ‖ ≤ ε ∧
      (r : ℝ) ≤ 2 + 2 * T * leakageConvRate H W +
        ((6 * retainedMainCoeff W 2) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ)) *
          ((T * Δ) ^ (3 / 2 : ℝ) / ε ^ (1 / 2 : ℝ)) +
        ((6 * retainedMainCoeff W 2) ^ (1 / 11 : ℝ) *
          (3 * leakageSlopeConst H W 2) ^ (3 / 11 : ℝ)) *
          (T ^ (12 / 11 : ℝ) * (H.L : ℝ) ^ (3 / 11 : ℝ) / ε ^ (1 / 11 : ℝ)) +
        ((6 * retainedMainCoeff W 2) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ)) *
          costPolylogFactor H W 2 T ε Δ * (T ^ (3 / 2 : ℝ) / ε ^ (1 / 2 : ℝ)) := by
  obtain ⟨r, hr1, hrle, herr⟩ := trotter_cost_scaling H W hpos hp hT hε hΔ
  refine ⟨r, hr1, herr, ?_⟩
  set C_p := retainedMainCoeff W 2
  set α_R := leakageSlopeConst H W 2
  set R_conv := 2 * T * leakageConvRate H W
  set R_Δ := (6 * C_p) ^ (1 / (2 : ℝ)) * (3 * T * Δ) ^ (1 + 1 / (2 : ℝ)) / ε ^ (1 / (2 : ℝ))
  set R_L := (6 * C_p) ^ (1 / (((2 + 1 : ℕ) : ℝ) ^ 2 + (2 : ℝ))) *
    (3 * α_R) ^ (((2 + 1 : ℕ) : ℝ) / (((2 + 1 : ℕ) : ℝ) ^ 2 + (2 : ℝ))) * T *
    (T * (H.L : ℝ) ^ (2 + 1) / ε) ^ (1 / (((2 + 1 : ℕ) : ℝ) ^ 2 + (2 : ℝ)))
  set R_T := (6 * C_p) ^ (1 / (2 : ℝ)) * (3 * T) ^ (1 + 1 / (2 : ℝ)) / ε ^ (1 / (2 : ℝ))
  have hCp_pos : 0 < C_p := by linarith [two_le_retainedMainCoeff W 2]
  have hαR_nn : 0 ≤ α_R := leakageSlopeConst_nonneg H W 2
  have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have hRΔ_eq : R_Δ = ((6 * C_p) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ)) *
      ((T * Δ) ^ (3 / 2 : ℝ) / ε ^ (1 / 2 : ℝ)) := by
    dsimp only [R_Δ]
    rw [h32, mul_assoc (3 : ℝ), Real.mul_rpow (by norm_num) (mul_nonneg hT.le hΔ)]
    ring
  have hRT_eq : R_T = ((6 * C_p) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ)) *
      (T ^ (3 / 2 : ℝ) / ε ^ (1 / 2 : ℝ)) := by
    dsimp only [R_T]
    rw [h32, Real.mul_rpow (by norm_num) hT.le]
    ring
  have hRL_eq : R_L = ((6 * C_p) ^ (1 / 11 : ℝ) * (3 * α_R) ^ (3 / 11 : ℝ)) *
      (T ^ (12 / 11 : ℝ) * (H.L : ℝ) ^ (3 / 11 : ℝ) / ε ^ (1 / 11 : ℝ)) := by
    dsimp only [R_L]
    have h11 : (((2 + 1 : ℕ) : ℝ) ^ 2 + (2 : ℝ)) = 11 := by norm_num
    have h3 : ((2 + 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [h11, h3, system_term_rpow_eq hT (Nat.cast_nonneg _) hε]
    norm_num
  have hB0_le : max 1 (max R_conv (max R_Δ R_L)) ≤ 1 + R_conv + R_Δ + R_L :=
    max_four_le_sum (mul_nonneg (by positivity) (leakageConvRate_nonneg H W))
      (by rw [hRΔ_eq]; positivity) (by rw [hRL_eq]; positivity)
  have hrle' :
      (r : ℝ) ≤ 1 + max 1 (max R_conv (max R_Δ R_L)) + R_T * costPolylogFactor H W 2 T ε Δ := by
    rw [costPolylogFactor_eq]
    simpa only [Nat.cast_ofNat] using hrle
  have hstep :
      (r : ℝ) ≤ 2 + R_conv + R_Δ + R_L + R_T * costPolylogFactor H W 2 T ε Δ := by linarith
  rw [hRΔ_eq, hRL_eq, hRT_eq] at hstep
  linarith

/-- Table 1 specialization for third-order product formulas (`p = 3`):
`r = \tilde{\mathcal{O}}((T\Delta)^{4/3} / \epsilon^{1/3} + T^{20/19} L^{4/19} / \epsilon^{1/19})`,
with explicit non-asymptotic constants and degree-4 polylogarithmic factor `costPolylogFactor`. -/
theorem trotter_cost_order_three (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (hpos : H.IsPosSemidefGroups) (hp : W.IsOrder H 3)
    {T ε Δ : ℝ} (hT : 0 < T) (hε : 0 < ε) (hΔ : 0 ≤ Δ) :
    ∃ r : ℕ, 1 ≤ r ∧
      ‖(W.eval H (T / (r : ℝ)) ^ r - H.timeEvolution T) * lowEnergyProj H.totalOp Δ‖ ≤ ε ∧
      (r : ℝ) ≤ 2 + 2 * T * leakageConvRate H W +
        ((6 * retainedMainCoeff W 3) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (4 / 3 : ℝ)) *
          ((T * Δ) ^ (4 / 3 : ℝ) / ε ^ (1 / 3 : ℝ)) +
        ((6 * retainedMainCoeff W 3) ^ (1 / 19 : ℝ) *
          (3 * leakageSlopeConst H W 3) ^ (4 / 19 : ℝ)) *
          (T ^ (20 / 19 : ℝ) * (H.L : ℝ) ^ (4 / 19 : ℝ) / ε ^ (1 / 19 : ℝ)) +
        ((6 * retainedMainCoeff W 3) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (4 / 3 : ℝ)) *
          costPolylogFactor H W 3 T ε Δ * (T ^ (4 / 3 : ℝ) / ε ^ (1 / 3 : ℝ)) := by
  obtain ⟨r, hr1, hrle, herr⟩ := trotter_cost_scaling H W hpos hp hT hε hΔ
  refine ⟨r, hr1, herr, ?_⟩
  set C_p := retainedMainCoeff W 3
  set α_R := leakageSlopeConst H W 3
  set R_conv := 2 * T * leakageConvRate H W
  set R_Δ := (6 * C_p) ^ (1 / (3 : ℝ)) * (3 * T * Δ) ^ (1 + 1 / (3 : ℝ)) / ε ^ (1 / (3 : ℝ))
  set R_L := (6 * C_p) ^ (1 / (((3 + 1 : ℕ) : ℝ) ^ 2 + (3 : ℝ))) *
    (3 * α_R) ^ (((3 + 1 : ℕ) : ℝ) / (((3 + 1 : ℕ) : ℝ) ^ 2 + (3 : ℝ))) * T *
    (T * (H.L : ℝ) ^ (3 + 1) / ε) ^ (1 / (((3 + 1 : ℕ) : ℝ) ^ 2 + (3 : ℝ)))
  set R_T := (6 * C_p) ^ (1 / (3 : ℝ)) * (3 * T) ^ (1 + 1 / (3 : ℝ)) / ε ^ (1 / (3 : ℝ))
  have hCp_pos : 0 < C_p := by linarith [two_le_retainedMainCoeff W 3]
  have hαR_nn : 0 ≤ α_R := leakageSlopeConst_nonneg H W 3
  have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
  have hRΔ_eq : R_Δ = ((6 * C_p) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (4 / 3 : ℝ)) *
      ((T * Δ) ^ (4 / 3 : ℝ) / ε ^ (1 / 3 : ℝ)) := by
    dsimp only [R_Δ]
    rw [h43, mul_assoc (3 : ℝ), Real.mul_rpow (by norm_num) (mul_nonneg hT.le hΔ)]
    ring
  have hRT_eq : R_T = ((6 * C_p) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (4 / 3 : ℝ)) *
      (T ^ (4 / 3 : ℝ) / ε ^ (1 / 3 : ℝ)) := by
    dsimp only [R_T]
    rw [h43, Real.mul_rpow (by norm_num) hT.le]
    ring
  have hRL_eq : R_L = ((6 * C_p) ^ (1 / 19 : ℝ) * (3 * α_R) ^ (4 / 19 : ℝ)) *
      (T ^ (20 / 19 : ℝ) * (H.L : ℝ) ^ (4 / 19 : ℝ) / ε ^ (1 / 19 : ℝ)) := by
    dsimp only [R_L]
    have h19 : (((3 + 1 : ℕ) : ℝ) ^ 2 + (3 : ℝ)) = 19 := by norm_num
    have h4 : ((3 + 1 : ℕ) : ℝ) = 4 := by norm_num
    rw [h19, h4, system_term_rpow_eq hT (Nat.cast_nonneg _) hε]
    norm_num
  have hB0_le : max 1 (max R_conv (max R_Δ R_L)) ≤ 1 + R_conv + R_Δ + R_L :=
    max_four_le_sum (mul_nonneg (by positivity) (leakageConvRate_nonneg H W))
      (by rw [hRΔ_eq]; positivity) (by rw [hRL_eq]; positivity)
  have hrle' :
      (r : ℝ) ≤ 1 + max 1 (max R_conv (max R_Δ R_L)) + R_T * costPolylogFactor H W 3 T ε Δ := by
    rw [costPolylogFactor_eq]
    simpa only [Nat.cast_ofNat] using hrle
  have hstep :
      (r : ℝ) ≤ 2 + R_conv + R_Δ + R_L + R_T * costPolylogFactor H W 3 T ε Δ := by linarith
  rw [hRΔ_eq, hRL_eq, hRT_eq] at hstep
  linarith

end TrotterCostScaling

end Papers.arxiv_2402_10362
