module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Irrationality of the
   Deformed Euler Numbers ${\rm e}_{s,t,u}$", arXiv:2406.15930,
   https://arxiv.org/abs/2406.15930. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2406_15930.Fibotorials
public import Papers.arxiv_2406_15930.GeneralizedFibonacci

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deformed `(s, t)`-Exponential Functions and Convergence Regimes

This module formalizes the parabolic Binet limit identities, adjacent-term Fibonacci ratio limit,
and strict parabolic monotonicity criterion from Section 2.1, together with Definition 1 and
Theorem 1 (`theo_exp_conv`) from Section 2.2 of Ronald Orozco López,
*Irrationality of the Deformed Euler Numbers $\mathrm{e}_{s,t,u}$* (`arXiv:2406.15930`), under
standard Lean axioms.

## Main declarations

* `tendsto_binet_quotient`, `tendsto_binet_quotient_zpow`, `tendsto_binet_quotient_two_neg_one`,
  `strictMono_abs_genFib_parabolic_iff`, `strictMono_abs_genFib_neg_parabolic_iff`: parabolic
  Binet quotient limits (`φ → φ'`) and sharp parabolic strict monotonicity equivalence `1 ≤ a`
  for `|{n}_{±2 * √a, -a}|`.
* `deformedExpTerm`, `deformedExp`, `expST`, `expPrimeST`, `bigExpST`, `bigExpPrimeST`,
  `classicalDeformedExp`: deformed `(s, t)`-exponential series, companion functions, and the
  classical deformed exponential `Exp(z, u)`.
* `convRegimeE1`, `convRegimeE2`, `convDiskD1`, `convDiskD2`, `tendsto_genFib_succ_div_genFib`,
  `summable_norm_deformedExpTerm_of_lt_max`, `differentiable_deformedExp_of_lt_max`,
  `differentiable_deformedExp_of_mem_convRegimeE1`,
  `differentiable_deformedExp_of_mem_convRegimeE2`,
  `analyticOnNhd_deformedExp_of_mem_convDiskD1`,
  `analyticOnNhd_deformedExp_of_mem_convDiskD2`, `not_summable_deformedExpTerm_of_gt_radius`,
  `summable_deformedExpTerm_iff_eq_zero_of_gt_max`, `counterexample_theo_exp_conv_part3_or`:
  convergence regimes, adjacent-term ratio limit, entire analyticity, sharp disk analyticity,
  divergence outside the disk, radius-zero regime, and counterexample.

## Source correspondence

* Adjacent-term ratio, parabolic limits, and parabolic monotonicity (Section 2.1):
  `tendsto_genFib_succ_div_genFib`, `tendsto_binet_quotient`, `tendsto_binet_quotient_zpow`,
  `tendsto_binet_quotient_two_neg_one`, `strictMono_abs_genFib_parabolic_iff`,
  `strictMono_abs_genFib_neg_parabolic_iff`.
* Definition 1 (Section 2.2): `deformedExpTerm`, `deformedExp`, `deformedExp_eq_ite`, `expST`,
  `expPrimeST`, `bigExpST`, `bigExpPrimeST`, `classicalDeformedExp`.
* Theorem 1 (`theo_exp_conv`, Section 2.2): `convRegimeE1`, `convRegimeE2`, `convDiskD1`,
  `convDiskD2`, `abs_qRatio_pos_and_lt_one_iff`, `one_lt_abs_qRatio_iff`,
  `differentiable_deformedExp_of_mem_convRegimeE1`,
  `differentiable_deformedExp_of_mem_convRegimeE2`,
  `analyticOnNhd_deformedExp_of_mem_convDiskD1`,
  `analyticOnNhd_deformedExp_of_mem_convDiskD2`,
  `not_summable_deformedExpTerm_of_gt_radius`,
  `summable_deformedExpTerm_iff_eq_zero_of_gt_max`,
  `counterexample_theo_exp_conv_part3_or`.
-/

@[expose] public section

namespace Papers.arxiv_2406_15930

open Filter Metric Set
open scoped Topology

/-! ### Parabolic Binet quotient limits and parabolic strict monotonicity -/

section ParabolicLimitsAndMonotonicity

/-- **Parabolic Binet quotient limit (shifted index).** For any real `c` and `n : ℕ`,
`(x ^ (n + 1) - c ^ (n + 1)) / (x - c) → (n + 1) * c ^ n` as `x → c` (`x ≠ c`). -/
theorem tendsto_binet_quotient (c : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (x ^ (n + 1) - c ^ (n + 1)) / (x - c))
      (𝓝[≠] c) (𝓝 (((n + 1 : ℕ) : ℝ) * c ^ n)) := by
  have h := (hasDerivAt_pow (n + 1) c).tendsto_slope
  simpa only [slope_fun_def_field, Nat.add_sub_cancel] using h

/-- **Parabolic Binet quotient limit (`zpow` form for `1 ≤ n`).** For any real `c` and `n ≥ 1`,
`(x ^ n - c ^ n) / (x - c) → (n : ℝ) * c ^ ((n : ℤ) - 1)` as `x → c` (`x ≠ c`). -/
theorem tendsto_binet_quotient_zpow (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ (x ^ n - c ^ n) / (x - c))
      (𝓝[≠] c) (𝓝 ((n : ℝ) * c ^ ((n : ℤ) - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  rw [hm, zpow_natCast]
  exact tendsto_binet_quotient c m

private lemma continuous_genFib_left (t : ℝ) (n : ℕ) : Continuous (fun s : ℝ ↦ genFib s t n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using continuous_const
  | one => simpa using continuous_const
  | more k ih0 ih1 =>
    have hk : (fun s : ℝ ↦ genFib s t (k + 2)) =
        fun s : ℝ ↦ s * genFib s t (k + 1) + t * genFib s t k := by
      ext s; exact genFib_add_two s t k
    rw [hk]
    exact (continuous_id.mul ih1).add (continuous_const.mul ih0)

/-- **Parabolic specialization of the Binet quotient at `t = -1` as `s → 2⁺`.** For every
`n : ℕ`, `(φ_{s,-1}^n - φ'_{s,-1}^n) / (φ_{s,-1} - φ'_{s,-1}) → n` as `s → 2` from above. -/
theorem tendsto_binet_quotient_two_neg_one (n : ℕ) :
    Tendsto
      (fun s : ℝ ↦
        (phiST s (-1) ^ n - phiPrimeST s (-1) ^ n) / (phiST s (-1) - phiPrimeST s (-1)))
      (𝓝[>] 2) (𝓝 (n : ℝ)) := by
  have hev : (fun s : ℝ ↦
        (phiST s (-1) ^ n - phiPrimeST s (-1) ^ n) / (phiST s (-1) - phiPrimeST s (-1)))
      =ᶠ[𝓝[>] 2] (fun s : ℝ ↦ genFib s (-1) n) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs2 : (2 : ℝ) < s := Set.mem_Ioi.mp hs
    exact (genFib_eq_binet (by nlinarith : (0 : ℝ) < s ^ 2 + 4 * (-1)) n).symm
  have hlim : Tendsto (fun s : ℝ ↦ genFib s (-1) n) (𝓝[>] 2) (𝓝 (n : ℝ)) := by
    have h2 : genFib (2 : ℝ) (-1) n = (n : ℝ) := genFib_two_neg_one n
    rw [← h2]
    exact (continuous_genFib_left (-1) n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev.symm

/-- **Sharp parabolic strict monotonicity (`s = 2 * √a, t = -a`).** For `0 < a`, the sequence
`n ↦ |{n}_{2 * √a, -a}|` is strictly increasing on `ℕ` if and only if `1 ≤ a`. -/
theorem strictMono_abs_genFib_parabolic_iff {a : ℝ} (ha : 0 < a) :
    StrictMono (fun n : ℕ ↦ |genFib (2 * Real.sqrt a) (-a) n|) ↔ 1 ≤ a := by
  have hneg : -(-a) = a := neg_neg a
  have hval : ∀ n : ℕ, |genFib (2 * Real.sqrt a) (-a) n| = (n : ℝ) * Real.sqrt a ^ (n - 1) := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      have hfm := (genFib_parabolic_sqrt_succ (t := -a) (by linarith) m).1
      rw [hneg] at hfm
      rw [hfm, abs_of_nonneg (by positivity), Nat.add_sub_cancel]; push_cast; rfl
  simp_rw [hval]
  constructor
  · intro hsm
    by_contra! ha1
    have hr_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hr_lt : Real.sqrt a < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ha.le ha1
    have hlim : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.sqrt a ^ m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.sqrt a ^ m) atTop (𝓝 0) :=
        tendsto_self_mul_const_pow_of_lt_one hr_pos.le hr_lt
      have h2 : Tendsto (fun m : ℕ ↦ Real.sqrt a ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
      simpa [add_mul, one_mul] using h1.add h2
    have hlt1 : ∃ m : ℕ, ((m + 1 : ℕ) : ℝ) * Real.sqrt a ^ m < 1 :=
      (hlim.eventually (Iio_mem_nhds zero_lt_one)).exists
    rcases hlt1 with ⟨m, hm⟩
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp at hm
    · have hmono := hsm (show 1 < m + 1 by omega)
      simp only [Nat.cast_one, tsub_self, pow_zero, mul_one, Nat.add_sub_cancel] at hmono
      linarith
  · intro ha1
    have hr1 : 1 ≤ Real.sqrt a := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, show m + 1 + 1 - 1 = m + 1 by omega, pow_succ]
      have hm_pos : (0 : ℝ) < Real.sqrt a ^ m := pow_pos (Real.sqrt_pos.mpr ha) m
      have h1 : (m + 1 : ℝ) * Real.sqrt a ^ m < ((m + 2 : ℕ) : ℝ) * Real.sqrt a ^ m := by
        push_cast; nlinarith
      have h2 : ((m + 2 : ℕ) : ℝ) * Real.sqrt a ^ m ≤
          ((m + 2 : ℕ) : ℝ) * (Real.sqrt a ^ m * Real.sqrt a) := by
        refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hm_pos.le hr1) (by positivity)
      push_cast at h1 h2 ⊢; linarith

/-- **Sharp parabolic strict monotonicity (`s = -2 * √a, t = -a`).** For `0 < a`, the sequence
`n ↦ |{n}_{-2 * √a, -a}|` is strictly increasing on `ℕ` if and only if `1 ≤ a`. -/
theorem strictMono_abs_genFib_neg_parabolic_iff {a : ℝ} (ha : 0 < a) :
    StrictMono (fun n : ℕ ↦ |genFib (-2 * Real.sqrt a) (-a) n|) ↔ 1 ≤ a := by
  have heq : (fun n : ℕ ↦ |genFib (-2 * Real.sqrt a) (-a) n|) =
      (fun n : ℕ ↦ |genFib (2 * Real.sqrt a) (-a) n|) := by
    ext n
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hΔ : (0 : ℝ) ≤ (-2 * Real.sqrt a) ^ 2 + 4 * (-a) := by nlinarith
    have hΔpos : (0 : ℝ) ≤ (2 * Real.sqrt a) ^ 2 + 4 * (-a) := by nlinarith
    rw [abs_genFib_eq hΔ n, show |(-2 * Real.sqrt a : ℝ)| = 2 * Real.sqrt a by
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg a))]; ring]
    rw [abs_of_nonneg (genFib_nonneg_of_disc_nonneg (by positivity) hΔpos n)]
  rw [heq]
  exact strictMono_abs_genFib_parabolic_iff ha

end ParabolicLimitsAndMonotonicity

/-! ### Definition 1: Deformed `(s, t)`-exponential functions -/

section DeformedExponentialDef

/-- General `n`-th term `u ^ C(n, 2) * (z ^ n / {n}_{s,t}!)` of the deformed `(s, t)`-exponential
series `exp_{s,t}(z, u)`. -/
noncomputable def deformedExpTerm (s t z u : ℂ) (n : ℕ) : ℂ :=
  u ^ (n.choose 2) * (z ^ n / genFibFactorial s t n)

/-- Definitional formula for `deformedExpTerm`. -/
theorem deformedExpTerm_def (s t z u : ℂ) (n : ℕ) :
    deformedExpTerm s t z u n = u ^ (n.choose 2) * (z ^ n / genFibFactorial s t n) := rfl

/-- Evaluation of the `0`-th term `deformedExpTerm s t z u 0 = 1`. -/
@[simp, grind =]
theorem deformedExpTerm_zero (s t z u : ℂ) : deformedExpTerm s t z u 0 = 1 := by
  simp [deformedExpTerm_def]

/-- Evaluation of the `1`-st term `deformedExpTerm s t z u 1 = z`. -/
@[simp, grind =]
theorem deformedExpTerm_one (s t z u : ℂ) : deformedExpTerm s t z u 1 = z := by
  simp [deformedExpTerm_def]

/-- Norm of `deformedExpTerm (s : ℂ) (t : ℂ) z u n` for real `(s, t)` with `0 ≤ s ^ 2 + 4 * t`. -/
theorem norm_deformedExpTerm_of_disc_nonneg {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (z u : ℂ)
    (n : ℕ) :
    ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖ =
      ‖u‖ ^ (n.choose 2) * (‖z‖ ^ n / genFibFactorial |s| t n) := by
  have hcast : genFibFactorial (s : ℂ) (t : ℂ) n = ((genFibFactorial s t n : ℝ) : ℂ) := by
    simpa using (map_genFibFactorial Complex.ofRealHom s t n).symm
  rw [deformedExpTerm_def, norm_mul, norm_pow, norm_div, norm_pow, hcast, Complex.norm_real,
    Real.norm_eq_abs, abs_genFibFactorial_eq hΔ n]

/-- **Deformed `(s, t)`-exponential function `exp_{s,t}(z, u)`.** Defined as the infinite series
`∑' n : ℕ, u ^ C(n, 2) * (z ^ n / {n}_{s,t}!)`. -/
noncomputable def deformedExp (s t z u : ℂ) : ℂ :=
  ∑' n : ℕ, deformedExpTerm s t z u n

/-- Definitional formula for `deformedExp`. -/
theorem deformedExp_def (s t z u : ℂ) :
    deformedExp s t z u = ∑' n : ℕ, deformedExpTerm s t z u n := rfl

/-- Evaluation at `z = 0`: `exp_{s,t}(0, u) = 1`. -/
@[simp, grind =]
theorem deformedExp_zero_left (s t u : ℂ) : deformedExp s t 0 u = 1 := by
  have h0 : ∀ n : ℕ, n ≠ 0 → deformedExpTerm s t 0 u n = 0 := fun n hn ↦ by
    simp [deformedExpTerm_def, zero_pow hn]
  rw [deformedExp_def, tsum_eq_single 0 h0, deformedExpTerm_zero]

/-- Evaluation at `u = 0`: `exp_{s,t}(z, 0) = 1 + z`. -/
@[simp, grind =]
theorem deformedExp_zero_right (s t z : ℂ) : deformedExp s t z 0 = 1 + z := by
  have h0 : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → deformedExpTerm s t z 0 n = 0 := fun n hn ↦ by
    have hn2 : 2 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    have hch : n.choose 2 ≠ 0 := by
      have : 1 ≤ n.choose 2 := by
        rw [Nat.choose_two_right]
        have : 2 ≤ n * (n - 1) := by
          rcases Nat.exists_eq_add_one_of_ne_zero (by omega : n - 1 ≠ 0) with ⟨k, hk⟩
          nlinarith
        omega
      omega
    simp [deformedExpTerm_def, zero_pow hch]
  rw [deformedExp_def, tsum_eq_sum h0]
  simp

/-- Piecewise characterization: `exp_{s,t}(z, u)` equals the infinite series when `u ≠ 0` and
`1 + z` when `u = 0`. -/
theorem deformedExp_eq_ite (s t z u : ℂ) :
    deformedExp s t z u =
      if u ≠ 0 then ∑' n : ℕ, u ^ (n.choose 2) * (z ^ n / genFibFactorial s t n) else 1 + z := by
  split_ifs with hu
  · rfl
  · rw [not_ne_iff.mp hu, deformedExp_zero_right]

/-- Unweighted `(s, t)`-exponential function `exp_{s,t}(z) = exp_{s,t}(z, 1)`. -/
noncomputable def expST (s t z : ℂ) : ℂ := deformedExp s t z 1

/-- Definitional formula for `expST`. -/
theorem expST_def (s t z : ℂ) : expST s t z = deformedExp s t z 1 := rfl

/-- Series expansion `exp_{s,t}(z) = ∑' n : ℕ, z ^ n / {n}_{s,t}!`. -/
theorem expST_eq_tsum (s t z : ℂ) :
    expST s t z = ∑' n : ℕ, z ^ n / genFibFactorial s t n := by
  simp [expST_def, deformedExp_def, deformedExpTerm_def]

/-- Conjugate deformed `(s, t)`-exponential function `exp'_{s,t}(z) = exp_{s,t}(z, -t)`. -/
noncomputable def expPrimeST (s t z : ℂ) : ℂ := deformedExp s t z (-t)

/-- Definitional formula for `expPrimeST`. -/
theorem expPrimeST_def (s t z : ℂ) : expPrimeST s t z = deformedExp s t z (-t) := rfl

/-- Deformed `(s, t)`-exponential at `u = φ_{s,t}`: `Exp_{s,t}(z) = exp_{s,t}(z, φ_{s,t})`. -/
noncomputable def bigExpST (s t : ℝ) (z : ℂ) : ℂ := deformedExp s t z (phiST s t)

/-- Definitional formula for `bigExpST`. -/
theorem bigExpST_def (s t : ℝ) (z : ℂ) : bigExpST s t z = deformedExp s t z (phiST s t) := rfl

/-- Deformed `(s, t)`-exponential at `u = φ'_{s,t}`: `Exp'_{s,t}(z) = exp_{s,t}(z, φ'_{s,t})`. -/
noncomputable def bigExpPrimeST (s t : ℝ) (z : ℂ) : ℂ := deformedExp s t z (phiPrimeST s t)

/-- Definitional formula for `bigExpPrimeST`. -/
theorem bigExpPrimeST_def (s t : ℝ) (z : ℂ) :
    bigExpPrimeST s t z = deformedExp s t z (phiPrimeST s t) := rfl

/-- Classical deformed exponential `Exp(z, q) = ∑' n : ℕ, q ^ C(n, 2) * (z ^ n / n!)`. -/
noncomputable def classicalDeformedExp (z q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ))

/-- Definitional formula for `classicalDeformedExp`. -/
theorem classicalDeformedExp_def (z q : ℂ) :
    classicalDeformedExp z q = ∑' n : ℕ, q ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)) := rfl

/-- At `(s, t) = (2, -1)`, `exp_{2,-1}(z, u)` equals `classicalDeformedExp z u`. -/
@[simp, grind =]
theorem deformedExp_two_neg_one_eq_classicalDeformedExp (z u : ℂ) :
    deformedExp 2 (-1) z u = classicalDeformedExp z u := by
  simp [deformedExp_def, deformedExpTerm_def, classicalDeformedExp_def]

end DeformedExponentialDef

/-! ### Convergence regimes and analyticity -/

section ConvergenceRegimes

/-- First entire-convergence parameter region `E_1 = {(q, u) : 0 < |q| < 1, 0 < u < |φ_{s,t}|}`. -/
def convRegimeE1 (s t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 = qRatio s t ∧ 0 < |p.1| ∧ |p.1| < 1 ∧ 0 < p.2 ∧ p.2 < |phiST s t|}

/-- Second entire-convergence parameter region `E_2 = {(q, u) : 1 < |q|, 0 < u < |φ'_{s,t}|}`. -/
def convRegimeE2 (s t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 = qRatio s t ∧ 1 < |p.1| ∧ 0 < p.2 ∧ p.2 < |phiPrimeST s t|}

/-- Open disk `D_1 = {z ∈ ℂ : ‖z‖ < |φ_{s,t}| / √(s ^ 2 + 4 * t)}` for `u = |φ_{s,t}|`. -/
def convDiskD1 (s t : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < |phiST s t| / Real.sqrt (s ^ 2 + 4 * t)}

/-- Open disk `D_2 = {z ∈ ℂ : ‖z‖ < |φ'_{s,t}| / √(s ^ 2 + 4 * t)}` for `u = |φ'_{s,t}|`. -/
def convDiskD2 (s t : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t)}

@[simp, grind =]
theorem mem_convRegimeE1_iff (s t : ℝ) (p : ℝ × ℝ) :
    p ∈ convRegimeE1 s t ↔
      p.1 = qRatio s t ∧ 0 < |p.1| ∧ |p.1| < 1 ∧ 0 < p.2 ∧ p.2 < |phiST s t| := Iff.rfl

@[simp, grind =]
theorem mem_convRegimeE2_iff (s t : ℝ) (p : ℝ × ℝ) :
    p ∈ convRegimeE2 s t ↔
      p.1 = qRatio s t ∧ 1 < |p.1| ∧ 0 < p.2 ∧ p.2 < |phiPrimeST s t| := Iff.rfl

@[simp, grind =]
theorem mem_convDiskD1_iff (s t : ℝ) (z : ℂ) :
    z ∈ convDiskD1 s t ↔ ‖z‖ < |phiST s t| / Real.sqrt (s ^ 2 + 4 * t) := Iff.rfl

@[simp, grind =]
theorem mem_convDiskD2_iff (s t : ℝ) (z : ℂ) :
    z ∈ convDiskD2 s t ↔ ‖z‖ < |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t) := Iff.rfl

theorem isOpen_convDiskD1 (s t : ℝ) : IsOpen (convDiskD1 s t) := by
  simpa [convDiskD1, Metric.ball, dist_zero_right] using
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) (|phiST s t| / Real.sqrt (s ^ 2 + 4 * t))))

theorem isOpen_convDiskD2 (s t : ℝ) : IsOpen (convDiskD2 s t) := by
  have h : convDiskD2 s t =
      Metric.ball (0 : ℂ) (|phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t)) := by
    ext z; simp [mem_convDiskD2_iff, Metric.mem_ball, dist_zero_right]
  rw [h]
  exact Metric.isOpen_ball

/-- In `ℝ`, for `s ≠ 0` and `t ≠ 0`, `0 < |qRatio s t| ∧ |qRatio s t| < 1` holds if and only if
`0 < s` and `0 < s ^ 2 + 4 * t`. -/
theorem abs_qRatio_pos_and_lt_one_iff {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (0 < |qRatio s t| ∧ |qRatio s t| < 1) ↔ (0 < s ∧ 0 < s ^ 2 + 4 * t) := by
  rcases le_or_gt (s ^ 2 + 4 * t) 0 with hΔ | hΔ
  · have hsq : Real.sqrt (s ^ 2 + 4 * t) = 0 := Real.sqrt_eq_zero'.mpr hΔ
    have hφ : phiST s t ≠ 0 := by rw [phiST_def, hsq, add_zero]; exact div_ne_zero hs two_ne_zero
    have hq : qRatio s t = 1 := by
      rw [qRatio_def, phiST_def, phiPrimeST_def, hsq, add_zero, sub_zero]
      exact div_self (by rwa [phiST_def, hsq, add_zero] at hφ)
    constructor
    · rintro ⟨_, hlt⟩; rw [hq, abs_one] at hlt; linarith
    · rintro ⟨_, hpos⟩; linarith
  · have hφ_ne : phiST s t ≠ 0 := phiST_ne_zero_of_ne_zero ht hΔ.le
    have hφ'_ne : phiPrimeST s t ≠ 0 := fun h0 ↦ by
      have hmul := phiST_mul_phiPrimeST hΔ.le
      rw [h0, mul_zero] at hmul
      exact ht (neg_eq_zero.mp hmul.symm)
    have hq_pos : 0 < |qRatio s t| := by
      rw [qRatio_def, abs_pos]; exact div_ne_zero hφ'_ne hφ_ne
    have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + 4 * t) := Real.sqrt_pos.mpr hΔ
    constructor
    · rintro ⟨_, hlt⟩
      refine ⟨?_, hΔ⟩
      rw [qRatio_def, abs_div, div_lt_one (abs_pos.mpr hφ_ne)] at hlt
      by_contra! hs_le
      have hsq : |phiPrimeST s t| ^ 2 < |phiST s t| ^ 2 := by
        nlinarith [abs_nonneg (phiPrimeST s t)]
      rw [sq_abs, sq_abs, phiST_def, phiPrimeST_def] at hsq
      have : s * Real.sqrt (s ^ 2 + 4 * t) > 0 := by linarith
      nlinarith
    · rintro ⟨hs_pos, _⟩
      refine ⟨hq_pos, ?_⟩
      have hφ_pos : 0 < phiST s t := phiST_pos_of_pos hs_pos
      rw [qRatio_def, abs_div, div_lt_one (abs_pos.mpr hφ_ne), abs_lt,
        abs_of_pos hφ_pos]
      refine ⟨?_, ?_⟩
      · rw [phiST_def, phiPrimeST_def]; linarith
      · rw [phiST_def, phiPrimeST_def]; linarith

/-- In `ℝ`, for `s ≠ 0` and `t ≠ 0`, `1 < |qRatio s t|` holds if and only if
`s < 0` and `0 < s ^ 2 + 4 * t`. -/
theorem one_lt_abs_qRatio_iff {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    1 < |qRatio s t| ↔ (s < 0 ∧ 0 < s ^ 2 + 4 * t) := by
  rcases le_or_gt (s ^ 2 + 4 * t) 0 with hΔ | hΔ
  · have hsq : Real.sqrt (s ^ 2 + 4 * t) = 0 := Real.sqrt_eq_zero'.mpr hΔ
    have hφ : phiST s t ≠ 0 := by rw [phiST_def, hsq, add_zero]; exact div_ne_zero hs two_ne_zero
    have hq : qRatio s t = 1 := by
      rw [qRatio_def, phiST_def, phiPrimeST_def, hsq, add_zero, sub_zero]
      exact div_self (by rwa [phiST_def, hsq, add_zero] at hφ)
    constructor
    · intro hgt; rw [hq, abs_one] at hgt; linarith
    · rintro ⟨_, hpos⟩; linarith
  · have hφ_ne : phiST s t ≠ 0 := phiST_ne_zero_of_ne_zero ht hΔ.le
    have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + 4 * t) := Real.sqrt_pos.mpr hΔ
    constructor
    · intro hgt
      refine ⟨?_, hΔ⟩
      rw [qRatio_def, abs_div, one_lt_div (abs_pos.mpr hφ_ne)] at hgt
      by_contra! hs_ge
      have hsq : |phiST s t| ^ 2 < |phiPrimeST s t| ^ 2 := by nlinarith [abs_nonneg (phiST s t)]
      rw [sq_abs, sq_abs, phiST_def, phiPrimeST_def] at hsq
      have : s * Real.sqrt (s ^ 2 + 4 * t) < 0 := by linarith
      nlinarith
    · rintro ⟨hs_neg, _⟩
      rw [qRatio_def, abs_div, one_lt_div (abs_pos.mpr hφ_ne), abs_of_neg
        (by rw [phiPrimeST_def]; linarith : phiPrimeST s t < 0), abs_lt]
      constructor <;> rw [phiST_def, phiPrimeST_def] <;> linarith

/-- Reduction of `max |φ_{s,t}| |φ'_{s,t}|` to `φ_{|s|, t}` for all real `s, t`. -/
theorem phiST_abs_eq_max (s t : ℝ) :
    phiST |s| t = max |phiST s t| |phiPrimeST s t| := by
  have hsqrt : 0 ≤ Real.sqrt (s ^ 2 + 4 * t) := Real.sqrt_nonneg _
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have h1 : 0 ≤ phiST s t := by rw [phiST_def]; linarith
    have h2 : |phiPrimeST s t| ≤ phiST s t := by
      rw [abs_le, phiST_def, phiPrimeST_def]; constructor <;> linarith
    rw [abs_of_nonneg h1, max_eq_left h2]
  · rw [abs_of_neg hs, phiST_neg_left]
    have h1 : phiPrimeST s t < 0 := by rw [phiPrimeST_def]; linarith
    have h2 : |phiST s t| ≤ -phiPrimeST s t := by
      rw [abs_le, phiST_def, phiPrimeST_def]; constructor <;> linarith
    rw [abs_of_neg h1, max_eq_right h2]

/-- Positivity `0 < φ_{|s|, t}` for `s ≠ 0`. -/
theorem phiST_abs_pos {s t : ℝ} (hs : s ≠ 0) : 0 < phiST |s| t :=
  phiST_pos_of_pos (abs_pos.mpr hs)

/-- Subunit ratio `|qRatio |s| t| < 1` for `s ≠ 0`, `t ≠ 0`, and `0 < s ^ 2 + 4 * t`. -/
theorem abs_qRatio_abs_lt_one {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hΔ : 0 < s ^ 2 + 4 * t) :
    |qRatio |s| t| < 1 :=
  ((abs_qRatio_pos_and_lt_one_iff (abs_ne_zero.mpr hs) ht).mpr
    ⟨abs_pos.mpr hs, by rwa [sq_abs]⟩).2

/-- Asymptotic limit of `{n + 1}_{|s|, t} / φ_{|s|, t} ^ n` in the hyperbolic regime. -/
theorem tendsto_genFib_abs_div_phiST_pow {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) :
    Tendsto (fun n : ℕ ↦ genFib |s| t (n + 1) / phiST |s| t ^ n)
      atTop (𝓝 (phiST |s| t / Real.sqrt (s ^ 2 + 4 * t))) := by
  have hΔ' : 0 < |s| ^ 2 + 4 * t := by rwa [sq_abs]
  have hφ_pos : 0 < phiST |s| t := phiST_abs_pos hs
  have hq_lt : |qRatio |s| t| < 1 := abs_qRatio_abs_lt_one hs ht hΔ
  have hdiff : phiST |s| t - phiPrimeST |s| t = Real.sqrt (s ^ 2 + 4 * t) := by
    rw [phiST_sub_phiPrimeST, sq_abs]
  have heq : (fun n : ℕ ↦ genFib |s| t (n + 1) / phiST |s| t ^ n) =
      fun n : ℕ ↦
        (phiST |s| t / Real.sqrt (s ^ 2 + 4 * t)) * (1 - qRatio |s| t ^ (n + 1)) := by
    ext n
    rw [genFib_eq_binet hΔ' (n + 1), hdiff, qRatio_def, div_pow, pow_succ]
    field_simp [hφ_pos.ne', (Real.sqrt_pos.mpr hΔ).ne']
  rw [heq]
  have hq_lim : Tendsto (fun n : ℕ ↦ qRatio |s| t ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq_lt).comp (tendsto_add_atTop_nat 1)
  have hsub : Tendsto (fun n : ℕ ↦ 1 - qRatio |s| t ^ (n + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hq_lim
  simpa [sub_zero, mul_one] using tendsto_const_nhds.mul hsub

/-- **Adjacent-term ratio limit `{n + 1}_{s,t} / {n}_{s,t} → φ_{s,t}`:** for `0 < s`, `t ≠ 0`, and
`0 < s ^ 2 + 4 * t`, the ratio of consecutive generalized `(s, t)`-Fibonacci numbers converges to
the `(s, t)`-Fibonacci constant `φ_{s,t}`. -/
theorem tendsto_genFib_succ_div_genFib {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) :
    Tendsto (fun n : ℕ ↦ genFib s t (n + 1) / genFib s t n) atTop (𝓝 (phiST s t)) := by
  have hφ_pos : 0 < phiST s t := phiST_pos_of_pos hs
  have hlim := tendsto_genFib_abs_div_phiST_pow hs.ne' ht hΔ
  rw [abs_of_pos hs] at hlim
  set L : ℝ := phiST s t / Real.sqrt (s ^ 2 + 4 * t)
  have hL_pos : 0 < L := div_pos hφ_pos (Real.sqrt_pos.mpr hΔ)
  have hnum : Tendsto (fun n : ℕ ↦ genFib s t (n + 2) / phiST s t ^ (n + 1)) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hquot : Tendsto
      (fun n : ℕ ↦
        phiST s t * ((genFib s t (n + 2) / phiST s t ^ (n + 1)) /
          (genFib s t (n + 1) / phiST s t ^ n)))
      atTop (𝓝 (phiST s t * (L / L))) :=
    tendsto_const_nhds.mul (hnum.div hlim hL_pos.ne')
  rw [div_self hL_pos.ne', mul_one] at hquot
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine hquot.congr fun n ↦ ?_
  have hg_ne : genFib s t (n + 1) ≠ 0 := (genFib_pos_of_disc_nonneg hs hΔ.le (Nat.succ_pos n)).ne'
  rw [pow_succ]
  field_simp [hφ_pos.ne', hg_ne]

/-- Ratio of consecutive real bounds `‖u‖ ^ C(n, 2) * (r ^ n / {|s|,t}! n)`. -/
private lemma deformedExp_realTerm_ratio {s t r a : ℝ} (hs : s ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) (hr : 0 < r) (ha : 0 < a) (n : ℕ) :
    (a ^ ((n + 1).choose 2) * (r ^ (n + 1) / genFibFactorial |s| t (n + 1))) /
        (a ^ (n.choose 2) * (r ^ n / genFibFactorial |s| t n)) =
      (a / phiST |s| t) ^ n * (r / (genFib |s| t (n + 1) / phiST |s| t ^ n)) := by
  have hΔ' : 0 ≤ |s| ^ 2 + 4 * t := by rw [sq_abs]; exact hΔ.le
  have hφ_pos : 0 < phiST |s| t := phiST_abs_pos hs
  have hf_pos : 0 < genFibFactorial |s| t n :=
    genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' n
  have hg_pos : 0 < genFib |s| t (n + 1) :=
    genFib_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (Nat.succ_pos n)
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  rw [hch, pow_add, pow_succ, genFibFactorial_succ, div_pow]
  field_simp [ha.ne', hr.ne', hφ_pos.ne', hf_pos.ne', hg_pos.ne']

/-- **Summability of norms on `ℝ` for `0 ≤ a < max |φ_{s,t}| |φ'_{s,t}|` and all `r ≥ 0`.** -/
lemma summable_deformedExp_realTerm_of_lt_max {s t r a : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) (hr : 0 ≤ r) (ha0 : 0 ≤ a)
    (ha : a < max |phiST s t| |phiPrimeST s t|) :
    Summable (fun n : ℕ ↦ a ^ (n.choose 2) * (r ^ n / genFibFactorial |s| t n)) := by
  have hΔ' : 0 ≤ |s| ^ 2 + 4 * t := by rw [sq_abs]; exact hΔ.le
  have hφ_pos : 0 < phiST |s| t := phiST_abs_pos hs
  have hφ_eq : phiST |s| t = max |phiST s t| |phiPrimeST s t| := phiST_abs_eq_max s t
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow hn0]
  · rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · exact summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ by
        have hn2 : 2 ≤ n := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          omega
        have hch : n.choose 2 ≠ 0 := by
          have : 1 ≤ n.choose 2 := by
            rw [Nat.choose_two_right]
            have : 2 ≤ n * (n - 1) := by
              rcases Nat.exists_eq_add_one_of_ne_zero (by omega : n - 1 ≠ 0) with ⟨k, hk⟩
              nlinarith
            omega
          omega
        simp [zero_pow hch]
    · refine summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num) ?_ ?_
      · filter_upwards with n
        have hf_pos : 0 < genFibFactorial |s| t n :=
          genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' n
        exact (mul_pos (pow_pos ha_pos _) (div_pos (pow_pos hr_pos _) hf_pos)).ne'
      · have heq : (fun n : ℕ ↦
            ‖a ^ ((n + 1).choose 2) * (r ^ (n + 1) / genFibFactorial |s| t (n + 1))‖ /
              ‖a ^ (n.choose 2) * (r ^ n / genFibFactorial |s| t n)‖) =
            fun n : ℕ ↦
              (a / phiST |s| t) ^ n * (r / (genFib |s| t (n + 1) / phiST |s| t ^ n)) := by
          ext n
          have hf_pos : 0 < genFibFactorial |s| t n :=
            genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' n
          have hf1_pos : 0 < genFibFactorial |s| t (n + 1) :=
            genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (n + 1)
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          exact deformedExp_realTerm_ratio hs hΔ hr_pos ha_pos n
        rw [heq]
        have hq1 : Tendsto (fun n : ℕ ↦ (a / phiST |s| t) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha_pos.le hφ_pos.le)
            ((div_lt_one hφ_pos).mpr (hφ_eq.symm ▸ ha))
        have hlim_denom := tendsto_genFib_abs_div_phiST_pow hs ht hΔ
        have hlim_pos : 0 < phiST |s| t / Real.sqrt (s ^ 2 + 4 * t) :=
          div_pos hφ_pos (Real.sqrt_pos.mpr hΔ)
        have hq2 : Tendsto (fun n : ℕ ↦ r / (genFib |s| t (n + 1) / phiST |s| t ^ n))
            atTop (𝓝 (r / (phiST |s| t / Real.sqrt (s ^ 2 + 4 * t)))) :=
          tendsto_const_nhds.div hlim_denom hlim_pos.ne'
        simpa [zero_mul] using hq1.mul hq2

/-- **Absolute summability in the entire hyperbolic regime (`‖u‖ < max |φ_{s,t}| |φ'_{s,t}|`).** -/
theorem summable_norm_deformedExpTerm_of_lt_max {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) (z : ℂ) {u : ℂ} (hu : ‖u‖ < max |phiST s t| |phiPrimeST s t|) :
    Summable (fun n : ℕ ↦ ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖) := by
  simp_rw [norm_deformedExpTerm_of_disc_nonneg hΔ.le]
  exact summable_deformedExp_realTerm_of_lt_max hs ht hΔ (norm_nonneg z) (norm_nonneg u) hu

/-- **Summability in the entire hyperbolic regime (`‖u‖ < max |φ_{s,t}| |φ'_{s,t}|`).** -/
theorem summable_deformedExpTerm_of_lt_max {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) (z : ℂ) {u : ℂ} (hu : ‖u‖ < max |phiST s t| |phiPrimeST s t|) :
    Summable (deformedExpTerm (s : ℂ) (t : ℂ) z u) :=
  (summable_norm_deformedExpTerm_of_lt_max hs ht hΔ z hu).of_norm

/-- **Entire complex differentiability when `‖u‖ < max |φ_{s,t}| |φ'_{s,t}|`.** -/
theorem differentiable_deformedExp_of_lt_max {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u : ℂ} (hu : ‖u‖ < max |phiST s t| |phiPrimeST s t|) :
    Differentiable ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u) := by
  intro z₀
  have hr : 0 ≤ ‖z₀‖ + 1 := by positivity
  have hsum := summable_deformedExp_realTerm_of_lt_max hs ht hΔ hr (norm_nonneg u) hu
  have hdiffOn : DifferentiableOn ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u)
      (Metric.ball 0 (‖z₀‖ + 1)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun n ↦ ?_) Metric.isOpen_ball ?_
    · exact ((differentiable_pow n).div_const _).const_mul _ |>.differentiableOn
    · intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_deformedExpTerm_of_disc_nonneg hΔ.le]
      have hpow : ‖w‖ ^ n ≤ (‖z₀‖ + 1) ^ n := pow_le_pow_left₀ (norm_nonneg w) hw.le n
      have hden_pos : 0 < genFibFactorial |s| t n :=
        genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) (by rw [sq_abs]; exact hΔ.le) n
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hden_pos.le) (by positivity)
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_zero_right]; linarith))

/-- **Entire analyticity when `‖u‖ < max |φ_{s,t}| |φ'_{s,t}|`.** -/
theorem analyticOnNhd_deformedExp_of_lt_max {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u : ℂ} (hu : ‖u‖ < max |phiST s t| |phiPrimeST s t|) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (differentiable_deformedExp_of_lt_max hs ht hΔ hu)

/-- **Entire differentiability on `E_1`:** if `(qRatio s t, u) ∈ convRegimeE1 s t` (with `s ≠ 0`,
`t ≠ 0`), then `z ↦ exp_{s,t}(z, u)` is entire. -/
theorem differentiable_deformedExp_of_mem_convRegimeE1 {s t u : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : (qRatio s t, u) ∈ convRegimeE1 s t) :
    Differentiable ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z (u : ℂ)) := by
  rcases (mem_convRegimeE1_iff s t (qRatio s t, u)).mp hu with ⟨_, hq0, hq1, hu0, huφ⟩
  have hΔ : 0 < s ^ 2 + 4 * t := ((abs_qRatio_pos_and_lt_one_iff hs ht).mp ⟨hq0, hq1⟩).2
  have hnorm : ‖(u : ℂ)‖ < max |phiST s t| |phiPrimeST s t| := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu0.le]
    exact lt_of_lt_of_le huφ (le_max_left _ _)
  exact differentiable_deformedExp_of_lt_max hs ht hΔ hnorm

/-- **Entire differentiability on `E_2`:** if `(qRatio s t, u) ∈ convRegimeE2 s t` (with `s ≠ 0`,
`t ≠ 0`), then `z ↦ exp_{s,t}(z, u)` is entire. -/
theorem differentiable_deformedExp_of_mem_convRegimeE2 {s t u : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : (qRatio s t, u) ∈ convRegimeE2 s t) :
    Differentiable ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z (u : ℂ)) := by
  rcases (mem_convRegimeE2_iff s t (qRatio s t, u)).mp hu with ⟨_, hq1, hu0, huφ'⟩
  have hΔ : 0 < s ^ 2 + 4 * t := ((one_lt_abs_qRatio_iff hs ht).mp hq1).2
  have hnorm : ‖(u : ℂ)‖ < max |phiST s t| |phiPrimeST s t| := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu0.le]
    exact lt_of_lt_of_le huφ' (le_max_right _ _)
  exact differentiable_deformedExp_of_lt_max hs ht hΔ hnorm

/-- Summability of real boundary terms `φ_{|s|, t} ^ C(n, 2) * (r ^ n / {|s|,t}! n)` when
`0 ≤ r < φ_{|s|, t} / √(s ^ 2 + 4 * t)`. -/
lemma summable_deformedExp_realTerm_of_eq_max {s t r : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) (hr0 : 0 ≤ r)
    (hr : r < max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t)) :
    Summable (fun n : ℕ ↦
      max |phiST s t| |phiPrimeST s t| ^ (n.choose 2) * (r ^ n / genFibFactorial |s| t n)) := by
  have hΔ' : 0 ≤ |s| ^ 2 + 4 * t := by rw [sq_abs]; exact hΔ.le
  have hφ_pos : 0 < phiST |s| t := phiST_abs_pos hs
  have hφ_eq : phiST |s| t = max |phiST s t| |phiPrimeST s t| := phiST_abs_eq_max s t
  rw [← hφ_eq] at hr ⊢
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow hn0]
  · have hlim_pos : 0 < phiST |s| t / Real.sqrt (s ^ 2 + 4 * t) :=
      div_pos hφ_pos (Real.sqrt_pos.mpr hΔ)
    refine summable_of_ratio_test_tendsto_lt_one
        (l := r / (phiST |s| t / Real.sqrt (s ^ 2 + 4 * t))) ((div_lt_one hlim_pos).mpr hr) ?_ ?_
    · filter_upwards with n
      have hf_pos : 0 < genFibFactorial |s| t n :=
        genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' n
      exact (mul_pos (pow_pos hφ_pos _) (div_pos (pow_pos hr_pos _) hf_pos)).ne'
    · have heq : (fun n : ℕ ↦
          ‖phiST |s| t ^ ((n + 1).choose 2) * (r ^ (n + 1) / genFibFactorial |s| t (n + 1))‖ /
            ‖phiST |s| t ^ (n.choose 2) * (r ^ n / genFibFactorial |s| t n)‖) =
          fun n : ℕ ↦ r / (genFib |s| t (n + 1) / phiST |s| t ^ n) := by
        ext n
        have hf_pos : 0 < genFibFactorial |s| t n :=
          genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' n
        have hf1_pos : 0 < genFibFactorial |s| t (n + 1) :=
          genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (n + 1)
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
          deformedExp_realTerm_ratio hs hΔ hr_pos hφ_pos n, div_self hφ_pos.ne', one_pow,
          one_mul]
      rw [heq]
      exact tendsto_const_nhds.div (tendsto_genFib_abs_div_phiST_pow hs ht hΔ) hlim_pos.ne'

/-- **Absolute summability on the boundary disk (`‖u‖ = max |φ_{s,t}| |φ'_{s,t}|`).** -/
theorem summable_norm_deformedExpTerm_of_eq_max {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u z : ℂ} (hu : ‖u‖ = max |phiST s t| |phiPrimeST s t|)
    (hz : ‖z‖ < max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t)) :
    Summable (fun n : ℕ ↦ ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖) := by
  simp_rw [norm_deformedExpTerm_of_disc_nonneg hΔ.le, hu]
  exact summable_deformedExp_realTerm_of_eq_max hs ht hΔ (norm_nonneg z) hz

/-- **Analyticity on the boundary disk (`‖u‖ = max |φ_{s,t}| |φ'_{s,t}|`).** -/
theorem analyticOnNhd_deformedExp_of_eq_max {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u : ℂ} (hu : ‖u‖ = max |phiST s t| |phiPrimeST s t|) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u)
      (Metric.ball 0 (max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t))) := by
  rw [Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball]
  intro z₀ hz₀
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  set R : ℝ := (‖z₀‖ + max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t)) / 2
  have hR_nonneg : 0 ≤ R := by
    have h1 : 0 ≤ max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t) := by positivity
    have h2 : 0 ≤ ‖z₀‖ := norm_nonneg z₀
    dsimp only [R]; linarith
  have hR_gt : ‖z₀‖ < R := by dsimp only [R]; linarith
  have hR_lt : R < max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t) := by
    dsimp only [R]; linarith
  have hsum := summable_deformedExp_realTerm_of_eq_max hs ht hΔ hR_nonneg hR_lt
  have hdiffBall : DifferentiableOn ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u)
      (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun n ↦ ?_) Metric.isOpen_ball ?_
    · exact ((differentiable_pow n).div_const _).const_mul _ |>.differentiableOn
    · intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_deformedExpTerm_of_disc_nonneg hΔ.le, hu]
      have hpow : ‖w‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg w) hw.le n
      have hden_pos : 0 < genFibFactorial |s| t n :=
        genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) (by rw [sq_abs]; exact hΔ.le) n
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hden_pos.le) (by positivity)
  exact (hdiffBall.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_zero_right]; exact hR_gt))).differentiableWithinAt

/-- When `0 < |qRatio s t| < 1` (`s > 0`, `Δ > 0`), `|φ_{s,t}| = max |φ_{s,t}| |φ'_{s,t}|`. -/
theorem abs_phiST_eq_max_of_abs_qRatio_lt_one {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hq0 : 0 < |qRatio s t|) (hq1 : |qRatio s t| < 1) :
    |phiST s t| = max |phiST s t| |phiPrimeST s t| ∧ 0 < s ^ 2 + 4 * t := by
  rcases (abs_qRatio_pos_and_lt_one_iff hs ht).mp ⟨hq0, hq1⟩ with ⟨hs_pos, hΔ⟩
  have hφ_eq : phiST |s| t = max |phiST s t| |phiPrimeST s t| := phiST_abs_eq_max s t
  rw [abs_of_pos hs_pos] at hφ_eq
  exact ⟨(abs_of_pos (phiST_pos_of_pos hs_pos)).trans hφ_eq, hΔ⟩

/-- When `1 < |qRatio s t|` (`s < 0`, `Δ > 0`), `|φ'_{s,t}| = max |φ_{s,t}| |φ'_{s,t}|`. -/
theorem abs_phiPrimeST_eq_max_of_one_lt_abs_qRatio {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hq1 : 1 < |qRatio s t|) :
    |phiPrimeST s t| = max |phiST s t| |phiPrimeST s t| ∧ 0 < s ^ 2 + 4 * t := by
  rcases (one_lt_abs_qRatio_iff hs ht).mp hq1 with ⟨hs_neg, hΔ⟩
  have hφ_eq : phiST |s| t = max |phiST s t| |phiPrimeST s t| := phiST_abs_eq_max s t
  rw [abs_of_neg hs_neg, phiST_neg_left] at hφ_eq
  have hφ'_neg : phiPrimeST s t < 0 := by
    rw [phiPrimeST_def]; linarith [Real.sqrt_nonneg (s ^ 2 + 4 * t)]
  exact ⟨(abs_of_neg hφ'_neg).trans hφ_eq, hΔ⟩

/-- **Disk analyticity on `D_1` (`0 < |q| < 1` and `‖u‖ = |φ_{s,t}|`):** `exp_{s,t}(·, u)` is
analytic on `convDiskD1 s t`. -/
theorem analyticOnNhd_deformedExp_of_mem_convDiskD1 {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hq0 : 0 < |qRatio s t|) (hq1 : |qRatio s t| < 1) {u : ℂ} (hu : ‖u‖ = |phiST s t|) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u) (convDiskD1 s t) := by
  rcases abs_phiST_eq_max_of_abs_qRatio_lt_one hs ht hq0 hq1 with ⟨hmax, hΔ⟩
  have hset : convDiskD1 s t =
      Metric.ball 0 (max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t)) := by
    ext z; rw [mem_convDiskD1_iff, Metric.mem_ball, dist_zero_right]; conv_lhs => rw [hmax]
  rw [hset]
  exact analyticOnNhd_deformedExp_of_eq_max hs ht hΔ (hu.trans hmax)

/-- **Summability and analyticity on `D_1` (exact real parameter `u = |φ_{s,t}|`).** -/
theorem summable_and_analyticOnNhd_convDiskD1 {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hq0 : 0 < |qRatio s t|) (hq1 : |qRatio s t| < 1) :
    (∀ z ∈ convDiskD1 s t,
        Summable (deformedExpTerm (s : ℂ) (t : ℂ) z ((|phiST s t| : ℝ) : ℂ))) ∧
      AnalyticOnNhd ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z ((|phiST s t| : ℝ) : ℂ))
        (convDiskD1 s t) := by
  rcases abs_phiST_eq_max_of_abs_qRatio_lt_one hs ht hq0 hq1 with ⟨hmax, hΔ⟩
  have hu : ‖((|phiST s t| : ℝ) : ℂ)‖ = max |phiST s t| |phiPrimeST s t| := by
    rw [Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]; exact hmax
  refine ⟨fun z hz ↦ ?_, analyticOnNhd_deformedExp_of_mem_convDiskD1 hs ht hq0 hq1
    (by rw [Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)])⟩
  rw [mem_convDiskD1_iff] at hz; conv at hz => rw [hmax]
  exact (summable_norm_deformedExpTerm_of_eq_max hs ht hΔ hu hz).of_norm

/-- **Disk analyticity on `D_2` (`1 < |q|` and `‖u‖ = |φ'_{s,t}|`):** `exp_{s,t}(·, u)` is
analytic on `convDiskD2 s t`. -/
theorem analyticOnNhd_deformedExp_of_mem_convDiskD2 {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hq1 : 1 < |qRatio s t|) {u : ℂ} (hu : ‖u‖ = |phiPrimeST s t|) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u) (convDiskD2 s t) := by
  rcases abs_phiPrimeST_eq_max_of_one_lt_abs_qRatio hs ht hq1 with ⟨hmax, hΔ⟩
  have hset : convDiskD2 s t =
      Metric.ball 0 (max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t)) := by
    ext z; rw [mem_convDiskD2_iff, Metric.mem_ball, dist_zero_right]; conv_lhs => rw [hmax]
  rw [hset]
  exact analyticOnNhd_deformedExp_of_eq_max hs ht hΔ (hu.trans hmax)

/-- **Summability and analyticity on `D_2` (exact real parameter `u = |φ'_{s,t}|`).** -/
theorem summable_and_analyticOnNhd_convDiskD2 {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hq1 : 1 < |qRatio s t|) :
    (∀ z ∈ convDiskD2 s t,
        Summable (deformedExpTerm (s : ℂ) (t : ℂ) z ((|phiPrimeST s t| : ℝ) : ℂ))) ∧
      AnalyticOnNhd ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z ((|phiPrimeST s t| : ℝ) : ℂ))
        (convDiskD2 s t) := by
  rcases abs_phiPrimeST_eq_max_of_one_lt_abs_qRatio hs ht hq1 with ⟨hmax, hΔ⟩
  have hu : ‖((|phiPrimeST s t| : ℝ) : ℂ)‖ = max |phiST s t| |phiPrimeST s t| := by
    rw [Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]; exact hmax
  refine ⟨fun z hz ↦ ?_, analyticOnNhd_deformedExp_of_mem_convDiskD2 hs ht hq1
    (by rw [Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)])⟩
  rw [mem_convDiskD2_iff] at hz; conv at hz => rw [hmax]
  exact (summable_norm_deformedExpTerm_of_eq_max hs ht hΔ hu hz).of_norm

/-- **Sharpness outside the closed boundary disk (`‖u‖ = max |φ_{s,t}| |φ'_{s,t}|`):** when
`max |φ_{s,t}| |φ'_{s,t}| / √(s ^ 2 + 4 * t) < ‖z‖`, the defining series diverges. -/
theorem not_summable_deformedExpTerm_of_gt_radius {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u z : ℂ} (hu : ‖u‖ = max |phiST s t| |phiPrimeST s t|)
    (hz : max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t) < ‖z‖) :
    ¬ Summable (deformedExpTerm (s : ℂ) (t : ℂ) z u) := by
  have hφ_pos : 0 < phiST |s| t := phiST_abs_pos hs
  have hφ_eq : phiST |s| t = max |phiST s t| |phiPrimeST s t| := phiST_abs_eq_max s t
  have hlim_pos : 0 < phiST |s| t / Real.sqrt (s ^ 2 + 4 * t) :=
    div_pos hφ_pos (Real.sqrt_pos.mpr hΔ)
  have hz_pos : 0 < ‖z‖ := lt_trans (by rw [← hφ_eq]; exact hlim_pos) hz
  have hratio : Tendsto (fun n : ℕ ↦
      ‖deformedExpTerm (s : ℂ) (t : ℂ) z u (n + 1)‖ /
        ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖)
      atTop (𝓝 (‖z‖ / (phiST |s| t / Real.sqrt (s ^ 2 + 4 * t)))) := by
    have heq : (fun n : ℕ ↦
        ‖deformedExpTerm (s : ℂ) (t : ℂ) z u (n + 1)‖ /
          ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖) =
        fun n : ℕ ↦ ‖z‖ / (genFib |s| t (n + 1) / phiST |s| t ^ n) := by
      ext n
      rw [norm_deformedExpTerm_of_disc_nonneg hΔ.le, norm_deformedExpTerm_of_disc_nonneg hΔ.le, hu,
        ← hφ_eq, deformedExp_realTerm_ratio hs hΔ hz_pos hφ_pos n, div_self hφ_pos.ne', one_pow,
        one_mul]
    rw [heq]
    exact tendsto_const_nhds.div (tendsto_genFib_abs_div_phiST_pow hs ht hΔ) hlim_pos.ne'
  exact not_summable_of_ratio_test_tendsto_gt_one
    ((one_lt_div hlim_pos).mpr (hφ_eq.symm ▸ hz)) hratio

/-- **Unconditional convergence at `z = 0`.** -/
theorem summable_deformedExpTerm_zero (s t u : ℂ) :
    Summable (deformedExpTerm s t 0 u) :=
  summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    have hn0 : n ≠ 0 := by simpa using hn
    simp [deformedExpTerm_def, zero_pow hn0]

/-- **Sharp radius-zero dichotomy when `max |φ_{s,t}| |φ'_{s,t}| < ‖u‖`:** the series converges if
and only if `z = 0`. -/
theorem summable_deformedExpTerm_iff_eq_zero_of_gt_max {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u z : ℂ} (hu : max |phiST s t| |phiPrimeST s t| < ‖u‖) :
    Summable (deformedExpTerm (s : ℂ) (t : ℂ) z u) ↔ z = 0 := by
  constructor
  · intro hsum
    by_contra! hz0
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hφ_pos : 0 < phiST |s| t := phiST_abs_pos hs
    have hφ_eq : phiST |s| t = max |phiST s t| |phiPrimeST s t| := phiST_abs_eq_max s t
    have hq_gt : 1 < ‖u‖ / phiST |s| t := (one_lt_div hφ_pos).mpr (hφ_eq.symm ▸ hu)
    have hlim_pos : 0 < phiST |s| t / Real.sqrt (s ^ 2 + 4 * t) :=
      div_pos hφ_pos (Real.sqrt_pos.mpr hΔ)
    have hu_pos : 0 < ‖u‖ := lt_trans hφ_pos (hφ_eq.symm ▸ hu)
    have hratio_lim : Tendsto (fun n : ℕ ↦
        ‖deformedExpTerm (s : ℂ) (t : ℂ) z u (n + 1)‖ /
          ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖) atTop atTop := by
      have heq : (fun n : ℕ ↦
          ‖deformedExpTerm (s : ℂ) (t : ℂ) z u (n + 1)‖ /
            ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖) =
          fun n : ℕ ↦
            (‖u‖ / phiST |s| t) ^ n * (‖z‖ / (genFib |s| t (n + 1) / phiST |s| t ^ n)) := by
        ext n
        rw [norm_deformedExpTerm_of_disc_nonneg hΔ.le, norm_deformedExpTerm_of_disc_nonneg hΔ.le]
        exact deformedExp_realTerm_ratio hs hΔ hz_pos hu_pos n
      rw [heq]
      have h1 : Tendsto (fun n : ℕ ↦ (‖u‖ / phiST |s| t) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hq_gt
      have h2 : Tendsto (fun n : ℕ ↦ ‖z‖ / (genFib |s| t (n + 1) / phiST |s| t ^ n))
          atTop (𝓝 (‖z‖ / (phiST |s| t / Real.sqrt (s ^ 2 + 4 * t)))) :=
        tendsto_const_nhds.div (tendsto_genFib_abs_div_phiST_pow hs ht hΔ) hlim_pos.ne'
      set L : ℝ := ‖z‖ / (phiST |s| t / Real.sqrt (s ^ 2 + 4 * t))
      have hL : 0 < L := div_pos hz_pos hlim_pos
      have hc : 0 < L / 2 := half_pos hL
      have h2_ev : ∀ᶠ n in atTop,
          L / 2 ≤ ‖z‖ / (genFib |s| t (n + 1) / phiST |s| t ^ n) :=
        h2.eventually (Ici_mem_nhds (by dsimp only [L]; exact half_lt_self hL))
      exact tendsto_atTop_mono' atTop
        (h2_ev.mono fun n hn ↦ mul_le_mul_of_nonneg_left hn (by positivity))
        (h1.atTop_mul_const hc)
    have hterm_ne : ∀ n : ℕ, ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖ ≠ 0 := fun n ↦ by
      rw [norm_deformedExpTerm_of_disc_nonneg hΔ.le]
      have hΔ' : 0 ≤ |s| ^ 2 + 4 * t := by rw [sq_abs]; exact hΔ.le
      have hf_pos : 0 < genFibFactorial |s| t n :=
        genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' n
      exact (mul_pos (pow_pos hu_pos _) (div_pos (pow_pos hz_pos _) hf_pos)).ne'
    have hev : ∀ᶠ n in atTop,
        2 * ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖ ≤
          ‖deformedExpTerm (s : ℂ) (t : ℂ) z u (n + 1)‖ := by
      filter_upwards [hratio_lim.eventually_ge_atTop 2] with n hn
      exact (le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) (hterm_ne n).symm)).mp hn
    exact not_summable_of_ratio_norm_eventually_ge (r := 2) (by norm_num)
      (Frequently.of_forall hterm_ne) hev hsum
  · rintro rfl; exact summable_deformedExpTerm_zero (s : ℂ) (t : ℂ) u

/-- **Regime equivalence for radius-zero convergence:** for `s ≠ 0`, `t ≠ 0`, and
`0 < s ^ 2 + 4 * t`, `max |φ_{s,t}| |φ'_{s,t}| < ‖u‖` holds iff either
`0 < |qRatio s t| < 1 ∧ |φ_{s,t}| < ‖u‖` or `1 < |qRatio s t| ∧ |φ'_{s,t}| < ‖u‖`. -/
theorem gt_max_iff_qRatio_gt {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hΔ : 0 < s ^ 2 + 4 * t)
    (u : ℂ) :
    max |phiST s t| |phiPrimeST s t| < ‖u‖ ↔
      ((0 < |qRatio s t| ∧ |qRatio s t| < 1 ∧ |phiST s t| < ‖u‖) ∨
        (1 < |qRatio s t| ∧ |phiPrimeST s t| < ‖u‖)) := by
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hq : 1 < |qRatio s t| := (one_lt_abs_qRatio_iff hs ht).mpr ⟨hs_neg, hΔ⟩
    have hmax := (abs_phiPrimeST_eq_max_of_one_lt_abs_qRatio hs ht hq).1
    constructor
    · intro hlt; exact Or.inr ⟨hq, hmax.symm ▸ hlt⟩
    · rintro (⟨hq0, hq1, _⟩ | ⟨_, hlt⟩)
      · linarith
      · exact hmax ▸ hlt
  · exact absurd rfl hs
  · have hq := (abs_qRatio_pos_and_lt_one_iff hs ht).mpr ⟨hs_pos, hΔ⟩
    have hmax := (abs_phiST_eq_max_of_abs_qRatio_lt_one hs ht hq.1 hq.2).1
    constructor
    · intro hlt; exact Or.inl ⟨hq.1, hq.2, hmax.symm ▸ hlt⟩
    · rintro (⟨_, _, hlt⟩ | ⟨hq1, _⟩)
      · exact hmax ▸ hlt
      · linarith

/-- **Counterexample to the unguarded disjunction `|φ_{s,t}| < u ∨ |φ'_{s,t}| < u`:** at
`(s, t) = (1, 1)` and `u = 1`, `|φ'_{1,1}| = (√5 - 1) / 2 < 1`, yet `z ↦ exp_{1,1}(z, 1)` is
entire and converges at `z = 1` rather than only at `z = 0`. -/
theorem counterexample_theo_exp_conv_part3_or :
    (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (|phiST 1 1| < 1 ∨ |phiPrimeST 1 1| < 1) ∧
      Differentiable ℂ (fun z : ℂ ↦ deformedExp 1 1 z 1) ∧
      Summable (deformedExpTerm 1 1 1 1) := by
  have h5_gt : (2 : ℝ) < Real.sqrt (1 ^ 2 + 4 * 1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_lt : Real.sqrt (1 ^ 2 + 4 * 1) < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ' : |phiPrimeST 1 1| < 1 := by
    rw [phiPrimeST_def, abs_lt]; norm_num at h5_gt h5_lt ⊢; constructor <;> linarith
  have hφ : 1 < phiST 1 1 := by rw [phiST_def]; norm_num at h5_gt ⊢; linarith
  have hmax : max |phiST 1 1| |phiPrimeST 1 1| = phiST 1 1 := by
    rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ deformedExp (1 : ℝ) (1 : ℝ) z (1 : ℂ)) := by
    refine differentiable_deformedExp_of_lt_max (by norm_num) (by norm_num) (by norm_num) ?_
    rw [norm_one, hmax]; exact hφ
  have hsum : Summable (deformedExpTerm (1 : ℝ) (1 : ℝ) 1 (1 : ℂ)) := by
    refine summable_deformedExpTerm_of_lt_max (by norm_num) (by norm_num) (by norm_num) 1 ?_
    rw [norm_one, hmax]; exact hφ
  refine ⟨by norm_num, by norm_num, Or.inr hφ', ?_, ?_⟩
  · simpa using hdiff
  · simpa using hsum

end ConvergenceRegimes

end Papers.arxiv_2406_15930
