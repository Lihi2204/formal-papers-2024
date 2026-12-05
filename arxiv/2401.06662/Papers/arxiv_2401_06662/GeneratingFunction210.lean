module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v2), https://arxiv.org/abs/2401.06662v2,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.GeneratingTree210
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kernel Roots and Generating Function for `𝐈(120, 201, 210)`

Solves the kernel equation `K(v) A(v) = rhsKernelPolyV` from `GeneratingTree210` via its formal
power-series roots `v_1, v_2, v_3, v_4`, proving the sharp repaired generating-function formulas for
`A(0)` and `C(0)` alongside the initial enumeration values and formal disproofs of the printed
`v_1, v_2` / sign discrepancies.

## Main declarations

- **Kernel roots**: `kernelPoly`, `quarticRootSeq`, `quarticRoot`, `scaledRootW`, `rootV3`,
  `rootV4`, `kernelPoly_rootV3`, `kernelPoly_rootV4`, `shiftedRootZ`, `rootV1`, `rootV2`,
  `kernelPoly_rootV1`, `kernelPoly_rootV2`.
- **Sharp repaired generating function (`A(0)` and `C(0)`) & initial terms**:
  `gfA210_one_vanishing_roots_eq`, `gfA210_one_denom_factor`, `gfA210_one_laurent_eq`,
  `gfA210_one_unique_of_vanishing_roots_eq`, `gfB210_one_one_vanishing_roots_eq`,
  `gfB210_one_one_laurent_eq`, `coeff_gfA210_one_initial`,
  `card_invSeqsAvoiding_pat210_initial`, `card_canonicalInvSeqsAvoiding_pat210_initial`.
- **Disproofs of printed `v_1, v_2` and sign formulas**:
  `gfA210_one_nonvanishing_roots_ne`, `gfA210_one_nonvanishing_laurent_pole`,
  `gfB210_one_one_nonvanishing_roots_ne`, `gfB210_one_one_vanishing_roots_add_ne`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v2):
- Section 4.1, lines 813–838 (, Theorem 4.3): `kernelPoly`, `rootV1`, `rootV2`,
  `rootV3`, `rootV4`, `gfA210_one_vanishing_roots_eq`, `gfA210_one_denom_factor`,
  `gfA210_one_laurent_eq`, `gfA210_one_unique_of_vanishing_roots_eq`,
  `gfB210_one_one_vanishing_roots_eq`, `gfB210_one_one_laurent_eq`, `coeff_gfA210_one_initial`,
  `card_invSeqsAvoiding_pat210_initial`, `card_canonicalInvSeqsAvoiding_pat210_initial`,
  `gfA210_one_nonvanishing_roots_ne`, `gfA210_one_nonvanishing_laurent_pole`,
  `gfB210_one_one_nonvanishing_roots_ne`, `gfB210_one_one_vanishing_roots_add_ne`.

## Formalization Notes

In Section 4.1 (`InvSeqFinal.tex`, lines 820–831, Theorem 4.3 ), the derivation
correctly substitutes the two vanishing kernel roots `v_3 = 2x + 2x^2 + ⋯` and
`v_4 = x - x^3 - ⋯` into `(eqA8)`, since substituting `v_1` or `v_2` (`v(0) = 1`) does not
converge in `ℚ⟦x⟧`. However, the displayed closed forms for `A(0)` and `C(0)` (lines 822–825 and
831) are printed with `v_1, v_2` in place of `v_3, v_4`, giving a rational expression with a simple
pole `x⁻¹` at `x = 0` (`gfA210_one_nonvanishing_roots_ne`,
`gfA210_one_nonvanishing_laurent_pole`), and the displayed formula for `C(0)` additionally flips
the sign before its split `x^2` fraction (`+` instead of `-`,
`gfB210_one_one_vanishing_roots_add_ne`). Replacing `v_1, v_2` by `v_3, v_4`
(`gfA210_one_vanishing_roots_eq`, `gfA210_one_laurent_eq`,
`gfA210_one_unique_of_vanishing_roots_eq`) and restoring `-` on the `x^2` block of `C(0)`
(`gfB210_one_one_vanishing_roots_eq`, `gfB210_one_one_laurent_eq`) yields the exact power series
matching all 24 printed coefficients `1, 2, …, 44808588430903068` on lines 832–836. See
`Papers/arxiv_2401_06662/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

/-! ### 1. Quartic power-series root solver and vanishing roots `v₃, v₄` -/

private lemma coeff_mul_range {R : Type*} [Semiring R] (n : ℕ) (f g : PowerSeries R) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]; rfl

private lemma coeff_one_mul_ps {R : Type*} [Semiring R] (f g : PowerSeries R) :
    PowerSeries.coeff 1 (f * g) = PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private lemma coeff_two_mul_ps {R : Type*} [Semiring R] (f g : PowerSeries R) :
    PowerSeries.coeff 2 (f * g) = PowerSeries.constantCoeff f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 2 f * PowerSeries.constantCoeff g := by
  rw [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- The kernel polynomial `K(v) = 2x^2 - 3x(x+1)v + (5x+1)v^2 - 2(x+1)v^3 + v^4` over `R⟦x⟧`. -/
noncomputable def kernelPoly (R : Type*) [CommRing R] (v : PowerSeries R) : PowerSeries R :=
  2 * PowerSeries.X ^ 2 - 3 * PowerSeries.X * (PowerSeries.X + 1) * v +
    (5 * PowerSeries.X + 1) * v ^ 2 - 2 * (PowerSeries.X + 1) * v ^ 3 + v ^ 4

theorem kernelPoly_def (R : Type*) [CommRing R] (v : PowerSeries R) :
    kernelPoly R v = 2 * PowerSeries.X ^ 2 - 3 * PowerSeries.X * (PowerSeries.X + 1) * v +
      (5 * PowerSeries.X + 1) * v ^ 2 - 2 * (PowerSeries.X + 1) * v ^ 3 + v ^ 4 := rfl

/-- Recursive coefficient sequence solving `a₀ + a₁ T + a₂ T² + a₃ T³ + a₄ T⁴ = 0` in `R⟦x⟧`. -/
noncomputable def quarticRootSeq {R : Type*} [Field R]
    (a0 a1 a2 a3 a4 : PowerSeries R) (r0 : R) : ℕ → R
  | 0 => r0
  | n + 1 =>
    let W : PowerSeries R :=
      ∑ i : Fin (n + 1), PowerSeries.C (quarticRootSeq a0 a1 a2 a3 a4 r0 i.1) *
        PowerSeries.X ^ i.1
    let d := PowerSeries.constantCoeff a1 + 2 * PowerSeries.constantCoeff a2 * r0
    (-d⁻¹) * PowerSeries.coeff (n + 1) (a0 + a1 * W + a2 * W ^ 2 + a3 * W ^ 3 + a4 * W ^ 4)

/-- Power series root `T : R⟦x⟧` constructed from `quarticRootSeq`. -/
noncomputable def quarticRoot {R : Type*} [Field R]
    (a0 a1 a2 a3 a4 : PowerSeries R) (r0 : R) : PowerSeries R :=
  PowerSeries.mk (quarticRootSeq a0 a1 a2 a3 a4 r0)

private lemma quarticRootSeq_zero {R : Type*} [Field R] (a0 a1 a2 a3 a4 : PowerSeries R)
    (r0 : R) : quarticRootSeq a0 a1 a2 a3 a4 r0 0 = r0 := by rw [quarticRootSeq]

private lemma constantCoeff_quarticRoot {R : Type*} [Field R] (a0 a1 a2 a3 a4 : PowerSeries R)
    (r0 : R) : PowerSeries.constantCoeff (quarticRoot a0 a1 a2 a3 a4 r0) = r0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, quarticRoot, PowerSeries.coeff_mk,
    quarticRootSeq_zero]

private lemma coeff_quarticRoot_eval {R : Type*} [Field R]
    (a0 a1 a2 a3 a4 : PowerSeries R) (r0 : R)
    (ha3 : PowerSeries.constantCoeff a3 = 0) (ha4 : PowerSeries.constantCoeff a4 = 0)
    (h0 : PowerSeries.constantCoeff a0 + PowerSeries.constantCoeff a1 * r0 +
      PowerSeries.constantCoeff a2 * r0 ^ 2 = 0)
    (hd : PowerSeries.constantCoeff a1 + 2 * PowerSeries.constantCoeff a2 * r0 ≠ 0) :
    let T := quarticRoot a0 a1 a2 a3 a4 r0
    a0 + a1 * T + a2 * T ^ 2 + a3 * T ^ 3 + a4 * T ^ 4 = 0 := by
  intro T; apply PowerSeries.ext; intro n; cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, map_pow,
      ha3, ha4, zero_mul, add_zero, T, constantCoeff_quarticRoot]; exact h0
  | succ n =>
    let W : PowerSeries R := ∑ i : Fin (n + 1),
      PowerSeries.C (quarticRootSeq a0 a1 a2 a3 a4 r0 i.1) * PowerSeries.X ^ i.1
    let Δ : PowerSeries R := T - W
    have hW_le (k : ℕ) (hk : k ≤ n) :
        PowerSeries.coeff k W = quarticRootSeq a0 a1 a2 a3 a4 r0 k := by
      simp only [W, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one,
        mul_zero]
      exact (Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hi)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp)
    have hΔ_lt (k : ℕ) (hk : k ≤ n) : PowerSeries.coeff k Δ = 0 := by
      rw [map_sub, hW_le k hk]; simp [T, quarticRoot]
    have hΔ_succ : PowerSeries.coeff (n + 1) Δ = quarticRootSeq a0 a1 a2 a3 a4 r0 (n + 1) := by
      have hW_succ : PowerSeries.coeff (n + 1) W = 0 := by
        simp only [W, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one,
          mul_zero]; exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      rw [map_sub, hW_succ, sub_zero]; simp [T, quarticRoot]
    have hmul_Δ (f : PowerSeries R) : PowerSeries.coeff (n + 1) (f * Δ) =
        PowerSeries.constantCoeff f * quarticRootSeq a0 a1 a2 a3 a4 r0 (n + 1) := by
      rw [coeff_mul_range, Finset.sum_eq_single 0]
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hΔ_succ]
      · intro i hi _; rw [Finset.mem_range] at hi; rw [hΔ_lt (n + 1 - i) (by omega), mul_zero]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hm
    have h_const_W : PowerSeries.constantCoeff W = r0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hW_le 0 (Nat.zero_le n), quarticRootSeq_zero]
    have hcoeff_sq : PowerSeries.coeff (n + 1) (a2 * Δ ^ 2) = 0 := by
      rw [coeff_mul_range]; refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      rw [sq, coeff_mul_range, Finset.sum_eq_zero fun u hu ↦ by
        rw [Finset.mem_range] at hu; by_cases hu' : u ≤ n <;>
          [rw [hΔ_lt u hu', zero_mul]; rw [hΔ_lt (n + 1 - i - u) (by omega), mul_zero]], mul_zero]
    have hexpand : a0 + a1 * T + a2 * T ^ 2 + a3 * T ^ 3 + a4 * T ^ 4 =
        (a0 + a1 * W + a2 * W ^ 2 + a3 * W ^ 3 + a4 * W ^ 4) +
          (a1 + 2 * a2 * W) * Δ + a2 * Δ ^ 2 +
          (a3 * (3 * W ^ 2 + 3 * W * Δ + Δ ^ 2) +
            a4 * (4 * W ^ 3 + 6 * W ^ 2 * Δ + 4 * W * Δ ^ 2 + Δ ^ 3)) * Δ := by
      rw [show T = W + Δ by simp [Δ]]; ring
    have hrec : quarticRootSeq a0 a1 a2 a3 a4 r0 (n + 1) =
        (-(PowerSeries.constantCoeff a1 + 2 * PowerSeries.constantCoeff a2 * r0)⁻¹) *
          PowerSeries.coeff (n + 1) (a0 + a1 * W + a2 * W ^ 2 + a3 * W ^ 3 + a4 * W ^ 4) := by
      rw [quarticRootSeq]
    rw [hexpand]; simp only [map_add, map_zero]
    rw [hmul_Δ (a1 + 2 * a2 * W), hcoeff_sq, hmul_Δ _, hrec]
    simp only [map_mul, map_add, map_ofNat, ha3, ha4, zero_mul, h_const_W, add_zero]
    field_simp; ring

private lemma coeff_one_quarticRoot {R : Type*} [Field R] (a0 a1 a2 a3 a4 : PowerSeries R)
    (r0 : R) :
    PowerSeries.coeff 1 (quarticRoot a0 a1 a2 a3 a4 r0) =
      -(PowerSeries.constantCoeff a1 + 2 * PowerSeries.constantCoeff a2 * r0)⁻¹ *
        PowerSeries.coeff 1 (a0 + a1 * PowerSeries.C r0 + a2 * PowerSeries.C r0 ^ 2 +
          a3 * PowerSeries.C r0 ^ 3 + a4 * PowerSeries.C r0 ^ 4) := by
  rw [quarticRoot, PowerSeries.coeff_mk, quarticRootSeq, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, mul_one, quarticRootSeq_zero, neg_mul]

/-- Rescaled root `w(x) = v(x)/x : ℚ⟦x⟧` solving `K(x w(x)) = 0`. -/
noncomputable def scaledRootW (w0 : ℚ) : PowerSeries ℚ :=
  quarticRoot (2 : PowerSeries ℚ) (-3 * (PowerSeries.X + 1)) (5 * PowerSeries.X + 1)
    (-2 * PowerSeries.X * (PowerSeries.X + 1)) (PowerSeries.X ^ 2) w0

private lemma kernelPoly_mul_scaledRootW {w0 : ℚ} (hw0 : w0 ^ 2 - 3 * w0 + 2 = 0)
    (hd : -3 + 2 * w0 ≠ 0) : kernelPoly ℚ (PowerSeries.X * scaledRootW w0) = 0 := by
  have hev := coeff_quarticRoot_eval (2 : PowerSeries ℚ) (-3 * (PowerSeries.X + 1))
    (5 * PowerSeries.X + 1) (-2 * PowerSeries.X * (PowerSeries.X + 1)) (PowerSeries.X ^ 2) w0
    (by simp) (by simp)
    (by simp only [map_neg, map_mul, map_ofNat, map_add, PowerSeries.constantCoeff_X, zero_add,
          map_one]; linear_combination hw0)
    (by simp only [map_neg, map_mul, map_ofNat, map_add, PowerSeries.constantCoeff_X, zero_add,
          map_one]; convert hd using 1; ring)
  change (2 : PowerSeries ℚ) + (-3 * (PowerSeries.X + 1)) * scaledRootW w0 +
      (5 * PowerSeries.X + 1) * (scaledRootW w0) ^ 2 +
      (-2 * PowerSeries.X * (PowerSeries.X + 1)) * (scaledRootW w0) ^ 3 +
      PowerSeries.X ^ 2 * (scaledRootW w0) ^ 4 = 0 at hev
  rw [kernelPoly_def]
  calc 2 * PowerSeries.X ^ 2 - 3 * PowerSeries.X * (PowerSeries.X + 1) *
        (PowerSeries.X * scaledRootW w0) + (5 * PowerSeries.X + 1) *
        (PowerSeries.X * scaledRootW w0) ^ 2 - 2 * (PowerSeries.X + 1) *
        (PowerSeries.X * scaledRootW w0) ^ 3 + (PowerSeries.X * scaledRootW w0) ^ 4
      = PowerSeries.X ^ 2 * ((2 : PowerSeries ℚ) + (-3 * (PowerSeries.X + 1)) * scaledRootW w0 +
          (5 * PowerSeries.X + 1) * (scaledRootW w0) ^ 2 +
          (-2 * PowerSeries.X * (PowerSeries.X + 1)) * (scaledRootW w0) ^ 3 +
          PowerSeries.X ^ 2 * (scaledRootW w0) ^ 4) := by ring
    _ = 0 := by rw [hev, mul_zero]

/-- Vanishing kernel root `v_3 = 2x + 2x^2 + 10x^3 + ⋯ : PowerSeries ℚ`. -/
noncomputable def rootV3 : PowerSeries ℚ := PowerSeries.X * scaledRootW 2

/-- Vanishing kernel root `v_4 = x - x^3 - x^4 + ⋯ : PowerSeries ℚ`. -/
noncomputable def rootV4 : PowerSeries ℚ := PowerSeries.X * scaledRootW 1

@[simp, grind =] theorem rootV3_constantCoeff : PowerSeries.constantCoeff rootV3 = 0 := by
  simp [rootV3]

@[simp, grind =] theorem rootV4_constantCoeff : PowerSeries.constantCoeff rootV4 = 0 := by
  simp [rootV4]

/-- `rootV3` satisfies the kernel equation `K(v_3) = 0`. -/
theorem kernelPoly_rootV3 : kernelPoly ℚ rootV3 = 0 :=
  kernelPoly_mul_scaledRootW (by norm_num) (by norm_num)

/-- `rootV4` satisfies the kernel equation `K(v_4) = 0`. -/
theorem kernelPoly_rootV4 : kernelPoly ℚ rootV4 = 0 :=
  kernelPoly_mul_scaledRootW (by norm_num) (by norm_num)

theorem rootV3_coeff_one : PowerSeries.coeff 1 rootV3 = 2 := by
  rw [rootV3, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    scaledRootW, constantCoeff_quarticRoot]

theorem rootV4_coeff_one : PowerSeries.coeff 1 rootV4 = 1 := by
  rw [rootV4, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    scaledRootW, constantCoeff_quarticRoot]

theorem rootV3_coeff_two : PowerSeries.coeff 2 rootV3 = 2 := by
  rw [rootV3, PowerSeries.coeff_succ_X_mul, scaledRootW, coeff_one_quarticRoot]
  rw [show (2 : PowerSeries ℚ) + -3 * (PowerSeries.X + 1) * PowerSeries.C 2 +
      (5 * PowerSeries.X + 1) * PowerSeries.C 2 ^ 2 + -2 * PowerSeries.X * (PowerSeries.X + 1) *
      PowerSeries.C 2 ^ 3 + PowerSeries.X ^ 2 * PowerSeries.C 2 ^ 4 = PowerSeries.C (-2) *
      PowerSeries.X by simp only [map_neg, map_ofNat]; ring]
  rw [mul_comm (PowerSeries.C (-2)), PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
  simp [map_ofNat]; norm_num

theorem rootV4_coeff_two : PowerSeries.coeff 2 rootV4 = 0 := by
  rw [rootV4, PowerSeries.coeff_succ_X_mul, scaledRootW, coeff_one_quarticRoot]
  rw [show (2 : PowerSeries ℚ) + -3 * (PowerSeries.X + 1) * PowerSeries.C 1 +
      (5 * PowerSeries.X + 1) * PowerSeries.C 1 ^ 2 + -2 * PowerSeries.X * (PowerSeries.X + 1) *
      PowerSeries.C 1 ^ 3 + PowerSeries.X ^ 2 * PowerSeries.C 1 ^ 4 = -PowerSeries.X ^ 2 by
    simp only [map_one]; ring]; simp

theorem rootV3_sub_rootV4_ne_zero : rootV3 - rootV4 ≠ 0 := by
  intro h; have h1 := congrArg (PowerSeries.coeff 1) h
  rw [map_sub, rootV3_coeff_one, rootV4_coeff_one, map_zero] at h1; norm_num at h1

/-! ### 2. Kernel substitution, sharp repaired generating function, and initial terms -/

private lemma coeff_lt_pow_of_constantCoeff_zero {R : Type*} [CommRing R] {v : PowerSeries R}
    (hv0 : PowerSeries.constantCoeff v = 0) :
    ∀ {m k : ℕ}, k < m → PowerSeries.coeff k (v ^ m) = 0 := by
  intro m; induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk; rw [pow_succ, coeff_mul_range]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; by_cases hki : k - i = 0
    · simp [hki, PowerSeries.coeff_zero_eq_constantCoeff, hv0]
    · rw [ih (by omega), zero_mul]

private noncomputable def evalVAt (v : PowerSeries ℚ)
    (f : PowerSeries (PowerSeries ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m f * v ^ m).coeff n

private lemma coeff_evalVAt {v : PowerSeries ℚ} (hv0 : PowerSeries.constantCoeff v = 0)
    (f : PowerSeries (PowerSeries ℚ)) {n N : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (evalVAt v f) =
      PowerSeries.coeff n (∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m f * v ^ m) := by
  rw [evalVAt, PowerSeries.coeff_mk, map_sum, map_sum,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))]
  intro m _ hm; rw [Finset.mem_range, not_lt] at hm
  rw [coeff_mul_range]; refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [coeff_lt_pow_of_constantCoeff_zero hv0 (by omega), mul_zero]

private lemma evalVAt_mul {v : PowerSeries ℚ} (hv0 : PowerSeries.constantCoeff v = 0)
    (f g : PowerSeries (PowerSeries ℚ)) : evalVAt v (f * g) = evalVAt v f * evalVAt v g := by
  apply PowerSeries.ext; intro n
  have hzero (c : PowerSeries ℚ) (d : ℕ) (hd : n < d) : PowerSeries.coeff n (c * v ^ d) = 0 := by
    rw [coeff_mul_range]; exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [coeff_lt_pow_of_constantCoeff_zero hv0 (by omega), mul_zero]
  let S₁ := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.2 ≤ p.1)
  let S₂ := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun q ↦ q.1 + q.2 ≤ n)
  have hlhs : PowerSeries.coeff n (evalVAt v (f * g)) = ∑ p ∈ S₁, PowerSeries.coeff n
      (PowerSeries.coeff p.2 f * PowerSeries.coeff (p.1 - p.2) g * v ^ p.1) := by
    rw [coeff_evalVAt hv0 _ le_rfl, map_sum]
    have hsplit (m : ℕ) (hm : m ∈ Finset.range (n + 1)) :
        PowerSeries.coeff n (PowerSeries.coeff m (f * g) * v ^ m) =
          ∑ a ∈ (Finset.range (n + 1)).filter (· ≤ m), PowerSeries.coeff n
            (PowerSeries.coeff a f * PowerSeries.coeff (m - a) g * v ^ m) := by
      rw [Finset.mem_range] at hm; rw [coeff_mul_range m f g, Finset.sum_mul, map_sum,
        show Finset.range (m + 1) = (Finset.range (n + 1)).filter (· ≤ m) by
          ext a; simp only [Finset.mem_range, Finset.mem_filter]; omega]
    rw [Finset.sum_congr rfl hsplit]; simp_rw [Finset.sum_filter, ← Finset.sum_product']
    exact (Finset.sum_filter _ _).symm
  have hrhs : PowerSeries.coeff n (evalVAt v f * evalVAt v g) = ∑ q ∈ S₂, PowerSeries.coeff n
      (PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g * v ^ (q.1 + q.2)) := by
    have hprod : PowerSeries.coeff n (evalVAt v f * evalVAt v g) = PowerSeries.coeff n
        ((∑ a ∈ Finset.range (n + 1), PowerSeries.coeff a f * v ^ a) *
          (∑ b ∈ Finset.range (n + 1), PowerSeries.coeff b g * v ^ b)) := by
      rw [coeff_mul_range, coeff_mul_range]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [coeff_evalVAt hv0 f (N := n) (by omega), coeff_evalVAt hv0 g (N := n) (by omega)]
    rw [hprod, Finset.sum_mul, map_sum]; simp_rw [Finset.mul_sum, map_sum,
      show ∀ a b : ℕ, PowerSeries.coeff a f * v ^ a * (PowerSeries.coeff b g * v ^ b) =
        PowerSeries.coeff a f * PowerSeries.coeff b g * v ^ (a + b) by intros; ring]
    rw [← Finset.sum_product', ← Finset.sum_filter_of_ne (p := fun q : ℕ × ℕ ↦ q.1 + q.2 ≤ n)]
    intro q _ hnot; by_contra hlt; exact hnot (hzero _ (q.1 + q.2) (by omega))
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun p ↦ (p.2, p.1 - p.2)) (fun q ↦ (q.1 + q.2, q.1))
    (fun p hp ↦ by
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩)
    (fun q hq ↦ by
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩)
    (fun p hp ↦ by simp only [S₁, Finset.mem_filter] at hp; exact Prod.ext (by omega) rfl)
    (fun _ _ ↦ Prod.ext rfl (by omega))
    (fun p hp ↦ by
      simp only [S₁, Finset.mem_filter] at hp; rw [show p.2 + (p.1 - p.2) = p.1 by omega])

private lemma evalVAt_C {v : PowerSeries ℚ} (hv0 : PowerSeries.constantCoeff v = 0)
    (c : PowerSeries ℚ) : evalVAt v (PowerSeries.C c) = c := PowerSeries.ext fun n ↦ by
  rw [coeff_evalVAt hv0 _ le_rfl, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; rw [PowerSeries.coeff_C_of_ne_zero hm, zero_mul]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hm

private noncomputable def evalVAtHom {v : PowerSeries ℚ} (hv0 : PowerSeries.constantCoeff v = 0) :
    PowerSeries (PowerSeries ℚ) →+* PowerSeries ℚ where
  toFun := evalVAt v
  map_one' := by
    rw [← map_one (PowerSeries.C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ)),
      evalVAt_C hv0]
  map_mul' := evalVAt_mul hv0
  map_zero' := PowerSeries.ext fun n ↦ by simp [coeff_evalVAt hv0 _ le_rfl]
  map_add' _ _ := PowerSeries.ext fun _ ↦ by
    simp only [map_add, coeff_evalVAt hv0 _ le_rfl, Finset.sum_add_distrib, add_mul]

private lemma evalVAtHom_C {v : PowerSeries ℚ} (hv0 : PowerSeries.constantCoeff v = 0)
    (c : PowerSeries ℚ) : evalVAtHom hv0 (PowerSeries.C c) = c := evalVAt_C hv0 c

private lemma evalVAtHom_X {v : PowerSeries ℚ} (hv0 : PowerSeries.constantCoeff v = 0) :
    evalVAtHom hv0 PowerSeries.X = v := PowerSeries.ext fun n ↦ by
  change PowerSeries.coeff n (evalVAt v PowerSeries.X) = PowerSeries.coeff n v
  rw [coeff_evalVAt hv0 _ (by omega : n ≤ n + 1), Finset.sum_eq_single 1]
  · simp
  · intro m _ hm; simp [PowerSeries.coeff_X, hm]
  · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm

private lemma subst_eqA8 {v : PowerSeries ℚ} (hv0 : PowerSeries.constantCoeff v = 0)
    (hv : kernelPoly ℚ v = 0) :
    (2 * PowerSeries.X - (3 * PowerSeries.X + 1) * v + 2 * (PowerSeries.X + 1) * v ^ 2 -
        v ^ 3) * gfA210 1 - 2 * PowerSeries.X * v * gfB210 1 1 =
      v * (v - 2 * PowerSeries.X) * (v - 1) := by
  have hev := congrArg (evalVAtHom hv0) eq_a8
  rw [kernelPolyV_def, rhsKernelPolyV_def] at hev
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
    evalVAtHom_C hv0, evalVAtHom_X hv0] at hev
  rw [show 2 * PowerSeries.X ^ 2 - 3 * PowerSeries.X * (PowerSeries.X + 1) * v +
      (5 * PowerSeries.X + 1) * v ^ 2 - 2 * (PowerSeries.X + 1) * v ^ 3 + v ^ 4 = 0 from hv,
    zero_mul] at hev
  have hXeq : PowerSeries.X * ((2 * PowerSeries.X - (3 * PowerSeries.X + 1) * v +
      2 * (PowerSeries.X + 1) * v ^ 2 - v ^ 3) * gfA210 1 -
      2 * PowerSeries.X * v * gfB210 1 1 - v * (v - 2 * PowerSeries.X) * (v - 1)) = 0 := by
    linear_combination -hev
  exact sub_eq_zero.mp ((mul_eq_zero.mp hXeq).resolve_left PowerSeries.X_ne_zero)

/-- Generating function equation for `A(0) = gfA210 1` in terms of the two vanishing kernel roots
`v_3 = rootV3` and `v_4 = rootV4`:
`(v_3 v_4 (v_3 + v_4) - 2(1 + x) v_3 v_4 + 2x) A(0) = -(v_3 + v_4 - 2x - 1) v_3 v_4`. -/
theorem gfA210_one_vanishing_roots_eq :
    (rootV3 * rootV4 * (rootV3 + rootV4) - 2 * (1 + PowerSeries.X) * rootV3 * rootV4 +
        2 * PowerSeries.X) * gfA210 1 =
      -(rootV3 + rootV4 - 2 * PowerSeries.X - 1) * rootV3 * rootV4 := by
  have he3 := subst_eqA8 rootV3_constantCoeff kernelPoly_rootV3
  have he4 := subst_eqA8 rootV4_constantCoeff kernelPoly_rootV4
  have hfac : (rootV3 - rootV4) * ((rootV3 * rootV4 * (rootV3 + rootV4) -
      2 * (1 + PowerSeries.X) * rootV3 * rootV4 + 2 * PowerSeries.X) * gfA210 1 +
      (rootV3 + rootV4 - 2 * PowerSeries.X - 1) * rootV3 * rootV4) = 0 := by
    linear_combination -rootV4 * he3 + rootV3 * he4
  linear_combination (mul_eq_zero.mp hfac).resolve_left rootV3_sub_rootV4_ne_zero

/-- The denominator factor `v_3 v_4 (v_3 + v_4) - 2(1 + x) v_3 v_4 + 2x` has order `1` and
leading coefficient `2 ≠ 0`, uniquely determining `gfA210 1` in `PowerSeries ℚ`. -/
theorem gfA210_one_denom_factor :
    ∃ u : PowerSeries ℚ, PowerSeries.constantCoeff u = 2 ∧
      rootV3 * rootV4 * (rootV3 + rootV4) - 2 * (1 + PowerSeries.X) * rootV3 * rootV4 +
        2 * PowerSeries.X = PowerSeries.X * u := by
  let D := rootV3 * rootV4 * (rootV3 + rootV4) - 2 * (1 + PowerSeries.X) * rootV3 * rootV4 +
    2 * PowerSeries.X
  refine ⟨PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) D, ?_,
    by simpa [D] using PowerSeries.sub_const_eq_X_mul_shift D⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
  have h1_34 : PowerSeries.coeff 1 (rootV3 * rootV4) = 0 := by rw [coeff_one_mul_ps]; simp
  have h1a : PowerSeries.coeff 1 (rootV3 * rootV4 * (rootV3 + rootV4)) = 0 := by
    rw [coeff_one_mul_ps]; simp [h1_34]
  have h1b : PowerSeries.coeff 1 (2 * (1 + PowerSeries.X) * rootV3 * rootV4) = 0 := by
    rw [mul_assoc (2 * (1 + PowerSeries.X)), coeff_one_mul_ps]; simp [h1_34]
  simp only [D, map_add, map_sub, h1a, h1b, sub_zero, zero_add]; norm_num

private lemma gfA210_one_denom_ne_zero :
    rootV3 * rootV4 * (rootV3 + rootV4) - 2 * (1 + PowerSeries.X) * rootV3 * rootV4 +
      2 * PowerSeries.X ≠ 0 := by
  obtain ⟨u, hu0, hDu⟩ := gfA210_one_denom_factor
  have hu_ne : u ≠ 0 := fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    rw [hu0, map_zero] at hc
    norm_num at hc
  rw [hDu]
  exact mul_ne_zero PowerSeries.X_ne_zero hu_ne

private lemma gfA210_one_denom_laurent_ne_zero :
    ((rootV3 * rootV4 * (rootV3 + rootV4) - 2 * (1 + PowerSeries.X) * rootV3 * rootV4 +
      2 * PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ≠ 0 := by
  obtain ⟨u, hu0, hDu⟩ := gfA210_one_denom_factor
  have hu_ne : (u : LaurentSeries ℚ) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff (0 : ℕ)) h
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff, hu0,
      HahnSeries.coeff_zero] at hc
    norm_num at hc
  rw [hDu, PowerSeries.coe_mul]
  exact mul_ne_zero (by rw [PowerSeries.coe_X]; exact HahnSeries.single_ne_zero one_ne_zero) hu_ne

/-- Explicit `LaurentSeries ℚ` quotient formula for `A(0) = gfA210 1` in terms of the two
vanishing kernel roots `v_3 = rootV3` and `v_4 = rootV4`. -/
theorem gfA210_one_laurent_eq :
    (gfA210 1 : LaurentSeries ℚ) =
      ((-(rootV3 + rootV4 - 2 * PowerSeries.X - 1) * rootV3 * rootV4 : PowerSeries ℚ) :
        LaurentSeries ℚ) /
        ((rootV3 * rootV4 * (rootV3 + rootV4) - 2 * (1 + PowerSeries.X) * rootV3 * rootV4 +
          2 * PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) := by
  refine eq_div_of_mul_eq gfA210_one_denom_laurent_ne_zero ?_
  rw [mul_comm, ← PowerSeries.coe_mul]
  exact congrArg (HahnSeries.ofPowerSeries ℤ ℚ) gfA210_one_vanishing_roots_eq

/-- Uniqueness of `gfA210 1` in `PowerSeries ℚ`: any `F : PowerSeries ℚ` satisfying the
cleared-denominator vanishing-roots equation equals `gfA210 1`. -/
theorem gfA210_one_unique_of_vanishing_roots_eq {F : PowerSeries ℚ}
    (hF : (rootV3 * rootV4 * (rootV3 + rootV4) -
        2 * (1 + PowerSeries.X) * rootV3 * rootV4 + 2 * PowerSeries.X) * F =
      -(rootV3 + rootV4 - 2 * PowerSeries.X - 1) * rootV3 * rootV4) :
    F = gfA210 1 :=
  mul_left_cancel₀ gfA210_one_denom_ne_zero (hF.trans gfA210_one_vanishing_roots_eq.symm)

/-- Generating function equation for `C(0) = gfB210 1 1` in terms of the vanishing kernel roots
`v_3, v_4`:
`2 x (v_3 v_4 (v_3 + v_4) - 2(1 + x) v_3 v_4 + 2x) C(0) = -(cNumA + cNumB)`. -/
theorem gfB210_one_one_vanishing_roots_eq :
    let D := rootV3 * rootV4 * (rootV3 + rootV4) - 2 * (1 + PowerSeries.X) * rootV3 * rootV4 +
      2 * PowerSeries.X
    let cNumA := rootV3 * rootV4 * (rootV4 - 1) * (rootV3 - 1) -
      (rootV3 ^ 2 * rootV4 + rootV3 * rootV4 ^ 2 - 2 * rootV3 ^ 2 - 3 * rootV3 * rootV4 -
        2 * rootV4 ^ 2 + 2 * rootV3 + 2 * rootV4) * PowerSeries.X
    let cNumB := 2 * (rootV3 * rootV4 - 2 * rootV3 - 2 * rootV4 + 2) * PowerSeries.X ^ 2
    2 * PowerSeries.X * D * gfB210 1 1 = -(cNumA + cNumB) := by
  have he3 := subst_eqA8 rootV3_constantCoeff kernelPoly_rootV3
  have he4 := subst_eqA8 rootV4_constantCoeff kernelPoly_rootV4
  let P3 := 2 * PowerSeries.X - (3 * PowerSeries.X + 1) * rootV3 +
    2 * (PowerSeries.X + 1) * rootV3 ^ 2 - rootV3 ^ 3
  let P4 := 2 * PowerSeries.X - (3 * PowerSeries.X + 1) * rootV4 +
    2 * (PowerSeries.X + 1) * rootV4 ^ 2 - rootV4 ^ 3
  have hfac : (rootV3 - rootV4) * (2 * PowerSeries.X *
      (rootV3 * rootV4 * (rootV3 + rootV4) - 2 * (1 + PowerSeries.X) * rootV3 * rootV4 +
        2 * PowerSeries.X) * gfB210 1 1 +
      ((rootV3 * rootV4 * (rootV4 - 1) * (rootV3 - 1) -
        (rootV3 ^ 2 * rootV4 + rootV3 * rootV4 ^ 2 - 2 * rootV3 ^ 2 - 3 * rootV3 * rootV4 -
          2 * rootV4 ^ 2 + 2 * rootV3 + 2 * rootV4) * PowerSeries.X) +
        2 * (rootV3 * rootV4 - 2 * rootV3 - 2 * rootV4 + 2) * PowerSeries.X ^ 2)) = 0 := by
    linear_combination -P4 * he3 + P3 * he4
  linear_combination (mul_eq_zero.mp hfac).resolve_left rootV3_sub_rootV4_ne_zero

/-- Explicit `LaurentSeries ℚ` quotient formula for `C(0) = gfB210 1 1` in terms of the
vanishing kernel roots `v_3, v_4`, with numerator `-(cNumA + cNumB) = -cNumA - cNumB` and
denominator `2 x D = 2 x (v_3 v_4 (v_3 + v_4) - 2(1 + x) v_3 v_4 + 2x)`, where
`cNumA = v_3 v_4 (v_4 - 1)(v_3 - 1) - (v_3^2 v_4 + v_3 v_4^2 - 2 v_3^2 - 3 v_3 v_4 - 2 v_4^2 +
2 v_3 + 2 v_4) x` and `cNumB = 2(v_3 v_4 - 2 v_3 - 2 v_4 + 2) x^2` (as in
`gfB210_one_one_vanishing_roots_eq`, matching `-cNumA / (2 x D) - cNumB / (2 x D)` rather than
the printed `+` on the second fraction). -/
theorem gfB210_one_one_laurent_eq :
    (gfB210 1 1 : LaurentSeries ℚ) =
      ((-(rootV3 * rootV4 * (rootV4 - 1) * (rootV3 - 1) -
        (rootV3 ^ 2 * rootV4 + rootV3 * rootV4 ^ 2 - 2 * rootV3 ^ 2 - 3 * rootV3 * rootV4 -
          2 * rootV4 ^ 2 + 2 * rootV3 + 2 * rootV4) * PowerSeries.X +
        2 * (rootV3 * rootV4 - 2 * rootV3 - 2 * rootV4 + 2) * PowerSeries.X ^ 2) :
        PowerSeries ℚ) : LaurentSeries ℚ) /
        ((2 * PowerSeries.X * (rootV3 * rootV4 * (rootV3 + rootV4) -
          2 * (1 + PowerSeries.X) * rootV3 * rootV4 + 2 * PowerSeries.X) : PowerSeries ℚ) :
          LaurentSeries ℚ) := by
  have hX_ne : ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ≠ 0 := by
    rw [PowerSeries.coe_X]
    exact HahnSeries.single_ne_zero one_ne_zero
  have h2_ne : ((2 : PowerSeries ℚ) : LaurentSeries ℚ) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff (0 : ℕ)) h
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff, map_ofNat,
      HahnSeries.coeff_zero] at hc
    norm_num at hc
  have hden_ne : ((2 * PowerSeries.X * (rootV3 * rootV4 * (rootV3 + rootV4) -
      2 * (1 + PowerSeries.X) * rootV3 * rootV4 + 2 * PowerSeries.X) : PowerSeries ℚ) :
      LaurentSeries ℚ) ≠ 0 := by
    rw [PowerSeries.coe_mul, PowerSeries.coe_mul]
    exact mul_ne_zero (mul_ne_zero h2_ne hX_ne) gfA210_one_denom_laurent_ne_zero
  refine eq_div_of_mul_eq hden_ne ?_
  rw [mul_comm, ← PowerSeries.coe_mul]
  exact congrArg (HahnSeries.ofPowerSeries ℤ ℚ) gfB210_one_one_vanishing_roots_eq

private lemma sum_Ico_one_eq_Icc_nat (n : ℕ) (f : ℕ → ℕ) :
    ((List.Ico 1 (n + 1)).map f).sum = ∑ j ∈ Finset.Icc 1 n, f j := by
  rw [← List.sum_toFinset _ (List.Ico.nodup 1 (n + 1))]
  exact Finset.sum_congr
    (by ext j; simp only [List.mem_toFinset, List.Ico.mem, Finset.mem_Icc]; omega) fun _ _ ↦ rfl

private def dpStepAB (st : List ℕ × List (List ℕ)) : List ℕ × List (List ℕ) :=
  let rowSums : List ℕ := List.ofFn fun r : Fin 26 ↦
    ((List.Ico 1 (r.1 + 1)).map fun k ↦ (st.2.getD r.1 []).getD k 0).sum
  let a' : List ℕ := List.ofFn fun m : Fin 26 ↦ st.1.getD (m.1 + 1) 0 + rowSums.getD m.1 0
  let b' : List (List ℕ) := List.ofFn fun m : Fin 26 ↦ List.ofFn fun j : Fin 26 ↦
    if 1 ≤ j.1 ∧ j.1 ≤ m.1 then
      j.1 * (st.2.getD (m.1 + 2 - j.1) []).getD 1 0 + (st.2.getD (m.1 + 1) []).getD j.1 0 +
        rowSums.getD (m.1 + 1 - j.1) 0
    else 0
  (a', b')

private def dpInitAB : List ℕ × List (List ℕ) :=
  (List.replicate 26 1, List.replicate 26 (List.replicate 26 1))

private lemma getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (k : ℕ) (d : α) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by simp [List.getD_eq_getElem?_getD, hk]

private lemma getD_replicate_val {α : Type*} (n : ℕ) (x d : α) {k : ℕ} (hk : k < n) :
    (List.replicate n x).getD k d = x := by simp [List.getD_eq_getElem?_getD, hk]

private lemma dpStepAB_correct (k : ℕ) :
    (∀ m : ℕ, 1 ≤ m → k + m ≤ 25 →
      PowerSeries.coeff (k + 1) (gfA210 m) = (((dpStepAB^[k] dpInitAB).1.getD m 0) : ℚ)) ∧
    (∀ m j : ℕ, 1 ≤ j → j ≤ m → k + m ≤ 25 →
      PowerSeries.coeff (k + 1) (gfB210 m j) =
        ((((dpStepAB^[k] dpInitAB).2.getD m []).getD j 0) : ℚ)) := by
  induction k with
  | zero =>
    refine ⟨fun m _ _ ↦ ?_, fun m j hj hjm _ ↦ ?_⟩
    · rw [Function.iterate_zero_apply, eq_a1 m, dpInitAB, getD_replicate_val 26 1 0 (by omega)]
      simp
    · rw [Function.iterate_zero_apply, eq_a2 hj hjm, smul_mul_assoc]
      simp only [map_add, PowerSeries.coeff_X, ↓reduceIte, PowerSeries.coeff_smul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_gfB210, smul_zero, map_sum, Finset.sum_const_zero, add_zero, dpInitAB]
      rw [getD_replicate_val 26 _ [] (by omega), getD_replicate_val 26 1 0 (by omega)]; norm_num
  | succ k ih =>
    rcases ih with ⟨ihA, ihB⟩
    refine ⟨fun m _ _ ↦ ?_, fun m j hj hjm _ ↦ ?_⟩
    · rw [Function.iterate_succ_apply', dpStepAB, getD_ofFn _ m 0 (by omega),
        getD_ofFn _ m 0 (by omega), eq_a1 m]
      simp only [map_add, PowerSeries.coeff_X, PowerSeries.coeff_succ_X_mul,
        map_sum, Nat.cast_add]
      rw [ite_eq_right_iff.mpr (by omega), zero_add, ihA (m + 1) (by omega) (by omega),
        sum_Ico_one_eq_Icc_nat, Nat.cast_sum]
      congr 1; exact Finset.sum_congr rfl fun r hr ↦
        ihB m r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 (by omega)
    · rw [Function.iterate_succ_apply', dpStepAB, getD_ofFn _ m [] (by omega),
        getD_ofFn _ j 0 (by omega), ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj, hjm⟩ h,
        getD_ofFn _ (m + 1 - j) 0 (by omega), eq_a2 hj hjm]
      simp only [map_add, PowerSeries.coeff_X, PowerSeries.coeff_succ_X_mul, map_sum,
        Algebra.smul_def, PowerSeries.algebraMap_eq, map_natCast, Nat.cast_add, Nat.cast_mul]
      rw [ite_eq_right_iff.mpr (by omega), zero_add, mul_assoc,
        mul_left_comm (j : PowerSeries ℚ) PowerSeries.X, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_natCast_mul, ihB (m + 2 - j) 1 le_rfl (by omega) (by omega),
        ihB (m + 1) j hj (by omega) (by omega), sum_Ico_one_eq_Icc_nat, Nat.cast_sum]
      congr 1; exact Finset.sum_congr rfl fun r hr ↦
        ihB (m + 1 - j) r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 (by omega)

private def dpCoeffListAux : ℕ → List ℕ × List (List ℕ) → List ℕ
  | 0, _ => []
  | n + 1, st => st.1.getD 1 0 :: dpCoeffListAux n (dpStepAB st)

private lemma getD_dpCoeffListAux (n : ℕ) (st : List ℕ × List (List ℕ)) {k : ℕ} (hk : k < n) :
    (dpCoeffListAux n st).getD k 0 = (dpStepAB^[k] st).1.getD 1 0 := by
  induction n generalizing st k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [dpCoeffListAux]
    | succ k =>
      simp only [dpCoeffListAux, List.getD_cons_succ, Function.iterate_succ_apply]
      exact ih (dpStepAB st) (Nat.lt_of_succ_lt_succ hk)

private lemma dpCoeffList_eq :
    dpCoeffListAux 24 dpInitAB =
      [1, 2, 6, 23, 101, 484, 2468, 13166, 72630, 411076, 2374188, 13938018, 82932254,
        499031324, 3031610924, 18568429963, 114541486785, 710973143614, 4437415155234,
        27831038618735, 175318861863701, 1108762012137252, 7037137177329268,
        44808588430903068] := by decide

/-- All 24 printed coefficients (`1 ≤ n ≤ 24`) of `A(0) = gfA210 1`. -/
theorem coeff_gfA210_one_initial :
    PowerSeries.coeff 1 (gfA210 1) = 1 ∧ PowerSeries.coeff 2 (gfA210 1) = 2 ∧
    PowerSeries.coeff 3 (gfA210 1) = 6 ∧ PowerSeries.coeff 4 (gfA210 1) = 23 ∧
    PowerSeries.coeff 5 (gfA210 1) = 101 ∧ PowerSeries.coeff 6 (gfA210 1) = 484 ∧
    PowerSeries.coeff 7 (gfA210 1) = 2468 ∧ PowerSeries.coeff 8 (gfA210 1) = 13166 ∧
    PowerSeries.coeff 9 (gfA210 1) = 72630 ∧ PowerSeries.coeff 10 (gfA210 1) = 411076 ∧
    PowerSeries.coeff 11 (gfA210 1) = 2374188 ∧ PowerSeries.coeff 12 (gfA210 1) = 13938018 ∧
    PowerSeries.coeff 13 (gfA210 1) = 82932254 ∧ PowerSeries.coeff 14 (gfA210 1) = 499031324 ∧
    PowerSeries.coeff 15 (gfA210 1) = 3031610924 ∧
    PowerSeries.coeff 16 (gfA210 1) = 18568429963 ∧
    PowerSeries.coeff 17 (gfA210 1) = 114541486785 ∧
    PowerSeries.coeff 18 (gfA210 1) = 710973143614 ∧
    PowerSeries.coeff 19 (gfA210 1) = 4437415155234 ∧
    PowerSeries.coeff 20 (gfA210 1) = 27831038618735 ∧
    PowerSeries.coeff 21 (gfA210 1) = 175318861863701 ∧
    PowerSeries.coeff 22 (gfA210 1) = 1108762012137252 ∧
    PowerSeries.coeff 23 (gfA210 1) = 7037137177329268 ∧
    PowerSeries.coeff 24 (gfA210 1) = 44808588430903068 := by
  have hc (k v : ℕ) (hk : k < 24)
      (hv : ([1, 2, 6, 23, 101, 484, 2468, 13166, 72630, 411076, 2374188, 13938018, 82932254,
        499031324, 3031610924, 18568429963, 114541486785, 710973143614, 4437415155234,
        27831038618735, 175318861863701, 1108762012137252, 7037137177329268,
        44808588430903068] : List ℕ).getD k 0 = v) :
      PowerSeries.coeff (k + 1) (gfA210 1) = v := by
    rw [(dpStepAB_correct k).1 1 le_rfl (by omega), ← getD_dpCoeffListAux 24 dpInitAB hk,
      dpCoeffList_eq, hv]
  exact ⟨hc 0 1 (by omega) rfl, hc 1 2 (by omega) rfl, hc 2 6 (by omega) rfl,
    hc 3 23 (by omega) rfl, hc 4 101 (by omega) rfl, hc 5 484 (by omega) rfl,
    hc 6 2468 (by omega) rfl, hc 7 13166 (by omega) rfl, hc 8 72630 (by omega) rfl,
    hc 9 411076 (by omega) rfl, hc 10 2374188 (by omega) rfl, hc 11 13938018 (by omega) rfl,
    hc 12 82932254 (by omega) rfl, hc 13 499031324 (by omega) rfl,
    hc 14 3031610924 (by omega) rfl, hc 15 18568429963 (by omega) rfl,
    hc 16 114541486785 (by omega) rfl, hc 17 710973143614 (by omega) rfl,
    hc 18 4437415155234 (by omega) rfl, hc 19 27831038618735 (by omega) rfl,
    hc 20 175318861863701 (by omega) rfl, hc 21 1108762012137252 (by omega) rfl,
    hc 22 7037137177329268 (by omega) rfl, hc 23 44808588430903068 (by omega) rfl⟩

/-- Initial cardinalities `|𝐈_n(120, 201, 210)|` for all 24 printed degrees `1 ≤ n ≤ 24`. -/
theorem card_invSeqsAvoiding_pat210_initial :
    (invSeqsAvoiding 1 pat210).card = 1 ∧ (invSeqsAvoiding 2 pat210).card = 2 ∧
    (invSeqsAvoiding 3 pat210).card = 6 ∧ (invSeqsAvoiding 4 pat210).card = 23 ∧
    (invSeqsAvoiding 5 pat210).card = 101 ∧ (invSeqsAvoiding 6 pat210).card = 484 ∧
    (invSeqsAvoiding 7 pat210).card = 2468 ∧ (invSeqsAvoiding 8 pat210).card = 13166 ∧
    (invSeqsAvoiding 9 pat210).card = 72630 ∧ (invSeqsAvoiding 10 pat210).card = 411076 ∧
    (invSeqsAvoiding 11 pat210).card = 2374188 ∧
    (invSeqsAvoiding 12 pat210).card = 13938018 ∧
    (invSeqsAvoiding 13 pat210).card = 82932254 ∧
    (invSeqsAvoiding 14 pat210).card = 499031324 ∧
    (invSeqsAvoiding 15 pat210).card = 3031610924 ∧
    (invSeqsAvoiding 16 pat210).card = 18568429963 ∧
    (invSeqsAvoiding 17 pat210).card = 114541486785 ∧
    (invSeqsAvoiding 18 pat210).card = 710973143614 ∧
    (invSeqsAvoiding 19 pat210).card = 4437415155234 ∧
    (invSeqsAvoiding 20 pat210).card = 27831038618735 ∧
    (invSeqsAvoiding 21 pat210).card = 175318861863701 ∧
    (invSeqsAvoiding 22 pat210).card = 1108762012137252 ∧
    (invSeqsAvoiding 23 pat210).card = 7037137177329268 ∧
    (invSeqsAvoiding 24 pat210).card = 44808588430903068 := by
  rcases coeff_gfA210_one_initial with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24⟩
  have s {n m : ℕ} (hn : 1 ≤ n) (hc : PowerSeries.coeff n (gfA210 1) = (m : ℚ)) :
      (invSeqsAvoiding n pat210).card = m := by rw [coeff_gfA210_one hn] at hc; exact_mod_cast hc
  exact ⟨s (by omega) h1, s (by omega) h2, s (by omega) h3, s (by omega) h4,
    s (by omega) h5, s (by omega) h6, s (by omega) h7, s (by omega) h8, s (by omega) h9,
    s (by omega) h10, s (by omega) h11, s (by omega) h12, s (by omega) h13, s (by omega) h14,
    s (by omega) h15, s (by omega) h16, s (by omega) h17, s (by omega) h18, s (by omega) h19,
    s (by omega) h20, s (by omega) h21, s (by omega) h22, s (by omega) h23, s (by omega) h24⟩

/-- Initial cardinalities of canonical `Combinatorics.InversionSequence n` avoiding
`{120, 201, 210}` for all 24 printed degrees `1 ≤ n ≤ 24`. -/
theorem card_canonicalInvSeqsAvoiding_pat210_initial :
    (canonicalInvSeqsAvoiding 1 pat210).card = 1 ∧
    (canonicalInvSeqsAvoiding 2 pat210).card = 2 ∧
    (canonicalInvSeqsAvoiding 3 pat210).card = 6 ∧
    (canonicalInvSeqsAvoiding 4 pat210).card = 23 ∧
    (canonicalInvSeqsAvoiding 5 pat210).card = 101 ∧
    (canonicalInvSeqsAvoiding 6 pat210).card = 484 ∧
    (canonicalInvSeqsAvoiding 7 pat210).card = 2468 ∧
    (canonicalInvSeqsAvoiding 8 pat210).card = 13166 ∧
    (canonicalInvSeqsAvoiding 9 pat210).card = 72630 ∧
    (canonicalInvSeqsAvoiding 10 pat210).card = 411076 ∧
    (canonicalInvSeqsAvoiding 11 pat210).card = 2374188 ∧
    (canonicalInvSeqsAvoiding 12 pat210).card = 13938018 ∧
    (canonicalInvSeqsAvoiding 13 pat210).card = 82932254 ∧
    (canonicalInvSeqsAvoiding 14 pat210).card = 499031324 ∧
    (canonicalInvSeqsAvoiding 15 pat210).card = 3031610924 ∧
    (canonicalInvSeqsAvoiding 16 pat210).card = 18568429963 ∧
    (canonicalInvSeqsAvoiding 17 pat210).card = 114541486785 ∧
    (canonicalInvSeqsAvoiding 18 pat210).card = 710973143614 ∧
    (canonicalInvSeqsAvoiding 19 pat210).card = 4437415155234 ∧
    (canonicalInvSeqsAvoiding 20 pat210).card = 27831038618735 ∧
    (canonicalInvSeqsAvoiding 21 pat210).card = 175318861863701 ∧
    (canonicalInvSeqsAvoiding 22 pat210).card = 1108762012137252 ∧
    (canonicalInvSeqsAvoiding 23 pat210).card = 7037137177329268 ∧
    (canonicalInvSeqsAvoiding 24 pat210).card = 44808588430903068 := by
  simpa only [card_canonicalInvSeqsAvoiding] using card_invSeqsAvoiding_pat210_initial

/-! ### 3. Non-vanishing roots `v₁, v₂` and disproofs of the printed formulas -/

/-- Shifted root `(v(x) - 1)/x : ℝ⟦x⟧` solving `K(1 + x z(x)) = 0`. -/
noncomputable def shiftedRootZ (z0 : ℝ) : PowerSeries ℝ :=
  quarticRoot (-1 : PowerSeries ℝ) (1 - 3 * PowerSeries.X) (1 - PowerSeries.X)
    (2 * PowerSeries.X * (1 - PowerSeries.X)) (PowerSeries.X ^ 2) z0

private lemma kernelPoly_one_add_shiftedRootZ {z0 : ℝ} (hz0 : z0 ^ 2 + z0 - 1 = 0)
    (hd : 1 + 2 * z0 ≠ 0) : kernelPoly ℝ (1 + PowerSeries.X * shiftedRootZ z0) = 0 := by
  have hev := coeff_quarticRoot_eval (-1 : PowerSeries ℝ) (1 - 3 * PowerSeries.X)
    (1 - PowerSeries.X) (2 * PowerSeries.X * (1 - PowerSeries.X)) (PowerSeries.X ^ 2) z0
    (by simp) (by simp)
    (by simp only [map_neg, map_one, map_sub, map_mul, map_ofNat, PowerSeries.constantCoeff_X,
          mul_zero, sub_zero]; linear_combination hz0)
    (by simp only [map_sub, map_one, map_mul, map_ofNat, PowerSeries.constantCoeff_X, mul_zero,
          sub_zero]; convert hd using 1; ring)
  change (-1 : PowerSeries ℝ) + (1 - 3 * PowerSeries.X) * shiftedRootZ z0 +
      (1 - PowerSeries.X) * (shiftedRootZ z0) ^ 2 +
      (2 * PowerSeries.X * (1 - PowerSeries.X)) * (shiftedRootZ z0) ^ 3 +
      PowerSeries.X ^ 2 * (shiftedRootZ z0) ^ 4 = 0 at hev
  rw [kernelPoly_def]
  calc 2 * PowerSeries.X ^ 2 - 3 * PowerSeries.X * (PowerSeries.X + 1) *
        (1 + PowerSeries.X * shiftedRootZ z0) + (5 * PowerSeries.X + 1) *
        (1 + PowerSeries.X * shiftedRootZ z0) ^ 2 - 2 * (PowerSeries.X + 1) *
        (1 + PowerSeries.X * shiftedRootZ z0) ^ 3 + (1 + PowerSeries.X * shiftedRootZ z0) ^ 4
      = PowerSeries.X ^ 2 * ((-1 : PowerSeries ℝ) + (1 - 3 * PowerSeries.X) * shiftedRootZ z0 +
          (1 - PowerSeries.X) * (shiftedRootZ z0) ^ 2 +
          (2 * PowerSeries.X * (1 - PowerSeries.X)) * (shiftedRootZ z0) ^ 3 +
          PowerSeries.X ^ 2 * (shiftedRootZ z0) ^ 4) := by ring
    _ = 0 := by rw [hev, mul_zero]

/-- Non-vanishing kernel root `v_1 = 1 + ((-1 + √5)/2) x + ⋯ : PowerSeries ℝ`. -/
noncomputable def rootV1 : PowerSeries ℝ :=
  1 + PowerSeries.X * shiftedRootZ ((-1 + Real.sqrt 5) / 2)

/-- Non-vanishing kernel root `v_2 = 1 + ((-1 - √5)/2) x + ⋯ : PowerSeries ℝ`. -/
noncomputable def rootV2 : PowerSeries ℝ :=
  1 + PowerSeries.X * shiftedRootZ ((-1 - Real.sqrt 5) / 2)

@[simp, grind =] theorem rootV1_constantCoeff : PowerSeries.constantCoeff rootV1 = 1 := by
  simp [rootV1]

@[simp, grind =] theorem rootV2_constantCoeff : PowerSeries.constantCoeff rootV2 = 1 := by
  simp [rootV2]

theorem rootV1_coeff_one : PowerSeries.coeff 1 rootV1 = (-1 + Real.sqrt 5) / 2 := by
  rw [rootV1, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide), zero_add,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    shiftedRootZ, constantCoeff_quarticRoot]

theorem rootV2_coeff_one : PowerSeries.coeff 1 rootV2 = (-1 - Real.sqrt 5) / 2 := by
  rw [rootV2, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide), zero_add,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    shiftedRootZ, constantCoeff_quarticRoot]

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- `rootV1` satisfies the kernel equation `K(v_1) = 0` over `ℝ⟦x⟧`. -/
theorem kernelPoly_rootV1 : kernelPoly ℝ rootV1 = 0 :=
  kernelPoly_one_add_shiftedRootZ (by linear_combination (1 / 4 : ℝ) * sqrt5_sq) <| by
    have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num); linarith

/-- `rootV2` satisfies the kernel equation `K(v_2) = 0` over `ℝ⟦x⟧`. -/
theorem kernelPoly_rootV2 : kernelPoly ℝ rootV2 = 0 :=
  kernelPoly_one_add_shiftedRootZ (by linear_combination (1 / 4 : ℝ) * sqrt5_sq) <| by
    have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num); linarith

private lemma denomV12_coeffs :
    let D := rootV1 * rootV2 * (rootV1 + rootV2) - 2 * (1 + PowerSeries.X) * rootV1 * rootV2 +
      2 * PowerSeries.X
    PowerSeries.constantCoeff D = 0 ∧ PowerSeries.coeff 1 D = -1 := by
  intro D
  have h1m : PowerSeries.coeff 1 (rootV1 * rootV2) = -1 := by
    rw [coeff_one_mul_ps, rootV1_constantCoeff, rootV2_constantCoeff,
      rootV1_coeff_one, rootV2_coeff_one]; ring
  have h1s : PowerSeries.coeff 1 (rootV1 + rootV2) = -1 := by
    rw [map_add, rootV1_coeff_one, rootV2_coeff_one]; ring
  have h1a : PowerSeries.coeff 1 ((rootV1 * rootV2) * (rootV1 + rootV2)) = -3 := by
    rw [coeff_one_mul_ps]; simp [h1m, h1s]; norm_num
  have h1b : PowerSeries.coeff 1 (2 * (1 + PowerSeries.X) * rootV1 * rootV2) = 0 := by
    rw [mul_assoc (2 * (1 + PowerSeries.X)), coeff_one_mul_ps]
    simp [h1m, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, map_ofNat]
  refine ⟨by simp [D, map_ofNat]; norm_num, ?_⟩
  simp only [D, map_add, map_sub, h1a, h1b, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_one_X]
  norm_num

/-- Substituting the non-vanishing kernel roots `v_1, v_2` into the displayed rational formula for
`A(0)` fails in cleared-denominator form (constant term `0` on the left versus `-1` on the
right). -/
theorem gfA210_one_nonvanishing_roots_ne :
    (rootV1 * rootV2 * (rootV1 + rootV2) - 2 * (1 + PowerSeries.X) * rootV1 * rootV2 +
        2 * PowerSeries.X) * ((gfA210 1).map (algebraMap ℚ ℝ)) ≠
      -(rootV1 + rootV2 - 2 * PowerSeries.X - 1) * rootV1 * rootV2 := by
  intro heq; have hc := congrArg PowerSeries.constantCoeff heq
  rw [map_mul, denomV12_coeffs.1, zero_mul] at hc; simp at hc

/-- In `LaurentSeries ℝ`, the rational expression in `v_1, v_2` has a simple pole at `x = 0` with
`X⁻¹` coefficient `1 ≠ 0`, and therefore cannot equal `gfA210 1`. -/
theorem gfA210_one_nonvanishing_laurent_pole :
    let D : PowerSeries ℝ := rootV1 * rootV2 * (rootV1 + rootV2) -
      2 * (1 + PowerSeries.X) * rootV1 * rootV2 + 2 * PowerSeries.X
    let N : PowerSeries ℝ := -(rootV1 + rootV2 - 2 * PowerSeries.X - 1) * rootV1 * rootV2
    HahnSeries.coeff (((N : PowerSeries ℝ) : LaurentSeries ℝ) /
        ((D : PowerSeries ℝ) : LaurentSeries ℝ)) (-1) = 1 ∧
      (((gfA210 1).map (algebraMap ℚ ℝ) : PowerSeries ℝ) : LaurentSeries ℝ) ≠
        ((N : PowerSeries ℝ) : LaurentSeries ℝ) / ((D : PowerSeries ℝ) : LaurentSeries ℝ) := by
  intro D N; have hD := denomV12_coeffs
  change PowerSeries.constantCoeff D = 0 ∧ PowerSeries.coeff 1 D = -1 at hD
  let u : PowerSeries ℝ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) D
  have hu0 : PowerSeries.constantCoeff u = -1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; exact hD.2
  have hDu : D = PowerSeries.X * u := by
    simpa [hD.1] using PowerSeries.sub_const_eq_X_mul_shift D
  have hu_ne : (u : LaurentSeries ℝ) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun f : LaurentSeries ℝ ↦ f.coeff (0 : ℕ)) h
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff, hu0,
      HahnSeries.coeff_zero] at hc; norm_num at hc
  have hD_ne : (D : LaurentSeries ℝ) ≠ 0 := by
    rw [hDu, PowerSeries.coe_mul]; exact mul_ne_zero
      (by rw [PowerSeries.coe_X]; exact HahnSeries.single_ne_zero one_ne_zero) hu_ne
  let q : LaurentSeries ℝ :=
    ((N : PowerSeries ℝ) : LaurentSeries ℝ) / ((D : PowerSeries ℝ) : LaurentSeries ℝ)
  have hmul : ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) * q =
      ((N * u⁻¹ : PowerSeries ℝ) : LaurentSeries ℝ) := by
    have hq : ((D : PowerSeries ℝ) : LaurentSeries ℝ) * q = (N : LaurentSeries ℝ) :=
      mul_div_cancel₀ _ hD_ne
    rw [hDu, PowerSeries.coe_mul] at hq
    have hu_inv : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u (by rw [hu0]; norm_num)
    calc ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) * q
        = ((u⁻¹ : PowerSeries ℝ) : LaurentSeries ℝ) *
            (((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) * (u : LaurentSeries ℝ) * q) :=
          by rw [← mul_assoc, mul_comm ((u⁻¹ : PowerSeries ℝ) : LaurentSeries ℝ) _,
            mul_assoc ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) _,
            ← PowerSeries.coe_mul, hu_inv, PowerSeries.coe_one, mul_one]
      _ = ((N * u⁻¹ : PowerSeries ℝ) : LaurentSeries ℝ) := by
          rw [hq, ← PowerSeries.coe_mul, mul_comm]
  have hc_m1 : q.coeff (-1) = 1 := by
    have h0 := congrArg (fun f : LaurentSeries ℝ ↦ f.coeff 0) hmul
    rw [PowerSeries.coe_X, show (0 : ℤ) = (-1) + 1 by norm_num,
      HahnSeries.coeff_single_mul_add, one_mul] at h0
    have hN0 : PowerSeries.constantCoeff N = -1 := by simp [N, map_ofNat]
    have h0' : ((N * u⁻¹ : PowerSeries ℝ) : LaurentSeries ℝ).coeff (0 : ℕ) = 1 := by
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, PowerSeries.constantCoeff_inv, hu0, hN0]; norm_num
    simpa using h0.trans h0'
  refine ⟨hc_m1, fun heq ↦ ?_⟩
  have h0 := congrArg (fun f : LaurentSeries ℝ ↦ f.coeff (-1)) heq
  rw [PowerSeries.coeff_coe, ite_eq_left (by decide), hc_m1] at h0; norm_num at h0

/-- Substituting `v_1, v_2` into the displayed rational formula for `C(0)` fails in
cleared-denominator form at degree `1` (`0 ≠ -1`). -/
theorem gfB210_one_one_nonvanishing_roots_ne :
    let D := rootV1 * rootV2 * (rootV1 + rootV2) - 2 * (1 + PowerSeries.X) * rootV1 * rootV2 +
      2 * PowerSeries.X
    let cNumA := rootV1 * rootV2 * (rootV2 - 1) * (rootV1 - 1) -
      (rootV1 ^ 2 * rootV2 + rootV1 * rootV2 ^ 2 - 2 * rootV1 ^ 2 - 3 * rootV1 * rootV2 -
        2 * rootV2 ^ 2 + 2 * rootV1 + 2 * rootV2) * PowerSeries.X
    let cNumB := 2 * (rootV1 * rootV2 - 2 * rootV1 - 2 * rootV2 + 2) * PowerSeries.X ^ 2
    2 * PowerSeries.X * D * ((gfB210 1 1).map (algebraMap ℚ ℝ)) ≠ -cNumA + cNumB := by
  intro D cNumA cNumB heq; have h1 := congrArg (PowerSeries.coeff 1) heq
  have hD0 : PowerSeries.constantCoeff D = 0 := denomV12_coeffs.1
  have hlhs : PowerSeries.coeff 1 (2 * PowerSeries.X * D * ((gfB210 1 1).map (algebraMap ℚ ℝ))) =
      0 := by rw [mul_assoc (2 * PowerSeries.X), coeff_one_mul_ps]; simp [hD0]
  have hp1 : PowerSeries.coeff 1 (rootV1 * rootV2 * (rootV2 - 1) * (rootV1 - 1)) = 0 := by
    rw [mul_assoc (rootV1 * rootV2), coeff_one_mul_ps]
    simp [show PowerSeries.coeff 1 ((rootV2 - 1) * (rootV1 - 1)) = 0 by
      rw [coeff_one_mul_ps]; simp]
  have hq1 : PowerSeries.coeff 1 ((rootV1 ^ 2 * rootV2 + rootV1 * rootV2 ^ 2 - 2 * rootV1 ^ 2 -
      3 * rootV1 * rootV2 - 2 * rootV2 ^ 2 + 2 * rootV1 + 2 * rootV2) * PowerSeries.X) = -1 := by
    rw [mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff]; simp [map_ofNat]; norm_num
  have hb1 : PowerSeries.coeff 1
      (2 * (rootV1 * rootV2 - 2 * rootV1 - 2 * rootV2 + 2) * PowerSeries.X ^ 2) = 0 := by
    rw [mul_comm _ (PowerSeries.X ^ 2), coeff_one_mul_ps]; simp
  rw [hlhs] at h1; simp only [cNumA, cNumB, map_add, map_neg, map_sub, hp1, hq1, hb1] at h1
  norm_num at h1

/-- Even after replacing `v_1, v_2` by the vanishing roots `v_3, v_4`, retaining `+` before the
split `x^2` block in the displayed formula for `C(0)` fails at degree `2` (`0 ≠ 8`). -/
theorem gfB210_one_one_vanishing_roots_add_ne :
    let D := rootV3 * rootV4 * (rootV3 + rootV4) - 2 * (1 + PowerSeries.X) * rootV3 * rootV4 +
      2 * PowerSeries.X
    let cNumA := rootV3 * rootV4 * (rootV4 - 1) * (rootV3 - 1) -
      (rootV3 ^ 2 * rootV4 + rootV3 * rootV4 ^ 2 - 2 * rootV3 ^ 2 - 3 * rootV3 * rootV4 -
        2 * rootV4 ^ 2 + 2 * rootV3 + 2 * rootV4) * PowerSeries.X
    let cNumB := 2 * (rootV3 * rootV4 - 2 * rootV3 - 2 * rootV4 + 2) * PowerSeries.X ^ 2
    2 * PowerSeries.X * D * gfB210 1 1 ≠ -cNumA + cNumB := by
  intro D cNumA cNumB heq; have h2 := congrArg (PowerSeries.coeff 2) heq
  have hlhs : PowerSeries.coeff 2 (2 * PowerSeries.X * D * gfB210 1 1) = 0 := by
    have hDB1 : PowerSeries.coeff 1 (D * gfB210 1 1) = 0 := by rw [coeff_one_mul_ps]; simp [D]
    rw [mul_assoc (2 * PowerSeries.X), mul_assoc (2 : PowerSeries ℚ),
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul, hDB1, mul_zero]
  have h34_1 : PowerSeries.coeff 1 (rootV3 * rootV4) = 0 := by rw [coeff_one_mul_ps]; simp
  have h34_2 : PowerSeries.coeff 2 (rootV3 * rootV4) = 2 := by
    rw [coeff_two_mul_ps]; simp [rootV3_coeff_one, rootV4_coeff_one]
  have ha1 : PowerSeries.coeff 2 (rootV3 * rootV4 * (rootV4 - 1) * (rootV3 - 1)) = 2 := by
    rw [mul_assoc (rootV3 * rootV4), coeff_two_mul_ps, h34_1, h34_2]; simp
  have ha2 : PowerSeries.coeff 2 ((rootV3 ^ 2 * rootV4 + rootV3 * rootV4 ^ 2 - 2 * rootV3 ^ 2 -
      3 * rootV3 * rootV4 - 2 * rootV4 ^ 2 + 2 * rootV3 + 2 * rootV4) * PowerSeries.X) = 6 := by
    rw [mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul]
    have hc0 (f g : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f = 0)
        (hg : PowerSeries.constantCoeff g = 0) : PowerSeries.coeff 1 (f * g) = 0 := by
      rw [coeff_one_mul_ps, hf, hg, zero_mul, mul_zero, add_zero]
    simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, sq]
    rw [hc0 (rootV3 * rootV3) rootV4 (by simp) rootV4_constantCoeff,
      hc0 rootV3 (rootV4 * rootV4) rootV3_constantCoeff (by simp),
      hc0 rootV3 rootV3 rootV3_constantCoeff rootV3_constantCoeff,
      hc0 (3 * rootV3) rootV4 (by simp) rootV4_constantCoeff,
      hc0 rootV4 rootV4 rootV4_constantCoeff rootV4_constantCoeff,
      rootV3_coeff_one, rootV4_coeff_one]; norm_num
  have hcB2 : PowerSeries.coeff 2 cNumB = 4 := by
    rw [show cNumB = PowerSeries.X ^ 2 * (2 * (rootV3 * rootV4 - 2 * rootV3 - 2 * rootV4 + 2))
      by simp [cNumB]; ring, sq, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    simp [map_ofNat]; norm_num
  rw [hlhs] at h2; simp only [cNumA, map_add, map_neg, map_sub, ha1, ha2, hcB2] at h2
  norm_num at h2

end Papers.arxiv_2401_06662
