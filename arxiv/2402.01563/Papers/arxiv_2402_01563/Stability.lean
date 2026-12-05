module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2402_01563.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2402_01563.AppendixFourier
import Papers.arxiv_2402_01563.AppendixIntegration
import Papers.arxiv_2402_01563.Denominator

/-!
# Deterministic Recurrence Solution and Bounded-Input Bounded-Output Stability

Explicit impulse-response difference equation, unconditional polynomial recurrence, Fourier
transfer-coefficient identification, absolute summability of causal transfer coefficients, and
initial/boundary-value solution formula with bounded-input bounded-output (BIBO) stability on the
nonnegative quadrant $\mathbb{N}^2$ under standard Lean axioms.

## Main declarations

- `planarCausalCoeffInt`: zero-extension of `planarCausalCoeff` from $\mathbb{N}^2$ to
  $\mathbb{Z}^2$, together with axial evaluations `planarCausalCoeff_zero_right` and
  `planarCausalCoeff_zero_left`.
- `planarCausalCoeff_succ_succ_recurrence`, `planarCausalCoeffInt_recurrence`: unconditional
  two-dimensional impulse-response recurrence over all $a, b, c \in \mathbb{R}$.
- `planarTransferCoeff_eq_planarCausalCoeff`, `planarTransferCoeff_eq_planarCausalCoeffInt`,
  `planarCausalCoeffInt_recurrence_of_planarFactors_pos`: agreement of Fourier transfer
  coefficients with the zero-extended causal binomial sums and Fourier proof of the impulse
  recurrence when $f_1, f_2, f_3, f_4 > 0$.
- `summable_abs_planarTransferCoeff_of_planarDiscriminant_pos`, `summable_abs_planarCausalCoeff`:
  absolute summability of the transfer and causal coefficients.
- `planarQuadrantSol`, `planarQuadrantSol_eq`, `planarQuadrantSol_bdd_of_planarFactors_pos`,
  `bddAbove_range_planarQuadrantSol_of_planarFactors_pos`,
  `planarQuadrantSol_eq_and_bdd_of_planarFactors_pos`: explicit solution of the deterministic
  planar recurrence with preset axial boundary conditions and BIBO stability on $\mathbb{N}^2$.

## Source correspondence

- `\label{lem:psideq}`, `\label{eq:psideq}`: `planarCausalCoeffInt`,
  `planarTransferCoeff_eq_planarCausalCoeff`, `planarTransferCoeff_eq_planarCausalCoeffInt`,
  `planarTransferCoeff_recurrence_of_planarDiscriminant_pos`,
  `planarCausalCoeffInt_recurrence_of_planarFactors_pos`.
- Section 4.3, Remark 2: `planarCausalCoeff_succ_succ_recurrence`,
  `planarCausalCoeffInt_recurrence`.
- `\label{neq:causal_abscon}`: `summable_abs_planarTransferCoeff_of_planarDiscriminant_pos`,
  `summable_abs_planarCausalCoeff`.
- Section 4.3, Proposition 8:
  `planarCausalCoeff_zero_right`, `planarCausalCoeff_zero_left`, `planarQuadrantSol`,
  `planarQuadrantSol_zero_right`, `planarQuadrantSol_zero_left`, `planarQuadrantSol_recurrence`,
  `planarQuadrantSol_eq`, `planarQuadrantSol_bdd_of_planarFactors_pos`,
  `bddAbove_range_planarQuadrantSol_of_planarFactors_pos`,
  `planarQuadrantSol_eq_and_bdd_of_planarFactors_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Real Topology

/-! ### Extended causal transfer coefficients and axial evaluations -/

/-- Along the horizontal axis $l = 0$, the causal transfer coefficient $\psi_{k,0}$ equals $a^k$. -/
@[grind =]
theorem planarCausalCoeff_zero_right (a b c : ℝ) (k : ℕ) :
    planarCausalCoeff a b c k 0 = a ^ k := by
  simp [planarCausalCoeff_apply]

/-- Along the vertical axis $k = 0$, the causal transfer coefficient $\psi_{0,l}$ equals $b^l$. -/
@[grind =]
theorem planarCausalCoeff_zero_left (a b c : ℝ) (l : ℕ) :
    planarCausalCoeff a b c 0 l = b ^ l := by
  simp [planarCausalCoeff_apply]

/-- Zero-extended causal transfer coefficient $\psi_{k,l}$ on $\mathbb{Z}^2$, equal to
`planarCausalCoeff a b c k.toNat l.toNat` when $k \ge 0$ and $l \ge 0$, and $0$ when $k < 0$ or
$l < 0$. -/
def planarCausalCoeffInt (a b c : ℝ) (k l : ℤ) : ℝ :=
  if 0 ≤ k ∧ 0 ≤ l then planarCausalCoeff a b c k.toNat l.toNat else 0

lemma planarCausalCoeffInt_def (a b c : ℝ) :
    planarCausalCoeffInt a b c = fun k l ↦
      if 0 ≤ k ∧ 0 ≤ l then planarCausalCoeff a b c k.toNat l.toNat else 0 := by rfl

@[simp, grind =]
lemma planarCausalCoeffInt_apply (a b c : ℝ) (k l : ℤ) :
    planarCausalCoeffInt a b c k l =
      if 0 ≤ k ∧ 0 ≤ l then planarCausalCoeff a b c k.toNat l.toNat else 0 := by rfl

/-- On nonnegative integer casts, `planarCausalCoeffInt` agrees with `planarCausalCoeff`. -/
@[grind =]
lemma planarCausalCoeffInt_natCast (a b c : ℝ) (k l : ℕ) :
    planarCausalCoeffInt a b c k l = planarCausalCoeff a b c k l := by
  rw [planarCausalCoeffInt_apply]
  simp

/-- At the origin $(0, 0)$, the zero-extended causal transfer coefficient equals $1$. -/
@[grind =]
lemma planarCausalCoeffInt_zero_zero (a b c : ℝ) :
    planarCausalCoeffInt a b c 0 0 = 1 := by
  simpa only [Nat.cast_zero] using
    (planarCausalCoeffInt_natCast a b c 0 0).trans (planarCausalCoeff_zero_zero a b c)

/-- `planarCausalCoeffInt a b c k l` vanishes whenever $k < 0$. -/
lemma planarCausalCoeffInt_of_lt_zero_left (a b c : ℝ) {k : ℤ} (hk : k < 0) (l : ℤ) :
    planarCausalCoeffInt a b c k l = 0 := by
  rw [planarCausalCoeffInt_apply, ite_eq_right_iff]
  rintro ⟨hk0, _⟩
  omega

/-- `planarCausalCoeffInt a b c k l` vanishes whenever $l < 0$. -/
lemma planarCausalCoeffInt_of_lt_zero_right (a b c : ℝ) (k : ℤ) {l : ℤ} (hl : l < 0) :
    planarCausalCoeffInt a b c k l = 0 := by
  rw [planarCausalCoeffInt_apply, ite_eq_right_iff]
  rintro ⟨_, hl0⟩
  omega

/-! ### Unconditional polynomial recurrence for causal transfer coefficients -/

private lemma planarCausalCoeff_eq_sum_range_left (a b c : ℝ) (k l : ℕ) :
    planarCausalCoeff a b c k l =
      ∑ m ∈ Finset.range (k + 1),
        (Nat.choose k m : ℝ) * (Nat.choose l m : ℝ) *
          a ^ (k - m) * b ^ (l - m) * (a * b + c) ^ m := by
  rw [planarCausalCoeff_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left k l))) ?_
  intro m hm hnot
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmin : ¬ m < min k l + 1 := Finset.mem_range.not.mp hnot
  have hlm : l < m := by omega
  simp [Nat.choose_eq_zero_of_lt hlm]

private lemma planarCausalCoeff_succ_right_sub (a b c : ℝ) (k l : ℕ) :
    planarCausalCoeff a b c k (l + 1) - b * planarCausalCoeff a b c k l =
      ∑ m ∈ Finset.range k,
        (Nat.choose k (m + 1) : ℝ) * (Nat.choose l m : ℝ) *
          a ^ (k - (m + 1)) * b ^ (l - m) * (a * b + c) ^ (m + 1) := by
  rw [planarCausalCoeff_eq_sum_range_left a b c k (l + 1),
    planarCausalCoeff_eq_sum_range_left a b c k l,
    Finset.sum_range_succ', Finset.sum_range_succ', mul_add, Finset.mul_sum]
  have hzero :
      (Nat.choose k 0 : ℝ) * (Nat.choose (l + 1) 0 : ℝ) *
          a ^ (k - 0) * b ^ (l + 1 - 0) * (a * b + c) ^ 0 =
        b * ((Nat.choose k 0 : ℝ) * (Nat.choose l 0 : ℝ) *
          a ^ (k - 0) * b ^ (l - 0) * (a * b + c) ^ 0) := by
    simp [pow_succ']
    ring
  rw [hzero, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsub : l + 1 - (m + 1) = l - m := Nat.succ_sub_succ l m
  have hbpow :
      (Nat.choose l (m + 1) : ℝ) * b ^ (l - m) =
        (Nat.choose l (m + 1) : ℝ) * (b * b ^ (l - (m + 1))) := by
    by_cases hml : m + 1 ≤ l
    · have hexp : l - m = (l - (m + 1)) + 1 := by omega
      rw [hexp, pow_succ']
    · have hlt : l < m + 1 := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hsub, Nat.choose_succ_succ l m, Nat.cast_add]
  linear_combination
    (Nat.choose k (m + 1) : ℝ) * a ^ (k - (m + 1)) * (a * b + c) ^ (m + 1) * hbpow

/-- Interior polynomial recurrence
$\psi_{k+1, l+1} - a \psi_{k, l+1} - b \psi_{k+1, l} - c \psi_{k, l} = 0$
for all real parameters $a, b, c$ and all $k, l \in \mathbb{N}$. -/
theorem planarCausalCoeff_succ_succ_recurrence (a b c : ℝ) (k l : ℕ) :
    planarCausalCoeff a b c (k + 1) (l + 1) -
        a * planarCausalCoeff a b c k (l + 1) -
        b * planarCausalCoeff a b c (k + 1) l -
        c * planarCausalCoeff a b c k l = 0 := by
  have hstep := planarCausalCoeff_succ_right_sub a b c (k + 1) l
  have hprev := planarCausalCoeff_succ_right_sub a b c k l
  have hsplit :
      (∑ m ∈ Finset.range (k + 1),
        (Nat.choose (k + 1) (m + 1) : ℝ) * (Nat.choose l m : ℝ) *
          a ^ (k + 1 - (m + 1)) * b ^ (l - m) * (a * b + c) ^ (m + 1)) =
      (a * b + c) * planarCausalCoeff a b c k l +
        a * ∑ m ∈ Finset.range k,
          (Nat.choose k (m + 1) : ℝ) * (Nat.choose l m : ℝ) *
            a ^ (k - (m + 1)) * b ^ (l - m) * (a * b + c) ^ (m + 1) := by
    have hcongr :
        (∑ m ∈ Finset.range (k + 1),
          (Nat.choose (k + 1) (m + 1) : ℝ) * (Nat.choose l m : ℝ) *
            a ^ (k + 1 - (m + 1)) * b ^ (l - m) * (a * b + c) ^ (m + 1)) =
        (∑ m ∈ Finset.range (k + 1),
          (Nat.choose k m : ℝ) * (Nat.choose l m : ℝ) *
            a ^ (k - m) * b ^ (l - m) * (a * b + c) ^ (m + 1)) +
        ∑ m ∈ Finset.range (k + 1),
          (Nat.choose k (m + 1) : ℝ) * (Nat.choose l m : ℝ) *
            a ^ (k - m) * b ^ (l - m) * (a * b + c) ^ (m + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.succ_sub_succ k m, Nat.choose_succ_succ k m, Nat.cast_add]
      ring
    rw [hcongr]
    congr 1
    · rw [planarCausalCoeff_eq_sum_range_left a b c k l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ']
      ring
    · rw [Finset.sum_range_succ, Nat.choose_succ_self k, Nat.cast_zero, zero_mul, zero_mul,
        zero_mul, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp hm
      have hexp : k - m = (k - (m + 1)) + 1 := by omega
      rw [hexp, pow_succ']
      ring
  rw [hsplit, ← hprev] at hstep
  linear_combination hstep

/-- Unconditional impulse-response difference equation on $\mathbb{Z}^2$: for all real parameters
$a, b, c$ and all integers $k, l$,
$\psi_{k,l} - a \psi_{k-1,l} - b \psi_{k,l-1} - c \psi_{k-1,l-1}$ equals $1$ at $(0, 0)$ and $0$
elsewhere. -/
theorem planarCausalCoeffInt_recurrence (a b c : ℝ) (k l : ℤ) :
    planarCausalCoeffInt a b c k l -
        a * planarCausalCoeffInt a b c (k - 1) l -
        b * planarCausalCoeffInt a b c k (l - 1) -
        c * planarCausalCoeffInt a b c (k - 1) (l - 1) =
      if k = 0 ∧ l = 0 then 1 else 0 := by
  by_cases hk : 0 ≤ k
  · by_cases hl : 0 ≤ l
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = (n : ℤ) := ⟨l.toNat, by omega⟩
      rcases m with _ | m <;> rcases n with _ | n
      · simp only [Nat.cast_zero]
        rw [planarCausalCoeffInt_zero_zero,
          planarCausalCoeffInt_of_lt_zero_left a b c (by omega) 0,
          planarCausalCoeffInt_of_lt_zero_right a b c 0 (by omega),
          planarCausalCoeffInt_of_lt_zero_left a b c (by omega) ((0 : ℤ) - 1)]
        simp
      · simp only [Nat.cast_zero]
        have hsub : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
        rw [← Nat.cast_zero (R := ℤ), planarCausalCoeffInt_natCast, hsub,
          planarCausalCoeffInt_natCast, Nat.cast_zero,
          planarCausalCoeffInt_of_lt_zero_left a b c (by omega) ((n + 1 : ℕ) : ℤ),
          planarCausalCoeffInt_of_lt_zero_left a b c (by omega) (n : ℤ),
          planarCausalCoeff_zero_left, planarCausalCoeff_zero_left, pow_succ']
        rw [ite_eq_right (by omega)]
        ring
      · simp only [Nat.cast_zero]
        have hsub : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
        rw [← Nat.cast_zero (R := ℤ), planarCausalCoeffInt_natCast, hsub,
          planarCausalCoeffInt_natCast, Nat.cast_zero,
          planarCausalCoeffInt_of_lt_zero_right a b c ((m + 1 : ℕ) : ℤ) (by omega),
          planarCausalCoeffInt_of_lt_zero_right a b c (m : ℤ) (by omega),
          planarCausalCoeff_zero_right, planarCausalCoeff_zero_right, pow_succ']
        rw [ite_eq_right (by omega)]
        ring
      · have hsub1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
        have hsub2 : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
        rw [planarCausalCoeffInt_natCast, hsub1, hsub2,
          planarCausalCoeffInt_natCast, planarCausalCoeffInt_natCast,
          planarCausalCoeffInt_natCast]
        have hne : ¬ (((m + 1 : ℕ) : ℤ) = 0 ∧ ((n + 1 : ℕ) : ℤ) = 0) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        exact planarCausalCoeff_succ_succ_recurrence a b c m n
    · push Not at hl
      rw [planarCausalCoeffInt_of_lt_zero_right a b c k hl,
        planarCausalCoeffInt_of_lt_zero_right a b c (k - 1) hl,
        planarCausalCoeffInt_of_lt_zero_right a b c k (by omega),
        planarCausalCoeffInt_of_lt_zero_right a b c (k - 1) (by omega)]
      have hne : ¬ (k = 0 ∧ l = 0) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      ring
  · push Not at hk
    rw [planarCausalCoeffInt_of_lt_zero_left a b c hk l,
      planarCausalCoeffInt_of_lt_zero_left a b c (by omega) l,
      planarCausalCoeffInt_of_lt_zero_left a b c hk (l - 1),
      planarCausalCoeffInt_of_lt_zero_left a b c (by omega) (l - 1)]
    have hne : ¬ (k = 0 ∧ l = 0) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    ring

/-! ### Fourier transfer-coefficient identification and absolute summability -/

/-- Positivity of all four linear factors $f_1, f_2, f_3, f_4$ implies positivity of the planar
discriminant $D = f_1 f_2 f_3 f_4$. -/
theorem planarDiscriminant_pos_of_planarFactors_pos {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) :
    0 < planarDiscriminant a b c := by
  rw [planarDiscriminant_def]
  positivity

private lemma planarCharPoly_ne_zero_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (ν : ℝ × ℝ) :
    planarCharPoly a b c ν ≠ 0 :=
  planarDenom_eq_zero_iff.not.mp (planarDenom_pos_of_planarDiscriminant_pos hD ν).ne'

private lemma norm_add_cexp_lt_norm_one_sub_cexp_of_planarFactors_pos {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) (ν₁ : ℝ) :
    ‖(b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)‖ <
      ‖(1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)‖ := by
  have h12 : 0 < (1 - a - b - c) * (1 - a + b + c) := by
    simpa only [planarFactor1_apply, planarFactor2_apply] using mul_pos hf₁ hf₂
  have h34 : 0 < (1 + a - b + c) * (1 + a + b - c) := by
    simpa only [planarFactor3_apply, planarFactor4_apply] using mul_pos hf₃ hf₄
  have hcos_lo : -1 ≤ Real.cos (2 * Real.pi * ν₁) := Real.neg_one_le_cos _
  have hcos_hi : Real.cos (2 * Real.pi * ν₁) ≤ 1 := Real.cos_le_one _
  have hexp (θ : ℝ) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) =
        (Real.cos (2 * Real.pi * θ) : ℂ) + (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsqL :
      ‖(b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)‖ ^ 2 =
        b ^ 2 + 2 * b * c * Real.cos (2 * Real.pi * ν₁) + c ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hexp ν₁]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    linear_combination c ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * ν₁)
  have hsqR :
      ‖(1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)‖ ^ 2 =
        1 - 2 * a * Real.cos (2 * Real.pi * ν₁) + a ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hexp ν₁]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.add_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im]
    linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * ν₁)
  have hlt_sq :
      ‖(b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)‖ ^ 2 <
        ‖(1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)‖ ^ 2 := by
    rw [hsqL, hsqR]
    have hcomb :
        1 - 2 * a * Real.cos (2 * Real.pi * ν₁) + a ^ 2 -
          (b ^ 2 + 2 * b * c * Real.cos (2 * Real.pi * ν₁) + c ^ 2) =
        (1 + Real.cos (2 * Real.pi * ν₁)) / 2 * ((1 - a - b - c) * (1 - a + b + c)) +
          (1 - Real.cos (2 * Real.pi * ν₁)) / 2 * ((1 + a - b + c) * (1 + a + b - c)) := by
      ring
    have hw1 : 0 ≤ (1 + Real.cos (2 * Real.pi * ν₁)) / 2 := by linarith
    have hw2 : 0 ≤ (1 - Real.cos (2 * Real.pi * ν₁)) / 2 := by linarith
    rcases eq_or_lt_of_le hw1 with hw1_0 | hw1_pos
    · have hw2_pos : 0 < (1 - Real.cos (2 * Real.pi * ν₁)) / 2 := by linarith
      have hpos : 0 < (1 - Real.cos (2 * Real.pi * ν₁)) / 2 *
          ((1 + a - b + c) * (1 + a + b - c)) := mul_pos hw2_pos h34
      linarith [mul_nonneg hw1 h12.le]
    · have hpos : 0 < (1 + Real.cos (2 * Real.pi * ν₁)) / 2 *
          ((1 - a - b - c) * (1 - a + b + c)) := mul_pos hw1_pos h12
      linarith [mul_nonneg hw2 h34.le]
  nlinarith [norm_nonneg ((b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)),
    norm_nonneg ((1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁))]

private lemma planarTransferCoeff_swap {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (k l : ℤ) :
    planarTransferCoeff a b c k l = planarTransferCoeff b a c l k := by
  have hF : Continuous (fun q : ℝ × ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (k * q.1 + l * q.2)) /
        planarCharPoly a b c q) :=
    Continuous.div (by fun_prop) (continuous_planarCharPoly a b c)
      (planarCharPoly_ne_zero_of_planarDiscriminant_pos hD)
  have hswap :
      (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
          planarCharPoly a b c (ν₁, ν₂)) =
      ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
          planarCharPoly a b c (ν₁, ν₂) :=
    intervalIntegral_intervalIntegral_swap
      ((hF.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
  rw [planarTransferCoeff_apply, planarTransferCoeff_apply, hswap]
  congr 1
  refine intervalIntegral.integral_congr fun ν₂ _ ↦
    intervalIntegral.integral_congr fun ν₁ _ ↦ ?_
  congr 1
  · congr 1
    ring
  · simp only [planarCharPoly_apply]
    rw [show (ν₁ : ℂ) + (ν₂ : ℂ) = (ν₂ : ℂ) + (ν₁ : ℂ) by ring]
    ring

private lemma inner_integral_planarCharPoly_inv {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) (ν₁ : ℝ) (l : ℤ) :
    (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * (-l : ℤ) * ν₂) /
        planarCharPoly a b c (ν₁, ν₂)) =
      if 0 ≤ l then
        ((b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)) ^ l.toNat /
          ((1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)) ^ (l.toNat + 1)
      else 0 := by
  set A : ℂ := 1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)
  set B : ℂ := (b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)
  have hBA : ‖B‖ < ‖A‖ :=
    norm_add_cexp_lt_norm_one_sub_cexp_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄ ν₁
  have hA_ne : A ≠ 0 := fun h0 ↦ not_lt_of_ge (norm_nonneg B) (by simpa [h0] using hBA)
  have hchar (ν₂ : ℝ) :
      planarCharPoly a b c (ν₁, ν₂) = A - B * Complex.exp (2 * Real.pi * Complex.I * ν₂) := by
    dsimp only [A, B]
    rw [planarCharPoly_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((ν₁ : ℂ) + (ν₂ : ℂ)) =
      2 * Real.pi * Complex.I * ν₁ + 2 * Real.pi * Complex.I * ν₂ by ring, Complex.exp_add]
    ring
  simp_rw [hchar]
  rw [integral_exp_div_sub_mul_exp hBA.ne' (-l)]
  by_cases hl : 0 ≤ l
  · obtain ⟨n₂, rfl⟩ : ∃ n₂ : ℕ, l = (n₂ : ℤ) := ⟨l.toNat, by omega⟩
    have hneg : (-(n₂ : ℤ)) ≤ 0 := by omega
    simp only [hl, hneg, hBA, ↓reduceIte, neg_neg, Int.toNat_natCast, zpow_natCast]
    have hexp : -(n₂ : ℤ) - 1 = -(((n₂ + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_neg, zpow_natCast, inv_mul_eq_div]
  · have hneg : ¬ (-l ≤ 0) := by omega
    simp [hl, hneg, hBA]

/-- When $f_1, f_2, f_3, f_4 > 0$, the Fourier transfer coefficient $\psi_{k,l}$ vanishes for
every $l < 0$. -/
theorem planarTransferCoeff_eq_zero_of_lt_zero_right {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (k : ℤ) {l : ℤ} (hl : l < 0) :
    planarTransferCoeff a b c k l = 0 := by
  apply Complex.ofReal_inj.mp
  rw [ofReal_planarTransferCoeff_eq_integral, Complex.ofReal_zero]
  have hcongr (ν₁ : ℝ) :
      (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
          planarCharPoly a b c (ν₁, ν₂)) =
      Complex.exp (-2 * Real.pi * Complex.I * k * ν₁) *
        ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (-l : ℤ) * ν₂) /
            planarCharPoly a b c (ν₁, ν₂) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
    rw [← mul_div_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hcongr, inner_integral_planarCharPoly_inv hf₁ hf₂ hf₃ hf₄ _ l]
  have hnot : ¬ (0 ≤ l) := by omega
  simp [hnot]

/-- When $f_1, f_2, f_3, f_4 > 0$, the Fourier transfer coefficient $\psi_{k,l}$ vanishes for
every $k < 0$. -/
theorem planarTransferCoeff_eq_zero_of_lt_zero_left {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    {k : ℤ} (hk : k < 0) (l : ℤ) :
    planarTransferCoeff a b c k l = 0 := by
  have hD := planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  have hf₁' : 0 < planarFactor1 b a c := by
    simp only [planarFactor1_apply] at hf₁ ⊢; linarith
  have hf₂' : 0 < planarFactor2 b a c := by
    simp only [planarFactor2_apply, planarFactor3_apply] at hf₃ ⊢; linarith
  have hf₃' : 0 < planarFactor3 b a c := by
    simp only [planarFactor3_apply, planarFactor2_apply] at hf₂ ⊢; linarith
  have hf₄' : 0 < planarFactor4 b a c := by
    simp only [planarFactor4_apply] at hf₄ ⊢; linarith
  rw [planarTransferCoeff_swap hD k l]
  exact planarTransferCoeff_eq_zero_of_lt_zero_right hf₁' hf₂' hf₃' hf₄' l hk

/-- When $f_1, f_2, f_3, f_4 > 0$, the Fourier transfer coefficient
`planarTransferCoeff a b c k l` coincides with the explicit binomial sum
`planarCausalCoeff a b c k l` for all $k, l \in \mathbb{N}$. -/
theorem planarTransferCoeff_eq_planarCausalCoeff {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) (k l : ℕ) :
    planarTransferCoeff a b c k l = planarCausalCoeff a b c k l := by
  apply Complex.ofReal_inj.mp
  rw [ofReal_planarTransferCoeff_eq_integral]
  have hcongr (ν₁ : ℝ) :
      (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℤ) * ν₁ + (l : ℤ) * ν₂)) /
          planarCharPoly a b c (ν₁, ν₂)) =
      ((b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)) ^ l *
        Complex.exp (-2 * Real.pi * Complex.I * k * ν₁) /
        (1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)) ^ (l + 1) := by
    have hpull :
        (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (-2 * Real.pi * Complex.I * ((k : ℤ) * ν₁ + (l : ℤ) * ν₂)) /
            planarCharPoly a b c (ν₁, ν₂)) =
        Complex.exp (-2 * Real.pi * Complex.I * k * ν₁) *
          ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (2 * Real.pi * Complex.I * (-(l : ℤ) : ℤ) * ν₂) /
              planarCharPoly a b c (ν₁, ν₂) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
      rw [← mul_div_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hpull, inner_integral_planarCharPoly_inv hf₁ hf₂ hf₃ hf₄ ν₁ (l : ℤ)]
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    ring
  simp_rw [hcongr]
  have h1 : 0 < 1 - b - a - c := by simp only [planarFactor1_apply] at hf₁; linarith
  have h2 : 0 < 1 - b + a + c := by simp only [planarFactor3_apply] at hf₃; linarith
  have h3 : 0 < 1 + b - a + c := by simp only [planarFactor2_apply] at hf₂; linarith
  have h4 : 0 < 1 + b + a - c := by simp only [planarFactor4_apply] at hf₄; linarith
  rw [integral_add_mul_exp_pow_mul_exp_div_one_sub_mul_exp_pow h1 h2 h3 h4 l k,
    planarCausalCoeff_apply, min_comm l k]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- When $f_1, f_2, f_3, f_4 > 0$, `planarTransferCoeff a b c k l` equals the zero-extended causal
transfer coefficient `planarCausalCoeffInt a b c k l` for all $(k, l) \in \mathbb{Z}^2$. -/
theorem planarTransferCoeff_eq_planarCausalCoeffInt {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) (k l : ℤ) :
    planarTransferCoeff a b c k l = planarCausalCoeffInt a b c k l := by
  by_cases hk : 0 ≤ k
  · by_cases hl : 0 ≤ l
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = (n : ℤ) := ⟨l.toNat, by omega⟩
      rw [planarCausalCoeffInt_natCast]
      exact planarTransferCoeff_eq_planarCausalCoeff hf₁ hf₂ hf₃ hf₄ m n
    · push Not at hl
      rw [planarTransferCoeff_eq_zero_of_lt_zero_right hf₁ hf₂ hf₃ hf₄ k hl,
        planarCausalCoeffInt_of_lt_zero_right a b c k hl]
  · push Not at hk
    rw [planarTransferCoeff_eq_zero_of_lt_zero_left hf₁ hf₂ hf₃ hf₄ hk l,
      planarCausalCoeffInt_of_lt_zero_left a b c hk l]

/-- When $D > 0$, the Fourier transfer coefficients $\psi_{k,l}$ satisfy the impulse-response
difference equation on $\mathbb{Z}^2$. -/
theorem planarTransferCoeff_recurrence_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (k l : ℤ) :
    planarTransferCoeff a b c k l -
        a * planarTransferCoeff a b c (k - 1) l -
        b * planarTransferCoeff a b c k (l - 1) -
        c * planarTransferCoeff a b c (k - 1) (l - 1) =
      if k = 0 ∧ l = 0 then 1 else 0 := by
  have hne := planarCharPoly_ne_zero_of_planarDiscriminant_pos hD
  apply Complex.ofReal_inj.mp
  push_cast
  simp only [ofReal_planarTransferCoeff_eq_integral]
  let G (r s : ℤ) (ν₁ ν₂ : ℝ) : ℂ :=
    Complex.exp (-2 * Real.pi * Complex.I * (r * ν₁ + s * ν₂)) / planarCharPoly a b c (ν₁, ν₂)
  have hG_cont (r s : ℤ) : Continuous (Function.uncurry (G r s)) := by
    refine Continuous.div ?_ (continuous_planarCharPoly a b c) hne
    change Continuous fun q : ℝ × ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (r * q.1 + s * q.2))
    fun_prop
  have hG_inner (r s : ℤ) (ν₁ : ℝ) :
      IntervalIntegrable (G r s ν₁) volume (-1 / 2) (1 / 2) :=
    ((hG_cont r s).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hG_outer (r s : ℤ) :
      IntervalIntegrable (fun ν₁ : ℝ ↦ ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), G r s ν₁ ν₂)
        volume (-1 / 2) (1 / 2) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hG_cont r s) (-1 / 2) (1 / 2)).intervalIntegrable _ _
  change (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), G k l ν₁ ν₂) -
      (a : ℂ) * (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), G (k - 1) l ν₁ ν₂) -
      (b : ℂ) * (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), G k (l - 1) ν₁ ν₂) -
      (c : ℂ) * (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
        ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), G (k - 1) (l - 1) ν₁ ν₂) = _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_sub (hG_outer k l) ((hG_outer (k - 1) l).const_mul _),
    ← intervalIntegral.integral_sub
      ((hG_outer k l).sub ((hG_outer (k - 1) l).const_mul _))
      ((hG_outer k (l - 1)).const_mul _),
    ← intervalIntegral.integral_sub
      (((hG_outer k l).sub ((hG_outer (k - 1) l).const_mul _)).sub
        ((hG_outer k (l - 1)).const_mul _))
      ((hG_outer (k - 1) (l - 1)).const_mul _)]
  have hpt_inner (ν₁ : ℝ) :
      (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), G k l ν₁ ν₂) -
        (a : ℂ) * (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), G (k - 1) l ν₁ ν₂) -
        (b : ℂ) * (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), G k (l - 1) ν₁ ν₂) -
        (c : ℂ) * (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), G (k - 1) (l - 1) ν₁ ν₂) =
      Complex.exp (-2 * Real.pi * Complex.I * k * ν₁) *
        ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * l * ν₂) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub (hG_inner k l ν₁) ((hG_inner (k - 1) l ν₁).const_mul _),
      ← intervalIntegral.integral_sub
        ((hG_inner k l ν₁).sub ((hG_inner (k - 1) l ν₁).const_mul _))
        ((hG_inner k (l - 1) ν₁).const_mul _),
      ← intervalIntegral.integral_sub
        (((hG_inner k l ν₁).sub ((hG_inner (k - 1) l ν₁).const_mul _)).sub
          ((hG_inner k (l - 1) ν₁).const_mul _))
        ((hG_inner (k - 1) (l - 1) ν₁).const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
    dsimp only [G]
    have he1 :
        Complex.exp (-2 * Real.pi * Complex.I * ((k - 1 : ℤ) * ν₁ + l * ν₂)) =
          Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) *
            Complex.exp (2 * Real.pi * Complex.I * ν₁) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 :
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + (l - 1 : ℤ) * ν₂)) =
          Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) *
            Complex.exp (2 * Real.pi * Complex.I * ν₂) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he3 :
        Complex.exp (-2 * Real.pi * Complex.I * ((k - 1 : ℤ) * ν₁ + (l - 1 : ℤ) * ν₂)) =
          Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) *
            Complex.exp (2 * Real.pi * Complex.I * (ν₁ + ν₂)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he0 :
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) =
          Complex.exp (-2 * Real.pi * Complex.I * k * ν₁) *
            Complex.exp (-2 * Real.pi * Complex.I * l * ν₂) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hg := hne (ν₁, ν₂)
    rw [he1, he2, he3]
    have hnum :
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) -
          (a : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) *
            Complex.exp (2 * Real.pi * Complex.I * ν₁)) -
          (b : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) *
            Complex.exp (2 * Real.pi * Complex.I * ν₂)) -
          (c : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) *
            Complex.exp (2 * Real.pi * Complex.I * (ν₁ + ν₂))) =
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) *
          planarCharPoly a b c (ν₁, ν₂) := by
      rw [planarCharPoly_apply]
      ring
    calc G k l ν₁ ν₂ - (a : ℂ) * _ - (b : ℂ) * _ - (c : ℂ) * _
        = (Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) *
            planarCharPoly a b c (ν₁, ν₂)) / planarCharPoly a b c (ν₁, ν₂) := by
          dsimp only [G]
          rw [← hnum]
          ring
      _ = Complex.exp (-2 * Real.pi * Complex.I * k * ν₁) *
            Complex.exp (-2 * Real.pi * Complex.I * l * ν₂) := by
          rw [mul_div_cancel_right₀ _ hg, he0]
  have hint_cexp (n : ℤ) :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * n * x)) =
        if n = 0 then 1 else 0 := by
    split_ifs with hn
    · subst hn; simp; norm_num
    · have hc : (-2 * Real.pi * Complex.I * n : ℂ) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero)
          (Int.cast_ne_zero.mpr hn)
      have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt
            (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * n * t) /
              (-2 * Real.pi * Complex.I * n))
            (Complex.exp (-2 * Real.pi * Complex.I * n * x)) x := fun x _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ (-2 * Real.pi * Complex.I * n : ℂ) * t)
            (-2 * Real.pi * Complex.I * n) x := by
          simpa [mul_one] using ((hasDerivAt_id x).ofReal_comp).const_mul
            (-2 * Real.pi * Complex.I * n : ℂ)
        exact (hlin.cexp.div_const (-2 * Real.pi * Complex.I * n)).congr_deriv
          (mul_div_cancel_right₀ _ hc)
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * n * t)) volume (-1 / 2) (1 / 2) :=
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * n * t)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hend :
          Complex.exp (-2 * Real.pi * Complex.I * n * ((1 / 2 : ℝ) : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * n * ((-1 / 2 : ℝ) : ℂ)) := by
        have hsplit :
            (-2 * Real.pi * Complex.I * n * ((1 / 2 : ℝ) : ℂ)) =
              (-2 * Real.pi * Complex.I * n * ((-1 / 2 : ℝ) : ℂ)) +
                ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hend, sub_self]
  simp_rw [hpt_inner, intervalIntegral.integral_mul_const, hint_cexp]
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk, hl]

/-- Under $f_1, f_2, f_3, f_4 > 0$, the zero-extended causal transfer coefficients satisfy the
impulse-response difference equation on $\mathbb{Z}^2$. -/
theorem planarCausalCoeffInt_recurrence_of_planarFactors_pos {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) (k l : ℤ) :
    planarCausalCoeffInt a b c k l -
        a * planarCausalCoeffInt a b c (k - 1) l -
        b * planarCausalCoeffInt a b c k (l - 1) -
        c * planarCausalCoeffInt a b c (k - 1) (l - 1) =
      if k = 0 ∧ l = 0 then 1 else 0 := by
  simp_rw [← planarTransferCoeff_eq_planarCausalCoeffInt hf₁ hf₂ hf₃ hf₄]
  exact planarTransferCoeff_recurrence_of_planarDiscriminant_pos
    (planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄) k l

/-- When $D > 0$, the Fourier transfer coefficients `planarTransferCoeff a b c` are absolutely
summable over $\mathbb{Z}^2$. -/
theorem summable_abs_planarTransferCoeff_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    Summable (fun p : ℤ × ℤ ↦ |planarTransferCoeff a b c p.1 p.2|) := by
  let f : ℝ → ℝ → ℂ := fun ν₁ ν₂ ↦ (planarCharPoly a b c (ν₁, ν₂))⁻¹
  have hper₁ (x y : ℝ) : f (x + 1) y = f x y :=
    congrArg Inv.inv (planarCharPoly_add_one_fst a b c (x, y))
  have hper₂ (x y : ℝ) : f x (y + 1) = f x y :=
    congrArg Inv.inv (planarCharPoly_add_one_snd a b c (x, y))
  have hcd_poly : ContDiff ℝ 2 (planarCharPoly a b c) := by
    have hEq : planarCharPoly a b c = fun ν : ℝ × ℝ ↦
        1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * Complex.ofRealCLM ν.1) -
          (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * Complex.ofRealCLM ν.2) -
          (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
            (Complex.ofRealCLM ν.1 + Complex.ofRealCLM ν.2)) := by
      ext ν; simp [planarCharPoly_apply]
    rw [hEq]
    fun_prop
  have hcd_inv : ContDiff ℝ 2 (Function.uncurry f) :=
    hcd_poly.inv (planarCharPoly_ne_zero_of_planarDiscriminant_pos hD)
  have hsum := summable_norm_biperiodic_fourierCoeff_symm_of_contDiff hper₁ hper₂ hcd_inv
  have hneg := (Equiv.neg (ℤ × ℤ)).summable_iff.mpr hsum
  refine hneg.congr fun p ↦ ?_
  change ‖∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * ((-p.1 : ℤ) * x + (-p.2 : ℤ) * y)) *
        (planarCharPoly a b c (x, y))⁻¹‖ =
    |planarTransferCoeff a b c p.1 p.2|
  have hint :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * ((-p.1 : ℤ) * x + (-p.2 : ℤ) * y)) *
          (planarCharPoly a b c (x, y))⁻¹) =
      ((planarTransferCoeff a b c p.1 p.2 : ℝ) : ℂ) := by
    rw [ofReal_planarTransferCoeff_eq_integral]
    refine intervalIntegral.integral_congr fun x _ ↦
      intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [div_eq_mul_inv]
    congr 2
    push_cast
    ring
  rw [hint, Complex.norm_real, Real.norm_eq_abs]

/-- When $f_1, f_2, f_3, f_4 > 0$, the causal transfer coefficients `planarCausalCoeff a b c` are
absolutely summable over $\mathbb{N}^2$. -/
theorem summable_abs_planarCausalCoeff {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) :
    Summable (fun p : ℕ × ℕ ↦ |planarCausalCoeff a b c p.1 p.2|) := by
  have hD := planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ))) :=
    fun p q h ↦ Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Int.ofNat.inj (Prod.mk.inj h).2)
  have hcomp := (summable_abs_planarTransferCoeff_of_planarDiscriminant_pos hD).comp_injective hinj
  refine hcomp.congr fun p ↦ ?_
  dsimp only [Function.comp_def]
  rw [planarTransferCoeff_eq_planarCausalCoeff hf₁ hf₂ hf₃ hf₄ p.1 p.2]

/-! ### Explicit quadrant initial/boundary-value solution and BIBO stability -/

/-- Explicit quadrant initial/boundary-value solution formula
$$x_{i,j}^{\mathrm{RHS}} = \psi_{i,j} x_{0,0}
  + \sum_{k=0}^{i-1} \psi_{k,j} (x_{i-k, 0} - a x_{i-k-1, 0})
  + \sum_{l=0}^{j-1} \psi_{i,l} (x_{0, j-l} - b x_{0, j-l-1})
  + \sum_{k=0}^{i-1} \sum_{l=0}^{j-1} \psi_{k,l} v_{i-k, j-l}$$
for the deterministic planar recurrence on $\mathbb{N}^2$. -/
def planarQuadrantSol (a b c : ℝ) (x v : ℕ × ℕ → ℝ) (i j : ℕ) : ℝ :=
  planarCausalCoeff a b c i j * x (0, 0) +
    (∑ k ∈ Finset.range i, planarCausalCoeff a b c k j * (x (i - k, 0) - a * x (i - k - 1, 0))) +
    (∑ l ∈ Finset.range j, planarCausalCoeff a b c i l * (x (0, j - l) - b * x (0, j - l - 1))) +
    ∑ k ∈ Finset.range i, ∑ l ∈ Finset.range j, planarCausalCoeff a b c k l * v (i - k, j - l)

lemma planarQuadrantSol_def (a b c : ℝ) (x v : ℕ × ℕ → ℝ) :
    planarQuadrantSol a b c x v = fun i j ↦
      planarCausalCoeff a b c i j * x (0, 0) +
        (∑ k ∈ Finset.range i,
          planarCausalCoeff a b c k j * (x (i - k, 0) - a * x (i - k - 1, 0))) +
        (∑ l ∈ Finset.range j,
          planarCausalCoeff a b c i l * (x (0, j - l) - b * x (0, j - l - 1))) +
        ∑ k ∈ Finset.range i, ∑ l ∈ Finset.range j,
          planarCausalCoeff a b c k l * v (i - k, j - l) := by rfl

@[simp, grind =]
lemma planarQuadrantSol_apply (a b c : ℝ) (x v : ℕ × ℕ → ℝ) (i j : ℕ) :
    planarQuadrantSol a b c x v i j =
      planarCausalCoeff a b c i j * x (0, 0) +
        (∑ k ∈ Finset.range i,
          planarCausalCoeff a b c k j * (x (i - k, 0) - a * x (i - k - 1, 0))) +
        (∑ l ∈ Finset.range j,
          planarCausalCoeff a b c i l * (x (0, j - l) - b * x (0, j - l - 1))) +
        ∑ k ∈ Finset.range i, ∑ l ∈ Finset.range j,
          planarCausalCoeff a b c k l * v (i - k, j - l) := by rfl

private def planarExtForcing (a b : ℝ) (x v : ℕ × ℕ → ℝ) : ℕ × ℕ → ℝ
  | (0, 0) => x (0, 0)
  | (r + 1, 0) => x (r + 1, 0) - a * x (r, 0)
  | (0, s + 1) => x (0, s + 1) - b * x (0, s)
  | (r + 1, s + 1) => v (r + 1, s + 1)

private lemma planarQuadrantSol_eq_sum_ext (a b c : ℝ) (x v : ℕ × ℕ → ℝ) (i j : ℕ) :
    planarQuadrantSol a b c x v i j =
      ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
        planarCausalCoeff a b c k l * planarExtForcing a b x v (i - k, j - l) := by
  rw [planarQuadrantSol_apply, Finset.sum_range_succ]
  have htop :
      (∑ l ∈ Finset.range (j + 1),
        planarCausalCoeff a b c i l * planarExtForcing a b x v (i - i, j - l)) =
      (∑ l ∈ Finset.range j,
        planarCausalCoeff a b c i l * (x (0, j - l) - b * x (0, j - l - 1))) +
      planarCausalCoeff a b c i j * x (0, 0) := by
    rw [Nat.sub_self, Finset.sum_range_succ, Nat.sub_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlj : l < j := Finset.mem_range.mp hl
    have hsub : j - l = (j - l - 1) + 1 := by omega
    rw [hsub]
    rfl
  have hmid :
      (∑ k ∈ Finset.range i, ∑ l ∈ Finset.range (j + 1),
        planarCausalCoeff a b c k l * planarExtForcing a b x v (i - k, j - l)) =
      (∑ k ∈ Finset.range i, ∑ l ∈ Finset.range j,
        planarCausalCoeff a b c k l * v (i - k, j - l)) +
      ∑ k ∈ Finset.range i,
        planarCausalCoeff a b c k j * (x (i - k, 0) - a * x (i - k - 1, 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k < i := Finset.mem_range.mp hk
    have hsubk : i - k = (i - k - 1) + 1 := by omega
    rw [Finset.sum_range_succ, Nat.sub_self]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlj : l < j := Finset.mem_range.mp hl
      have hsubl : j - l = (j - l - 1) + 1 := by omega
      rw [hsubk, hsubl]
      rfl
    · rw [hsubk]
      rfl
  rw [htop, hmid]
  ring

/-- At the origin $(0, 0)$, `planarQuadrantSol` recovers the initial value $x_{0,0}$. -/
@[grind =]
theorem planarQuadrantSol_zero_zero (a b c : ℝ) (x v : ℕ × ℕ → ℝ) :
    planarQuadrantSol a b c x v 0 0 = x (0, 0) := by
  simp [planarQuadrantSol_apply]

/-- Along the horizontal boundary $j = 0$, `planarQuadrantSol` recovers $x_{i,0}$ for every
$i \in \mathbb{N}$. -/
theorem planarQuadrantSol_zero_right (a b c : ℝ) (x v : ℕ × ℕ → ℝ) (i : ℕ) :
    planarQuadrantSol a b c x v i 0 = x (i, 0) := by
  have hform (n : ℕ) :
      planarQuadrantSol a b c x v n 0 =
        a ^ n * x (0, 0) +
          ∑ k ∈ Finset.range n, a ^ k * (x (n - k, 0) - a * x (n - k - 1, 0)) := by
    rw [planarQuadrantSol_apply, planarCausalCoeff_zero_right]
    simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [planarCausalCoeff_zero_right]
  rw [hform i]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
    have hshift :
        (∑ k ∈ Finset.range i,
          a ^ (k + 1) * (x (i + 1 - (k + 1), 0) - a * x (i + 1 - (k + 1) - 1, 0))) =
        a * ∑ k ∈ Finset.range i, a ^ k * (x (i - k, 0) - a * x (i - k - 1, 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ, pow_succ']
      ring
    rw [hshift, pow_succ']
    linear_combination a * ih

/-- Along the vertical boundary $i = 0$, `planarQuadrantSol` recovers $x_{0,j}$ for every
$j \in \mathbb{N}$. -/
theorem planarQuadrantSol_zero_left (a b c : ℝ) (x v : ℕ × ℕ → ℝ) (j : ℕ) :
    planarQuadrantSol a b c x v 0 j = x (0, j) := by
  have hform (n : ℕ) :
      planarQuadrantSol a b c x v 0 n =
        b ^ n * x (0, 0) +
          ∑ l ∈ Finset.range n, b ^ l * (x (0, n - l) - b * x (0, n - l - 1)) := by
    rw [planarQuadrantSol_apply, planarCausalCoeff_zero_left]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [planarCausalCoeff_zero_left]
  rw [hform j]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
    have hshift :
        (∑ l ∈ Finset.range j,
          b ^ (l + 1) * (x (0, j + 1 - (l + 1)) - b * x (0, j + 1 - (l + 1) - 1))) =
        b * ∑ l ∈ Finset.range j, b ^ l * (x (0, j - l) - b * x (0, j - l - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Nat.succ_sub_succ, pow_succ']
      ring
    rw [hshift, pow_succ']
    linear_combination b * ih

/-- `planarQuadrantSol a b c x v` satisfies the inhomogeneous planar recurrence on the positive
quadrant for all real parameters $a, b, c$. -/
theorem planarQuadrantSol_recurrence (a b c : ℝ) (x v : ℕ × ℕ → ℝ) (i j : ℕ) :
    planarQuadrantSol a b c x v (i + 1) (j + 1) =
      a * planarQuadrantSol a b c x v i (j + 1) +
        b * planarQuadrantSol a b c x v (i + 1) j +
        c * planarQuadrantSol a b c x v i j +
        v (i + 1, j + 1) := by
  set w := planarExtForcing a b x v
  have h00 :
      planarQuadrantSol a b c x v (i + 1) (j + 1) =
        ∑ k ∈ Finset.range (i + 2), ∑ l ∈ Finset.range (j + 2),
          planarCausalCoeffInt a b c k l * w (i + 1 - k, j + 1 - l) := by
    rw [planarQuadrantSol_eq_sum_ext]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [planarCausalCoeffInt_natCast]
  have h10 :
      a * planarQuadrantSol a b c x v i (j + 1) =
        ∑ k ∈ Finset.range (i + 2), ∑ l ∈ Finset.range (j + 2),
          (a * planarCausalCoeffInt a b c ((k : ℤ) - 1) l) * w (i + 1 - k, j + 1 - l) := by
    rw [Finset.sum_range_succ']
    have hz :
        (∑ l ∈ Finset.range (j + 2),
          (a * planarCausalCoeffInt a b c (((0 : ℕ) : ℤ) - 1) l) *
            w (i + 1 - 0, j + 1 - l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [planarCausalCoeffInt_of_lt_zero_left a b c (by omega) l]; ring
    rw [hz, add_zero, planarQuadrantSol_eq_sum_ext, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hksub : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    rw [hksub, planarCausalCoeffInt_natCast, Nat.succ_sub_succ]
    ring
  have h01 :
      b * planarQuadrantSol a b c x v (i + 1) j =
        ∑ k ∈ Finset.range (i + 2), ∑ l ∈ Finset.range (j + 2),
          (b * planarCausalCoeffInt a b c k ((l : ℤ) - 1)) * w (i + 1 - k, j + 1 - l) := by
    rw [planarQuadrantSol_eq_sum_ext, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    symm
    rw [Finset.sum_range_succ',
      planarCausalCoeffInt_of_lt_zero_right a b c (k : ℤ) (by omega : ((0 : ℕ) : ℤ) - 1 < 0),
      mul_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlsub : (((l + 1 : ℕ) : ℤ) - 1) = (l : ℤ) := by omega
    rw [hlsub, planarCausalCoeffInt_natCast, Nat.succ_sub_succ]
    ring
  have h11 :
      c * planarQuadrantSol a b c x v i j =
        ∑ k ∈ Finset.range (i + 2), ∑ l ∈ Finset.range (j + 2),
          (c * planarCausalCoeffInt a b c ((k : ℤ) - 1) ((l : ℤ) - 1)) *
            w (i + 1 - k, j + 1 - l) := by
    rw [Finset.sum_range_succ']
    have hz :
        (∑ l ∈ Finset.range (j + 2),
          (c * planarCausalCoeffInt a b c (((0 : ℕ) : ℤ) - 1) ((l : ℤ) - 1)) *
            w (i + 1 - 0, j + 1 - l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [planarCausalCoeffInt_of_lt_zero_left a b c (by omega) ((l : ℤ) - 1)]; ring
    rw [hz, add_zero, planarQuadrantSol_eq_sum_ext, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    symm
    rw [Finset.sum_range_succ',
      planarCausalCoeffInt_of_lt_zero_right a b c (((k + 1 : ℕ) : ℤ) - 1)
        (by omega : ((0 : ℕ) : ℤ) - 1 < 0),
      mul_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hksub : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    have hlsub : (((l + 1 : ℕ) : ℤ) - 1) = (l : ℤ) := by omega
    rw [hksub, hlsub, planarCausalCoeffInt_natCast, Nat.succ_sub_succ, Nat.succ_sub_succ]
    ring
  suffices hdiff :
      planarQuadrantSol a b c x v (i + 1) (j + 1) -
        a * planarQuadrantSol a b c x v i (j + 1) -
        b * planarQuadrantSol a b c x v (i + 1) j -
        c * planarQuadrantSol a b c x v i j = v (i + 1, j + 1) by
    linarith
  rw [h00, h10, h01, h11, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  have hcomb :
      (∑ k ∈ Finset.range (i + 2),
        (((∑ l ∈ Finset.range (j + 2),
            planarCausalCoeffInt a b c k l * w (i + 1 - k, j + 1 - l)) -
          ∑ l ∈ Finset.range (j + 2),
            (a * planarCausalCoeffInt a b c ((k : ℤ) - 1) l) * w (i + 1 - k, j + 1 - l)) -
          ∑ l ∈ Finset.range (j + 2),
            (b * planarCausalCoeffInt a b c k ((l : ℤ) - 1)) * w (i + 1 - k, j + 1 - l) -
          ∑ l ∈ Finset.range (j + 2),
            (c * planarCausalCoeffInt a b c ((k : ℤ) - 1) ((l : ℤ) - 1)) *
              w (i + 1 - k, j + 1 - l))) =
      ∑ k ∈ Finset.range (i + 2), ∑ l ∈ Finset.range (j + 2),
        (if (k : ℤ) = 0 ∧ (l : ℤ) = 0 then (1 : ℝ) else 0) * w (i + 1 - k, j + 1 - l) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← planarCausalCoeffInt_recurrence a b c k l]
    ring
  rw [hcomb, Finset.sum_range_succ']
  have htail :
      (∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 2),
        (if ((k + 1 : ℕ) : ℤ) = 0 ∧ (l : ℤ) = 0 then (1 : ℝ) else 0) *
          w (i + 1 - (k + 1), j + 1 - l)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      have hne : ¬ (((k + 1 : ℕ) : ℤ) = 0 ∧ (l : ℤ) = 0) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul]
  rw [htail, zero_add, Finset.sum_range_succ']
  have hltail :
      (∑ l ∈ Finset.range (j + 1),
        (if ((0 : ℕ) : ℤ) = 0 ∧ ((l + 1 : ℕ) : ℤ) = 0 then (1 : ℝ) else 0) *
          w (i + 1 - 0, j + 1 - (l + 1))) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      have hne : ¬ (((0 : ℕ) : ℤ) = 0 ∧ ((l + 1 : ℕ) : ℤ) = 0) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul]
  rw [hltail, zero_add]
  simp [w, planarExtForcing]

/-- Explicit solution formula for the deterministic planar recurrence on $\mathbb{N}^2$: any array
$x : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ satisfying
$x_{i,j} = a x_{i-1,j} + b x_{i,j-1} + c x_{i-1,j-1} + v_{i,j}$ for all $i > 0$ and $j > 0$ is
given identically by `planarQuadrantSol a b c x v i j`. -/
theorem planarQuadrantSol_eq {a b c : ℝ} {x v : ℕ × ℕ → ℝ}
    (hx : ∀ i j : ℕ, 0 < i → 0 < j →
      x (i, j) = a * x (i - 1, j) + b * x (i, j - 1) + c * x (i - 1, j - 1) + v (i, j))
    (i j : ℕ) :
    x (i, j) = planarQuadrantSol a b c x v i j := by
  induction i generalizing j with
  | zero => exact (planarQuadrantSol_zero_left a b c x v j).symm
  | succ i ihi =>
    induction j with
    | zero => exact (planarQuadrantSol_zero_right a b c x v (i + 1)).symm
    | succ j ihj =>
      have hrec := hx (i + 1) (j + 1) (Nat.succ_pos i) (Nat.succ_pos j)
      simp only [Nat.add_sub_cancel] at hrec
      rw [hrec, ihi (j + 1), ihj, ihi j, ← planarQuadrantSol_recurrence]

/-- Bounded-input bounded-output (BIBO) stability on the nonnegative quadrant $\mathbb{N}^2$:
under $f_1, f_2, f_3, f_4 > 0$, if $x$ satisfies the planar recurrence for $i > 0, j > 0$ and the
boundary sequences $(x_{i,0})_{i > 0}$, $(x_{0,j})_{j > 0}$ and forcing array $(v_{i,j})_{i,j > 0}$
are bounded, then $(|x_{i,j}|)_{i,j \ge 0}$ is uniformly bounded. -/
theorem planarQuadrantSol_bdd_of_planarFactors_pos {a b c : ℝ} {x v : ℕ × ℕ → ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hx : ∀ i j : ℕ, 0 < i → 0 < j →
      x (i, j) = a * x (i - 1, j) + b * x (i, j - 1) + c * x (i - 1, j - 1) + v (i, j))
    (hx₁ : ∃ Bx₁ : ℝ, ∀ i : ℕ, 0 < i → |x (i, 0)| ≤ Bx₁)
    (hx₂ : ∃ Bx₂ : ℝ, ∀ j : ℕ, 0 < j → |x (0, j)| ≤ Bx₂)
    (hv : ∃ Bv : ℝ, ∀ i j : ℕ, 0 < i → 0 < j → |v (i, j)| ≤ Bv) :
    ∃ B : ℝ, ∀ i j : ℕ, |x (i, j)| ≤ B := by
  obtain ⟨Bx₁, hBx₁⟩ := hx₁
  obtain ⟨Bx₂, hBx₂⟩ := hx₂
  obtain ⟨Bv, hBv⟩ := hv
  let Mx₁ : ℝ := max |x (0, 0)| Bx₁
  let Mx₂ : ℝ := max |x (0, 0)| Bx₂
  let Mv : ℝ := max 0 Bv
  let M : ℝ := max (max |x (0, 0)| ((1 + |a|) * Mx₁)) (max ((1 + |b|) * Mx₂) Mv)
  have hMx₁ (r : ℕ) : |x (r, 0)| ≤ Mx₁ := by
    rcases r with _ | r
    · exact le_max_left _ _
    · exact (hBx₁ (r + 1) (Nat.succ_pos r)).trans (le_max_right _ _)
  have hMx₂ (s : ℕ) : |x (0, s)| ≤ Mx₂ := by
    rcases s with _ | s
    · exact le_max_left _ _
    · exact (hBx₂ (s + 1) (Nat.succ_pos s)).trans (le_max_right _ _)
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg (x (0, 0))).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hw_le (p : ℕ × ℕ) : |planarExtForcing a b x v p| ≤ M := by
    rcases p with ⟨_ | r, _ | s⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · dsimp only [planarExtForcing]
      have htri : |x (0, s + 1) - b * x (0, s)| ≤ (1 + |b|) * Mx₂ := by
        calc |x (0, s + 1) - b * x (0, s)|
            ≤ |x (0, s + 1)| + |b * x (0, s)| := abs_sub _ _
          _ = |x (0, s + 1)| + |b| * |x (0, s)| := by rw [abs_mul]
          _ ≤ Mx₂ + |b| * Mx₂ :=
              add_le_add (hMx₂ (s + 1)) (mul_le_mul_of_nonneg_left (hMx₂ s) (abs_nonneg b))
          _ = (1 + |b|) * Mx₂ := by ring
      exact htri.trans ((le_max_left _ _).trans (le_max_right _ _))
    · dsimp only [planarExtForcing]
      have htri : |x (r + 1, 0) - a * x (r, 0)| ≤ (1 + |a|) * Mx₁ := by
        calc |x (r + 1, 0) - a * x (r, 0)|
            ≤ |x (r + 1, 0)| + |a * x (r, 0)| := abs_sub _ _
          _ = |x (r + 1, 0)| + |a| * |x (r, 0)| := by rw [abs_mul]
          _ ≤ Mx₁ + |a| * Mx₁ :=
              add_le_add (hMx₁ (r + 1)) (mul_le_mul_of_nonneg_left (hMx₁ r) (abs_nonneg a))
          _ = (1 + |a|) * Mx₁ := by ring
      exact htri.trans ((le_max_right _ _).trans (le_max_left _ _))
    · dsimp only [planarExtForcing]
      exact (hBv (r + 1) (s + 1) (Nat.succ_pos r) (Nat.succ_pos s)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hsum := summable_abs_planarCausalCoeff hf₁ hf₂ hf₃ hf₄
  refine ⟨(∑' p : ℕ × ℕ, |planarCausalCoeff a b c p.1 p.2|) * M, fun i j ↦ ?_⟩
  rw [planarQuadrantSol_eq hx i j, planarQuadrantSol_eq_sum_ext]
  calc |∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          planarCausalCoeff a b c k l * planarExtForcing a b x v (i - k, j - l)|
      ≤ ∑ k ∈ Finset.range (i + 1),
          |∑ l ∈ Finset.range (j + 1),
            planarCausalCoeff a b c k l * planarExtForcing a b x v (i - k, j - l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          |planarCausalCoeff a b c k l| * |planarExtForcing a b x v (i - k, j - l)| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [abs_mul]
    _ ≤ ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          |planarCausalCoeff a b c k l| * M :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (hw_le (i - k, j - l)) (abs_nonneg _)
    _ = (∑ p ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1),
          |planarCausalCoeff a b c p.1 p.2|) * M := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
    _ ≤ (∑' p : ℕ × ℕ, |planarCausalCoeff a b c p.1 p.2|) * M :=
        mul_le_mul_of_nonneg_right
          (hsum.sum_le_tsum (Finset.range (i + 1) ×ˢ Finset.range (j + 1))
            fun p _ ↦ abs_nonneg _)
          hM_nonneg

/-- Set-boundedness formulation of quadrant BIBO stability under $f_1, f_2, f_3, f_4 > 0$. -/
theorem bddAbove_range_planarQuadrantSol_of_planarFactors_pos {a b c : ℝ} {x v : ℕ × ℕ → ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hx : ∀ i j : ℕ, 0 < i → 0 < j →
      x (i, j) = a * x (i - 1, j) + b * x (i, j - 1) + c * x (i - 1, j - 1) + v (i, j))
    (hx₁ : BddAbove (Set.range fun i : {i : ℕ // 0 < i} ↦ |x (i.1, 0)|))
    (hx₂ : BddAbove (Set.range fun j : {j : ℕ // 0 < j} ↦ |x (0, j.1)|))
    (hv : BddAbove (Set.range fun p : {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2} ↦ |v p.1|)) :
    BddAbove (Set.range fun p : ℕ × ℕ ↦ |x p|) := by
  obtain ⟨Bx₁, hBx₁⟩ := hx₁
  obtain ⟨Bx₂, hBx₂⟩ := hx₂
  obtain ⟨Bv, hBv⟩ := hv
  obtain ⟨B, hB⟩ := planarQuadrantSol_bdd_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄ hx
    ⟨Bx₁, fun i hi ↦ hBx₁ ⟨⟨i, hi⟩, rfl⟩⟩
    ⟨Bx₂, fun j hj ↦ hBx₂ ⟨⟨j, hj⟩, rfl⟩⟩
    ⟨Bv, fun i j hi hj ↦ hBv ⟨⟨(i, j), ⟨hi, hj⟩⟩, rfl⟩⟩
  exact ⟨B, by rintro _ ⟨⟨i, j⟩, rfl⟩; exact hB i j⟩

/-- Combined explicit quadrant solution formula and bounded-input bounded-output stability under
$f_1, f_2, f_3, f_4 > 0$. -/
theorem planarQuadrantSol_eq_and_bdd_of_planarFactors_pos {a b c : ℝ} {x v : ℕ × ℕ → ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hx : ∀ i j : ℕ, 0 < i → 0 < j →
      x (i, j) = a * x (i - 1, j) + b * x (i, j - 1) + c * x (i - 1, j - 1) + v (i, j)) :
    (∀ i j : ℕ, x (i, j) = planarQuadrantSol a b c x v i j) ∧
      ((∃ Bx₁ : ℝ, ∀ i : ℕ, 0 < i → |x (i, 0)| ≤ Bx₁) →
        (∃ Bx₂ : ℝ, ∀ j : ℕ, 0 < j → |x (0, j)| ≤ Bx₂) →
        (∃ Bv : ℝ, ∀ i j : ℕ, 0 < i → 0 < j → |v (i, j)| ≤ Bv) →
        ∃ B : ℝ, ∀ i j : ℕ, |x (i, j)| ≤ B) :=
  ⟨planarQuadrantSol_eq hx,
    planarQuadrantSol_bdd_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄ hx⟩

end Papers.arxiv_2402_01563
