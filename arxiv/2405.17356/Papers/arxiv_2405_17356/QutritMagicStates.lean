module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Gilad Gour, Xin Wang, Lei
   Zhang, Chenghong Zhu, "Physical Implementability for Reversible Magic State Manipulation",
   arXiv:2405.17356, https://arxiv.org/abs/2405.17356. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17356.PhysicalImplementability

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qutrit Magic States, Exact Mana Hierarchy, Asymmetry, and Theorem 3 Counterexample

Formalization of the Section 5 qutrit magic-state hierarchy and physical implementability
asymmetry (`main.tex:860, 881-897`) together with a concrete counterexample refuting the inverted
ratio printed in Theorem 3 (`main.tex:847`) in Yu-Ao Chen, Gilad Gour, Xin Wang,
Lei Zhang, and Chenghong Zhu, *Physical Implementability for Reversible Magic State Manipulation*
(`arXiv:2405.17356`).

## Main definitions

* `strangeKet`, `strangeState`: Strange state `|𝕊⟩ = (|1⟩ - |2⟩) / √2` (`main.tex:860`).
* `norrellKet`, `norrellState`: Norrell state `|ℕ⟩ = (-|0⟩ + 2|1⟩ - |2⟩) / √6` (`main.tex:860`).
* `tMagicKet`, `tMagicState`: qutrit `𝕋` state
  `|𝕋⟩ = (e^{2πi/9}|0⟩ + |1⟩ + e^{-2πi/9}|2⟩) / √3` (`main.tex:883`).
* `qft3`, `hMagicKet`, `hMagicState`: 3-dimensional quantum Fourier transform `QFT₃` and its
  normalized `+1`-eigenstate `|ℍ⟩ = ((√3 + 1)|0⟩ + |1⟩ + |2⟩) / √(6 + 2√3)` (`main.tex:884`).
* `plusZeroKet`, `plusZeroState`: stabilizer state `|+₀⟩ = (|0⟩ + |1⟩ + |2⟩) / √3`.
* `strangeToNorrellMap`: explicit CPTP-PWP measure-and-prepare channel transforming
  `|𝕊⟩⟨𝕊|` to `|ℕ⟩⟨ℕ|`.

## Main results

* `qft3_unitary` and `qft3_mulVec_hMagicKet`: `QFT₃` is unitary and `QFT₃ |ℍ⟩ = |ℍ⟩`.
* Exact Wigner `ℓ₁`-norms:
  - `wignerL1Norm_strangeState`: `‖𝒲_{𝕊}‖₁ = 5 / 3`,
  - `wignerL1Norm_norrellState`: `‖𝒲_{ℕ}‖₁ = 5 / 3`,
  - `wignerL1Norm_tMagicState`: `‖𝒲_{𝕋}‖₁ = (1 + 4 cos(π / 9)) / 3`,
  - `wignerL1Norm_hMagicState`: `‖𝒲_{ℍ}‖₁ = (1 + 2 √3) / 3`.
* `magicMana_hierarchy`: `ℳ(|𝕊⟩) = ℳ(|ℕ⟩) > ℳ(|𝕋⟩) > ℳ(|ℍ⟩) > 0` (`main.tex:895`).
* `counterexample_thm_reversible_inverted_ratio`: concrete witness under all standing hypotheses
  showing `R_{PWPq}(|𝕊⟩ → |ℍ⟩) ≠ ℳ(|ℍ⟩) / ℳ(|𝕊⟩)` (refuting the inverted ratio at `main.tex:847`
  while confirming the repaired rate `ℳ(|𝕊⟩) / ℳ(|ℍ⟩) > 1`).
* `physicalImplementability_strange_to_norrell`: `ν(|𝕊⟩ → |ℕ⟩) = 0` (`main.tex:894`).
* `one_le_physicalImplementability_norrell_to_strange` and
  `not_exists_cptpPWP_norrell_to_strange`: `ν(|ℕ⟩ → |𝕊⟩) ≥ 1 > 0` and no CPTP-PWP channel
  transforms `|ℕ⟩` to `|𝕊⟩` (`main.tex:894-895`).
* `not_exists_pwpq_against_mana_hierarchy`: exact `PWPq` infeasibility against the mana ordering
  (`main.tex:894`).
-/

public section

namespace Papers.arxiv_2405_17356

open Matrix Complex Cslib.Quantum Real
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Qutrit (`d = 3`) discrete character and closed-form pure-state Wigner formula -/

/-- `3` is odd. -/
theorem odd_three : Odd 3 := ⟨1, by norm_num⟩

private theorem zmod3_eq (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨n, hn⟩
  match n with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; rfl

private theorem sum_zmod3 {α : Type*} [AddCommMonoid α] (f : ZMod 3 → α) :
    ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private theorem zmodChar_three_zero : zmodChar 3 0 = 1 := zmodChar_zero 3

private theorem zmodChar_three_one_add_two : zmodChar 3 1 + zmodChar 3 2 = -1 := by
  have h := sum_zmodChar_mul 3 (1 : ZMod 3)
  rw [sum_zmod3, ite_eq_right (by decide : (1 : ZMod 3) ≠ 0)] at h
  simp only [mul_one, zmodChar_three_zero] at h
  linear_combination h

private theorem zmodChar_three_one_eq_exp :
    zmodChar 3 1 = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
  have h := zmodChar_natCast 3 1
  rw [Nat.cast_one] at h
  rw [h]
  congr 1
  push_cast
  ring

private theorem zmodChar_three_two_eq_exp :
    zmodChar 3 2 = Complex.exp ((4 * Real.pi / 3 : ℝ) * Complex.I) := by
  have h := zmodChar_natCast 3 2
  rw [Nat.cast_ofNat] at h
  rw [h]
  congr 1
  push_cast
  ring

private theorem zmodChar_three_one_re : (zmodChar 3 1).re = -(1 / 2) := by
  rw [zmodChar_three_one_eq_exp, Complex.exp_ofReal_mul_I_re]
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private theorem zmodChar_three_two_re : (zmodChar 3 2).re = -(1 / 2) := by
  rw [zmodChar_three_two_eq_exp, Complex.exp_ofReal_mul_I_re]
  rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

private theorem complex_mul_ofReal_re (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by
  simp [Complex.mul_re]

private theorem zmodChar_three_re (u₁ : ZMod 3) :
    (zmodChar 3 u₁).re = if u₁ = 0 then 1 else -(1 / 2) := by
  rcases zmod3_eq u₁ with rfl | rfl | rfl
  · rw [zmodChar_three_zero, ite_eq_left rfl, Complex.one_re]
  · rw [zmodChar_three_one_re, ite_eq_right (by decide)]
  · rw [zmodChar_three_two_re, ite_eq_right (by decide)]

/-- Closed-form qutrit (`d = 3`) pure-state discrete Wigner function:
`𝒲_{|ψ⟩⟨ψ|}(u₁, u₂) = (‖ψ(u₂)‖² + 2 Re(ω^{u₁} ψ(u₂ + 1) conj(ψ(u₂ - 1)))) / 3`. -/
theorem wignerFunc_three_pureState (ψ : EuclideanSpace ℂ (ZMod 3)) (u₁ u₂ : ZMod 3) :
    wignerFunc 3 (pureState ψ) (u₁, u₂) =
      (((‖ψ.ofLp u₂‖ ^ 2 +
        2 * (zmodChar 3 u₁ * ψ.ofLp (u₂ + 1) * star (ψ.ofLp (u₂ - 1))).re) / 3 : ℝ) : ℂ) := by
  rw [wignerFunc_eq_trace, Matrix.trace]
  have hsum :
      (∑ j : ZMod 3, (phaseSpacePoint 3 (u₁, u₂) * pureState ψ) j j) =
        ((‖ψ.ofLp u₂‖ ^ 2 +
          2 * (zmodChar 3 u₁ * ψ.ofLp (u₂ + 1) * star (ψ.ofLp (u₂ - 1))).re : ℝ) : ℂ) := by
    have hterm (j : ZMod 3) :
        (phaseSpacePoint 3 (u₁, u₂) * pureState ψ) j j =
          zmodChar 3 (2 * u₁ * (u₂ - (2 * u₂ - j))) * ψ.ofLp (2 * u₂ - j) * star (ψ.ofLp j) := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (2 * u₂ - j)
        (fun k _ hk => by
          rw [phaseSpacePoint_apply odd_three, ite_eq_right (fun heq => hk (by
            have : j + k = 2 * u₂ := by rw [heq]; ring
            linear_combination this)), zero_mul])
        (by simp)]
      rw [phaseSpacePoint_apply odd_three, ite_eq_left (by ring), pureState_apply]
      simp [mul_assoc]
    simp_rw [hterm]
    rw [sum_zmod3]
    have hcombine (v a b c : ZMod 3)
        (hdiag_idx : a = v) (hplus : b = v + 1) (hminus : c = v - 1) :
        zmodChar 3 0 * ψ.ofLp a * star (ψ.ofLp a) +
          zmodChar 3 u₁ * ψ.ofLp b * star (ψ.ofLp c) +
          zmodChar 3 (-u₁) * ψ.ofLp c * star (ψ.ofLp b) =
        ((‖ψ.ofLp v‖ ^ 2 +
          2 * (zmodChar 3 u₁ * ψ.ofLp (v + 1) * star (ψ.ofLp (v - 1))).re : ℝ) : ℂ) := by
      rw [hdiag_idx, hplus, hminus, zmodChar_three_zero, one_mul, ← star_zmodChar]
      have hdiag : ψ.ofLp v * star (ψ.ofLp v) = ((‖ψ.ofLp v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj']
        norm_cast
      set w : ℂ := zmodChar 3 u₁ * ψ.ofLp (v + 1) * star (ψ.ofLp (v - 1))
      have hconj : star (zmodChar 3 u₁) * ψ.ofLp (v - 1) * star (ψ.ofLp (v + 1)) = star w := by
        simp only [w, star_mul', star_star]
        ring
      rw [hdiag, add_assoc, hconj, Complex.star_def, Complex.add_conj]
      push_cast
      ring
    have h4 (x : ZMod 3) : (2 * x * 2 : ZMod 3) = x := by
      rcases zmod3_eq x with rfl | rfl | rfl <;> decide
    have h2 (x : ZMod 3) : (2 * x * 1 : ZMod 3) = -x := by
      rcases zmod3_eq x with rfl | rfl | rfl <;> decide
    rcases zmod3_eq u₂ with rfl | rfl | rfl
    · rw [show (2 * (0 : ZMod 3) - 0 : ZMod 3) = 0 by decide,
        show (2 * (0 : ZMod 3) - 1 : ZMod 3) = 2 by decide,
        show (2 * (0 : ZMod 3) - 2 : ZMod 3) = 1 by decide,
        show ((0 : ZMod 3) - 0 : ZMod 3) = 0 by decide,
        show ((0 : ZMod 3) - 2 : ZMod 3) = 1 by decide,
        show ((0 : ZMod 3) - 1 : ZMod 3) = 2 by decide,
        mul_zero, h4 u₁, h2 u₁]
      rw [add_assoc, add_comm (zmodChar 3 (-u₁) * _ * _), ← add_assoc]
      exact hcombine 0 0 1 2 rfl (by decide) (by decide)
    · rw [show (2 * (1 : ZMod 3) - 0 : ZMod 3) = 2 by decide,
        show (2 * (1 : ZMod 3) - 1 : ZMod 3) = 1 by decide,
        show (2 * (1 : ZMod 3) - 2 : ZMod 3) = 0 by decide,
        show ((1 : ZMod 3) - 2 : ZMod 3) = 2 by decide,
        show ((1 : ZMod 3) - 1 : ZMod 3) = 0 by decide,
        show ((1 : ZMod 3) - 0 : ZMod 3) = 1 by decide,
        mul_zero, h4 u₁, h2 u₁]
      rw [add_comm (zmodChar 3 u₁ * _ * _)]
      exact hcombine 1 1 2 0 rfl (by decide) (by decide)
    · rw [show (2 * (2 : ZMod 3) - 0 : ZMod 3) = 1 by decide,
        show (2 * (2 : ZMod 3) - 1 : ZMod 3) = 0 by decide,
        show (2 * (2 : ZMod 3) - 2 : ZMod 3) = 2 by decide,
        show ((2 : ZMod 3) - 1 : ZMod 3) = 1 by decide,
        show ((2 : ZMod 3) - 0 : ZMod 3) = 2 by decide,
        show ((2 : ZMod 3) - 2 : ZMod 3) = 0 by decide,
        mul_zero, h4 u₁, h2 u₁]
      rw [show zmodChar 3 (-u₁) * ψ.ofLp 1 * star (ψ.ofLp 0) +
            zmodChar 3 u₁ * ψ.ofLp 0 * star (ψ.ofLp 1) +
            zmodChar 3 0 * ψ.ofLp 2 * star (ψ.ofLp 2) =
          zmodChar 3 0 * ψ.ofLp 2 * star (ψ.ofLp 2) +
            zmodChar 3 u₁ * ψ.ofLp 0 * star (ψ.ofLp 1) +
            zmodChar 3 (-u₁) * ψ.ofLp 1 * star (ψ.ofLp 0) by ring]
      exact hcombine 2 2 0 1 rfl (by decide) (by decide)
  rw [show (∑ i : ZMod 3, (phaseSpacePoint 3 (u₁, u₂) * pureState ψ).diag i) =
      ∑ j : ZMod 3, (phaseSpacePoint 3 (u₁, u₂) * pureState ψ) j j from rfl, hsum]
  push_cast
  ring

/-- Helper: for a trace-1 Hermitian qutrit state `ρ`,
`‖𝒲_ρ‖₁ = 1 - 2 ∑_{𝒲_ρ(u) < 0} (𝒲_ρ(u)).re`. -/
private theorem wignerL1Norm_three_eq_one_sub_two_mul_neg {ρ : Matrix (ZMod 3) (ZMod 3) ℂ}
    (hρ : IsDensityMatrix ρ) (S : Finset (ZMod 3 × ZMod 3))
    (hneg : ∀ u ∈ S, (wignerFunc 3 ρ u).re ≤ 0)
    (hpos : ∀ u ∉ S, 0 ≤ (wignerFunc 3 ρ u).re) :
    wignerL1Norm 3 ρ = 1 - 2 * ∑ u ∈ S, (wignerFunc 3 ρ u).re := by
  have him (u : ZMod 3 × ZMod 3) : (wignerFunc 3 ρ u).im = 0 := by
    rw [← stochasticWignerVec_apply]
    exact (stochasticWignerVec_real_iff_isHermitian odd_three ρ).mpr hρ.posSemidef.isHermitian u
  have hnorm (u : ZMod 3 × ZMod 3) : ‖wignerFunc 3 ρ u‖ = |(wignerFunc 3 ρ u).re| := by
    have hreal : ((wignerFunc 3 ρ u).re : ℂ) = wignerFunc 3 ρ u :=
      Complex.ext rfl (by simp [him u])
    conv_lhs => rw [← hreal]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hsum_re : ∑ u : ZMod 3 × ZMod 3, (wignerFunc 3 ρ u).re = 1 := by
    have h := congrArg Complex.re (sum_wignerFunc odd_three ρ)
    rw [Complex.re_sum, hρ.trace_eq_one, Complex.one_re] at h
    exact h
  rw [wignerL1Norm_eq_sum]
  simp_rw [hnorm]
  have hsplit :
      (∑ u : ZMod 3 × ZMod 3, |(wignerFunc 3 ρ u).re|) -
        ∑ u : ZMod 3 × ZMod 3, (wignerFunc 3 ρ u).re =
      -2 * ∑ u ∈ S, (wignerFunc 3 ρ u).re := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ hu => by
      rw [abs_of_nonneg (hpos u hu), sub_self])]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [abs_of_nonpos (hneg u hu)]
    ring
  linarith

/-! ### The four qutrit magic states (`|𝕊⟩`, `|ℕ⟩`, `|𝕋⟩`, `|ℍ⟩`) and stabilizer state `|+₀⟩` -/

/-- Helper to build a vector in `EuclideanSpace ℂ (ZMod 3)` from its 3 coordinates. -/
noncomputable def qutritKet (a b c : ℂ) : EuclideanSpace ℂ (ZMod 3) :=
  WithLp.toLp 2 (fun i : ZMod 3 => if i = 0 then a else if i = 1 then b else c)

/-- Coordinate evaluation of `qutritKet`. -/
theorem qutritKet_apply (a b c : ℂ) (i : ZMod 3) :
    (qutritKet a b c).ofLp i = if i = 0 then a else if i = 1 then b else c := by rfl

private theorem qutritKet_apply_zero (a b c : ℂ) : (qutritKet a b c).ofLp 0 = a := by
  rw [qutritKet_apply, ite_eq_left rfl]

private theorem qutritKet_apply_one (a b c : ℂ) : (qutritKet a b c).ofLp 1 = b := by
  rw [qutritKet_apply, ite_eq_right (by decide), ite_eq_left rfl]

private theorem qutritKet_apply_two (a b c : ℂ) : (qutritKet a b c).ofLp 2 = c := by
  rw [qutritKet_apply, ite_eq_right (by decide), ite_eq_right (by decide)]

/-- Squared Euclidean norm of `qutritKet a b c`. -/
private theorem norm_qutritKet_eq_one {a b c : ℂ}
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 = 1) : ‖qutritKet a b c‖ = 1 := by
  have hsq : ‖qutritKet a b c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_zmod3,
      qutritKet_apply_zero, qutritKet_apply_one, qutritKet_apply_two]
    exact h
  nlinarith [norm_nonneg (qutritKet a b c)]

/-- **Strange state** `|𝕊⟩ = (|1⟩ - |2⟩) / √2` (`main.tex:860`). -/
noncomputable def strangeKet : EuclideanSpace ℂ (ZMod 3) :=
  qutritKet 0 (1 / ((Real.sqrt 2 : ℝ) : ℂ)) (-(1 / ((Real.sqrt 2 : ℝ) : ℂ)))

/-- Unit norm of `|𝕊⟩`. -/
theorem norm_strangeKet : ‖strangeKet‖ = 1 := by
  refine norm_qutritKet_eq_one ?_
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [norm_zero, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, h2]
  norm_num

/-- Strange state density matrix `|𝕊⟩⟨𝕊|`. -/
noncomputable def strangeState : Matrix (ZMod 3) (ZMod 3) ℂ :=
  pureState strangeKet

/-- `|𝕊⟩⟨𝕊|` is a density matrix. -/
theorem isDensityMatrix_strangeState : IsDensityMatrix strangeState :=
  isDensityMatrix_pureState norm_strangeKet

/-- **Norrell state** `|ℕ⟩ = (-|0⟩ + 2|1⟩ - |2⟩) / √6` (`main.tex:860`). -/
noncomputable def norrellKet : EuclideanSpace ℂ (ZMod 3) :=
  qutritKet (-(1 / ((Real.sqrt 6 : ℝ) : ℂ)))
    (2 / ((Real.sqrt 6 : ℝ) : ℂ))
    (-(1 / ((Real.sqrt 6 : ℝ) : ℂ)))

/-- Unit norm of `|ℕ⟩`. -/
theorem norm_norrellKet : ‖norrellKet‖ = 1 := by
  refine norm_qutritKet_eq_one ?_
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [norm_neg, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 6), div_pow, one_pow, h6]
  norm_num

/-- Norrell state density matrix `|ℕ⟩⟨ℕ|`. -/
noncomputable def norrellState : Matrix (ZMod 3) (ZMod 3) ℂ :=
  pureState norrellKet

/-- `|ℕ⟩⟨ℕ|` is a density matrix. -/
theorem isDensityMatrix_norrellState : IsDensityMatrix norrellState :=
  isDensityMatrix_pureState norm_norrellKet

/-- **Qutrit `𝕋` magic state** `|𝕋⟩ = (e^{2πi/9}|0⟩ + |1⟩ + e^{-2πi/9}|2⟩) / √3`
(`main.tex:883`). -/
noncomputable def tMagicKet : EuclideanSpace ℂ (ZMod 3) :=
  qutritKet
    (Complex.exp ((2 * Real.pi / 9 : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ))
    (1 / ((Real.sqrt 3 : ℝ) : ℂ))
    (Complex.exp ((-(2 * Real.pi / 9) : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ))

/-- Unit norm of `|𝕋⟩`. -/
theorem norm_tMagicKet : ‖tMagicKet‖ = 1 := by
  refine norm_qutritKet_eq_one ?_
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [norm_div, Complex.norm_exp_ofReal_mul_I, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, one_pow, h3]
  norm_num

/-- Qutrit `𝕋` state density matrix `|𝕋⟩⟨𝕋|`. -/
noncomputable def tMagicState : Matrix (ZMod 3) (ZMod 3) ℂ :=
  pureState tMagicKet

/-- `|𝕋⟩⟨𝕋|` is a density matrix. -/
theorem isDensityMatrix_tMagicState : IsDensityMatrix tMagicState :=
  isDensityMatrix_pureState norm_tMagicKet

/-- 3-dimensional quantum Fourier transform matrix `(QFT₃)_{j, k} = ω^{j k} / √3`
(`main.tex:884-886`). -/
noncomputable def qft3 : Matrix (ZMod 3) (ZMod 3) ℂ :=
  Matrix.of fun j k => zmodChar 3 (j * k) / ((Real.sqrt 3 : ℝ) : ℂ)

/-- Entry formula for `qft3`. -/
theorem qft3_apply (j k : ZMod 3) :
    qft3 j k = zmodChar 3 (j * k) / ((Real.sqrt 3 : ℝ) : ℂ) := by rfl

/-- `QFT₃` is unitary (`QFT₃ᴴ QFT₃ = I` and `QFT₃ QFT₃ᴴ = I`). -/
theorem qft3_unitary : qft3ᴴ * qft3 = 1 ∧ qft3 * qft3ᴴ = 1 := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3ne : (3 : ℂ) ≠ 0 := by norm_num
  have hmul (j k : ZMod 3) :
      (∑ l : ZMod 3, star (qft3 l j) * qft3 l k) = if j = k then 1 else 0 := by
    have hterm (l : ZMod 3) :
        star (qft3 l j) * qft3 l k = zmodChar 3 (l * (k - j)) / (3 : ℂ) := by
      rw [qft3_apply, qft3_apply, star_div₀, star_zmodChar, Complex.star_def, Complex.conj_ofReal,
        div_mul_div_comm, hsq3, ← zmodChar_add]
      congr 2; ring
    simp_rw [hterm, ← Finset.sum_div, sum_zmodChar_mul 3 (k - j)]
    by_cases hjk : j = k
    · subst hjk
      simp
    · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hjk)), ite_eq_right hjk, zero_div]
  refine ⟨?_, ?_⟩
  · ext j k
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hmul j k
  · ext j k
    have h1 : (qft3 * qft3ᴴ) j k = ∑ l : ZMod 3, star (qft3 l k) * qft3 l j := by
      simp only [Matrix.mul_apply, conjTranspose_apply]
      refine Finset.sum_congr rfl fun l _ => by
        rw [show qft3 k l = qft3 l k by simp [qft3_apply, mul_comm],
          show qft3 j l = qft3 l j by simp [qft3_apply, mul_comm], mul_comm]
    rw [h1, hmul k j, Matrix.one_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [ite_eq_right (Ne.symm hjk), ite_eq_right hjk]

/-- **Qutrit `ℍ` magic state** `|ℍ⟩ = ((√3 + 1)|0⟩ + |1⟩ + |2⟩) / √(6 + 2√3)` (`main.tex:884`),
the normalized `+1`-eigenstate of `QFT₃`. -/
noncomputable def hMagicKet : EuclideanSpace ℂ (ZMod 3) :=
  let D : ℝ := 6 + 2 * Real.sqrt 3
  qutritKet
    ((((Real.sqrt 3 + 1 : ℝ) : ℂ)) / ((Real.sqrt D : ℝ) : ℂ))
    (1 / ((Real.sqrt D : ℝ) : ℂ))
    (1 / ((Real.sqrt D : ℝ) : ℂ))

/-- Unit norm of `|ℍ⟩`. -/
theorem norm_hMagicKet : ‖hMagicKet‖ = 1 := by
  refine norm_qutritKet_eq_one ?_
  set D : ℝ := 6 + 2 * Real.sqrt 3
  have hD_pos : 0 < D := by positivity
  have hD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3p1_nn : 0 ≤ Real.sqrt 3 + 1 := by positivity
  simp only [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs3p1_nn, abs_of_nonneg (Real.sqrt_nonneg D), div_pow, one_pow, hD_sq]
  have hnum : (Real.sqrt 3 + 1) ^ 2 + 1 + 1 = D := by
    dsimp only [D]
    nlinarith [h3_sq]
  field_simp [ne_of_gt hD_pos]
  linarith [hnum]

/-- `|ℍ⟩` is an exact `+1`-eigenstate of `QFT₃` (`main.tex:884`). -/
theorem qft3_mulVec_hMagicKet : qft3 *ᵥ hMagicKet.ofLp = hMagicKet.ofLp := by
  set D : ℝ := 6 + 2 * Real.sqrt 3
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsq3_pos)
  have hsq3_sq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext j
  simp only [mulVec, dotProduct]
  rw [sum_zmod3]
  have h0 : hMagicKet.ofLp 0 = (((Real.sqrt 3 + 1 : ℝ) : ℂ)) / ((Real.sqrt D : ℝ) : ℂ) :=
    qutritKet_apply_zero _ _ _
  have h1 : hMagicKet.ofLp 1 = 1 / ((Real.sqrt D : ℝ) : ℂ) := qutritKet_apply_one _ _ _
  have h2 : hMagicKet.ofLp 2 = 1 / ((Real.sqrt D : ℝ) : ℂ) := qutritKet_apply_two _ _ _
  rw [h0, h1, h2]
  rcases zmod3_eq j with rfl | rfl | rfl
  · rw [qft3_apply, qft3_apply, qft3_apply, zero_mul, zero_mul, zero_mul, zmodChar_three_zero, h0]
    have hnum : ((Real.sqrt 3 + 1 : ℝ) : ℂ) + 1 + 1 =
        ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 + 1 : ℝ) : ℂ) := by
      push_cast; linear_combination -hsq3_sq
    calc (1 / ((Real.sqrt 3 : ℝ) : ℂ)) * (((Real.sqrt 3 + 1 : ℝ) : ℂ) / ((Real.sqrt D : ℝ) : ℂ)) +
          (1 / ((Real.sqrt 3 : ℝ) : ℂ)) * (1 / ((Real.sqrt D : ℝ) : ℂ)) +
          (1 / ((Real.sqrt 3 : ℝ) : ℂ)) * (1 / ((Real.sqrt D : ℝ) : ℂ))
        = (((Real.sqrt 3 + 1 : ℝ) : ℂ) + 1 + 1) /
            (((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ)) := by ring
      _ = (((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 + 1 : ℝ) : ℂ)) /
            (((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ)) := by rw [hnum]
      _ = ((Real.sqrt 3 + 1 : ℝ) : ℂ) / ((Real.sqrt D : ℝ) : ℂ) := by
            rw [mul_div_mul_left _ _ hsq3_ne]
  · rw [qft3_apply, qft3_apply, qft3_apply, mul_zero, one_mul, one_mul, zmodChar_three_zero, h1]
    have hnum : ((Real.sqrt 3 + 1 : ℝ) : ℂ) + zmodChar 3 1 + zmodChar 3 2 =
        ((Real.sqrt 3 : ℝ) : ℂ) := by
      push_cast
      linear_combination zmodChar_three_one_add_two
    calc (1 / ((Real.sqrt 3 : ℝ) : ℂ)) * (((Real.sqrt 3 + 1 : ℝ) : ℂ) / ((Real.sqrt D : ℝ) : ℂ)) +
          (zmodChar 3 1 / ((Real.sqrt 3 : ℝ) : ℂ)) * (1 / ((Real.sqrt D : ℝ) : ℂ)) +
          (zmodChar 3 2 / ((Real.sqrt 3 : ℝ) : ℂ)) * (1 / ((Real.sqrt D : ℝ) : ℂ))
        = (((Real.sqrt 3 + 1 : ℝ) : ℂ) + zmodChar 3 1 + zmodChar 3 2) /
            (((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ)) := by ring
      _ = ((Real.sqrt 3 : ℝ) : ℂ) /
            (((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ)) := by rw [hnum]
      _ = 1 / ((Real.sqrt D : ℝ) : ℂ) := by
            rw [div_mul_eq_div_div, div_self hsq3_ne]
  · rw [qft3_apply, qft3_apply, qft3_apply, mul_zero, mul_one,
      show (2 * 2 : ZMod 3) = 1 by decide, zmodChar_three_zero, h2]
    have hnum : ((Real.sqrt 3 + 1 : ℝ) : ℂ) + zmodChar 3 2 + zmodChar 3 1 =
        ((Real.sqrt 3 : ℝ) : ℂ) := by
      push_cast
      linear_combination zmodChar_three_one_add_two
    calc (1 / ((Real.sqrt 3 : ℝ) : ℂ)) * (((Real.sqrt 3 + 1 : ℝ) : ℂ) / ((Real.sqrt D : ℝ) : ℂ)) +
          (zmodChar 3 2 / ((Real.sqrt 3 : ℝ) : ℂ)) * (1 / ((Real.sqrt D : ℝ) : ℂ)) +
          (zmodChar 3 1 / ((Real.sqrt 3 : ℝ) : ℂ)) * (1 / ((Real.sqrt D : ℝ) : ℂ))
        = (((Real.sqrt 3 + 1 : ℝ) : ℂ) + zmodChar 3 2 + zmodChar 3 1) /
            (((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ)) := by ring
      _ = ((Real.sqrt 3 : ℝ) : ℂ) /
            (((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ)) := by rw [hnum]
      _ = 1 / ((Real.sqrt D : ℝ) : ℂ) := by
            rw [div_mul_eq_div_div, div_self hsq3_ne]

/-- Qutrit `ℍ` state density matrix `|ℍ⟩⟨ℍ|`. -/
noncomputable def hMagicState : Matrix (ZMod 3) (ZMod 3) ℂ :=
  pureState hMagicKet

/-- `|ℍ⟩⟨ℍ|` is a density matrix. -/
theorem isDensityMatrix_hMagicState : IsDensityMatrix hMagicState :=
  isDensityMatrix_pureState norm_hMagicKet

/-- Stabilizer state `|+₀⟩ = (|0⟩ + |1⟩ + |2⟩) / √3`. -/
noncomputable def plusZeroKet : EuclideanSpace ℂ (ZMod 3) :=
  qutritKet (1 / ((Real.sqrt 3 : ℝ) : ℂ))
    (1 / ((Real.sqrt 3 : ℝ) : ℂ))
    (1 / ((Real.sqrt 3 : ℝ) : ℂ))

/-- Unit norm of `|+₀⟩`. -/
theorem norm_plusZeroKet : ‖plusZeroKet‖ = 1 := by
  refine norm_qutritKet_eq_one ?_
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, one_pow, h3]
  norm_num

/-- Stabilizer state density matrix `|+₀⟩⟨+₀|`. -/
noncomputable def plusZeroState : Matrix (ZMod 3) (ZMod 3) ℂ :=
  pureState plusZeroKet

/-- `|+₀⟩⟨+₀|` is a density matrix. -/
theorem isDensityMatrix_plusZeroState : IsDensityMatrix plusZeroState :=
  isDensityMatrix_pureState norm_plusZeroKet

/-! ### Exact Wigner functions and `ℓ₁`-norms of `|+₀⟩`, `|𝕊⟩`, `|ℕ⟩`, `|𝕋⟩`, `|ℍ⟩` -/

/-- Exact Wigner function of `|+₀⟩⟨+₀|`: `1 / 3` when `u₁ = 0` and `0` otherwise. -/
theorem wignerFunc_plusZeroState (u : ZMod 3 × ZMod 3) :
    wignerFunc 3 plusZeroState u = if u.1 = 0 then (1 / 3 : ℂ) else 0 := by
  rcases u with ⟨u₁, u₂⟩
  rw [plusZeroState, wignerFunc_three_pureState]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcoord (i : ZMod 3) : plusZeroKet.ofLp i = 1 / ((Real.sqrt 3 : ℝ) : ℂ) := by
    rcases zmod3_eq i with rfl | rfl | rfl
    · exact qutritKet_apply_zero _ _ _
    · exact qutritKet_apply_one _ _ _
    · exact qutritKet_apply_two _ _ _
  rw [hcoord u₂, hcoord (u₂ + 1), hcoord (u₂ - 1)]
  have hn : ‖(1 : ℂ) / ((Real.sqrt 3 : ℝ) : ℂ)‖ ^ 2 = 1 / 3 := by
    simp only [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, one_pow, h3]
  have hprod :
      (1 / ((Real.sqrt 3 : ℝ) : ℂ)) * star (1 / ((Real.sqrt 3 : ℝ) : ℂ)) = (1 / 3 : ℂ) := by
    simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      one_mul, hsq3]
  rw [hn, mul_assoc, hprod]
  have hre : (zmodChar 3 u₁ * (1 / 3 : ℂ)).re = (zmodChar 3 u₁).re / 3 := by
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, complex_mul_ofReal_re]; ring
  rw [hre, zmodChar_three_re u₁]
  by_cases h0 : u₁ = 0
  · subst h0; norm_num
  · simp [h0]; norm_num

/-- `|+₀⟩⟨+₀|` has a positive Wigner function and zero magic mana. -/
theorem hasPositiveWigner_plusZeroState : HasPositiveWigner 3 plusZeroState := by
  rw [hasPositiveWigner_iff]
  intro u
  rw [wignerFunc_plusZeroState]
  split_ifs
  · rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  · exact le_rfl

/-- `ℳ(|+₀⟩) = 0`. -/
theorem magicMana_plusZeroState : magicMana 3 plusZeroState = 0 :=
  (magicMana_eq_zero_iff odd_three isDensityMatrix_plusZeroState).mpr
    hasPositiveWigner_plusZeroState

/-- Exact Wigner function of the Strange state `|𝕊⟩⟨𝕊|`: `-1 / 3` at `(0, 0)` and `+1 / 6`
elsewhere. -/
theorem wignerFunc_strangeState (u : ZMod 3 × ZMod 3) :
    wignerFunc 3 strangeState u = if u = (0, 0) then (-(1 / 3) : ℂ) else (1 / 6 : ℂ) := by
  rcases u with ⟨u₁, u₂⟩
  rw [strangeState, wignerFunc_three_pureState]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : strangeKet.ofLp 0 = 0 := qutritKet_apply_zero _ _ _
  have h1 : strangeKet.ofLp 1 = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := qutritKet_apply_one _ _ _
  have h2c : strangeKet.ofLp 2 = -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) := qutritKet_apply_two _ _ _
  have hinv2_norm : ‖(1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    simp only [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, h2]
  have hinv2_mul :
      (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * star (1 / ((Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      one_mul, hsq2]
  rcases zmod3_eq u₂ with rfl | rfl | rfl
  · rw [show (0 + 1 : ZMod 3) = 1 by decide, show (0 - 1 : ZMod 3) = 2 by decide,
      h0, h1, h2c, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, star_neg, mul_neg,
      mul_assoc, hinv2_mul]
    have hre : (-(zmodChar 3 u₁ * (1 / 2 : ℂ))).re = -(zmodChar 3 u₁).re / 2 := by
      rw [Complex.neg_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, complex_mul_ofReal_re]
      ring
    rw [hre, zmodChar_three_re u₁]
    rcases zmod3_eq u₁ with rfl | rfl | rfl
    · simp only [ite_true]; norm_num
    · rw [ite_eq_right (by decide : (1 : ZMod 3) ≠ 0),
        ite_eq_right (by decide : ((1 : ZMod 3), (0 : ZMod 3)) ≠ (0, 0))]; norm_num
    · rw [ite_eq_right (by decide : (2 : ZMod 3) ≠ 0),
        ite_eq_right (by decide : ((2 : ZMod 3), (0 : ZMod 3)) ≠ (0, 0))]; norm_num
  · rw [show (1 + 1 : ZMod 3) = 2 by decide, show (1 - 1 : ZMod 3) = 0 by decide,
      h1, h2c, h0, hinv2_norm, star_zero, mul_zero, Complex.zero_re, mul_zero, add_zero,
      ite_eq_right (by intro heq; cases heq)]
    norm_num
  · rw [show (2 + 1 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide,
      h2c, h0, h1, norm_neg, hinv2_norm, mul_zero, zero_mul, Complex.zero_re, mul_zero, add_zero,
      ite_eq_right (by intro heq; cases heq)]
    norm_num

/-- Exact Wigner `ℓ₁`-norm of the Strange state: `‖𝒲_{𝕊}‖₁ = 5 / 3`. -/
theorem wignerL1Norm_strangeState : wignerL1Norm 3 strangeState = 5 / 3 := by
  have h := wignerL1Norm_three_eq_one_sub_two_mul_neg isDensityMatrix_strangeState {(0, 0)}
    (fun u hu => by
      rw [Finset.mem_singleton.mp hu, wignerFunc_strangeState, ite_eq_left rfl]; norm_num)
    (fun u hu => by
      rw [wignerFunc_strangeState, ite_eq_right (Finset.notMem_singleton.mp hu)]; norm_num)
  rw [h, Finset.sum_singleton, wignerFunc_strangeState, ite_eq_left rfl]
  norm_num

/-- Exact Wigner function of the Norrell state `|ℕ⟩⟨ℕ|`:
`-1 / 6` at `(0, 0)` and `(0, 2)`, `+1 / 3` at `(0, 1)`, and `+1 / 6` at all other 6 points. -/
theorem wignerFunc_norrellState (u : ZMod 3 × ZMod 3) :
    wignerFunc 3 norrellState u =
      if u = (0, 0) ∨ u = (0, 2) then (-(1 / 6) : ℂ)
      else if u = (0, 1) then (1 / 3 : ℂ)
      else (1 / 6 : ℂ) := by
  rcases u with ⟨u₁, u₂⟩
  rw [norrellState, wignerFunc_three_pureState]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq6 : ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 6 : ℝ) : ℂ) = 6 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : norrellKet.ofLp 0 = -(1 / ((Real.sqrt 6 : ℝ) : ℂ)) := qutritKet_apply_zero _ _ _
  have h1 : norrellKet.ofLp 1 = 2 / ((Real.sqrt 6 : ℝ) : ℂ) := qutritKet_apply_one _ _ _
  have h2c : norrellKet.ofLp 2 = -(1 / ((Real.sqrt 6 : ℝ) : ℂ)) := qutritKet_apply_two _ _ _
  have h16_norm : ‖(1 : ℂ) / ((Real.sqrt 6 : ℝ) : ℂ)‖ ^ 2 = 1 / 6 := by
    simp only [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 6), div_pow, one_pow, h6]
  have h26_norm : ‖(2 : ℂ) / ((Real.sqrt 6 : ℝ) : ℂ)‖ ^ 2 = 2 / 3 := by
    simp only [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 6), div_pow, h6]
    norm_num
  have h16_mul :
      (1 / ((Real.sqrt 6 : ℝ) : ℂ)) * star (1 / ((Real.sqrt 6 : ℝ) : ℂ)) = (1 / 6 : ℂ) := by
    simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      one_mul, hsq6]
  have h21_mul :
      (2 / ((Real.sqrt 6 : ℝ) : ℂ)) * star (1 / ((Real.sqrt 6 : ℝ) : ℂ)) = (1 / 3 : ℂ) := by
    simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      mul_one, hsq6]
    norm_num
  have h12_mul :
      (1 / ((Real.sqrt 6 : ℝ) : ℂ)) * star (2 / ((Real.sqrt 6 : ℝ) : ℂ)) = (1 / 3 : ℂ) := by
    simp only [star_div₀, star_ofNat, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      one_mul, hsq6]
    norm_num
  rcases zmod3_eq u₂ with rfl | rfl | rfl
  · rw [show (0 + 1 : ZMod 3) = 1 by decide, show (0 - 1 : ZMod 3) = 2 by decide,
      h0, h1, h2c, norm_neg, h16_norm, star_neg, mul_neg, mul_assoc, h21_mul]
    have hre : (-(zmodChar 3 u₁ * (1 / 3 : ℂ))).re = -(zmodChar 3 u₁).re / 3 := by
      rw [Complex.neg_re, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, complex_mul_ofReal_re]
      ring
    rw [hre, zmodChar_three_re u₁]
    rcases zmod3_eq u₁ with rfl | rfl | rfl
    · simp only [ite_true, true_or]; norm_num
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
  · rw [show (1 + 1 : ZMod 3) = 2 by decide, show (1 - 1 : ZMod 3) = 0 by decide,
      h1, h2c, h0, h26_norm]
    have hprod :
        zmodChar 3 u₁ * -(1 / ((Real.sqrt 6 : ℝ) : ℂ)) * star (-(1 / ((Real.sqrt 6 : ℝ) : ℂ))) =
          zmodChar 3 u₁ * (1 / 6 : ℂ) := by
      rw [star_neg, ← h16_mul]; ring
    rw [hprod]
    have hre : (zmodChar 3 u₁ * (1 / 6 : ℂ)).re = (zmodChar 3 u₁).re / 6 := by
      rw [show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num, complex_mul_ofReal_re]; ring
    rw [hre, zmodChar_three_re u₁]
    rcases zmod3_eq u₁ with rfl | rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]; norm_num
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
  · rw [show (2 + 1 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide,
      h2c, h0, h1, norm_neg, h16_norm, mul_assoc, neg_mul, mul_neg, h12_mul]
    have hre : (-(zmodChar 3 u₁ * (1 / 3 : ℂ))).re = -(zmodChar 3 u₁).re / 3 := by
      rw [Complex.neg_re, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, complex_mul_ofReal_re]
      ring
    rw [hre, zmodChar_three_re u₁]
    rcases zmod3_eq u₁ with rfl | rfl | rfl
    · simp only [ite_true, or_true]; norm_num
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num

/-- Exact Wigner `ℓ₁`-norm of the Norrell state: `‖𝒲_{ℕ}‖₁ = 5 / 3`. -/
theorem wignerL1Norm_norrellState : wignerL1Norm 3 norrellState = 5 / 3 := by
  have h := wignerL1Norm_three_eq_one_sub_two_mul_neg isDensityMatrix_norrellState {(0, 0), (0, 2)}
    (fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [wignerFunc_norrellState, ite_eq_left hu]; norm_num)
    (fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      rw [wignerFunc_norrellState, ite_eq_right (not_or.mpr hu)]
      split_ifs <;> norm_num)
  rw [h, Finset.sum_pair (by decide), wignerFunc_norrellState, wignerFunc_norrellState]
  norm_num

/-- Exact Wigner function of the qutrit `𝕋` state (`main.tex:883`). -/
theorem wignerFunc_tMagicState (u : ZMod 3 × ZMod 3) :
    (wignerFunc 3 tMagicState u).re =
      if u = (1, 0) ∨ u = (2, 1) ∨ u = (1, 2) then (1 - 2 * Real.cos (Real.pi / 9)) / 9
      else if u = (0, 0) ∨ u = (1, 1) ∨ u = (0, 2) then (1 + 2 * Real.cos (2 * Real.pi / 9)) / 9
      else (1 + 2 * Real.cos (4 * Real.pi / 9)) / 9 := by
  rcases u with ⟨u₁, u₂⟩
  rw [tMagicState, wignerFunc_three_pureState, Complex.ofReal_re]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : tMagicKet.ofLp 0 =
      Complex.exp ((2 * Real.pi / 9 : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ) :=
    qutritKet_apply_zero _ _ _
  have h1 : tMagicKet.ofLp 1 = 1 / ((Real.sqrt 3 : ℝ) : ℂ) := qutritKet_apply_one _ _ _
  have h2c : tMagicKet.ofLp 2 =
      Complex.exp ((-(2 * Real.pi / 9) : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ) :=
    qutritKet_apply_two _ _ _
  have hexp_norm (θ : ℝ) :
      ‖Complex.exp ((θ : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ)‖ ^ 2 = 1 / 3 := by
    simp only [norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, one_pow, h3]
  have h1_norm : ‖(1 : ℂ) / ((Real.sqrt 3 : ℝ) : ℂ)‖ ^ 2 = 1 / 3 := by
    simp only [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, one_pow, h3]
  have hstar_exp (θ : ℝ) :
      star (Complex.exp ((θ : ℝ) * Complex.I)) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hcos_8pi9 : Real.cos (8 * Real.pi / 9) = -Real.cos (Real.pi / 9) := by
    rw [show (8 * Real.pi / 9 : ℝ) = Real.pi - Real.pi / 9 by ring, Real.cos_pi_sub]
  have hcos_14pi9 : Real.cos (14 * Real.pi / 9) = Real.cos (4 * Real.pi / 9) := by
    rw [show (14 * Real.pi / 9 : ℝ) = 2 * Real.pi - 4 * Real.pi / 9 by ring,
      Real.cos_two_pi_sub]
  have hcos_neg4pi9 : Real.cos (-(4 * Real.pi / 9)) = Real.cos (4 * Real.pi / 9) :=
    Real.cos_neg _
  have hprod_re (α β : ℝ) :
      (Complex.exp ((α : ℝ) * Complex.I) *
        (Complex.exp ((β : ℝ) * Complex.I) / (3 : ℂ))).re = Real.cos (α + β) / 3 := by
    rw [mul_div_assoc', ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re,
      Complex.exp_ofReal_mul_I_re]
  rcases zmod3_eq u₂ with rfl | rfl | rfl
  · rw [show (0 + 1 : ZMod 3) = 1 by decide, show (0 - 1 : ZMod 3) = 2 by decide,
      h0, h1, h2c, hexp_norm]
    have hmul :
        (1 / ((Real.sqrt 3 : ℝ) : ℂ)) *
          star (Complex.exp ((-(2 * Real.pi / 9) : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ)) =
        Complex.exp ((2 * Real.pi / 9 : ℝ) * Complex.I) / (3 : ℂ) := by
      rw [star_div₀, hstar_exp, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, one_mul,
        hsq3]
      simp
    rw [mul_assoc, hmul]
    rcases zmod3_eq u₁ with rfl | rfl | rfl
    · rw [zmodChar_three_zero, one_mul, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re,
        ite_eq_right (by decide), ite_eq_left (by decide)]
      ring
    · rw [zmodChar_three_one_eq_exp, hprod_re,
        show 2 * Real.pi / 3 + 2 * Real.pi / 9 = 8 * Real.pi / 9 by ring, hcos_8pi9,
        ite_eq_left (by decide)]
      ring
    · rw [zmodChar_three_two_eq_exp, hprod_re,
        show 4 * Real.pi / 3 + 2 * Real.pi / 9 = 14 * Real.pi / 9 by ring, hcos_14pi9,
        ite_eq_right (by decide), ite_eq_right (by decide)]
      ring
  · rw [show (1 + 1 : ZMod 3) = 2 by decide, show (1 - 1 : ZMod 3) = 0 by decide,
      h1, h2c, h0, h1_norm]
    have hmul :
        (Complex.exp ((-(2 * Real.pi / 9) : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ)) *
          star (Complex.exp ((2 * Real.pi / 9 : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ)) =
        Complex.exp ((-(4 * Real.pi / 9) : ℝ) * Complex.I) / (3 : ℂ) := by
      rw [star_div₀, hstar_exp, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
        ← Complex.exp_add, ← add_mul, hsq3]
      congr 2; push_cast; ring
    rw [mul_assoc, hmul]
    rcases zmod3_eq u₁ with rfl | rfl | rfl
    · rw [zmodChar_three_zero, one_mul, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re, hcos_neg4pi9,
        ite_eq_right (by decide), ite_eq_right (by decide)]
      ring
    · rw [zmodChar_three_one_eq_exp, hprod_re,
        show 2 * Real.pi / 3 + -(4 * Real.pi / 9) = 2 * Real.pi / 9 by ring,
        ite_eq_right (by decide), ite_eq_left (by decide)]
      ring
    · rw [zmodChar_three_two_eq_exp, hprod_re,
        show 4 * Real.pi / 3 + -(4 * Real.pi / 9) = 8 * Real.pi / 9 by ring, hcos_8pi9,
        ite_eq_left (by decide)]
      ring
  · rw [show (2 + 1 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide,
      h2c, h0, h1, hexp_norm]
    have hmul :
        (Complex.exp ((2 * Real.pi / 9 : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ)) *
          star (1 / ((Real.sqrt 3 : ℝ) : ℂ)) =
        Complex.exp ((2 * Real.pi / 9 : ℝ) * Complex.I) / (3 : ℂ) := by
      rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, mul_one,
        hsq3]
    rw [mul_assoc, hmul]
    rcases zmod3_eq u₁ with rfl | rfl | rfl
    · rw [zmodChar_three_zero, one_mul, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re,
        ite_eq_right (by decide), ite_eq_left (by decide)]
      ring
    · rw [zmodChar_three_one_eq_exp, hprod_re,
        show 2 * Real.pi / 3 + 2 * Real.pi / 9 = 8 * Real.pi / 9 by ring, hcos_8pi9,
        ite_eq_left (by decide)]
      ring
    · rw [zmodChar_three_two_eq_exp, hprod_re,
        show 4 * Real.pi / 3 + 2 * Real.pi / 9 = 14 * Real.pi / 9 by ring, hcos_14pi9,
        ite_eq_right (by decide), ite_eq_right (by decide)]
      ring

/-- Exact Wigner `ℓ₁`-norm of the qutrit `𝕋` state: `‖𝒲_{𝕋}‖₁ = (1 + 4 cos(π / 9)) / 3`. -/
theorem wignerL1Norm_tMagicState :
    wignerL1Norm 3 tMagicState = (1 + 4 * Real.cos (Real.pi / 9)) / 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pi9_gt : 1 / 2 < Real.cos (Real.pi / 9) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_2pi9_pos : 0 < Real.cos (2 * Real.pi / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_4pi9_pos : 0 < Real.cos (4 * Real.pi / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let S : Finset (ZMod 3 × ZMod 3) := {(1, 0), (2, 1), (1, 2)}
  have h := wignerL1Norm_three_eq_one_sub_two_mul_neg isDensityMatrix_tMagicState S
    (fun u hu => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rw [wignerFunc_tMagicState, ite_eq_left hu]
      linarith)
    (fun u hu => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      rw [wignerFunc_tMagicState, ite_eq_right (by tauto)]
      split_ifs <;> linarith)
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [wignerFunc_tMagicState, ite_true, true_or, or_true]
  ring

/-- Exact Wigner function of the qutrit `ℍ` state (`main.tex:884`). -/
theorem wignerFunc_hMagicState (u : ZMod 3 × ZMod 3) :
    (wignerFunc 3 hMagicState u).re =
      if u = (1, 1) ∨ u = (2, 1) ∨ u = (1, 2) ∨ u = (2, 2) then
        -Real.sqrt 3 / (3 * (6 + 2 * Real.sqrt 3))
      else if u = (0, 0) then 1 / 3
      else (3 + 2 * Real.sqrt 3) / (3 * (6 + 2 * Real.sqrt 3)) := by
  rcases u with ⟨u₁, u₂⟩
  rw [hMagicState, wignerFunc_three_pureState, Complex.ofReal_re]
  set D : ℝ := 6 + 2 * Real.sqrt 3
  have hD_pos : 0 < D := by positivity
  have hD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
  have hD_mul : ((Real.sqrt D : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ) = (D : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hD_pos)]
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : hMagicKet.ofLp 0 = (((Real.sqrt 3 + 1 : ℝ) : ℂ)) / ((Real.sqrt D : ℝ) : ℂ) :=
    qutritKet_apply_zero _ _ _
  have h1 : hMagicKet.ofLp 1 = 1 / ((Real.sqrt D : ℝ) : ℂ) := qutritKet_apply_one _ _ _
  have h2c : hMagicKet.ofLp 2 = 1 / ((Real.sqrt D : ℝ) : ℂ) := qutritKet_apply_two _ _ _
  have h0_norm : ‖(((Real.sqrt 3 + 1 : ℝ) : ℂ)) / ((Real.sqrt D : ℝ) : ℂ)‖ ^ 2 =
      (4 + 2 * Real.sqrt 3) / D := by
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 + 1),
      abs_of_nonneg (Real.sqrt_nonneg D), div_pow, hD_sq]
    congr 1; nlinarith [h3_sq]
  have h1_norm : ‖(1 : ℂ) / ((Real.sqrt D : ℝ) : ℂ)‖ ^ 2 = 1 / D := by
    simp only [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg D), div_pow, one_pow, hD_sq]
  have h11_mul :
      (1 / ((Real.sqrt D : ℝ) : ℂ)) * star (1 / ((Real.sqrt D : ℝ) : ℂ)) = ((1 / D : ℝ) : ℂ) := by
    simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      one_mul, hD_mul, Complex.ofReal_div, Complex.ofReal_one]
  have h10_mul :
      (1 / ((Real.sqrt D : ℝ) : ℂ)) *
        star (((Real.sqrt 3 + 1 : ℝ) : ℂ) / ((Real.sqrt D : ℝ) : ℂ)) =
      (((Real.sqrt 3 + 1) / D : ℝ) : ℂ) := by
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, one_mul,
      hD_mul, Complex.ofReal_div]
  have h01_mul :
      (((Real.sqrt 3 + 1 : ℝ) : ℂ) / ((Real.sqrt D : ℝ) : ℂ)) *
        star (1 / ((Real.sqrt D : ℝ) : ℂ)) =
      (((Real.sqrt 3 + 1) / D : ℝ) : ℂ) := by
    simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      mul_one, hD_mul, Complex.ofReal_div]
  rcases zmod3_eq u₂ with rfl | rfl | rfl
  · rw [show (0 + 1 : ZMod 3) = 1 by decide, show (0 - 1 : ZMod 3) = 2 by decide,
      h0, h1, h2c, h0_norm, mul_assoc, h11_mul, complex_mul_ofReal_re, zmodChar_three_re u₁]
    rcases zmod3_eq u₁ with rfl | rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
      field_simp [ne_of_gt hD_pos]; dsimp only [D]; ring
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      field_simp [ne_of_gt hD_pos]; ring
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      field_simp [ne_of_gt hD_pos]; ring
  · rw [show (1 + 1 : ZMod 3) = 2 by decide, show (1 - 1 : ZMod 3) = 0 by decide,
      h1, h2c, h0, h1_norm, mul_assoc, h10_mul, complex_mul_ofReal_re, zmodChar_three_re u₁]
    rcases zmod3_eq u₁ with rfl | rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
      field_simp [ne_of_gt hD_pos]; ring
    · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      field_simp [ne_of_gt hD_pos]; ring
    · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      field_simp [ne_of_gt hD_pos]; ring
  · rw [show (2 + 1 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide,
      h2c, h0, h1, h1_norm, mul_assoc, h01_mul, complex_mul_ofReal_re, zmodChar_three_re u₁]
    rcases zmod3_eq u₁ with rfl | rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
      field_simp [ne_of_gt hD_pos]; ring
    · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      field_simp [ne_of_gt hD_pos]; ring
    · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      field_simp [ne_of_gt hD_pos]; ring

/-- Exact Wigner `ℓ₁`-norm of the qutrit `ℍ` state: `‖𝒲_{ℍ}‖₁ = (1 + 2 √3) / 3`. -/
theorem wignerL1Norm_hMagicState :
    wignerL1Norm 3 hMagicState = (1 + 2 * Real.sqrt 3) / 3 := by
  have hD_pos : 0 < 6 + 2 * Real.sqrt 3 := by positivity
  let S : Finset (ZMod 3 × ZMod 3) := {(1, 1), (2, 1), (1, 2), (2, 2)}
  have h := wignerL1Norm_three_eq_one_sub_two_mul_neg isDensityMatrix_hMagicState S
    (fun u hu => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rw [wignerFunc_hMagicState, ite_eq_left hu]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.sqrt_nonneg 3]) (by positivity))
    (fun u hu => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      rw [wignerFunc_hMagicState, ite_eq_right (by tauto)]
      split_ifs <;> positivity)
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [wignerFunc_hMagicState, ite_true, true_or, or_true]
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [ne_of_gt hD_pos]
  nlinarith [h3_sq]

/-! ### Exact mana hierarchy (`main.tex:895`) and Theorem 3 (`main.tex:847`) counterexample -/

/-- The Strange and Norrell states have identical magic mana (`main.tex:860, 895`). -/
theorem magicMana_strangeState_eq_norrellState :
    magicMana 3 strangeState = magicMana 3 norrellState := by
  rw [magicMana_eq_logb, magicMana_eq_logb, wignerL1Norm_strangeState, wignerL1Norm_norrellState]

/-- **Exact qutrit mana hierarchy (`main.tex:895`)**:
`ℳ(|𝕊⟩) = ℳ(|ℕ⟩) > ℳ(|𝕋⟩) > ℳ(|ℍ⟩) > 0`. -/
theorem magicMana_hierarchy :
    magicMana 3 strangeState = magicMana 3 norrellState ∧
    magicMana 3 tMagicState < magicMana 3 norrellState ∧
    magicMana 3 hMagicState < magicMana 3 tMagicState ∧
    0 < magicMana 3 hMagicState := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_lt_1 : Real.cos (Real.pi / 9) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_gt : Real.sqrt 3 / 2 < Real.cos (Real.pi / 9) := by
    rw [← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hH_gt_1 : 1 < wignerL1Norm 3 hMagicState := by
    rw [wignerL1Norm_hMagicState]; linarith
  have hH_lt_T : wignerL1Norm 3 hMagicState < wignerL1Norm 3 tMagicState := by
    rw [wignerL1Norm_hMagicState, wignerL1Norm_tMagicState]; linarith
  have hT_lt_N : wignerL1Norm 3 tMagicState < wignerL1Norm 3 norrellState := by
    rw [wignerL1Norm_tMagicState, wignerL1Norm_norrellState]; linarith
  refine ⟨magicMana_strangeState_eq_norrellState, ?_, ?_, ?_⟩
  · rw [magicMana_eq_logb, magicMana_eq_logb]
    exact Real.logb_lt_logb (by norm_num) (by linarith) hT_lt_N
  · rw [magicMana_eq_logb, magicMana_eq_logb]
    exact Real.logb_lt_logb (by norm_num) (by linarith) hH_lt_T
  · rw [magicMana_eq_logb]
    exact Real.logb_pos (by norm_num) hH_gt_1

/-- **Counterexample to the inverted ratio in Theorem 3 (`main.tex:847`)**: for the genuine qutrit
magic states `|𝕊⟩` and `|ℍ⟩` (which satisfy every standing hypothesis of Theorem 3), the actual
asymptotic exact conversion rate `R_{PWPq}(|𝕊⟩ → |ℍ⟩) = ℳ(|𝕊⟩) / ℳ(|ℍ⟩) > 1` is strictly
different from the inverted fraction `ℳ(|ℍ⟩) / ℳ(|𝕊⟩) < 1` printed at `main.tex:847`. -/
theorem counterexample_thm_reversible_inverted_ratio :
    asymptoticPWPqRate 3 3 strangeState hMagicState ≠
      magicMana 3 hMagicState / magicMana 3 strangeState := by
  obtain ⟨hSN, hTN, hHT, hHpos⟩ := magicMana_hierarchy
  have hSpos : 0 < magicMana 3 strangeState := by linarith
  have hne : magicMana 3 strangeState ≠ magicMana 3 hMagicState := by linarith
  exact asymptoticPWPqRate_ne_inverted_ratio odd_three odd_three
    isDensityMatrix_strangeState isDensityMatrix_hMagicState hSpos hHpos hne

/-- Concrete witness that `1 < R_{PWPq}(|𝕊⟩ → |ℍ⟩)` whereas `ℳ(|ℍ⟩) / ℳ(|𝕊⟩) < 1`. -/
theorem asymptoticPWPqRate_strange_to_hMagic_gt_one :
    1 < asymptoticPWPqRate 3 3 strangeState hMagicState ∧
      magicMana 3 hMagicState / magicMana 3 strangeState < 1 := by
  obtain ⟨hSN, hTN, hHT, hHpos⟩ := magicMana_hierarchy
  have hSpos : 0 < magicMana 3 strangeState := by linarith
  rw [asymptoticPWPqRate_eq odd_three odd_three
    isDensityMatrix_strangeState isDensityMatrix_hMagicState hSpos hHpos]
  exact ⟨(one_lt_div hHpos).mpr (by linarith), (div_lt_one hSpos).mpr (by linarith)⟩

/-- Exact `PWPq` infeasibility against the mana ordering (`main.tex:894`): neither `|𝕋⟩ → |𝕊⟩` nor
`|ℍ⟩ → |𝕋⟩` can be performed exactly by any `PWPq` operation. -/
theorem not_exists_pwpq_against_mana_hierarchy :
    (¬ ∃ N : Matrix (ZMod 3) (ZMod 3) ℂ →ₗ[ℂ] Matrix (ZMod 3) (ZMod 3) ℂ,
        IsPWPq 3 3 N ∧ N tMagicState = strangeState) ∧
    (¬ ∃ N : Matrix (ZMod 3) (ZMod 3) ℂ →ₗ[ℂ] Matrix (ZMod 3) (ZMod 3) ℂ,
        IsPWPq 3 3 N ∧ N hMagicState = tMagicState) := by
  obtain ⟨hSN, hTN, hHT, _⟩ := magicMana_hierarchy
  rw [exists_pwpq_map_iff_magicMana_le odd_three odd_three
      isDensityMatrix_tMagicState isDensityMatrix_strangeState,
    exists_pwpq_map_iff_magicMana_le odd_three odd_three
      isDensityMatrix_hMagicState isDensityMatrix_tMagicState]
  exact ⟨by linarith, by linarith⟩

/-! ### Physical implementability asymmetry: `ν(|𝕊⟩ → |ℕ⟩) = 0` vs. `ν(|ℕ⟩ → |𝕊⟩) ≥ 1 > 0` -/

/-- Exact operator identity `|𝕊⟩⟨𝕊| = (1 / 2) (I - A_{(0, 0)})`. -/
theorem strangeState_eq_half_one_sub_phaseSpacePoint_zero :
    strangeState = (1 / 2 : ℂ) • (1 - phaseSpacePoint 3 (0, 0)) := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hstar_inv2 : star (1 / ((Real.sqrt 2 : ℝ) : ℂ)) = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]
  have hmul_inv2 :
      (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [div_mul_div_comm, one_mul, hsq2]
  have h0 : strangeKet.ofLp 0 = 0 := qutritKet_apply_zero _ _ _
  have h1 : strangeKet.ofLp 1 = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := qutritKet_apply_one _ _ _
  have h2 : strangeKet.ofLp 2 = -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) := qutritKet_apply_two _ _ _
  ext j k
  simp only [strangeState, pureState_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    phaseSpacePoint_apply odd_three, smul_eq_mul, mul_zero, zero_mul, zmodChar_three_zero]
  rcases zmod3_eq j with rfl | rfl | rfl <;> rcases zmod3_eq k with rfl | rfl | rfl <;>
    simp only [h0, h1, h2, star_zero, star_neg, hstar_inv2, neg_mul, mul_neg, neg_neg,
      zero_mul, mul_zero, hmul_inv2,
      show (0 : ZMod 3) - 0 = 0 by decide, show (0 : ZMod 3) - 1 = 2 by decide,
      show (0 : ZMod 3) - 2 = 1 by decide,
      ite_true, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide, ite_false] <;>
    norm_num

/-- Rank-2 spectral decomposition of `I - |𝕊⟩⟨𝕊| = |0⟩⟨0| + |+₁₂⟩⟨+₁₂|`. -/
private theorem one_sub_strangeState_eq_sum_pureState :
    (1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState =
      pureState (qutritKet 1 0 0) +
        pureState (qutritKet 0 (1 / ((Real.sqrt 2 : ℝ) : ℂ)) (1 / ((Real.sqrt 2 : ℝ) : ℂ))) := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hstar_inv2 : star (1 / ((Real.sqrt 2 : ℝ) : ℂ)) = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]
  have hmul_inv2 :
      (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [div_mul_div_comm, one_mul, hsq2]
  have hs0 : strangeKet.ofLp 0 = 0 := qutritKet_apply_zero _ _ _
  have hs1 : strangeKet.ofLp 1 = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := qutritKet_apply_one _ _ _
  have hs2 : strangeKet.ofLp 2 = -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) := qutritKet_apply_two _ _ _
  ext j k
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, strangeState, pureState_apply]
  rcases zmod3_eq j with rfl | rfl | rfl <;> rcases zmod3_eq k with rfl | rfl | rfl <;>
    simp only [hs0, hs1, hs2, qutritKet_apply_zero, qutritKet_apply_one, qutritKet_apply_two,
      star_zero, star_one, star_neg, hstar_inv2, neg_mul, mul_neg, neg_neg, zero_mul, mul_zero,
      hmul_inv2, ite_true,
      show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide, ite_false] <;>
    norm_num

/-- The orthogonal complement `I - |𝕊⟩⟨𝕊|` is positive semidefinite. -/
theorem posSemidef_one_sub_strangeState :
    ((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState).PosSemidef := by
  rw [one_sub_strangeState_eq_sum_pureState]
  exact (posSemidef_pureState _).add (posSemidef_pureState _)

/-- Auxiliary mixed stabilizer state `σ₀ = (1 / 4) I + (1 / 4) |+₀⟩⟨+₀|` used to build an explicit
`CPTP-PWP` channel transforming `|𝕊⟩` to `|ℕ⟩`. -/
noncomputable def strangeToNorrellAuxState : Matrix (ZMod 3) (ZMod 3) ℂ :=
  (1 / 4 : ℂ) • (1 : Matrix (ZMod 3) (ZMod 3) ℂ) + (1 / 4 : ℂ) • plusZeroState

/-- `σ₀` is a density matrix. -/
theorem isDensityMatrix_strangeToNorrellAuxState :
    IsDensityMatrix strangeToNorrellAuxState := by
  have hq : (0 : ℂ) ≤ (1 / 4 : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  constructor
  · exact (Matrix.PosSemidef.one.smul hq).add (isDensityMatrix_plusZeroState.posSemidef.smul hq)
  · rw [strangeToNorrellAuxState, trace_add, trace_smul, trace_smul, trace_one, ZMod.card,
      isDensityMatrix_plusZeroState.trace_eq_one]
    simp; norm_num

/-- Explicit measure-and-prepare channel `𝒩_{𝕊→ℕ}(X) = Tr(|𝕊⟩⟨𝕊| X) |ℕ⟩⟨ℕ| + Tr((I - |𝕊⟩⟨𝕊|) X) σ₀`
transforming `|𝕊⟩` to `|ℕ⟩` physically (`CPTP-PWP`, `main.tex:894`). -/
noncomputable def strangeToNorrellMap :
    Matrix (ZMod 3) (ZMod 3) ℂ →ₗ[ℂ] Matrix (ZMod 3) (ZMod 3) ℂ where
  toFun X :=
    (strangeState * X).trace • norrellState +
      (((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState) * X).trace • strangeToNorrellAuxState
  map_add' X Y := by
    simp only [Matrix.mul_add, trace_add, add_smul]
    abel
  map_smul' c X := by
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

/-- `strangeToNorrellMap` is a physical `CPTP-PWP` channel. -/
theorem isCPTPPWP_strangeToNorrellMap : IsCPTPPWP 3 3 strangeToNorrellMap := by
  have hchoi :
      choiMatrix strangeToNorrellMap =
        strangeStateᵀ ⊗ₖ norrellState +
          ((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState)ᵀ ⊗ₖ strangeToNorrellAuxState := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [choiMatrix_apply]
    change ((strangeState * Matrix.single i j 1).trace • norrellState +
        (((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState) * Matrix.single i j 1).trace •
          strangeToNorrellAuxState) k l = _
    have htr (A : Matrix (ZMod 3) (ZMod 3) ℂ) :
        (A * Matrix.single i j (1 : ℂ)).trace = A j i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single j (fun a _ ha => Finset.sum_eq_zero fun b _ => by
        simp [Ne.symm ha]) (by simp)]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
    simp [Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply, transpose_apply, htr,
      Matrix.one_apply, eq_comm]
  have hCP : IsCompletelyPositive strangeToNorrellMap := by
    rw [isCompletelyPositive_iff_choiMatrix_posSemidef, hchoi]
    exact (posSemidef_kronecker isDensityMatrix_strangeState.posSemidef.transpose
        isDensityMatrix_norrellState.posSemidef).add
      (posSemidef_kronecker posSemidef_one_sub_strangeState.transpose
        isDensityMatrix_strangeToNorrellAuxState.posSemidef)
  have hTP : IsTracePreserving strangeToNorrellMap := by
    rw [isTracePreserving_iff]
    intro X
    change ((strangeState * X).trace • norrellState +
        (((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState) * X).trace •
          strangeToNorrellAuxState).trace = X.trace
    rw [trace_add, trace_smul, trace_smul, isDensityMatrix_norrellState.trace_eq_one,
      isDensityMatrix_strangeToNorrellAuxState.trace_eq_one, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, ← trace_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have hPWP : IsCompletelyPWP 3 3 strangeToNorrellMap := by
    rw [isCompletelyPWP_iff_stochasticWignerMatrix_nonneg odd_three]
    intro v u
    rw [stochasticWignerMatrix_apply]
    change (0 : ℂ) ≤ wignerFunc 3
      ((strangeState * phaseSpacePoint 3 u).trace • norrellState +
        (((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState) * phaseSpacePoint 3 u).trace •
          strangeToNorrellAuxState) v
    rw [wignerFunc_add, wignerFunc_smul, wignerFunc_smul]
    have htrS : (strangeState * phaseSpacePoint 3 u).trace = 3 * wignerFunc 3 strangeState u := by
      rw [trace_mul_comm, wignerFunc_eq_trace]
      have h3 : (3 : ℂ) ≠ 0 := by norm_num
      push_cast
      field_simp [h3]
    have htrC : (((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState) * phaseSpacePoint 3 u).trace =
        1 - 3 * wignerFunc 3 strangeState u := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_phaseSpacePoint odd_three u, htrS]
    have hWσ0 : wignerFunc 3 strangeToNorrellAuxState v =
        if v.1 = 0 then (1 / 6 : ℂ) else (1 / 12 : ℂ) := by
      rw [strangeToNorrellAuxState, wignerFunc_add, wignerFunc_smul, wignerFunc_smul,
        wignerFunc_plusZeroState v]
      have hW1 : wignerFunc 3 (1 : Matrix (ZMod 3) (ZMod 3) ℂ) v = (1 / 3 : ℂ) := by
        rw [wignerFunc_eq_trace, Matrix.mul_one, trace_phaseSpacePoint odd_three v]
        norm_num
      rw [hW1]
      by_cases hv1 : v.1 = 0 <;> simp [hv1] <;> norm_num
    rw [htrS, htrC, wignerFunc_strangeState u, wignerFunc_norrellState v, hWσ0]
    by_cases hu : u = (0, 0)
    · rw [ite_eq_left hu]
      by_cases hv : v = (0, 0) ∨ v = (0, 2)
      · have hv1 : v.1 = 0 := by rcases hv with rfl | rfl <;> rfl
        rw [ite_eq_left hv, ite_eq_left hv1]
        have heq : 3 * (-(1 / 3) : ℂ) * -(1 / 6) + (1 - 3 * -(1 / 3)) * (1 / 6) =
            ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [heq]; exact Complex.zero_le_real.mpr (by norm_num)
      · rw [ite_eq_right hv]
        by_cases hv01 : v = (0, 1)
        · subst hv01
          have heq : 3 * (-(1 / 3) : ℂ) * (1 / 3) + (1 - 3 * -(1 / 3)) * (1 / 6) = 0 := by ring
          simp only [ite_true]; rw [heq]
        · rw [ite_eq_right hv01]
          have hv1 : v.1 ≠ 0 := by
            rcases v with ⟨v₁, v₂⟩
            intro h; dsimp only at h; subst h
            rcases zmod3_eq v₂ with rfl | rfl | rfl
            · exact hv (Or.inl rfl)
            · exact hv01 rfl
            · exact hv (Or.inr rfl)
          rw [ite_eq_right hv1]
          have heq : 3 * (-(1 / 3) : ℂ) * (1 / 6) + (1 - 3 * -(1 / 3)) * (1 / 12) = 0 := by ring
          rw [heq]
    · rw [ite_eq_right hu]
      by_cases hv : v = (0, 0) ∨ v = (0, 2)
      · have hv1 : v.1 = 0 := by rcases hv with rfl | rfl <;> rfl
        rw [ite_eq_left hv, ite_eq_left hv1]
        have heq : 3 * (1 / 6 : ℂ) * -(1 / 6) + (1 - 3 * (1 / 6)) * (1 / 6) = 0 := by ring
        rw [heq]
      · rw [ite_eq_right hv]
        by_cases hv01 : v = (0, 1)
        · subst hv01
          simp only [ite_true]
          have heq : 3 * (1 / 6 : ℂ) * (1 / 3) + (1 - 3 * (1 / 6)) * (1 / 6) =
              ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
          rw [heq]; exact Complex.zero_le_real.mpr (by norm_num)
        · rw [ite_eq_right hv01]
          have hv1 : v.1 ≠ 0 := by
            rcases v with ⟨v₁, v₂⟩
            intro h; dsimp only at h; subst h
            rcases zmod3_eq v₂ with rfl | rfl | rfl
            · exact hv (Or.inl rfl)
            · exact hv01 rfl
            · exact hv (Or.inr rfl)
          rw [ite_eq_right hv1]
          have heq : 3 * (1 / 6 : ℂ) * (1 / 6) + (1 - 3 * (1 / 6)) * (1 / 12) =
              ((1 / 8 : ℝ) : ℂ) := by push_cast; ring
          rw [heq]; exact Complex.zero_le_real.mpr (by norm_num)
  exact ⟨⟨hCP, hTP⟩, hPWP⟩

/-- `strangeToNorrellMap` maps `|𝕊⟩⟨𝕊|` exactly to `|ℕ⟩⟨ℕ|`. -/
theorem strangeToNorrellMap_strangeState :
    strangeToNorrellMap strangeState = norrellState := by
  have htr_self : (strangeState * strangeState).trace = 1 := by
    have hnorm : star strangeKet.ofLp ⬝ᵥ strangeKet.ofLp = (1 : ℂ) := by
      have h := EuclideanSpace.inner_eq_star_dotProduct strangeKet strangeKet
      rw [inner_self_eq_norm_sq_to_K, norm_strangeKet] at h
      rw [dotProduct_comm]
      simpa using h.symm
    have hmul : strangeState *ᵥ strangeKet.ofLp = strangeKet.ofLp := by
      ext j
      simp only [strangeState, mulVec, dotProduct, pureState_apply]
      calc ∑ k : ZMod 3, strangeKet.ofLp j * star (strangeKet.ofLp k) * strangeKet.ofLp k
          = strangeKet.ofLp j * ∑ k : ZMod 3, star (strangeKet.ofLp k) * strangeKet.ofLp k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = strangeKet.ofLp j * (star strangeKet.ofLp ⬝ᵥ strangeKet.ofLp) := rfl
        _ = strangeKet.ofLp j := by rw [hnorm, mul_one]
    rw [strangeState, trace_mul_pureState, ← strangeState, hmul, hnorm]
  have htr_comp : (((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState) * strangeState).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, isDensityMatrix_strangeState.trace_eq_one,
      htr_self, sub_self]
  change (strangeState * strangeState).trace • norrellState +
      (((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState) * strangeState).trace •
        strangeToNorrellAuxState = norrellState
  rw [htr_self, htr_comp, one_smul, zero_smul, add_zero]

/-- **Physical implementability of `|𝕊⟩ → |ℕ⟩` vanishes (`main.tex:894`)**:
`ν(|𝕊⟩ → |ℕ⟩) = 0`. -/
theorem physicalImplementability_strange_to_norrell :
    physicalImplementability 3 3 strangeState norrellState = 0 := by
  rw [physicalImplementability_eq_zero_iff odd_three odd_three
    isDensityMatrix_strangeState isDensityMatrix_norrellState
    (le_of_eq magicMana_strangeState_eq_norrellState.symm)]
  exact ⟨strangeToNorrellMap, isCPTPPWP_strangeToNorrellMap, strangeToNorrellMap_strangeState⟩

/-- Every exact quasi-probability decomposition transforming `|ℕ⟩` to `|𝕊⟩` has sampling overhead
`γ ≥ 2` (so `c ≥ 3 / 2`). -/
theorem two_le_of_hasQuasiProbDecomp_norrell_to_strange {γ : ℝ}
    (hγ : HasQuasiProbDecomp 3 3 norrellState strangeState γ) : 2 ≤ γ := by
  have hsdp := (isApproxSDPFeasible_iff 3 3 norrellState strangeState 0 ((γ + 1) / 2)).mp <|
    (hasApproxQuasiProbDecomp_iff_sdpFeasible odd_three odd_three
      isDensityMatrix_norrellState isDensityMatrix_strangeState le_rfl γ).mp
      ((hasQuasiProbDecomp_iff_approx 3 3 norrellState strangeState γ).mp hγ)
  set c : ℝ := (γ + 1) / 2
  rcases hsdp with ⟨J₁, J₂, hJ₁, hJ₂, htr₁, htr₂, hW₁, hW₂, hWsub, hlo_l, hlo_u⟩
  let N₁ := ofChoiMatrix J₁
  let N₂ := ofChoiMatrix J₂
  let N := ofChoiMatrix (J₁ - J₂)
  have hN_sub : N = N₁ - N₂ := ofChoiMatrix_sub J₁ J₂
  have hN_map : N norrellState = strangeState := by
    have h0 : N norrellState - strangeState = 0 := by
      rw [ofChoiMatrix_eq_partialTraceLeft]
      simp only [Complex.ofReal_zero, zero_smul, neg_zero] at hlo_l hlo_u
      exact le_antisymm hlo_u hlo_l
    exact sub_eq_zero.mp h0
  have hN_TP : IsTracePreserving N := by
    have hptr_sub : partialTraceRight (J₁ - J₂) = partialTraceRight J₁ - partialTraceRight J₂ := by
      ext a b
      simp [partialTraceRight_apply, Finset.sum_sub_distrib]
    rw [isTracePreserving_iff_partialTraceRight_choiMatrix, choiMatrix_ofChoiMatrix,
      hptr_sub, htr₁, htr₂, ← sub_smul, ← Complex.ofReal_sub]
    simp
  have hN_PWP : IsPWPq 3 3 N := by
    refine ⟨?_, hN_TP, (isCompletelyPWP_iff_stochasticWignerMatrix_nonneg odd_three N).mpr hWsub⟩
    exact (stochasticWignerMatrix_real_iff_isHermitianPreserving odd_three odd_three N).mp
      fun v u => ((Complex.le_def.mp (hWsub v u)).2).symm
  have hW_sto : IsColStochastic (stochasticWignerMatrix 3 3 N) :=
    (isPWPq_iff_colStochastic odd_three odd_three N).mp hN_PWP
  -- Row `(0, 0)` of `W_N`: entries `0 ≤ w u ≤ 1`
  let w : ZMod 3 × ZMod 3 → ℝ := fun u => (stochasticWignerMatrix 3 3 N (0, 0) u).re
  have hw_nn (u : ZMod 3 × ZMod 3) : 0 ≤ w u := (Complex.le_def.mp (hW_sto.nonneg (0, 0) u)).1
  have hw_le_one (u : ZMod 3 × ZMod 3) : w u ≤ 1 := by
    have hsum := congrArg Complex.re (hW_sto.colSum u)
    rw [Complex.re_sum, Complex.one_re] at hsum
    rw [← hsum]
    exact Finset.single_le_sum (fun v _ => (Complex.le_def.mp (hW_sto.nonneg v u)).1)
      (Finset.mem_univ (0, 0))
  -- From `W_N W_ℕ = W_𝕊` at `(0, 0)`, force `w (0, 0) = 1` and `w (0, 2) = 1`
  have hrow0 : (∑ u : ZMod 3 × ZMod 3, w u * (wignerFunc 3 norrellState u).re) = -(1 / 3) := by
    have hv := congrFun (stochasticWignerMatrix_mulVec odd_three N norrellState) (0, 0)
    rw [hN_map] at hv
    have hre := congrArg Complex.re hv
    simp only [mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
      stochasticWignerVec_apply] at hre
    have hN_im (u : ZMod 3 × ZMod 3) : (wignerFunc 3 norrellState u).im = 0 := by
      rw [← stochasticWignerVec_apply]
      exact (stochasticWignerVec_real_iff_isHermitian odd_three norrellState).mpr
        isDensityMatrix_norrellState.posSemidef.isHermitian u
    have hlhs :
        (∑ u : ZMod 3 × ZMod 3, w u * (wignerFunc 3 norrellState u).re) =
          (wignerFunc 3 strangeState (0, 0)).re := by
      rw [← hre]
      refine Finset.sum_congr rfl fun u _ => by rw [hN_im u, mul_zero, sub_zero]
    rw [hlhs, wignerFunc_strangeState, ite_eq_left rfl]
    norm_num
  have hw_ge : w (0, 0) + w (0, 2) ≥ 2 := by
    let T : Finset (ZMod 3 × ZMod 3) := {(0, 0), (0, 2)}
    have hsplit :
        (∑ u : ZMod 3 × ZMod 3, w u * (wignerFunc 3 norrellState u).re) =
          (∑ u ∈ T, w u * (wignerFunc 3 norrellState u).re) +
            ∑ u ∈ Finset.univ \ T, w u * (wignerFunc 3 norrellState u).re := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ T)]
    have hrest_nn : 0 ≤ ∑ u ∈ Finset.univ \ T, w u * (wignerFunc 3 norrellState u).re := by
      refine Finset.sum_nonneg fun u hu => mul_nonneg (hw_nn u) ?_
      have hnot : ¬ (u = (0, 0) ∨ u = (0, 2)) := by
        have := (Finset.mem_sdiff.mp hu).2
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at this
        exact this
      rw [wignerFunc_norrellState, ite_eq_right hnot]
      split_ifs <;> norm_num
    have hT_val :
        (∑ u ∈ T, w u * (wignerFunc 3 norrellState u).re) = -(1 / 6) * (w (0, 0) + w (0, 2)) := by
      rw [Finset.sum_pair (by decide), wignerFunc_norrellState, wignerFunc_norrellState]
      simp only [true_or, or_true, ite_true, Complex.neg_re]
      norm_num
      ring
    linarith
  have hw00 : w (0, 0) = 1 := by linarith [hw_le_one (0, 0), hw_le_one (0, 2)]
  have hw02 : w (0, 2) = 1 := by linarith [hw_le_one (0, 0), hw_le_one (0, 2)]
  -- Evaluate `N` on `plusZeroState`: `W_{N(|+₀⟩⟨+₀|)}(0, 0) ≥ 2 / 3`
  have hW_plus_ge : 2 / 3 ≤ (wignerFunc 3 (N plusZeroState) (0, 0)).re := by
    have hv := congrFun (stochasticWignerMatrix_mulVec odd_three N plusZeroState) (0, 0)
    have hre := congrArg Complex.re hv
    simp only [mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
      stochasticWignerVec_apply] at hre
    have hP_im (u : ZMod 3 × ZMod 3) : (wignerFunc 3 plusZeroState u).im = 0 := by
      rw [← stochasticWignerVec_apply]
      exact (stochasticWignerVec_real_iff_isHermitian odd_three plusZeroState).mpr
        isDensityMatrix_plusZeroState.posSemidef.isHermitian u
    have heq : (wignerFunc 3 (N plusZeroState) (0, 0)).re =
        ∑ u : ZMod 3 × ZMod 3, w u * (wignerFunc 3 plusZeroState u).re := by
      rw [← hre]
      refine Finset.sum_congr rfl fun u _ => by rw [hP_im u, mul_zero, sub_zero]
    rw [heq]
    have hsub :
        (∑ u ∈ ({(0, 0), (0, 2)} : Finset (ZMod 3 × ZMod 3)),
          w u * (wignerFunc 3 plusZeroState u).re) ≤
        ∑ u : ZMod 3 × ZMod 3, w u * (wignerFunc 3 plusZeroState u).re := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
        mul_nonneg (hw_nn u)
          (Complex.le_def.mp ((hasPositiveWigner_iff 3 plusZeroState).mp
            hasPositiveWigner_plusZeroState u)).1
    rw [Finset.sum_pair (by decide), wignerFunc_plusZeroState, wignerFunc_plusZeroState,
      hw00, hw02] at hsub
    norm_num at hsub
    exact hsub
  -- Hence `Re Tr(|𝕊⟩⟨𝕊| N(|+₀⟩⟨+₀|)) ≤ -1 / 2`
  have htr_SN_le : ((strangeState * N plusZeroState).trace).re ≤ -(1 / 2) := by
    have htr1 : (N plusZeroState).trace = 1 := by
      rw [isTracePreserving_iff.mp hN_TP plusZeroState,
        isDensityMatrix_plusZeroState.trace_eq_one]
    have htr_id : (strangeState * N plusZeroState).trace =
        (1 / 2 : ℂ) * (1 - 3 * wignerFunc 3 (N plusZeroState) (0, 0)) := by
      rw [strangeState_eq_half_one_sub_phaseSpacePoint_zero, Matrix.smul_mul, trace_smul,
        Matrix.sub_mul, Matrix.one_mul, trace_sub, htr1, smul_eq_mul, wignerFunc_eq_trace]
      have h3 : (3 : ℂ) ≠ 0 := by norm_num
      push_cast
      field_simp [h3]
    rw [htr_id]
    have hre_id : ((1 / 2 : ℂ) * (1 - 3 * wignerFunc 3 (N plusZeroState) (0, 0))).re =
        (1 - 3 * (wignerFunc 3 (N plusZeroState) (0, 0)).re) / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
        Complex.sub_re, Complex.one_re, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        Complex.re_ofReal_mul]
      ring
    rw [hre_id]
    linarith
  -- Meanwhile `N₁(|+₀⟩⟨+₀|) ⪰ 0`, `N₂(|+₀⟩⟨+₀|) ⪰ 0`, and `Tr(N₂(|+₀⟩⟨+₀|)) = c - 1`
  have hN₁_psd : (N₁ plusZeroState).PosSemidef := by
    have hCP₁ : IsCompletelyPositive N₁ := by
      rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_ofChoiMatrix]; exact hJ₁
    exact isPositiveMap_iff.mp hCP₁.isPositiveMap _ isDensityMatrix_plusZeroState.posSemidef
  have hN₂_psd : (N₂ plusZeroState).PosSemidef := by
    have hCP₂ : IsCompletelyPositive N₂ := by
      rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_ofChoiMatrix]; exact hJ₂
    exact isPositiveMap_iff.mp hCP₂.isPositiveMap _ isDensityMatrix_plusZeroState.posSemidef
  have htr_N₁_nn : 0 ≤ ((strangeState * N₁ plusZeroState).trace).re := by
    rw [strangeState, trace_mul_comm, trace_mul_pureState]
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hN₁_psd).2 strangeKet.ofLp
    exact (Complex.le_def.mp h).1
  have htr_N₂_le : ((strangeState * N₂ plusZeroState).trace).re ≤ c - 1 := by
    have hcomp_nn : 0 ≤ ((((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState) *
        N₂ plusZeroState).trace).re := by
      rw [one_sub_strangeState_eq_sum_pureState, Matrix.add_mul, trace_add, Complex.add_re,
        trace_mul_comm (pureState _), trace_mul_pureState,
        trace_mul_comm (pureState _), trace_mul_pureState]
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hN₂_psd).2
        (qutritKet 1 0 0).ofLp
      have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hN₂_psd).2
        (qutritKet 0 (1 / ((Real.sqrt 2 : ℝ) : ℂ)) (1 / ((Real.sqrt 2 : ℝ) : ℂ))).ofLp
      exact add_nonneg (Complex.le_def.mp h1).1 (Complex.le_def.mp h2).1
    have htr_N₂ : (N₂ plusZeroState).trace = ((c - 1 : ℝ) : ℂ) := by
      have h1 : (N₂ plusZeroState).trace = (plusZeroState * (partialTraceRight J₂)ᵀ).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, N₂, ofChoiMatrix_apply, Matrix.mul_apply,
          transpose_apply, partialTraceRight_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
      rw [h1, htr₂, transpose_smul, transpose_one, Matrix.mul_smul, Matrix.mul_one, trace_smul,
        isDensityMatrix_plusZeroState.trace_eq_one, smul_eq_mul, mul_one]
    have hsub_tr :
        (((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - strangeState) * N₂ plusZeroState).trace =
          (N₂ plusZeroState).trace - (strangeState * N₂ plusZeroState).trace := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]
    rw [hsub_tr, htr_N₂, Complex.sub_re, Complex.ofReal_re] at hcomp_nn
    linarith
  have htr_diff :
      ((strangeState * N plusZeroState).trace).re =
        ((strangeState * N₁ plusZeroState).trace).re -
          ((strangeState * N₂ plusZeroState).trace).re := by
    rw [hN_sub, LinearMap.sub_apply, Matrix.mul_sub, trace_sub, Complex.sub_re]
  dsimp only [c] at htr_N₂_le
  linarith

/-- **Physical implementability of `|ℕ⟩ → |𝕊⟩` is strictly positive (`≥ 1`, `main.tex:894-895`)**:
even though `ℳ(|ℕ⟩) = ℳ(|𝕊⟩)` and `|ℕ⟩ → |𝕊⟩` is exact-reversible under `PWPq`, its physical
implementability satisfies `1 ≤ ν(|ℕ⟩ → |𝕊⟩)`. -/
theorem one_le_physicalImplementability_norrell_to_strange :
    1 ≤ physicalImplementability 3 3 norrellState strangeState := by
  have hfeas : ∃ γ₀, HasQuasiProbDecomp 3 3 norrellState strangeState γ₀ :=
    (exists_exact_sdp_iff_magicMana_le odd_three odd_three
      isDensityMatrix_norrellState isDensityMatrix_strangeState).mpr
      (le_of_eq magicMana_strangeState_eq_norrellState)
  have hγ_ge : 2 ≤ physicalImplementabilityGamma 3 3 norrellState strangeState := by
    rw [physicalImplementabilityGamma_eq_sInf]
    exact le_csInf hfeas fun _ hγ => two_le_of_hasQuasiProbDecomp_norrell_to_strange hγ
  rw [physicalImplementability_eq_logb]
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (physicalImplementabilityGamma 3 3 norrellState strangeState) :=
        (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr hγ_ge

/-- Strict positivity `0 < ν(|ℕ⟩ → |𝕊⟩)` and strict physical asymmetry
`ν(|𝕊⟩ → |ℕ⟩) < ν(|ℕ⟩ → |𝕊⟩)` (`main.tex:894-895`). -/
theorem physicalImplementability_strange_norrell_asymmetry :
    physicalImplementability 3 3 strangeState norrellState = 0 ∧
      0 < physicalImplementability 3 3 norrellState strangeState :=
  ⟨physicalImplementability_strange_to_norrell,
    lt_of_lt_of_le zero_lt_one one_le_physicalImplementability_norrell_to_strange⟩

/-- No physical `CPTP-PWP` channel can transform `|ℕ⟩` exactly to `|𝕊⟩` (`main.tex:894-895`),
even though a `PWPq` operation exists in both directions. -/
theorem not_exists_cptpPWP_norrell_to_strange :
    ¬ ∃ N : Matrix (ZMod 3) (ZMod 3) ℂ →ₗ[ℂ] Matrix (ZMod 3) (ZMod 3) ℂ,
        IsCPTPPWP 3 3 N ∧ N norrellState = strangeState := by
  rw [← physicalImplementability_eq_zero_iff odd_three odd_three
    isDensityMatrix_norrellState isDensityMatrix_strangeState
    (le_of_eq magicMana_strangeState_eq_norrellState)]
  linarith [one_le_physicalImplementability_norrell_to_strange]

/-- Joint non-vacuity witness confirming Theorem 2 and Theorem 3 simultaneously on genuine qutrit
magic states (`|𝕊⟩` and `|ℕ⟩`): both `PWPq` transformations exist, `R_{PWPq}(|𝕊⟩ → |ℕ⟩) = 1`,
`R_{PWPq}(|𝕊⟩ → |ℕ⟩) * R_{PWPq}(|ℕ⟩ → |𝕊⟩) = 1`, yet `ν(|𝕊⟩ → |ℕ⟩) = 0 < 1 ≤ ν(|ℕ⟩ → |𝕊⟩)`. -/
theorem strange_norrell_pwpq_reversible_yet_physically_asymmetric :
    (∃ N₁, IsPWPq 3 3 N₁ ∧ N₁ strangeState = norrellState) ∧
    (∃ N₂, IsPWPq 3 3 N₂ ∧ N₂ norrellState = strangeState) ∧
    asymptoticPWPqRate 3 3 strangeState norrellState *
      asymptoticPWPqRate 3 3 norrellState strangeState = 1 ∧
    physicalImplementability 3 3 strangeState norrellState = 0 ∧
    1 ≤ physicalImplementability 3 3 norrellState strangeState := by
  obtain ⟨hSN, hTN, hHT, hHpos⟩ := magicMana_hierarchy
  have hSpos : 0 < magicMana 3 strangeState := by linarith
  have hNpos : 0 < magicMana 3 norrellState := by linarith
  refine ⟨?_, ?_, ?_, physicalImplementability_strange_to_norrell,
    one_le_physicalImplementability_norrell_to_strange⟩
  · exact (exists_pwpq_map_iff_magicMana_le odd_three odd_three
      isDensityMatrix_strangeState isDensityMatrix_norrellState).mpr (le_of_eq hSN.symm)
  · exact (exists_pwpq_map_iff_magicMana_le odd_three odd_three
      isDensityMatrix_norrellState isDensityMatrix_strangeState).mpr (le_of_eq hSN)
  · exact asymptoticPWPqRate_mul_symm odd_three odd_three
      isDensityMatrix_strangeState isDensityMatrix_norrellState hSpos hNpos

end Papers.arxiv_2405_17356
