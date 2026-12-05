module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.PSeries

/-!
# Spectral Sectors, Exponential Growth Bounds, and Sequence-Space Operators

This module develops the complex-algebraic, sector-geometric, exponential-growth, and
$\ell^\infty$-operator foundations for the inverse spectral problem of a non-self-adjoint
second-order Sturm–Liouville differential operator on a finite interval $(0, T)$ with piecewise
constant complex weight $r(x) = a_k^2$ and interior jump conditions at $b \in (0, T)$, following
V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential Operators on a
Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* Canonical $[0, \pi)$ argument predicate and square root: `HasUpperHalfArg`,
  `eq_of_sq_eq_of_hasUpperHalfArg`, `sqrtUpperHalf`, `sq_sqrtUpperHalf`,
  `hasUpperHalfArg_sqrtUpperHalf`, `sqrtUpperHalf_sq`.
* Jump-regularity coefficients, parameter recovery, and asymptotic shift constants: `omegaPlus`,
  `omegaMinus`, `omegaPlus_sq_sub_omegaMinus_sq`, `omegaRatioA`, `omegaRatioA_recovery`,
  `sqrtUpperHalf_recovery_d1`, `shiftConstC1`, `shiftConstC2`, `exp_two_I_mul_shiftConstC1`,
  `exp_two_I_mul_shiftConstC2`.
* Open half-planes, spectral sectors, separation angle, and exponential growth factor:
  `halfPlanePos`, `halfPlaneNeg`, `sectorS`, `sectorTheta`, `sectorS_eq_polar`, `sectorSDelta`,
  `sectorSDelta_im_margin`, `alphaAngle`, `cos_alphaAngle_neg`, `exists_ray_sep_bound`,
  `expGrowthE`, `norm_expGrowthE`, `counterexample_sector_union_ne_polar`,
  `counterexample_literal_expGrowth_tends_zero`.
* Sequence Banach space $m = \ell^\infty(V, \mathbb{C})$ and main-equation operator algebra:
  `SpectralMapIdx`, `BoundedSeqV`, `exists_uniform_tsum_inv_add_one_mul_abs_sub_add_one`,
  `HasMainEqKernelBound`, `seqMatrixCLM`, `id_add_seqMatrixCLM_comp_id_sub`,
  `mainEqLinearEquiv`, `existsUnique_mainEq_solution`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), line 62: normalization
  $\arg d_1 \in [0, \pi)$ (`HasUpperHalfArg`, `hasUpperHalfArg_iff_arg_mem_Ico`, `sqrtUpperHalf`).
* `main.tex` (`arXiv:2402.05697v1`), lines 104–106, 213–214,
  278–280 (Eqs. (2.6) and (2.13)): regularity coefficients $\omega_\pm = d_1 a_2 \pm a_1 / d_1$,
  asymptotic shifts $C_1, C_2$, and recovery of $d_1$ from $A = \omega_+ / \omega_-$ (`omegaPlus`,
  `omegaMinus`, `shiftConstC1`, `shiftConstC2`, `omegaRatioA_recovery`,
  `sqrtUpperHalf_recovery_d1`).
* `main.tex` (`arXiv:2402.05697v1`), lines 104–146: half-planes
  $\Pi_k^\pm$, open sectors $S_1, \dots, S_4$, boundary angles $\theta_1, \dots, \theta_5$, and
  shrunk sectors $S_{j,\delta}$ (`halfPlanePos`, `halfPlaneNeg`, `sectorS`, `sectorTheta`,
  `sectorS_eq_polar`, `sectorSDelta`).
* `main.tex` (`arXiv:2402.05697v1`), lines 220, 236, 259–260:
  exponential growth factor $\mathcal{E}_k(\rho x)$, cosine upper bound, and angle
  $\alpha = \varphi_1 - \varphi_2 + \pi / 2$ (`expGrowthE`, `norm_cos_le_norm_expGrowthE`,
  `alphaAngle`).
* `main.tex` (`arXiv:2402.05697v1`), lines 397–400, 464–483
  (including lines 467–483, Eqs. (3.4)–(3.6)): index set $V$, Banach space
  $m = \ell^\infty(V, \mathbb{C})$, boundedness of matrix operators under
  $|A_{ni,kj}| \le C \xi_k (|n - k| + 1)^{-1}$, Fubini composition identities
  $(I + \tilde A)(I - A) = I = (I - A)(I + \tilde A)$, and unique solvability of the main
  equation (`BoundedSeqV`, `HasMainEqKernelBound`, `seqMatrixCLM`, `mainEqLinearEquiv`,
  `existsUnique_mainEq_solution`).

## Formalization notes

* `main.tex` (`arXiv:2402.05697v1`), lines 138–143 (statement
  discrepancy): the printed formulas $S_1 = \Pi_1^+ \cup \Pi_2^+$, $S_2 = \Pi_1^- \cup \Pi_2^+$,
  $S_3 = \Pi_1^- \cup \Pi_2^-$, $S_4 = \Pi_1^+ \cup \Pi_2^-$ write set unions $\cup$ where set
  intersections $\cap$ are intended. For all $r_1, r_2 > 0$ and $0 \le \varphi_2 < \varphi_1 < \pi$,
  the union differs strictly from the open polar sector with angle in $(\theta_j, \theta_{j+1})$
  (`counterexample_sector_union_ne_polar`), whereas the intersection equals that polar sector
  (`sectorS_eq_polar`).
* `main.tex` (`arXiv:2402.05697v1`), line 236 (statement
  discrepancy): the printed growth factor $\mathcal{E}_k(\rho x) := \exp(\pm i \rho a_k x)$ on
  $\Pi_k^\pm$ has real exponent $\mathrm{Re}(\pm i \rho a_k x) = \mp \mathrm{Im}(\rho a_k) x < 0$
  for $x > 0$, so $|\exp(\pm i \rho a_k x)| = \exp(-|\mathrm{Im}(\rho a_k)| x) < 1$ decays to $0$
  along rays in $\Pi_k^+$ and cannot bound $|\cos(\rho a_k x)|$
  (`counterexample_literal_expGrowth_tends_zero`). Reversing the sign to
  $\exp(\mp i \rho a_k x)$ on $\Pi_k^\pm$ gives $|\mathcal{E}_k(\rho x)| =
  \exp(|\mathrm{Im}(\rho a_k)| x) \ge 1$ (`norm_expGrowthE`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Complex Weight Algebraic Identities and Canonical `[0, π)` Square Root -/

/-- Predicate expressing that a nonzero complex number `z` has canonical argument in `[0, π)`,
namely `0 < z.im` or (`z.im = 0` and `0 < z.re`). -/
@[expose]
def HasUpperHalfArg (z : ℂ) : Prop := 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)

theorem hasUpperHalfArg_def (z : ℂ) :
    HasUpperHalfArg z = (0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)) := rfl

@[grind =]
theorem hasUpperHalfArg_iff (z : ℂ) :
    HasUpperHalfArg z ↔ 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re) := Iff.rfl

/-- Every complex number satisfying `HasUpperHalfArg` is nonzero. -/
theorem HasUpperHalfArg.ne_zero {z : ℂ} (hz : HasUpperHalfArg z) : z ≠ 0 := by
  rintro rfl
  rcases hz with h | ⟨_, h⟩ <;> simp at h

/-- `HasUpperHalfArg z` holds if and only if `z ≠ 0` and `Complex.arg z ∈ [0, π)`. -/
theorem hasUpperHalfArg_iff_arg_mem_Ico {z : ℂ} :
    HasUpperHalfArg z ↔ z ≠ 0 ∧ Complex.arg z ∈ Set.Ico 0 Real.pi := by
  rw [hasUpperHalfArg_iff, Set.mem_Ico, Complex.arg_nonneg_iff, Complex.arg_lt_pi_iff]
  refine ⟨fun h ↦ ⟨HasUpperHalfArg.ne_zero h, ?_⟩, fun ⟨hz, him0, hlt⟩ ↦ ?_⟩
  · rcases h with him | ⟨him, hre⟩
    · exact ⟨him.le, Or.inr him.ne'⟩
    · exact ⟨him.ge, Or.inl hre.le⟩
  · rcases eq_or_lt_of_le him0 with him | him
    · refine Or.inr ⟨him.symm, lt_of_le_of_ne (hlt.resolve_right (not_not.mpr him.symm)) ?_⟩
      intro hre
      exact hz (Complex.ext (by simp [← hre]) (by simp [← him]))
    · exact Or.inl him

/-- The complex unit `1` satisfies `HasUpperHalfArg`. -/
@[simp]
theorem hasUpperHalfArg_one : HasUpperHalfArg 1 := Or.inr ⟨Complex.one_im, by simp⟩

/-- The imaginary unit `I` satisfies `HasUpperHalfArg`. -/
@[simp]
theorem hasUpperHalfArg_I : HasUpperHalfArg Complex.I := Or.inl (by simp)

/-- If `z` satisfies `HasUpperHalfArg`, then `-z` does not. -/
theorem not_hasUpperHalfArg_neg {z : ℂ} (hz : HasUpperHalfArg z) : ¬ HasUpperHalfArg (-z) := by
  rw [hasUpperHalfArg_iff] at hz ⊢
  simp only [Complex.neg_im, Complex.neg_re]
  rcases hz with him | ⟨_, hre⟩ <;> rintro (h1 | ⟨h1, h2⟩) <;> linarith

/-- Every nonzero complex number `z` satisfies either `HasUpperHalfArg z` or
`HasUpperHalfArg (-z)`. -/
theorem hasUpperHalfArg_or_neg {z : ℂ} (hz : z ≠ 0) :
    HasUpperHalfArg z ∨ HasUpperHalfArg (-z) := by
  rcases lt_trichotomy z.im 0 with him | him | him
  · exact Or.inr (Or.inl (by simpa using him))
  · rcases lt_trichotomy z.re 0 with hre | hre | hre
    · exact Or.inr (Or.inr ⟨by simpa using him, by simpa using hre⟩)
    · exact (hz (Complex.ext (by simp [hre]) (by simp [him]))).elim
    · exact Or.inl (Or.inr ⟨him, hre⟩)
  · exact Or.inl (Or.inl him)

/-- Two complex numbers with `HasUpperHalfArg` having equal squares are equal. -/
theorem eq_of_sq_eq_of_hasUpperHalfArg {z w : ℂ}
    (hz : HasUpperHalfArg z) (hw : HasUpperHalfArg w) (hsq : z ^ 2 = w ^ 2) : z = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · rfl
  · exact absurd hz (not_hasUpperHalfArg_neg hw)

/-- Canonical complex square root taking values in `{z : ℂ | HasUpperHalfArg z}` for `w ≠ 0`
and `0` at `w = 0`. -/
def sqrtUpperHalf (w : ℂ) : ℂ := by
  classical
  exact if w = 0 then 0
    else
      let r := Complex.exp (Complex.log w / 2)
      if HasUpperHalfArg r then r else -r

/-- `sqrtUpperHalf` maps `0` to `0`. -/
@[simp]
theorem sqrtUpperHalf_zero : sqrtUpperHalf 0 = 0 := by simp [sqrtUpperHalf]

/-- Squaring `sqrtUpperHalf w` recovers `w` for every `w : ℂ`. -/
@[simp]
theorem sq_sqrtUpperHalf (w : ℂ) : (sqrtUpperHalf w) ^ 2 = w := by
  by_cases hw : w = 0
  · simp [hw]
  · have hr_sq : (Complex.exp (Complex.log w / 2)) ^ 2 = w := by
      rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
        Complex.exp_log hw]
    simp only [sqrtUpperHalf, hw, ↓reduceIte]
    split_ifs <;> simp [hr_sq]

/-- For every nonzero `w : ℂ`, `sqrtUpperHalf w` satisfies `HasUpperHalfArg`. -/
theorem hasUpperHalfArg_sqrtUpperHalf {w : ℂ} (hw : w ≠ 0) :
    HasUpperHalfArg (sqrtUpperHalf w) := by
  simp only [sqrtUpperHalf, hw, ↓reduceIte]
  split_ifs with hr
  · exact hr
  · exact (hasUpperHalfArg_or_neg (Complex.exp_ne_zero _)).resolve_left hr

/-- `sqrtUpperHalf (d ^ 2)` recovers `d` whenever `HasUpperHalfArg d` holds. -/
@[simp]
theorem sqrtUpperHalf_sq {d : ℂ} (hd : HasUpperHalfArg d) :
    sqrtUpperHalf (d ^ 2) = d :=
  eq_of_sq_eq_of_hasUpperHalfArg (hasUpperHalfArg_sqrtUpperHalf (pow_ne_zero 2 hd.ne_zero)) hd
    (sq_sqrtUpperHalf (d ^ 2))

/-- Regularity coefficient `ω_+ = d₁ a₂ + a₁ / d₁` associated with the interior jump condition. -/
@[expose]
def omegaPlus (a₁ a₂ d₁ : ℂ) : ℂ := d₁ * a₂ + a₁ / d₁

theorem omegaPlus_def (a₁ a₂ d₁ : ℂ) : omegaPlus a₁ a₂ d₁ = d₁ * a₂ + a₁ / d₁ := rfl

@[simp, grind =]
theorem omegaPlus_apply (a₁ a₂ d₁ : ℂ) : omegaPlus a₁ a₂ d₁ = d₁ * a₂ + a₁ / d₁ := rfl

/-- Regularity coefficient `ω_- = d₁ a₂ - a₁ / d₁` associated with the interior jump condition. -/
@[expose]
def omegaMinus (a₁ a₂ d₁ : ℂ) : ℂ := d₁ * a₂ - a₁ / d₁

theorem omegaMinus_def (a₁ a₂ d₁ : ℂ) : omegaMinus a₁ a₂ d₁ = d₁ * a₂ - a₁ / d₁ := rfl

@[simp, grind =]
theorem omegaMinus_apply (a₁ a₂ d₁ : ℂ) : omegaMinus a₁ a₂ d₁ = d₁ * a₂ - a₁ / d₁ := rfl

/-- Sum identity `ω_+ + ω_- = 2 d₁ a₂`. -/
theorem omegaPlus_add_omegaMinus (a₁ a₂ d₁ : ℂ) :
    omegaPlus a₁ a₂ d₁ + omegaMinus a₁ a₂ d₁ = 2 * d₁ * a₂ := by
  simp only [omegaPlus_apply, omegaMinus_apply]; ring

/-- Difference identity `ω_+ - ω_- = 2 (a₁ / d₁)`. -/
theorem omegaPlus_sub_omegaMinus (a₁ a₂ d₁ : ℂ) :
    omegaPlus a₁ a₂ d₁ - omegaMinus a₁ a₂ d₁ = 2 * (a₁ / d₁) := by
  simp only [omegaPlus_apply, omegaMinus_apply]; ring

/-- Difference-of-squares identity `ω_+^2 - ω_-^2 = 4 a₁ a₂` for `d₁ ≠ 0`. -/
theorem omegaPlus_sq_sub_omegaMinus_sq {a₁ a₂ d₁ : ℂ} (hd₁ : d₁ ≠ 0) :
    omegaPlus a₁ a₂ d₁ ^ 2 - omegaMinus a₁ a₂ d₁ ^ 2 = 4 * a₁ * a₂ := by
  simp only [omegaPlus_apply, omegaMinus_apply]; field_simp [hd₁]; ring

/-- Ratio `A = ω_+ / ω_-` used in recovering `d₁` from asymptotic spectral data. -/
@[expose]
def omegaRatioA (a₁ a₂ d₁ : ℂ) : ℂ := omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁

theorem omegaRatioA_def (a₁ a₂ d₁ : ℂ) :
    omegaRatioA a₁ a₂ d₁ = omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁ := rfl

@[simp, grind =]
theorem omegaRatioA_apply (a₁ a₂ d₁ : ℂ) :
    omegaRatioA a₁ a₂ d₁ = (d₁ * a₂ + a₁ / d₁) / (d₁ * a₂ - a₁ / d₁) := rfl

/-- Under `ω_+ ≠ 0` and `ω_- ≠ 0`, the ratio `A = ω_+ / ω_-` is nonzero. -/
theorem omegaRatioA_ne_zero {a₁ a₂ d₁ : ℂ}
    (hplus : omegaPlus a₁ a₂ d₁ ≠ 0) (hminus : omegaMinus a₁ a₂ d₁ ≠ 0) :
    omegaRatioA a₁ a₂ d₁ ≠ 0 := div_ne_zero hplus hminus

/-- Under `a₁ ≠ 0`, `d₁ ≠ 0`, and `ω_- ≠ 0`, the ratio `A = ω_+ / ω_-` is not equal to `1`. -/
theorem omegaRatioA_ne_one {a₁ a₂ d₁ : ℂ}
    (ha₁ : a₁ ≠ 0) (hd₁ : d₁ ≠ 0) (hminus : omegaMinus a₁ a₂ d₁ ≠ 0) :
    omegaRatioA a₁ a₂ d₁ ≠ 1 := by
  rw [omegaRatioA_def, ne_eq, div_eq_one_iff_eq hminus]
  intro heq
  have hsub : omegaPlus a₁ a₂ d₁ - omegaMinus a₁ a₂ d₁ = 0 := sub_eq_zero.mpr heq
  rw [omegaPlus_sub_omegaMinus] at hsub
  exact mul_ne_zero two_ne_zero (div_ne_zero ha₁ hd₁) hsub

/-- Under `a₂ ≠ 0`, `d₁ ≠ 0`, and `ω_- ≠ 0`, the ratio `A = ω_+ / ω_-` is not equal to `-1`. -/
theorem omegaRatioA_ne_neg_one {a₁ a₂ d₁ : ℂ}
    (ha₂ : a₂ ≠ 0) (hd₁ : d₁ ≠ 0) (hminus : omegaMinus a₁ a₂ d₁ ≠ 0) :
    omegaRatioA a₁ a₂ d₁ ≠ -1 := by
  rw [omegaRatioA_def, ne_eq, div_eq_iff hminus]
  intro heq
  have hadd : omegaPlus a₁ a₂ d₁ + omegaMinus a₁ a₂ d₁ = 0 := by linear_combination heq
  rw [omegaPlus_add_omegaMinus] at hadd
  exact mul_ne_zero (mul_ne_zero two_ne_zero hd₁) ha₂ hadd

/-- Algebraic recovery of `d₁ ^ 2` from `a₁`, `a₂`, and `A = ω_+ / ω_-`. -/
theorem recovery_d1_sq_of_omegaRatioA {a₁ a₂ d₁ : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hd₁ : d₁ ≠ 0) (hminus : omegaMinus a₁ a₂ d₁ ≠ 0) :
    (a₁ * (omegaRatioA a₁ a₂ d₁ + 1)) / (a₂ * (omegaRatioA a₁ a₂ d₁ - 1)) = d₁ ^ 2 := by
  rw [omegaRatioA_def, div_add_one hminus, omegaPlus_add_omegaMinus, div_sub_one hminus,
    omegaPlus_sub_omegaMinus]
  field_simp [ha₁, ha₂, hd₁, hminus]

/-- Combined non-degeneracy and quadratic recovery properties of `A = ω_+ / ω_-`. -/
theorem omegaRatioA_recovery {a₁ a₂ d₁ : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hd₁ : d₁ ≠ 0)
    (hplus : omegaPlus a₁ a₂ d₁ ≠ 0) (hminus : omegaMinus a₁ a₂ d₁ ≠ 0) :
    let A := omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁
    A ≠ 1 ∧ A ≠ -1 ∧ A ≠ 0 ∧ (a₁ * (A + 1)) / (a₂ * (A - 1)) = d₁ ^ 2 :=
  ⟨omegaRatioA_ne_one ha₁ hd₁ hminus, omegaRatioA_ne_neg_one ha₂ hd₁ hminus,
    omegaRatioA_ne_zero hplus hminus, recovery_d1_sq_of_omegaRatioA ha₁ ha₂ hd₁ hminus⟩

/-- Exact recovery of `d₁` with canonical argument in `[0, π)` from `a₁`, `a₂`, and
`A = ω_+ / ω_-` via `sqrtUpperHalf`. -/
theorem sqrtUpperHalf_recovery_d1 {a₁ a₂ d₁ : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hd₁ : HasUpperHalfArg d₁)
    (hminus : omegaMinus a₁ a₂ d₁ ≠ 0) :
    let A := omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁
    sqrtUpperHalf ((a₁ * (A + 1)) / (a₂ * (A - 1))) = d₁ := by
  dsimp only
  rw [← omegaRatioA_def, recovery_d1_sq_of_omegaRatioA ha₁ ha₂ hd₁.ne_zero hminus,
    sqrtUpperHalf_sq hd₁]

/-- First eigenvalue-subsequence asymptotic shift constant
`C₁ = -(2 i a₁ l₁)⁻¹ log(-ω_- / ω_+)`. -/
@[expose]
def shiftConstC1 (a₁ a₂ d₁ : ℂ) (l₁ : ℝ) : ℂ :=
  -(2 * Complex.I * a₁ * l₁)⁻¹ * Complex.log (-omegaMinus a₁ a₂ d₁ / omegaPlus a₁ a₂ d₁)

theorem shiftConstC1_def (a₁ a₂ d₁ : ℂ) (l₁ : ℝ) :
    shiftConstC1 a₁ a₂ d₁ l₁ =
      -(2 * Complex.I * a₁ * l₁)⁻¹ * Complex.log (-omegaMinus a₁ a₂ d₁ / omegaPlus a₁ a₂ d₁) :=
  rfl

/-- Second eigenvalue-subsequence asymptotic shift constant
`C₂ = (2 i a₂ l₂)⁻¹ log(ω_+ / ω_-)`. -/
@[expose]
def shiftConstC2 (a₁ a₂ d₁ : ℂ) (l₂ : ℝ) : ℂ :=
  (2 * Complex.I * a₂ * l₂)⁻¹ * Complex.log (omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁)

theorem shiftConstC2_def (a₁ a₂ d₁ : ℂ) (l₂ : ℝ) :
    shiftConstC2 a₁ a₂ d₁ l₂ =
      (2 * Complex.I * a₂ * l₂)⁻¹ * Complex.log (omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁) :=
  rfl

/-- Exponential identity `exp(2 i C₁ a₁ l₁) = -ω_+ / ω_-`. -/
theorem exp_two_I_mul_shiftConstC1 {a₁ a₂ d₁ : ℂ} {l₁ : ℝ}
    (ha₁ : a₁ ≠ 0) (hl₁ : l₁ ≠ 0)
    (hplus : omegaPlus a₁ a₂ d₁ ≠ 0) (hminus : omegaMinus a₁ a₂ d₁ ≠ 0) :
    Complex.exp (2 * Complex.I * shiftConstC1 a₁ a₂ d₁ l₁ * a₁ * l₁) =
      -omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁ := by
  have hfac : 2 * Complex.I * a₁ * (l₁ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ha₁)
      (Complex.ofReal_ne_zero.mpr hl₁)
  have harg : -omegaMinus a₁ a₂ d₁ / omegaPlus a₁ a₂ d₁ ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hminus) hplus
  have hexp : 2 * Complex.I * shiftConstC1 a₁ a₂ d₁ l₁ * a₁ * l₁ =
      -Complex.log (-omegaMinus a₁ a₂ d₁ / omegaPlus a₁ a₂ d₁) := by
    rw [shiftConstC1_def]
    calc 2 * Complex.I * (-(2 * Complex.I * a₁ * l₁)⁻¹ *
          Complex.log (-omegaMinus a₁ a₂ d₁ / omegaPlus a₁ a₂ d₁)) * a₁ * l₁
        = -((2 * Complex.I * a₁ * l₁) * (2 * Complex.I * a₁ * l₁)⁻¹) *
            Complex.log (-omegaMinus a₁ a₂ d₁ / omegaPlus a₁ a₂ d₁) := by ring
      _ = -Complex.log (-omegaMinus a₁ a₂ d₁ / omegaPlus a₁ a₂ d₁) := by
        rw [mul_inv_cancel₀ hfac, neg_one_mul]
  rw [hexp, Complex.exp_neg, Complex.exp_log harg, inv_div, div_neg, neg_div]

/-- Exponential identity `exp(2 i C₂ a₂ l₂) = ω_+ / ω_-`. -/
theorem exp_two_I_mul_shiftConstC2 {a₁ a₂ d₁ : ℂ} {l₂ : ℝ}
    (ha₂ : a₂ ≠ 0) (hl₂ : l₂ ≠ 0)
    (hplus : omegaPlus a₁ a₂ d₁ ≠ 0) (hminus : omegaMinus a₁ a₂ d₁ ≠ 0) :
    Complex.exp (2 * Complex.I * shiftConstC2 a₁ a₂ d₁ l₂ * a₂ * l₂) =
      omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁ := by
  have hfac : 2 * Complex.I * a₂ * (l₂ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ha₂)
      (Complex.ofReal_ne_zero.mpr hl₂)
  have harg : omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁ ≠ 0 := div_ne_zero hplus hminus
  have hexp : 2 * Complex.I * shiftConstC2 a₁ a₂ d₁ l₂ * a₂ * l₂ =
      Complex.log (omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁) := by
    rw [shiftConstC2_def]
    calc 2 * Complex.I * ((2 * Complex.I * a₂ * l₂)⁻¹ *
          Complex.log (omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁)) * a₂ * l₂
        = ((2 * Complex.I * a₂ * l₂) * (2 * Complex.I * a₂ * l₂)⁻¹) *
            Complex.log (omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁) := by ring
      _ = Complex.log (omegaPlus a₁ a₂ d₁ / omegaMinus a₁ a₂ d₁) := by
        rw [mul_inv_cancel₀ hfac, one_mul]
  rw [hexp, Complex.exp_log harg]

/-! ### Part 2: Half-Planes, Spectral Sectors, Separation Angle, and Exponential Growth -/

/-- Open half-plane `Π⁺(a) = {ρ ∈ ℂ | 0 < Im(ρ a)}` in the spectral `ρ`-plane. -/
@[expose]
def halfPlanePos (a : ℂ) : Set ℂ := {ρ : ℂ | 0 < (ρ * a).im}

theorem halfPlanePos_def (a : ℂ) : halfPlanePos a = {ρ : ℂ | 0 < (ρ * a).im} := rfl

@[simp, grind =]
theorem mem_halfPlanePos {a ρ : ℂ} : ρ ∈ halfPlanePos a ↔ 0 < (ρ * a).im := Iff.rfl

/-- Open half-plane `Π⁻(a) = {ρ ∈ ℂ | Im(ρ a) < 0}` in the spectral `ρ`-plane. -/
@[expose]
def halfPlaneNeg (a : ℂ) : Set ℂ := {ρ : ℂ | (ρ * a).im < 0}

theorem halfPlaneNeg_def (a : ℂ) : halfPlaneNeg a = {ρ : ℂ | (ρ * a).im < 0} := rfl

@[simp, grind =]
theorem mem_halfPlaneNeg {a ρ : ℂ} : ρ ∈ halfPlaneNeg a ↔ (ρ * a).im < 0 := Iff.rfl

/-- `halfPlaneNeg a` is the negation preimage of `halfPlanePos a`. -/
theorem halfPlaneNeg_eq_neg_preimage (a : ℂ) :
    halfPlaneNeg a = Neg.neg ⁻¹' halfPlanePos a := by
  ext ρ
  simp only [Set.mem_preimage, mem_halfPlanePos, mem_halfPlaneNeg, neg_mul, Complex.neg_im,
    Left.neg_pos_iff]

/-- `halfPlanePos a` is an open subset of `ℂ`. -/
theorem isOpen_halfPlanePos (a : ℂ) : IsOpen (halfPlanePos a) :=
  isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.mul continuous_const))

/-- `halfPlaneNeg a` is an open subset of `ℂ`. -/
theorem isOpen_halfPlaneNeg (a : ℂ) : IsOpen (halfPlaneNeg a) :=
  isOpen_lt (Complex.continuous_im.comp (continuous_id.mul continuous_const)) continuous_const

/-- `halfPlanePos a` and `halfPlaneNeg a` are disjoint. -/
theorem disjoint_halfPlanePos_halfPlaneNeg (a : ℂ) :
    Disjoint (halfPlanePos a) (halfPlaneNeg a) :=
  Set.disjoint_left.mpr fun _ hpos hneg ↦ by
    rw [mem_halfPlanePos] at hpos; rw [mem_halfPlaneNeg] at hneg; linarith

/-- The four open spectral sectors `S₁, S₂, S₃, S₄` defined as intersections of `Π₁^±` and
`Π₂^±`. -/
@[expose]
def sectorS (a₁ a₂ : ℂ) : Fin 4 → Set ℂ
  | 0 => halfPlanePos a₁ ∩ halfPlanePos a₂
  | 1 => halfPlaneNeg a₁ ∩ halfPlanePos a₂
  | 2 => halfPlaneNeg a₁ ∩ halfPlaneNeg a₂
  | 3 => halfPlanePos a₁ ∩ halfPlaneNeg a₂

theorem sectorS_def (a₁ a₂ : ℂ) (j : Fin 4) :
    sectorS a₁ a₂ j =
      match j with
      | 0 => halfPlanePos a₁ ∩ halfPlanePos a₂
      | 1 => halfPlaneNeg a₁ ∩ halfPlanePos a₂
      | 2 => halfPlaneNeg a₁ ∩ halfPlaneNeg a₂
      | 3 => halfPlanePos a₁ ∩ halfPlaneNeg a₂ := rfl

@[simp, grind =]
theorem sectorS_zero (a₁ a₂ : ℂ) : sectorS a₁ a₂ 0 = halfPlanePos a₁ ∩ halfPlanePos a₂ := rfl

@[simp, grind =]
theorem sectorS_one (a₁ a₂ : ℂ) : sectorS a₁ a₂ 1 = halfPlaneNeg a₁ ∩ halfPlanePos a₂ := rfl

@[simp, grind =]
theorem sectorS_two (a₁ a₂ : ℂ) : sectorS a₁ a₂ 2 = halfPlaneNeg a₁ ∩ halfPlaneNeg a₂ := rfl

@[simp, grind =]
theorem sectorS_three (a₁ a₂ : ℂ) : sectorS a₁ a₂ 3 = halfPlanePos a₁ ∩ halfPlaneNeg a₂ := rfl

/-- Each sector `sectorS a₁ a₂ j` is open in `ℂ`. -/
theorem isOpen_sectorS (a₁ a₂ : ℂ) (j : Fin 4) : IsOpen (sectorS a₁ a₂ j) := by
  fin_cases j
  · exact (isOpen_halfPlanePos a₁).inter (isOpen_halfPlanePos a₂)
  · exact (isOpen_halfPlaneNeg a₁).inter (isOpen_halfPlanePos a₂)
  · exact (isOpen_halfPlaneNeg a₁).inter (isOpen_halfPlaneNeg a₂)
  · exact (isOpen_halfPlanePos a₁).inter (isOpen_halfPlaneNeg a₂)

/-- Distinct spectral sectors `sectorS a₁ a₂ j` and `sectorS a₁ a₂ k` are disjoint. -/
theorem disjoint_sectorS (a₁ a₂ : ℂ) {j k : Fin 4} (hjk : j ≠ k) :
    Disjoint (sectorS a₁ a₂ j) (sectorS a₁ a₂ k) := by
  refine Set.disjoint_left.mpr fun ρ hj hk ↦ hjk ?_
  fin_cases j <;> fin_cases k <;> simp_all [mem_halfPlanePos, mem_halfPlaneNeg] <;> linarith

/-- Literal union sets `Π₁^± ∪ Π₂^±` as printed in the source display for `S₁, ..., S₄`. -/
@[expose]
def paperLiteralSectorUnion (a₁ a₂ : ℂ) : Fin 4 → Set ℂ
  | 0 => halfPlanePos a₁ ∪ halfPlanePos a₂
  | 1 => halfPlaneNeg a₁ ∪ halfPlanePos a₂
  | 2 => halfPlaneNeg a₁ ∪ halfPlaneNeg a₂
  | 3 => halfPlanePos a₁ ∪ halfPlaneNeg a₂

theorem paperLiteralSectorUnion_def (a₁ a₂ : ℂ) (j : Fin 4) :
    paperLiteralSectorUnion a₁ a₂ j =
      match j with
      | 0 => halfPlanePos a₁ ∪ halfPlanePos a₂
      | 1 => halfPlaneNeg a₁ ∪ halfPlanePos a₂
      | 2 => halfPlaneNeg a₁ ∪ halfPlaneNeg a₂
      | 3 => halfPlanePos a₁ ∪ halfPlaneNeg a₂ := rfl

@[simp, grind =]
theorem paperLiteralSectorUnion_zero (a₁ a₂ : ℂ) :
    paperLiteralSectorUnion a₁ a₂ 0 = halfPlanePos a₁ ∪ halfPlanePos a₂ := rfl

@[simp, grind =]
theorem paperLiteralSectorUnion_one (a₁ a₂ : ℂ) :
    paperLiteralSectorUnion a₁ a₂ 1 = halfPlaneNeg a₁ ∪ halfPlanePos a₂ := rfl

@[simp, grind =]
theorem paperLiteralSectorUnion_two (a₁ a₂ : ℂ) :
    paperLiteralSectorUnion a₁ a₂ 2 = halfPlaneNeg a₁ ∪ halfPlaneNeg a₂ := rfl

@[simp, grind =]
theorem paperLiteralSectorUnion_three (a₁ a₂ : ℂ) :
    paperLiteralSectorUnion a₁ a₂ 3 = halfPlanePos a₁ ∪ halfPlaneNeg a₂ := rfl

/-- Increasing five-tuple of sector boundary angles
`(-φ₂, π - φ₁, π - φ₂, 2π - φ₁, 2π - φ₂)`. -/
@[expose]
def sectorTheta (φ₁ φ₂ : ℝ) : Fin 5 → ℝ :=
  ![-φ₂, Real.pi - φ₁, Real.pi - φ₂, 2 * Real.pi - φ₁, 2 * Real.pi - φ₂]

theorem sectorTheta_def (φ₁ φ₂ : ℝ) :
    sectorTheta φ₁ φ₂ =
      ![-φ₂, Real.pi - φ₁, Real.pi - φ₂, 2 * Real.pi - φ₁, 2 * Real.pi - φ₂] := rfl

@[simp, grind =]
theorem sectorTheta_zero (φ₁ φ₂ : ℝ) : sectorTheta φ₁ φ₂ 0 = -φ₂ := rfl

@[simp, grind =]
theorem sectorTheta_one (φ₁ φ₂ : ℝ) : sectorTheta φ₁ φ₂ 1 = Real.pi - φ₁ := rfl

@[simp, grind =]
theorem sectorTheta_two (φ₁ φ₂ : ℝ) : sectorTheta φ₁ φ₂ 2 = Real.pi - φ₂ := rfl

@[simp, grind =]
theorem sectorTheta_three (φ₁ φ₂ : ℝ) : sectorTheta φ₁ φ₂ 3 = 2 * Real.pi - φ₁ := rfl

@[simp, grind =]
theorem sectorTheta_four (φ₁ φ₂ : ℝ) : sectorTheta φ₁ φ₂ 4 = 2 * Real.pi - φ₂ := rfl

/-- Congruence mod `2π` of `sectorTheta φ₁ φ₂ 3` with `-φ₁`. -/
theorem sectorTheta_three_sub_two_pi (φ₁ φ₂ : ℝ) :
    sectorTheta φ₁ φ₂ 3 - 2 * Real.pi = -φ₁ := by simp only [sectorTheta_three]; ring

/-- Congruence mod `2π` of `sectorTheta φ₁ φ₂ 4` with `-φ₂`. -/
theorem sectorTheta_four_sub_two_pi (φ₁ φ₂ : ℝ) :
    sectorTheta φ₁ φ₂ 4 - 2 * Real.pi = -φ₂ := by simp only [sectorTheta_four]; ring

/-- For `0 ≤ φ₂ < φ₁ < π`, `sectorTheta φ₁ φ₂` is strictly increasing on adjacent indices. -/
theorem sectorTheta_castSucc_lt_succ {φ₁ φ₂ : ℝ}
    (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi) (j : Fin 4) :
    sectorTheta φ₁ φ₂ j.castSucc < sectorTheta φ₁ φ₂ j.succ := by
  fin_cases j <;> simp [sectorTheta] <;> linarith

/-- Strict monotonicity of `sectorTheta φ₁ φ₂` when `0 ≤ φ₂ < φ₁ < π`. -/
theorem strictMono_sectorTheta {φ₁ φ₂ : ℝ}
    (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi) :
    StrictMono (sectorTheta φ₁ φ₂) :=
  Fin.strictMono_iff_lt_succ.mpr (sectorTheta_castSucc_lt_succ hφ₂ hφ₁₂ hφ₁)

private lemma exp_I_mul_ofReal (ψ : ℝ) :
    Complex.exp (Complex.I * (ψ : ℂ)) = (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma im_polar_mul (r θ s φ : ℝ) :
    (((r : ℂ) * Complex.exp (Complex.I * θ)) *
      ((s : ℂ) * Complex.exp (Complex.I * φ))).im = r * s * Real.sin (θ + φ) := by
  have hmul : ((r : ℂ) * Complex.exp (Complex.I * θ)) * ((s : ℂ) * Complex.exp (Complex.I * φ)) =
      (((r * s : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ))) := by
    push_cast; rw [mul_mul_mul_comm, ← Complex.exp_add, ← mul_add]
  rw [hmul, exp_I_mul_ofReal]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma sin_neg_of_gt_pi_lt_two_pi {ψ : ℝ} (h1 : Real.pi < ψ) (h2 : ψ < 2 * Real.pi) :
    Real.sin ψ < 0 := by
  have hpos : 0 < Real.sin (ψ - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [show ψ = (ψ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
  linarith

private lemma polar_mem_sectorS {r₁ r₂ φ₁ φ₂ r θ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    (hr : 0 < r) {j : Fin 4}
    (hθ : θ ∈ Set.Ioo (sectorTheta φ₁ φ₂ j.castSucc) (sectorTheta φ₁ φ₂ j.succ)) :
    ((r : ℂ) * Complex.exp (Complex.I * θ)) ∈
      sectorS ((r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
        ((r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) j := by
  rcases hθ with ⟨hθ1, hθ2⟩
  fin_cases j
  · change sectorTheta φ₁ φ₂ 0 < θ at hθ1; change θ < sectorTheta φ₁ φ₂ 1 at hθ2
    rw [sectorTheta_zero] at hθ1; rw [sectorTheta_one] at hθ2
    change _ ∈ sectorS _ _ 0
    simp only [sectorS_zero, Set.mem_inter_iff, mem_halfPlanePos, im_polar_mul]
    exact ⟨mul_pos (mul_pos hr hr₁) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)),
      mul_pos (mul_pos hr hr₂) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩
  · change sectorTheta φ₁ φ₂ 1 < θ at hθ1; change θ < sectorTheta φ₁ φ₂ 2 at hθ2
    rw [sectorTheta_one] at hθ1; rw [sectorTheta_two] at hθ2
    change _ ∈ sectorS _ _ 1
    simp only [sectorS_one, Set.mem_inter_iff, mem_halfPlaneNeg, mem_halfPlanePos, im_polar_mul]
    exact ⟨mul_neg_of_pos_of_neg (mul_pos hr hr₁)
        (sin_neg_of_gt_pi_lt_two_pi (by linarith) (by linarith)),
      mul_pos (mul_pos hr hr₂) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩
  · change sectorTheta φ₁ φ₂ 2 < θ at hθ1; change θ < sectorTheta φ₁ φ₂ 3 at hθ2
    rw [sectorTheta_two] at hθ1; rw [sectorTheta_three] at hθ2
    change _ ∈ sectorS _ _ 2
    simp only [sectorS_two, Set.mem_inter_iff, mem_halfPlaneNeg, im_polar_mul]
    exact ⟨mul_neg_of_pos_of_neg (mul_pos hr hr₁)
        (sin_neg_of_gt_pi_lt_two_pi (by linarith) (by linarith)),
      mul_neg_of_pos_of_neg (mul_pos hr hr₂)
        (sin_neg_of_gt_pi_lt_two_pi (by linarith) (by linarith))⟩
  · change sectorTheta φ₁ φ₂ 3 < θ at hθ1; change θ < sectorTheta φ₁ φ₂ 4 at hθ2
    rw [sectorTheta_three] at hθ1; rw [sectorTheta_four] at hθ2
    change _ ∈ sectorS _ _ 3
    simp only [sectorS_three, Set.mem_inter_iff, mem_halfPlanePos, mem_halfPlaneNeg, im_polar_mul]
    have hsin1 : 0 < Real.sin (θ + φ₁) := by
      rw [show θ + φ₁ = (θ + φ₁ - 2 * Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact ⟨mul_pos (mul_pos hr hr₁) hsin1,
      mul_neg_of_pos_of_neg (mul_pos hr hr₂)
        (sin_neg_of_gt_pi_lt_two_pi (by linarith) (by linarith))⟩

/-- Exact polar characterization of the four open spectral sectors `S₁, ..., S₄`. -/
theorem sectorS_eq_polar {a₁ a₂ : ℂ} {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    (ha₁ : a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (ha₂ : a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) (j : Fin 4) :
    sectorS a₁ a₂ j =
      {ρ : ℂ | ∃ r > (0 : ℝ),
        ∃ θ ∈ Set.Ioo (sectorTheta φ₁ φ₂ j.castSucc) (sectorTheta φ₁ φ₂ j.succ),
          ρ = (r : ℂ) * Complex.exp (Complex.I * θ)} := by
  subst ha₁ ha₂
  ext ρ
  refine ⟨fun hρ ↦ ?_, fun ⟨r, hr, θ, hθ, hρ⟩ ↦ hρ ▸ polar_mem_sectorS hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ hr hθ⟩
  have him1_ne : (ρ * ((r₁ : ℂ) * Complex.exp (Complex.I * φ₁))).im ≠ 0 := by
    fin_cases j <;> simp_all [mem_halfPlanePos, mem_halfPlaneNeg] <;> linarith
  have him2_ne : (ρ * ((r₂ : ℂ) * Complex.exp (Complex.I * φ₂))).im ≠ 0 := by
    fin_cases j <;> simp_all [mem_halfPlanePos, mem_halfPlaneNeg] <;> linarith
  have hρ_ne : ρ ≠ 0 := by rintro rfl; simp at him1_ne
  have hr_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne
  set θ₀ := Complex.arg ρ
  set θ : ℝ := if -φ₂ ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
  have hρ_polar : ρ = (‖ρ‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    have hbase : (‖ρ‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) = ρ := by
      rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I ρ
    have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [exp_I_mul_ofReal]; simp
    simp only [θ]; split_ifs
    · exact hbase.symm
    · push_cast; rw [mul_add, Complex.exp_add]
      have h2pi' : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by exact_mod_cast h2pi
      rw [h2pi', mul_one]; exact hbase.symm
  have hθ_ge : -φ₂ ≤ θ := by
    simp only [θ]; split_ifs with h <;> linarith [Complex.neg_pi_lt_arg ρ]
  have hθ_lt : θ < 2 * Real.pi - φ₂ := by
    simp only [θ]; split_ifs with h <;> linarith [Complex.arg_le_pi ρ]
  have hne0 : θ ≠ -φ₂ := fun heq ↦ him2_ne <| by
    rw [hρ_polar, im_polar_mul, heq, neg_add_cancel, Real.sin_zero, mul_zero]
  have hne1 : θ ≠ Real.pi - φ₁ := fun heq ↦ him1_ne <| by
    rw [hρ_polar, im_polar_mul, heq, sub_add_cancel, Real.sin_pi, mul_zero]
  have hne2 : θ ≠ Real.pi - φ₂ := fun heq ↦ him2_ne <| by
    rw [hρ_polar, im_polar_mul, heq, sub_add_cancel, Real.sin_pi, mul_zero]
  have hne3 : θ ≠ 2 * Real.pi - φ₁ := fun heq ↦ him1_ne <| by
    rw [hρ_polar, im_polar_mul, heq, sub_add_cancel, Real.sin_two_pi, mul_zero]
  obtain ⟨k, hk⟩ : ∃ k : Fin 4,
      θ ∈ Set.Ioo (sectorTheta φ₁ φ₂ k.castSucc) (sectorTheta φ₁ φ₂ k.succ) := by
    rcases lt_or_gt_of_ne hne1 with h1 | h1
    · exact ⟨0, lt_of_le_of_ne hθ_ge hne0.symm, h1⟩
    · rcases lt_or_gt_of_ne hne2 with h2 | h2
      · exact ⟨1, h1, h2⟩
      · rcases lt_or_gt_of_ne hne3 with h3 | h3
        · exact ⟨2, h2, h3⟩
        · exact ⟨3, h3, hθ_lt⟩
  have hkj : k = j := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_sectorS _ _ hne)
      (polar_mem_sectorS hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ hr_pos hk) (hρ_polar ▸ hρ)
  exact ⟨‖ρ‖, hr_pos, θ, hkj ▸ hk, hρ_polar⟩

/-- Shrunk open polar sector `S_{j, δ}` separated by angle `δ` from the boundary rays of `S_j`. -/
@[expose]
def sectorSDelta (φ₁ φ₂ δ : ℝ) (j : Fin 4) : Set ℂ :=
  {ρ : ℂ | ∃ r > (0 : ℝ),
    ∃ θ ∈ Set.Ioo (sectorTheta φ₁ φ₂ j.castSucc + δ) (sectorTheta φ₁ φ₂ j.succ - δ),
      ρ = (r : ℂ) * Complex.exp (Complex.I * θ)}

theorem sectorSDelta_def (φ₁ φ₂ δ : ℝ) (j : Fin 4) :
    sectorSDelta φ₁ φ₂ δ j =
      {ρ : ℂ | ∃ r > (0 : ℝ),
        ∃ θ ∈ Set.Ioo (sectorTheta φ₁ φ₂ j.castSucc + δ) (sectorTheta φ₁ φ₂ j.succ - δ),
          ρ = (r : ℂ) * Complex.exp (Complex.I * θ)} := rfl

@[simp, grind =]
theorem mem_sectorSDelta {φ₁ φ₂ δ : ℝ} {j : Fin 4} {ρ : ℂ} :
    ρ ∈ sectorSDelta φ₁ φ₂ δ j ↔
      ∃ r > (0 : ℝ),
        ∃ θ ∈ Set.Ioo (sectorTheta φ₁ φ₂ j.castSucc + δ) (sectorTheta φ₁ φ₂ j.succ - δ),
          ρ = (r : ℂ) * Complex.exp (Complex.I * θ) := Iff.rfl

/-- For `0 < δ < min (φ₁ - φ₂) (π - (φ₁ - φ₂)) / 2`, each shrunk sector `S_{j, δ}` is nonempty
and contained in `S_j`. -/
theorem sectorSDelta_nonempty_and_subset_sectorS {a₁ a₂ : ℂ} {r₁ r₂ φ₁ φ₂ δ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    (ha₁ : a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (ha₂ : a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂))
    (hδ_pos : 0 < δ) (hδ_lt : δ < min (φ₁ - φ₂) (Real.pi - (φ₁ - φ₂)) / 2) (j : Fin 4) :
    (sectorSDelta φ₁ φ₂ δ j).Nonempty ∧ sectorSDelta φ₁ φ₂ δ j ⊆ sectorS a₁ a₂ j := by
  have hmin1 := lt_of_lt_of_le hδ_lt (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have hmin2 := lt_of_lt_of_le hδ_lt (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hgap : sectorTheta φ₁ φ₂ j.castSucc + δ < sectorTheta φ₁ φ₂ j.succ - δ := by
    fin_cases j <;> simp [sectorTheta] <;> linarith
  refine ⟨⟨Complex.exp (Complex.I *
      (((sectorTheta φ₁ φ₂ j.castSucc + sectorTheta φ₁ φ₂ j.succ) / 2 : ℝ) : ℂ)),
    1, zero_lt_one, (sectorTheta φ₁ φ₂ j.castSucc + sectorTheta φ₁ φ₂ j.succ) / 2,
    ⟨by linarith, by linarith⟩, by simp⟩, ?_⟩
  rw [sectorS_eq_polar hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ j]
  rintro ρ ⟨r, hr, θ, ⟨hθ1, hθ2⟩, rfl⟩
  exact ⟨r, hr, θ, ⟨by linarith, by linarith⟩, rfl⟩

private lemma sin_le_abs_sin_of_Icc {δ ψ : ℝ}
    (hδ : 0 ≤ δ) (h1 : δ ≤ ψ) (h2 : ψ ≤ Real.pi - δ) :
    Real.sin δ ≤ |Real.sin ψ| := by
  have hle : Real.sin δ ≤ Real.sin ψ := by
    rcases le_or_gt ψ (Real.pi / 2) with hψ | hψ
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hψ h1
    · rw [← Real.sin_pi_sub ψ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  exact hle.trans (le_abs_self _)

private lemma sin_le_abs_sin_shift_pi {δ ψ : ℝ}
    (hδ : 0 ≤ δ) (h1 : Real.pi + δ ≤ ψ) (h2 : ψ ≤ 2 * Real.pi - δ) :
    Real.sin δ ≤ |Real.sin ψ| := by
  rw [show ψ = (ψ - Real.pi) + Real.pi by ring, Real.sin_add_pi, abs_neg]
  exact sin_le_abs_sin_of_Icc hδ (by linarith) (by linarith)

/-- Uniform imaginary-part lower bound on `S_{j, δ}`: for every `ρ ∈ S_{j, δ}`,
`r₁ sin δ ‖ρ‖ ≤ |Im(ρ a₁)|` and `r₂ sin δ ‖ρ‖ ≤ |Im(ρ a₂)|`. -/
theorem sectorSDelta_im_margin {a₁ a₂ : ℂ} {r₁ r₂ φ₁ φ₂ δ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    (ha₁ : a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (ha₂ : a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂))
    (hδ : 0 ≤ δ) (j : Fin 4) :
    ∀ ρ ∈ sectorSDelta φ₁ φ₂ δ j,
      r₁ * Real.sin δ * ‖ρ‖ ≤ |(ρ * a₁).im| ∧ r₂ * Real.sin δ * ‖ρ‖ ≤ |(ρ * a₂).im| := by
  subst ha₁ ha₂
  rintro ρ ⟨r, hr, θ, ⟨hθ1, hθ2⟩, rfl⟩
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp]; simp
  simp only [hnorm, im_polar_mul, abs_mul, abs_of_pos hr, abs_of_pos hr₁, abs_of_pos hr₂]
  have hsin : Real.sin δ ≤ |Real.sin (θ + φ₁)| ∧ Real.sin δ ≤ |Real.sin (θ + φ₂)| := by
    fin_cases j
    · change sectorTheta φ₁ φ₂ 0 + δ < θ at hθ1; change θ < sectorTheta φ₁ φ₂ 1 - δ at hθ2
      rw [sectorTheta_zero] at hθ1; rw [sectorTheta_one] at hθ2
      exact ⟨sin_le_abs_sin_of_Icc hδ (by linarith) (by linarith),
        sin_le_abs_sin_of_Icc hδ (by linarith) (by linarith)⟩
    · change sectorTheta φ₁ φ₂ 1 + δ < θ at hθ1; change θ < sectorTheta φ₁ φ₂ 2 - δ at hθ2
      rw [sectorTheta_one] at hθ1; rw [sectorTheta_two] at hθ2
      exact ⟨sin_le_abs_sin_shift_pi hδ (by linarith) (by linarith),
        sin_le_abs_sin_of_Icc hδ (by linarith) (by linarith)⟩
    · change sectorTheta φ₁ φ₂ 2 + δ < θ at hθ1; change θ < sectorTheta φ₁ φ₂ 3 - δ at hθ2
      rw [sectorTheta_two] at hθ1; rw [sectorTheta_three] at hθ2
      exact ⟨sin_le_abs_sin_shift_pi hδ (by linarith) (by linarith),
        sin_le_abs_sin_shift_pi hδ (by linarith) (by linarith)⟩
    · change sectorTheta φ₁ φ₂ 3 + δ < θ at hθ1; change θ < sectorTheta φ₁ φ₂ 4 - δ at hθ2
      rw [sectorTheta_three] at hθ1; rw [sectorTheta_four] at hθ2
      refine ⟨?_, sin_le_abs_sin_shift_pi hδ (by linarith) (by linarith)⟩
      rw [show θ + φ₁ = (θ + φ₁ - 2 * Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
      exact sin_le_abs_sin_of_Icc hδ (by linarith) (by linarith)
  exact ⟨by nlinarith [hsin.1, mul_pos hr hr₁], by nlinarith [hsin.2, mul_pos hr hr₂]⟩

/-- Counterexample refuting the literal union formula `Π₁^± ∪ Π₂^±` against the open polar sector
`{ρ | ∃ r > 0, ∃ θ ∈ (θ_j, θ_{j+1}), ρ = r exp(i θ)}` for all `r₁, r₂ > 0`,
`0 ≤ φ₂ < φ₁ < π`, and all `j : Fin 4`. -/
theorem counterexample_sector_union_ne_polar {a₁ a₂ : ℂ} {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    (ha₁ : a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (ha₂ : a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) (j : Fin 4) :
    paperLiteralSectorUnion a₁ a₂ j ≠
      {ρ : ℂ | ∃ r > (0 : ℝ),
        ∃ θ ∈ Set.Ioo (sectorTheta φ₁ φ₂ j.castSucc) (sectorTheta φ₁ φ₂ j.succ),
          ρ = (r : ℂ) * Complex.exp (Complex.I * θ)} := by
  rw [← sectorS_eq_polar hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ j]
  have hnonempty (k : Fin 4) : (sectorS a₁ a₂ k).Nonempty := by
    have hlt := sectorTheta_castSucc_lt_succ hφ₂ hφ₁₂ hφ₁ k
    rw [sectorS_eq_polar hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ k]
    exact ⟨Complex.exp (Complex.I *
        (((sectorTheta φ₁ φ₂ k.castSucc + sectorTheta φ₁ φ₂ k.succ) / 2 : ℝ) : ℂ)),
      1, zero_lt_one, (sectorTheta φ₁ φ₂ k.castSucc + sectorTheta φ₁ φ₂ k.succ) / 2,
      ⟨by linarith, by linarith⟩, by simp⟩
  intro heq
  fin_cases j
  · change paperLiteralSectorUnion a₁ a₂ 0 = sectorS a₁ a₂ 0 at heq
    obtain ⟨ρ, hρ⟩ := hnonempty 1
    have hmem : ρ ∈ paperLiteralSectorUnion a₁ a₂ 0 := Or.inr hρ.2
    rw [heq] at hmem
    exact Set.disjoint_left.mp (disjoint_halfPlanePos_halfPlaneNeg a₁) hmem.1 hρ.1
  · change paperLiteralSectorUnion a₁ a₂ 1 = sectorS a₁ a₂ 1 at heq
    obtain ⟨ρ, hρ⟩ := hnonempty 0
    have hmem : ρ ∈ paperLiteralSectorUnion a₁ a₂ 1 := Or.inr hρ.2
    rw [heq] at hmem
    exact Set.disjoint_left.mp (disjoint_halfPlanePos_halfPlaneNeg a₁) hρ.1 hmem.1
  · change paperLiteralSectorUnion a₁ a₂ 2 = sectorS a₁ a₂ 2 at heq
    obtain ⟨ρ, hρ⟩ := hnonempty 1
    have hmem : ρ ∈ paperLiteralSectorUnion a₁ a₂ 2 := Or.inl hρ.1
    rw [heq] at hmem
    exact Set.disjoint_left.mp (disjoint_halfPlanePos_halfPlaneNeg a₂) hρ.2 hmem.2
  · change paperLiteralSectorUnion a₁ a₂ 3 = sectorS a₁ a₂ 3 at heq
    obtain ⟨ρ, hρ⟩ := hnonempty 0
    have hmem : ρ ∈ paperLiteralSectorUnion a₁ a₂ 3 := Or.inl hρ.1
    rw [heq] at hmem
    exact Set.disjoint_left.mp (disjoint_halfPlanePos_halfPlaneNeg a₂) hρ.2 hmem.2

/-- Separation angle `α = φ₁ - φ₂ + π / 2` governing the second Weyl-sequence branch. -/
@[expose]
def alphaAngle (φ₁ φ₂ : ℝ) : ℝ := φ₁ - φ₂ + Real.pi / 2

theorem alphaAngle_def (φ₁ φ₂ : ℝ) : alphaAngle φ₁ φ₂ = φ₁ - φ₂ + Real.pi / 2 := rfl

@[simp, grind =]
theorem alphaAngle_apply (φ₁ φ₂ : ℝ) : alphaAngle φ₁ φ₂ = φ₁ - φ₂ + Real.pi / 2 := rfl

/-- Under `0 ≤ φ₂ < φ₁ < π`, `alphaAngle φ₁ φ₂` lies strictly in `(π / 2, 3π / 2)`. -/
theorem alphaAngle_mem_Ioo {φ₁ φ₂ : ℝ}
    (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi) :
    alphaAngle φ₁ φ₂ ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
  simp only [alphaAngle_apply, Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩

/-- Cosine identity `cos(φ₁ - φ₂ + π / 2) = -sin(φ₁ - φ₂)`. -/
theorem cos_alphaAngle (φ₁ φ₂ : ℝ) :
    Real.cos (alphaAngle φ₁ φ₂) = -Real.sin (φ₁ - φ₂) := by
  rw [alphaAngle_apply, Real.cos_add_pi_div_two]

/-- Under `0 ≤ φ₂ < φ₁ < π`, `cos(alphaAngle φ₁ φ₂) < 0`. -/
theorem cos_alphaAngle_neg {φ₁ φ₂ : ℝ}
    (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi) :
    Real.cos (alphaAngle φ₁ φ₂) < 0 := by
  rw [cos_alphaAngle]
  linarith [Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφ₁₂) (by linarith)]

/-- Sine identity `sin(φ₁ - φ₂ + π / 2) = cos(φ₁ - φ₂)`. -/
theorem sin_alphaAngle (φ₁ φ₂ : ℝ) :
    Real.sin (alphaAngle φ₁ φ₂) = Real.cos (φ₁ - φ₂) := by
  rw [alphaAngle_apply, Real.sin_add_pi_div_two]

/-- Under `0 ≤ φ₂ < φ₁ < π`, the doubled eigenvalue-ray angles `2(π - φ₁)` and `2(-φ₂)` are never
congruent modulo `2π`. -/
theorem eigenvalue_ray_angles_ne_mod_two_pi {φ₁ φ₂ : ℝ}
    (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi) (m : ℤ) :
    2 * (Real.pi - φ₁) - 2 * (-φ₂) ≠ (m : ℝ) * (2 * Real.pi) := by
  intro heq
  have hpos : 0 < (m : ℝ) * (2 * Real.pi) := by linarith
  have hlt : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm0 : 0 < m := Int.cast_pos.mp (pos_of_mul_pos_left hpos h2pi.le)
  have hm1 : m < 1 := by exact_mod_cast (mul_lt_iff_lt_one_left h2pi).mp hlt
  omega

/-- Uniform positive norm separation between points on the two nonnegative eigenvalue rays
`s exp(2 i (π - φ₁))` and `t exp(-2 i φ₂)` for `0 ≤ φ₂ < φ₁ < π`. -/
theorem exists_ray_sep_bound {φ₁ φ₂ : ℝ}
    (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi) :
    ∃ c_sep > 0, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      c_sep * (s + t) ≤
        ‖(s : ℂ) * Complex.exp (2 * Complex.I * (Real.pi - φ₁)) -
          (t : ℂ) * Complex.exp (-2 * Complex.I * φ₂)‖ := by
  have hsin_pos : 0 < Real.sin (φ₁ - φ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφ₁₂) (by linarith)
  refine ⟨Real.sin (φ₁ - φ₂), hsin_pos, fun s t hs ht ↦ ?_⟩
  set β : ℝ := 2 * Real.pi - 2 * (φ₁ - φ₂)
  set u₂ : ℂ := Complex.exp (-2 * Complex.I * φ₂)
  have hu₂_norm : ‖u₂‖ = 1 := by rw [Complex.norm_exp]; simp
  have hfactor : (s : ℂ) * Complex.exp (2 * Complex.I * (Real.pi - φ₁)) - (t : ℂ) * u₂ =
      u₂ * ((s : ℂ) * Complex.exp (Complex.I * (β : ℂ)) - (t : ℂ)) := by
    have hexp : Complex.exp (2 * Complex.I * ((Real.pi - φ₁ : ℝ) : ℂ)) =
        u₂ * Complex.exp (Complex.I * (β : ℂ)) := by
      simp only [u₂, β]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    push_cast at hexp ⊢; rw [hexp]; ring
  rw [hfactor, norm_mul, hu₂_norm, one_mul]
  set z : ℂ := (s : ℂ) * Complex.exp (Complex.I * (β : ℂ)) - (t : ℂ)
  have hz_re : z.re = s * Real.cos β - t := by
    simp only [z, exp_I_mul_ofReal, Complex.sub_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hz_im : z.im = s * Real.sin β := by
    simp only [z, exp_I_mul_ofReal, Complex.sub_im, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hcos_β : Real.cos β = 1 - 2 * Real.sin (φ₁ - φ₂) ^ 2 := by
    rw [show β = -(2 * (φ₁ - φ₂)) + 2 * Real.pi by simp [β]; ring,
      Real.cos_add_two_pi, Real.cos_neg, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (φ₁ - φ₂)]
  have hid : (s * Real.cos β - t) * (s * Real.cos β - t) +
      (s * Real.sin β) * (s * Real.sin β) =
      (Real.sin (φ₁ - φ₂) * (s + t)) ^ 2 + (Real.cos (φ₁ - φ₂) * (s - t)) ^ 2 := by
    linear_combination s ^ 2 * Real.sin_sq_add_cos_sq β - 2 * s * t * hcos_β -
      (s - t) ^ 2 * Real.sin_sq_add_cos_sq (φ₁ - φ₂)
  have hsq_le : (Real.sin (φ₁ - φ₂) * (s + t)) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im, hid]
    linarith [sq_nonneg (Real.cos (φ₁ - φ₂) * (s - t))]
  exact (pow_le_pow_iff_left₀ (mul_nonneg hsin_pos.le (add_nonneg hs ht))
    (norm_nonneg z) two_ne_zero).mp hsq_le

/-- Repaired exponential growth factor `ℰ(a, ρ, u)` equal to `exp(-i ρ a u)` when `0 ≤ Im(ρ a)`
and `exp(i ρ a u)` when `Im(ρ a) < 0`. -/
@[expose]
def expGrowthE (a ρ : ℂ) (u : ℝ) : ℂ :=
  if 0 ≤ (ρ * a).im then Complex.exp (-Complex.I * ρ * a * u)
  else Complex.exp (Complex.I * ρ * a * u)

theorem expGrowthE_def (a ρ : ℂ) (u : ℝ) :
    expGrowthE a ρ u =
      if 0 ≤ (ρ * a).im then Complex.exp (-Complex.I * ρ * a * u)
      else Complex.exp (Complex.I * ρ * a * u) := rfl

/-- `expGrowthE a ρ u` is never zero. -/
theorem expGrowthE_ne_zero (a ρ : ℂ) (u : ℝ) : expGrowthE a ρ u ≠ 0 := by
  rw [expGrowthE_def]; split_ifs <;> exact Complex.exp_ne_zero _

private lemma re_I_mul_mul_ofReal (w : ℂ) (u : ℝ) :
    (Complex.I * w * (u : ℂ)).re = -w.im * u ∧ (-Complex.I * w * (u : ℂ)).re = w.im * u := by
  simp [Complex.mul_re]

/-- Exact modulus formula `‖expGrowthE a ρ u‖ = exp(|Im(ρ a)| u)`. -/
@[simp, grind =]
theorem norm_expGrowthE (a ρ : ℂ) (u : ℝ) :
    ‖expGrowthE a ρ u‖ = Real.exp (|(ρ * a).im| * u) := by
  rw [expGrowthE_def]
  split_ifs with h
  · rw [Complex.norm_exp, abs_of_nonneg h, show -Complex.I * ρ * a * (u : ℂ) =
      -Complex.I * (ρ * a) * (u : ℂ) by ring, (re_I_mul_mul_ofReal (ρ * a) u).2]
  · push Not at h
    rw [Complex.norm_exp, abs_of_neg h, show Complex.I * ρ * a * (u : ℂ) =
      Complex.I * (ρ * a) * (u : ℂ) by ring, (re_I_mul_mul_ofReal (ρ * a) u).1]

/-- For `0 ≤ u`, `1 ≤ ‖expGrowthE a ρ u‖`. -/
theorem norm_expGrowthE_ge_one (a ρ : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ ‖expGrowthE a ρ u‖ := by
  rw [norm_expGrowthE]; exact Real.one_le_exp (mul_nonneg (abs_nonneg _) hu)

/-- Additive law `expGrowthE a ρ (u + v) = expGrowthE a ρ u * expGrowthE a ρ v`. -/
theorem expGrowthE_add (a ρ : ℂ) (u v : ℝ) :
    expGrowthE a ρ (u + v) = expGrowthE a ρ u * expGrowthE a ρ v := by
  simp only [expGrowthE_def]; split_ifs <;> · push_cast; rw [mul_add, Complex.exp_add]

/-- Both oscillatory exponentials `exp(± i ρ a u)` are bounded in norm by `‖expGrowthE a ρ u‖`
for `0 ≤ u`. -/
theorem norm_cexp_I_mul_le_norm_expGrowthE (a ρ : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.exp (Complex.I * ρ * a * u)‖ ≤ ‖expGrowthE a ρ u‖ ∧
      ‖Complex.exp (-Complex.I * ρ * a * u)‖ ≤ ‖expGrowthE a ρ u‖ := by
  rw [norm_expGrowthE, Complex.norm_exp, Complex.norm_exp,
    show Complex.I * ρ * a * (u : ℂ) = Complex.I * (ρ * a) * (u : ℂ) by ring,
    show -Complex.I * ρ * a * (u : ℂ) = -Complex.I * (ρ * a) * (u : ℂ) by ring,
    (re_I_mul_mul_ofReal (ρ * a) u).1, (re_I_mul_mul_ofReal (ρ * a) u).2]
  exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs _) hu),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hu)⟩

/-- Repaired growth bound `‖cos(ρ a u)‖ ≤ ‖expGrowthE a ρ u‖` for `0 ≤ u`. -/
theorem norm_cos_le_norm_expGrowthE (a ρ : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.cos (ρ * a * u)‖ ≤ ‖expGrowthE a ρ u‖ := by
  obtain ⟨h1, h2⟩ := norm_cexp_I_mul_le_norm_expGrowthE a ρ hu
  rw [Complex.cos, show ρ * a * (u : ℂ) * Complex.I = Complex.I * ρ * a * (u : ℂ) by ring,
    show -(ρ * a * (u : ℂ)) * Complex.I = -Complex.I * ρ * a * (u : ℂ) by ring, norm_div,
    Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp (Complex.I * ρ * a * u))
    (Complex.exp (-Complex.I * ρ * a * u))]

/-- Literal sign formula `exp(± i ρ a u)` on `Π^±(a)` as printed in the source text. -/
@[expose]
def paperLiteralExpGrowth (a ρ : ℂ) (u : ℝ) : ℂ :=
  if 0 ≤ (ρ * a).im then Complex.exp (Complex.I * ρ * a * u)
  else Complex.exp (-Complex.I * ρ * a * u)

theorem paperLiteralExpGrowth_def (a ρ : ℂ) (u : ℝ) :
    paperLiteralExpGrowth a ρ u =
      if 0 ≤ (ρ * a).im then Complex.exp (Complex.I * ρ * a * u)
      else Complex.exp (-Complex.I * ρ * a * u) := rfl

/-- On `halfPlanePos a` with `0 < u`, the literal factor `paperLiteralExpGrowth a ρ u` has norm
`exp(-Im(ρ a) u) < 1`. -/
theorem norm_paperLiteralExpGrowth_on_halfPlanePos {a ρ : ℂ} {u : ℝ}
    (hρ : ρ ∈ halfPlanePos a) (hu : 0 < u) :
    ‖paperLiteralExpGrowth a ρ u‖ = Real.exp (-(ρ * a).im * u) ∧
      ‖paperLiteralExpGrowth a ρ u‖ < 1 := by
  have him : 0 < (ρ * a).im := hρ
  have heq : ‖paperLiteralExpGrowth a ρ u‖ = Real.exp (-(ρ * a).im * u) := by
    rw [paperLiteralExpGrowth_def]
    split_ifs with h
    · rw [Complex.norm_exp, show Complex.I * ρ * a * (u : ℂ) =
        Complex.I * (ρ * a) * (u : ℂ) by ring, (re_I_mul_mul_ofReal (ρ * a) u).1]
    · linarith
  exact ⟨heq, heq ▸ Real.exp_lt_one_iff.mpr (by nlinarith)⟩

/-- Counterexample showing that for `a ≠ 0` and `0 < u`, `paperLiteralExpGrowth` decays to `0`
along `(t I) / a ∈ halfPlanePos a` as `t → +∞` and cannot uniformly bound `‖cos(ρ a u)‖` on
`halfPlanePos a` (the zero-potential, zero-Robin solution `φ(u, λ) = cos(ρ a u)`). -/
theorem counterexample_literal_expGrowth_tends_zero {a : ℂ} {u : ℝ}
    (ha : a ≠ 0) (hu : 0 < u) :
    Tendsto (fun t : ℝ ↦ ‖paperLiteralExpGrowth a ((t : ℂ) * Complex.I / a) u‖) atTop (𝓝 0) ∧
      ¬ ∃ C : ℝ, ∀ ρ ∈ halfPlanePos a,
        ‖Complex.cos (ρ * a * u)‖ ≤ C * ‖paperLiteralExpGrowth a ρ u‖ := by
  have hmem : ∀ {t : ℝ}, 0 < t → ((t : ℂ) * Complex.I / a) ∈ halfPlanePos a := fun ht ↦ by
    rw [mem_halfPlanePos, div_mul_cancel₀ _ ha]; simpa using ht
  have hnorm_ray : ∀ {t : ℝ}, 0 < t →
      ‖paperLiteralExpGrowth a ((t : ℂ) * Complex.I / a) u‖ = Real.exp (-t * u) := fun ht ↦ by
    have h := (norm_paperLiteralExpGrowth_on_halfPlanePos (hmem ht) hu).1
    rw [div_mul_cancel₀ _ ha] at h; simpa using h
  refine ⟨?_, ?_⟩
  · refine (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hu))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply, id_eq, hnorm_ray ht, neg_mul]
  · rintro ⟨C, hC⟩
    set B : ℝ := max (2 * C) 1 + 1
    set t : ℝ := (Real.log B + 1) / (2 * u)
    have hB_gt_one : 1 < B := by linarith [le_max_right (2 * C) 1]
    have ht_pos : 0 < t := div_pos (by linarith [Real.log_pos hB_gt_one]) (by positivity)
    have hbound := hC ((t : ℂ) * Complex.I / a) (hmem ht_pos)
    rw [hnorm_ray ht_pos, div_mul_cancel₀ _ ha] at hbound
    have hcos_eq : Complex.cos ((t : ℂ) * Complex.I * (u : ℂ)) =
        (((Real.exp (t * u) + Real.exp (-(t * u))) / 2 : ℝ) : ℂ) := by
      rw [Complex.cos]
      have h1 : (t : ℂ) * Complex.I * (u : ℂ) * Complex.I = ((-(t * u) : ℝ) : ℂ) := by
        calc (t : ℂ) * Complex.I * (u : ℂ) * Complex.I
            = ((t : ℂ) * (u : ℂ)) * (Complex.I * Complex.I) := by ring
          _ = ((-(t * u) : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
      have h2 : -((t : ℂ) * Complex.I * (u : ℂ)) * Complex.I = ((t * u : ℝ) : ℂ) := by
        push_cast at h1 ⊢; linear_combination -h1
      rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; ring
    rw [hcos_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hbound
    have hprod : Real.exp (-t * u) * Real.exp (t * u) = 1 := by rw [← Real.exp_add]; simp
    have hsq : Real.exp (2 * t * u) = Real.exp (t * u) * Real.exp (t * u) := by
      rw [← Real.exp_add]; ring_nf
    have hexp_le : Real.exp (2 * t * u) ≤ 2 * C := by
      nlinarith [Real.exp_pos (t * u), Real.exp_pos (-(t * u))]
    have h2tu : 2 * t * u = Real.log B + 1 := by simp only [t]; field_simp [hu.ne']
    have hexp_gt : B < Real.exp (2 * t * u) :=
      calc B = Real.exp (Real.log B) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (Real.log B + 1) := Real.exp_lt_exp.mpr (by linarith)
        _ = Real.exp (2 * t * u) := by rw [h2tu]
    linarith [le_max_left (2 * C) 1]

/-! ### Part 3: Banach Space `m = ℓ^∞(V, ℂ)` and Infinite Matrix Inverse Algebra -/

/-- Index set `V = ℕ × Fin 2` for the spectral-mapping sequence space. -/
abbrev SpectralMapIdx : Type := ℕ × Fin 2

/-- Banach space `m = ℓ^∞(V, ℂ)` of bounded complex sequences indexed by `V = ℕ × Fin 2`. -/
abbrev BoundedSeqV : Type := lp (fun _ : SpectralMapIdx ↦ ℂ) ⊤

private lemma summable_inv_add_one_sq :
    Summable (fun m : ℕ ↦ (((m : ℝ) + 1) ^ 2)⁻¹) := by
  simpa [one_div] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma inv_mul_le_inv_sq_add_inv_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * b)⁻¹ ≤ (a ^ 2)⁻¹ + (b ^ 2)⁻¹ := by
  have hsub : 0 ≤ (a ^ 2 + b ^ 2 - a * b) / (a ^ 2 * b ^ 2) :=
    div_nonneg (by nlinarith [sq_nonneg (a - b)]) (by positivity)
  have heq : (a ^ 2)⁻¹ + (b ^ 2)⁻¹ - (a * b)⁻¹ = (a ^ 2 + b ^ 2 - a * b) / (a ^ 2 * b ^ 2) := by
    field_simp [ha.ne', hb.ne']; ring
  linarith

private lemma finset_sum_inv_abs_sub_add_one_sq_le (n : ℕ) (s : Finset ℕ) :
    (∑ k ∈ s, ((|(n : ℝ) - (k : ℝ)| + 1) ^ 2)⁻¹) ≤
      2 * (∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) := by
  classical
  set S₂ := ∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k ↦ k ≤ n)]
  have hle1 : (∑ k ∈ s.filter (fun k ↦ k ≤ n), ((|(n : ℝ) - (k : ℝ)| + 1) ^ 2)⁻¹) ≤ S₂ := by
    have hinj : Set.InjOn (fun k ↦ n - k) (s.filter (fun k ↦ k ≤ n)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      dsimp only at heq; omega
    have himg : (∑ k ∈ s.filter (fun k ↦ k ≤ n), ((|(n : ℝ) - (k : ℝ)| + 1) ^ 2)⁻¹) =
        ∑ m ∈ (s.filter (fun k ↦ k ≤ n)).image (fun k ↦ n - k), (((m : ℝ) + 1) ^ 2)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter] at hk
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk.2)), Nat.cast_sub hk.2]
    exact himg ▸ summable_inv_add_one_sq.sum_le_tsum _ fun _ _ ↦ by positivity
  have hle2 : (∑ k ∈ s.filter (fun k ↦ ¬ k ≤ n), ((|(n : ℝ) - (k : ℝ)| + 1) ^ 2)⁻¹) ≤ S₂ := by
    have hinj : Set.InjOn (fun k ↦ k - n) (s.filter (fun k ↦ ¬ k ≤ n)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      dsimp only at heq; omega
    have himg : (∑ k ∈ s.filter (fun k ↦ ¬ k ≤ n), ((|(n : ℝ) - (k : ℝ)| + 1) ^ 2)⁻¹) =
        ∑ m ∈ (s.filter (fun k ↦ ¬ k ≤ n)).image (fun k ↦ k - n), (((m : ℝ) + 1) ^ 2)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter] at hk
      have hkn : n ≤ k := by omega
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkn)), Nat.cast_sub hkn]
    exact himg ▸ summable_inv_add_one_sq.sum_le_tsum _ fun _ _ ↦ by positivity
  linarith

private lemma finset_sum_conv_le (n : ℕ) (s : Finset ℕ) :
    (∑ k ∈ s, (((k : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1))⁻¹) ≤
      3 * ∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹ :=
  calc
    ∑ k ∈ s, (((k : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1))⁻¹
      ≤ ∑ k ∈ s, ((((k : ℝ) + 1) ^ 2)⁻¹ + ((|(n : ℝ) - (k : ℝ)| + 1) ^ 2)⁻¹) :=
        Finset.sum_le_sum fun _ _ ↦ inv_mul_le_inv_sq_add_inv_sq (by positivity) (by positivity)
    _ = (∑ k ∈ s, (((k : ℝ) + 1) ^ 2)⁻¹) + ∑ k ∈ s, ((|(n : ℝ) - (k : ℝ)| + 1) ^ 2)⁻¹ :=
        Finset.sum_add_distrib
    _ ≤ (∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) + 2 * (∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) :=
        add_le_add (summable_inv_add_one_sq.sum_le_tsum s fun _ _ ↦ by positivity)
          (finset_sum_inv_abs_sub_add_one_sq_le n s)
    _ = 3 * ∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹ := by ring

/-- Summability of `((k + 1)(|n - k| + 1))⁻¹` over `k : ℕ` for every `n : ℕ`. -/
theorem summable_inv_add_one_mul_abs_sub_add_one (n : ℕ) :
    Summable (fun k : ℕ ↦ (((k : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1))⁻¹) :=
  summable_of_sum_le (fun _ ↦ by positivity) (finset_sum_conv_le n)

/-- Uniform positive upper bound on `∑' k : ℕ, ((k + 1)(|n - k| + 1))⁻¹` independent of `n : ℕ`. -/
theorem exists_uniform_tsum_inv_add_one_mul_abs_sub_add_one :
    ∃ C_conv > 0, ∀ n : ℕ,
      (∑' k : ℕ, (((k : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1))⁻¹) ≤ C_conv := by
  set S₂ := ∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹
  have hS₂_pos : 0 < S₂ := by
    have hle := summable_inv_add_one_sq.le_tsum 0 fun _ _ ↦ by positivity
    norm_num at hle; linarith
  exact ⟨3 * S₂, by positivity, fun n ↦
    le_of_tendsto' (summable_inv_add_one_mul_abs_sub_add_one n).hasSum (finset_sum_conv_le n)⟩

/-- Kernel decay bound `‖K u v‖ ≤ C₁ ξ_{v.1} / (|u.1 - v.1| + 1)` with `0 ≤ ξ_k ≤ C₀ / (k + 1)`
for infinite matrices indexed by `V = ℕ × Fin 2`. -/
@[expose]
def HasMainEqKernelBound (ξ : ℕ → ℝ) (K : SpectralMapIdx → SpectralMapIdx → ℂ) : Prop :=
  (∀ k, 0 ≤ ξ k) ∧
    (∃ C₀ ≥ 0, ∀ k, ξ k ≤ C₀ / ((k : ℝ) + 1)) ∧
    (∃ C₁ ≥ 0, ∀ u v, ‖K u v‖ ≤ C₁ * ξ v.1 / (|(u.1 : ℝ) - (v.1 : ℝ)| + 1))

theorem hasMainEqKernelBound_def (ξ : ℕ → ℝ) (K : SpectralMapIdx → SpectralMapIdx → ℂ) :
    HasMainEqKernelBound ξ K =
      ((∀ k, 0 ≤ ξ k) ∧
        (∃ C₀ ≥ 0, ∀ k, ξ k ≤ C₀ / ((k : ℝ) + 1)) ∧
        (∃ C₁ ≥ 0, ∀ u v, ‖K u v‖ ≤ C₁ * ξ v.1 / (|(u.1 : ℝ) - (v.1 : ℝ)| + 1))) := rfl

@[simp, grind =]
theorem hasMainEqKernelBound_iff {ξ : ℕ → ℝ} {K : SpectralMapIdx → SpectralMapIdx → ℂ} :
    HasMainEqKernelBound ξ K ↔
      (∀ k, 0 ≤ ξ k) ∧
        (∃ C₀ ≥ 0, ∀ k, ξ k ≤ C₀ / ((k : ℝ) + 1)) ∧
        (∃ C₁ ≥ 0, ∀ u v, ‖K u v‖ ≤ C₁ * ξ v.1 / (|(u.1 : ℝ) - (v.1 : ℝ)| + 1)) := Iff.rfl

private lemma hasMainEqKernelBound_neg {ξ : ℕ → ℝ} {K : SpectralMapIdx → SpectralMapIdx → ℂ}
    (h : HasMainEqKernelBound ξ K) : HasMainEqKernelBound ξ (-K) := by
  rcases h with ⟨h1, h2, C₁, hC₁, h3⟩
  exact ⟨h1, h2, C₁, hC₁, fun u v ↦ by simpa using h3 u v⟩

/-- Nonzero benchmark infinite matrix `K u v = ((v.1 + 1)(|u.1 - v.1| + 1))⁻¹` inhabiting
`HasMainEqKernelBound` with weight sequence `ξ k = (k + 1)⁻¹`. -/
theorem hasMainEqKernelBound_canonical :
    HasMainEqKernelBound (fun k ↦ ((k : ℝ) + 1)⁻¹)
      (fun u v ↦ Complex.ofReal (((v.1 : ℝ) + 1) * (|(u.1 : ℝ) - (v.1 : ℝ)| + 1))⁻¹) ∧
      Complex.ofReal (((((0 : SpectralMapIdx).1 : ℝ) + 1) *
        (|((0 : SpectralMapIdx).1 : ℝ) - ((0 : SpectralMapIdx).1 : ℝ)| + 1))⁻¹) ≠ 0 := by
  refine ⟨⟨fun _ ↦ by positivity, ⟨1, zero_le_one, fun k ↦ by simp [one_div]⟩,
    ⟨1, zero_le_one, fun u v ↦ ?_⟩⟩, by norm_num⟩
  dsimp only
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp; linarith

private lemma finset_sum_spectralMapIdx_le {f : ℕ → ℝ} (hf_nonneg : ∀ k, 0 ≤ f k)
    (hf_sum : Summable f) (s : Finset SpectralMapIdx) :
    (∑ v ∈ s, f v.1) ≤ 2 * ∑' k, f k := by
  classical
  have hsub : s ⊆ (s.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 2)) := fun v hv ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv, Finset.mem_univ _⟩
  calc
    ∑ v ∈ s, f v.1
      ≤ ∑ v ∈ (s.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 2)), f v.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nonneg _
    _ = ∑ k ∈ s.image Prod.fst, ∑ _j : Fin 2, f k := Finset.sum_product ..
    _ = 2 * ∑ k ∈ s.image Prod.fst, f k := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, Finset.mul_sum]
    _ ≤ 2 * ∑' k, f k :=
        mul_le_mul_of_nonneg_left (hf_sum.sum_le_tsum _ fun k _ ↦ hf_nonneg k) zero_le_two

private lemma pointwise_bound_of_hasMainEqKernelBound
    {K : SpectralMapIdx → SpectralMapIdx → ℂ} (hK : ∃ ξ, HasMainEqKernelBound ξ K) :
    ∃ A ≥ 0, ∀ u v : SpectralMapIdx,
      ‖K u v‖ ≤ A * (((v.1 : ℝ) + 1) * (|(u.1 : ℝ) - (v.1 : ℝ)| + 1))⁻¹ := by
  obtain ⟨ξ, _, ⟨C₀, hC₀, hξ_le⟩, ⟨C₁, hC₁, hK_le⟩⟩ := hK
  refine ⟨C₁ * C₀, mul_nonneg hC₁ hC₀, fun u v ↦ ?_⟩
  have hv := hξ_le v.1
  calc
    ‖K u v‖ ≤ C₁ * ξ v.1 / (|(u.1 : ℝ) - (v.1 : ℝ)| + 1) := hK_le u v
    _ ≤ C₁ * (C₀ / ((v.1 : ℝ) + 1)) / (|(u.1 : ℝ) - (v.1 : ℝ)| + 1) := by gcongr
    _ = C₁ * C₀ * (((v.1 : ℝ) + 1) * (|(u.1 : ℝ) - (v.1 : ℝ)| + 1))⁻¹ := by field_simp

/-- Row-wise absolute summability `∑_v ‖K u v‖ < ∞` under `HasMainEqKernelBound`. -/
theorem summable_norm_of_hasMainEqKernelBound {K : SpectralMapIdx → SpectralMapIdx → ℂ}
    (hK : ∃ ξ, HasMainEqKernelBound ξ K) (u : SpectralMapIdx) :
    Summable (fun v : SpectralMapIdx ↦ ‖K u v‖) := by
  obtain ⟨A, hA, hbound⟩ := pointwise_bound_of_hasMainEqKernelBound hK
  set g : ℕ → ℝ := fun k ↦ A * (((k : ℝ) + 1) * (|(u.1 : ℝ) - (k : ℝ)| + 1))⁻¹
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := 2 * ∑' k, g k) fun s ↦
    (Finset.sum_le_sum fun v _ ↦ hbound u v).trans
      (finset_sum_spectralMapIdx_le (fun _ ↦ by positivity)
        ((summable_inv_add_one_mul_abs_sub_add_one u.1).mul_left A) s)

/-- Uniform `ℓ¹`-row norm bound `∃ M ≥ 0, ∀ u, ∑' v, ‖K u v‖ ≤ M` under
`HasMainEqKernelBound`. -/
theorem exists_uniform_tsum_norm_of_hasMainEqKernelBound
    {K : SpectralMapIdx → SpectralMapIdx → ℂ} (hK : ∃ ξ, HasMainEqKernelBound ξ K) :
    ∃ M ≥ 0, ∀ u : SpectralMapIdx, (∑' v : SpectralMapIdx, ‖K u v‖) ≤ M := by
  obtain ⟨A, hA, hbound⟩ := pointwise_bound_of_hasMainEqKernelBound hK
  obtain ⟨C_conv, hC_pos, hconv⟩ := exists_uniform_tsum_inv_add_one_mul_abs_sub_add_one
  refine ⟨2 * A * C_conv, by positivity, fun u ↦ ?_⟩
  set g : ℕ → ℝ := fun k ↦ A * (((k : ℝ) + 1) * (|(u.1 : ℝ) - (k : ℝ)| + 1))⁻¹
  refine le_of_tendsto' (summable_norm_of_hasMainEqKernelBound hK u).hasSum fun s ↦ ?_
  calc
    ∑ v ∈ s, ‖K u v‖ ≤ ∑ v ∈ s, g v.1 := Finset.sum_le_sum fun v _ ↦ hbound u v
    _ ≤ 2 * ∑' k, g k := finset_sum_spectralMapIdx_le (fun _ ↦ by positivity)
        ((summable_inv_add_one_mul_abs_sub_add_one u.1).mul_left A) s
    _ = 2 * (A * ∑' k : ℕ, (((k : ℝ) + 1) * (|(u.1 : ℝ) - (k : ℝ)| + 1))⁻¹) := by
        rw [tsum_mul_left]
    _ ≤ 2 * (A * C_conv) := by gcongr; exact hconv u.1
    _ = 2 * A * C_conv := by ring

/-- Row-series absolute summability `Summable (fun v ↦ ‖K u v * χ v‖)` for `χ ∈ BoundedSeqV`. -/
theorem summable_norm_mul_boundedSeqV {K : SpectralMapIdx → SpectralMapIdx → ℂ}
    (hK : ∃ ξ, HasMainEqKernelBound ξ K) (χ : BoundedSeqV) (u : SpectralMapIdx) :
    Summable (fun v : SpectralMapIdx ↦ ‖K u v * χ v‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    ((summable_norm_of_hasMainEqKernelBound hK u).mul_right ‖χ‖)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero χ v) (norm_nonneg _)

/-- Continuous linear operator on `BoundedSeqV` induced by an infinite matrix `K` satisfying
`HasMainEqKernelBound`. -/
def seqMatrixCLM (K : SpectralMapIdx → SpectralMapIdx → ℂ)
    (hK : ∃ ξ, HasMainEqKernelBound ξ K) : BoundedSeqV →L[ℂ] BoundedSeqV := by
  classical
  let M := (exists_uniform_tsum_norm_of_hasMainEqKernelBound hK).choose
  have hM_spec := (exists_uniform_tsum_norm_of_hasMainEqKernelBound hK).choose_spec
  have hrow_bound (χ : BoundedSeqV) (u : SpectralMapIdx) :
      ‖∑' v : SpectralMapIdx, K u v * χ v‖ ≤ M * ‖χ‖ :=
    calc
      ‖∑' v : SpectralMapIdx, K u v * χ v‖
        ≤ ∑' v : SpectralMapIdx, ‖K u v * χ v‖ :=
          norm_tsum_le_tsum_norm (summable_norm_mul_boundedSeqV hK χ u)
      _ ≤ ∑' v : SpectralMapIdx, ‖K u v‖ * ‖χ‖ :=
          (summable_norm_mul_boundedSeqV hK χ u).tsum_le_tsum
            (fun v ↦ norm_mul (K u v) (χ v) ▸ mul_le_mul_of_nonneg_left
              (lp.norm_apply_le_norm ENNReal.top_ne_zero χ v) (norm_nonneg _))
            ((summable_norm_of_hasMainEqKernelBound hK u).mul_right ‖χ‖)
      _ = (∑' v : SpectralMapIdx, ‖K u v‖) * ‖χ‖ := tsum_mul_right
      _ ≤ M * ‖χ‖ := mul_le_mul_of_nonneg_right (hM_spec.2 u) (norm_nonneg χ)
  refine LinearMap.mkContinuous
    { toFun := fun χ ↦ ⟨fun u ↦ ∑' v : SpectralMapIdx, K u v * χ v,
        memℓp_infty ⟨M * ‖χ‖, by rintro _ ⟨u, rfl⟩; exact hrow_bound χ u⟩⟩
      map_add' := fun χ₁ χ₂ ↦ by
        ext u; simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact ((summable_norm_mul_boundedSeqV hK χ₁ u).of_norm).tsum_add
          ((summable_norm_mul_boundedSeqV hK χ₂ u).of_norm)
      map_smul' := fun c χ ↦ by
        ext u; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [← mul_assoc, mul_comm (K u _) c, mul_assoc]; exact tsum_mul_left }
    M fun χ ↦ lp.norm_le_of_forall_le (mul_nonneg hM_spec.1 (norm_nonneg χ)) (hrow_bound χ)

@[simp, grind =]
theorem seqMatrixCLM_apply (K : SpectralMapIdx → SpectralMapIdx → ℂ)
    (hK : ∃ ξ, HasMainEqKernelBound ξ K) (χ : BoundedSeqV) (u : SpectralMapIdx) :
    seqMatrixCLM K hK χ u = ∑' v : SpectralMapIdx, K u v * χ v := by
  simp [seqMatrixCLM]

/-- Absolute summability of the matrix-product series `∑_v ‖K₁ u v * K₂ v w‖` for two kernels
satisfying `HasMainEqKernelBound`. -/
theorem summable_norm_matrix_mul {K₁ K₂ : SpectralMapIdx → SpectralMapIdx → ℂ}
    (hK₁ : ∃ ξ, HasMainEqKernelBound ξ K₁) (hK₂ : ∃ ξ, HasMainEqKernelBound ξ K₂)
    (u w : SpectralMapIdx) :
    Summable (fun v : SpectralMapIdx ↦ ‖K₁ u v * K₂ v w‖) := by
  obtain ⟨M₂, _, hM₂⟩ := exists_uniform_tsum_norm_of_hasMainEqKernelBound hK₂
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    ((summable_norm_of_hasMainEqKernelBound hK₁ u).mul_right M₂)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (((summable_norm_of_hasMainEqKernelBound hK₂ v).le_tsum w fun _ _ ↦ norm_nonneg _).trans
      (hM₂ v)) (norm_nonneg _)

/-- Fubini associativity for `seqMatrixCLM`: composing `seqMatrixCLM K₁ hK₁` with
`seqMatrixCLM K₂ hK₂` acts by the matrix-product kernel `∑' v, K₁ u v * K₂ v w`. -/
theorem seqMatrixCLM_comp_apply {K₁ K₂ : SpectralMapIdx → SpectralMapIdx → ℂ}
    (hK₁ : ∃ ξ, HasMainEqKernelBound ξ K₁) (hK₂ : ∃ ξ, HasMainEqKernelBound ξ K₂)
    (χ : BoundedSeqV) (u : SpectralMapIdx) :
    seqMatrixCLM K₁ hK₁ (seqMatrixCLM K₂ hK₂ χ) u =
      ∑' w : SpectralMapIdx, (∑' v : SpectralMapIdx, K₁ u v * K₂ v w) * χ w ∧
      Summable (fun w : SpectralMapIdx ↦ (∑' v : SpectralMapIdx, K₁ u v * K₂ v w) * χ w) := by
  obtain ⟨M₂, _, hM₂⟩ := exists_uniform_tsum_norm_of_hasMainEqKernelBound hK₂
  let H : SpectralMapIdx × SpectralMapIdx → ℂ := fun p ↦ K₁ u p.1 * K₂ p.1 p.2 * χ p.2
  have hH_row_norm (v : SpectralMapIdx) : Summable (fun w : SpectralMapIdx ↦ ‖H (v, w)‖) := by
    have heq : (fun w ↦ ‖H (v, w)‖) = fun w ↦ ‖K₁ u v‖ * ‖K₂ v w * χ w‖ := by
      ext w; simp [H, mul_assoc]
    exact heq ▸ (summable_norm_mul_boundedSeqV hK₂ χ v).mul_left ‖K₁ u v‖
  have hH_prod_norm : Summable (fun p : SpectralMapIdx × SpectralMapIdx ↦ ‖H p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨hH_row_norm, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun v ↦ ?_) ((summable_norm_of_hasMainEqKernelBound hK₁ u).mul_right (M₂ * ‖χ‖))⟩
    calc
      ∑' w : SpectralMapIdx, ‖H (v, w)‖
        = ‖K₁ u v‖ * ∑' w : SpectralMapIdx, ‖K₂ v w * χ w‖ := by
          simp_rw [H, mul_assoc, norm_mul]; exact tsum_mul_left
      _ ≤ ‖K₁ u v‖ * ((∑' w : SpectralMapIdx, ‖K₂ v w‖) * ‖χ‖) := by
          gcongr; rw [← tsum_mul_right]
          exact (summable_norm_mul_boundedSeqV hK₂ χ v).tsum_le_tsum
            (fun w ↦ norm_mul (K₂ v w) (χ w) ▸ mul_le_mul_of_nonneg_left
              (lp.norm_apply_le_norm ENNReal.top_ne_zero χ w) (norm_nonneg _))
            ((summable_norm_of_hasMainEqKernelBound hK₂ v).mul_right ‖χ‖)
      _ ≤ ‖K₁ u v‖ * (M₂ * ‖χ‖) := by gcongr; exact hM₂ v
  have hH_sum : Summable H := hH_prod_norm.of_norm
  have hH_col_norm (w : SpectralMapIdx) : Summable (fun v : SpectralMapIdx ↦ ‖H (v, w)‖) := by
    have heq : (fun v ↦ ‖H (v, w)‖) = fun v ↦ ‖K₁ u v * K₂ v w‖ * ‖χ w‖ := by
      ext v; simp [H]
    exact heq ▸ (summable_norm_matrix_mul hK₁ hK₂ u w).mul_right ‖χ w‖
  let Hswap : SpectralMapIdx × SpectralMapIdx → ℂ := fun p ↦ H (p.2, p.1)
  have hswap_norm : Summable (fun p : SpectralMapIdx × SpectralMapIdx ↦ ‖Hswap p‖) :=
    (Equiv.prodComm SpectralMapIdx SpectralMapIdx).summable_iff.mpr hH_prod_norm
  have hswap_sum : Summable Hswap := hswap_norm.of_norm
  have hfubini : (∑' v : SpectralMapIdx, ∑' w : SpectralMapIdx, H (v, w)) =
      ∑' w : SpectralMapIdx, ∑' v : SpectralMapIdx, H (v, w) := by
    have h1 := hH_sum.tsum_prod' (fun v ↦ (hH_row_norm v).of_norm)
    have h2 := hswap_sum.tsum_prod' (fun w ↦ (hH_col_norm w).of_norm)
    have h3 : (∑' p, Hswap p) = ∑' p, H p :=
      (Equiv.prodComm SpectralMapIdx SpectralMapIdx).tsum_eq H
    rw [← h1, ← h3, h2]
  have houter_sum :
      Summable (fun w : SpectralMapIdx ↦ (∑' v : SpectralMapIdx, K₁ u v * K₂ v w) * χ w) := by
    have hcol_tsum : Summable (fun w : SpectralMapIdx ↦ ∑' v : SpectralMapIdx, ‖H (v, w)‖) :=
      ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hswap_norm).2
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun w ↦ ?_) hcol_tsum).of_norm
    calc
      ‖(∑' v : SpectralMapIdx, K₁ u v * K₂ v w) * χ w‖
        = ‖∑' v : SpectralMapIdx, H (v, w)‖ := by
          congr 1; simp_rw [H, tsum_mul_right]
      _ ≤ ∑' v : SpectralMapIdx, ‖H (v, w)‖ := norm_tsum_le_tsum_norm (hH_col_norm w)
  have hinner : (∑' v : SpectralMapIdx, K₁ u v * seqMatrixCLM K₂ hK₂ χ v) =
      ∑' v : SpectralMapIdx, ∑' w : SpectralMapIdx, H (v, w) := by
    refine tsum_congr fun v ↦ ?_
    rw [seqMatrixCLM_apply, ← tsum_mul_left]
    exact tsum_congr fun w ↦ by simp [H, mul_assoc]
  refine ⟨?_, houter_sum⟩
  rw [seqMatrixCLM_apply, hinner, hfubini]
  exact tsum_congr fun w ↦ by simp [H, tsum_mul_right]

private lemma id_add_comp_id_sub_eq_id {A B : SpectralMapIdx → SpectralMapIdx → ℂ}
    (hA : ∃ ξ, HasMainEqKernelBound ξ A) (hB : ∃ ξ, HasMainEqKernelBound ξ B)
    (hrel : ∀ u w : SpectralMapIdx,
      B u w - A u w + (∑' v : SpectralMapIdx, A u v * B v w) = 0) :
    (ContinuousLinearMap.id ℂ BoundedSeqV + seqMatrixCLM A hA).comp
      (ContinuousLinearMap.id ℂ BoundedSeqV - seqMatrixCLM B hB) =
      ContinuousLinearMap.id ℂ BoundedSeqV := by
  ext χ u
  have hvec : ((ContinuousLinearMap.id ℂ BoundedSeqV + seqMatrixCLM A hA).comp
      (ContinuousLinearMap.id ℂ BoundedSeqV - seqMatrixCLM B hB)) χ =
      χ - seqMatrixCLM B hB χ + seqMatrixCLM A hA χ -
        seqMatrixCLM A hA (seqMatrixCLM B hB χ) := by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub]
    abel
  rw [hvec]
  obtain ⟨hfub, hsum_prod⟩ := seqMatrixCLM_comp_apply hA hB χ u
  have hsum_B := (summable_norm_mul_boundedSeqV hB χ u).of_norm
  have hsum_A := (summable_norm_mul_boundedSeqV hA χ u).of_norm
  simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply,
    ContinuousLinearMap.id_apply]
  rw [hfub, seqMatrixCLM_apply A hA χ u, seqMatrixCLM_apply B hB χ u]
  have hcomb : -(∑' w, B u w * χ w) + (∑' w, A u w * χ w) -
      (∑' w, (∑' v, A u v * B v w) * χ w) =
      -(∑' w, (B u w - A u w + ∑' v, A u v * B v w) * χ w) := by
    have heq : (fun w ↦ B u w * χ w - A u w * χ w + (∑' v, A u v * B v w) * χ w) =
        fun w ↦ (B u w - A u w + ∑' v, A u v * B v w) * χ w := by ext w; ring
    rw [← heq, (hsum_B.sub hsum_A).tsum_add hsum_prod, hsum_B.tsum_sub hsum_A]; ring
  have hzero : (∑' w, (B u w - A u w + ∑' v, A u v * B v w) * χ w) = 0 := by
    simp_rw [hrel u, zero_mul, tsum_zero]
  linear_combination hcomb + neg_eq_zero.mpr hzero

/-- Operator identity `(I + K̃)(I - K) = I` and `(I - K)(I + K̃) = I` on `BoundedSeqV` from the
pointwise main-equation kernel relations `K - K̃ + K̃ K = 0` and `K - K̃ + K K̃ = 0`. -/
theorem id_add_seqMatrixCLM_comp_id_sub {Ktilde K : SpectralMapIdx → SpectralMapIdx → ℂ}
    (hKtilde : ∃ ξ, HasMainEqKernelBound ξ Ktilde) (hK : ∃ ξ, HasMainEqKernelBound ξ K)
    (hleft : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, Ktilde u v * K v w) = 0)
    (hright : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, K u v * Ktilde v w) = 0) :
    (ContinuousLinearMap.id ℂ BoundedSeqV + seqMatrixCLM Ktilde hKtilde).comp
        (ContinuousLinearMap.id ℂ BoundedSeqV - seqMatrixCLM K hK) =
      ContinuousLinearMap.id ℂ BoundedSeqV ∧
    (ContinuousLinearMap.id ℂ BoundedSeqV - seqMatrixCLM K hK).comp
        (ContinuousLinearMap.id ℂ BoundedSeqV + seqMatrixCLM Ktilde hKtilde) =
      ContinuousLinearMap.id ℂ BoundedSeqV := by
  refine ⟨id_add_comp_id_sub_eq_id hKtilde hK hleft, ?_⟩
  have hK_neg : ∃ ξ, HasMainEqKernelBound ξ (-K) :=
    let ⟨ξ, hξ⟩ := hK; ⟨ξ, hasMainEqKernelBound_neg hξ⟩
  have hKt_neg : ∃ ξ, HasMainEqKernelBound ξ (-Ktilde) :=
    let ⟨ξ, hξ⟩ := hKtilde; ⟨ξ, hasMainEqKernelBound_neg hξ⟩
  have hneg1 : ContinuousLinearMap.id ℂ BoundedSeqV - seqMatrixCLM K hK =
      ContinuousLinearMap.id ℂ BoundedSeqV + seqMatrixCLM (-K) hK_neg := by
    ext χ u; simp [sub_eq_add_neg, tsum_neg]
  have hneg2 : ContinuousLinearMap.id ℂ BoundedSeqV + seqMatrixCLM Ktilde hKtilde =
      ContinuousLinearMap.id ℂ BoundedSeqV - seqMatrixCLM (-Ktilde) hKt_neg := by
    ext χ u; simp [sub_eq_add_neg, tsum_neg]
  rw [hneg1, hneg2]
  refine id_add_comp_id_sub_eq_id hK_neg hKt_neg fun u w ↦ ?_
  simpa [sub_eq_add_neg, add_comm, add_left_comm] using hright u w

/-- Continuous linear equivalence `BoundedSeqV ≃L[ℂ] BoundedSeqV` with forward map
`I + seqMatrixCLM Ktilde hKtilde` and inverse map `I - seqMatrixCLM K hK`. -/
def mainEqLinearEquiv (Ktilde K : SpectralMapIdx → SpectralMapIdx → ℂ)
    (hKtilde : ∃ ξ, HasMainEqKernelBound ξ Ktilde) (hK : ∃ ξ, HasMainEqKernelBound ξ K)
    (hleft : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, Ktilde u v * K v w) = 0)
    (hright : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, K u v * Ktilde v w) = 0) :
    BoundedSeqV ≃L[ℂ] BoundedSeqV :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℂ BoundedSeqV + seqMatrixCLM Ktilde hKtilde)
    (ContinuousLinearMap.id ℂ BoundedSeqV - seqMatrixCLM K hK)
    (fun f ↦ DFunLike.congr_fun
      (id_add_seqMatrixCLM_comp_id_sub hKtilde hK hleft hright).2 f)
    (fun g ↦ DFunLike.congr_fun
      (id_add_seqMatrixCLM_comp_id_sub hKtilde hK hleft hright).1 g)

@[simp, grind =]
theorem mainEqLinearEquiv_apply (Ktilde K : SpectralMapIdx → SpectralMapIdx → ℂ)
    (hKtilde : ∃ ξ, HasMainEqKernelBound ξ Ktilde) (hK : ∃ ξ, HasMainEqKernelBound ξ K)
    (hleft : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, Ktilde u v * K v w) = 0)
    (hright : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, K u v * Ktilde v w) = 0)
    (f : BoundedSeqV) :
    mainEqLinearEquiv Ktilde K hKtilde hK hleft hright f =
      f + seqMatrixCLM Ktilde hKtilde f := by
  rw [mainEqLinearEquiv]; rfl

@[simp, grind =]
theorem mainEqLinearEquiv_symm_apply (Ktilde K : SpectralMapIdx → SpectralMapIdx → ℂ)
    (hKtilde : ∃ ξ, HasMainEqKernelBound ξ Ktilde) (hK : ∃ ξ, HasMainEqKernelBound ξ K)
    (hleft : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, Ktilde u v * K v w) = 0)
    (hright : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, K u v * Ktilde v w) = 0)
    (g : BoundedSeqV) :
    (mainEqLinearEquiv Ktilde K hKtilde hK hleft hright).symm g =
      g - seqMatrixCLM K hK g := by
  rw [mainEqLinearEquiv]; rfl

/-- Equivalence `f + seqMatrixCLM Ktilde hKtilde f = g ↔ f = g - seqMatrixCLM K hK g` for the
main equation in `BoundedSeqV`. -/
theorem mainEq_eq_iff {Ktilde K : SpectralMapIdx → SpectralMapIdx → ℂ}
    (hKtilde : ∃ ξ, HasMainEqKernelBound ξ Ktilde) (hK : ∃ ξ, HasMainEqKernelBound ξ K)
    (hleft : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, Ktilde u v * K v w) = 0)
    (hright : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, K u v * Ktilde v w) = 0)
    (f g : BoundedSeqV) :
    f + seqMatrixCLM Ktilde hKtilde f = g ↔ f = g - seqMatrixCLM K hK g := by
  let e := mainEqLinearEquiv Ktilde K hKtilde hK hleft hright
  change e f = g ↔ f = e.symm g
  exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩

/-- Unique solvability of the main equation `f + K̃ f = g` in `m = ℓ^∞(V, ℂ)`, with unique
solution `f = g - K g`. -/
theorem existsUnique_mainEq_solution {Ktilde K : SpectralMapIdx → SpectralMapIdx → ℂ}
    (hKtilde : ∃ ξ, HasMainEqKernelBound ξ Ktilde) (hK : ∃ ξ, HasMainEqKernelBound ξ K)
    (hleft : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, Ktilde u v * K v w) = 0)
    (hright : ∀ u w : SpectralMapIdx,
      K u w - Ktilde u w + (∑' v : SpectralMapIdx, K u v * Ktilde v w) = 0)
    (g : BoundedSeqV) :
    ∃! f : BoundedSeqV, f + seqMatrixCLM Ktilde hKtilde f = g :=
  ⟨g - seqMatrixCLM K hK g,
    (mainEq_eq_iff hKtilde hK hleft hright _ g).mpr rfl,
    fun f hf ↦ (mainEq_eq_iff hKtilde hK hleft hright f g).mp hf⟩

end Papers.arxiv_2402_05697
