module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "Almost Auerbach,
   Markushevich and Schauder bases in Hilbert and Banach spaces", arXiv:2406.16467,
   https://arxiv.org/abs/2406.16467v1, DOI: https://doi.org/10.1016/j.jfa.2025.110895. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16467.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Explicit Non-Strong `(1 + ε_n)`-Bounded Markushevich Bases in `ℓ²`

This module formalizes under standard Lean axioms the explicit Hilbert-space biorthogonal
construction and existence theorem for non-strong `(1 + ε_n)`-bounded Markushevich bases in `ℓ²`
from Anton Tselishchev, *Almost Auerbach, Markushevich and Schauder bases in Hilbert and Banach
spaces* (`arXiv:2406.16467`).

## Main declarations

- `Papers.arxiv_2406_16467.tselishchevBeta`,
  `Papers.arxiv_2406_16467.not_summable_sq_tselishchevBeta_even`,
  `Papers.arxiv_2406_16467.not_summable_sq_tselishchevBeta_odd`,
  `Papers.arxiv_2406_16467.tselishchevAlpha`,
  `Papers.arxiv_2406_16467.tselishchevBeta_mul_add_tselishchevAlpha_add_comm`
- `Papers.arxiv_2406_16467.tselishchevPrimal`,
  `Papers.arxiv_2406_16467.tselishchevDualVec`,
  `Papers.arxiv_2406_16467.tselishchevDual`,
  `Papers.arxiv_2406_16467.tselishchevPrimal_apply_zero`,
  `Papers.arxiv_2406_16467.tselishchevPrimal_apply_odd_coord`,
  `Papers.arxiv_2406_16467.tselishchevPrimal_apply_even_coord`,
  `Papers.arxiv_2406_16467.tselishchevPrimal_apply_of_lt_two_mul_of_gt`
- `Papers.arxiv_2406_16467.inner_tselishchevDualVec_tselishchevPrimal`,
  `Papers.arxiv_2406_16467.isBiorthogonal_tselishchevPrimal`,
  `Papers.arxiv_2406_16467.norm_tselishchevPrimal_mul_norm_tselishchevDualVec_le`,
  `Papers.arxiv_2406_16467.isOneAddBoundedBiorthogonal_tselishchevPrimal`,
  `Papers.arxiv_2406_16467.isFundamental_tselishchevPrimal`,
  `Papers.arxiv_2406_16467.isTotalDual_tselishchevDual`,
  `Papers.arxiv_2406_16467.isOneAddBoundedMarkushevichBasis_tselishchevPrimal`,
  `Papers.arxiv_2406_16467.not_isStrongMarkushevichBasis_tselishchevPrimal`
- `Papers.arxiv_2406_16467.exists_not_isStrongMarkushevichBasis_lp_two`,
  `Papers.arxiv_2406_16467.exists_not_isStrong_not_isPermutedSchauderBasis_lp_two`,
  `Papers.arxiv_2406_16467.exists_almostAuerbach_not_isStrongMarkushevichBasis_lp_two`

## Source correspondence

- Section 1.2 (`main.tex` lines 89–95): existence of a `(1 + ε_n)`-bounded non-strong Markushevich
  basis in `ℓ²` for every nonnegative divergent sequence `(ε_n)`, and consequence that it is neither
  a Riesz/unconditional basis nor a Schauder basis after any permutation.
- Section 2 (`main.tex` lines 122–193): coefficients `β_m = c_m^{1/2}` and `α_{m,n}`, explicit
  system `(x_n, y_n)` in `ℓ²` on `{𝔢} ∪ {e_n}_{n ≥ 1}`, completeness and totality (Section 2.1),
  biorthogonality (Section 2.2), failure of the strong M-basis property at `𝔢` (Section 2.3),
  `(1 + ε_n)` norm-product bound (Section 2.4), and isometric extension from strictly positive
  antitone null-convergent sequences to arbitrary nonnegative divergent sequences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16467

open Filter Set Topology
open scoped ENNReal ComplexConjugate

/-! ### Square-root and coupling coefficients `β_n` and `α_{m, n}` -/

section Coefficients

private lemma tselishchevSeq_nonneg_of_nonneg {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) :
    ∀ n, 0 ≤ tselishchevSeq ε n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [tselishchevSeq_def]
    have hsum : 0 ≤ ∑ j ∈ Finset.range n, tselishchevSeq ε j :=
      Finset.sum_nonneg fun j hj ↦ ih j (Finset.mem_range.mp hj)
    exact div_nonneg (hε n) (by linarith)

/-- Square-root coefficients `β_n = √(c_n)` associated to Tselishchev's recursive sequence
`c_n = tselishchevSeq ε n`. -/
noncomputable def tselishchevBeta (ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (tselishchevSeq ε n)

/-- Definitional unfolding of `tselishchevBeta`. -/
theorem tselishchevBeta_def (ε : ℕ → ℝ) (n : ℕ) :
    tselishchevBeta ε n = Real.sqrt (tselishchevSeq ε n) := by rfl

/-- The coefficients `tselishchevBeta ε n` are always nonnegative. -/
theorem tselishchevBeta_nonneg (ε : ℕ → ℝ) (n : ℕ) : 0 ≤ tselishchevBeta ε n :=
  Real.sqrt_nonneg _

/-- If `ε` is strictly positive everywhere, then `tselishchevBeta ε` is strictly positive
everywhere. -/
theorem tselishchevBeta_pos {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n : ℕ) :
    0 < tselishchevBeta ε n :=
  Real.sqrt_pos.mpr (tselishchevSeq_pos hε n)

/-- For nonnegative `ε`, squaring `tselishchevBeta ε n` recovers `tselishchevSeq ε n`. -/
@[simp, grind =]
theorem sq_tselishchevBeta {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (n : ℕ) :
    (tselishchevBeta ε n) ^ 2 = tselishchevSeq ε n :=
  Real.sq_sqrt (tselishchevSeq_nonneg_of_nonneg hε n)

/-- If `ε` is strictly positive and antitone, then `tselishchevBeta ε` is antitone. -/
theorem antitone_tselishchevBeta {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hanti : Antitone ε) :
    Antitone (tselishchevBeta ε) := fun _ _ hmn ↦
  Real.sqrt_le_sqrt (antitone_tselishchevSeq hε hanti hmn)

/-- For any strictly positive, antitone, non-summable sequence `ε`, the even-index squared series
`∑ l, (tselishchevBeta ε (2 * l))^2` diverges. -/
theorem not_summable_sq_tselishchevBeta_even {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hanti : Antitone ε) (hns : ¬ Summable ε) :
    ¬ Summable (fun l ↦ (tselishchevBeta ε (2 * l)) ^ 2) := by
  have hsq : (fun l ↦ (tselishchevBeta ε (2 * l)) ^ 2) = fun l ↦ tselishchevSeq ε (2 * l) :=
    funext fun l ↦ sq_tselishchevBeta (fun n ↦ (hε n).le) (2 * l)
  rw [hsq]
  exact not_summable_tselishchevSeq_even hε hanti hns

/-- For any strictly positive, antitone, non-summable sequence `ε`, the odd-index squared series
`∑ k, (tselishchevBeta ε (2 * k + 1))^2` diverges. -/
theorem not_summable_sq_tselishchevBeta_odd {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hanti : Antitone ε) (hns : ¬ Summable ε) :
    ¬ Summable (fun k ↦ (tselishchevBeta ε (2 * k + 1)) ^ 2) := by
  have hsq :
      (fun k ↦ (tselishchevBeta ε (2 * k + 1)) ^ 2) = fun k ↦ tselishchevSeq ε (2 * k + 1) :=
    funext fun k ↦ sq_tselishchevBeta (fun n ↦ (hε n).le) (2 * k + 1)
  rw [hsq]
  exact not_summable_tselishchevSeq_odd hε hanti hns

/-- Strictly lower-triangular coupling coefficients `α_{m, n} = -β_m β_n` for `n < m` and `0` for
`m ≤ n`. -/
noncomputable def tselishchevAlpha (ε : ℕ → ℝ) (m n : ℕ) : ℝ :=
  if n < m then -tselishchevBeta ε m * tselishchevBeta ε n else 0

/-- Definitional unfolding of `tselishchevAlpha`. -/
theorem tselishchevAlpha_def (ε : ℕ → ℝ) (m n : ℕ) :
    tselishchevAlpha ε m n = if n < m then -tselishchevBeta ε m * tselishchevBeta ε n else 0 := by
  rfl

/-- Evaluation of `tselishchevAlpha ε m n` below the diagonal (`n < m`). -/
@[simp, grind =]
theorem tselishchevAlpha_of_lt (ε : ℕ → ℝ) {m n : ℕ} (h : n < m) :
    tselishchevAlpha ε m n = -tselishchevBeta ε m * tselishchevBeta ε n :=
  ite_eq_left h

/-- Vanishing of `tselishchevAlpha ε m n` on and above the diagonal (`m ≤ n`). -/
@[simp, grind =]
theorem tselishchevAlpha_of_le (ε : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    tselishchevAlpha ε m n = 0 :=
  ite_eq_right (not_lt.mpr h)

/-- Off-diagonal cancellation identity `β_m β_n + α_{m, n} + α_{n, m} = 0` for `m ≠ n`. -/
theorem tselishchevBeta_mul_add_tselishchevAlpha_add_comm (ε : ℕ → ℝ) {m n : ℕ} (hmn : m ≠ n) :
    tselishchevBeta ε m * tselishchevBeta ε n +
      tselishchevAlpha ε m n + tselishchevAlpha ε n m = 0 := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [tselishchevAlpha_of_le ε hlt.le, tselishchevAlpha_of_lt ε hlt]; ring
  · exact absurd rfl hmn
  · rw [tselishchevAlpha_of_lt ε hgt, tselishchevAlpha_of_le ε hgt.le]; ring

end Coefficients

/-! ### Explicit primal and dual vector systems in `ℓ²(ℕ, 𝕜)` -/

section ExplicitSystem

/-- Tselishchev's primal vector sequence `(x_n)_{n ∈ ℕ}` in `ℓ²(ℕ, 𝕜)`, where coordinate `0` plays
the role of the auxiliary basis vector `𝔢`, coordinate `2l + 1` represents `e_{2l+1}`, and
coordinate `2k + 2` represents `e_{2k+2}`. Even 0-based indices `2l` correspond to odd 1-based
indices, and odd 0-based indices `2k + 1` correspond to even 1-based indices. -/
noncomputable def tselishchevPrimal (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 :=
  if n % 2 = 0 then
    lp.single 2 (2 * (n / 2) + 1) (1 : 𝕜)
  else
    let k := n / 2
    ((tselishchevBeta ε (2 * k + 1) : ℝ) : 𝕜) • lp.single 2 0 (1 : 𝕜) +
      lp.single 2 (2 * k + 2) (1 : 𝕜) -
      ∑ l ∈ Finset.range (k + 1),
        ((tselishchevBeta ε (2 * k + 1) * tselishchevBeta ε (2 * l) : ℝ) : 𝕜) •
          lp.single 2 (2 * l + 1) (1 : 𝕜)

/-- Definitional unfolding of `tselishchevPrimal`. -/
theorem tselishchevPrimal_def (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    tselishchevPrimal 𝕜 ε n =
      if n % 2 = 0 then
        lp.single 2 (2 * (n / 2) + 1) (1 : 𝕜)
      else
        let k := n / 2
        ((tselishchevBeta ε (2 * k + 1) : ℝ) : 𝕜) • lp.single 2 0 (1 : 𝕜) +
          lp.single 2 (2 * k + 2) (1 : 𝕜) -
          ∑ l ∈ Finset.range (k + 1),
            ((tselishchevBeta ε (2 * k + 1) * tselishchevBeta ε (2 * l) : ℝ) : 𝕜) •
              lp.single 2 (2 * l + 1) (1 : 𝕜) := by rfl

/-- Tselishchev's Riesz-representative dual vector sequence `(y_n)_{n ∈ ℕ}` in `ℓ²(ℕ, 𝕜)`. -/
noncomputable def tselishchevDualVec (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 :=
  if n % 2 = 0 then
    let l := n / 2
    ((tselishchevBeta ε (2 * l) : ℝ) : 𝕜) • lp.single 2 0 (1 : 𝕜) +
      lp.single 2 (2 * l + 1) (1 : 𝕜) -
      ∑ k ∈ Finset.range l,
        ((tselishchevBeta ε (2 * l) * tselishchevBeta ε (2 * k + 1) : ℝ) : 𝕜) •
          lp.single 2 (2 * k + 2) (1 : 𝕜)
  else
    lp.single 2 (2 * (n / 2) + 2) (1 : 𝕜)

/-- Definitional unfolding of `tselishchevDualVec`. -/
theorem tselishchevDualVec_def (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    tselishchevDualVec 𝕜 ε n =
      if n % 2 = 0 then
        let l := n / 2
        ((tselishchevBeta ε (2 * l) : ℝ) : 𝕜) • lp.single 2 0 (1 : 𝕜) +
          lp.single 2 (2 * l + 1) (1 : 𝕜) -
          ∑ k ∈ Finset.range l,
            ((tselishchevBeta ε (2 * l) * tselishchevBeta ε (2 * k + 1) : ℝ) : 𝕜) •
              lp.single 2 (2 * k + 2) (1 : 𝕜)
      else
        lp.single 2 (2 * (n / 2) + 2) (1 : 𝕜) := by rfl

/-- Continuous linear functionals `f_n = ⟨y_n, ·⟩` on `ℓ²(ℕ, 𝕜)` associated to
`tselishchevDualVec`. -/
noncomputable def tselishchevDual (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  innerSL 𝕜 (tselishchevDualVec 𝕜 ε n)

/-- Definitional unfolding of `tselishchevDual`. -/
theorem tselishchevDual_def (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    tselishchevDual 𝕜 ε n = innerSL 𝕜 (tselishchevDualVec 𝕜 ε n) := by rfl

/-- Pointwise evaluation of `tselishchevDual` as an inner product against `tselishchevDualVec`. -/
@[simp, grind =]
theorem tselishchevDual_apply (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ)
    (v : lp (fun _ : ℕ ↦ 𝕜) 2) :
    tselishchevDual 𝕜 ε n v = inner 𝕜 (tselishchevDualVec 𝕜 ε n) v := by rfl

/-- Operator norm of `tselishchevDual 𝕜 ε n` equals the `ℓ²` norm of `tselishchevDualVec 𝕜 ε n`. -/
@[simp]
theorem norm_tselishchevDual (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    ‖tselishchevDual 𝕜 ε n‖ = ‖tselishchevDualVec 𝕜 ε n‖ := by
  rw [tselishchevDual_def]
  exact innerSL_apply_norm 𝕜 (tselishchevDualVec 𝕜 ε n)

/-- Even-index formula for `tselishchevPrimal` (`2 * l`, corresponding to 1-based odd indices). -/
@[simp, grind =]
theorem tselishchevPrimal_even (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (l : ℕ) :
    tselishchevPrimal 𝕜 ε (2 * l) = lp.single 2 (2 * l + 1) (1 : 𝕜) := by
  rw [tselishchevPrimal_def, ite_eq_left (by omega), show (2 * l) / 2 = l by omega]

/-- Even-index formula for `tselishchevDualVec` (`2 * l`, corresponding to 1-based odd indices). -/
@[simp, grind =]
theorem tselishchevDualVec_even (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (l : ℕ) :
    tselishchevDualVec 𝕜 ε (2 * l) =
      ((tselishchevBeta ε (2 * l) : ℝ) : 𝕜) • lp.single 2 0 (1 : 𝕜) +
        lp.single 2 (2 * l + 1) (1 : 𝕜) -
        ∑ k ∈ Finset.range l,
          ((tselishchevBeta ε (2 * l) * tselishchevBeta ε (2 * k + 1) : ℝ) : 𝕜) •
            lp.single 2 (2 * k + 2) (1 : 𝕜) := by
  rw [tselishchevDualVec_def, ite_eq_left (by omega)]
  dsimp only
  rw [show (2 * l) / 2 = l by omega]

/-- Odd-index formula for `tselishchevDualVec` (`2 * k + 1`, corresponding to 1-based even
indices). -/
@[simp, grind =]
theorem tselishchevDualVec_odd (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (k : ℕ) :
    tselishchevDualVec 𝕜 ε (2 * k + 1) = lp.single 2 (2 * k + 2) (1 : 𝕜) := by
  rw [tselishchevDualVec_def, ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

/-- Odd-index formula for `tselishchevPrimal` (`2 * k + 1`, corresponding to 1-based even
indices). -/
@[simp, grind =]
theorem tselishchevPrimal_odd (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (k : ℕ) :
    tselishchevPrimal 𝕜 ε (2 * k + 1) =
      ((tselishchevBeta ε (2 * k + 1) : ℝ) : 𝕜) • lp.single 2 0 (1 : 𝕜) +
        lp.single 2 (2 * k + 2) (1 : 𝕜) -
        ∑ l ∈ Finset.range (k + 1),
          ((tselishchevBeta ε (2 * k + 1) * tselishchevBeta ε (2 * l) : ℝ) : 𝕜) •
            lp.single 2 (2 * l + 1) (1 : 𝕜) := by
  rw [tselishchevPrimal_def, ite_eq_right (by omega)]
  dsimp only
  rw [show (2 * k + 1) / 2 = k by omega]

private lemma parity_cases (n : ℕ) : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 :=
  ⟨n / 2, by omega⟩

private lemma combo_apply {𝕜 : Type*} [RCLike 𝕜] (a : 𝕜) (i₀ N : ℕ) (b : ℕ → 𝕜) (idx : ℕ → ℕ)
    (m : ℕ) :
    ((a • lp.single 2 0 (1 : 𝕜) + lp.single 2 i₀ (1 : 𝕜) -
      ∑ j ∈ Finset.range N, b j • lp.single 2 (idx j) (1 : 𝕜) :
        lp (fun _ : ℕ ↦ 𝕜) 2)) m =
      a * Pi.single (M := fun _ : ℕ ↦ 𝕜) 0 (1 : 𝕜) m +
        Pi.single (M := fun _ : ℕ ↦ 𝕜) i₀ (1 : 𝕜) m -
        ∑ j ∈ Finset.range N, b j * Pi.single (M := fun _ : ℕ ↦ 𝕜) (idx j) (1 : 𝕜) m := by
  simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sum, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, lp.single_apply, smul_eq_mul]

/-- Evaluation of `tselishchevPrimal 𝕜 ε n` at the auxiliary coordinate `0` (`𝔢`). -/
theorem tselishchevPrimal_apply_zero (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    tselishchevPrimal 𝕜 ε n 0 =
      if n % 2 = 0 then 0 else ((tselishchevBeta ε n : ℝ) : 𝕜) := by
  obtain ⟨k, rfl | rfl⟩ := parity_cases n
  · rw [tselishchevPrimal_even, ite_eq_left (by omega), lp.single_apply,
      Pi.single_eq_of_ne (by omega : (0 : ℕ) ≠ 2 * k + 1)]
  · rw [tselishchevPrimal_odd, ite_eq_right (by omega), combo_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by omega : (0 : ℕ) ≠ 2 * k + 2),
      Finset.sum_eq_zero (fun l _ ↦ by
        rw [Pi.single_eq_of_ne (by omega : (0 : ℕ) ≠ 2 * l + 1), mul_zero])]
    ring

/-- Evaluation of `tselishchevPrimal 𝕜 ε n` at odd coordinates `2 * l + 1` (`e_{2l+1}`). -/
theorem tselishchevPrimal_apply_odd_coord (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n l : ℕ) :
    tselishchevPrimal 𝕜 ε n (2 * l + 1) =
      if n = 2 * l then 1
      else if n % 2 = 1 ∧ 2 * l < n then
        -((tselishchevBeta ε n * tselishchevBeta ε (2 * l) : ℝ) : 𝕜)
      else 0 := by
  obtain ⟨k, rfl | rfl⟩ := parity_cases n
  · rw [tselishchevPrimal_even, lp.single_apply]
    by_cases hkl : k = l
    · subst hkl; simp [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [tselishchevPrimal_odd, ite_eq_right (by omega), combo_apply,
      Pi.single_eq_of_ne (by omega : 2 * l + 1 ≠ 0),
      Pi.single_eq_of_ne (by omega : 2 * l + 1 ≠ 2 * k + 2), mul_zero, zero_add, zero_sub]
    by_cases hlk : l ≤ k
    · rw [ite_eq_left (by omega), Finset.sum_eq_single l]
      · rw [Pi.single_eq_same, mul_one]
      · intro j _ _; rw [Pi.single_eq_of_ne (by omega : 2 * l + 1 ≠ 2 * j + 1), mul_zero]
      · intro hl_not; exact absurd (Finset.mem_range.mpr (by omega)) hl_not
    · rw [ite_eq_right (by omega), Finset.sum_eq_zero, neg_zero]
      intro j hj
      have : j < k + 1 := Finset.mem_range.mp hj
      rw [Pi.single_eq_of_ne (by omega : 2 * l + 1 ≠ 2 * j + 1), mul_zero]

/-- Evaluation of `tselishchevPrimal 𝕜 ε n` at positive even coordinates `2 * k + 2` (`e_{2k+2}`).
-/
@[simp, grind =]
theorem tselishchevPrimal_apply_even_coord (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n k : ℕ) :
    tselishchevPrimal 𝕜 ε n (2 * k + 2) = if n = 2 * k + 1 then 1 else 0 := by
  obtain ⟨j, rfl | rfl⟩ := parity_cases n
  · rw [tselishchevPrimal_even, ite_eq_right (by omega), lp.single_apply,
      Pi.single_eq_of_ne (by omega : 2 * k + 2 ≠ 2 * j + 1)]
  · rw [tselishchevPrimal_odd, combo_apply, Pi.single_eq_of_ne (by omega : 2 * k + 2 ≠ 0),
      mul_zero, zero_add, Finset.sum_eq_zero (fun l _ ↦ by
        rw [Pi.single_eq_of_ne (by omega : 2 * k + 2 ≠ 2 * l + 1), mul_zero]), sub_zero]
    by_cases hjk : j = k
    · subst hjk; simp [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (by omega), ite_eq_right (by omega)]

/-- Support bound for `tselishchevPrimal`: `tselishchevPrimal 𝕜 ε n` vanishes at every coordinate
strictly greater than `n + 1`. -/
theorem tselishchevPrimal_apply_of_gt (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) {n m : ℕ}
    (hm : n + 1 < m) : tselishchevPrimal 𝕜 ε n m = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · omega
  · obtain ⟨k, hpar | hpar⟩ := parity_cases (m - 1)
    · rw [show m = 2 * k + 1 by omega, tselishchevPrimal_apply_odd_coord,
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [show m = 2 * k + 2 by omega, tselishchevPrimal_apply_even_coord,
        ite_eq_right (by omega)]

/-- Finite-block support vanishing for `tselishchevPrimal`: if `n < 2 * M` and `2 * M < m`, then
`tselishchevPrimal 𝕜 ε n m = 0`. -/
theorem tselishchevPrimal_apply_of_lt_two_mul_of_gt (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ)
    {M n m : ℕ} (hn : n < 2 * M) (hm : 2 * M < m) :
    tselishchevPrimal 𝕜 ε n m = 0 :=
  tselishchevPrimal_apply_of_gt 𝕜 ε (by omega)

/-- Evaluation of `tselishchevDualVec 𝕜 ε n` at the auxiliary coordinate `0` (`𝔢`). -/
theorem tselishchevDualVec_apply_zero (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    tselishchevDualVec 𝕜 ε n 0 =
      if n % 2 = 0 then ((tselishchevBeta ε n : ℝ) : 𝕜) else 0 := by
  obtain ⟨l, rfl | rfl⟩ := parity_cases n
  · rw [tselishchevDualVec_even, ite_eq_left (by omega), combo_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by omega : (0 : ℕ) ≠ 2 * l + 1),
      Finset.sum_eq_zero (fun k _ ↦ by
        rw [Pi.single_eq_of_ne (by omega : (0 : ℕ) ≠ 2 * k + 2), mul_zero])]
    ring
  · rw [tselishchevDualVec_odd, ite_eq_right (by omega), lp.single_apply,
      Pi.single_eq_of_ne (by omega : (0 : ℕ) ≠ 2 * l + 2)]

/-- Evaluation of `tselishchevDualVec 𝕜 ε n` at odd coordinates `2 * l + 1` (`e_{2l+1}`). -/
@[simp, grind =]
theorem tselishchevDualVec_apply_odd_coord (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n l : ℕ) :
    tselishchevDualVec 𝕜 ε n (2 * l + 1) = if n = 2 * l then 1 else 0 := by
  obtain ⟨j, rfl | rfl⟩ := parity_cases n
  · rw [tselishchevDualVec_even, combo_apply, Pi.single_eq_of_ne (by omega : 2 * l + 1 ≠ 0),
      mul_zero, zero_add, Finset.sum_eq_zero (fun k _ ↦ by
        rw [Pi.single_eq_of_ne (by omega : 2 * l + 1 ≠ 2 * k + 2), mul_zero]), sub_zero]
    by_cases hjl : j = l
    · subst hjl; simp [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (by omega), ite_eq_right (by omega)]
  · rw [tselishchevDualVec_odd, ite_eq_right (by omega), lp.single_apply,
      Pi.single_eq_of_ne (by omega : 2 * l + 1 ≠ 2 * j + 2)]

/-- Evaluation of `tselishchevDualVec 𝕜 ε n` at positive even coordinates `2 * k + 2` (`e_{2k+2}`).
-/
theorem tselishchevDualVec_apply_even_coord (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n k : ℕ) :
    tselishchevDualVec 𝕜 ε n (2 * k + 2) =
      if n = 2 * k + 1 then 1
      else if n % 2 = 0 ∧ 2 * k + 1 < n then
        -((tselishchevBeta ε n * tselishchevBeta ε (2 * k + 1) : ℝ) : 𝕜)
      else 0 := by
  obtain ⟨l, rfl | rfl⟩ := parity_cases n
  · rw [tselishchevDualVec_even, ite_eq_right (by omega), combo_apply,
      Pi.single_eq_of_ne (by omega : 2 * k + 2 ≠ 0),
      Pi.single_eq_of_ne (by omega : 2 * k + 2 ≠ 2 * l + 1), mul_zero, zero_add, zero_sub]
    by_cases hkl : k < l
    · rw [ite_eq_left (by omega), Finset.sum_eq_single k]
      · rw [Pi.single_eq_same, mul_one]
      · intro j _ _; rw [Pi.single_eq_of_ne (by omega : 2 * k + 2 ≠ 2 * j + 2), mul_zero]
      · intro hk_not; exact absurd (Finset.mem_range.mpr hkl) hk_not
    · rw [ite_eq_right (by omega), Finset.sum_eq_zero, neg_zero]
      intro j hj
      have : j < l := Finset.mem_range.mp hj
      rw [Pi.single_eq_of_ne (by omega : 2 * k + 2 ≠ 2 * j + 2), mul_zero]
  · rw [tselishchevDualVec_odd, lp.single_apply]
    by_cases hlk : l = k
    · subst hlk; simp [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Support bound for `tselishchevDualVec`: `tselishchevDualVec 𝕜 ε n` vanishes at every coordinate
strictly greater than `n + 1`. -/
theorem tselishchevDualVec_apply_of_gt (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) {n m : ℕ}
    (hm : n + 1 < m) : tselishchevDualVec 𝕜 ε n m = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · omega
  · obtain ⟨k, hpar | hpar⟩ := parity_cases (m - 1)
    · rw [show m = 2 * k + 1 by omega, tselishchevDualVec_apply_odd_coord,
        ite_eq_right (by omega)]
    · rw [show m = 2 * k + 2 by omega, tselishchevDualVec_apply_even_coord,
        ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### Section 2.2: Biorthogonality -/

private lemma inner_single_one_left {𝕜 : Type*} [RCLike 𝕜] (i : ℕ) (v : lp (fun _ : ℕ ↦ 𝕜) 2) :
    inner 𝕜 (lp.single 2 i (1 : 𝕜)) v = v i := by
  rw [lp.inner_single_left]; simp

private lemma inner_single_one_right {𝕜 : Type*} [RCLike 𝕜] (v : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    inner 𝕜 v (lp.single 2 i (1 : 𝕜)) = conj (v i) := by
  rw [lp.inner_single_right]; simp

/-- Kronecker-delta biorthogonality `⟨y_n, x_m⟩ = δ_{n, m}` of `(tselishchevDualVec,
tselishchevPrimal)` in `ℓ²(ℕ, 𝕜)`. -/
@[simp, grind =]
theorem inner_tselishchevDualVec_tselishchevPrimal (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ)
    (n m : ℕ) :
    inner 𝕜 (tselishchevDualVec 𝕜 ε n) (tselishchevPrimal 𝕜 ε m) =
      if n = m then 1 else 0 := by
  obtain ⟨l, rfl | rfl⟩ := parity_cases n <;> obtain ⟨k, rfl | rfl⟩ := parity_cases m
  · rw [tselishchevPrimal_even, inner_single_one_right, tselishchevDualVec_apply_odd_coord]
    split_ifs <;> simp
  · have hne : 2 * l ≠ 2 * k + 1 := by omega
    rw [ite_eq_right hne, tselishchevDualVec_even, inner_sub_left, inner_add_left,
      inner_smul_left, inner_single_one_left, inner_single_one_left, sum_inner]
    have h0 : tselishchevPrimal 𝕜 ε (2 * k + 1) 0 = ((tselishchevBeta ε (2 * k + 1) : ℝ) : 𝕜) := by
      rw [tselishchevPrimal_apply_zero, ite_eq_right (by omega)]
    have hodd : tselishchevPrimal 𝕜 ε (2 * k + 1) (2 * l + 1) =
        ((tselishchevAlpha ε (2 * k + 1) (2 * l) : ℝ) : 𝕜) := by
      rw [tselishchevPrimal_apply_odd_coord, ite_eq_right hne.symm, tselishchevAlpha_def]
      by_cases hlk : 2 * l < 2 * k + 1
      · rw [ite_eq_left ⟨by omega, hlk⟩, ite_eq_left hlk]; push_cast; ring
      · rw [ite_eq_right (fun hc ↦ hlk hc.2), ite_eq_right hlk, RCLike.ofReal_zero]
    have hsum :
        (∑ j ∈ Finset.range l,
          inner 𝕜 (((tselishchevBeta ε (2 * l) * tselishchevBeta ε (2 * j + 1) : ℝ) : 𝕜) •
            lp.single 2 (2 * j + 2) (1 : 𝕜)) (tselishchevPrimal 𝕜 ε (2 * k + 1))) =
        -((tselishchevAlpha ε (2 * l) (2 * k + 1) : ℝ) : 𝕜) := by
      rw [tselishchevAlpha_def]
      by_cases hkl : k < l
      · rw [ite_eq_left (by omega : 2 * k + 1 < 2 * l), Finset.sum_eq_single k]
        · rw [inner_smul_left, inner_single_one_left, tselishchevPrimal_apply_even_coord,
            ite_eq_left rfl, RCLike.conj_ofReal, mul_one]
          push_cast; ring
        · intro j _ hjk
          rw [inner_smul_left, inner_single_one_left, tselishchevPrimal_apply_even_coord,
            ite_eq_right (by omega), mul_zero]
        · intro hk_not; exact absurd (Finset.mem_range.mpr hkl) hk_not
      · rw [ite_eq_right (by omega), RCLike.ofReal_zero, neg_zero, Finset.sum_eq_zero]
        intro j hj
        have : j < l := Finset.mem_range.mp hj
        rw [inner_smul_left, inner_single_one_left, tselishchevPrimal_apply_even_coord,
          ite_eq_right (by omega), mul_zero]
    rw [h0, hodd, hsum, RCLike.conj_ofReal]
    have hcast : ((tselishchevBeta ε (2 * l) * tselishchevBeta ε (2 * k + 1) +
        tselishchevAlpha ε (2 * l) (2 * k + 1) +
        tselishchevAlpha ε (2 * k + 1) (2 * l) : ℝ) : 𝕜) = 0 := by
      rw [tselishchevBeta_mul_add_tselishchevAlpha_add_comm ε hne, RCLike.ofReal_zero]
    push_cast at hcast
    linear_combination hcast
  · have hne : 2 * l + 1 ≠ 2 * k := by omega
    rw [ite_eq_right hne, tselishchevDualVec_odd, inner_single_one_left,
      tselishchevPrimal_apply_even_coord, ite_eq_right hne.symm]
  · rw [tselishchevDualVec_odd, inner_single_one_left, tselishchevPrimal_apply_even_coord]
    by_cases hlk : l = k
    · subst hlk; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `(tselishchevPrimal 𝕜 ε, tselishchevDual 𝕜 ε)` is a continuous biorthogonal system in
`ℓ²(ℕ, 𝕜)`. -/
theorem isBiorthogonal_tselishchevPrimal (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) :
    NormedSpace.IsBiorthogonal (tselishchevPrimal 𝕜 ε) (tselishchevDual 𝕜 ε) := by
  rw [NormedSpace.isBiorthogonal_iff]
  refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩
  · rw [tselishchevDual_apply, inner_tselishchevDualVec_tselishchevPrimal, ite_eq_left rfl]
  · rw [tselishchevDual_apply, inner_tselishchevDualVec_tselishchevPrimal, ite_eq_right hnm]

/-! ### Section 2.4: Norm estimate -/

private lemma norm_sq_eq_sum_of_support_subset {𝕜 : Type*} [RCLike 𝕜]
    (v : lp (fun _ : ℕ ↦ 𝕜) 2) (s : Finset ℕ) (hs : ∀ i ∉ s, v i = 0) :
    ‖v‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have hv : v = ∑ i ∈ s, lp.single 2 i (v i) := by
    ext j
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Finset.sum_pi_single]
    split_ifs with hj
    · rfl
    · exact hs j hj
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm := lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) (p := 2) h2 (fun i ↦ v i) s
  rw [← hv] at hnorm
  norm_cast at hnorm

/-- Pointwise norm-product estimate `‖x_n‖ * ‖y_n‖ ≤ 1 + ε_n` for Tselishchev's system whenever
`ε` is nonnegative. -/
theorem norm_tselishchevPrimal_mul_norm_tselishchevDualVec_le (𝕜 : Type*) [RCLike 𝕜]
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (n : ℕ) :
    ‖tselishchevPrimal 𝕜 ε n‖ * ‖tselishchevDualVec 𝕜 ε n‖ ≤ 1 + ε n := by
  have hc_nonneg : ∀ j, 0 ≤ tselishchevSeq ε j := tselishchevSeq_nonneg_of_nonneg hε
  obtain ⟨k, rfl | rfl⟩ := parity_cases n
  · rw [tselishchevPrimal_even, lp.norm_single (by norm_num), norm_one, one_mul]
    let y := tselishchevDualVec 𝕜 ε (2 * k)
    let img := (Finset.range k).image (fun j ↦ 2 * j + 2)
    let s : Finset ℕ := insert 0 (insert (2 * k + 1) img)
    have hy_supp : ∀ m ∉ s, y m = 0 := fun m hm ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · exact absurd (Finset.mem_insert_self 0 _) hm
      · obtain ⟨j, hpar | hpar⟩ := parity_cases (m - 1)
        · have hm_eq : m = 2 * j + 1 := by omega
          have hjk : j ≠ k := fun hEq ↦ hm (Finset.mem_insert_of_mem (by subst hEq; simp [hm_eq]))
          rw [hm_eq, show y (2 * j + 1) = 0 by
            rw [tselishchevDualVec_apply_odd_coord, ite_eq_right (by omega)]]
        · have hm_eq : m = 2 * j + 2 := by omega
          have hjk : ¬ j < k := fun hlt ↦ hm (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (by rw [hm_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt))))
          rw [hm_eq, show y (2 * j + 2) = 0 by
            rw [tselishchevDualVec_apply_even_coord, ite_eq_right (by omega),
              ite_eq_right (by omega)]]
    have h0_not : (0 : ℕ) ∉ insert (2 * k + 1) img := by simp [img]
    have hk_not : 2 * k + 1 ∉ img := by simp [img]; omega
    have hinj_even : ∀ a ∈ Finset.range k, ∀ b ∈ Finset.range k,
        2 * a + 2 = 2 * b + 2 → a = b := fun _ _ _ _ h ↦ by omega
    have hy_sq : ‖y‖ ^ 2 =
        1 + tselishchevSeq ε (2 * k) *
          (1 + ∑ j ∈ Finset.range k, tselishchevSeq ε (2 * j + 1)) := by
      rw [norm_sq_eq_sum_of_support_subset y s hy_supp, Finset.sum_insert h0_not,
        Finset.sum_insert hk_not, Finset.sum_image hinj_even]
      have hy0 : ‖y 0‖ ^ 2 = tselishchevSeq ε (2 * k) := by
        rw [show y 0 = ((tselishchevBeta ε (2 * k) : ℝ) : 𝕜) by
          rw [tselishchevDualVec_apply_zero, ite_eq_left (by omega)]]
        rw [RCLike.norm_ofReal, sq_abs, sq_tselishchevBeta hε]
      have hy1 : ‖y (2 * k + 1)‖ ^ 2 = 1 := by
        rw [show y (2 * k + 1) = 1 by
          rw [tselishchevDualVec_apply_odd_coord, ite_eq_left rfl]]
        simp
      have hsum_img : ∑ j ∈ Finset.range k, ‖y (2 * j + 2)‖ ^ 2 =
          tselishchevSeq ε (2 * k) * ∑ j ∈ Finset.range k, tselishchevSeq ε (2 * j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hval : y (2 * j + 2) =
            -((tselishchevBeta ε (2 * k) * tselishchevBeta ε (2 * j + 1) : ℝ) : 𝕜) := by
          rw [tselishchevDualVec_apply_even_coord, ite_eq_right (by omega),
            ite_eq_left ⟨by omega, by omega⟩]
        rw [hval, norm_neg, RCLike.norm_ofReal, sq_abs, mul_pow, sq_tselishchevBeta hε,
          sq_tselishchevBeta hε]
      rw [hy0, hy1, hsum_img]
      ring
    have hsub_sum :
        ∑ j ∈ Finset.range k, tselishchevSeq ε (2 * j + 1) ≤
          ∑ m ∈ Finset.range (2 * k), tselishchevSeq ε m := by
      have hinj : ∀ a ∈ Finset.range k, ∀ b ∈ Finset.range k, 2 * a + 1 = 2 * b + 1 → a = b :=
        fun _ _ _ _ h ↦ by omega
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ hc_nonneg m)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      have : j < k := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    have hy_sq_le : ‖y‖ ^ 2 ≤ 1 + ε (2 * k) := by
      calc
        ‖y‖ ^ 2 = 1 + tselishchevSeq ε (2 * k) *
            (1 + ∑ j ∈ Finset.range k, tselishchevSeq ε (2 * j + 1)) := hy_sq
        _ ≤ 1 + tselishchevSeq ε (2 * k) *
            (1 + ∑ m ∈ Finset.range (2 * k), tselishchevSeq ε m) := by
          gcongr; exact hc_nonneg (2 * k)
        _ = 1 + ε (2 * k) := by rw [tselishchevSeq_mul_one_add_sum hε (2 * k)]
    nlinarith [norm_nonneg y, hε (2 * k)]
  · rw [tselishchevDualVec_odd, lp.norm_single (by norm_num), norm_one, mul_one]
    let x := tselishchevPrimal 𝕜 ε (2 * k + 1)
    let img := (Finset.range (k + 1)).image (fun l ↦ 2 * l + 1)
    let s : Finset ℕ := insert 0 (insert (2 * k + 2) img)
    have hx_supp : ∀ m ∉ s, x m = 0 := fun m hm ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · exact absurd (Finset.mem_insert_self 0 _) hm
      · obtain ⟨l, hpar | hpar⟩ := parity_cases (m - 1)
        · have hm_eq : m = 2 * l + 1 := by omega
          have hlk : ¬ l < k + 1 := fun hlt ↦ hm (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (by
              rw [hm_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt))))
          rw [hm_eq, show x (2 * l + 1) = 0 by
            rw [tselishchevPrimal_apply_odd_coord, ite_eq_right (by omega),
              ite_eq_right (by omega)]]
        · have hm_eq : m = 2 * l + 2 := by omega
          have hlk : l ≠ k := fun hEq ↦ hm (Finset.mem_insert_of_mem (by subst hEq; simp [hm_eq]))
          rw [hm_eq, show x (2 * l + 2) = 0 by
            rw [tselishchevPrimal_apply_even_coord, ite_eq_right (by omega)]]
    have h0_not : (0 : ℕ) ∉ insert (2 * k + 2) img := by simp [img]
    have hk_not : 2 * k + 2 ∉ img := by simp [img]; omega
    have hinj_odd : ∀ a ∈ Finset.range (k + 1), ∀ b ∈ Finset.range (k + 1),
        2 * a + 1 = 2 * b + 1 → a = b := fun _ _ _ _ h ↦ by omega
    have hx_sq : ‖x‖ ^ 2 =
        1 + tselishchevSeq ε (2 * k + 1) *
          (1 + ∑ l ∈ Finset.range (k + 1), tselishchevSeq ε (2 * l)) := by
      rw [norm_sq_eq_sum_of_support_subset x s hx_supp, Finset.sum_insert h0_not,
        Finset.sum_insert hk_not, Finset.sum_image hinj_odd]
      have hx0 : ‖x 0‖ ^ 2 = tselishchevSeq ε (2 * k + 1) := by
        rw [show x 0 = ((tselishchevBeta ε (2 * k + 1) : ℝ) : 𝕜) by
          rw [tselishchevPrimal_apply_zero, ite_eq_right (by omega)]]
        rw [RCLike.norm_ofReal, sq_abs, sq_tselishchevBeta hε]
      have hx1 : ‖x (2 * k + 2)‖ ^ 2 = 1 := by
        rw [show x (2 * k + 2) = 1 by
          rw [tselishchevPrimal_apply_even_coord, ite_eq_left rfl]]
        simp
      have hsum_img : ∑ l ∈ Finset.range (k + 1), ‖x (2 * l + 1)‖ ^ 2 =
          tselishchevSeq ε (2 * k + 1) * ∑ l ∈ Finset.range (k + 1), tselishchevSeq ε (2 * l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l < k + 1 := Finset.mem_range.mp hl
        have hval : x (2 * l + 1) =
            -((tselishchevBeta ε (2 * k + 1) * tselishchevBeta ε (2 * l) : ℝ) : 𝕜) := by
          rw [tselishchevPrimal_apply_odd_coord, ite_eq_right (by omega),
            ite_eq_left ⟨by omega, by omega⟩]
        rw [hval, norm_neg, RCLike.norm_ofReal, sq_abs, mul_pow, sq_tselishchevBeta hε,
          sq_tselishchevBeta hε]
      rw [hx0, hx1, hsum_img]
      ring
    have hsub_sum :
        ∑ l ∈ Finset.range (k + 1), tselishchevSeq ε (2 * l) ≤
          ∑ m ∈ Finset.range (2 * k + 1), tselishchevSeq ε m := by
      have hinj :
          ∀ a ∈ Finset.range (k + 1), ∀ b ∈ Finset.range (k + 1), 2 * a = 2 * b → a = b :=
        fun _ _ _ _ h ↦ by omega
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ hc_nonneg m)
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
      have : l < k + 1 := Finset.mem_range.mp hl
      exact Finset.mem_range.mpr (by omega)
    have hx_sq_le : ‖x‖ ^ 2 ≤ 1 + ε (2 * k + 1) := by
      calc
        ‖x‖ ^ 2 = 1 + tselishchevSeq ε (2 * k + 1) *
            (1 + ∑ l ∈ Finset.range (k + 1), tselishchevSeq ε (2 * l)) := hx_sq
        _ ≤ 1 + tselishchevSeq ε (2 * k + 1) *
            (1 + ∑ m ∈ Finset.range (2 * k + 1), tselishchevSeq ε m) := by
          gcongr; exact hc_nonneg (2 * k + 1)
        _ = 1 + ε (2 * k + 1) := by rw [tselishchevSeq_mul_one_add_sum hε (2 * k + 1)]
    nlinarith [norm_nonneg x, hε (2 * k + 1)]

/-- For any nonnegative sequence `ε`, `(tselishchevPrimal 𝕜 ε, tselishchevDual 𝕜 ε)` is a
`(1 + ε)`-bounded continuous biorthogonal system in `ℓ²(ℕ, 𝕜)`. -/
theorem isOneAddBoundedBiorthogonal_tselishchevPrimal (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) :
    IsOneAddBoundedBiorthogonal ε (tselishchevPrimal 𝕜 ε) (tselishchevDual 𝕜 ε) := by
  rw [isOneAddBoundedBiorthogonal_iff]
  refine ⟨isBiorthogonal_tselishchevPrimal 𝕜 ε, fun n ↦ ?_⟩
  rw [norm_tselishchevDual]
  exact norm_tselishchevPrimal_mul_norm_tselishchevDualVec_le 𝕜 hε n

/-! ### Section 2.1: Completeness and totality -/

private lemma summable_norm_sq_lp {𝕜 : Type*} [RCLike 𝕜] (h : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Summable (fun m : ℕ ↦ ‖h m‖ ^ 2) := by
  have hs := (lp.memℓp h).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  convert hs using 1
  ext m
  norm_cast

private lemma eq_zero_of_lp_coord_zero {𝕜 : Type*} [RCLike 𝕜] (h : lp (fun _ : ℕ ↦ 𝕜) 2)
    (h0 : h 0 = 0) (hodd : ∀ l, h (2 * l + 1) = 0) (heven : ∀ k, h (2 * k + 2) = 0) :
    h = 0 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm0
  · exact h0
  · obtain ⟨k, hpar | hpar⟩ := parity_cases (m - 1)
    · rw [show m = 2 * k + 1 by omega]; exact hodd k
    · rw [show m = 2 * k + 2 by omega]; exact heven k

/-- Any vector `h ∈ ℓ²(ℕ, 𝕜)` orthogonal to every `tselishchevPrimal 𝕜 ε n` vanishes whenever `ε`
is strictly positive, antitone, and non-summable. -/
theorem eq_zero_of_forall_inner_tselishchevPrimal_eq_zero {𝕜 : Type*} [RCLike 𝕜] {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_anti : Antitone ε) (hε_div : ¬ Summable ε)
    {h : lp (fun _ : ℕ ↦ 𝕜) 2}
    (horth : ∀ n, inner 𝕜 (tselishchevPrimal 𝕜 ε n) h = 0) : h = 0 := by
  have hodd : ∀ l, h (2 * l + 1) = 0 := fun l ↦ by
    have hl := horth (2 * l)
    rwa [tselishchevPrimal_even, inner_single_one_left] at hl
  have heven_rel : ∀ k, h (2 * k + 2) = -(((tselishchevBeta ε (2 * k + 1) : ℝ) : 𝕜) * h 0) :=
    fun k ↦ by
      have hk := horth (2 * k + 1)
      rw [tselishchevPrimal_odd, inner_sub_left, inner_add_left, inner_smul_left,
        inner_single_one_left, inner_single_one_left, RCLike.conj_ofReal, sum_inner,
        Finset.sum_eq_zero (fun l _ ↦ by
          rw [inner_smul_left, inner_single_one_left, hodd l, mul_zero]),
        sub_zero] at hk
      exact eq_neg_of_add_eq_zero_right hk
  have h0 : h 0 = 0 := by
    by_contra hh0
    have hnorm_pos : 0 < ‖h 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh0)
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 2) :=
      fun a b (hEq : 2 * a + 2 = 2 * b + 2) ↦ by omega
    have hs_sub : Summable (fun k : ℕ ↦ ‖h (2 * k + 2)‖ ^ 2) :=
      (summable_norm_sq_lp h).comp_injective hinj
    have hs_eq : (fun k : ℕ ↦ ‖h (2 * k + 2)‖ ^ 2) =
        fun k : ℕ ↦ (tselishchevBeta ε (2 * k + 1)) ^ 2 * ‖h 0‖ ^ 2 := by
      ext k
      rw [heven_rel k, norm_neg, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (tselishchevBeta_nonneg ε _), mul_pow]
    rw [hs_eq] at hs_sub
    have hs_beta : Summable (fun k : ℕ ↦ (tselishchevBeta ε (2 * k + 1)) ^ 2) := by
      convert hs_sub.mul_right (‖h 0‖ ^ 2)⁻¹ using 1
      ext k
      exact (mul_inv_cancel_right₀ hnorm_pos.ne' _).symm
    exact not_summable_sq_tselishchevBeta_odd hε_pos hε_anti hε_div hs_beta
  exact eq_zero_of_lp_coord_zero h h0 hodd fun k ↦ by rw [heven_rel k, h0, mul_zero, neg_zero]

/-- For strictly positive, antitone, non-summable `ε`, `tselishchevPrimal 𝕜 ε` has dense linear
span in `ℓ²(ℕ, 𝕜)`. -/
theorem isFundamental_tselishchevPrimal (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_anti : Antitone ε) (hε_div : ¬ Summable ε) :
    NormedSpace.IsFundamental 𝕜 (tselishchevPrimal 𝕜 ε) := by
  rw [NormedSpace.isFundamental_iff, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro h hh
  rw [Submodule.mem_bot]
  exact eq_zero_of_forall_inner_tselishchevPrimal_eq_zero hε_pos hε_anti hε_div fun n ↦
    (Submodule.mem_orthogonal _ h).mp hh _ (Submodule.subset_span ⟨n, rfl⟩)

/-- For strictly positive, antitone, non-summable `ε`, `tselishchevDual 𝕜 ε` is total on
`ℓ²(ℕ, 𝕜)`. -/
theorem isTotalDual_tselishchevDual (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_anti : Antitone ε) (hε_div : ¬ Summable ε) :
    NormedSpace.IsTotalDual (tselishchevDual 𝕜 ε) := by
  rw [NormedSpace.isTotalDual_iff]
  intro h horth
  have heven : ∀ k, h (2 * k + 2) = 0 := fun k ↦ by
    have hk := horth (2 * k + 1)
    rwa [tselishchevDual_apply, tselishchevDualVec_odd, inner_single_one_left] at hk
  have hodd_rel : ∀ l, h (2 * l + 1) = -(((tselishchevBeta ε (2 * l) : ℝ) : 𝕜) * h 0) := fun l ↦ by
    have hl := horth (2 * l)
    rw [tselishchevDual_apply, tselishchevDualVec_even, inner_sub_left, inner_add_left,
      inner_smul_left, inner_single_one_left, inner_single_one_left, RCLike.conj_ofReal,
      sum_inner, Finset.sum_eq_zero (fun k _ ↦ by
        rw [inner_smul_left, inner_single_one_left, heven k, mul_zero]),
      sub_zero] at hl
    exact eq_neg_of_add_eq_zero_right hl
  have h0 : h 0 = 0 := by
    by_contra hh0
    have hnorm_pos : 0 < ‖h 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh0)
    have hinj : Function.Injective (fun l : ℕ ↦ 2 * l + 1) :=
      fun a b (hEq : 2 * a + 1 = 2 * b + 1) ↦ by omega
    have hs_sub : Summable (fun l : ℕ ↦ ‖h (2 * l + 1)‖ ^ 2) :=
      (summable_norm_sq_lp h).comp_injective hinj
    have hs_eq : (fun l : ℕ ↦ ‖h (2 * l + 1)‖ ^ 2) =
        fun l : ℕ ↦ (tselishchevBeta ε (2 * l)) ^ 2 * ‖h 0‖ ^ 2 := by
      ext l
      rw [hodd_rel l, norm_neg, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (tselishchevBeta_nonneg ε _), mul_pow]
    rw [hs_eq] at hs_sub
    have hs_beta : Summable (fun l : ℕ ↦ (tselishchevBeta ε (2 * l)) ^ 2) := by
      convert hs_sub.mul_right (‖h 0‖ ^ 2)⁻¹ using 1
      ext l
      exact (mul_inv_cancel_right₀ hnorm_pos.ne' _).symm
    exact not_summable_sq_tselishchevBeta_even hε_pos hε_anti hε_div hs_beta
  exact eq_zero_of_lp_coord_zero h h0 (fun l ↦ by rw [hodd_rel l, h0, mul_zero, neg_zero]) heven

/-- For strictly positive, antitone, non-summable `ε`, `tselishchevDualVec 𝕜 ε` also has dense
linear span in `ℓ²(ℕ, 𝕜)`. -/
theorem isFundamental_tselishchevDualVec (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_anti : Antitone ε) (hε_div : ¬ Summable ε) :
    NormedSpace.IsFundamental 𝕜 (tselishchevDualVec 𝕜 ε) := by
  rw [NormedSpace.isFundamental_iff, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro h hh
  rw [Submodule.mem_bot]
  exact NormedSpace.isTotalDual_iff.mp (isTotalDual_tselishchevDual 𝕜 hε_pos hε_anti hε_div) h
    fun n ↦ (Submodule.mem_orthogonal _ h).mp hh _ (Submodule.subset_span ⟨n, rfl⟩)

/-- For strictly positive, antitone, non-summable `ε`, `(tselishchevPrimal 𝕜 ε,
tselishchevDual 𝕜 ε)` is a `(1 + ε)`-bounded Markushevich basis of `ℓ²(ℕ, 𝕜)`. -/
theorem isOneAddBoundedMarkushevichBasis_tselishchevPrimal (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_anti : Antitone ε) (hε_div : ¬ Summable ε) :
    IsOneAddBoundedMarkushevichBasis ε (tselishchevPrimal 𝕜 ε) (tselishchevDual 𝕜 ε) := by
  rw [isOneAddBoundedMarkushevichBasis_iff, NormedSpace.isMarkushevichBasis_iff]
  have hbound := isOneAddBoundedBiorthogonal_tselishchevPrimal 𝕜 (fun n ↦ (hε_pos n).le)
  exact ⟨⟨hbound.isBiorthogonal, isFundamental_tselishchevPrimal 𝕜 hε_pos hε_anti hε_div,
    isTotalDual_tselishchevDual 𝕜 hε_pos hε_anti hε_div⟩, hbound.norm_mul_le⟩

/-! ### Section 2.3: Failure of the strong Markushevich basis property -/

private lemma inner_single_zero_fourierTerm_tselishchev (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ)
    (n : ℕ) :
    inner 𝕜 (lp.single 2 0 (1 : 𝕜))
      (tselishchevDual 𝕜 ε n (lp.single 2 0 (1 : 𝕜)) • tselishchevPrimal 𝕜 ε n) = 0 := by
  rw [inner_smul_right, inner_single_one_left]
  obtain ⟨k, rfl | rfl⟩ := parity_cases n
  · rw [tselishchevPrimal_apply_zero, ite_eq_left (by omega), mul_zero]
  · rw [tselishchevDual_apply, tselishchevDualVec_odd, inner_single_one_left, lp.single_apply,
      Pi.single_eq_of_ne (by omega : 2 * k + 2 ≠ 0), zero_mul]

/-- `(tselishchevPrimal 𝕜 ε, tselishchevDual 𝕜 ε)` is never a strong Markushevich basis of
`ℓ²(ℕ, 𝕜)`: for `v = 𝔢 = lp.single 2 0 1`, every term `f_n(v) • x_n` has coordinate `0` equal to
`0`, so `v` does not belong to the closed linear span of `{f_n(v) • x_n : n ∈ ℕ}`. -/
theorem not_isStrongMarkushevichBasis_tselishchevPrimal (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) :
    ¬ IsStrongMarkushevichBasis (tselishchevPrimal 𝕜 ε) (tselishchevDual 𝕜 ε) := by
  rw [isStrongMarkushevichBasis_iff]
  rintro ⟨_, hstrong⟩
  let v : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 (1 : 𝕜)
  let φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := innerSL 𝕜 v
  have hspan_le :
      Submodule.span 𝕜 (Set.range fun n ↦ tselishchevDual 𝕜 ε n v • tselishchevPrimal 𝕜 ε n) ≤
        LinearMap.ker (φ : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] 𝕜) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact inner_single_zero_fourierTerm_tselishchev 𝕜 ε n
  have hmem_ker : v ∈ LinearMap.ker (φ : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] 𝕜) :=
    Submodule.topologicalClosure_minimal _ hspan_le φ.isClosed_ker (hstrong v)
  have hv_zero : inner 𝕜 v v = 0 := hmem_ker
  have hv_one : inner 𝕜 v v = (1 : 𝕜) := by
    rw [inner_single_one_left, lp.single_apply, Pi.single_eq_same]
  exact one_ne_zero (hv_one.symm.trans hv_zero)

end ExplicitSystem

/-! ### Isometric coordinate extension and arbitrary nonnegative divergent `ε` -/

section ArbitraryDivergent

private noncomputable def embedInjLp (𝕜 : Type*) [RCLike 𝕜] {g : ℕ → ℕ}
    (hg : Function.Injective g) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 where
  toFun u := ⟨Function.extend g (fun m ↦ u m) 0, by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine memℓp_gen ?_
    have hzero : ∀ j ∉ Set.range g,
        ‖Function.extend g (fun m ↦ u m) 0 j‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      intro j hj
      rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne']
    rw [← hg.summable_iff hzero]
    have hcomp :
        ((fun j ↦ ‖Function.extend g (fun m ↦ u m) 0 j‖ ^ (2 : ℝ≥0∞).toReal) ∘ g) =
          fun m ↦ ‖u m‖ ^ (2 : ℝ≥0∞).toReal := by
      ext m; dsimp only [Function.comp_apply]; rw [hg.extend_apply]
    rw [hcomp]
    exact (lp.memℓp u).summable hp⟩
  map_add' u v := by
    ext j
    change Function.extend g (fun m ↦ (u + v) m) 0 j =
      Function.extend g (fun m ↦ u m) 0 j + Function.extend g (fun m ↦ v m) 0 j
    by_cases hj : j ∈ Set.range g
    · obtain ⟨m, rfl⟩ := hj
      rw [hg.extend_apply, hg.extend_apply, hg.extend_apply, lp.coeFn_add, Pi.add_apply]
    · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj,
        Function.extend_apply' _ _ _ hj, Pi.zero_apply, add_zero]
  map_smul' c u := by
    ext j
    change Function.extend g (fun m ↦ (c • u) m) 0 j =
      c • Function.extend g (fun m ↦ u m) 0 j
    by_cases hj : j ∈ Set.range g
    · obtain ⟨m, rfl⟩ := hj
      rw [hg.extend_apply, hg.extend_apply, lp.coeFn_smul, Pi.smul_apply]
    · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj, Pi.zero_apply,
        smul_zero]
  norm_map' u := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    suffices hpow :
        ‖(⟨Function.extend g (fun m ↦ u m) 0, _⟩ : lp (fun _ : ℕ ↦ 𝕜) 2)‖ ^ (2 : ℝ≥0∞).toReal =
          ‖u‖ ^ (2 : ℝ≥0∞).toReal from
      Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) hpow
    refine (lp.hasSum_norm hp _).unique ?_
    have hzero : ∀ j ∉ Set.range g,
        ‖Function.extend g (fun m ↦ u m) 0 j‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      intro j hj
      rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne']
    rw [← hg.hasSum_iff hzero]
    have hcomp :
        ((fun j ↦ ‖Function.extend g (fun m ↦ u m) 0 j‖ ^ (2 : ℝ≥0∞).toReal) ∘ g) =
          fun m ↦ ‖u m‖ ^ (2 : ℝ≥0∞).toReal := by
      ext m; dsimp only [Function.comp_apply]; rw [hg.extend_apply]
    rw [hcomp]
    exact lp.hasSum_norm hp u

private lemma embedInjLp_apply_mem {𝕜 : Type*} [RCLike 𝕜] {g : ℕ → ℕ}
    (hg : Function.Injective g) (u : lp (fun _ : ℕ ↦ 𝕜) 2) (m : ℕ) :
    embedInjLp 𝕜 hg u (g m) = u m :=
  hg.extend_apply (fun m ↦ u m) (0 : ℕ → 𝕜) m

private lemma embedInjLp_apply_notMem {𝕜 : Type*} [RCLike 𝕜] {g : ℕ → ℕ}
    (hg : Function.Injective g) (u : lp (fun _ : ℕ ↦ 𝕜) 2) {j : ℕ} (hj : j ∉ Set.range g) :
    embedInjLp 𝕜 hg u j = 0 :=
  Function.extend_apply' (fun m ↦ u m) (0 : ℕ → 𝕜) j hj

private noncomputable def restrictInjLp (𝕜 : Type*) [RCLike 𝕜] {g : ℕ → ℕ}
    (hg : Function.Injective g) (h : lp (fun _ : ℕ ↦ 𝕜) 2) :
    lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ⟨fun m ↦ h (g m), by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    exact memℓp_gen (((lp.memℓp h).summable hp).comp_injective hg)⟩

private lemma inner_embedInjLp_left {𝕜 : Type*} [RCLike 𝕜] {g : ℕ → ℕ}
    (hg : Function.Injective g) (u h : lp (fun _ : ℕ ↦ 𝕜) 2) :
    inner 𝕜 (embedInjLp 𝕜 hg u) h = inner 𝕜 u (restrictInjLp 𝕜 hg h) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  symm
  have hsupp :
      Function.support (fun j ↦ inner 𝕜 (embedInjLp 𝕜 hg u j) (h j)) ⊆ Set.range g := by
    intro j hj
    rw [Function.mem_support] at hj
    by_contra hnot
    exact hj (by rw [embedInjLp_apply_notMem hg u hnot, inner_zero_left])
  have htsum := hg.tsum_eq hsupp
  refine (tsum_congr fun m ↦ ?_).trans htsum
  rw [embedInjLp_apply_mem hg u m]
  rfl

/-- For every nonnegative sequence `ε : ℕ → ℝ` with `∑ ε_n = ∞`, there exists a `(1 + ε)`-bounded
Markushevich basis in `ℓ²(ℕ, 𝕜)` (`𝕜 = ℝ` or `ℂ`) that is not a strong Markushevich basis. -/
theorem exists_not_isStrongMarkushevichBasis_lp_two
    (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hε_div : ¬ Summable ε) :
    ∃ (x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2)
      (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsOneAddBoundedMarkushevichBasis ε x f ∧
      ¬ IsStrongMarkushevichBasis x f := by
  classical
  obtain ⟨g, η, hg, hη_pos, hη_anti, _, hη_div, hη_le⟩ :=
    exists_injective_pos_antitone_le_of_not_summable hε_nonneg hε_div
  let ιg := embedInjLp 𝕜 hg
  let x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦
    if hn : n ∈ Set.range g then
      ιg (tselishchevPrimal 𝕜 η hn.choose)
    else
      lp.single 2 n (1 : 𝕜)
  let y : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦
    if hn : n ∈ Set.range g then
      ιg (tselishchevDualVec 𝕜 η hn.choose)
    else
      lp.single 2 n (1 : 𝕜)
  let f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := fun n ↦ innerSL 𝕜 (y n)
  have hx_mem : ∀ m, x (g m) = ιg (tselishchevPrimal 𝕜 η m) := fun m ↦ by
    have hm : g m ∈ Set.range g := ⟨m, rfl⟩
    have hchoose : hm.choose = m := hg hm.choose_spec
    simp only [x, dite_eq_left hm, hchoose]
  have hy_mem : ∀ m, y (g m) = ιg (tselishchevDualVec 𝕜 η m) := fun m ↦ by
    have hm : g m ∈ Set.range g := ⟨m, rfl⟩
    have hchoose : hm.choose = m := hg hm.choose_spec
    simp only [y, dite_eq_left hm, hchoose]
  have hx_notMem : ∀ {n}, n ∉ Set.range g → x n = lp.single 2 n (1 : 𝕜) := fun hn ↦
    dite_eq_right hn
  have hy_notMem : ∀ {n}, n ∉ Set.range g → y n = lp.single 2 n (1 : 𝕜) := fun hn ↦
    dite_eq_right hn
  have hinner_yx : ∀ n₁ n₂, inner 𝕜 (y n₁) (x n₂) = if n₁ = n₂ then 1 else 0 := by
    intro n₁ n₂
    by_cases hn₁ : n₁ ∈ Set.range g <;> by_cases hn₂ : n₂ ∈ Set.range g
    · obtain ⟨m₁, rfl⟩ := hn₁
      obtain ⟨m₂, rfl⟩ := hn₂
      rw [hy_mem, hx_mem, ιg.inner_map_map, inner_tselishchevDualVec_tselishchevPrimal]
      simp [hg.eq_iff]
    · obtain ⟨m₁, rfl⟩ := hn₁
      have hne : g m₁ ≠ n₂ := fun hEq ↦ hn₂ (hEq ▸ ⟨m₁, rfl⟩)
      rw [hy_mem, hx_notMem hn₂, inner_single_one_right, embedInjLp_apply_notMem hg _ hn₂,
        map_zero, ite_eq_right hne]
    · obtain ⟨m₂, rfl⟩ := hn₂
      have hne : n₁ ≠ g m₂ := fun hEq ↦ hn₁ (hEq ▸ ⟨m₂, rfl⟩)
      rw [hy_notMem hn₁, hx_mem, inner_single_one_left, embedInjLp_apply_notMem hg _ hn₁,
        ite_eq_right hne]
    · rw [hy_notMem hn₁, hx_notMem hn₂, inner_single_one_left, lp.single_apply]
      by_cases hEq : n₁ = n₂
      · subst hEq; simp [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hEq, ite_eq_right hEq]
  have hbio : NormedSpace.IsBiorthogonal x f := by
    rw [NormedSpace.isBiorthogonal_iff]
    refine ⟨fun n ↦ ?_, fun n₁ n₂ hne ↦ ?_⟩
    · change inner 𝕜 (y n) (x n) = 1
      rw [hinner_yx, ite_eq_left rfl]
    · change inner 𝕜 (y n₁) (x n₂) = 0
      rw [hinner_yx, ite_eq_right hne]
  have hfund : NormedSpace.IsFundamental 𝕜 x := by
    rw [NormedSpace.isFundamental_iff, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro h hh
    rw [Submodule.mem_bot]
    have horth : ∀ n, inner 𝕜 (x n) h = 0 := fun n ↦
      (Submodule.mem_orthogonal _ h).mp hh _ (Submodule.subset_span ⟨n, rfl⟩)
    have hrest_zero : restrictInjLp 𝕜 hg h = 0 := by
      refine eq_zero_of_forall_inner_tselishchevPrimal_eq_zero hη_pos hη_anti hη_div fun m ↦ ?_
      rw [← inner_embedInjLp_left hg, ← hx_mem m]
      exact horth (g m)
    ext j
    by_cases hj : j ∈ Set.range g
    · obtain ⟨m, rfl⟩ := hj
      exact congrArg (fun w : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ w m) hrest_zero
    · have hj_orth := horth j
      rwa [hx_notMem hj, inner_single_one_left] at hj_orth
  have htot : NormedSpace.IsTotalDual f := by
    rw [NormedSpace.isTotalDual_iff]
    intro h horth
    have hrest_zero : restrictInjLp 𝕜 hg h = 0 := by
      refine NormedSpace.isTotalDual_iff.mp
        (isTotalDual_tselishchevDual 𝕜 hη_pos hη_anti hη_div) _ fun m ↦ ?_
      rw [tselishchevDual_apply, ← inner_embedInjLp_left hg, ← hy_mem m]
      exact horth (g m)
    ext j
    by_cases hj : j ∈ Set.range g
    · obtain ⟨m, rfl⟩ := hj
      exact congrArg (fun w : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ w m) hrest_zero
    · have hj_orth : inner 𝕜 (y j) h = 0 := horth j
      rwa [hy_notMem hj, inner_single_one_left] at hj_orth
  have hbound : ∀ n, ‖x n‖ * ‖f n‖ ≤ 1 + ε n := fun n ↦ by
    change ‖x n‖ * ‖innerSL 𝕜 (y n)‖ ≤ 1 + ε n
    rw [innerSL_apply_norm 𝕜 (y n)]
    by_cases hn : n ∈ Set.range g
    · obtain ⟨m, rfl⟩ := hn
      rw [hx_mem, hy_mem, ιg.norm_map, ιg.norm_map]
      have hη_bound := norm_tselishchevPrimal_mul_norm_tselishchevDualVec_le 𝕜
        (fun k ↦ (hη_pos k).le) m
      linarith [hη_le m]
    · rw [hx_notMem hn, hy_notMem hn, lp.norm_single (by norm_num), norm_one, mul_one]
      linarith [hε_nonneg n]
  have hnot_strong : ¬ IsStrongMarkushevichBasis x f := by
    rw [isStrongMarkushevichBasis_iff]
    rintro ⟨_, hstrong⟩
    let v₀ : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 (1 : 𝕜)
    let v : lp (fun _ : ℕ ↦ 𝕜) 2 := ιg v₀
    let φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := innerSL 𝕜 v
    have hspan_le :
        Submodule.span 𝕜 (Set.range fun n ↦ f n v • x n) ≤
          LinearMap.ker (φ : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] 𝕜) := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      change inner 𝕜 v (inner 𝕜 (y n) v • x n) = 0
      by_cases hn : n ∈ Set.range g
      · obtain ⟨m, rfl⟩ := hn
        rw [hy_mem, hx_mem, ιg.inner_map_map, ← ιg.map_smul, ιg.inner_map_map]
        exact inner_single_zero_fourierTerm_tselishchev 𝕜 η m
      · rw [hy_notMem hn, inner_single_one_left, embedInjLp_apply_notMem hg v₀ hn,
          zero_smul, inner_zero_right]
    have hmem_ker : v ∈ LinearMap.ker (φ : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] 𝕜) :=
      Submodule.topologicalClosure_minimal _ hspan_le φ.isClosed_ker (hstrong v)
    have hv_zero : inner 𝕜 v v = 0 := hmem_ker
    have hv_one : inner 𝕜 v v = (1 : 𝕜) := by
      rw [ιg.inner_map_map, inner_single_one_left, lp.single_apply, Pi.single_eq_same]
    exact one_ne_zero (hv_one.symm.trans hv_zero)
  refine ⟨x, f, ?_, hnot_strong⟩
  rw [isOneAddBoundedMarkushevichBasis_iff, NormedSpace.isMarkushevichBasis_iff]
  exact ⟨⟨hbio, hfund, htot⟩, hbound⟩

/-- For every nonnegative sequence `ε : ℕ → ℝ` with `∑ ε_n = ∞`, `ℓ²(ℕ, 𝕜)` admits a
`(1 + ε)`-bounded Markushevich basis that is not strong, not a Schauder basis after any
permutation, and not an unconditional Schauder basis. -/
theorem exists_not_isStrong_not_isPermutedSchauderBasis_lp_two
    (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hε_div : ¬ Summable ε) :
    ∃ (x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2)
      (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsOneAddBoundedMarkushevichBasis ε x f ∧
      ¬ IsStrongMarkushevichBasis x f ∧
      ¬ IsPermutedSchauderBasis 𝕜 x ∧
      ¬ ∃ b : UnconditionalSchauderBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2), ⇑b = x := by
  obtain ⟨x, f, hM, hnot⟩ := exists_not_isStrongMarkushevichBasis_lp_two 𝕜 hε_nonneg hε_div
  exact ⟨x, f, hM, hnot,
    not_isPermutedSchauderBasis_of_not_isStrongMarkushevichBasis hM.isMarkushevichBasis hnot,
    not_exists_unconditionalSchauderBasis_of_not_isStrongMarkushevichBasis
      hM.isMarkushevichBasis hnot⟩

/-- For every nonnegative null-convergent sequence `ε : ℕ → ℝ` (`ε_n → 0`) with `∑ ε_n = ∞`,
`ℓ²(ℕ, 𝕜)` admits an almost Auerbach `(1 + ε)`-bounded Markushevich basis that is not strong and
not a Schauder basis after any permutation. -/
theorem exists_almostAuerbach_not_isStrongMarkushevichBasis_lp_two
    (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0)) (hε_div : ¬ Summable ε) :
    ∃ (x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2)
      (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsOneAddBoundedMarkushevichBasis ε x f ∧
      IsAlmostAuerbachMarkushevichBasis x f ∧
      ¬ IsStrongMarkushevichBasis x f ∧
      ¬ IsPermutedSchauderBasis 𝕜 x := by
  obtain ⟨x, f, hM, hnot, hnot_perm, _⟩ :=
    exists_not_isStrong_not_isPermutedSchauderBasis_lp_two 𝕜 hε_nonneg hε_div
  refine ⟨x, f, hM, ?_, hnot, hnot_perm⟩
  rw [isAlmostAuerbachMarkushevichBasis_iff]
  exact ⟨ε, hε_nonneg, hε_tendsto, hM⟩

end ArbitraryDivergent

end Papers.arxiv_2406_16467
