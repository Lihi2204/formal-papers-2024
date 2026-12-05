module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahia Hadj Ali, Ania Adil, Fazia Bedouhene,
   "Modulating function-based fast convergent observer for the Coupled Tanks system",
   arXiv:2412.18471 (v1), https://arxiv.org/abs/2412.18471. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Modulating Function Transformation

This module formalizes the modulating-function coordinate transformation of Section 3.1 of
Bahia Hadj Ali, Ania Adil, and Fazia Bedouhene, *"Modulating function-based fast convergent
observer for the Coupled Tanks system"* (`arXiv:2412.18471v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_18471.modulatingAlpha`: the recursive triangular coefficients `α_{j, i}`
  and their closed-form binomial formula `(-1)^i * C(n - j + i, i)`.
* `Papers.arxiv_2412_18471.modulatingMatrix`: the lower-triangular transformation matrix
  `T_n(d)` built from a derivative jet `d : ℕ → ℝ`, its determinant `d 0 ^ n`, invertibility
  criterion `d 0 ≠ 0`, and block transition from `n` to `n + 1`.
* `Papers.arxiv_2412_18471.modulatingBAlpha` and `Papers.arxiv_2412_18471.modulatingG`:
  the transformed-system matrix `G_n(d)` and output-injection vector `B_α(d)`.
* `Papers.arxiv_2412_18471.lemma1_modulatingG_eq`: the exact conjugation identity
  `(T_n(d') + T_n(d) * A_n) * T_n(d)⁻¹ = G_n(d)` for `1 ≤ n` and `d 0 ≠ 0`.
* `Papers.arxiv_2412_18471.hasDerivAt_modulatingMatrix_mulVec` and
  `Papers.arxiv_2412_18471.modulatingG_mulVec_eq_add_smul`: the time-derivative transformation
  for `C^n` modulating functions on `[t₀, ∞)` and the output-injection decomposition
  `A_n *ᵥ ξ + y • B_α(d)`.

## Source correspondence

* Recursive sequence `(α_{j,i})` and transition from `T_n` to `T_{n+1}` (Section 3.1):
  `modulatingAlpha`, `modulatingAlpha_eq`, `modulatingAlpha_sub_one`, `modulatingAlpha_sub_two`,
  `modulatingAlpha_succ_shift`, `modulatingAlpha_succ_firstCol`, `modulatingMatrix_succ_tail`, and
  `modulatingMatrix_succ_col_zero`.
* Transformation matrix `T_n(μ(t))` and `H_n = T_n(μ) Ψ` (Section 3.1): `modulatingMatrix`,
  `det_modulatingMatrix`, `isUnit_modulatingMatrix_iff`, and `modulatingMatrix_mulVec_lastSingle`.
* Transformed system matrix `G_n(μ(t))` and vector `B_α(μ(t))` (Section 3.1 and Section 3.2):
  `modulatingMatrix_deriv_add_mul_superdiagonalShift`, `lemma1_modulatingG_eq`,
  `hasDerivAt_modulatingMatrix_mulVec`, and `modulatingG_mulVec_eq_add_smul`.

## Formalization Notes note

In Section 3.1 of `arXiv:2412.18471v1`, the first column of `G_n(μ(t))` is stated with entries
`α_{1,0} μ^{(1)} / μ, ..., α_{n,n-1} μ^{(n-1)} / μ, (-1)^n μ^{(n)} / μ` taken from `T_{n+1}`,
and in Section 4 (`n = 2`) the second row is written with `+ μ^{(2)}(t) y(t)` in the transformed
system and `- μ^{(2)}(t) y(t)` in the observer. The exact identity
`(T_n(d') + T_n(d) * A_n) * T_n(d)⁻¹ = G_n(d)` uses `- α_{r+2, r+1}^{(n+1)} = (-1)^r C(n, r + 1)`
in row `r` (`0 ≤ r < n`), which gives `+2 μ^{(1)}` and `-μ^{(2)}` for `n = 2`.
-/

public section

open Matrix

namespace Papers.arxiv_2412_18471

section ModulatingAlpha

/-- Recursive 1-indexed triangular coefficients `α_{j, i}` of order `n` used to form the
modulating transformation matrix. On the intended domain `1 ≤ j ≤ n` and `0 ≤ i < j`, they
satisfy `α_{j, 0} = 1`, `α_{n, i} = (-1)^i`, and `α_{j, i} = α_{j + 1, i} - α_{j, i - 1}`. -/
def modulatingAlpha (n j i : ℕ) : ℝ :=
  if i = 0 then 1
  else if j = 0 ∨ n ≤ j ∨ j ≤ i then (-1 : ℝ) ^ i
  else modulatingAlpha n (j + 1) i - modulatingAlpha n j (i - 1)
termination_by (n - j, i)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- For any `n` and `j`, the zeroth coefficient `α_{j, 0}` equals `1`. -/
theorem modulatingAlpha_zero_right (n j : ℕ) : modulatingAlpha n j 0 = 1 := by
  rw [modulatingAlpha]
  simp

/-- On the bottom row `j = n`, the coefficient `α_{n, i}` equals `(-1)^i`. -/
theorem modulatingAlpha_self (n i : ℕ) : modulatingAlpha n n i = (-1 : ℝ) ^ i := by
  cases i with
  | zero => simp [modulatingAlpha_zero_right]
  | succ i =>
      rw [modulatingAlpha]
      simp

/-- Interior recurrence `α_{j, i} = α_{j + 1, i} - α_{j, i - 1}` for `1 ≤ j < n` and
`1 ≤ i < j`. -/
theorem modulatingAlpha_rec {n j i : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < n) (hi₁ : 1 ≤ i)
    (hi₂ : i < j) :
    modulatingAlpha n j i = modulatingAlpha n (j + 1) i - modulatingAlpha n j (i - 1) := by
  rw [modulatingAlpha]
  split_ifs <;> first | rfl | omega

/-- Closed-form binomial identity for the recursive coefficients: for `1 ≤ j ≤ n` and `i < j`,
`α_{j, i} = (-1)^i * C(n - j + i, i)`. -/
theorem modulatingAlpha_eq (n j i : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ n) (hi : i < j) :
    modulatingAlpha n j i = (-1 : ℝ) ^ i * (Nat.choose (n - j + i) i : ℝ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj₂
  have hkn : n - j = k := by omega
  clear hk
  induction k generalizing j i with
  | zero =>
      have hjn : j = n := by omega
      subst hjn
      rw [modulatingAlpha_self, hkn, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
  | succ k ihk =>
      have hjn : j < n := by omega
      induction i with
      | zero =>
          simp [modulatingAlpha_zero_right]
      | succ i ihi =>
          have h1 : modulatingAlpha n j (i + 1) =
              modulatingAlpha n (j + 1) (i + 1) - modulatingAlpha n j i :=
            modulatingAlpha_rec hj₁ hjn (Nat.succ_pos i) hi
          have htop : modulatingAlpha n (j + 1) (i + 1) =
              (-1 : ℝ) ^ (i + 1) * (Nat.choose (n - (j + 1) + (i + 1)) (i + 1) : ℝ) :=
            ihk (j + 1) (i + 1) (by omega) (by omega) (by omega) (by omega)
          have hleft : modulatingAlpha n j i =
              (-1 : ℝ) ^ i * (Nat.choose (n - j + i) i : ℝ) :=
            ihi (by omega)
          have hidx : n - (j + 1) + (i + 1) = n - j + i := by omega
          rw [h1, htop, hleft, hidx, show n - j + (i + 1) = n - j + i + 1 by omega,
            Nat.choose_succ_succ (n - j + i) i]
          push_cast
          rw [pow_succ]
          ring

/-- On row `n - 1` (for `2 ≤ n` and `i < n - 1`), `α_{n - 1, i} = (-1)^i * (i + 1)`. -/
theorem modulatingAlpha_sub_one (n i : ℕ) (hn : 2 ≤ n) (hi : i < n - 1) :
    modulatingAlpha n (n - 1) i = (-1 : ℝ) ^ i * (i + 1) := by
  rw [modulatingAlpha_eq n (n - 1) i (by omega) (Nat.sub_le n 1) hi,
    show n - (n - 1) + i = i + 1 by omega, ← Nat.choose_symm (Nat.le_succ i),
    show i + 1 - i = 1 by omega, Nat.choose_one_right]
  push_cast
  ring

/-- On row `n - 2` (for `3 ≤ n` and `i < n - 2`),
`α_{n - 2, i} = (-1)^i * ((i + 1) * (i + 2) / 2)`. -/
theorem modulatingAlpha_sub_two (n i : ℕ) (hn : 3 ≤ n) (hi : i < n - 2) :
    modulatingAlpha n (n - 2) i = (-1 : ℝ) ^ i * ((i + 1) * (i + 2) / 2) := by
  rw [modulatingAlpha_eq n (n - 2) i (by omega) (Nat.sub_le n 2) hi,
    show n - (n - 2) + i = i + 2 by omega, ← Nat.choose_symm (by omega : i ≤ i + 2),
    show i + 2 - i = 2 by omega, Nat.choose_two_right, show i + 2 - 1 = i + 1 by omega]
  rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hq : (m + m + 2) * (m + m + 1) = 2 * ((m + 1) * (m + m + 1)) := by ring
    rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    push_cast
    ring
  · have hq : (2 * m + 1 + 2) * (2 * m + 1 + 1) = 2 * ((2 * m + 3) * (m + 1)) := by ring
    rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    push_cast
    ring

/-- Transition shift from order `n` to `n + 1`: for `2 ≤ j ≤ n + 1` and `i < j - 1`,
`α^{(n+1)}_{j, i} = α^{(n)}_{j-1, i}`. -/
theorem modulatingAlpha_succ_shift (n j i : ℕ) (hj₁ : 2 ≤ j) (hj₂ : j ≤ n + 1)
    (hi : i < j - 1) :
    modulatingAlpha (n + 1) j i = modulatingAlpha n (j - 1) i := by
  rw [modulatingAlpha_eq (n + 1) j i (by omega) hj₂ (by omega),
    modulatingAlpha_eq n (j - 1) i (by omega) (by omega) hi,
    show n + 1 - j + i = n - (j - 1) + i by omega]

/-- First column of the order-`(n + 1)` transformation: for `1 ≤ j ≤ n + 1`,
`α^{(n+1)}_{j, j - 1} = (-1)^{j - 1} * C(n, j - 1)`. -/
theorem modulatingAlpha_succ_firstCol (n j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ n + 1) :
    modulatingAlpha (n + 1) j (j - 1) = (-1 : ℝ) ^ (j - 1) * (Nat.choose n (j - 1) : ℝ) := by
  rw [modulatingAlpha_eq (n + 1) j (j - 1) hj₁ hj₂ (by omega),
    show n + 1 - j + (j - 1) = n by omega]

end ModulatingAlpha

section ModulatingMatrix

/-- The lower-triangular modulating transformation matrix `T_n(d)` built from a derivative jet
`d : ℕ → ℝ` (where `d k` represents `μ^{(k)}(t)`). -/
def modulatingMatrix (n : ℕ) (d : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c : Fin n ↦
    if (c : ℕ) ≤ (r : ℕ) then
      modulatingAlpha n ((r : ℕ) + 1) ((r : ℕ) - (c : ℕ)) * d ((r : ℕ) - (c : ℕ))
    else 0

/-- Definitional unfolding lemma for `modulatingMatrix`. -/
theorem modulatingMatrix_def (n : ℕ) (d : ℕ → ℝ) :
    modulatingMatrix n d = Matrix.of fun r c : Fin n ↦
      if (c : ℕ) ≤ (r : ℕ) then
        modulatingAlpha n ((r : ℕ) + 1) ((r : ℕ) - (c : ℕ)) * d ((r : ℕ) - (c : ℕ))
      else 0 := by
  rfl

/-- Entrywise evaluation of `modulatingMatrix`. -/
@[simp, grind =]
theorem modulatingMatrix_apply (n : ℕ) (d : ℕ → ℝ) (r c : Fin n) :
    modulatingMatrix n d r c =
      if (c : ℕ) ≤ (r : ℕ) then
        modulatingAlpha n ((r : ℕ) + 1) ((r : ℕ) - (c : ℕ)) * d ((r : ℕ) - (c : ℕ))
      else 0 := by
  rfl

/-- Entrywise closed-form binomial formula for `modulatingMatrix` on and below the diagonal. -/
theorem modulatingMatrix_apply_eq_choose (n : ℕ) (d : ℕ → ℝ) {r c : Fin n}
    (hcr : (c : ℕ) ≤ (r : ℕ)) :
    modulatingMatrix n d r c =
      (-1 : ℝ) ^ ((r : ℕ) - (c : ℕ)) *
        (Nat.choose (n - 1 - (c : ℕ)) ((r : ℕ) - (c : ℕ)) : ℝ) *
        d ((r : ℕ) - (c : ℕ)) := by
  have hr := r.isLt
  rw [modulatingMatrix_apply, ite_eq_left_iff.2 (fun h ↦ absurd hcr h),
    modulatingAlpha_eq n ((r : ℕ) + 1) ((r : ℕ) - (c : ℕ)) (by omega) (by omega) (by omega),
    show n - ((r : ℕ) + 1) + ((r : ℕ) - (c : ℕ)) = n - 1 - (c : ℕ) by omega]

/-- Entries of `modulatingMatrix` strictly above the diagonal vanish. -/
theorem modulatingMatrix_apply_of_lt {n : ℕ} (d : ℕ → ℝ) {r c : Fin n}
    (hrc : (r : ℕ) < (c : ℕ)) :
    modulatingMatrix n d r c = 0 := by
  rw [modulatingMatrix_apply, ite_eq_right_iff.2 (fun h ↦ absurd h (Nat.not_le_of_lt hrc))]

/-- Diagonal entries of `modulatingMatrix` equal `d 0`. -/
theorem modulatingMatrix_diag (n : ℕ) (d : ℕ → ℝ) (i : Fin n) :
    modulatingMatrix n d i i = d 0 := by
  rw [modulatingMatrix_apply, ite_eq_left_iff.2 (fun h ↦ absurd le_rfl h), Nat.sub_self,
    modulatingAlpha_zero_right, one_mul]

/-- The modulating transformation matrix `T_n(d)` is lower triangular. -/
theorem modulatingMatrix_lowerTriangular (n : ℕ) (d : ℕ → ℝ) :
    (modulatingMatrix n d).IsLowerTriangular :=
  fun _ _ hij ↦ modulatingMatrix_apply_of_lt d hij

/-- The determinant of `T_n(d)` equals `d 0 ^ n`. -/
theorem det_modulatingMatrix (n : ℕ) (d : ℕ → ℝ) :
    (modulatingMatrix n d).det = d 0 ^ n := by
  rw [Matrix.det_of_isLowerTriangular _ (modulatingMatrix_lowerTriangular n d)]
  simp_rw [modulatingMatrix_diag]
  simp

/-- For `1 ≤ n`, `T_n(d)` is a unit if and only if `d 0 ≠ 0`. -/
theorem isUnit_modulatingMatrix_iff {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℝ) :
    IsUnit (modulatingMatrix n d) ↔ d 0 ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_modulatingMatrix, isUnit_iff_ne_zero, ne_eq,
    pow_eq_zero_iff (by omega : n ≠ 0), not_iff_not]

/-- Block transition from `T_n(d)` to `T_{n+1}(d)`: deleting the first row and first column of
`T_{n+1}(d)` yields `T_n(d)`. -/
theorem modulatingMatrix_succ_tail (n : ℕ) (d : ℕ → ℝ) (r c : Fin n) :
    modulatingMatrix (n + 1) d r.succ c.succ = modulatingMatrix n d r c := by
  simp only [modulatingMatrix_apply, Fin.val_succ, add_le_add_iff_right, add_tsub_add_eq_tsub_right]
  split_ifs with hcr
  · have hr := r.isLt
    rw [modulatingAlpha_succ_shift n ((r : ℕ) + 2) ((r : ℕ) - (c : ℕ)) (by omega) (by omega)
      (by omega)]
    rfl
  · rfl

/-- First column of `T_{n+1}(d)`: entry `(r, 0)` equals `(-1)^r * C(n, r) * d r`. -/
theorem modulatingMatrix_succ_col_zero (n : ℕ) (d : ℕ → ℝ) (r : Fin (n + 1)) :
    modulatingMatrix (n + 1) d r 0 = (-1 : ℝ) ^ (r : ℕ) * (Nat.choose n r : ℝ) * d r := by
  have hr := r.isLt
  simp only [modulatingMatrix_apply, Fin.val_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hα := modulatingAlpha_succ_firstCol n ((r : ℕ) + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hα
  rw [hα]

/-- First row tail of `T_{n+1}(d)` vanishes. -/
theorem modulatingMatrix_succ_row_zero (n : ℕ) (d : ℕ → ℝ) (c : Fin n) :
    modulatingMatrix (n + 1) d 0 c.succ = 0 :=
  modulatingMatrix_apply_of_lt d (by simp)

/-- First coordinate of `T_n(d) *ᵥ z` equals `d 0 * z 0`. -/
theorem modulatingMatrix_mulVec_zero {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℝ) (z : Fin n → ℝ) :
    (modulatingMatrix n d *ᵥ z) ⟨0, hn⟩ = d 0 * z ⟨0, hn⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hn⟩]
  · rw [modulatingMatrix_diag]
  · intro c _ hc
    have hc0 : 0 < (c : ℕ) := by
      rcases Nat.eq_zero_or_pos (c : ℕ) with h0 | hpos
      · exact absurd (Fin.ext h0) hc
      · exact hpos
    rw [modulatingMatrix_apply_of_lt d hc0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Action of `T_n(d)` on a last-coordinate input vector `s • e_{n-1}` scales it by `d 0`. -/
theorem modulatingMatrix_mulVec_lastSingle {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℝ) (s : ℝ) :
    modulatingMatrix n d *ᵥ (s • Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : ℝ)) =
      (d 0 * s) • Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : ℝ) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  change modulatingMatrix n d *ᵥ (s • Pi.single last (1 : ℝ)) =
    (d 0 * s) • Pi.single last (1 : ℝ)
  ext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single last]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_true, mul_one]
    by_cases hr : r = last
    · subst hr
      rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h), modulatingMatrix_diag, mul_one]
    · have hrlt : (r : ℕ) < (last : ℕ) := by
        have := r.isLt
        have hne : (r : ℕ) ≠ n - 1 := fun h ↦ hr (Fin.ext h)
        change (r : ℕ) < n - 1
        omega
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hr), modulatingMatrix_apply_of_lt d hrlt,
        zero_mul, mul_zero]
  · intro c _ hc
    rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hc),
      mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `Fin.last` specialization of `modulatingMatrix_mulVec_lastSingle` for size `k + 1`. -/
theorem modulatingMatrix_mulVec_single_last (k : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    modulatingMatrix (k + 1) d *ᵥ (s • Pi.single (Fin.last k) (1 : ℝ)) =
      (d 0 * s) • Pi.single (Fin.last k) (1 : ℝ) := by
  simpa [Fin.last] using modulatingMatrix_mulVec_lastSingle (Nat.succ_pos k) d s

/-- If the first `n` entries of `d` vanish, then `T_n(d) = 0`. -/
theorem modulatingMatrix_eq_zero_of_forall_lt {n : ℕ} {d : ℕ → ℝ} (hd : ∀ k < n, d k = 0) :
    modulatingMatrix n d = 0 := by
  ext r c
  rw [modulatingMatrix_apply, Matrix.zero_apply]
  split_ifs with hcr
  · have hlt : (r : ℕ) - (c : ℕ) < n := by
      have := r.isLt
      omega
    rw [hd _ hlt, mul_zero]
  · rfl

end ModulatingMatrix

section ModulatingG

/-- Output-injection vector `B_α(d)` with `r`-th component `(-1)^r * C(n, r + 1) * d (r + 1)`. -/
def modulatingBAlpha (n : ℕ) (d : ℕ → ℝ) : Fin n → ℝ :=
  fun r : Fin n ↦ (-1 : ℝ) ^ (r : ℕ) * (Nat.choose n ((r : ℕ) + 1) : ℝ) * d ((r : ℕ) + 1)

/-- Definitional unfolding lemma for `modulatingBAlpha`. -/
theorem modulatingBAlpha_def (n : ℕ) (d : ℕ → ℝ) :
    modulatingBAlpha n d =
      fun r : Fin n ↦ (-1 : ℝ) ^ (r : ℕ) * (Nat.choose n ((r : ℕ) + 1) : ℝ) * d ((r : ℕ) + 1) := by
  rfl

/-- Componentwise evaluation of `modulatingBAlpha`. -/
@[simp, grind =]
theorem modulatingBAlpha_apply (n : ℕ) (d : ℕ → ℝ) (r : Fin n) :
    modulatingBAlpha n d r =
      (-1 : ℝ) ^ (r : ℕ) * (Nat.choose n ((r : ℕ) + 1) : ℝ) * d ((r : ℕ) + 1) := by
  rfl

/-- Relation between `modulatingBAlpha` and the first column of `T_{n+1}`:
`B_α(d)_r = - α^{(n+1)}_{r+2, r+1} * d (r + 1)`. -/
theorem modulatingBAlpha_eq_neg_modulatingAlpha (n : ℕ) (d : ℕ → ℝ) (r : Fin n) :
    modulatingBAlpha n d r =
      -modulatingAlpha (n + 1) ((r : ℕ) + 2) ((r : ℕ) + 1) * d ((r : ℕ) + 1) := by
  have hr := r.isLt
  have hα := modulatingAlpha_succ_firstCol n ((r : ℕ) + 2) (by omega) (by omega)
  rw [show (r : ℕ) + 2 - 1 = (r : ℕ) + 1 by omega] at hα
  rw [modulatingBAlpha_apply, hα, pow_succ]
  ring

/-- The transformed system matrix `G_n(d)` given by the superdiagonal shift plus `B_α(d) / d 0` in
the first column. -/
noncomputable def modulatingG (n : ℕ) (d : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.superdiagonalShift n +
    Matrix.of fun r (c : Fin n) ↦ if (c : ℕ) = 0 then modulatingBAlpha n d r / d 0 else 0

/-- Definitional unfolding lemma for `modulatingG`. -/
theorem modulatingG_def (n : ℕ) (d : ℕ → ℝ) :
    modulatingG n d = TauCeti.superdiagonalShift n +
      Matrix.of fun r (c : Fin n) ↦ if (c : ℕ) = 0 then modulatingBAlpha n d r / d 0 else 0 := by
  rfl

/-- Entrywise evaluation of `modulatingG`. -/
@[simp, grind =]
theorem modulatingG_apply (n : ℕ) (d : ℕ → ℝ) (r c : Fin n) :
    modulatingG n d r c = TauCeti.superdiagonalShift n r c +
      (if (c : ℕ) = 0 then modulatingBAlpha n d r / d 0 else 0) := by
  rfl

/-- Entrywise formula for right-multiplication of `T_n(d)` by `TauCeti.superdiagonalShift n`. -/
theorem modulatingMatrix_mul_superdiagonalShift_apply (n : ℕ) (d : ℕ → ℝ) (r c : Fin n) :
    (modulatingMatrix n d * TauCeti.superdiagonalShift (A := ℝ) n) r c =
      if h : 0 < (c : ℕ) then modulatingMatrix n d r ⟨(c : ℕ) - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hc
  · have hk : ∀ k : Fin n,
        TauCeti.superdiagonalShift (A := ℝ) n k c =
          if k = ⟨(c : ℕ) - 1, by omega⟩ then (1 : ℝ) else 0 := by
      intro k
      rw [TauCeti.superdiagonalShift_apply]
      congr 1
      apply propext
      simp only [Fin.ext_iff]
      omega
    simp_rw [hk, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  · apply Finset.sum_eq_zero
    intro k _
    rw [TauCeti.superdiagonalShift_apply, ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)),
      mul_zero]

/-- Entrywise formula for left-multiplication of `T_n(d)` by `TauCeti.superdiagonalShift n`. -/
theorem superdiagonalShift_mul_modulatingMatrix_apply (n : ℕ) (d : ℕ → ℝ) (r c : Fin n) :
    (TauCeti.superdiagonalShift (A := ℝ) n * modulatingMatrix n d) r c =
      if h : (r : ℕ) + 1 < n then modulatingMatrix n d ⟨(r : ℕ) + 1, h⟩ c else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hr
  · have hk : ∀ k : Fin n,
        TauCeti.superdiagonalShift (A := ℝ) n r k =
          if k = ⟨(r : ℕ) + 1, hr⟩ then (1 : ℝ) else 0 := by
      intro k
      rw [TauCeti.superdiagonalShift_apply]
      congr 1
      apply propext
      simp only [Fin.ext_iff]
    simp_rw [hk, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  · apply Finset.sum_eq_zero
    intro k _
    have hklt := k.isLt
    rw [TauCeti.superdiagonalShift_apply, ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)),
      zero_mul]

/-- Division-free commutator identity for the modulating matrix:
`T_n(d') + T_n(d) * A_n = A_n * T_n(d) + col₀(B_α(d))` for every `n : ℕ` and `d : ℕ → ℝ`. -/
theorem modulatingMatrix_deriv_add_mul_superdiagonalShift_eq (n : ℕ) (d : ℕ → ℝ) :
    modulatingMatrix n (fun k ↦ d (k + 1)) +
      modulatingMatrix n d * TauCeti.superdiagonalShift n =
      TauCeti.superdiagonalShift n * modulatingMatrix n d +
        Matrix.of fun r (c : Fin n) ↦ if (c : ℕ) = 0 then modulatingBAlpha n d r else 0 := by
  ext r c
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.of_apply,
    modulatingMatrix_mul_superdiagonalShift_apply,
    superdiagonalShift_mul_modulatingMatrix_apply]
  have hrlt := r.isLt
  have hclt := c.isLt
  rcases Nat.eq_zero_or_pos (c : ℕ) with hc0 | hcpos
  · split_ifs with h1 h2
    · omega
    · omega
    · rw [add_zero]
      rw [modulatingMatrix_apply_eq_choose n (fun k ↦ d (k + 1)) (by omega)]
      simp only [hc0, Nat.sub_zero]
      rw [modulatingMatrix_apply_eq_choose n d (by omega)]
      simp only [hc0, Nat.sub_zero]
      rw [modulatingBAlpha_apply, Nat.choose_succ_right n (r : ℕ) (by omega)]
      push_cast
      rw [pow_succ]
      ring
    · rw [add_zero]
      rw [modulatingMatrix_apply_eq_choose n (fun k ↦ d (k + 1)) (by omega)]
      simp only [hc0, Nat.sub_zero]
      have hr_eq : (r : ℕ) + 1 = n := by omega
      rw [zero_add, modulatingBAlpha_apply, hr_eq, Nat.choose_self, show n - 1 = (r : ℕ) by omega,
        Nat.choose_self]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)), add_zero]
    split_ifs with h1 hrn
    · set c₀ : Fin n := ⟨(c : ℕ) - 1, by omega⟩
      set r₁ : Fin n := ⟨(r : ℕ) + 1, hrn⟩
      have hc₀ : (c₀ : ℕ) = (c : ℕ) - 1 := rfl
      have hr₁ : (r₁ : ℕ) = (r : ℕ) + 1 := rfl
      change modulatingMatrix n (fun k ↦ d (k + 1)) r c + modulatingMatrix n d r c₀ =
        modulatingMatrix n d r₁ c
      rcases lt_trichotomy ((r : ℕ) + 1) (c : ℕ) with hrc | hrc | hcr
      · rw [modulatingMatrix_apply_of_lt _ (by omega),
          modulatingMatrix_apply_of_lt _ (by omega), zero_add,
          modulatingMatrix_apply_of_lt _ (by omega)]
      · rw [modulatingMatrix_apply_of_lt _ (by omega), zero_add]
        have h1' : c₀ = r := Fin.ext (by omega)
        have h2' : r₁ = c := Fin.ext (by omega)
        rw [h1', h2', modulatingMatrix_diag, modulatingMatrix_diag]
      · rw [modulatingMatrix_apply_eq_choose n (fun k ↦ d (k + 1)) (by omega),
          modulatingMatrix_apply_eq_choose n d (by omega : (c₀ : ℕ) ≤ (r : ℕ)),
          modulatingMatrix_apply_eq_choose n d (by omega : (c : ℕ) ≤ (r₁ : ℕ))]
        simp only [hc₀, hr₁]
        set k : ℕ := (r : ℕ) - (c : ℕ)
        set m : ℕ := n - 1 - (c : ℕ)
        have hsub1 : (r : ℕ) - ((c : ℕ) - 1) = k + 1 := by omega
        have hsub2 : n - 1 - ((c : ℕ) - 1) = m + 1 := by omega
        have hsub3 : (r : ℕ) + 1 - (c : ℕ) = k + 1 := by omega
        rw [hsub1, hsub2, hsub3, Nat.choose_succ_succ m k]
        push_cast
        rw [pow_succ]
        ring
    · set c₀ : Fin n := ⟨(c : ℕ) - 1, by omega⟩
      have hc₀ : (c₀ : ℕ) = (c : ℕ) - 1 := rfl
      change modulatingMatrix n (fun k ↦ d (k + 1)) r c + modulatingMatrix n d r c₀ = 0
      rcases lt_trichotomy ((r : ℕ) + 1) (c : ℕ) with hrc | hrc | hcr
      · omega
      · omega
      · rw [modulatingMatrix_apply_eq_choose n (fun k ↦ d (k + 1)) (by omega),
          modulatingMatrix_apply_eq_choose n d (by omega : (c₀ : ℕ) ≤ (r : ℕ))]
        simp only [hc₀]
        set k : ℕ := (r : ℕ) - (c : ℕ)
        set m : ℕ := n - 1 - (c : ℕ)
        have hsub1 : (r : ℕ) - ((c : ℕ) - 1) = k + 1 := by omega
        have hsub2 : n - 1 - ((c : ℕ) - 1) = m + 1 := by omega
        have hmk : m < k + 1 := by omega
        rw [hsub1, hsub2, Nat.choose_succ_succ m k, Nat.choose_eq_zero_of_lt hmk]
        push_cast
        rw [pow_succ]
        ring
    · omega
    · omega

/-- Exact multiplicative conjugation identity `T_n(d') + T_n(d) * A_n = G_n(d) * T_n(d)` for all
`n : ℕ` when `d 0 ≠ 0`. -/
theorem modulatingMatrix_deriv_add_mul_superdiagonalShift (n : ℕ) (d : ℕ → ℝ) (hd : d 0 ≠ 0) :
    modulatingMatrix n (fun k ↦ d (k + 1)) +
      modulatingMatrix n d * TauCeti.superdiagonalShift n =
      modulatingG n d * modulatingMatrix n d := by
  rw [modulatingG_def, Matrix.add_mul,
    modulatingMatrix_deriv_add_mul_superdiagonalShift_eq]
  congr 1
  ext r c
  rw [Matrix.of_apply, Matrix.mul_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 r
  · rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [Matrix.of_apply, ↓reduceIte]
      rcases Nat.eq_zero_or_pos (c : ℕ) with hc0 | hcpos
      · have hc : c = ⟨0, hn⟩ := Fin.ext hc0
        rw [hc, modulatingMatrix_diag, ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
          div_mul_cancel₀ _ hd]
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)),
          modulatingMatrix_apply_of_lt d hcpos, mul_zero]
    · intro k _ hk
      have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      rw [Matrix.of_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hk0), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Exact matrix expression for `G_n(d)`:
`(T_n(d') + T_n(d) * A_n) * T_n(d)⁻¹ = G_n(d)` for all `1 ≤ n` and `d 0 ≠ 0`. -/
theorem lemma1_modulatingG_eq {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℝ) (hd : d 0 ≠ 0) :
    (modulatingMatrix n (fun k ↦ d (k + 1)) +
      modulatingMatrix n d * TauCeti.superdiagonalShift n) *
        (modulatingMatrix n d)⁻¹ = modulatingG n d := by
  have hunit : IsUnit (modulatingMatrix n d) := (isUnit_modulatingMatrix_iff hn d).2 hd
  have hdet : IsUnit (modulatingMatrix n d).det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  rw [modulatingMatrix_deriv_add_mul_superdiagonalShift n d hd, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Output-injection decomposition of `G_n(d) *ᵥ ξ`: whenever `ξ 0 = d 0 * y` and `d 0 ≠ 0`,
`G_n(d) *ᵥ ξ = A_n *ᵥ ξ + y • B_α(d)`. -/
theorem modulatingG_mulVec_eq_add_smul {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℝ) (hd : d 0 ≠ 0)
    (ξ : Fin n → ℝ) (y : ℝ) (hξ₀ : ξ ⟨0, hn⟩ = d 0 * y) :
    modulatingG n d *ᵥ ξ = TauCeti.superdiagonalShift n *ᵥ ξ + y • modulatingBAlpha n d := by
  rw [modulatingG_def, Matrix.add_mulVec]
  congr 1
  ext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hn⟩]
  · simp only [Matrix.of_apply, ↓reduceIte, hξ₀, Pi.smul_apply, smul_eq_mul]
    field_simp
  · intro c _ hc
    have hc0 : (c : ℕ) ≠ 0 := fun h ↦ hc (Fin.ext h)
    rw [Matrix.of_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hc0), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ModulatingG

section DerivativeTransform

/-- At any strict interior time `t > t₀`, every iterated derivative within `[t₀, ∞)` of order
`k < n` of a `C^n` function `μ` on `[t₀, ∞)` has ordinary derivative `iteratedDerivWithin (k + 1)`.
-/
theorem hasDerivAt_iteratedDerivWithin_of_contDiffOn {n : ℕ} {μ : ℝ → ℝ} {t₀ t : ℝ}
    (hμ : ContDiffOn ℝ n μ (Set.Ici t₀)) (ht : t₀ < t) {k : ℕ} (hk : k < n) :
    HasDerivAt (fun s ↦ iteratedDerivWithin k μ (Set.Ici t₀) s)
      (iteratedDerivWithin (k + 1) μ (Set.Ici t₀) t) t := by
  have hmem : Set.Ici t₀ ∈ nhds t := Ici_mem_nhds ht
  have hdiffOn : DifferentiableOn ℝ (iteratedDerivWithin k μ (Set.Ici t₀)) (Set.Ici t₀) :=
    hμ.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hk) (uniqueDiffOn_Ici t₀)
  have hdiffAt : DifferentiableAt ℝ (iteratedDerivWithin k μ (Set.Ici t₀)) t :=
    (hdiffOn t (le_of_lt ht)).differentiableAt hmem
  have hderiv : deriv (iteratedDerivWithin k μ (Set.Ici t₀)) t =
      iteratedDerivWithin (k + 1) μ (Set.Ici t₀) t := by
    rw [← derivWithin_of_mem_nhds hmem, ← congrFun iteratedDerivWithin_succ t]
  exact hderiv ▸ hdiffAt.hasDerivAt

/-- Entrywise derivative of `T_n(d s)` given derivatives `d' k` of `d s k` for `k < n`. -/
theorem hasDerivAt_modulatingMatrix_entry (n : ℕ) {d : ℝ → ℕ → ℝ} {d' : ℕ → ℝ} {t : ℝ}
    (hd : ∀ k < n, HasDerivAt (fun s ↦ d s k) (d' k) t) (r c : Fin n) :
    HasDerivAt (fun s ↦ modulatingMatrix n (d s) r c) (modulatingMatrix n d' r c) t := by
  simp only [modulatingMatrix_apply]
  split_ifs with hcr
  · have hlt : (r : ℕ) - (c : ℕ) < n := by
      have := r.isLt
      omega
    exact (hd _ hlt).const_mul _
  · exact hasDerivAt_const t 0

/-- Product rule for differentiating `s ↦ T_n(d s) *ᵥ z s` given component derivatives of `d`
and `z`. -/
theorem hasDerivAt_modulatingMatrix_mulVec_of_hasDerivAt (n : ℕ) {d : ℝ → ℕ → ℝ} {d' : ℕ → ℝ}
    {z : ℝ → Fin n → ℝ} {z' : Fin n → ℝ} {t : ℝ}
    (hd : ∀ k < n, HasDerivAt (fun s ↦ d s k) (d' k) t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ modulatingMatrix n (d s) *ᵥ z s)
      (modulatingMatrix n d' *ᵥ z t + modulatingMatrix n (d t) *ᵥ z') t := by
  rw [hasDerivAt_pi]
  intro r
  have hrow : HasDerivAt (fun s ↦ ∑ c : Fin n, modulatingMatrix n (d s) r c * z s c)
      (∑ c : Fin n,
        (modulatingMatrix n d' r c * z t c + modulatingMatrix n (d t) r c * z' c)) t :=
    HasDerivAt.fun_sum fun c _ ↦
      (hasDerivAt_modulatingMatrix_entry n hd r c).mul (hasDerivAt_pi.mp hz c)
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Pi.add_apply] using hrow

/-- Time derivative of the transformed state `ξ s = T_n(μ^(·)(s)) *ᵥ z s` for a `C^n` function
`μ` on `[t₀, ∞)` at any time `t > t₀`. -/
theorem hasDerivAt_modulatingMatrix_mulVec (n : ℕ) {μ : ℝ → ℝ} {t₀ t : ℝ}
    {z : ℝ → Fin n → ℝ} {z' : Fin n → ℝ}
    (hμ : ContDiffOn ℝ n μ (Set.Ici t₀)) (ht : t₀ < t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ modulatingMatrix n (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) s) *ᵥ z s)
      (modulatingMatrix n (fun k ↦ iteratedDerivWithin (k + 1) μ (Set.Ici t₀) t) *ᵥ z t +
        modulatingMatrix n (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) t) *ᵥ z') t :=
  hasDerivAt_modulatingMatrix_mulVec_of_hasDerivAt n
    (fun _ hk ↦ hasDerivAt_iteratedDerivWithin_of_contDiffOn hμ ht hk) hz

/-- When `z` satisfies `z' = A_n *ᵥ z t + ψ` and `μ t ≠ 0`, the transformed state
`ξ s = T_n(μ^(·)(s)) *ᵥ z s` satisfies `ξ' = G_n(μ^(·)(t)) *ᵥ ξ t + T_n(μ^(·)(t)) *ᵥ ψ`. -/
theorem hasDerivAt_modulatingMatrix_mulVec_eq_modulatingG (n : ℕ) {μ : ℝ → ℝ} {t₀ t : ℝ}
    {z : ℝ → Fin n → ℝ} {ψ : Fin n → ℝ}
    (hμ : ContDiffOn ℝ n μ (Set.Ici t₀)) (ht : t₀ < t) (hμt : μ t ≠ 0)
    (hz : HasDerivAt z (TauCeti.superdiagonalShift n *ᵥ z t + ψ) t) :
    HasDerivAt
      (fun s ↦ modulatingMatrix n (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) s) *ᵥ z s)
      (modulatingG n (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) t) *ᵥ
          (modulatingMatrix n (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) t) *ᵥ z t) +
        modulatingMatrix n (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) t) *ᵥ ψ) t := by
  have hbase := hasDerivAt_modulatingMatrix_mulVec n hμ ht hz
  have hd0 : iteratedDerivWithin 0 μ (Set.Ici t₀) t ≠ 0 := by
    simpa [iteratedDerivWithin_zero] using hμt
  have hmat := modulatingMatrix_deriv_add_mul_superdiagonalShift n
    (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) t) hd0
  have heq :
      modulatingMatrix n (fun k ↦ iteratedDerivWithin (k + 1) μ (Set.Ici t₀) t) *ᵥ z t +
        modulatingMatrix n (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) t) *ᵥ
          (TauCeti.superdiagonalShift n *ᵥ z t + ψ) =
      modulatingG n (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) t) *ᵥ
          (modulatingMatrix n (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) t) *ᵥ z t) +
        modulatingMatrix n (fun k ↦ iteratedDerivWithin k μ (Set.Ici t₀) t) *ᵥ ψ := by
    rw [Matrix.mulVec_add, ← add_assoc, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hmat,
      ← Matrix.mulVec_mulVec]
  rwa [heq] at hbase

end DerivativeTransform

section CoupledTanksBenchmark

/-- Explicit `2 × 2` transformation matrix `T_2(d)` used in the coupled-tanks system. -/
theorem modulatingMatrix_two (d : ℕ → ℝ) :
    modulatingMatrix 2 d = !![d 0, 0; -d 1, d 0] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [modulatingMatrix_apply, modulatingAlpha_zero_right, modulatingAlpha_self]

/-- Determinant of `T_2(d)` equals `d 0 ^ 2`. -/
theorem det_modulatingMatrix_two (d : ℕ → ℝ) :
    (modulatingMatrix 2 d).det = d 0 ^ 2 :=
  det_modulatingMatrix 2 d

/-- Explicit `2`-dimensional output-injection vector `B_α(d) = [2 d(1), -d(2)]ᵀ`. -/
theorem modulatingBAlpha_two (d : ℕ → ℝ) :
    modulatingBAlpha 2 d = ![2 * d 1, -d 2] := by
  ext r
  fin_cases r <;> simp [modulatingBAlpha_apply]

end CoupledTanksBenchmark

end Papers.arxiv_2412_18471
