module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Marchi, Jonathan Bunton,
   João Pedro Silvestre, and Paulo Tabuada, "A Framework for Time-Varying Optimization via
   Derivative Estimation", arXiv:2403.19088, https://arxiv.org/abs/2403.19088. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.TransferFunction

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Companion-Form Dirty-Derivative State-Space LTI System and Appendix IOS Bounds

Formalization of the companion-form single-input single-output (SISO) linear time-invariant (LTI)
system $(A_{n,\sigma}, B_n, C_n)$, its transfer-function realizations, its continuous Lyapunov
matrix $P_n$, coordinate scaling $z_j = \sigma^{n - 1 - j} x_j$, and input-to-output stability
(IOS) estimates from `main.tex` (Appendix Lemma
`\label{lem:single_k_dd_state_space_appendix}` and the frequency-domain bridge on line 410).

## Main declarations

- **Companion-form LTI triple and Hurwitz stability**: `ddCompanionMatrix`,
  `ddInputVec`, `ddOutputVec`, `ddCompanionMatrix_mulVec_apply`,
  `ddCompanionMatrix_mulVec_castSucc`, `ddCompanionMatrix_mulVec_last`,
  `ddOutputVec_dotProduct`, `ddOutputVec_dotProduct_of_pos`,
  `charpoly_ddCompanionMatrix`, `isHurwitzStable_ddCompanionMatrix`.
- **Frequency-domain transfer functions**: `ddTransferFun`, `ddFilterInputVec`,
  `sisoTransferFun_ddCompanionMatrix`, `sisoTransferFun_ddCompanionMatrix_filter`.
- **Continuous Lyapunov solution and quadratic bounds**: `ddLyapunovMatrix`,
  `isSymm_ddLyapunovMatrix`, `isHermitian_ddLyapunovMatrix`,
  `posDef_ddLyapunovMatrix`, `ddCompanionMatrix_lyapunov_eq`,
  `exists_quadratic_bounds_ddLyapunovMatrix`.
- **Scaling transformation and IOS / convolution bounds**: `ddScaleVec`,
  `ddScaleVec_ddCompanionMatrix_mulVec_add`, `hasDerivAt_ddScaleVec_of_ode`,
  `integralEq_ddScaleVec_of_ode`, `hasDerivAt_dotProduct_ddLyapunovMatrix_mulVec`,
  `exists_l2_opNorm_exp_smul_ddCompanion_le`,
  `abs_output_le_exp_add_integral_ddCompanion`,
  `abs_output_le_exp_add_integral_ddCompanion_caratheodory`,
  `exists_ios_bound_ddCompanion`, `exists_ios_bound_ddCompanion_caratheodory`.

## Source correspondence

- `main.tex`:
  - Eq. `(9)` & footnote on line 410:
    `ddTransferFun`, `sisoTransferFun_ddCompanionMatrix`, `ddFilterInputVec`,
    `sisoTransferFun_ddCompanionMatrix_filter`.
  - Appendix Lemma:
    `ddCompanionMatrix`, `ddInputVec`, `ddOutputVec`,
    `charpoly_ddCompanionMatrix`, `isHurwitzStable_ddCompanionMatrix`,
    `ddLyapunovMatrix`, `posDef_ddLyapunovMatrix`,
    `ddCompanionMatrix_lyapunov_eq`, `ddScaleVec`,
    `abs_output_le_exp_add_integral_ddCompanion`, `exists_ios_bound_ddCompanion`.

## Formalization Notes

- In the footnote on line 410 of `main.tex`, the source writes
  $C_n(sI - A_n)^{-1}B_n$ and $\det{(sI - A_n)^{-1}} = (s + \sigma)^n$ where the $\sigma$-scaled
  matrix $A_{n,\sigma}$ and $\det(sI - A_{n,\sigma}) = (s + \sigma)^n$ are intended, and refers
  to $A_{n,\sigma}$ as controllable canonical form rather than the transposed companion form with
  superdiagonal $1$s.
- In Appendix Lemma `\label{lem:single_k_dd_state_space_appendix}`, the proof handles $n \ge 1$
  and writes $u^2(t)$ in the Grönwall step for the essential supremum norm squared on $[0, t]$.
  Here the IOS bound is proved via uniform $\sigma$-independent exponential decay of the scaled
  semigroup and variation of constants, requiring only pointwise `HasDerivAt` and finite
  `eLpNormEssSup` on $[0, t]$ (or Carathéodory integral solutions with locally integrable $u$).
-/

@[expose] public section

open Filter MeasureTheory PaperLib Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2403_19088

/-! ### 1. Companion-Form LTI Matrices, Vector Action, and Hurwitz Stability -/

section CompanionTriple

/-- The $n \times n$ transposed Frobenius companion matrix $A_{n,\sigma}$ of $(X + \sigma)^n$,
having $1$ on the superdiagonal and $-\binom{n}{j}\sigma^{n-j}$ in the last row. -/
noncomputable def ddCompanionMatrix (n : ℕ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.companion n ((Polynomial.X + Polynomial.C σ) ^ n))ᵀ

/-- Definitional unfolding of `ddCompanionMatrix`. -/
theorem ddCompanionMatrix_def (n : ℕ) (σ : ℝ) :
    ddCompanionMatrix n σ = (Matrix.companion n ((Polynomial.X + Polynomial.C σ) ^ n))ᵀ := rfl

/-- Entrywise evaluation of `ddCompanionMatrix`. -/
@[simp, grind =]
lemma ddCompanionMatrix_apply (n : ℕ) (σ : ℝ) (i j : Fin n) :
    ddCompanionMatrix n σ i j =
      if i.1 + 1 < n then (if j.1 = i.1 + 1 then 1 else 0)
      else -((n.choose j.1 : ℝ) * σ ^ (n - j.1)) := by
  rw [ddCompanionMatrix_def, Matrix.transpose_apply, Matrix.companion_apply]
  by_cases hi : i.1 + 1 < n
  · simp only [ite_eq_left hi]
  · simp only [ite_eq_right hi, Polynomial.coeff_X_add_C_pow, mul_comm]

/-- Entries of `ddCompanionMatrix (d + 1) σ` in non-final rows `i.castSucc` give the
superdiagonal shift. -/
@[simp high]
lemma ddCompanionMatrix_castSucc_apply (d : ℕ) (σ : ℝ) (i : Fin d) (j : Fin (d + 1)) :
    ddCompanionMatrix (d + 1) σ i.castSucc j = if i.succ = j then 1 else 0 := by
  rw [ddCompanionMatrix_def, Matrix.transpose_apply, Matrix.companion_castSucc_apply]
  simp only [eq_comm]

/-- Entries of `ddCompanionMatrix (d + 1) σ` in the final row `Fin.last d` equal
`-(d + 1).choose j.1 * σ ^ (d + 1 - j.1)`. -/
@[simp high]
lemma ddCompanionMatrix_last_apply (d : ℕ) (σ : ℝ) (j : Fin (d + 1)) :
    ddCompanionMatrix (d + 1) σ (Fin.last d) j =
      -(((d + 1).choose j.1 : ℝ) * σ ^ (d + 1 - j.1)) := by
  rw [ddCompanionMatrix_def, Matrix.transpose_apply, Matrix.companion_last_apply,
    Polynomial.coeff_X_add_C_pow, mul_comm]

/-- The standard input column vector $B_n = e_0 \in \mathbb{R}^n$ of the dirty-derivative LTI
realization. -/
def ddInputVec (n : ℕ) : Fin n → ℝ := fun i ↦ if i.1 = 0 then 1 else 0

/-- Definitional unfolding of `ddInputVec`. -/
theorem ddInputVec_def (n : ℕ) :
    ddInputVec n = fun i : Fin n ↦ if i.1 = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `ddInputVec`. -/
@[simp, grind =]
lemma ddInputVec_apply (n : ℕ) (i : Fin n) :
    ddInputVec n i = if i.1 = 0 then 1 else 0 := rfl

/-- When `[NeZero n]`, `ddInputVec n` equals `Pi.single 0 1`. -/
lemma ddInputVec_eq_single (n : ℕ) [NeZero n] : ddInputVec n = Pi.single 0 1 := by
  ext i
  simp only [ddInputVec_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero]

/-- The standard output row vector $C_n = e_0^\top \in \mathbb{R}^n$ of the dirty-derivative LTI
realization. -/
def ddOutputVec (n : ℕ) : Fin n → ℝ := fun i ↦ if i.1 = 0 then 1 else 0

/-- Definitional unfolding of `ddOutputVec`. -/
theorem ddOutputVec_def (n : ℕ) :
    ddOutputVec n = fun i : Fin n ↦ if i.1 = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `ddOutputVec`. -/
@[simp, grind =]
lemma ddOutputVec_apply (n : ℕ) (i : Fin n) :
    ddOutputVec n i = if i.1 = 0 then 1 else 0 := rfl

/-- When `[NeZero n]`, `ddOutputVec n` equals `Pi.single 0 1`. -/
lemma ddOutputVec_eq_single (n : ℕ) [NeZero n] : ddOutputVec n = Pi.single 0 1 := by
  ext i
  simp only [ddOutputVec_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero]

/-- `ddOutputVec` coincides with `ddInputVec`. -/
lemma ddOutputVec_eq_ddInputVec (n : ℕ) : ddOutputVec n = ddInputVec n := rfl

/-- Coordinate formula for `ddCompanionMatrix n σ *ᵥ x`. -/
theorem ddCompanionMatrix_mulVec_apply (n : ℕ) (σ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (ddCompanionMatrix n σ *ᵥ x) i =
      if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩
      else -∑ j : Fin n, (n.choose j.1 : ℝ) * σ ^ (n - j.1) * x j := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h : i.1 + 1 < n
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.1 + 1, h⟩]
    · simp [ddCompanionMatrix_apply, h]
    · intro j _ hj
      have hjval : j.1 ≠ i.1 + 1 := fun hv ↦ hj (Fin.ext hv)
      simp [ddCompanionMatrix_apply, h, hjval]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp_rw [dite_eq_right h, ddCompanionMatrix_apply, ite_eq_right h, neg_mul,
      Finset.sum_neg_distrib]

/-- Action of `ddCompanionMatrix (d + 1) σ` on non-final coordinates `i.castSucc`. -/
theorem ddCompanionMatrix_mulVec_castSucc (d : ℕ) (σ : ℝ) (x : Fin (d + 1) → ℝ) (i : Fin d) :
    (ddCompanionMatrix (d + 1) σ *ᵥ x) i.castSucc = x i.succ := by
  rw [ddCompanionMatrix_mulVec_apply, Fin.val_castSucc,
    dite_eq_left (Nat.add_lt_add_right i.2 1)]
  rfl

/-- Action of `ddCompanionMatrix (d + 1) σ` on the final coordinate `Fin.last d`. -/
theorem ddCompanionMatrix_mulVec_last (d : ℕ) (σ : ℝ) (x : Fin (d + 1) → ℝ) :
    (ddCompanionMatrix (d + 1) σ *ᵥ x) (Fin.last d) =
      -∑ j : Fin (d + 1), ((d + 1).choose j.1 : ℝ) * σ ^ (d + 1 - j.1) * x j := by
  rw [ddCompanionMatrix_mulVec_apply, Fin.val_last, dite_eq_right (Nat.lt_irrefl (d + 1))]

/-- Dot product of `ddOutputVec n` with `x` extracts the zeroth coordinate `x 0` when
`[NeZero n]`. -/
@[simp]
theorem ddOutputVec_dotProduct {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ddOutputVec n ⬝ᵥ x = x 0 := by
  rw [ddOutputVec_eq_single, dotProduct,
    Fintype.sum_eq_single 0 fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul],
    Pi.single_eq_same, one_mul]

/-- Dot product of `ddOutputVec n` with `x` extracts `x ⟨0, hn⟩` whenever `0 < n`. -/
theorem ddOutputVec_dotProduct_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ddOutputVec n ⬝ᵥ x = x ⟨0, hn⟩ := by
  have : NeZero n := ⟨hn.ne'⟩
  simp

/-- The characteristic polynomial of `ddCompanionMatrix n σ` equals `(X + C σ) ^ n`. -/
theorem charpoly_ddCompanionMatrix (n : ℕ) (σ : ℝ) :
    (ddCompanionMatrix n σ).charpoly = (Polynomial.X + Polynomial.C σ) ^ n := by
  rw [ddCompanionMatrix_def, Matrix.charpoly_transpose]
  refine Matrix.charpoly_companion ((Polynomial.monic_X_add_C σ).pow n) ?_
  rw [Polynomial.degree_pow, Polynomial.degree_X_add_C, nsmul_eq_mul, mul_one]

/-- For every `σ > 0` and every `n : ℕ`, `ddCompanionMatrix n σ` is Hurwitz stable. -/
theorem isHurwitzStable_ddCompanionMatrix {n : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (ddCompanionMatrix n σ).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_ddCompanionMatrix, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hz
  have hroot : z + (σ : ℂ) = 0 := by
    cases n with
    | zero => simp at hz
    | succ m => exact eq_zero_of_pow_eq_zero hz
  have hz_eq : z = -(σ : ℂ) := eq_neg_of_add_eq_zero_left hroot
  rw [hz_eq, Complex.neg_re, Complex.ofReal_re]
  linarith

end CompanionTriple

/-! ### 2. Frequency-Domain Transfer Functions -/

section TransferFunctions

/-- The scalar frequency-domain transfer function
$F_n(s) = \frac{(s + \sigma)^n - \sigma^n}{s(s + \sigma)^n}$ associated to
$(A_{n,\sigma}, B_n, C_n)$. -/
noncomputable def ddTransferFun (σ : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ((s + σ) ^ n - (σ : ℂ) ^ n) / (s * (s + σ) ^ n)

/-- Definitional unfolding of `ddTransferFun`. -/
theorem ddTransferFun_def (σ : ℝ) (n : ℕ) (s : ℂ) :
    ddTransferFun σ n s = ((s + σ) ^ n - (σ : ℂ) ^ n) / (s * (s + σ) ^ n) := rfl

/-- For `n = 0`, `ddTransferFun σ 0 s = 0`. -/
@[simp]
lemma ddTransferFun_zero (σ : ℝ) (s : ℂ) : ddTransferFun σ 0 s = 0 := by
  simp [ddTransferFun_def]

/-- For `n = 1` and `s ≠ 0`, `ddTransferFun σ 1 s = 1 / (s + σ)`. -/
theorem ddTransferFun_one (σ : ℝ) {s : ℂ} (hs : s ≠ 0) :
    ddTransferFun σ 1 s = 1 / (s + σ) := by
  simp only [ddTransferFun_def, pow_one, add_sub_cancel_right]
  rw [div_mul_cancel_left₀ hs, one_div]

private lemma det_sub_ddCompanionMatrix_complex (n : ℕ) (σ : ℝ) (s : ℂ) :
    (s • (1 : Matrix (Fin n) (Fin n) ℂ) - (ddCompanionMatrix n σ).map Complex.ofReal).det =
      (s + σ) ^ n := by
  let A : Matrix (Fin n) (Fin n) ℂ := (ddCompanionMatrix n σ).map Complex.ofReal
  rw [← Matrix.sisoDenomPoly_eval A s, Matrix.sisoDenomPoly_def]
  have hchar : A.charpoly = (Polynomial.X + Polynomial.C (σ : ℂ)) ^ n := by
    have hmap : A = (ddCompanionMatrix n σ).map Complex.ofRealHom := rfl
    rw [hmap, Matrix.charpoly_map, charpoly_ddCompanionMatrix, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [hchar, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

/-- **State-space to transfer-function bridge**: for `n ≥ 1`, `s ≠ 0`, and `s + σ ≠ 0`, the SISO
transfer function of `(ddCompanionMatrix n σ, ddInputVec n, ddOutputVec n)` equals
`ddTransferFun σ n s`. -/
theorem sisoTransferFun_ddCompanionMatrix {n : ℕ} {σ : ℝ} {s : ℂ} (hn : 1 ≤ n)
    (hs : s ≠ 0) (hsσ : s + σ ≠ 0) :
    Matrix.sisoTransferFun ((ddCompanionMatrix n σ).map Complex.ofReal)
      (Complex.ofReal ∘ ddInputVec n) (Complex.ofReal ∘ ddOutputVec n) s =
      ddTransferFun σ n s := by
  let A : Matrix (Fin n) (Fin n) ℂ := (ddCompanionMatrix n σ).map Complex.ofReal
  let M : Matrix (Fin n) (Fin n) ℂ := s • (1 : Matrix (Fin n) (Fin n) ℂ) - A
  let b : Fin n → ℂ := Complex.ofReal ∘ ddInputVec n
  let v₀ : ℂ := ddTransferFun σ n s
  let w : ℕ → ℂ := fun k ↦ if k = 0 then 0 else s ^ (k - 1)
  let v : Fin n → ℂ := fun j ↦ s ^ j.1 * v₀ - w j.1
  have hMv : M *ᵥ v = b := by
    ext i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hi : i.1 + 1 < n
    · have hAv : (A *ᵥ v) i = v ⟨i.1 + 1, hi⟩ := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
        · simp [A, ddCompanionMatrix_apply, hi]
        · intro j _ hj
          have hjval : j.1 ≠ i.1 + 1 := fun hv ↦ hj (Fin.ext hv)
          simp [A, ddCompanionMatrix_apply, hi, hjval]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hAv]
      dsimp only [v, w]
      by_cases hi0 : i.1 = 0
      · have hbi : b i = 1 := by simp [b, hi0]
        rw [hbi]
        simp [hi0]
      · have hbi : b i = 0 := by simp [b, hi0]
        rw [hbi, ite_eq_right hi0, ite_eq_right (Nat.succ_ne_zero i.1), Nat.succ_sub_one]
        have hpow : s * s ^ (i.1 - 1) = s ^ i.1 := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          rw [hm, Nat.succ_sub_one, pow_succ']
        linear_combination -hpow
    · have hin : i.1 + 1 = n := by omega
      have hAv : (A *ᵥ v) i =
          -∑ j : Fin n, ((n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1)) * v j := by
        rw [Matrix.mulVec, dotProduct]
        simp [A, ddCompanionMatrix_apply, hi, mul_assoc]
      rw [hAv, sub_neg_eq_add]
      have hsplit : s * v i + ∑ j : Fin n, ((n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1)) * v j =
          (s ^ n + ∑ j : Fin n, (n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1) * s ^ j.1) * v₀ -
            (s * w i.1 +
              ∑ j : Fin n, (n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1) * w j.1) := by
        have h1 : s * v i = s ^ n * v₀ - s * w i.1 := by
          dsimp only [v]
          rw [mul_sub, ← mul_assoc, ← pow_succ', hin]
        have h2 :
            ∑ j : Fin n, ((n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1)) * v j =
              (∑ j : Fin n, (n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1) * s ^ j.1) * v₀ -
                ∑ j : Fin n, (n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1) * w j.1 := by
          simp only [v, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [h1, h2]
        ring
      have hcoeff_v0 :
          s ^ n + ∑ j : Fin n, (n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1) * s ^ j.1 =
            (s + (σ : ℂ)) ^ n := by
        rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
          Nat.sub_self, pow_zero, mul_one,
          Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k : ℂ) * (σ : ℂ) ^ (n - k) * s ^ k),
          add_comm (s ^ n)]
        refine congrArg (· + s ^ n) (Finset.sum_congr rfl fun j _ ↦ ?_)
        ring
      rw [hsplit, hcoeff_v0]
      rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · have hi0 : i.1 = 0 := by omega
        have hbi : b i = 1 := by simp [b]
        have hsum_w :
            s * w i.1 + ∑ j : Fin 1, ((1 : ℕ).choose j.1 : ℂ) * (σ : ℂ) ^ (1 - j.1) * w j.1 =
              0 := by
          simp [w]
        rw [hbi, hsum_w, sub_zero]
        dsimp only [v₀, ddTransferFun]
        field_simp [hs, hsσ]
        ring
      · have hi0 : i.1 ≠ 0 := by omega
        have hbi : b i = 0 := by simp [b, hi0]
        have hsw_i : s * (s * w i.1) = s ^ n := by
          have hi1 : i.1 - 1 + 1 = i.1 := Nat.sub_add_cancel (by omega)
          simp only [w, ite_eq_right hi0]
          rw [← pow_succ', hi1, ← pow_succ', hin]
        have hsw_sum : s * ∑ j : Fin n, (n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1) * w j.1 =
            ∑ j ∈ Finset.range n,
              (if j = 0 then 0 else (n.choose j : ℂ) * (σ : ℂ) ^ (n - j) * s ^ j) := by
          rw [Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun j ↦ s * ((n.choose j : ℂ) * (σ : ℂ) ^ (n - j) * w j))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj0 : j = 0
          · simp [w, hj0]
          · have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
            simp only [w, ite_eq_right hj0]
            calc s * ((n.choose j : ℂ) * (σ : ℂ) ^ (n - j) * s ^ (j - 1))
                = (n.choose j : ℂ) * (σ : ℂ) ^ (n - j) * (s * s ^ (j - 1)) := by ring
              _ = (n.choose j : ℂ) * (σ : ℂ) ^ (n - j) * s ^ j := by rw [← pow_succ', hj1]
        have hrem_mul :
            s * (s * w i.1 +
                ∑ j : Fin n, (n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1) * w j.1) =
              (s + (σ : ℂ)) ^ n - (σ : ℂ) ^ n := by
          rw [mul_add, hsw_i, hsw_sum]
          have hbin := add_pow s (σ : ℂ) n
          rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
            pow_zero, mul_one] at hbin
          have hrange : Finset.range n = Finset.range (n - 1 + 1) := by congr 1; omega
          rw [hrange, Finset.sum_range_succ'] at hbin
          have hsplit_ite :
              ∑ j ∈ Finset.range n,
                (if j = 0 then (0 : ℂ) else (n.choose j : ℂ) * (σ : ℂ) ^ (n - j) * s ^ j) =
                ∑ j ∈ Finset.range (n - 1),
                  (n.choose (j + 1) : ℂ) * (σ : ℂ) ^ (n - (j + 1)) * s ^ (j + 1) := by
            rw [hrange, Finset.sum_range_succ', ite_eq_left rfl, add_zero]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [ite_eq_right (Nat.succ_ne_zero j)]
          rw [hsplit_ite]
          simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
            one_mul] at hbin
          have hsum_eq :
              ∑ j ∈ Finset.range (n - 1),
                  (n.choose (j + 1) : ℂ) * (σ : ℂ) ^ (n - (j + 1)) * s ^ (j + 1) =
                ∑ x ∈ Finset.range (n - 1),
                  s ^ (x + 1) * (σ : ℂ) ^ (n - (x + 1)) * (n.choose (x + 1) : ℂ) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum_eq]
          linear_combination -hbin
        have hrem :
            s * w i.1 + ∑ j : Fin n, (n.choose j.1 : ℂ) * (σ : ℂ) ^ (n - j.1) * w j.1 =
              ((s + (σ : ℂ)) ^ n - (σ : ℂ) ^ n) / s :=
          eq_div_of_mul_eq hs (by rw [mul_comm]; exact hrem_mul)
        rw [hbi, hrem]
        dsimp only [v₀, ddTransferFun]
        field_simp [hs, hsσ]
        ring
  have hdet : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (by rw [det_sub_ddCompanionMatrix_complex]; exact pow_ne_zero n hsσ)
  have hMinv : M⁻¹ *ᵥ b = v := by
    rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  rw [Matrix.sisoTransferFun_def]
  change (Complex.ofReal ∘ ddOutputVec n) ⬝ᵥ (M⁻¹ *ᵥ b) = v₀
  rw [hMinv, dotProduct, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [v, w]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun hv ↦ hj (Fin.ext hv)
    simp [hj0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The input vector `-(A_{n,\sigma})^{n+1} B_n` realizing the strictly proper part of the filter
transfer function $\frac{\sigma^n s^n}{(s + \sigma)^n} - \sigma^n$. -/
noncomputable def ddFilterInputVec (n : ℕ) (σ : ℝ) : Fin n → ℝ :=
  -(ddCompanionMatrix n σ ^ (n + 1)) *ᵥ ddInputVec n

/-- Definitional unfolding of `ddFilterInputVec`. -/
theorem ddFilterInputVec_def (n : ℕ) (σ : ℝ) :
    ddFilterInputVec n σ = -(ddCompanionMatrix n σ ^ (n + 1)) *ᵥ ddInputVec n := rfl

private lemma markovParam_ddCompanionMatrix (d : ℕ) {k : ℕ} (hk : k ≤ d + 1) (σ : ℝ) :
    Matrix.markovParam (ddCompanionMatrix (d + 1) σ)
      (ddInputVec (d + 1)) (ddOutputVec (d + 1)) k =
      if k = 0 then 1 else if k = d + 1 then -σ ^ (d + 1) else 0 := by
  let p : ℝ[X] := (Polynomial.X + Polynomial.C σ) ^ (d + 1)
  rw [ddOutputVec_eq_ddInputVec, ddCompanionMatrix_def, Matrix.markovParam_transpose,
    Matrix.markovParam_def, ddInputVec_eq_single]
  rcases hk.eq_or_lt with rfl | hk_lt
  · rw [ite_eq_right (Nat.succ_ne_zero d), ite_eq_left rfl, pow_succ', ← Matrix.mulVec_mulVec,
      Matrix.companion_pow_mulVec_single_zero d p (Nat.lt_succ_self d),
      show (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d from rfl,
      Matrix.companion_mulVec_single_last, dotProduct,
      Fintype.sum_eq_single 0 fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul],
      Pi.single_eq_same, one_mul, Fin.val_zero]
    simp [Polynomial.coeff_X_add_C_pow]
  · rw [Matrix.companion_pow_mulVec_single_zero d p hk_lt]
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hne : (⟨k, hk_lt⟩ : Fin (d + 1)) ≠ 0 := fun h ↦ hk0 (congrArg Fin.val h)
      rw [ite_eq_right hk0, ite_eq_right hk_lt.ne, dotProduct,
        Fintype.sum_eq_single 0 fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul],
        Pi.single_eq_same, one_mul, Pi.single_eq_of_ne hne.symm]

/-- **Recursive filter transfer-function identity**: for `n ≥ 1`, `s ≠ 0`, and `s + σ ≠ 0`,
the SISO transfer function of `(ddCompanionMatrix n σ, ddFilterInputVec n σ, ddOutputVec n)`
plus the feedthrough `σ ^ n` equals `σ ^ n * s ^ n / (s + σ) ^ n`. -/
theorem sisoTransferFun_ddCompanionMatrix_filter {n : ℕ} {σ : ℝ} {s : ℂ} (hn : 1 ≤ n)
    (hs : s ≠ 0) (hsσ : s + σ ≠ 0) :
    Matrix.sisoTransferFun ((ddCompanionMatrix n σ).map Complex.ofReal)
      (Complex.ofReal ∘ ddFilterInputVec n σ) (Complex.ofReal ∘ ddOutputVec n) s +
      (σ : ℂ) ^ n = (σ : ℂ) ^ n * s ^ n / (s + σ) ^ n := by
  let A : Matrix (Fin n) (Fin n) ℂ := (ddCompanionMatrix n σ).map Complex.ofReal
  let M : Matrix (Fin n) (Fin n) ℂ := s • (1 : Matrix (Fin n) (Fin n) ℂ) - A
  let e₀ : Fin n → ℂ := Complex.ofReal ∘ ddInputVec n
  let c₀ : Fin n → ℂ := Complex.ofReal ∘ ddOutputVec n
  let S : Matrix (Fin n) (Fin n) ℂ := ∑ k ∈ Finset.range (n + 1), s ^ (n - k) • A ^ k
  have hMS : M * S = s ^ (n + 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - A ^ (n + 1) := by
    have hmul_S : (s • (1 : Matrix (Fin n) (Fin n) ℂ)) * S =
        ∑ k ∈ Finset.range (n + 1), s ^ (n + 1 - k) • A ^ k := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← pow_succ', Nat.sub_add_comm hk_le]
    have hA_S : A * S = ∑ k ∈ Finset.range (n + 1), s ^ (n - k) • A ^ (k + 1) := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_smul, ← pow_succ']
    dsimp only [M]
    rw [Matrix.sub_mul, hmul_S, hA_S, Finset.sum_range_succ', Nat.sub_zero, pow_zero,
      Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, add_sub_assoc]
    have hmid : (∑ k ∈ Finset.range n, s ^ (n + 1 - (k + 1)) • A ^ (k + 1)) =
        ∑ k ∈ Finset.range n, s ^ (n - k) • A ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show n + 1 - (k + 1) = n - k by omega]
    rw [hmid]
    abel
  have hdet : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (by rw [det_sub_ddCompanionMatrix_complex]; exact pow_ne_zero n hsσ)
  have hS_eq : S = s ^ (n + 1) • M⁻¹ + M⁻¹ * (-(A ^ (n + 1))) := by
    have h := congrArg (M⁻¹ * ·) hMS
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, sub_eq_add_neg, ← Matrix.mul_neg] at h
    exact h
  have hb_filt : Complex.ofReal ∘ ddFilterInputVec n σ = (-(A ^ (n + 1))) *ᵥ e₀ := by
    ext i
    have hA_hom : A = (ddCompanionMatrix n σ).map Complex.ofRealHom := rfl
    have hmap_pow : A ^ (n + 1) = (ddCompanionMatrix n σ ^ (n + 1)).map Complex.ofRealHom := by
      rw [hA_hom]
      exact ((Complex.ofRealHom).mapMatrix.map_pow (ddCompanionMatrix n σ) (n + 1)).symm
    have hneg_pow :
        -(A ^ (n + 1)) = (-(ddCompanionMatrix n σ ^ (n + 1))).map Complex.ofRealHom := by
      rw [hmap_pow]
      ext p q
      simp
    simp only [Function.comp_apply, ddFilterInputVec_def, hneg_pow, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul, e₀]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hvec := congrArg (fun X ↦ c₀ ⬝ᵥ (X *ᵥ e₀)) hS_eq
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, ← hb_filt] at hvec
  have hlhs_sum : c₀ ⬝ᵥ (S *ᵥ e₀) =
      ∑ k ∈ Finset.range (n + 1),
        s ^ (n - k) * Matrix.markovParam A e₀ c₀ k := by
    dsimp only [S]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.markovParam_def]
  have hmarkov : ∀ k ∈ Finset.range (n + 1),
      Matrix.markovParam A e₀ c₀ k =
        if k = 0 then (1 : ℂ) else if k = n then -((σ : ℂ) ^ n) else 0 := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    have hmap : Matrix.markovParam A e₀ c₀ k =
        Complex.ofRealHom (Matrix.markovParam (ddCompanionMatrix (d + 1) σ)
          (ddInputVec (d + 1)) (ddOutputVec (d + 1)) k) :=
      Matrix.markovParam_map Complex.ofRealHom _ _ _ k
    rw [hmap, markovParam_ddCompanionMatrix d hk_le σ]
    split_ifs <;> simp
  have hsum_val : (∑ k ∈ Finset.range (n + 1), s ^ (n - k) * Matrix.markovParam A e₀ c₀ k) =
      s ^ n - (σ : ℂ) ^ n := by
    have hcongr :
        (∑ k ∈ Finset.range (n + 1), s ^ (n - k) * Matrix.markovParam A e₀ c₀ k) =
          ∑ k ∈ Finset.range (n + 1),
            s ^ (n - k) * (if k = 0 then (1 : ℂ) else if k = n then -((σ : ℂ) ^ n) else 0) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hmarkov k hk]
    rw [hcongr, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
      ite_eq_right (Nat.pos_iff_ne_zero.mp hn), ite_eq_left rfl]
    have hmid0 : (∑ x ∈ Finset.range (n - 1),
        s ^ (n - (x + 1)) *
          (if x + 1 = 0 then (1 : ℂ) else if x + 1 = n then -((σ : ℂ) ^ n) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxlt : x < n - 1 := Finset.mem_range.mp hx
      rw [ite_eq_right (Nat.succ_ne_zero x), ite_eq_right (by omega), mul_zero]
    have hrange : Finset.range n = Finset.range (n - 1 + 1) := by
      congr 1; omega
    rw [hrange, Finset.sum_range_succ', Nat.sub_zero, ite_eq_left rfl, mul_one, hmid0, zero_add]
    ring
  rw [hlhs_sum, hsum_val] at hvec
  have hG : c₀ ⬝ᵥ (M⁻¹ *ᵥ e₀) = ddTransferFun σ n s := by
    simpa only [Matrix.sisoTransferFun_def, A, M, e₀, c₀] using
      sisoTransferFun_ddCompanionMatrix hn hs hsσ
  have hGfilt : c₀ ⬝ᵥ (M⁻¹ *ᵥ (Complex.ofReal ∘ ddFilterInputVec n σ)) =
      Matrix.sisoTransferFun ((ddCompanionMatrix n σ).map Complex.ofReal)
        (Complex.ofReal ∘ ddFilterInputVec n σ) (Complex.ofReal ∘ ddOutputVec n) s := rfl
  rw [hG, hGfilt] at hvec
  have hsol : Matrix.sisoTransferFun ((ddCompanionMatrix n σ).map Complex.ofReal)
      (Complex.ofReal ∘ ddFilterInputVec n σ) (Complex.ofReal ∘ ddOutputVec n) s =
      s ^ n - (σ : ℂ) ^ n - s ^ (n + 1) * ddTransferFun σ n s := by
    linear_combination -hvec
  rw [hsol, ddTransferFun_def]
  field_simp [hs, hsσ]
  ring

end TransferFunctions

/-! ### 3. Continuous Lyapunov Matrix $P_n$ and Uniform Quadratic Bounds -/

section LyapunovMatrix

/-- The positive definite continuous Lyapunov matrix
$P_n = \int_0^\infty e^{v A_n^\top} e^{v A_n}\,dv$ solving $A_n^\top P_n + P_n A_n = -I$, where
$A_n = A_{n,1}$. -/
noncomputable def ddLyapunovMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.infiniteControllabilityGramian (ddCompanionMatrix n 1)ᵀ (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `ddLyapunovMatrix`. -/
theorem ddLyapunovMatrix_def (n : ℕ) :
    ddLyapunovMatrix n =
      Matrix.infiniteControllabilityGramian (ddCompanionMatrix n 1)ᵀ
        (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- `ddLyapunovMatrix n` is symmetric. -/
theorem isSymm_ddLyapunovMatrix (n : ℕ) : (ddLyapunovMatrix n).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian _ _

/-- `ddLyapunovMatrix n` is Hermitian (real symmetric). -/
theorem isHermitian_ddLyapunovMatrix (n : ℕ) : (ddLyapunovMatrix n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_ddLyapunovMatrix n

private lemma isControllable_one_self (n : ℕ) :
    ((ddCompanionMatrix n 1)ᵀ).IsControllable (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro v
  simpa only [Matrix.one_mulVec] using
    Matrix.mulVec_mem_reachableSubmodule (ddCompanionMatrix n 1)ᵀ (1 : Matrix (Fin n) (Fin n) ℝ) v

/-- `ddLyapunovMatrix n` is positive definite for every `n : ℕ`. -/
theorem posDef_ddLyapunovMatrix (n : ℕ) : (ddLyapunovMatrix n).PosDef := by
  rw [ddLyapunovMatrix_def]
  exact ((isHurwitzStable_ddCompanionMatrix
    zero_lt_one).transpose).posDef_infiniteControllabilityGramian
    (isControllable_one_self n)

/-- **Continuous Lyapunov equation** for $A_n = A_{n,1}$:
$A_n^\top P_n + P_n A_n = -I_n$. -/
theorem ddCompanionMatrix_lyapunov_eq (n : ℕ) :
    (ddCompanionMatrix n 1)ᵀ * ddLyapunovMatrix n +
      ddLyapunovMatrix n * ddCompanionMatrix n 1 = -1 := by
  rw [ddLyapunovMatrix_def]
  have h := ((isHurwitzStable_ddCompanionMatrix
    zero_lt_one).transpose).mul_infiniteControllabilityGramian_add_mul_transpose
    (1 : Matrix (Fin n) (Fin n) ℝ)
  simpa only [Matrix.transpose_transpose, Matrix.transpose_one, Matrix.mul_one] using h

/-- Uniform positive lower and upper quadratic bounds
$c_{\min} \|\xi\|_2^2 \le \xi^\top P_n \xi \le c_{\max} \|\xi\|_2^2$ on `EuclideanSpace ℝ (Fin n)`.
-/
theorem exists_quadratic_bounds_ddLyapunovMatrix (n : ℕ) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ 0 < c_max ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        c_min * ‖ξ‖ ^ 2 ≤ (ddLyapunovMatrix n).toQuadraticForm' ξ ∧
          (ddLyapunovMatrix n).toQuadraticForm' ξ ≤ c_max * ‖ξ‖ ^ 2 := by
  obtain ⟨c_min, c_max, hmin, hmax, hbounds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (fun _ : Unit ↦ ddLyapunovMatrix n)
      continuous_const (fun _ ↦ posDef_ddLyapunovMatrix n)
  exact ⟨c_min, c_max, hmin, hmax, fun ξ ↦ hbounds () ξ⟩

end LyapunovMatrix

/-! ### 4. Coordinate Scaling, Lyapunov Comparison, and Appendix Lemma 2 -/

section CoordinateScalingAndIOS

/-- Coordinate scaling $z_j = \sigma^{n - 1 - j} x_j$ mapping `Fin n → ℝ` to `Fin n → ℝ`. -/
def ddScaleVec (n : ℕ) (σ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ σ ^ (n - 1 - j.1) * x j

/-- Definitional unfolding of `ddScaleVec`. -/
theorem ddScaleVec_def (n : ℕ) (σ : ℝ) (x : Fin n → ℝ) :
    ddScaleVec n σ x = fun j ↦ σ ^ (n - 1 - j.1) * x j := rfl

/-- Entrywise evaluation of `ddScaleVec`. -/
@[simp, grind =]
lemma ddScaleVec_apply (n : ℕ) (σ : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    ddScaleVec n σ x j = σ ^ (n - 1 - j.1) * x j := rfl

/-- `ddScaleVec` sends `0` to `0`. -/
@[simp]
lemma ddScaleVec_zero (n : ℕ) (σ : ℝ) : ddScaleVec n σ 0 = 0 := by
  ext j; simp

/-- `ddScaleVec` is additive in the state vector. -/
lemma ddScaleVec_add (n : ℕ) (σ : ℝ) (x y : Fin n → ℝ) :
    ddScaleVec n σ (x + y) = ddScaleVec n σ x + ddScaleVec n σ y := by
  ext j; simp [mul_add]

/-- `ddScaleVec` commutes with scalar multiplication. -/
lemma ddScaleVec_smul (n : ℕ) (σ c : ℝ) (x : Fin n → ℝ) :
    ddScaleVec n σ (c • x) = c • ddScaleVec n σ x := by
  ext j; simp [mul_left_comm]

private def ddScaleVecCLM (n : ℕ) (σ : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  { toFun := ddScaleVec n σ
    map_add' := ddScaleVec_add n σ
    map_smul' := fun c x ↦ ddScaleVec_smul n σ c x
    cont := continuous_pi fun j ↦ continuous_const.mul (continuous_apply j) }

/-- **State-space scaling identity**: `ddScaleVec n σ` intertwines the dynamics
`A_{n,σ} x + u B_n` with `σ A_{n,1} z + σ^{n - 1} u B_n`. -/
theorem ddScaleVec_ddCompanionMatrix_mulVec_add (n : ℕ) (σ : ℝ) (x : Fin n → ℝ) (u : ℝ) :
    ddScaleVec n σ (ddCompanionMatrix n σ *ᵥ x + u • ddInputVec n) =
      σ • (ddCompanionMatrix n 1 *ᵥ ddScaleVec n σ x) + (σ ^ (n - 1) * u) • ddInputVec n := by
  ext i
  rw [ddScaleVec_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, ddCompanionMatrix_mulVec_apply, ddCompanionMatrix_mulVec_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hi : i.1 + 1 < n
  · rw [dite_eq_left hi, dite_eq_left hi, ddScaleVec_apply, ddInputVec_apply]
    have hpow : σ ^ (n - 1 - i.1) = σ * σ ^ (n - 1 - (i.1 + 1)) := by
      rw [← pow_succ', show n - 1 - (i.1 + 1) + 1 = n - 1 - i.1 by omega]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, Nat.sub_zero]
      have hpow0 : σ ^ (n - 1) = σ * σ ^ (n - 1 - (0 + 1)) := by
        simpa [hi0] using hpow
      rw [hpow0]
      ring
    · simp only [ite_eq_right hi0, mul_zero, add_zero]
      rw [hpow]
      ring
  · have hin : i.1 + 1 = n := by omega
    have hi_last : n - 1 - i.1 = 0 := by omega
    rw [dite_eq_right hi, dite_eq_right hi, hi_last, pow_zero, one_mul]
    have hsum :
        ∑ j : Fin n, (n.choose j.1 : ℝ) * σ ^ (n - j.1) * x j =
          σ * ∑ j : Fin n, (n.choose j.1 : ℝ) * 1 ^ (n - j.1) * ddScaleVec n σ x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, ddScaleVec_apply]
      have hpow : σ ^ (n - j.1) = σ * σ ^ (n - 1 - j.1) := by
        rw [← pow_succ', show n - 1 - j.1 + 1 = n - j.1 by omega]
      rw [hpow]
      ring
    rw [hsum, ddInputVec_apply]
    by_cases hi0 : i.1 = 0
    · have hn1 : n = 1 := by omega
      simp [hi0, hn1]
    · simp [hi0]

/-- Along any classical `HasDerivAt` solution of `x'(t) = A_{n,σ} x(t) + u(t) B_n` on `[0, ∞)`,
the scaled curve `z(t) = ddScaleVec n σ (x t)` solves
`z'(t) = σ • (A_{n,1} z(t)) + (σ^{n - 1} u(t)) • B_n` for all `t ≥ 0`. -/
theorem hasDerivAt_ddScaleVec_of_ode {n : ℕ} {σ : ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → ℝ}
    (hx : ∀ t ≥ 0, ∀ j,
      HasDerivAt (fun s ↦ x s j) ((ddCompanionMatrix n σ *ᵥ x t + u t • ddInputVec n) j) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ddScaleVec n σ (x s))
      (σ • (ddCompanionMatrix n 1 *ᵥ ddScaleVec n σ (x t)) +
        (σ ^ (n - 1) * u t) • ddInputVec n) t := by
  have hx_vec : HasDerivAt x (ddCompanionMatrix n σ *ᵥ x t + u t • ddInputVec n) t :=
    hasDerivAt_pi.mpr (hx t ht)
  have hcomp := (ddScaleVecCLM n σ).hasFDerivAt.comp_hasDerivAt t hx_vec
  refine hcomp.congr_deriv ?_
  exact ddScaleVec_ddCompanionMatrix_mulVec_add n σ (x t) (u t)

/-- Along any Carathéodory integral solution of `x' = A_{n,σ} x + u B_n` on `[0, t]`,
`z = ddScaleVec n σ ∘ x` satisfies the scaled integral equation on `[0, t]`. -/
theorem integralEq_ddScaleVec_of_ode {n : ℕ} {σ : ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hx_cont : ContinuousOn x (Icc 0 t)) (hu_int : IntervalIntegrable u volume 0 t)
    (hx_eq : ∀ r ∈ Icc 0 t, x r = x 0 + ∫ s in (0 : ℝ)..r,
      (ddCompanionMatrix n σ *ᵥ x s + u s • ddInputVec n)) :
    ∀ r ∈ Icc 0 t,
      ddScaleVec n σ (x r) = ddScaleVec n σ (x 0) +
        ∫ s in (0 : ℝ)..r,
          ((σ • ddCompanionMatrix n 1) *ᵥ ddScaleVec n σ (x s) +
            (σ ^ (n - 1) * u s) • ddInputVec n) := by
  intro r hr
  have hAx_int : IntervalIntegrable (fun s ↦ ddCompanionMatrix n σ *ᵥ x s) volume 0 r := by
    have hcont : ContinuousOn (fun s ↦ ddCompanionMatrix n σ *ᵥ x s) (uIcc 0 r) := by
      rw [uIcc_of_le hr.1]
      exact (ddCompanionMatrix n σ).mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        (hx_cont.mono (Icc_subset_Icc_right hr.2))
    exact hcont.intervalIntegrable
  have hu_r : IntervalIntegrable u volume 0 r :=
    hu_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hr.1 hr.2))
  have hbu_int : IntervalIntegrable (fun s ↦ u s • ddInputVec n) volume 0 r :=
    IntervalIntegrable.smul_continuousOn hu_r continuousOn_const
  have hcomm := (ddScaleVecCLM n σ).intervalIntegral_comp_comm (hAx_int.add hbu_int)
  have hlin : ddScaleVec n σ (x r) =
      ddScaleVec n σ (x 0) +
        (ddScaleVecCLM n σ) (∫ s in (0 : ℝ)..r,
          (ddCompanionMatrix n σ *ᵥ x s + u s • ddInputVec n)) := by
    conv_lhs => rw [hx_eq r hr]
    exact ddScaleVec_add n σ _ _
  rw [hlin, ← hcomm]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change ddScaleVec n σ (ddCompanionMatrix n σ *ᵥ x s + u s • ddInputVec n) = _
  rw [ddScaleVec_ddCompanionMatrix_mulVec_add n σ (x s) (u s), Matrix.smul_mulVec]

private lemma two_mul_dotProduct_ddLyapunovMatrix_ddCompanionMatrix_one (n : ℕ) (z : Fin n → ℝ) :
    2 * (z ⬝ᵥ ddLyapunovMatrix n *ᵥ (ddCompanionMatrix n 1 *ᵥ z)) = -(z ⬝ᵥ z) := by
  have hsymm : (ddLyapunovMatrix n)ᵀ = ddLyapunovMatrix n := (isSymm_ddLyapunovMatrix n).eq
  have h1 :
      z ⬝ᵥ ((ddCompanionMatrix n 1)ᵀ * ddLyapunovMatrix n) *ᵥ z =
        z ⬝ᵥ ddLyapunovMatrix n *ᵥ (ddCompanionMatrix n 1 *ᵥ z) := by
    calc z ⬝ᵥ ((ddCompanionMatrix n 1)ᵀ * ddLyapunovMatrix n) *ᵥ z
        = z ⬝ᵥ ((ddCompanionMatrix n 1)ᵀ *ᵥ (ddLyapunovMatrix n *ᵥ z)) := by
          rw [← Matrix.mulVec_mulVec]
      _ = (z ᵥ* (ddCompanionMatrix n 1)ᵀ) ⬝ᵥ (ddLyapunovMatrix n *ᵥ z) :=
          Matrix.dotProduct_mulVec _ _ _
      _ = (ddCompanionMatrix n 1 *ᵥ z) ⬝ᵥ (ddLyapunovMatrix n *ᵥ z) := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = (ddLyapunovMatrix n *ᵥ z) ⬝ᵥ (ddCompanionMatrix n 1 *ᵥ z) := dotProduct_comm _ _
      _ = (z ᵥ* ddLyapunovMatrix n) ⬝ᵥ (ddCompanionMatrix n 1 *ᵥ z) := by
          rw [← Matrix.mulVec_transpose, hsymm]
      _ = z ⬝ᵥ (ddLyapunovMatrix n *ᵥ (ddCompanionMatrix n 1 *ᵥ z)) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
  have h2 :
      z ⬝ᵥ (ddLyapunovMatrix n * ddCompanionMatrix n 1) *ᵥ z =
        z ⬝ᵥ ddLyapunovMatrix n *ᵥ (ddCompanionMatrix n 1 *ᵥ z) := by
    rw [← Matrix.mulVec_mulVec]
  have hsum :
      2 * (z ⬝ᵥ ddLyapunovMatrix n *ᵥ (ddCompanionMatrix n 1 *ᵥ z)) =
        z ⬝ᵥ ((ddCompanionMatrix n 1)ᵀ * ddLyapunovMatrix n +
          ddLyapunovMatrix n * ddCompanionMatrix n 1) *ᵥ z := by
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2, two_mul]
  rw [hsum, ddCompanionMatrix_lyapunov_eq, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]

/-- Time derivative of the quadratic Lyapunov function
$V_n(z(t)) = z(t)^\top P_n z(t)$ along a differentiable scaled trajectory $z'(t) = \sigma A_n z(t) +
\sigma^{n - 1} u(t) B_n$. -/
theorem hasDerivAt_dotProduct_ddLyapunovMatrix_mulVec {n : ℕ} {σ : ℝ} {z : ℝ → Fin n → ℝ}
    {u : ℝ → ℝ} {t : ℝ}
    (hz : HasDerivAt z (σ • (ddCompanionMatrix n 1 *ᵥ z t) + (σ ^ (n - 1) * u t) • ddInputVec n)
      t) :
    HasDerivAt (fun s ↦ z s ⬝ᵥ ddLyapunovMatrix n *ᵥ z s)
      (-σ * (z t ⬝ᵥ z t) +
        2 * σ ^ (n - 1) * u t * (ddInputVec n ⬝ᵥ ddLyapunovMatrix n *ᵥ z t)) t := by
  have hd :=
    (Matrix.hasDerivAt_half_dotProduct_mulVec (isHermitian_ddLyapunovMatrix n) hz).const_mul 2
  have hfun : (fun s ↦ 2 * ((1 / 2 : ℝ) * (z s ⬝ᵥ ddLyapunovMatrix n *ᵥ z s))) =
      fun s ↦ z s ⬝ᵥ ddLyapunovMatrix n *ᵥ z s := funext fun s ↦ by ring
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 :
      2 * (σ * (z t ⬝ᵥ ddLyapunovMatrix n *ᵥ (ddCompanionMatrix n 1 *ᵥ z t))) =
        -σ * (z t ⬝ᵥ z t) := by
    rw [mul_left_comm, two_mul_dotProduct_ddLyapunovMatrix_ddCompanionMatrix_one]
    ring
  have hsymm : (ddLyapunovMatrix n)ᵀ = ddLyapunovMatrix n := (isSymm_ddLyapunovMatrix n).eq
  have h2 :
      z t ⬝ᵥ ddLyapunovMatrix n *ᵥ ddInputVec n = ddInputVec n ⬝ᵥ ddLyapunovMatrix n *ᵥ z t := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  rw [mul_add, h1, h2]
  ring

private lemma norm_sq_toLp_eq_dotProduct {n : ℕ} (z : Fin n → ℝ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = z ⬝ᵥ z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [dotProduct, sq]

open scoped Matrix.Norms.L2Operator in
/-- **Uniform $\sigma$-independent exponential decay of the scaled semigroup**: for every `n : ℕ`,
there exist constants `K_n > 0` and `d_n > 0` independent of `σ > 0` such that
`‖NormedSpace.exp (r • (σ • ddCompanionMatrix n 1))‖ ≤ K_n * Real.exp (-d_n * σ * r)` for all
`r ≥ 0`. -/
theorem exists_l2_opNorm_exp_smul_ddCompanion_le (n : ℕ) :
    ∃ K_n d_n : ℝ, 0 < K_n ∧ 0 < d_n ∧
      ∀ {σ : ℝ}, 0 < σ → ∀ {r : ℝ}, 0 ≤ r →
        ‖NormedSpace.exp (r • (σ • ddCompanionMatrix n 1))‖ ≤ K_n * Real.exp (-d_n * σ * r) := by
  obtain ⟨c_min, c_max, hmin, hmax, hbounds⟩ := exists_quadratic_bounds_ddLyapunovMatrix n
  let K_n : ℝ := Real.sqrt (c_max / c_min)
  let d_n : ℝ := 1 / (2 * c_max)
  have hK : 0 < K_n := Real.sqrt_pos.mpr (div_pos hmax hmin)
  have hd : 0 < d_n := by positivity
  refine ⟨K_n, d_n, hK, hd, fun {σ} hσ {r} hr ↦ ?_⟩
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  let Aσ : Matrix (Fin n) (Fin n) ℝ := σ • ddCompanionMatrix n 1
  let w : ℝ → Fin n → ℝ := fun s ↦ NormedSpace.exp (s • Aσ) *ᵥ ξ.ofLp
  let V : ℝ → ℝ := fun s ↦ w s ⬝ᵥ ddLyapunovMatrix n *ᵥ w s
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (Aσ *ᵥ w s) s := fun s ↦ by
    simpa only [w, Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec Aσ ξ.ofLp s
  have hV_deriv : ∀ s : ℝ, HasDerivAt V (-σ * (w s ⬝ᵥ w s)) s := fun s ↦ by
    have hz : HasDerivAt w
        (σ • (ddCompanionMatrix n 1 *ᵥ w s) + (σ ^ (n - 1) * (0 : ℝ → ℝ) s) • ddInputVec n)
        s := by
      refine (hw_deriv s).congr_deriv ?_
      rw [Pi.zero_apply, mul_zero, zero_smul, add_zero, Matrix.smul_mulVec]
    simpa only [Pi.zero_apply, mul_zero, zero_mul, add_zero] using
      hasDerivAt_dotProduct_ddLyapunovMatrix_mulVec hz
  have hV_cont : ContinuousOn V (Ici 0) :=
    continuous_iff_continuousAt.mpr (fun s ↦ (hV_deriv s).continuousAt) |>.continuousOn
  have hV_low : ∀ s ∈ Ici (0 : ℝ), c_min * ‖WithLp.toLp 2 (w s)‖ ^ 2 ≤ V s := fun s _ ↦ by
    have hb := (hbounds (WithLp.toLp 2 (w s))).1
    rw [Matrix.toQuadraticForm'_apply] at hb
    exact hb
  have hV_up : ∀ s ∈ Ici (0 : ℝ), V s ≤ c_max * ‖WithLp.toLp 2 (w s)‖ ^ 2 := fun s _ ↦ by
    have hb := (hbounds (WithLp.toLp 2 (w s))).2
    rw [Matrix.toQuadraticForm'_apply] at hb
    exact hb
  have hV_dec : ∀ s ∈ Ici (0 : ℝ), (-σ * (w s ⬝ᵥ w s)) ≤ -σ * ‖WithLp.toLp 2 (w s)‖ ^ 2 :=
    fun s _ ↦ by rw [norm_sq_toLp_eq_dotProduct]
  have hdecay := ODE.quadraticLyapunov_exp_decay (E := EuclideanSpace ℝ (Fin n))
    (p := fun s ↦ WithLp.toLp 2 (w s)) (V := V) (V' := fun s ↦ -σ * (w s ⬝ᵥ w s))
    (a := 0) (c₁ := c_min) (c₂ := c_max) (c₃ := σ) hmin hmax hσ.le hV_cont
    (fun s _ ↦ (hV_deriv s).hasDerivWithinAt) hV_low hV_up hV_dec hr
  have hw0 : WithLp.toLp 2 (w 0) = ξ := by
    ext i
    simp [w]
  have hwr :
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (NormedSpace.exp (r • Aσ))).toContinuousLinearMap ξ) =
        WithLp.toLp 2 (w r) := by
    ext i
    rfl
  change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (NormedSpace.exp (r • Aσ))).toContinuousLinearMap ξ‖ ≤ _
  rw [hwr]
  refine hdecay.2.trans_eq ?_
  rw [hw0, sub_zero]
  dsimp only [K_n, d_n]
  rw [show -(σ / (2 * c_max)) * r = -(1 / (2 * c_max)) * σ * r by ring]
  ring

private lemma norm_ddScaleVec_le {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (ddScaleVec n σ x)‖ ≤ max 1 (σ ^ (n - 1)) * ‖WithLp.toLp 2 x‖ := by
  let M : ℝ := max 1 (σ ^ (n - 1))
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left 1 _)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, ddScaleVec_apply, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hle_M : σ ^ (n - 1 - j.1) ≤ M := by
    rcases le_total σ 1 with hσ1 | hσ1
    · exact (pow_le_one₀ hσ.le hσ1).trans (le_max_left 1 _)
    · exact (pow_le_pow_right₀ hσ1 (Nat.sub_le _ _)).trans (le_max_right 1 _)
  exact pow_le_pow_left₀ (pow_nonneg hσ.le _) hle_M 2

private lemma abs_output_le_exp_add_integral_ddCompanion_core {n : ℕ} (hn : 1 ≤ n) :
    ∃ d_n c_n : ℝ, 0 < d_n ∧ 0 < c_n ∧
      ∀ {σ : ℝ}, 0 < σ → ∃ b_nσ : ℝ, 0 < b_nσ ∧
        ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → ℝ) (t : ℝ),
          0 ≤ t →
          ContinuousOn x (Icc 0 t) →
          IntervalIntegrable u volume 0 t →
          (∀ r ∈ Icc 0 t, x r = x 0 + ∫ s in (0 : ℝ)..r,
            (ddCompanionMatrix n σ *ᵥ x s + u s • ddInputVec n)) →
          |ddOutputVec n ⬝ᵥ x t| ≤
            ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
              c_n * ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s| := by
  obtain ⟨K_n, d_n, hK, hd, hsemigroup⟩ := exists_l2_opNorm_exp_smul_ddCompanion_le n
  refine ⟨d_n, K_n, hd, hK, fun {σ} hσ ↦ ?_⟩
  let b_nσ : ℝ := max 1 (σ ^ (n - 1)) / σ ^ (n - 1) * K_n
  have hb : 0 < b_nσ := by
    have hm : 0 < max 1 (σ ^ (n - 1)) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    positivity
  refine ⟨b_nσ, hb, fun x u t ht hx_cont hu_int hx_eq ↦ ?_⟩
  let A₁ : Matrix (Fin n) (Fin n) ℝ := ddCompanionMatrix n 1
  let Aσ : Matrix (Fin n) (Fin n) ℝ := σ • A₁
  let z : ℝ → Fin n → ℝ := fun r ↦ ddScaleVec n σ (x r)
  let f : ℝ → Fin n → ℝ := fun s ↦ (σ ^ (n - 1) * u s) • ddInputVec n
  have hz_cont : ContinuousOn z (Icc 0 t) :=
    (ddScaleVecCLM n σ).continuous.comp_continuousOn hx_cont
  have hf_int : IntervalIntegrable f volume 0 t :=
    IntervalIntegrable.smul_continuousOn (hu_int.const_mul (σ ^ (n - 1))) continuousOn_const
  have hz_intEq := integralEq_ddScaleVec_of_ode hx_cont hu_int hx_eq
  have hvoc := Matrix.eq_linearVariationOfConstants_of_integralEq ht hz_cont hf_int hz_intEq
    t ⟨ht, le_rfl⟩
  rw [Matrix.linearVariationOfConstants_def, sub_zero] at hvoc
  let toEuclid : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
  have hvoc_euclid := congrArg toEuclid hvoc
  have hcomm_int :
      toEuclid (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Aσ) *ᵥ f s) =
        ∫ s in (0 : ℝ)..t, toEuclid (NormedSpace.exp ((t - s) • Aσ) *ᵥ f s) := by
    have hcont_exp : ContinuousOn (fun s : ℝ ↦ NormedSpace.exp ((t - s) • Aσ)) (uIcc 0 t) := by
      open scoped Matrix.Norms.L2Operator in
      let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
      open scoped Matrix.Norms.L2Operator in
      have hc : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • Aσ) :=
        NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
      exact hc.continuousOn
    have hint_voc : IntervalIntegrable
        (fun s ↦ NormedSpace.exp ((t - s) • Aσ) *ᵥ f s) volume 0 t := by
      have heq : (fun s ↦ NormedSpace.exp ((t - s) • Aσ) *ᵥ f s) =
          ∑ i : Fin n, ∑ j : Fin n,
            fun s ↦ (NormedSpace.exp ((t - s) • Aσ)) i j • Pi.single i (f s j) := by
        ext s i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [heq]
      refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
      refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
      have hMij : ContinuousOn (fun s ↦ (NormedSpace.exp ((t - s) • Aσ)) i j) (uIcc 0 t) := by
        have hcomp : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) :=
          (continuous_apply j).comp (continuous_apply i)
        exact hcomp.comp_continuousOn hcont_exp
      let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
        (LinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) j)
      exact IntervalIntegrable.continuousOn_smul
        ⟨L.integrable_comp hf_int.1, L.integrable_comp hf_int.2⟩ hMij
    exact (toEuclid.intervalIntegral_comp_comm hint_voc).symm
  rw [map_add, hcomm_int] at hvoc_euclid
  have hhom_norm :
      ‖toEuclid (NormedSpace.exp (t • Aσ) *ᵥ z 0)‖ ≤
        K_n * Real.exp (-d_n * σ * t) * ‖WithLp.toLp 2 (z 0)‖ := by
    open scoped Matrix.Norms.L2Operator in
    calc ‖toEuclid (NormedSpace.exp (t • Aσ) *ᵥ z 0)‖
        = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • Aσ))) (WithLp.toLp 2 (z 0))‖ := by
          rfl
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • Aσ))‖ *
            ‖WithLp.toLp 2 (z 0)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖NormedSpace.exp (t • Aσ)‖ * ‖WithLp.toLp 2 (z 0)‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ (K_n * Real.exp (-d_n * σ * t)) * ‖WithLp.toLp 2 (z 0)‖ :=
          mul_le_mul_of_nonneg_right (hsemigroup hσ ht) (norm_nonneg _)
  have he₀_norm : ‖WithLp.toLp 2 (ddInputVec n)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      simp [hj0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hint_pt : ∀ s ∈ Ioc 0 t,
      ‖toEuclid (NormedSpace.exp ((t - s) • Aσ) *ᵥ f s)‖ ≤
        (σ ^ (n - 1) * K_n) * (Real.exp (-d_n * σ * (t - s)) * |u s|) := by
    intro s hs
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have heq :
        toEuclid (NormedSpace.exp ((t - s) • Aσ) *ᵥ f s) =
          (σ ^ (n - 1) * u s) •
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • Aσ)))
              (WithLp.toLp 2 (ddInputVec n)) := by
      ext i
      simp [toEuclid, f, Matrix.mulVec_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hσ (n - 1))]
    open scoped Matrix.Norms.L2Operator in
    have hmat :
        ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • Aσ)))
            (WithLp.toLp 2 (ddInputVec n))‖ ≤
          K_n * Real.exp (-d_n * σ * (t - s)) := by
      calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • Aσ)))
              (WithLp.toLp 2 (ddInputVec n))‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • Aσ))‖ *
              ‖WithLp.toLp 2 (ddInputVec n)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖NormedSpace.exp ((t - s) • Aσ)‖ * 1 := by
            rw [Matrix.l2_opNorm_toEuclideanCLM, he₀_norm]
        _ ≤ (K_n * Real.exp (-d_n * σ * (t - s))) * 1 :=
            mul_le_mul_of_nonneg_right (hsemigroup hσ hts) zero_le_one
        _ = K_n * Real.exp (-d_n * σ * (t - s)) := mul_one _
    calc (σ ^ (n - 1) * |u s|) *
            ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • Aσ)))
              (WithLp.toLp 2 (ddInputVec n))‖
        ≤ (σ ^ (n - 1) * |u s|) * (K_n * Real.exp (-d_n * σ * (t - s))) :=
          mul_le_mul_of_nonneg_left hmat (by positivity)
      _ = (σ ^ (n - 1) * K_n) * (Real.exp (-d_n * σ * (t - s)) * |u s|) := by ring
  have hdom_int : IntervalIntegrable
      (fun s ↦ (σ ^ (n - 1) * K_n) * (Real.exp (-d_n * σ * (t - s)) * |u s|)) volume 0 t := by
    refine (IntervalIntegrable.continuousOn_mul (hu_int.norm) ?_).const_mul (σ ^ (n - 1) * K_n)
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hint_norm :
      ‖∫ s in (0 : ℝ)..t, toEuclid (NormedSpace.exp ((t - s) • Aσ) *ᵥ f s)‖ ≤
        (σ ^ (n - 1) * K_n) * ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s| := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le ht
      (ae_of_all _ hint_pt) hdom_int
    rwa [intervalIntegral.integral_const_mul] at h1
  have hz_norm :
      ‖WithLp.toLp 2 (z t)‖ ≤
        K_n * Real.exp (-d_n * σ * t) * ‖WithLp.toLp 2 (z 0)‖ +
          (σ ^ (n - 1) * K_n) * ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s| := by
    have hlhs : ‖WithLp.toLp 2 (z t)‖ = ‖toEuclid (z t)‖ := rfl
    rw [hlhs, hvoc_euclid]
    exact (norm_add_le _ _).trans (add_le_add hhom_norm hint_norm)
  have hσpow : 0 < σ ^ (n - 1) := pow_pos hσ (n - 1)
  have hy_z : σ ^ (n - 1) * |ddOutputVec n ⬝ᵥ x t| ≤ ‖WithLp.toLp 2 (z t)‖ := by
    rw [ddOutputVec_dotProduct_of_pos hn (x t)]
    have hz0 : z t ⟨0, hn⟩ = σ ^ (n - 1) * x t ⟨0, hn⟩ := by
      simp [z, ddScaleVec_apply]
    have hcoord := PiLp.norm_apply_le (WithLp.toLp 2 (z t)) ⟨0, hn⟩
    simpa [hz0, Real.norm_eq_abs, abs_mul, abs_of_pos hσ] using hcoord
  have hy_div :
      |ddOutputVec n ⬝ᵥ x t| ≤ ‖WithLp.toLp 2 (z t)‖ / σ ^ (n - 1) :=
    (le_div_iff₀' hσpow).mpr hy_z
  have hz0_le : ‖WithLp.toLp 2 (z 0)‖ ≤ max 1 (σ ^ (n - 1)) * ‖WithLp.toLp 2 (x 0)‖ :=
    norm_ddScaleVec_le hσ (x 0)
  calc |ddOutputVec n ⬝ᵥ x t|
      ≤ ‖WithLp.toLp 2 (z t)‖ / σ ^ (n - 1) := hy_div
    _ ≤ (K_n * Real.exp (-d_n * σ * t) * ‖WithLp.toLp 2 (z 0)‖ +
          (σ ^ (n - 1) * K_n) * ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s|) /
          σ ^ (n - 1) :=
        div_le_div_of_nonneg_right hz_norm hσpow.le
    _ ≤ (K_n * Real.exp (-d_n * σ * t) * (max 1 (σ ^ (n - 1)) * ‖WithLp.toLp 2 (x 0)‖) +
          (σ ^ (n - 1) * K_n) * ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s|) /
          σ ^ (n - 1) := by
        gcongr
    _ = ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
          K_n * ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s| := by
        dsimp only [b_nσ]
        field_simp [hσpow.ne']

/-- **Exponential convolution bound (Carathéodory integral solutions)**: for `n ≥ 1`, there exist
`d_n, c_n > 0` independent of `σ > 0`, and `b_{n,σ} > 0` for each `σ > 0`, such that every
Carathéodory solution of $x'(t) = A_{n,\sigma} x(t) + u(t) B_n$ satisfies
$|C_n x(t)| \le \|x(0)\|_2 b_{n,\sigma} e^{-d_n \sigma t} +
c_n \int_0^t e^{-d_n \sigma (t - s)} |u(s)|\,ds$. -/
theorem abs_output_le_exp_add_integral_ddCompanion_caratheodory {n : ℕ} (hn : 1 ≤ n) :
    ∃ d_n c_n : ℝ, 0 < d_n ∧ 0 < c_n ∧
      ∀ {σ : ℝ}, 0 < σ → ∃ b_nσ : ℝ, 0 < b_nσ ∧
        ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → ℝ),
          ContinuousOn x (Ici 0) →
          (∀ T > 0, IntervalIntegrable u volume 0 T) →
          (∀ t ≥ 0, x t = x 0 + ∫ s in (0 : ℝ)..t,
            (ddCompanionMatrix n σ *ᵥ x s + u s • ddInputVec n)) →
          ∀ t ≥ 0, |ddOutputVec n ⬝ᵥ x t| ≤
            ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
              c_n * ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s| := by
  obtain ⟨d_n, c_n, hd, hc, hcore⟩ := abs_output_le_exp_add_integral_ddCompanion_core hn
  refine ⟨d_n, c_n, hd, hc, fun {σ} hσ ↦ ?_⟩
  obtain ⟨b_nσ, hb, hbound⟩ := hcore hσ
  refine ⟨b_nσ, hb, fun x u hx_cont hu_int hx_eq t ht ↦ ?_⟩
  have hu_t : IntervalIntegrable u volume 0 t := by
    rcases ht.eq_or_lt with rfl | hpos
    · exact IntervalIntegrable.refl
    · exact hu_int t hpos
  exact hbound x u t ht (hx_cont.mono Icc_subset_Ici_self) hu_t
    (fun r hr ↦ hx_eq r hr.1)

private lemma caratheodory_of_hasDerivAt {n : ℕ} {σ : ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → ℝ}
    (hx : ∀ t ≥ 0, ∀ j,
      HasDerivAt (fun s ↦ x s j) ((ddCompanionMatrix n σ *ᵥ x t + u t • ddInputVec n) j) t)
    {t : ℝ} (hu_int : IntervalIntegrable u volume 0 t) :
    ContinuousOn x (Icc 0 t) ∧
      ∀ r ∈ Icc 0 t, x r = x 0 + ∫ s in (0 : ℝ)..r,
        (ddCompanionMatrix n σ *ᵥ x s + u s • ddInputVec n) := by
  have hx_cont : ContinuousOn x (Ici 0) :=
    continuousOn_pi.mpr fun j s hs ↦ (hx s hs j).continuousAt.continuousWithinAt
  have hx_icc : ContinuousOn x (Icc 0 t) := hx_cont.mono Icc_subset_Ici_self
  refine ⟨hx_icc, fun r hr ↦ ?_⟩
  have hAx_int : IntervalIntegrable (fun s ↦ ddCompanionMatrix n σ *ᵥ x s) volume 0 r := by
    have hcont : ContinuousOn (fun s ↦ ddCompanionMatrix n σ *ᵥ x s) (uIcc 0 r) := by
      rw [uIcc_of_le hr.1]
      exact (ddCompanionMatrix n σ).mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        (hx_icc.mono (Icc_subset_Icc_right hr.2))
    exact hcont.intervalIntegrable
  have hu_r : IntervalIntegrable u volume 0 r :=
    hu_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hr.1 hr.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_pi.mpr (hx s (Icc_subset_Ici_self (uIcc_of_le hr.1 ▸ hs))))
    (hAx_int.add (IntervalIntegrable.smul_continuousOn hu_r continuousOn_const))
  rw [hftc, add_sub_cancel]

/-- **Exponential convolution bound (classical `HasDerivAt` solutions)**: for `n ≥ 1`, there exist
`d_n, c_n > 0` independent of `σ > 0`, and `b_{n,σ} > 0` for each `σ > 0`, such that every
differentiable solution of $x'(t) = A_{n,\sigma} x(t) + u(t) B_n$ with locally interval-integrable
$u$ satisfies $|C_n x(t)| \le \|x(0)\|_2 b_{n,\sigma} e^{-d_n \sigma t} +
c_n \int_0^t e^{-d_n \sigma (t - s)} |u(s)|\,ds$. -/
theorem abs_output_le_exp_add_integral_ddCompanion {n : ℕ} (hn : 1 ≤ n) :
    ∃ d_n c_n : ℝ, 0 < d_n ∧ 0 < c_n ∧
      ∀ {σ : ℝ}, 0 < σ → ∃ b_nσ : ℝ, 0 < b_nσ ∧
        ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → ℝ),
          (∀ t ≥ 0, ∀ j, HasDerivAt (fun s ↦ x s j)
            ((ddCompanionMatrix n σ *ᵥ x t + u t • ddInputVec n) j) t) →
          (∀ T > 0, IntervalIntegrable u volume 0 T) →
          ∀ t ≥ 0, |ddOutputVec n ⬝ᵥ x t| ≤
            ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
              c_n * ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s| := by
  obtain ⟨d_n, c_n, hd, hc, hcore⟩ := abs_output_le_exp_add_integral_ddCompanion_core hn
  refine ⟨d_n, c_n, hd, hc, fun {σ} hσ ↦ ?_⟩
  obtain ⟨b_nσ, hb, hbound⟩ := hcore hσ
  refine ⟨b_nσ, hb, fun x u hx hu_int t ht ↦ ?_⟩
  have hu_t : IntervalIntegrable u volume 0 t := by
    rcases ht.eq_or_lt with rfl | hpos
    · exact IntervalIntegrable.refl
    · exact hu_int t hpos
  obtain ⟨hx_icc, hx_eq⟩ := caratheodory_of_hasDerivAt hx hu_t
  exact hbound x u t ht hx_icc hu_t hx_eq

private lemma integral_exp_abs_le_essSup {d_n σ t : ℝ} (hd : 0 < d_n) (hσ : 0 < σ)
    (ht : 0 ≤ t) {u : ℝ → ℝ} (hu_int : IntervalIntegrable u volume 0 t)
    (hu_top : eLpNormEssSup u (volume.restrict (Icc 0 t)) ≠ ⊤) :
    ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s| ≤
      (1 / (d_n * σ)) * (eLpNormEssSup u (volume.restrict (Icc 0 t))).toReal := by
  let M : ℝ := (eLpNormEssSup u (volume.restrict (Icc 0 t))).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hu_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t), |u s| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (Icc 0 t))] with s hs
    have hs_toReal := ENNReal.toReal_mono hu_top hs
    simpa only [toReal_eNorm, Real.norm_eq_abs] using hs_toReal
  have hle_ae :
      (fun s ↦ Real.exp (-d_n * σ * (t - s)) * |u s|) ≤ᵐ[volume.restrict (Icc 0 t)]
        fun s ↦ Real.exp (-d_n * σ * (t - s)) * M := by
    filter_upwards [hu_ae] with s hs
    exact mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)
  have hlhs_int :
      IntervalIntegrable (fun s ↦ Real.exp (-d_n * σ * (t - s)) * |u s|) volume 0 t :=
    IntervalIntegrable.continuousOn_mul hu_int.norm
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hrhs_int :
      IntervalIntegrable (fun s ↦ Real.exp (-d_n * σ * (t - s)) * M) volume 0 t :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const).intervalIntegrable 0 t
  have hmono := intervalIntegral.integral_mono_ae_restrict ht hlhs_int hrhs_int hle_ae
  have hexp_int :
      ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * M ≤ (1 / (d_n * σ)) * M := by
    have hdσ : 0 < d_n * σ := mul_pos hd hσ
    let F : ℝ → ℝ := fun s ↦ (1 / (d_n * σ)) * Real.exp (-d_n * σ * (t - s)) * M
    have hF_deriv : ∀ s ∈ uIcc 0 t,
        HasDerivAt F (Real.exp (-d_n * σ * (t - s)) * M) s := by
      intro s _
      have hlin : HasDerivAt (fun r : ℝ ↦ -(d_n * σ) * (t - r)) (d_n * σ) s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-(d_n * σ))
      have hexp := hlin.exp
      have heq : (fun r : ℝ ↦ Real.exp (-(d_n * σ) * (t - r))) =
          fun r ↦ Real.exp (-d_n * σ * (t - r)) := funext fun r ↦ by ring_nf
      rw [heq] at hexp
      refine ((hexp.const_mul (1 / (d_n * σ))).mul_const M).congr_deriv ?_
      field_simp [hdσ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hrhs_int]
    dsimp only [F]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hpos : 0 ≤ (1 / (d_n * σ)) * Real.exp (-d_n * σ * (t - 0)) * M := by positivity
    linarith
  exact hmono.trans hexp_int

private lemma intervalIntegrable_of_hasDerivAt_essSup_ne_top {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → ℝ}
    (hx : ∀ t ≥ 0, ∀ j,
      HasDerivAt (fun s ↦ x s j) ((ddCompanionMatrix n σ *ᵥ x t + u t • ddInputVec n) j) t)
    {t : ℝ} (ht : 0 ≤ t) (hu_top : eLpNormEssSup u (volume.restrict (Icc 0 t)) ≠ ⊤) :
    IntervalIntegrable u volume 0 t := by
  let j₀ : Fin n := ⟨0, hn⟩
  let μ := volume.restrict (Icc 0 t)
  have hx_cont : ContinuousOn x (Ici 0) :=
    continuousOn_pi.mpr fun j s hs ↦ (hx s hs j).continuousAt.continuousWithinAt
  have hu_eq : ∀ s ∈ Icc 0 t,
      u s = deriv (fun r ↦ x r j₀) s - (ddCompanionMatrix n σ *ᵥ x s) j₀ := by
    intro s hs
    have hd := (hx s hs.1 j₀).deriv
    have hdd0 : ddInputVec n j₀ = 1 := by simp [j₀]
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdd0, mul_one] at hd
    linarith
  have hderiv_meas : AEStronglyMeasurable (deriv (fun r ↦ x r j₀)) μ :=
    (measurable_deriv _).stronglyMeasurable.aestronglyMeasurable
  have hAx_cont : ContinuousOn (fun s ↦ (ddCompanionMatrix n σ *ᵥ x s) j₀) (Icc 0 t) :=
    ((continuous_apply j₀).comp
      ((ddCompanionMatrix n σ).mulVecLin.toContinuousLinearMap.continuous)).comp_continuousOn
      (hx_cont.mono Icc_subset_Ici_self)
  have hu_meas : AEStronglyMeasurable u μ := by
    refine (hderiv_meas.sub (hAx_cont.aestronglyMeasurable measurableSet_Icc)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hu_eq s hs).symm
  let M : ℝ := (eLpNormEssSup u μ).toReal
  have hu_ae : ∀ᵐ s ∂μ, ‖u s‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := μ)] with s hs
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hu_top hs
  have hint_on : IntegrableOn u (Icc 0 t) volume :=
    Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M)) hu_meas hu_ae
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hint_on

/-- **Input-to-output stability (IOS) bound (classical `HasDerivAt` solutions)**: for every
`n ≥ 1`, there exist constants `d_n, a_n > 0` (independent of `σ > 0`), and for each `σ > 0` a
constant `b_{n,σ} > 0`, such that every differentiable solution of
$x'(t) = A_{n,\sigma} x(t) + u(t) B_n$ with finite essential supremum of $u$ on $[0, t]$ satisfies
$|C_n x(t)| \le \|x(0)\|_2 b_{n,\sigma} e^{-d_n \sigma t} +
\frac{a_n}{\sigma} \|u\|_{L^\infty([0,t])}$. -/
theorem exists_ios_bound_ddCompanion :
    ∀ n ≥ 1, ∃ d_n a_n : ℝ, 0 < d_n ∧ 0 < a_n ∧
      ∀ σ > 0, ∃ b_nσ > 0,
        ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → ℝ),
          (∀ t ≥ 0, ∀ j, HasDerivAt (fun s ↦ x s j)
            ((ddCompanionMatrix n σ *ᵥ x t + u t • ddInputVec n) j) t) →
          ∀ t ≥ 0,
            eLpNormEssSup u (volume.restrict (Icc 0 t)) ≠ ⊤ →
            |ddOutputVec n ⬝ᵥ x t| ≤
              ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
                (a_n / σ) * (eLpNormEssSup u (volume.restrict (Icc 0 t))).toReal := by
  intro n hn
  obtain ⟨d_n, c_n, hd, hc, hcore⟩ := abs_output_le_exp_add_integral_ddCompanion_core hn
  refine ⟨d_n, c_n / d_n, hd, div_pos hc hd, fun σ hσ ↦ ?_⟩
  obtain ⟨b_nσ, hb, hbound⟩ := hcore hσ
  refine ⟨b_nσ, hb, fun x u hx t ht hu_top ↦ ?_⟩
  have hu_t : IntervalIntegrable u volume 0 t :=
    intervalIntegrable_of_hasDerivAt_essSup_ne_top hn hx ht hu_top
  obtain ⟨hx_icc, hx_eq⟩ := caratheodory_of_hasDerivAt hx hu_t
  have hconv := hbound x u t ht hx_icc hu_t hx_eq
  have hint_le := integral_exp_abs_le_essSup hd hσ ht hu_t hu_top
  calc |ddOutputVec n ⬝ᵥ x t|
      ≤ ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
          c_n * ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s| := hconv
    _ ≤ ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
          c_n * ((1 / (d_n * σ)) * (eLpNormEssSup u (volume.restrict (Icc 0 t))).toReal) := by
        gcongr
    _ = ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
          (c_n / d_n / σ) * (eLpNormEssSup u (volume.restrict (Icc 0 t))).toReal := by
        ring

/-- **Input-to-output stability (IOS) bound (Carathéodory integral solutions)**: for every `n ≥ 1`,
there exist constants `d_n, a_n > 0` (independent of `σ > 0`), and for each `σ > 0` a constant
`b_{n,σ} > 0`, such that every Carathéodory solution of $x'(t) = A_{n,\sigma} x(t) + u(t) B_n$
satisfies $|C_n x(t)| \le \|x(0)\|_2 b_{n,\sigma} e^{-d_n \sigma t} +
\frac{a_n}{\sigma} \|u\|_{L^\infty([0,t])}$. -/
theorem exists_ios_bound_ddCompanion_caratheodory :
    ∀ n ≥ 1, ∃ d_n a_n : ℝ, 0 < d_n ∧ 0 < a_n ∧
      ∀ σ > 0, ∃ b_nσ > 0,
        ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → ℝ),
          ContinuousOn x (Ici 0) →
          (∀ T > 0, IntervalIntegrable u volume 0 T) →
          (∀ t ≥ 0, x t = x 0 + ∫ s in (0 : ℝ)..t,
            (ddCompanionMatrix n σ *ᵥ x s + u s • ddInputVec n)) →
          ∀ t ≥ 0,
            eLpNormEssSup u (volume.restrict (Icc 0 t)) ≠ ⊤ →
            |ddOutputVec n ⬝ᵥ x t| ≤
              ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
                (a_n / σ) * (eLpNormEssSup u (volume.restrict (Icc 0 t))).toReal := by
  intro n hn
  obtain ⟨d_n, c_n, hd, hc, hcore⟩ := abs_output_le_exp_add_integral_ddCompanion_core hn
  refine ⟨d_n, c_n / d_n, hd, div_pos hc hd, fun σ hσ ↦ ?_⟩
  obtain ⟨b_nσ, hb, hbound⟩ := hcore hσ
  refine ⟨b_nσ, hb, fun x u hx_cont hu_int hx_eq t ht hu_top ↦ ?_⟩
  have hu_t : IntervalIntegrable u volume 0 t := by
    rcases ht.eq_or_lt with rfl | hpos
    · exact IntervalIntegrable.refl
    · exact hu_int t hpos
  have hconv := hbound x u t ht (hx_cont.mono Icc_subset_Ici_self) hu_t (fun r hr ↦ hx_eq r hr.1)
  have hint_le := integral_exp_abs_le_essSup hd hσ ht hu_t hu_top
  calc |ddOutputVec n ⬝ᵥ x t|
      ≤ ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
          c_n * ∫ s in (0 : ℝ)..t, Real.exp (-d_n * σ * (t - s)) * |u s| := hconv
    _ ≤ ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
          c_n * ((1 / (d_n * σ)) * (eLpNormEssSup u (volume.restrict (Icc 0 t))).toReal) := by
        gcongr
    _ = ‖WithLp.toLp 2 (x 0)‖ * b_nσ * Real.exp (-d_n * σ * t) +
          (c_n / d_n / σ) * (eLpNormEssSup u (volume.restrict (Icc 0 t))).toReal := by
        ring

end CoordinateScalingAndIOS

end Papers.arxiv_2403_19088
