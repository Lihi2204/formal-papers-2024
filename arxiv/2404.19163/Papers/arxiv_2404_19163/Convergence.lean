module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adela Habib, Joshua Finkelstein, Anders M.
   N. Niklasson, "Efficient Mixed-Precision Matrix Factorization of the Inverse Overlap Matrix
   in Electronic Structure Calculations with AI-Hardware and GPUs", arXiv:2404.19163 (v1),
   https://arxiv.org/abs/2404.19163. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2404_19163.Congruence
public import Papers.arxiv_2404_19163.PolynomialIteration

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Submultiplicative Stopping Bounds, Cubic Convergence, and Practical Algorithms

Formalization of Section 3 (`\label{sec:algorithm}`, Eq. (169), Algorithm 1, and Table 1
`tab:methods`) and Section 4 (`\label{sec:stopping}`, Eqs. `eq:norm2`–`eq:stopL2`, Algorithms 2–3,
and Section 4.2 precision refinement) of Adela Habib, Joshua Finkelstein, and Anders M. N.
Niklasson, *"Efficient Mixed-Precision Matrix Factorization of the Inverse Overlap Matrix in
Electronic Structure Calculations with AI-Hardware and GPUs"* (`arXiv:2404.19163v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_19163.norm_iterX_succ_sub_one_le`,
  `Papers.arxiv_2404_19163.stopping_ratio_le`,
  `Papers.arxiv_2404_19163.stopping_ratio_lt_one`,
  `Papers.arxiv_2404_19163.norm_iterX_succ_sub_one_le_cube`,
  `Papers.arxiv_2404_19163.norm_iterX_succ_sub_one_lt_cube`:
  submultiplicative residual norm bounds and parameter-free cubic stopping ratio
  $\|X_{k+1} - I\| / \|X_k - I\|^3 < 1$ when $\|X_k - I\| < 1$.
- `Papers.arxiv_2404_19163.frobenius_stopping_ratio_lt_one`,
  `Papers.arxiv_2404_19163.l2Op_stopping_ratio_lt_one`:
  specializations of the stopping ratio bound to the Frobenius norm $\|\cdot\|_{\mathrm{F}}$ and
  the spectral / operator $2$-norm $\|\cdot\|_2$.
- `Papers.arxiv_2404_19163.norm_iterX_sub_one_le_pow_three_pow`,
  `Papers.arxiv_2404_19163.tendsto_iterX_one`,
  `Papers.arxiv_2404_19163.exists_tendsto_iterZ`,
  `Papers.arxiv_2404_19163.exists_tendsto_iterZ_of_isUnit`:
  super-exponential decay $\|X_k - I\| \le \|X_0 - I\|^{3^k}$, convergence $X_k \to I$, and
  convergence $Z_k \to Z$ to an inverse overlap factor $Z^{\mathsf{T}} S Z = I$ whenever
  $\|X_0 - I\| < 1$.
- `Papers.arxiv_2404_19163.PrecisionScheme`,
  `Papers.arxiv_2404_19163.PrecisionScheme.usesRefinement`,
  `Papers.arxiv_2404_19163.PrecisionScheme.usesThreeTermSplitting`,
  `Papers.arxiv_2404_19163.PrecisionScheme.matmulsPerStep`:
  classification of the seven precision schemes in Table 1 (`tab:methods`).
- `Papers.arxiv_2404_19163.runAlgTol`,
  `Papers.arxiv_2404_19163.runAlgStopping`,
  `Papers.arxiv_2404_19163.runAlgStoppingRefine`,
  `Papers.arxiv_2404_19163.runAlgStopping_exact_eq_iterZ`,
  `Papers.arxiv_2404_19163.refinement_step_cubic_bound`:
  exact-arithmetic models of Algorithms 1–3, non-triggering of the parameter-free stopping
  criterion in exact arithmetic when $\|X_0 - I\|_{\mathrm{F}} < 1$, and cubic error reduction
  of the high-precision refinement step.

## Source correspondence

- Section 3, Eq. (169) (`main.tex`, lines 169–170): `norm_iterX_sub_one_le_pow_three_pow`,
  `tendsto_iterX_one`, `exists_tendsto_iterZ`, `exists_tendsto_iterZ_of_isUnit`.
- Section 3, Algorithm 1: `runAlgTol`.
- Section 3, Table 1 (`\label{tab:methods}`, `main.tex`, lines 272–290, and line 269):
  `PrecisionScheme`, `PrecisionScheme.usesRefinement`,
  `PrecisionScheme.usesThreeTermSplitting`, `PrecisionScheme.matmulsPerStep`.
- Section 4.1 (`\label{sec:stopping}`, Eqs. `eq:norm2`–`eq:stopL2`, lines 322–337):
  `norm_iterX_succ_sub_one_le`, `stopping_ratio_le`, `stopping_ratio_lt_one`,
  `norm_iterX_succ_sub_one_le_cube`, `norm_iterX_succ_sub_one_lt_cube`,
  `frobenius_stopping_ratio_lt_one`, `l2Op_stopping_ratio_lt_one`.
- Section 4.1, Algorithm 2: `runAlgStopping`,
  `runAlgStopping_exact_eq_iterZ`.
- Section 4.2, Algorithm 3:
  `runAlgStoppingRefine`, `refinement_step_cubic_bound`.

## Formalization Notes

None. Section 4, Section 3 Eq. (169), Algorithms 1–3, and Table 1
(`tab:methods`) are mathematically sound as formalized; in Eq. `eq:norm condition` (line 328),
the denominator is printed with a doubled left bar $\||X_n - I\|^3$, denoting $\|X_n - I\|^3$.
-/

public section

namespace Papers.arxiv_2404_19163

open scoped Matrix

/-! ### 1. Submultiplicative Norm Bounds and Stopping Ratio -/

section SubmultiplicativeBounds

variable {n : Type*} [Fintype n] [DecidableEq n]
  [instNR : NormedRing (Matrix n n ℝ)] [NormSMulClass ℝ (Matrix n n ℝ)]

omit [NormSMulClass ℝ (Matrix n n ℝ)] in
private lemma matrix_norm_add_le (hRing : instNR.toRing = Matrix.instRing)
    (A B : Matrix n n ℝ) :
    ‖A + B‖ ≤ ‖A‖ + ‖B‖ := by
  have h := norm_add_le (E := Matrix n n ℝ) A B
  have hr : instNR.toAddCommGroup.toAdd = Matrix.instRing.toAddCommGroup.toAdd :=
    congrArg (fun r : Ring (Matrix n n ℝ) ↦ r.toAddCommGroup.toAdd) hRing
  have heq :
      @HAdd.hAdd (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ)
        (@instHAdd (Matrix n n ℝ) instNR.toAddCommGroup.toAdd) A B = A + B :=
    congrArg (fun a : Add (Matrix n n ℝ) ↦ @HAdd.hAdd _ _ _ (@instHAdd _ a) A B) hr
  rwa [heq] at h

omit [NormSMulClass ℝ (Matrix n n ℝ)] in
private lemma matrix_norm_mul_le (hRing : instNR.toRing = Matrix.instRing)
    (A B : Matrix n n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have h := instNR.norm_mul_le A B
  have hr : instNR.toSemiring.toMul = Matrix.instRing.toSemiring.toMul :=
    congrArg (fun r : Ring (Matrix n n ℝ) ↦ r.toSemiring.toMul) hRing
  have heq :
      @HMul.hMul (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ)
        (@instHMul (Matrix n n ℝ) instNR.toSemiring.toMul) A B = A * B :=
    congrArg (fun m : Mul (Matrix n n ℝ) ↦ @HMul.hMul _ _ _ (@instHMul _ m) A B) hr
  rwa [heq] at h

omit [NormSMulClass ℝ (Matrix n n ℝ)] in
private lemma matrix_norm_pow_le (hRing : instNR.toRing = Matrix.instRing)
    (δ : Matrix n n ℝ) :
    ‖δ ^ 3‖ ≤ ‖δ‖ ^ 3 ∧ ‖δ ^ 4‖ ≤ ‖δ‖ ^ 4 ∧ ‖δ ^ 5‖ ≤ ‖δ‖ ^ 5 := by
  have h0 : 0 ≤ ‖δ‖ := norm_nonneg δ
  have h2 : ‖δ ^ 2‖ ≤ ‖δ‖ ^ 2 := by
    rw [sq, sq]
    exact matrix_norm_mul_le hRing δ δ
  have h3 : ‖δ ^ 3‖ ≤ ‖δ‖ ^ 3 := by
    calc ‖δ ^ 3‖ = ‖δ ^ 2 * δ‖ := by rw [pow_succ]
      _ ≤ ‖δ ^ 2‖ * ‖δ‖ := matrix_norm_mul_le hRing (δ ^ 2) δ
      _ ≤ ‖δ‖ ^ 2 * ‖δ‖ := mul_le_mul_of_nonneg_right h2 h0
      _ = ‖δ‖ ^ 3 := by ring
  have h4 : ‖δ ^ 4‖ ≤ ‖δ‖ ^ 4 := by
    calc ‖δ ^ 4‖ = ‖δ ^ 3 * δ‖ := by rw [pow_succ]
      _ ≤ ‖δ ^ 3‖ * ‖δ‖ := matrix_norm_mul_le hRing (δ ^ 3) δ
      _ ≤ ‖δ‖ ^ 3 * ‖δ‖ := mul_le_mul_of_nonneg_right h3 h0
      _ = ‖δ‖ ^ 4 := by ring
  have h5 : ‖δ ^ 5‖ ≤ ‖δ‖ ^ 5 := by
    calc ‖δ ^ 5‖ = ‖δ ^ 4 * δ‖ := by rw [pow_succ]
      _ ≤ ‖δ ^ 4‖ * ‖δ‖ := matrix_norm_mul_le hRing (δ ^ 4) δ
      _ ≤ ‖δ‖ ^ 4 * ‖δ‖ := mul_le_mul_of_nonneg_right h4 h0
      _ = ‖δ‖ ^ 5 := by ring
  exact ⟨h3, h4, h5⟩

/-- Submultiplicative residual norm bound (Section 4.1, Eq. `eq:norm2` of `arXiv:2404.19163v1`):
when $S$ is symmetric, letting $\delta_k = X_k - I$,
$$\|X_{k+1} - I\| \le \frac{5}{8}\|\delta_k\|^3 + \frac{15}{64}\|\delta_k\|^4 +
\frac{9}{64}\|\delta_k\|^5.$$ -/
theorem norm_iterX_succ_sub_one_le {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) (k : ℕ)
    (hRing : instNR.toRing = Matrix.instRing := by rfl) :
    let δ := iterX S Z₀ k - 1
    ‖iterX S Z₀ (k + 1) - 1‖ ≤
      (5 / 8 : ℝ) * ‖δ‖ ^ 3 + (15 / 64 : ℝ) * ‖δ‖ ^ 4 + (9 / 64 : ℝ) * ‖δ‖ ^ 5 := by
  intro δ
  have hrec := iterX_succ_sub_one (Z₀ := Z₀) hS k
  dsimp only at hrec
  change ‖iterX S Z₀ (k + 1) - 1‖ ≤
    (5 / 8 : ℝ) * ‖δ‖ ^ 3 + (15 / 64 : ℝ) * ‖δ‖ ^ 4 + (9 / 64 : ℝ) * ‖δ‖ ^ 5
  rw [hrec]
  have htri1 :
      ‖(5 / 8 : ℝ) • (δ ^ 3) + (-15 / 64 : ℝ) • (δ ^ 4) + (9 / 64 : ℝ) • (δ ^ 5)‖ ≤
        ‖(5 / 8 : ℝ) • (δ ^ 3) + (-15 / 64 : ℝ) • (δ ^ 4)‖ + ‖(9 / 64 : ℝ) • (δ ^ 5)‖ :=
    matrix_norm_add_le hRing _ _
  have htri2 :
      ‖(5 / 8 : ℝ) • (δ ^ 3) + (-15 / 64 : ℝ) • (δ ^ 4)‖ ≤
        ‖(5 / 8 : ℝ) • (δ ^ 3)‖ + ‖(-15 / 64 : ℝ) • (δ ^ 4)‖ :=
    matrix_norm_add_le hRing _ _
  have hs3 : ‖(5 / 8 : ℝ) • (δ ^ 3)‖ = (5 / 8 : ℝ) * ‖δ ^ 3‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hs4 : ‖(-15 / 64 : ℝ) • (δ ^ 4)‖ = (15 / 64 : ℝ) * ‖δ ^ 4‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num)]
    norm_num
  have hs5 : ‖(9 / 64 : ℝ) • (δ ^ 5)‖ = (9 / 64 : ℝ) * ‖δ ^ 5‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  obtain ⟨hp3, hp4, hp5⟩ := matrix_norm_pow_le hRing δ
  nlinarith

/-- Upper bound on the successive residual ratio (Section 4.1, Eq. `eq:norm condition` of
`arXiv:2404.19163v1`): when $S$ is symmetric and $\|X_k - I\| > 0$,
$$\frac{\|X_{k+1} - I\|}{\|X_k - I\|^3} \le
\frac{5}{8} + \frac{15}{64}\|X_k - I\| + \frac{9}{64}\|X_k - I\|^2.$$ -/
theorem stopping_ratio_le {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) {k : ℕ}
    (hpos : 0 < ‖iterX S Z₀ k - 1‖)
    (hRing : instNR.toRing = Matrix.instRing := by rfl) :
    ‖iterX S Z₀ (k + 1) - 1‖ / ‖iterX S Z₀ k - 1‖ ^ 3 ≤
      5 / 8 + (15 / 64 : ℝ) * ‖iterX S Z₀ k - 1‖ +
        (9 / 64 : ℝ) * ‖iterX S Z₀ k - 1‖ ^ 2 := by
  have hden : 0 < ‖iterX S Z₀ k - 1‖ ^ 3 := pow_pos hpos 3
  rw [div_le_iff₀ hden]
  have hnorm := norm_iterX_succ_sub_one_le (Z₀ := Z₀) hS k hRing
  dsimp only at hnorm
  calc ‖iterX S Z₀ (k + 1) - 1‖
      ≤ (5 / 8 : ℝ) * ‖iterX S Z₀ k - 1‖ ^ 3 +
          (15 / 64 : ℝ) * ‖iterX S Z₀ k - 1‖ ^ 4 +
          (9 / 64 : ℝ) * ‖iterX S Z₀ k - 1‖ ^ 5 := hnorm
    _ = (5 / 8 + (15 / 64 : ℝ) * ‖iterX S Z₀ k - 1‖ +
          (9 / 64 : ℝ) * ‖iterX S Z₀ k - 1‖ ^ 2) *
          ‖iterX S Z₀ k - 1‖ ^ 3 := by ring

/-- Strict stopping-ratio inequality (Section 4.1, Eq. `eq:stopL2` of `arXiv:2404.19163v1`):
when $S$ is symmetric and $0 < \|X_k - I\| < 1$,
$$\frac{\|X_{k+1} - I\|}{\|X_k - I\|^3} < 1.$$ -/
theorem stopping_ratio_lt_one {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) {k : ℕ}
    (hpos : 0 < ‖iterX S Z₀ k - 1‖) (hlt : ‖iterX S Z₀ k - 1‖ < 1)
    (hRing : instNR.toRing = Matrix.instRing := by rfl) :
    ‖iterX S Z₀ (k + 1) - 1‖ / ‖iterX S Z₀ k - 1‖ ^ 3 < 1 := by
  have hrat := stopping_ratio_le (Z₀ := Z₀) hS hpos hRing
  set r := ‖iterX S Z₀ k - 1‖
  have hr2 : r ^ 2 < 1 := by nlinarith
  nlinarith

/-- One-step cubic contraction inequality: when $S$ is symmetric and $\|X_k - I\| \le 1$,
$$\|X_{k+1} - I\| \le \|X_k - I\|^3.$$ -/
theorem norm_iterX_succ_sub_one_le_cube {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) {k : ℕ}
    (hle : ‖iterX S Z₀ k - 1‖ ≤ 1)
    (hRing : instNR.toRing = Matrix.instRing := by rfl) :
    ‖iterX S Z₀ (k + 1) - 1‖ ≤ ‖iterX S Z₀ k - 1‖ ^ 3 := by
  have hnorm := norm_iterX_succ_sub_one_le (Z₀ := Z₀) hS k hRing
  dsimp only at hnorm
  set r := ‖iterX S Z₀ k - 1‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0 3
  have hr4 : r ^ 4 ≤ r ^ 3 := by
    calc r ^ 4 = r ^ 3 * r := by ring
      _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left hle hr3
      _ = r ^ 3 := mul_one _
  have hr5 : r ^ 5 ≤ r ^ 3 := by
    calc r ^ 5 = (r ^ 3 * r) * r := by ring
      _ ≤ r ^ 3 * r := mul_le_mul_of_nonneg_right hr4 hr0
      _ ≤ r ^ 3 := by nlinarith
  nlinarith

/-- Strict one-step cubic contraction inequality: when $S$ is symmetric and $0 < \|X_k - I\| < 1$,
$$\|X_{k+1} - I\| < \|X_k - I\|^3.$$ -/
theorem norm_iterX_succ_sub_one_lt_cube {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) {k : ℕ}
    (hpos : 0 < ‖iterX S Z₀ k - 1‖) (hlt : ‖iterX S Z₀ k - 1‖ < 1)
    (hRing : instNR.toRing = Matrix.instRing := by rfl) :
    ‖iterX S Z₀ (k + 1) - 1‖ < ‖iterX S Z₀ k - 1‖ ^ 3 := by
  have hden : 0 < ‖iterX S Z₀ k - 1‖ ^ 3 := pow_pos hpos 3
  exact (div_lt_one hden).mp (stopping_ratio_lt_one hS hpos hlt hRing)

end SubmultiplicativeBounds

section NormSpecializations

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
/-- Specialization of `stopping_ratio_lt_one` to the Frobenius matrix norm $\|\cdot\|_{\mathrm{F}}$
(Section 4.1, Eq. `eq:stopL2` and line 341 of `arXiv:2404.19163v1`). -/
theorem frobenius_stopping_ratio_lt_one {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) {k : ℕ}
    (hpos : 0 < ‖iterX S Z₀ k - 1‖) (hlt : ‖iterX S Z₀ k - 1‖ < 1) :
    ‖iterX S Z₀ (k + 1) - 1‖ / ‖iterX S Z₀ k - 1‖ ^ 3 < 1 :=
  stopping_ratio_lt_one hS hpos hlt

open scoped Matrix.Norms.L2Operator in
/-- Specialization of `stopping_ratio_lt_one` to the spectral / operator $2$-norm $\|\cdot\|_2$
(Section 3, Eq. (169) and Section 4.1, Eq. `eq:stopL2` of `arXiv:2404.19163v1`). -/
theorem l2Op_stopping_ratio_lt_one {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm) {k : ℕ}
    (hpos : 0 < ‖iterX S Z₀ k - 1‖) (hlt : ‖iterX S Z₀ k - 1‖ < 1) :
    ‖iterX S Z₀ (k + 1) - 1‖ / ‖iterX S Z₀ k - 1‖ ^ 3 < 1 :=
  stopping_ratio_lt_one hS hpos hlt

end NormSpecializations

/-! ### 2. Super-Exponential Cubic Convergence and Limit Inverse Overlap Factor -/

section CubicConvergence

private def NMat (n : Type*) := Matrix n n ℝ

private instance {n : Type*} [instNR : NormedRing (Matrix n n ℝ)] :
    NormedAddCommGroup (NMat n) :=
  { instNR with }

variable {n : Type*} [Fintype n] [DecidableEq n]
  [instNR : NormedRing (Matrix n n ℝ)] [NormSMulClass ℝ (Matrix n n ℝ)]

omit [NormSMulClass ℝ (Matrix n n ℝ)] in
private lemma nmat_dist_eq_norm_sub (hRing : instNR.toRing = Matrix.instRing)
    (A B : Matrix n n ℝ) :
    dist (A : NMat n) (B : NMat n) = ‖B - A‖ := by
  rw [dist_eq_norm]
  have hrev :
      ‖@HSub.hSub (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ)
        (@instHSub (Matrix n n ℝ) instNR.toAddCommGroup.toSub) A B‖ =
      ‖@HSub.hSub (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ)
        (@instHSub (Matrix n n ℝ) instNR.toAddCommGroup.toSub) B A‖ :=
    @norm_sub_rev (NMat n) _ A B
  change ‖@HSub.hSub (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ)
    (@instHSub (Matrix n n ℝ) instNR.toAddCommGroup.toSub) A B‖ = ‖B - A‖
  rw [hrev]
  have hr_sub :
      instNR.toAddCommGroup.toSub = Matrix.instRing.toAddCommGroup.toSub :=
    congrArg (fun r : Ring (Matrix n n ℝ) ↦ r.toAddCommGroup.toSub) hRing
  exact congrArg (fun s : Sub (Matrix n n ℝ) ↦ ‖@HSub.hSub _ _ _ (@instHSub _ s) B A‖) hr_sub

private lemma exists_entry_bound (hRing : instNR.toRing = Matrix.instRing) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Matrix n n ℝ) (i j : n), |A i j| ≤ C * ‖A‖ := by
  by_cases hn : Nonempty n
  · have hACG :
        @Ring.toAddCommGroup (Matrix n n ℝ) instNR.toRing =
          @Ring.toAddCommGroup (Matrix n n ℝ) Matrix.instRing :=
      congrArg (@Ring.toAddCommGroup (Matrix n n ℝ)) hRing
    let _ : SMul ℝ (NMat n) := Matrix.smul
    let _ : Module ℝ (NMat n) :=
      { (Matrix.module : Module ℝ (Matrix n n ℝ)) with
        smul_zero := fun a ↦
          (congrArg (fun g : AddCommGroup (Matrix n n ℝ) ↦
            a • @OfNat.ofNat (Matrix n n ℝ) 0 (@Zero.toOfNat0 _ g.toZero) =
              @OfNat.ofNat (Matrix n n ℝ) 0 (@Zero.toOfNat0 _ g.toZero)) hACG).mpr
            ((Matrix.module : Module ℝ (Matrix n n ℝ)).smul_zero a)
        smul_add := fun a (x y : Matrix n n ℝ) ↦
          (congrArg (fun g : AddCommGroup (Matrix n n ℝ) ↦
            a • @HAdd.hAdd (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ)
              (@instHAdd _ g.toAdd) x y =
              @HAdd.hAdd (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ)
                (@instHAdd _ g.toAdd) (a • x) (a • y)) hACG).mpr
            ((Matrix.module : Module ℝ (Matrix n n ℝ)).smul_add a x y)
        add_smul := fun a b (x : Matrix n n ℝ) ↦
          (congrArg (fun g : AddCommGroup (Matrix n n ℝ) ↦
            (a + b) • x =
              @HAdd.hAdd (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ)
                (@instHAdd _ g.toAdd) (a • x) (b • x)) hACG).mpr
            ((Matrix.module : Module ℝ (Matrix n n ℝ)).add_smul a b x)
        zero_smul := fun (x : Matrix n n ℝ) ↦
          (congrArg (fun g : AddCommGroup (Matrix n n ℝ) ↦
            (0 : ℝ) • x =
              @OfNat.ofNat (Matrix n n ℝ) 0 (@Zero.toOfNat0 _ g.toZero)) hACG).mpr
            ((Matrix.module : Module ℝ (Matrix n n ℝ)).zero_smul x) }
    let _ : IsBoundedSMul ℝ (NMat n) :=
      IsBoundedSMul.of_norm_smul_le fun a (b : Matrix n n ℝ) ↦ (norm_smul a b).le
    let invLin : (n → n → ℝ) →ₗ[ℝ] NMat n :=
      { toFun := fun A ↦ A
        map_add' := fun u v ↦
          (congrArg (fun g : AddCommGroup (Matrix n n ℝ) ↦
            @HAdd.hAdd (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ)
              (@instHAdd _ g.toAdd) u v) hACG).symm
        map_smul' := fun _ _ ↦ rfl }
    have hinv_cont : Continuous (fun M : n → n → ℝ ↦ (invLin M : NMat n)) :=
      LinearMap.continuous_of_finiteDimensional invLin
    have hcont : Continuous (fun M : n → n → ℝ ↦ ‖(invLin M : NMat n)‖) :=
      (@continuous_norm (NMat n) _).comp hinv_cont
    have hcomp : IsCompact (Metric.sphere (0 : n → n → ℝ) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : n → n → ℝ) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨M₀, hM₀_mem, hM₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hM₀_norm : ‖M₀‖ = 1 := mem_sphere_zero_iff_norm.mp hM₀_mem
    have hM₀_ne : (invLin M₀ : NMat n) ≠ 0 := by
      intro hzero
      have hz :
          @OfNat.ofNat (Matrix n n ℝ) 0 (@Zero.toOfNat0 _ instNR.toAddCommGroup.toZero) =
            (0 : n → n → ℝ) :=
        congrArg (fun g : AddCommGroup (Matrix n n ℝ) ↦
          @OfNat.ofNat (Matrix n n ℝ) 0 (@Zero.toOfNat0 _ g.toZero)) hACG
      have hzero' : M₀ = (0 : n → n → ℝ) := hzero.trans hz
      rw [hzero', norm_zero] at hM₀_norm
      norm_num at hM₀_norm
    have hm_pos : 0 < ‖(invLin M₀ : NMat n)‖ := norm_pos_iff.mpr hM₀_ne
    refine ⟨1 / ‖(invLin M₀ : NMat n)‖, by positivity, fun A i j ↦ ?_⟩
    by_cases hA : (A : n → n → ℝ) = (0 : n → n → ℝ)
    · have hij : A i j = 0 := congrFun (congrFun hA i) j
      rw [hij, abs_zero]
      positivity
    · let c : ℝ := @norm (n → n → ℝ) Pi.normedAddGroup.toNorm (A : n → n → ℝ)
      have hc_pos : 0 < c := (@norm_pos_iff (n → n → ℝ) _ (A : n → n → ℝ)).mpr hA
      let U : n → n → ℝ :=
        @HSMul.hSMul ℝ (n → n → ℝ) (n → n → ℝ) _ c⁻¹ (A : n → n → ℝ)
      have hU_mem : U ∈ Metric.sphere (0 : n → n → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hU_norm1 : @norm (n → n → ℝ) Pi.normedAddGroup.toNorm U = ‖c⁻¹‖ * c :=
          @norm_smul ℝ (n → n → ℝ) _ Pi.normedAddGroup.toNorm _ _ c⁻¹ (A : n → n → ℝ)
        rw [hU_norm1, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
        exact inv_mul_cancel₀ hc_pos.ne'
      have hmin : ‖(invLin M₀ : NMat n)‖ ≤ ‖(invLin U : NMat n)‖ := hM₀_min hU_mem
      have hU_norm : ‖(invLin U : NMat n)‖ = c⁻¹ * ‖(A : NMat n)‖ := by
        have hns : ‖(invLin U : NMat n)‖ = ‖c⁻¹‖ * ‖(A : NMat n)‖ := norm_smul c⁻¹ A
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)] at hns
        exact hns
      rw [hU_norm] at hmin
      have hc_le : c ≤ (1 / ‖(invLin M₀ : NMat n)‖) * ‖(A : NMat n)‖ := by
        have hmul : c * ‖(invLin M₀ : NMat n)‖ ≤ ‖(A : NMat n)‖ := by
          have hmul0 := mul_le_mul_of_nonneg_left hmin hc_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul0
        calc c = (1 / ‖(invLin M₀ : NMat n)‖) * (c * ‖(invLin M₀ : NMat n)‖) := by
              rw [one_div, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
          _ ≤ (1 / ‖(invLin M₀ : NMat n)‖) * ‖(A : NMat n)‖ :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
      have h1 : |A i j| ≤ ‖(A : n → n → ℝ) i‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (A i) j
      have h2 : ‖(A : n → n → ℝ) i‖ ≤ c := norm_le_pi_norm (A : n → n → ℝ) i
      exact h1.trans (h2.trans hc_le)
  · refine ⟨1, zero_lt_one, fun _ i _ ↦ False.elim (hn ⟨i⟩)⟩

/-- Super-exponential cubic error decay (Section 3, line 176 and Section 4.1, line 339 of
`arXiv:2404.19163v1`): when $S$ is symmetric and $\|X_0 - I\| < 1$,
$$\|X_k - I\| \le \|X_0 - I\|^{3^k} \qquad \text{for all } k \ge 0.$$ -/
theorem norm_iterX_sub_one_le_pow_three_pow {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm)
    (h0 : ‖iterX S Z₀ 0 - 1‖ < 1) (k : ℕ)
    (hRing : instNR.toRing = Matrix.instRing := by rfl) :
    ‖iterX S Z₀ k - 1‖ ≤ ‖iterX S Z₀ 0 - 1‖ ^ (3 ^ k) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hr0 : 0 ≤ ‖iterX S Z₀ 0 - 1‖ := norm_nonneg _
      have hrpow_le : ‖iterX S Z₀ 0 - 1‖ ^ (3 ^ k) ≤ 1 := pow_le_one₀ hr0 h0.le
      have hk_le : ‖iterX S Z₀ k - 1‖ ≤ 1 := ih.trans hrpow_le
      calc ‖iterX S Z₀ (k + 1) - 1‖
          ≤ ‖iterX S Z₀ k - 1‖ ^ 3 := norm_iterX_succ_sub_one_le_cube hS hk_le hRing
        _ ≤ (‖iterX S Z₀ 0 - 1‖ ^ (3 ^ k)) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) ih 3
        _ = ‖iterX S Z₀ 0 - 1‖ ^ (3 ^ k * 3) := by rw [← pow_mul]
        _ = ‖iterX S Z₀ 0 - 1‖ ^ (3 ^ (k + 1)) := by rw [pow_succ]

/-- Convergence of the residual Gram matrices $X_k \to I$ (Section 3, Eq. (169) of
`arXiv:2404.19163v1`): when $S$ is symmetric and $\|X_0 - I\| < 1$,
$\lim_{k \to \infty} X_k = I$. -/
theorem tendsto_iterX_one {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm)
    (h0 : ‖iterX S Z₀ 0 - 1‖ < 1)
    (hRing : instNR.toRing = Matrix.instRing := by rfl) :
    Filter.Tendsto (iterX S Z₀) Filter.atTop (nhds 1) := by
  have hpow :
      Filter.Tendsto (fun k : ℕ ↦ ‖iterX S Z₀ 0 - 1‖ ^ (3 ^ k)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h0).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 3))
  have hnorm_zero : Filter.Tendsto (fun k ↦ ‖iterX S Z₀ k - 1‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (norm_iterX_sub_one_le_pow_three_pow hS h0 · hRing) hpow
  obtain ⟨C, _, hCbnd⟩ := exists_entry_bound hRing
  change Filter.Tendsto (fun k (i j : n) ↦ iterX S Z₀ k i j) Filter.atTop
    (nhds (fun (i j : n) ↦ (1 : Matrix n n ℝ) i j))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [mul_zero] using hnorm_zero.const_mul C)
  rw [Real.norm_eq_abs, ← Matrix.sub_apply]
  exact hCbnd (iterX S Z₀ k - 1) i j

private lemma norm_iterPoly2_sub_one_le_of_norm_sub_one_le_one {X : Matrix n n ℝ}
    (hX : ‖X - 1‖ ≤ 1) (hRing : instNR.toRing = Matrix.instRing) :
    ‖iterPoly2 X - 1‖ ≤ ‖X - 1‖ := by
  have hdelta := iterPoly2_eq_delta_form X
  dsimp only at hdelta
  set δ := X - 1
  have hsub : iterPoly2 X - 1 = (- (1 / 2 : ℝ)) • δ + (3 / 8 : ℝ) • (δ * δ) := by
    rw [hdelta]
    abel_nf
    module
  rw [hsub]
  have htri :
      ‖(- (1 / 2 : ℝ)) • δ + (3 / 8 : ℝ) • (δ * δ)‖ ≤
        ‖(- (1 / 2 : ℝ)) • δ‖ + ‖(3 / 8 : ℝ) • (δ * δ)‖ :=
    matrix_norm_add_le hRing _ _
  have hs1 : ‖(- (1 / 2 : ℝ)) • δ‖ = (1 / 2 : ℝ) * ‖δ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num)]
    norm_num
  have hs2 : ‖(3 / 8 : ℝ) • (δ * δ)‖ = (3 / 8 : ℝ) * ‖δ * δ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hmul : ‖δ * δ‖ ≤ ‖δ‖ * ‖δ‖ := matrix_norm_mul_le hRing δ δ
  have hsq : ‖δ‖ * ‖δ‖ ≤ ‖δ‖ := by nlinarith [norm_nonneg δ]
  nlinarith [norm_nonneg δ]

private lemma id_le_three_pow (k : ℕ) : k ≤ 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hpow1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      calc k + 1 ≤ 3 * 3 ^ k := by omega
        _ = 3 ^ (k + 1) := by ring

private lemma norm_iterZ_le_exp_bound {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm)
    (h0 : ‖iterX S Z₀ 0 - 1‖ < 1) (k : ℕ)
    (hRing : instNR.toRing = Matrix.instRing) :
    ‖iterZ S Z₀ k‖ ≤
      ‖Z₀‖ * Real.exp (∑ i ∈ Finset.range k, ‖iterX S Z₀ 0 - 1‖ ^ (3 ^ i)) := by
  set r := ‖iterX S Z₀ 0 - 1‖
  have hr0 : 0 ≤ r := norm_nonneg _
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hk_bound : ‖iterX S Z₀ k - 1‖ ≤ r ^ (3 ^ k) :=
        norm_iterX_sub_one_le_pow_three_pow hS h0 k hRing
      have hk_le_one : ‖iterX S Z₀ k - 1‖ ≤ 1 :=
        hk_bound.trans (pow_le_one₀ hr0 h0.le)
      have hpoly : ‖iterPoly2 (iterX S Z₀ k) - 1‖ ≤ r ^ (3 ^ k) :=
        (norm_iterPoly2_sub_one_le_of_norm_sub_one_le_one hk_le_one hRing).trans hk_bound
      have hstep :
          iterZ S Z₀ (k + 1) =
            iterZ S Z₀ k + iterZ S Z₀ k * (iterPoly2 (iterX S Z₀ k) - 1) := by
        rw [iterZ_succ, mul_sub, mul_one, add_sub_cancel]
      have hnorm_step : ‖iterZ S Z₀ (k + 1)‖ ≤ ‖iterZ S Z₀ k‖ * (r ^ (3 ^ k) + 1) := by
        rw [hstep]
        calc ‖iterZ S Z₀ k + iterZ S Z₀ k * (iterPoly2 (iterX S Z₀ k) - 1)‖
            ≤ ‖iterZ S Z₀ k‖ + ‖iterZ S Z₀ k * (iterPoly2 (iterX S Z₀ k) - 1)‖ :=
              matrix_norm_add_le hRing _ _
          _ ≤ ‖iterZ S Z₀ k‖ + ‖iterZ S Z₀ k‖ * ‖iterPoly2 (iterX S Z₀ k) - 1‖ := by
              gcongr
              exact matrix_norm_mul_le hRing _ _
          _ ≤ ‖iterZ S Z₀ k‖ + ‖iterZ S Z₀ k‖ * r ^ (3 ^ k) := by
              gcongr
          _ = ‖iterZ S Z₀ k‖ * (r ^ (3 ^ k) + 1) := by ring
      have hexp_step : r ^ (3 ^ k) + 1 ≤ Real.exp (r ^ (3 ^ k)) :=
        Real.add_one_le_exp (r ^ (3 ^ k))
      calc ‖iterZ S Z₀ (k + 1)‖
          ≤ ‖iterZ S Z₀ k‖ * (r ^ (3 ^ k) + 1) := hnorm_step
        _ ≤ (‖Z₀‖ * Real.exp (∑ i ∈ Finset.range k, r ^ (3 ^ i))) *
              Real.exp (r ^ (3 ^ k)) :=
            mul_le_mul ih hexp_step (by positivity)
              (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        _ = ‖Z₀‖ * (Real.exp (∑ i ∈ Finset.range k, r ^ (3 ^ i)) *
              Real.exp (r ^ (3 ^ k))) := by ring
        _ = ‖Z₀‖ * Real.exp (∑ i ∈ Finset.range (k + 1), r ^ (3 ^ i)) := by
            rw [← Real.exp_add, Finset.sum_range_succ]

/-- Convergence of the factor sequence $Z_k \to Z$ with $Z^{\mathsf{T}} S Z = I$ (Section 3,
Eq. (169) of `arXiv:2404.19163v1`): when $S$ is symmetric and $\|X_0 - I\| < 1$, the sequence
`iterZ S Z₀` converges to a matrix $Z$ satisfying $Z^{\mathsf{T}} S Z = I$. -/
theorem exists_tendsto_iterZ {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm)
    (h0 : ‖iterX S Z₀ 0 - 1‖ < 1)
    (hRing : instNR.toRing = Matrix.instRing := by rfl) :
    ∃ Z : Matrix n n ℝ,
      Filter.Tendsto (iterZ S Z₀) Filter.atTop (nhds Z) ∧ Zᵀ * S * Z = 1 := by
  have hXlim := tendsto_iterX_one hS h0 hRing
  set r := ‖iterX S Z₀ 0 - 1‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hgeom : Summable (fun i : ℕ ↦ r ^ i) := summable_geometric_of_lt_one hr0 h0
  set M := ‖Z₀‖ * Real.exp (∑' i : ℕ, r ^ i)
  have hM_nonneg : 0 ≤ M := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hZ_bound : ∀ k : ℕ, ‖iterZ S Z₀ k‖ ≤ M := by
    intro k
    have hsum :
        ∑ i ∈ Finset.range k, r ^ (3 ^ i) ≤ ∑' i : ℕ, r ^ i := by
      calc ∑ i ∈ Finset.range k, r ^ (3 ^ i)
          ≤ ∑ i ∈ Finset.range k, r ^ i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact pow_le_pow_of_le_one hr0 h0.le (id_le_three_pow i)
        _ ≤ ∑' i : ℕ, r ^ i :=
            hgeom.sum_le_tsum (Finset.range k) (fun i _ ↦ pow_nonneg hr0 i)
    calc ‖iterZ S Z₀ k‖
        ≤ ‖Z₀‖ * Real.exp (∑ i ∈ Finset.range k, r ^ (3 ^ i)) :=
          norm_iterZ_le_exp_bound hS h0 k hRing
      _ ≤ ‖Z₀‖ * Real.exp (∑' i : ℕ, r ^ i) := by
          gcongr
  have hdist :
      ∀ k : ℕ, dist (iterZ S Z₀ k : NMat n) (iterZ S Z₀ (k + 1) : NMat n) ≤ M * r ^ k := by
    intro k
    have hk_bound : ‖iterX S Z₀ k - 1‖ ≤ r ^ (3 ^ k) :=
      norm_iterX_sub_one_le_pow_three_pow hS h0 k hRing
    have hk_le_one : ‖iterX S Z₀ k - 1‖ ≤ 1 :=
      hk_bound.trans (pow_le_one₀ hr0 h0.le)
    have hpoly : ‖iterPoly2 (iterX S Z₀ k) - 1‖ ≤ r ^ (3 ^ k) :=
      (norm_iterPoly2_sub_one_le_of_norm_sub_one_le_one hk_le_one hRing).trans hk_bound
    have hdiff :
        iterZ S Z₀ (k + 1) - iterZ S Z₀ k =
          iterZ S Z₀ k * (iterPoly2 (iterX S Z₀ k) - 1) := by
      rw [iterZ_succ, mul_sub, mul_one]
    rw [nmat_dist_eq_norm_sub hRing, hdiff]
    calc ‖iterZ S Z₀ k * (iterPoly2 (iterX S Z₀ k) - 1)‖
        ≤ ‖iterZ S Z₀ k‖ * ‖iterPoly2 (iterX S Z₀ k) - 1‖ :=
          matrix_norm_mul_le hRing _ _
      _ ≤ M * r ^ (3 ^ k) :=
          mul_le_mul (hZ_bound k) hpoly (norm_nonneg _) hM_nonneg
      _ ≤ M * r ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 h0.le (id_le_three_pow k)) hM_nonneg
  have hsum_dist :
      Summable (fun k : ℕ ↦ dist (iterZ S Z₀ k : NMat n) (iterZ S Z₀ (k + 1) : NMat n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hdist (hgeom.mul_left M)
  have hcauchy : @CauchySeq (NMat n) ℕ _ _ (fun k ↦ (iterZ S Z₀ k : NMat n)) :=
    @cauchySeq_of_summable_dist (NMat n) _ (fun k ↦ (iterZ S Z₀ k : NMat n)) hsum_dist
  obtain ⟨C, hCpos, hCbnd⟩ := exists_entry_bound hRing
  have hentry_conv : ∀ (p : n × n),
      ∃ z : ℝ, Filter.Tendsto (fun k ↦ iterZ S Z₀ k p.1 p.2) Filter.atTop (nhds z) := by
    intro p
    refine cauchySeq_tendsto_of_complete ?_
    have hcauchy' := (@Metric.cauchySeq_iff (NMat n) _ _ _).mp hcauchy
    rw [@Metric.cauchySeq_iff ℝ _]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy' (ε / C) (div_pos hε hCpos)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [Real.dist_eq, ← Matrix.sub_apply]
    calc |(iterZ S Z₀ m - iterZ S Z₀ k) p.1 p.2|
        ≤ C * ‖iterZ S Z₀ m - iterZ S Z₀ k‖ := hCbnd _ p.1 p.2
      _ = C * dist (iterZ S Z₀ k : NMat n) (iterZ S Z₀ m : NMat n) := by
          rw [nmat_dist_eq_norm_sub hRing]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN k hk m hm) hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  choose Z_entry hZ_entry using hentry_conv
  let Z : Matrix n n ℝ := fun i j ↦ Z_entry (i, j)
  have hZlim : Filter.Tendsto (iterZ S Z₀) Filter.atTop (nhds Z) := by
    change Filter.Tendsto (fun k (i j : n) ↦ iterZ S Z₀ k i j) Filter.atTop
      (nhds (fun (i j : n) ↦ Z i j))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    exact hZ_entry (i, j)
  refine ⟨Z, hZlim, ?_⟩
  have htrans_cont : Continuous (Matrix.transpose : Matrix n n ℝ → Matrix n n ℝ) :=
    (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.continuous_of_finiteDimensional
  have hlim_X :
      Filter.Tendsto (iterX S Z₀) Filter.atTop (nhds (Zᵀ * S * Z)) := by
    have h1 : Filter.Tendsto (fun k ↦ (iterZ S Z₀ k)ᵀ) Filter.atTop (nhds Zᵀ) :=
      htrans_cont.continuousAt.tendsto.comp hZlim
    have h2 : Filter.Tendsto (fun k ↦ (iterZ S Z₀ k)ᵀ * S) Filter.atTop (nhds (Zᵀ * S)) :=
      h1.mul tendsto_const_nhds
    have h3 :
        Filter.Tendsto (fun k ↦ (iterZ S Z₀ k)ᵀ * S * iterZ S Z₀ k) Filter.atTop
          (nhds (Zᵀ * S * Z)) :=
      h2.mul hZlim
    have heq : iterX S Z₀ = fun k ↦ (iterZ S Z₀ k)ᵀ * S * iterZ S Z₀ k :=
      funext fun k ↦ by rw [iterX_def, iterXWith_def, iterZ_def]
    rwa [heq]
  exact tendsto_nhds_unique hlim_X hXlim

/-- When $S$ is symmetric and invertible and $\|X_0 - I\| < 1$, the factor sequence $Z_k$
converges to an invertible matrix $Z$ satisfying `IsInvOverlapFactor S Z`, i.e.,
$Z^{\mathsf{T}} S Z = I$ and $Z Z^{\mathsf{T}} = S^{-1}$ (Section 3, Eq. (169) of
`arXiv:2404.19163v1`). -/
theorem exists_tendsto_iterZ_of_isUnit {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm)
    (hSunit : IsUnit S) (h0 : ‖iterX S Z₀ 0 - 1‖ < 1)
    (hRing : instNR.toRing = Matrix.instRing := by rfl) :
    ∃ Z : Matrix n n ℝ,
      Filter.Tendsto (iterZ S Z₀) Filter.atTop (nhds Z) ∧
        IsInvOverlapFactor S Z ∧ IsUnit Z := by
  obtain ⟨Z, hZlim, hZeq⟩ := exists_tendsto_iterZ hS h0 hRing
  have hZunit : IsUnit Z := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (Zᵀ * S * Z).det = (1 : Matrix n n ℝ).det := congrArg Matrix.det hZeq
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv'.mpr ⟨(Zᵀ * S).det, hdet⟩
  exact ⟨Z, hZlim, (isInvOverlapFactor_iff_of_isUnit hSunit hZunit).mpr hZeq, hZunit⟩

end CubicConvergence

/-! ### 3. Mixed-Precision Schemes (Table 1) and Algorithms 1–3 -/

section AlgorithmsAndSchemes

/-- The seven mixed-precision matrix factorization schemes cataloged in Table 1 (`tab:methods`,
`main.tex`, lines 272–290) of `arXiv:2404.19163v1`:
- `double`: all multiplications and accumulations in FP64 (`cublasDgemm`),
- `single`: all multiplications and accumulations in FP32 (`cublasSgemm`),
- `hh`: $(h)(h)$ with FP16 inputs and FP32 accumulation (`CUBLAS_COMPUTE_32F_FAST_16F`),
- `hhHalf`: $(h)(h)\mathbf{half}$ with FP16 inputs and FP16 accumulation (`CUBLAS_COMPUTE_16F`),
- `hhRefi`: $(h)(h)+\mathbf{refi}$ with a final FP32 refinement step,
- `hhHlLh`: $(h)(h)+(h)(l)+(l)(h)$ three-term splitting without refinement,
- `hhHlLhRefi`: $(h)(h)+(h)(l)+(l)(h)+\mathbf{refi}$ three-term splitting with FP32/FP64
  refinement. -/
inductive PrecisionScheme : Type where
  | double
  | single
  | hh
  | hhHalf
  | hhRefi
  | hhHlLh
  | hhHlLhRefi
  deriving DecidableEq, Repr

/-- Whether a precision scheme performs a final high-precision refinement step after the
stopping criterion triggers (Table 1 and Section 4.2 of `arXiv:2404.19163v1`). -/
def PrecisionScheme.usesRefinement : PrecisionScheme → Bool
  | .double => false
  | .single => false
  | .hh => false
  | .hhHalf => false
  | .hhRefi => true
  | .hhHlLh => false
  | .hhHlLhRefi => true

/-- Whether a precision scheme uses the three-term $(h)(h) + (h)(l) + (l)(h)$ splitting of
Section 3.2 (Table 1 of `arXiv:2404.19163v1`). -/
def PrecisionScheme.usesThreeTermSplitting : PrecisionScheme → Bool
  | .double => false
  | .single => false
  | .hh => false
  | .hhHalf => false
  | .hhRefi => false
  | .hhHlLh => true
  | .hhHlLhRefi => true

/-- Number of dense matrix-matrix multiplications performed per main iteration step: $12$ for
three-term splitting schemes versus $4$ for unsplit schemes (Section 3.2, line 269 of
`arXiv:2404.19163v1`). -/
def PrecisionScheme.matmulsPerStep (s : PrecisionScheme) : ℕ :=
  if s.usesThreeTermSplitting then 12 else 4

@[simp]
theorem PrecisionScheme.usesRefinement_double :
    PrecisionScheme.double.usesRefinement = false := by
  unfold PrecisionScheme.usesRefinement
  rfl

@[simp]
theorem PrecisionScheme.usesRefinement_single :
    PrecisionScheme.single.usesRefinement = false := by
  unfold PrecisionScheme.usesRefinement
  rfl

@[simp]
theorem PrecisionScheme.usesRefinement_hh :
    PrecisionScheme.hh.usesRefinement = false := by
  unfold PrecisionScheme.usesRefinement
  rfl

@[simp]
theorem PrecisionScheme.usesRefinement_hhHalf :
    PrecisionScheme.hhHalf.usesRefinement = false := by
  unfold PrecisionScheme.usesRefinement
  rfl

@[simp]
theorem PrecisionScheme.usesRefinement_hhRefi :
    PrecisionScheme.hhRefi.usesRefinement = true := by
  unfold PrecisionScheme.usesRefinement
  rfl

@[simp]
theorem PrecisionScheme.usesRefinement_hhHlLh :
    PrecisionScheme.hhHlLh.usesRefinement = false := by
  unfold PrecisionScheme.usesRefinement
  rfl

@[simp]
theorem PrecisionScheme.usesRefinement_hhHlLhRefi :
    PrecisionScheme.hhHlLhRefi.usesRefinement = true := by
  unfold PrecisionScheme.usesRefinement
  rfl

@[simp]
theorem PrecisionScheme.usesThreeTermSplitting_double :
    PrecisionScheme.double.usesThreeTermSplitting = false := by
  unfold PrecisionScheme.usesThreeTermSplitting
  rfl

@[simp]
theorem PrecisionScheme.usesThreeTermSplitting_single :
    PrecisionScheme.single.usesThreeTermSplitting = false := by
  unfold PrecisionScheme.usesThreeTermSplitting
  rfl

@[simp]
theorem PrecisionScheme.usesThreeTermSplitting_hh :
    PrecisionScheme.hh.usesThreeTermSplitting = false := by
  unfold PrecisionScheme.usesThreeTermSplitting
  rfl

@[simp]
theorem PrecisionScheme.usesThreeTermSplitting_hhHalf :
    PrecisionScheme.hhHalf.usesThreeTermSplitting = false := by
  unfold PrecisionScheme.usesThreeTermSplitting
  rfl

@[simp]
theorem PrecisionScheme.usesThreeTermSplitting_hhRefi :
    PrecisionScheme.hhRefi.usesThreeTermSplitting = false := by
  unfold PrecisionScheme.usesThreeTermSplitting
  rfl

@[simp]
theorem PrecisionScheme.usesThreeTermSplitting_hhHlLh :
    PrecisionScheme.hhHlLh.usesThreeTermSplitting = true := by
  unfold PrecisionScheme.usesThreeTermSplitting
  rfl

@[simp]
theorem PrecisionScheme.usesThreeTermSplitting_hhHlLhRefi :
    PrecisionScheme.hhHlLhRefi.usesThreeTermSplitting = true := by
  unfold PrecisionScheme.usesThreeTermSplitting
  rfl

@[simp]
theorem PrecisionScheme.matmulsPerStep_eq_ite (s : PrecisionScheme) :
    s.matmulsPerStep = if s.usesThreeTermSplitting then 12 else 4 := by
  unfold PrecisionScheme.matmulsPerStep
  rfl

section ExactAlgorithms

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
/-- Exact-arithmetic model of Algorithm 1 (`\label{algorithm:inv-overlap}`, `main.tex`, lines
178–193): starting from `Z`, performs up to `nMax` steps of
$Z \leftarrow Z P_2(Z^{\mathsf{T}} S Z)$, terminating early whenever
$\|Z^{\mathsf{T}} S Z - I\|_{\mathrm{F}} < \varepsilon$. -/
noncomputable def runAlgTol (S Z : Matrix n n ℝ) (ε : ℝ) : ℕ → Matrix n n ℝ
  | 0 => Z
  | k + 1 =>
      let X := Zᵀ * S * Z
      if ‖X - 1‖ < ε then
        Z
      else
        runAlgTol S (Z * iterPoly2 X) ε k

@[simp]
theorem runAlgTol_zero (S Z : Matrix n n ℝ) (ε : ℝ) :
    runAlgTol S Z ε 0 = Z := by
  rw [runAlgTol.eq_1]

open scoped Matrix.Norms.Frobenius in
@[simp]
theorem runAlgTol_succ (S Z : Matrix n n ℝ) (ε : ℝ) (k : ℕ) :
    runAlgTol S Z ε (k + 1) =
      let X := Zᵀ * S * Z
      if ‖X - 1‖ < ε then Z else runAlgTol S (Z * iterPoly2 X) ε k := by
  rw [runAlgTol.eq_2]

open scoped Matrix.Norms.Frobenius in
private noncomputable def runAlgStoppingAux (S Z : Matrix n n ℝ) (prevErr : ℝ) :
    ℕ → Matrix n n ℝ
  | 0 => Z
  | r + 1 =>
      let X := Zᵀ * S * Z
      let currErr := ‖X - 1‖
      if currErr > prevErr ^ 3 then
        Z
      else
        runAlgStoppingAux S (Z * iterPoly2 X) currErr r

open scoped Matrix.Norms.Frobenius in
/-- Exact-arithmetic model of Algorithm 2 (`\label{algorithm:inv-overlap-wstopping}`, `main.tex`,
lines 343–358): runs up to `nMax` iterations of $Z \leftarrow Z P_2(Z^{\mathsf{T}} S Z)$ with
the parameter-free stopping criterion
$\mathrm{Err}[\mathrm{iter}] > (\mathrm{Err}[\mathrm{iter}-1])^3$ for $\mathrm{iter} > 0$,
where $\mathrm{Err} = \|X - I\|_{\mathrm{F}}$. -/
noncomputable def runAlgStopping (S Z₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => Z₀
  | m + 1 =>
      let X₀ := Z₀ᵀ * S * Z₀
      runAlgStoppingAux S (Z₀ * iterPoly2 X₀) ‖X₀ - 1‖ m

@[simp]
theorem runAlgStopping_zero (S Z₀ : Matrix n n ℝ) :
    runAlgStopping S Z₀ 0 = Z₀ := by
  rw [runAlgStopping.eq_1]

/-- Exact-arithmetic model of Algorithm 3 (`\label{algorithm:inv-overlap-wstopping-refine}`,
`main.tex`, lines 368–387): runs `runAlgStopping S Z₀ nMax` followed by one high-precision
refinement step $Z \leftarrow Z P_2(Z^{\mathsf{T}} S Z)$. -/
noncomputable def runAlgStoppingRefine (S Z₀ : Matrix n n ℝ) (nMax : ℕ) : Matrix n n ℝ :=
  let Z := runAlgStopping S Z₀ nMax
  Z * iterPoly2 (Zᵀ * S * Z)

/-- Defining formula for `runAlgStoppingRefine`. -/
theorem runAlgStoppingRefine_def (S Z₀ : Matrix n n ℝ) (nMax : ℕ) :
    runAlgStoppingRefine S Z₀ nMax =
      let Z := runAlgStopping S Z₀ nMax
      Z * iterPoly2 (Zᵀ * S * Z) := by
  unfold runAlgStoppingRefine
  rfl

open scoped Matrix.Norms.Frobenius in
private lemma runAlgStoppingAux_exact_eq_iterZ {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm)
    (h0 : ‖iterX S Z₀ 0 - 1‖ < 1) (r k : ℕ) :
    runAlgStoppingAux S (iterZ S Z₀ (k + 1)) ‖iterX S Z₀ k - 1‖ r =
      iterZ S Z₀ (k + 1 + r) := by
  induction r generalizing k with
  | zero =>
      rw [runAlgStoppingAux.eq_1]
  | succ r ih =>
      rw [runAlgStoppingAux.eq_2]
      have hX_eq : (iterZ S Z₀ (k + 1))ᵀ * S * iterZ S Z₀ (k + 1) = iterX S Z₀ (k + 1) := by
        rw [iterX_succ]
      have hk_le : ‖iterX S Z₀ k - 1‖ ≤ 1 :=
        (norm_iterX_sub_one_le_pow_three_pow hS h0 k).trans
          (pow_le_one₀ (norm_nonneg _) h0.le)
      have hnot_gt : ¬ ‖iterX S Z₀ (k + 1) - 1‖ > ‖iterX S Z₀ k - 1‖ ^ 3 :=
        not_lt.mpr (norm_iterX_succ_sub_one_le_cube hS hk_le)
      rw [hX_eq, ite_eq_right_iff.mpr (fun hgt ↦ absurd hgt hnot_gt), ← iterZ_succ]
      have hstep := ih (k + 1)
      have hidx : k + 1 + 1 + r = k + 1 + (r + 1) := by omega
      rwa [hidx] at hstep

open scoped Matrix.Norms.Frobenius in
/-- Exact-arithmetic soundness of Algorithm 2 (Section 4.1, line 339 of `arXiv:2404.19163v1`):
when $S$ is symmetric and $\|X_0 - I\|_{\mathrm{F}} < 1$, the parameter-free stopping check
$\mathrm{Err}[k+1] > (\mathrm{Err}[k])^3$ never fires in exact arithmetic, so `runAlgStopping`
coincides with `iterZ S Z₀ nMax` and achieves residual bound
$\|X_0 - I\|_{\mathrm{F}}^{3^{\mathrm{nMax}}}$. -/
theorem runAlgStopping_exact_eq_iterZ {S Z₀ : Matrix n n ℝ} (hS : S.IsSymm)
    (h0 : ‖iterX S Z₀ 0 - 1‖ < 1) (nMax : ℕ) :
    runAlgStopping S Z₀ nMax = iterZ S Z₀ nMax ∧
      ‖(runAlgStopping S Z₀ nMax)ᵀ * S * runAlgStopping S Z₀ nMax - 1‖ ≤
        ‖iterX S Z₀ 0 - 1‖ ^ (3 ^ nMax) := by
  have heq : runAlgStopping S Z₀ nMax = iterZ S Z₀ nMax := by
    cases nMax with
    | zero =>
        rw [runAlgStopping_zero, iterZ_zero]
    | succ m =>
        rw [runAlgStopping.eq_2]
        have hX0 : Z₀ᵀ * S * Z₀ = iterX S Z₀ 0 := (iterX_zero S Z₀).symm
        rw [hX0]
        have hZ1 : Z₀ * iterPoly2 (iterX S Z₀ 0) = iterZ S Z₀ 1 := by
          calc Z₀ * iterPoly2 (iterX S Z₀ 0)
              = iterZ S Z₀ 0 * iterPoly2 (iterX S Z₀ 0) := by rw [iterZ_zero]
            _ = iterZ S Z₀ 1 := (iterZ_succ S Z₀ 0).symm
        rw [hZ1]
        simpa [Nat.add_comm] using runAlgStoppingAux_exact_eq_iterZ hS h0 m 0
  refine ⟨heq, ?_⟩
  rw [heq, iterZ_def, ← iterXWith_def, ← iterX_def]
  exact norm_iterX_sub_one_le_pow_three_pow hS h0 nMax

end ExactAlgorithms

section RefinementBound

variable {n : Type*} [Fintype n] [DecidableEq n]
  [instNR : NormedRing (Matrix n n ℝ)] [NormSMulClass ℝ (Matrix n n ℝ)]

/-- Cubic error reduction of the high-precision refinement step in Algorithm 3 (Section 4.2,
lines 362–366 and 383–385 of `arXiv:2404.19163v1`): for symmetric $S$ and any low-precision
factor $Z_{\mathrm{low}}$ satisfying $\|Z_{\mathrm{low}}^{\mathsf{T}} S Z_{\mathrm{low}} - I\| < 1$,
the refined iterate
$Z_{\mathrm{refi}} = Z_{\mathrm{low}} P_2(Z_{\mathrm{low}}^{\mathsf{T}} S Z_{\mathrm{low}})$
satisfies
$\|Z_{\mathrm{refi}}^{\mathsf{T}} S Z_{\mathrm{refi}} - I\| \le
\|Z_{\mathrm{low}}^{\mathsf{T}} S Z_{\mathrm{low}} - I\|^3$. -/
theorem refinement_step_cubic_bound {S Z_low : Matrix n n ℝ} (hS : S.IsSymm)
    (hlow : ‖Z_lowᵀ * S * Z_low - 1‖ < 1)
    (hRing : instNR.toRing = Matrix.instRing := by rfl) :
    let Z_refi := Z_low * iterPoly2 (Z_lowᵀ * S * Z_low)
    ‖Z_refiᵀ * S * Z_refi - 1‖ ≤ ‖Z_lowᵀ * S * Z_low - 1‖ ^ 3 := by
  intro Z_refi
  have h0 : ‖iterX S Z_low 0 - 1‖ ≤ 1 := by
    rw [iterX_zero]
    exact hlow.le
  have h1 := norm_iterX_succ_sub_one_le_cube (Z₀ := Z_low) hS h0 hRing
  rw [iterX_succ, iterZ_succ, iterZ_zero, iterX_zero] at h1
  exact h1

end RefinementBound

end AlgorithmsAndSchemes

end Papers.arxiv_2404_19163
