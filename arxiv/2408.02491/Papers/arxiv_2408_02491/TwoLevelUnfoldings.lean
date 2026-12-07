module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil,
   "Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in Hilbert
   space", arXiv:2408.02491 (v1), https://arxiv.org/abs/2408.02491v1, DOI:
   https://doi.org/10.1016/j.physleta.2024.129782. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02491.DysonMetrics
public import Papers.arxiv_2408_02491.TwoLevelModel
public import PaperLib.Analysis.Real.CardanoCubic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exceptional-Point Unfoldings for the Two-Level Model (Section 4)

Formalization of Section 4 of Miloslav Znojil,
*Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in Hilbert
space*, `arXiv:2408.02491v1`, covering the general $\rho \in \mathbb{N}$ unfolding family
$\Theta_\rho(t) = \Theta_0(t) H(t)^\rho$, the exceptional-point rescaling limit of Figure
`zacal5x`, and the explicit eigenvalue regimes for $\rho = 1, 2, 3, 4$ (Sections 4.1–4.4,
including Cardano formula Eq. `tydve` for $t_2$ and the quintic threshold $t_4$).

## Main declarations

* General $\rho$: `twoLevelMetric`, `twoLevelB`, `twoLevelD`, `twoLevelMetric_eq_mat2`,
  `twoLevelB_ge_pow`, `twoLevelMetric_transpose`, `twoLevelH_transpose_mul_twoLevelMetric`,
  `twoLevelMetric_trace`, `twoLevelMetric_det`, `twoLevelRealCharpoly`,
  `twoLevelMetric_charpoly`, `isHermitian_twoLevelMetric_iff`,
  `isQuasiHermitianWith_twoLevelH_twoLevelMetric_iff`, `twoLevelMetric_zero_eq_smul`,
  `twoLevelMetric_det_two_eq_zero`, `not_isHermitian_twoLevelMetric_of_one_lt_abs`.
* Explicit cases: `twoLevelMetric_one`..`four`, `twoLevelRealCharpoly_one`,
  `twoLevel_two_disc_factor`, `t₂`, `t₂_def`, `three_mul_t₂`, `t₂_eq_cardanoRoot`,
  `t₂_cubic_eq_zero`, `t₂_bounds`, `twoLevel_two_disc_nonneg_iff`, `twoLevelQ4`, `t₄`,
  `t₄_def`, `t₄_bounds`, eigenvalue-regime theorems in `CaseRho1`..`CaseRho4`, and
  `critical_thresholds_lt` ($1 < 2 < t_2 < t_4$).

## Source correspondence (`13arev.tex`, `arXiv:2408.02491v1`, Section 4)

* Section 4: `twoLevelMetric`, `twoLevelB`, `twoLevelD`,
  `twoLevelMetric_eq_mat2`, `isHermitian_twoLevelMetric_iff`,
  `isQuasiHermitianWith_twoLevelH_twoLevelMetric_iff`, `twoLevelMetric_det_two_eq_zero`.
* Sections 4.1–4.4 ($\rho = 1..4$, Eq. `tydve`): `twoLevelMetric_one`..`four`, `t₂`,
  `three_mul_t₂`, `twoLevelQ4`, `t₄`, and `CaseRho1`..`CaseRho4`.
* Figure `zacal5x` ($t = 0$ rescaled EP limit): `twoLevelMetric_zero_eq_smul`,
  `twoLevelMetric_rescaled_zero`, `twoLevelMetric_rescaled_zero_charpoly`.

## Formalization Notes

Two clarifications apply to Section 4 of `13arev.tex` (`arXiv:2408.02491v1`):
1. For $|t| > 1$, `twoLevelSqrt t` is pure imaginary while `twoLevelB ρ t ≥ 2^ρ > 0`, so
   `twoLevelMetric ρ t` is complex symmetric ($\Theta_\rho^{\mathsf{T}} = \Theta_\rho$) rather
   than Hermitian (`isHermitian_twoLevelMetric_iff`). Thus
   `(twoLevelH t).IsQuasiHermitianWith (twoLevelMetric ρ t)` holds only on $[-1, 0) \cup (0, 1]$,
   not on $(0, 2)$, $(0, t_2)$, or $(0, t_4)$ (`twoLevel_unfolding_nonHermitian_for_one_lt`).
2. For $\rho \ge 1$ at $|t| = 2$, $\det \Theta_\rho(t) = 0$ (`twoLevelMetric_det_two_eq_zero`), so
   the strictly positive eigenvalue regime of `twoLevelRealCharpoly ρ t` for $\rho = 2, 4$ is the
   punctured domain $(0, 2) \cup (2, t_\rho)$ rather than the unpunctured interval $(0, t_\rho)$.
-/

public section

namespace Papers.arxiv_2408_02491

open Matrix Polynomial PaperLib PaperLib.Matrix
open scoped ComplexOrder

/-! ### Part 1: General-Exponent Unfolding Family $\Theta_\rho(t)$ -/

section GeneralUnfolding

/-- Scalar symmetric combination $B_\rho(t) = ((2 + t)^\rho + (2 - t)^\rho) / 2$. -/
noncomputable def twoLevelB (ρ : ℕ) (t : ℝ) : ℝ := ((2 + t) ^ ρ + (2 - t) ^ ρ) / 2

/-- Definitional expansion of `twoLevelB`. -/
theorem twoLevelB_def (ρ : ℕ) (t : ℝ) :
    twoLevelB ρ t = ((2 + t) ^ ρ + (2 - t) ^ ρ) / 2 := by rfl

/-- Scalar antisymmetric combination $D_\rho(t) = ((2 + t)^\rho - (2 - t)^\rho) t / 2$. -/
noncomputable def twoLevelD (ρ : ℕ) (t : ℝ) : ℝ := ((2 + t) ^ ρ - (2 - t) ^ ρ) * t / 2

/-- Definitional expansion of `twoLevelD`. -/
theorem twoLevelD_def (ρ : ℕ) (t : ℝ) :
    twoLevelD ρ t = ((2 + t) ^ ρ - (2 - t) ^ ρ) * t / 2 := by rfl

/-- Base value $B_0(t) = 1$. -/
@[simp, grind =] theorem twoLevelB_zero (t : ℝ) : twoLevelB 0 t = 1 := by
  rw [twoLevelB_def]; norm_num

/-- Base value $D_0(t) = 0$. -/
@[simp, grind =] theorem twoLevelD_zero (t : ℝ) : twoLevelD 0 t = 0 := by
  rw [twoLevelD_def]; norm_num

/-- Value $B_1(t) = 2$. -/
@[simp, grind =] theorem twoLevelB_one (t : ℝ) : twoLevelB 1 t = 2 := by rw [twoLevelB_def]; ring

/-- Value $D_1(t) = t^2$. -/
@[simp, grind =] theorem twoLevelD_one (t : ℝ) : twoLevelD 1 t = t ^ 2 := by
  rw [twoLevelD_def]; ring

/-- Recurrence $B_{\rho + 1}(t) = 2 B_\rho(t) + D_\rho(t)$. -/
theorem twoLevelB_succ (ρ : ℕ) (t : ℝ) :
    twoLevelB (ρ + 1) t = 2 * twoLevelB ρ t + twoLevelD ρ t := by
  rw [twoLevelB_def, twoLevelB_def, twoLevelD_def]; simp only [pow_succ]; ring

/-- Recurrence $D_{\rho + 1}(t) = 2 D_\rho(t) + B_\rho(t) t^2$. -/
theorem twoLevelD_succ (ρ : ℕ) (t : ℝ) :
    twoLevelD (ρ + 1) t = 2 * twoLevelD ρ t + twoLevelB ρ t * t ^ 2 := by
  rw [twoLevelD_def, twoLevelD_def, twoLevelB_def]; simp only [pow_succ]; ring

/-- Evaluation $B_\rho(0) = 2^\rho$. -/
@[simp, grind =] theorem twoLevelB_eval_zero (ρ : ℕ) : twoLevelB ρ 0 = (2 : ℝ) ^ ρ := by
  rw [twoLevelB_def]; ring

/-- Evaluation $D_\rho(0) = 0$. -/
@[simp, grind =] theorem twoLevelD_eval_zero (ρ : ℕ) : twoLevelD ρ 0 = 0 := by
  rw [twoLevelD_def]; ring

/-- Even symmetry of `twoLevelB` in $t$. -/
@[simp] theorem twoLevelB_neg (ρ : ℕ) (t : ℝ) : twoLevelB ρ (-t) = twoLevelB ρ t := by
  rw [twoLevelB_def, twoLevelB_def, sub_neg_eq_add, ← sub_eq_add_neg, add_comm ((2 - t) ^ ρ)]

/-- Even symmetry of `twoLevelD` in $t$. -/
@[simp] theorem twoLevelD_neg (ρ : ℕ) (t : ℝ) : twoLevelD ρ (-t) = twoLevelD ρ t := by
  rw [twoLevelD_def, twoLevelD_def, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- Lower bound $2^\rho \le B_\rho(t)$ for all $\rho \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem twoLevelB_ge_pow (ρ : ℕ) (t : ℝ) : (2 : ℝ) ^ ρ ≤ twoLevelB ρ t := by
  rw [twoLevelB_def, sub_eq_add_neg, add_pow, add_pow, ← Finset.sum_add_distrib]
  have hterm_nonneg : ∀ k ∈ Finset.range (ρ + 1),
      0 ≤ (2 : ℝ) ^ k * t ^ (ρ - k) * ↑(ρ.choose k) +
        (2 : ℝ) ^ k * (-t) ^ (ρ - k) * ↑(ρ.choose k) := by
    intro k _
    rcases Nat.even_or_odd (ρ - k) with heven | hodd
    · rw [heven.neg_pow]; have := heven.pow_nonneg t; positivity
    · rw [hodd.neg_pow]; exact le_of_eq (by ring)
  have hsingle := Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr (Nat.lt_succ_self ρ))
  rw [Nat.sub_self, pow_zero, pow_zero, Nat.choose_self] at hsingle
  simp only [Nat.cast_one, mul_one] at hsingle; linarith

/-- Strict positivity $0 < B_\rho(t)$ for all $\rho \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem twoLevelB_pos (ρ : ℕ) (t : ℝ) : 0 < twoLevelB ρ t :=
  lt_of_lt_of_le (by positivity) (twoLevelB_ge_pow ρ t)

/-- The Hamiltonian-generated unfolding metric family
$\Theta_\rho(t) = \Theta_0(t) H(t)^\rho$ for the two-level model. -/
noncomputable def twoLevelMetric (ρ : ℕ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hamiltonianMetric (twoLevelMetric0 t) (twoLevelH t) ρ

/-- Definitional expansion of `twoLevelMetric`. -/
theorem twoLevelMetric_def (ρ : ℕ) (t : ℝ) :
    twoLevelMetric ρ t = hamiltonianMetric (twoLevelMetric0 t) (twoLevelH t) ρ := by rfl

/-- Base case $\Theta_0(t)$. -/
@[simp, grind =] theorem twoLevelMetric_zero (t : ℝ) :
    twoLevelMetric 0 t = twoLevelMetric0 t := by rw [twoLevelMetric_def, hamiltonianMetric_zero]

/-- Successor recurrence $\Theta_{\rho + 1}(t) = \Theta_\rho(t) H(t)$. -/
@[simp] theorem twoLevelMetric_succ (ρ : ℕ) (t : ℝ) :
    twoLevelMetric (ρ + 1) t = twoLevelMetric ρ t * twoLevelH t := by
  rw [twoLevelMetric_def, hamiltonianMetric_succ, ← twoLevelMetric_def]

/-- Exact closed form for $\Theta_\rho(t)$ in terms of `twoLevelB` and `twoLevelD`. -/
theorem twoLevelMetric_eq_mat2 (ρ : ℕ) (t : ℝ) :
    twoLevelMetric ρ t =
      mat2 ((twoLevelB ρ t - twoLevelD ρ t : ℝ) : ℂ)
        (-(twoLevelB ρ t : ℂ) * twoLevelSqrt t)
        (-(twoLevelB ρ t : ℂ) * twoLevelSqrt t)
        ((twoLevelB ρ t + twoLevelD ρ t : ℝ) : ℂ) := by
  induction ρ with
  | zero =>
    rw [twoLevelMetric_zero, twoLevelMetric0_def, twoLevelB_zero, twoLevelD_zero]
    push_cast; simp
  | succ ρ ih =>
    rw [twoLevelMetric_succ, ih, twoLevelH_def, mat2_mul, twoLevelB_succ, twoLevelD_succ,
      mat2_eq_iff]
    have hsq := twoLevelSqrt_sq t; push_cast
    exact ⟨by linear_combination (twoLevelB ρ t : ℂ) * hsq, by ring, by ring,
      by linear_combination -(twoLevelB ρ t : ℂ) * hsq⟩

/-- Entrywise evaluation of `twoLevelMetric`. -/
@[simp, grind =] theorem twoLevelMetric_apply (ρ : ℕ) (t : ℝ) (i j : Fin 2) :
    twoLevelMetric ρ t i j =
      mat2 ((twoLevelB ρ t - twoLevelD ρ t : ℝ) : ℂ)
        (-(twoLevelB ρ t : ℂ) * twoLevelSqrt t)
        (-(twoLevelB ρ t : ℂ) * twoLevelSqrt t)
        ((twoLevelB ρ t + twoLevelD ρ t : ℝ) : ℂ) i j := by rw [twoLevelMetric_eq_mat2]

/-- Transpose symmetry $\Theta_\rho(t)^{\mathsf{T}} = \Theta_\rho(t)$ for all $\rho, t$. -/
@[simp] theorem twoLevelMetric_transpose (ρ : ℕ) (t : ℝ) :
    (twoLevelMetric ρ t)ᵀ = twoLevelMetric ρ t := by rw [twoLevelMetric_eq_mat2, mat2_transpose]

/-- Global transpose intertwining $H(t)^{\mathsf{T}} \Theta_\rho(t) = \Theta_\rho(t) H(t)$. -/
theorem twoLevelH_transpose_mul_twoLevelMetric (ρ : ℕ) (t : ℝ) :
    (twoLevelH t)ᵀ * twoLevelMetric ρ t = twoLevelMetric ρ t * twoLevelH t := by
  induction ρ with
  | zero => simpa using twoLevelH_transpose_mul_twoLevelMetric0 t
  | succ ρ ih => rw [twoLevelMetric_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- Trace of $\Theta_\rho(t)$: $\mathrm{tr}(\Theta_\rho(t)) = 2 B_\rho(t)$. -/
@[simp] theorem twoLevelMetric_trace (ρ : ℕ) (t : ℝ) :
    (twoLevelMetric ρ t).trace = ((2 * twoLevelB ρ t : ℝ) : ℂ) := by
  rw [twoLevelMetric_eq_mat2, mat2_trace]; push_cast; ring

/-- Determinant of $\Theta_\rho(t)$: $\det(\Theta_\rho(t)) = t^2 (4 - t^2)^\rho$. -/
@[simp] theorem twoLevelMetric_det (ρ : ℕ) (t : ℝ) :
    (twoLevelMetric ρ t).det = ((t ^ 2 * (4 - t ^ 2) ^ ρ : ℝ) : ℂ) := by
  rw [twoLevelMetric_def, hamiltonianMetric_def, Matrix.det_mul, Matrix.det_pow,
    twoLevelMetric0_det, twoLevelH_det]; push_cast; ring

/-- Real characteristic polynomial $X^2 - 2 B_\rho(t) X + t^2 (4 - t^2)^\rho$. -/
noncomputable def twoLevelRealCharpoly (ρ : ℕ) (t : ℝ) : ℝ[X] :=
  X ^ 2 - C (2 * twoLevelB ρ t) * X + C (t ^ 2 * (4 - t ^ 2) ^ ρ)

/-- Definitional expansion of `twoLevelRealCharpoly`. -/
theorem twoLevelRealCharpoly_def (ρ : ℕ) (t : ℝ) :
    twoLevelRealCharpoly ρ t =
      X ^ 2 - C (2 * twoLevelB ρ t) * X + C (t ^ 2 * (4 - t ^ 2) ^ ρ) := by rfl

/-- Evaluation of `twoLevelRealCharpoly` at a real scalar. -/
@[simp, grind =] theorem twoLevelRealCharpoly_eval (ρ : ℕ) (t x : ℝ) :
    (twoLevelRealCharpoly ρ t).eval x =
      x ^ 2 - 2 * twoLevelB ρ t * x + t ^ 2 * (4 - t ^ 2) ^ ρ := by
  rw [twoLevelRealCharpoly_def]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]

/-- Complex characteristic polynomial of $\Theta_\rho(t)$. -/
theorem twoLevelMetric_charpoly (ρ : ℕ) (t : ℝ) :
    (twoLevelMetric ρ t).charpoly =
      X ^ 2 - C ((2 * twoLevelB ρ t : ℝ) : ℂ) * X +
        C ((t ^ 2 * (4 - t ^ 2) ^ ρ : ℝ) : ℂ) := by
  rw [charpoly_fin_two, twoLevelMetric_trace, twoLevelMetric_det]

/-- `twoLevelMetric ρ t` has characteristic polynomial equal to the complexified
`twoLevelRealCharpoly ρ t`. -/
theorem twoLevelMetric_charpoly_eq_map (ρ : ℕ) (t : ℝ) :
    (twoLevelMetric ρ t).charpoly = (twoLevelRealCharpoly ρ t).map Complex.ofRealHom := by
  rw [twoLevelMetric_charpoly, twoLevelRealCharpoly_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C]; rfl

/-- Real roots of `(twoLevelMetric ρ t).charpoly` agree with roots of `twoLevelRealCharpoly ρ t`.
-/
theorem twoLevelMetric_isRoot_ofReal_iff (ρ : ℕ) (t r : ℝ) :
    (twoLevelMetric ρ t).charpoly.IsRoot (r : ℂ) ↔ (twoLevelRealCharpoly ρ t).IsRoot r := by
  rw [twoLevelMetric_charpoly, twoLevelRealCharpoly_def, Polynomial.IsRoot.def,
    Polynomial.IsRoot.def]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  rw [show ((r : ℂ) ^ 2 - ((2 * twoLevelB ρ t : ℝ) : ℂ) * (r : ℂ) +
      ((t ^ 2 * (4 - t ^ 2) ^ ρ : ℝ) : ℂ)) =
      ((r ^ 2 - 2 * twoLevelB ρ t * r + t ^ 2 * (4 - t ^ 2) ^ ρ : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_eq_zero]

/-- Hermiticity characterization for `twoLevelMetric ρ t`: $\Theta_\rho(t)$ is Hermitian iff
$|t| \le 1$. -/
theorem isHermitian_twoLevelMetric_iff (ρ : ℕ) (t : ℝ) :
    (twoLevelMetric ρ t).IsHermitian ↔ |t| ≤ 1 := by
  rw [IsHermitian, twoLevelMetric_eq_mat2, mat2_conjTranspose, mat2_eq_iff]
  simp only [Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, true_and, and_true]
  have hB_ne : (twoLevelB ρ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (twoLevelB_pos ρ t).ne'
  constructor
  · rintro ⟨h01, _⟩
    have hstar : star (twoLevelSqrt t) = twoLevelSqrt t :=
      mul_left_cancel₀ (neg_ne_zero.mpr hB_ne) (by rw [Complex.star_def]; linear_combination h01)
    by_contra hlt; rw [not_le] at hlt
    have heq : -twoLevelSqrt t = twoLevelSqrt t :=
      (star_twoLevelSqrt_of_one_lt_abs hlt).symm.trans hstar
    linarith [twoLevelSqrt_eq_zero_iff.mp (by linear_combination -heq / 2)]
  · intro ht
    have heq : -(twoLevelB ρ t : ℂ) * (starRingEnd ℂ) (twoLevelSqrt t) =
        -(twoLevelB ρ t : ℂ) * twoLevelSqrt t := by
      rw [← Complex.star_def, star_twoLevelSqrt_of_abs_le_one ht]
    exact ⟨heq, heq⟩

/-- Explicit non-Hermiticity of `twoLevelMetric ρ t` for $|t| > 1$. -/
theorem not_isHermitian_twoLevelMetric_of_one_lt_abs (ρ : ℕ) {t : ℝ} (ht : 1 < |t|) :
    ¬ (twoLevelMetric ρ t).IsHermitian :=
  fun h ↦ (not_le.mpr ht) ((isHermitian_twoLevelMetric_iff ρ t).mp h)

/-- Quasi-Hermiticity characterization for `twoLevelH t` with respect to `twoLevelMetric ρ t`:
`H(t).IsQuasiHermitianWith (Θ_ρ(t))` iff $|t| \le 1$ and $t \ne 0$. -/
theorem isQuasiHermitianWith_twoLevelH_twoLevelMetric_iff (ρ : ℕ) (t : ℝ) :
    (twoLevelH t).IsQuasiHermitianWith (twoLevelMetric ρ t) ↔ |t| ≤ 1 ∧ t ≠ 0 := by
  constructor
  · intro h
    refine ⟨(isHermitian_twoLevelMetric_iff ρ t).mp h.posDef_metric.isHermitian, ?_⟩
    intro ht0; subst ht0
    have hdet : (twoLevelMetric ρ 0).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero
    rw [twoLevelMetric_det] at hdet; simp at hdet
  · rintro ⟨ht_le, ht_ne⟩
    have hH0 := (isQuasiHermitianWith_twoLevelH_twoLevelMetric0_iff t).mpr ⟨ht_le, ht_ne⟩
    let E : Fin 2 → ℝ := vec2 (2 + t) (2 - t)
    have hFin : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> [left; right] <;> rfl
    have hE_inj : Function.Injective E := fun i j hij ↦ by
      rcases hFin i with rfl | rfl <;> rcases hFin j with rfl | rfl
      · rfl
      · simp only [E, vec2_zero, vec2_one] at hij; exact absurd (by linarith) ht_ne
      · simp only [E, vec2_zero, vec2_one] at hij; exact absurd (by linarith) ht_ne
      · rfl
    have hE_pos : ∀ j : Fin 2, 0 < E j := by
      obtain ⟨hl, hr⟩ := abs_le.mp ht_le
      intro j; rcases hFin j with rfl | rfl <;> simp only [E, vec2_zero, vec2_one] <;> linarith
    have hroot : ∀ j : Fin 2, (twoLevelH t).charpoly.IsRoot (E j : ℂ) := fun j ↦ by
      rw [twoLevelH_charpoly, Polynomial.IsRoot.def]
      rcases hFin j with rfl | rfl <;> simp [E]
    rw [twoLevelMetric_def]
    exact isQuasiHermitianWith_hamiltonianMetric_of_distinct_pos_charpoly
      hH0 hE_inj hE_pos hroot ρ

/-- Failure of both Hermiticity and quasi-Hermiticity of `twoLevelMetric ρ t` for $|t| > 1$. -/
theorem twoLevel_unfolding_nonHermitian_for_one_lt (ρ : ℕ) {t : ℝ} (ht : 1 < |t|) :
    ¬ (twoLevelMetric ρ t).IsHermitian ∧
      ¬ (twoLevelH t).IsQuasiHermitianWith (twoLevelMetric ρ t) :=
  ⟨not_isHermitian_twoLevelMetric_of_one_lt_abs ρ ht,
    fun h ↦ (not_le.mpr ht) ((isQuasiHermitianWith_twoLevelH_twoLevelMetric_iff ρ t).mp h).1⟩

/-- Exceptional-point scaling identity at $t = 0$: $\Theta_\rho(0) = 2^\rho \Theta_0(0)$. -/
theorem twoLevelMetric_zero_eq_smul (ρ : ℕ) :
    twoLevelMetric ρ 0 = ((2 : ℂ) ^ ρ) • twoLevelMetric0 0 := by
  rw [twoLevelMetric_eq_mat2, twoLevelMetric0_def, mat2_smul, twoLevelB_eval_zero,
    twoLevelD_eval_zero, twoLevelSqrt_zero]; push_cast; simp

/-- Rescaled metric identity at $t = 0$: $2^{-\rho} \Theta_\rho(0) = \Theta_0(0)$. -/
theorem twoLevelMetric_rescaled_zero (ρ : ℕ) :
    (((2 : ℂ) ^ ρ)⁻¹) • twoLevelMetric ρ 0 = twoLevelMetric0 0 := by
  rw [twoLevelMetric_zero_eq_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Every rescaled metric $2^{-\rho} \Theta_\rho(0)$ has characteristic polynomial $(X - 2) X$. -/
theorem twoLevelMetric_rescaled_zero_charpoly (ρ : ℕ) :
    ((((2 : ℂ) ^ ρ)⁻¹) • twoLevelMetric ρ 0).charpoly = (X - C (2 : ℂ)) * (X - C (0 : ℂ)) := by
  rw [twoLevelMetric_rescaled_zero, twoLevelMetric0_charpoly_factor, twoLevelSqrt_zero]; norm_num

/-- Singularity at $|t| = 2$ for every $\rho \ge 1$: $\det \Theta_\rho(t) = 0$. -/
theorem twoLevelMetric_det_two_eq_zero {ρ : ℕ} (hρ : 1 ≤ ρ) {t : ℝ} (ht : |t| = 2) :
    (twoLevelMetric ρ t).det = 0 := by
  have hsq : t ^ 2 = 4 := by have := congrArg (· ^ 2) ht; rw [sq_abs] at this; linarith
  rw [twoLevelMetric_det, hsq, sub_self, zero_pow (by omega), mul_zero, Complex.ofReal_zero]

end GeneralUnfolding

/-! ### Part 2: Explicit Formulas and Eigenvalue Regimes for $\rho = 1, 2, 3, 4$ -/

section CaseRho1

/-- Closed-form matrix $\Theta_1(t)$. -/
theorem twoLevelMetric_one (t : ℝ) :
    twoLevelMetric 1 t =
      mat2 ((2 - t ^ 2 : ℝ) : ℂ) (-2 * twoLevelSqrt t)
        (-2 * twoLevelSqrt t) ((2 + t ^ 2 : ℝ) : ℂ) := by
  rw [twoLevelMetric_eq_mat2, twoLevelB_one, twoLevelD_one]; push_cast; ring_nf

/-- Explicit factorization of `twoLevelRealCharpoly 1 t` with roots $4 - t^2$ and $t^2$. -/
theorem twoLevelRealCharpoly_one (t : ℝ) :
    twoLevelRealCharpoly 1 t = (X - C (4 - t ^ 2)) * (X - C (t ^ 2)) := by
  rw [twoLevelRealCharpoly_def, twoLevelB_one]
  simp only [pow_one, map_sub, map_mul, map_pow, map_ofNat]; ring

/-- Complex characteristic polynomial of $\Theta_1(t)$. -/
theorem twoLevelMetric_one_charpoly (t : ℝ) :
    (twoLevelMetric 1 t).charpoly =
      (X - C ((4 - t ^ 2 : ℝ) : ℂ)) * (X - C ((t ^ 2 : ℝ) : ℂ)) := by
  rw [twoLevelMetric_charpoly_eq_map, twoLevelRealCharpoly_one]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl

/-- For $\rho = 1$, both eigenvalues $4 - t^2$ and $t^2$ are strictly positive iff
$0 < |t| < 2$. -/
theorem twoLevelRealCharpoly_one_roots_pos_iff (t : ℝ) :
    (0 < 4 - t ^ 2 ∧ 0 < t ^ 2) ↔ 0 < |t| ∧ |t| < 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨abs_pos.mpr (sq_pos_iff.mp h2), ?_⟩
    rw [← sq_abs] at h1; nlinarith [abs_nonneg t]
  · rintro ⟨h0, h2⟩; rw [← sq_abs t]; exact ⟨by nlinarith [abs_nonneg t], sq_pos_of_pos h0⟩

/-- All real roots of `twoLevelRealCharpoly 1 t` are strictly positive iff $0 < |t| < 2$. -/
theorem twoLevelRealCharpoly_one_all_roots_pos_iff (t : ℝ) :
    (∀ r : ℝ, (twoLevelRealCharpoly 1 t).IsRoot r → 0 < r) ↔ 0 < |t| ∧ |t| < 2 := by
  rw [twoLevelRealCharpoly_one]
  constructor
  · intro h
    exact (twoLevelRealCharpoly_one_roots_pos_iff t).mp
      ⟨h (4 - t ^ 2) (by simp [Polynomial.IsRoot.def]),
        h (t ^ 2) (by simp [Polynomial.IsRoot.def])⟩
  · intro ht r hr
    obtain ⟨h1, h2⟩ := (twoLevelRealCharpoly_one_roots_pos_iff t).mpr ht
    simp only [Polynomial.IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero,
      sub_eq_zero] at hr
    rcases hr with rfl | rfl <;> assumption

/-- Indefinite Krein regime for $\rho = 1$ when $|t| > 2$: $4 - t^2 < 0 < t^2$. -/
theorem twoLevelRealCharpoly_one_indefinite_of_two_lt_abs {t : ℝ} (ht : 2 < |t|) :
    4 - t ^ 2 < 0 ∧ 0 < t ^ 2 ∧
      (twoLevelRealCharpoly 1 t).IsRoot (4 - t ^ 2) ∧
        (twoLevelRealCharpoly 1 t).IsRoot (t ^ 2) := by
  rw [← sq_abs t]
  refine ⟨by nlinarith [abs_nonneg t], by nlinarith [abs_nonneg t], ?_, ?_⟩
  · rw [twoLevelRealCharpoly_one, Polynomial.IsRoot.def]; simp [sq_abs]
  · rw [twoLevelRealCharpoly_one, Polynomial.IsRoot.def]; simp [sq_abs]

end CaseRho1

private theorem twoLevel_even_det_pos_iff (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    0 < t ^ 2 * (4 - t ^ 2) ^ (2 * k) ↔ t ≠ 0 ∧ |t| ≠ 2 := by
  rw [pow_mul]
  constructor
  · intro hpos
    refine ⟨fun h0 ↦ by subst h0; linarith, fun h2 ↦ ?_⟩
    have hsq : t ^ 2 = 4 := by rw [← sq_abs t, h2]; norm_num
    rw [hsq, sub_self, zero_pow two_ne_zero, zero_pow (by omega), mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨ht0, ht2⟩
    have h4_ne : 4 - t ^ 2 ≠ 0 := by
      intro h0; apply ht2; rw [← sq_abs t] at h0
      rcases mul_eq_zero.mp (by linarith : (|t| - 2) * (|t| + 2) = 0) with h | h <;>
        linarith [abs_nonneg t]
    exact mul_pos (sq_pos_iff.mpr ht0) (pow_pos (sq_pos_iff.mpr h4_ne) k)

section CaseRho2

private theorem twoLevelB_two (t : ℝ) : twoLevelB 2 t = 4 + t ^ 2 := by
  rw [twoLevelB_succ, twoLevelB_one, twoLevelD_one]; ring

private theorem twoLevelD_two (t : ℝ) : twoLevelD 2 t = 4 * t ^ 2 := by
  rw [twoLevelD_succ, twoLevelB_one, twoLevelD_one]; ring

/-- Closed-form matrix $\Theta_2(t)$. -/
theorem twoLevelMetric_two (t : ℝ) :
    twoLevelMetric 2 t =
      mat2 ((4 - 3 * t ^ 2 : ℝ) : ℂ)
        (-4 * twoLevelSqrt t - (t : ℂ) ^ 2 * twoLevelSqrt t)
        (-4 * twoLevelSqrt t - (t : ℂ) ^ 2 * twoLevelSqrt t)
        ((4 + 5 * t ^ 2 : ℝ) : ℂ) := by
  rw [twoLevelMetric_eq_mat2, twoLevelB_two, twoLevelD_two, mat2_eq_iff]
  push_cast; refine ⟨by ring, by ring, by ring, by ring⟩

/-- Discriminant of `twoLevelRealCharpoly 2 t`: $4 (16 - 8 t^2 + 9 t^4 - t^6)$. -/
theorem twoLevelRealCharpoly_two_disc (t : ℝ) :
    (2 * twoLevelB 2 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 2) =
      4 * (16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6) := by rw [twoLevelB_two]; ring

/-- Cubic factorization $16 - 8t^2 + 9t^4 - t^6 = -(t^3 - t^2 - 4t - 4)(t^3 + t^2 - 4t + 4)$. -/
theorem twoLevel_two_disc_factor (t : ℝ) :
    16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6 =
      -(t ^ 3 - t ^ 2 - 4 * t - 4) * (t ^ 3 + t ^ 2 - 4 * t + 4) := by ring

/-- Exact Cardano threshold $t_2$ for $\rho = 2$:
$t_2 = \frac{1}{3}\bigl(1 + \sqrt[3]{73 + 6\sqrt{87}} + 13/\sqrt[3]{73 + 6\sqrt{87}}\bigr)$. -/
noncomputable def t₂ : ℝ :=
  (1 + (73 + 6 * Real.sqrt 87) ^ ((1 : ℝ) / 3) +
    13 / (73 + 6 * Real.sqrt 87) ^ ((1 : ℝ) / 3)) / 3

/-- Definitional expansion of `t₂`. -/
theorem t₂_def : t₂ = (1 + (73 + 6 * Real.sqrt 87) ^ ((1 : ℝ) / 3) +
    13 / (73 + 6 * Real.sqrt 87) ^ ((1 : ℝ) / 3)) / 3 := by rfl

/-- Three-times identity $3 t_2 = 1 + (73 + 6\sqrt{87})^{1/3} + 13 / (73 + 6\sqrt{87})^{1/3}$.
-/
theorem three_mul_t₂ : 3 * t₂ = 1 + (73 + 6 * Real.sqrt 87) ^ ((1 : ℝ) / 3) +
    13 / (73 + 6 * Real.sqrt 87) ^ ((1 : ℝ) / 3) := by rw [t₂_def]; ring

/-- Identity connecting `t₂` to `Real.cardanoRoot (-39) (-146)`. -/
theorem t₂_eq_cardanoRoot : t₂ = (1 + Real.cardanoRoot (-39) (-146)) / 3 := by
  have hsqrt : Real.sqrt (Real.depressedCubicRadicand (-39) (-146)) = 6 * Real.sqrt 87 := by
    rw [Real.depressedCubicRadicand_def, show (-146 : ℝ) ^ 2 / 4 + (-39) ^ 3 / 27 =
        6 ^ 2 * 87 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hpos1 : 0 ≤ 73 + 6 * Real.sqrt 87 := by linarith [Real.sqrt_nonneg 87]
  have hprod : Real.signedCbrt (73 + 6 * Real.sqrt 87) *
      Real.signedCbrt (73 - 6 * Real.sqrt 87) = 13 := by
    rw [← Real.signedCbrt_mul]
    have hsq : (Real.sqrt 87) ^ 2 = 87 := Real.sq_sqrt (by norm_num)
    rw [show (73 + 6 * Real.sqrt 87) * (73 - 6 * Real.sqrt 87) = (13 : ℝ) ^ 3 by
      linarith [show (73 + 6 * Real.sqrt 87) * (73 - 6 * Real.sqrt 87) =
        73 ^ 2 - 36 * (Real.sqrt 87) ^ 2 by ring], Real.signedCbrt_cube]
  have hne : Real.signedCbrt (73 + 6 * Real.sqrt 87) ≠ 0 :=
    (Real.signedCbrt_pos_iff.mpr (by linarith [Real.sqrt_nonneg 87])).ne'
  have hdiv : Real.signedCbrt (73 - 6 * Real.sqrt 87) =
      13 / (73 + 6 * Real.sqrt 87) ^ ((1 : ℝ) / 3) := by
    rw [← Real.signedCbrt_of_nonneg hpos1]
    exact eq_div_of_mul_eq hne (by simpa [mul_comm] using hprod)
  rw [Real.cardanoRoot_def, hsqrt, show -(-146 : ℝ) / 2 + 6 * Real.sqrt 87 =
      73 + 6 * Real.sqrt 87 by ring,
    show -(-146 : ℝ) / 2 - 6 * Real.sqrt 87 = 73 - 6 * Real.sqrt 87 by ring,
    Real.signedCbrt_of_nonneg hpos1, hdiv, t₂_def]; ring

/-- `t₂` solves $t_2^3 - t_2^2 - 4 t_2 - 4 = 0$. -/
theorem t₂_cubic_eq_zero : t₂ ^ 3 - t₂ ^ 2 - 4 * t₂ - 4 = 0 := by
  have hroot := Real.depressedCubic_cardanoRoot (p := -39) (q := -146) (by
    rw [Real.depressedCubicDiscriminant_def]; norm_num)
  rw [Real.depressedCubic_def] at hroot
  have hrel : 3 * t₂ - 1 = Real.cardanoRoot (-39) (-146) := by rw [t₂_eq_cardanoRoot]; ring
  linarith [hrel ▸ hroot, show 27 * (t₂ ^ 3 - t₂ ^ 2 - 4 * t₂ - 4) =
    (3 * t₂ - 1) ^ 3 + (-39) * (3 * t₂ - 1) + (-146) by ring]

/-- Uniqueness of the real root of $t^3 - t^2 - 4t - 4 = 0$. -/
theorem t₂_unique_real_root (t : ℝ) : t ^ 3 - t ^ 2 - 4 * t - 4 = 0 ↔ t = t₂ := by
  have hΔ : Real.depressedCubicDiscriminant (-39) (-146) < 0 := by
    rw [Real.depressedCubicDiscriminant_def]; norm_num
  have hrel : Real.depressedCubic (-39) (-146) (3 * t - 1) =
      27 * (t ^ 3 - t ^ 2 - 4 * t - 4) := by rw [Real.depressedCubic_def]; ring
  rw [show t ^ 3 - t ^ 2 - 4 * t - 4 = 0 ↔
      Real.depressedCubic (-39) (-146) (3 * t - 1) = 0 by constructor <;> intro h <;> linarith,
    Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ,
    show Real.cardanoRoot (-39) (-146) = 3 * t₂ - 1 by rw [t₂_eq_cardanoRoot]; ring]
  constructor <;> intro h <;> linarith

/-- Numerical bounds $2.875129 < t_2 < 2.875130$. -/
theorem t₂_bounds : 2.875129 < t₂ ∧ t₂ < 2.875130 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 - t ^ 2 - 4 * t - 4
  have hivt := intermediate_value_Ioo
    (by norm_num : (2.875129 : ℝ) ≤ 2.875130) (by fun_prop : Continuous f).continuousOn
  obtain ⟨r, hr_mem, hr_eq⟩ := hivt (show (0 : ℝ) ∈ Set.Ioo (f 2.875129) (f 2.875130) from
    ⟨by dsimp [f]; norm_num, by dsimp [f]; norm_num⟩)
  have hrt2 : r = t₂ := (t₂_unique_real_root r).mp hr_eq
  subst hrt2; exact hr_mem

private theorem t₂_cubic_sign_aux (t : ℝ) :
    t ^ 3 - t ^ 2 - 4 * t - 4 =
      (t - t₂) * ((t + (t₂ - 1) / 2) ^ 2 + (3 * t₂ ^ 2 - 2 * t₂ - 17) / 4) := by
  linear_combination t₂_cubic_eq_zero

private theorem t₂_quad_factor_pos (t : ℝ) :
    0 < (t + (t₂ - 1) / 2) ^ 2 + (3 * t₂ ^ 2 - 2 * t₂ - 17) / 4 := by
  have h1 : 2.875129 < t₂ := t₂_bounds.1
  have hdisc : 0 < 3 * t₂ ^ 2 - 2 * t₂ - 17 := by nlinarith
  nlinarith [sq_nonneg (t + (t₂ - 1) / 2)]

private theorem twoLevel_two_disc_prod_eq (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ 16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6 = (t₂ ^ 2 - t ^ 2) * c := by
  refine ⟨((t + (t₂ - 1) / 2) ^ 2 + (3 * t₂ ^ 2 - 2 * t₂ - 17) / 4) *
      ((-t + (t₂ - 1) / 2) ^ 2 + (3 * t₂ ^ 2 - 2 * t₂ - 17) / 4),
    mul_pos (t₂_quad_factor_pos t) (t₂_quad_factor_pos (-t)), ?_⟩
  rw [twoLevel_two_disc_factor, t₂_cubic_sign_aux t,
    show t ^ 3 + t ^ 2 - 4 * t + 4 = (t + t₂) *
      ((-t + (t₂ - 1) / 2) ^ 2 + (3 * t₂ ^ 2 - 2 * t₂ - 17) / 4) by
      have := t₂_cubic_sign_aux (-t); linear_combination -this]; ring

/-- Sign characterization: $0 < 16 - 8t^2 + 9t^4 - t^6$ iff $|t| < t_2$. -/
theorem twoLevel_two_disc_pos_iff (t : ℝ) :
    0 < 16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6 ↔ |t| < t₂ := by
  obtain ⟨c, hc_pos, heq⟩ := twoLevel_two_disc_prod_eq t
  rw [heq, mul_pos_iff_of_pos_right hc_pos, ← sq_abs t]
  have ht2_pos : 0 < t₂ := by linarith [t₂_bounds.1]
  constructor <;> intro h <;> nlinarith [abs_nonneg t]

/-- Negativity characterization: $16 - 8t^2 + 9t^4 - t^6 < 0$ iff $t_2 < |t|$. -/
theorem twoLevel_two_disc_neg_iff (t : ℝ) :
    16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6 < 0 ↔ t₂ < |t| := by
  obtain ⟨c, hc_pos, heq⟩ := twoLevel_two_disc_prod_eq t
  rw [heq, mul_neg_iff, ← sq_abs t]
  have ht2_pos : 0 < t₂ := by linarith [t₂_bounds.1]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.2 (not_lt.mpr hc_pos.le))
    (fun h2 ↦ by nlinarith [abs_nonneg t]), fun h ↦ Or.inr ⟨by nlinarith [abs_nonneg t], hc_pos⟩⟩

/-- Nonnegativity of the $\rho = 2$ discriminant factor iff $|t| \le t_2$. -/
theorem twoLevel_two_disc_nonneg_iff (t : ℝ) :
    0 ≤ 16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6 ↔ |t| ≤ t₂ := by
  rw [← not_lt, twoLevel_two_disc_neg_iff, not_lt]

private theorem twoLevel_two_disc_sqrt (t : ℝ) :
    Real.sqrt ((2 * twoLevelB 2 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 2)) =
      2 * Real.sqrt (16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6) := by
  rw [twoLevelRealCharpoly_two_disc, show 4 * (16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6) =
      2 ^ 2 * (16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Explicit real factorization of `twoLevelRealCharpoly 2 t` for $|t| \le t_2$. -/
theorem twoLevelRealCharpoly_two_factor {t : ℝ} (ht : |t| ≤ t₂) :
    twoLevelRealCharpoly 2 t =
      (X - C (4 + t ^ 2 + Real.sqrt (16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6))) *
        (X - C (4 + t ^ 2 - Real.sqrt (16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6))) := by
  have hdisc : 0 ≤ (2 * twoLevelB 2 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 2) := by
    rw [twoLevelRealCharpoly_two_disc]; linarith [(twoLevel_two_disc_nonneg_iff t).mpr ht]
  rw [twoLevelRealCharpoly_def, quad_factor_of_disc_nonneg hdisc,
    twoLevel_two_disc_sqrt, twoLevelB_two]
  set s := Real.sqrt (16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6)
  rw [show (2 * (4 + t ^ 2) + 2 * s) / 2 = 4 + t ^ 2 + s by ring,
    show (2 * (4 + t ^ 2) - 2 * s) / 2 = 4 + t ^ 2 - s by ring]

/-- Both real eigenvalues of $\Theta_2(t)$ are strictly positive whenever
$t \ne 0$, $|t| \ne 2$, and $|t| \le t_2$. -/
theorem twoLevelRealCharpoly_two_roots_pos_iff {t : ℝ} (ht : |t| ≤ t₂) :
    (0 < 4 + t ^ 2 + Real.sqrt (16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6) ∧
      0 < 4 + t ^ 2 - Real.sqrt (16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6)) ↔ t ≠ 0 ∧ |t| ≠ 2 := by
  set d := 16 - 8 * t ^ 2 + 9 * t ^ 4 - t ^ 6
  have hsq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt ((twoLevel_two_disc_nonneg_iff t).mpr ht)
  have hup : 0 < 4 + t ^ 2 + Real.sqrt d := by have := Real.sqrt_nonneg d; positivity
  have hprod : (4 + t ^ 2 - Real.sqrt d) * (4 + t ^ 2 + Real.sqrt d) =
      t ^ 2 * (4 - t ^ 2) ^ (2 * 1) := by
    have : (4 + t ^ 2 - Real.sqrt d) * (4 + t ^ 2 + Real.sqrt d) =
        (4 + t ^ 2) ^ 2 - (Real.sqrt d) ^ 2 := by ring
    rw [this, hsq]; dsimp [d]; ring
  rw [and_iff_right hup, ← mul_pos_iff_of_pos_right hup, hprod]
  exact twoLevel_even_det_pos_iff 1 (by decide) t

/-- On $(0, 2) \cup (2, t_2)$, `twoLevelRealCharpoly 2 t` has two strictly positive roots. -/
theorem twoLevelRealCharpoly_two_pos_of_mem_unfolding {t : ℝ}
    (ht : (0 < t ∧ t < 2) ∨ (2 < t ∧ t < t₂)) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      twoLevelRealCharpoly 2 t = (X - C r₁) * (X - C r₂) := by
  have ⟨hle, hne⟩ : |t| ≤ t₂ ∧ t ≠ 0 ∧ |t| ≠ 2 := by
    rcases ht with ⟨h0, h2⟩ | ⟨h2, ht2⟩ <;> rw [abs_of_pos (by linarith)] <;>
      exact ⟨by linarith [t₂_bounds.1], by linarith, by linarith⟩
  obtain ⟨hp, hm⟩ := (twoLevelRealCharpoly_two_roots_pos_iff hle).mpr hne
  exact ⟨_, _, hp, hm, twoLevelRealCharpoly_two_factor hle⟩

/-- Complexification for $\rho = 2$: for $|t| > t_2$ (in particular $t > t_2$),
`twoLevelRealCharpoly 2 t` has no real roots. -/
theorem twoLevelRealCharpoly_two_no_real_root_of_lt {t : ℝ} (ht : t₂ < |t|) (r : ℝ) :
    ¬ (twoLevelRealCharpoly 2 t).IsRoot r := by
  rw [twoLevelRealCharpoly_def]
  refine quad_no_real_root_of_disc_neg ?_ r
  rw [twoLevelRealCharpoly_two_disc]; linarith [(twoLevel_two_disc_neg_iff t).mpr ht]

end CaseRho2

section CaseRho3

private theorem twoLevelB_three (t : ℝ) : twoLevelB 3 t = 8 + 6 * t ^ 2 := by
  rw [twoLevelB_succ, twoLevelB_two, twoLevelD_two]; ring

private theorem twoLevelD_three (t : ℝ) : twoLevelD 3 t = 12 * t ^ 2 + t ^ 4 := by
  rw [twoLevelD_succ, twoLevelB_two, twoLevelD_two]; ring

/-- Closed-form matrix $\Theta_3(t)$. -/
theorem twoLevelMetric_three (t : ℝ) :
    twoLevelMetric 3 t =
      mat2 ((8 - 6 * t ^ 2 - t ^ 4 : ℝ) : ℂ)
        (-8 * twoLevelSqrt t - 6 * (t : ℂ) ^ 2 * twoLevelSqrt t)
        (-8 * twoLevelSqrt t - 6 * (t : ℂ) ^ 2 * twoLevelSqrt t)
        ((8 + 18 * t ^ 2 + t ^ 4 : ℝ) : ℂ) := by
  rw [twoLevelMetric_eq_mat2, twoLevelB_three, twoLevelD_three, mat2_eq_iff]
  push_cast; refine ⟨by ring, by ring, by ring, by ring⟩

/-- Discriminant of `twoLevelRealCharpoly 3 t`: $4 (64 + 32 t^2 + 84 t^4 - 12 t^6 + t^8)$. -/
theorem twoLevelRealCharpoly_three_disc (t : ℝ) :
    (2 * twoLevelB 3 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 3) =
      4 * (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8) := by rw [twoLevelB_three]; ring

/-- The $\rho = 3$ discriminant polynomial is strictly positive for every $t \in \mathbb{R}$. -/
theorem twoLevel_three_disc_pos (t : ℝ) :
    0 < 64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8 := by
  have hid : 64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8 =
      64 + 32 * t ^ 2 + 48 * t ^ 4 + t ^ 4 * (t ^ 2 - 6) ^ 2 := by ring
  rw [hid]; positivity

private theorem twoLevel_three_disc_sqrt (t : ℝ) :
    Real.sqrt ((2 * twoLevelB 3 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 3)) =
      2 * Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8) := by
  rw [twoLevelRealCharpoly_three_disc,
    show 4 * (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8) =
      2 ^ 2 * (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private theorem twoLevel_three_lower_root_eq (t : ℝ) :
    8 + 6 * t ^ 2 - Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8) =
      (2 * twoLevelB 3 t -
        Real.sqrt ((2 * twoLevelB 3 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 3))) / 2 := by
  rw [twoLevel_three_disc_sqrt, twoLevelB_three]; ring

/-- For $\rho = 3$, `twoLevelRealCharpoly 3 t` splits over $\mathbb{R}$ for every
$t \in \mathbb{R}$. -/
theorem twoLevelRealCharpoly_three_factor (t : ℝ) :
    twoLevelRealCharpoly 3 t =
      (X - C (8 + 6 * t ^ 2 +
          Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8))) *
        (X - C (8 + 6 * t ^ 2 -
          Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8))) := by
  have hdisc : 0 ≤ (2 * twoLevelB 3 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 3) := by
    rw [twoLevelRealCharpoly_three_disc]; linarith [twoLevel_three_disc_pos t]
  rw [twoLevelRealCharpoly_def, quad_factor_of_disc_nonneg hdisc,
    twoLevel_three_disc_sqrt, twoLevelB_three]
  set s := Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8)
  rw [show (2 * (8 + 6 * t ^ 2) + 2 * s) / 2 = 8 + 6 * t ^ 2 + s by ring,
    show (2 * (8 + 6 * t ^ 2) - 2 * s) / 2 = 8 + 6 * t ^ 2 - s by ring]

/-- For $\rho = 3$, both real eigenvalues are strictly positive iff $0 < |t| < 2$. -/
theorem twoLevelRealCharpoly_three_roots_pos_iff (t : ℝ) :
    (0 < 8 + 6 * t ^ 2 + Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8) ∧
      0 < 8 + 6 * t ^ 2 - Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8)) ↔
      0 < |t| ∧ |t| < 2 := by
  have htr : 0 < 2 * twoLevelB 3 t := by rw [twoLevelB_three]; positivity
  have hdisc : 0 ≤ (2 * twoLevelB 3 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 3) := by
    rw [twoLevelRealCharpoly_three_disc]; linarith [twoLevel_three_disc_pos t]
  have hup : 0 < 8 + 6 * t ^ 2 +
      Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8) := by
    linarith [sq_nonneg t, Real.sqrt_nonneg (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8)]
  rw [and_iff_right hup, twoLevel_three_lower_root_eq,
    quad_lower_root_pos_iff htr hdisc, ← sq_abs t]
  constructor
  · intro hpos
    have h4 : 0 < 4 - |t| ^ 2 := by
      by_contra hle; rw [not_lt] at hle
      have hpow : (4 - |t| ^ 2) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) hle
      nlinarith [sq_nonneg |t|]
    have ht0 : |t| ≠ 0 := fun h0 ↦ by rw [h0] at hpos; linarith
    exact ⟨lt_of_le_of_ne (abs_nonneg t) ht0.symm, by nlinarith [abs_nonneg t]⟩
  · rintro ⟨h0, h2⟩; exact mul_pos (sq_pos_of_pos h0) (pow_pos (by nlinarith [abs_nonneg t]) 3)

/-- Indefinite Krein regime for $\rho = 3$ when $|t| > 2$: $\theta_- < 0 < \theta_+$. -/
theorem twoLevelRealCharpoly_three_indefinite_of_two_lt_abs {t : ℝ} (ht : 2 < |t|) :
    8 + 6 * t ^ 2 - Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8) < 0 ∧
      0 < 8 + 6 * t ^ 2 + Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8) := by
  have htr : 0 < 2 * twoLevelB 3 t := by rw [twoLevelB_three]; positivity
  have hdisc : 0 ≤ (2 * twoLevelB 3 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 3) := by
    rw [twoLevelRealCharpoly_three_disc]; linarith [twoLevel_three_disc_pos t]
  have hdet_neg : t ^ 2 * (4 - t ^ 2) ^ 3 < 0 := by
    rw [← sq_abs t]
    have h4 : 4 - |t| ^ 2 < 0 := by nlinarith [abs_nonneg t]
    exact mul_neg_of_pos_of_neg (by nlinarith [abs_nonneg t]) (by nlinarith [sq_pos_of_neg h4])
  have hnn : 0 ≤ Real.sqrt (64 + 32 * t ^ 2 + 84 * t ^ 4 - 12 * t ^ 6 + t ^ 8) :=
    Real.sqrt_nonneg _
  refine ⟨?_, by linarith [sq_nonneg t]⟩
  rw [twoLevel_three_lower_root_eq]; exact (quad_lower_root_neg_iff htr hdisc).mpr hdet_neg

end CaseRho3

section CaseRho4

private theorem twoLevelB_four (t : ℝ) : twoLevelB 4 t = 16 + 24 * t ^ 2 + t ^ 4 := by
  rw [twoLevelB_succ, twoLevelB_three, twoLevelD_three]; ring

private theorem twoLevelD_four (t : ℝ) : twoLevelD 4 t = 32 * t ^ 2 + 8 * t ^ 4 := by
  rw [twoLevelD_succ, twoLevelB_three, twoLevelD_three]; ring

/-- Closed-form matrix $\Theta_4(t)$. -/
theorem twoLevelMetric_four (t : ℝ) :
    twoLevelMetric 4 t =
      mat2 ((16 - 8 * t ^ 2 - 7 * t ^ 4 : ℝ) : ℂ)
        (-16 * twoLevelSqrt t - 24 * (t : ℂ) ^ 2 * twoLevelSqrt t -
          (t : ℂ) ^ 4 * twoLevelSqrt t)
        (-16 * twoLevelSqrt t - 24 * (t : ℂ) ^ 2 * twoLevelSqrt t -
          (t : ℂ) ^ 4 * twoLevelSqrt t)
        ((16 + 56 * t ^ 2 + 9 * t ^ 4 : ℝ) : ℂ) := by
  rw [twoLevelMetric_eq_mat2, twoLevelB_four, twoLevelD_four, mat2_eq_iff]
  push_cast; refine ⟨by ring, by ring, by ring, by ring⟩

/-- Quintic polynomial $Q_4(u) = 256 + 512 u + 864 u^2 - 48 u^3 + 17 u^4 - u^5$. -/
noncomputable def twoLevelQ4 (u : ℝ) : ℝ :=
  256 + 512 * u + 864 * u ^ 2 - 48 * u ^ 3 + 17 * u ^ 4 - u ^ 5

/-- Definitional expansion of `twoLevelQ4`. -/
theorem twoLevelQ4_def (u : ℝ) :
    twoLevelQ4 u = 256 + 512 * u + 864 * u ^ 2 - 48 * u ^ 3 + 17 * u ^ 4 - u ^ 5 := by rfl

/-- Evaluation of `twoLevelQ4` at $u = 0$. -/
@[simp, grind =] theorem twoLevelQ4_zero : twoLevelQ4 0 = 256 := by rw [twoLevelQ4_def]; norm_num

/-- Discriminant of `twoLevelRealCharpoly 4 t`: $\mathrm{tr}^2 - 4\det = 4 Q_4(t^2)$. -/
theorem twoLevelRealCharpoly_four_disc (t : ℝ) :
    (2 * twoLevelB 4 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 4) = 4 * twoLevelQ4 (t ^ 2) := by
  rw [twoLevelB_four, twoLevelQ4_def]; ring

/-- Positivity $256 \le Q_4(u)$ on $[0, 17]$. -/
theorem twoLevelQ4_pos_on_zero_seventeen {u : ℝ} (hu0 : 0 ≤ u) (hu17 : u ≤ 17) :
    256 ≤ twoLevelQ4 u := by
  rw [twoLevelQ4_def, show 256 + 512 * u + 864 * u ^ 2 - 48 * u ^ 3 + 17 * u ^ 4 - u ^ 5 =
      256 + 512 * u + u ^ 2 * (864 - 48 * u) + u ^ 4 * (17 - u) by ring]
  have h2 : 0 ≤ u ^ 2 * (864 - 48 * u) := mul_nonneg (sq_nonneg u) (by linarith)
  have h3 : 0 ≤ u ^ 4 * (17 - u) := mul_nonneg (pow_nonneg hu0 4) (by linarith)
  linarith

/-- Shifted expansion of `twoLevelQ4` around $u = 16$. -/
theorem twoLevelQ4_shift_sixteen (v : ℝ) :
    twoLevelQ4 (16 + v) =
      98560 - (57856 * v + 16288 * v ^ 2 + 1520 * v ^ 3 + 63 * v ^ 4 + v ^ 5) := by
  rw [twoLevelQ4_def]; ring

/-- Strict anti-monotonicity of `twoLevelQ4` on $[16, \infty)$. -/
theorem twoLevelQ4_strictAntiOn_Ici_sixteen : StrictAntiOn twoLevelQ4 (Set.Ici 16) := by
  intro u1 hu1 u2 hu2 hlt
  set v1 : ℝ := u1 - 16
  set v2 : ℝ := u2 - 16
  have hv1 : 0 ≤ v1 := sub_nonneg.mpr hu1
  have hvlt : v1 < v2 := sub_lt_sub_right hlt 16
  rw [show u1 = 16 + v1 by ring, show u2 = 16 + v2 by ring,
    twoLevelQ4_shift_sixteen, twoLevelQ4_shift_sixteen]
  have hp := fun k (hk : k ≠ 0) ↦ pow_lt_pow_left₀ hvlt hv1 hk
  linarith [hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num)]

/-- Lower endpoint sign: $0 < Q_4(4.150651^2)$. -/
theorem twoLevelQ4_lower_eval : 0 < twoLevelQ4 (4.150651 ^ 2) := by rw [twoLevelQ4_def]; norm_num

/-- Upper endpoint sign: $Q_4(4.150652^2) < 0$. -/
theorem twoLevelQ4_upper_eval : twoLevelQ4 (4.150652 ^ 2) < 0 := by rw [twoLevelQ4_def]; norm_num

/-- Existence of a root of `twoLevelQ4` in $(4.150651^2, 4.150652^2)$. -/
theorem twoLevelQ4_exists_root_Ioo :
    ∃ u : ℝ, 4.150651 ^ 2 < u ∧ u < 4.150652 ^ 2 ∧ twoLevelQ4 u = 0 := by
  have hcont : Continuous twoLevelQ4 := by
    rw [show twoLevelQ4 = fun u ↦
      256 + 512 * u + 864 * u ^ 2 - 48 * u ^ 3 + 17 * u ^ 4 - u ^ 5 from funext twoLevelQ4_def]
    fun_prop
  have hivt := intermediate_value_Ioo' (by norm_num : (4.150651 : ℝ) ^ 2 ≤ 4.150652 ^ 2)
    hcont.continuousOn
  obtain ⟨u, hu_mem, hu_eq⟩ := hivt ⟨twoLevelQ4_upper_eval, twoLevelQ4_lower_eval⟩
  exact ⟨u, hu_mem.1, hu_mem.2, hu_eq⟩

/-- Unique positive threshold $t_4 \in (4.150651, 4.150652)$ where $Q_4(t_4^2) = 0$. -/
noncomputable def t₄ : ℝ := Real.sqrt (Classical.choose twoLevelQ4_exists_root_Ioo)

/-- Definitional expansion of `t₄`. -/
theorem t₄_def : t₄ = Real.sqrt (Classical.choose twoLevelQ4_exists_root_Ioo) := by rfl

/-- Quintic root equation $Q_4(t_4^2) = 0$. -/
theorem t₄_sq_root : twoLevelQ4 (t₄ ^ 2) = 0 := by
  have hspec := Classical.choose_spec twoLevelQ4_exists_root_Ioo
  have hpos : 0 ≤ Classical.choose twoLevelQ4_exists_root_Ioo := by
    linarith [hspec.1, sq_nonneg (4.150651 : ℝ)]
  rw [t₄_def, Real.sq_sqrt hpos]; exact hspec.2.2

/-- Numerical bounds $4.150651 < t_4 < 4.150652$. -/
theorem t₄_bounds : 4.150651 < t₄ ∧ t₄ < 4.150652 := by
  have hspec := Classical.choose_spec twoLevelQ4_exists_root_Ioo
  exact ⟨by rw [t₄_def]; exact Real.lt_sqrt_of_sq_lt hspec.1,
    by rw [t₄_def, Real.sqrt_lt' (by norm_num)]; exact hspec.2.1⟩

/-- Positivity characterization of $Q_4(t^2)$: $0 < Q_4(t^2)$ iff $|t| < t_4$. -/
theorem twoLevelQ4_pos_iff (t : ℝ) : 0 < twoLevelQ4 (t ^ 2) ↔ |t| < t₄ := by
  have ht4_ge16 : 16 ≤ t₄ ^ 2 := by nlinarith [t₄_bounds.1]
  have hsq : 0 < twoLevelQ4 (t ^ 2) ↔ t ^ 2 < t₄ ^ 2 := by
    refine ⟨fun hp ↦ by_contra fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · rw [not_lt] at hle
      have hanti : twoLevelQ4 (t ^ 2) ≤ twoLevelQ4 (t₄ ^ 2) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact (twoLevelQ4_strictAntiOn_Ici_sixteen ht4_ge16 (le_trans ht4_ge16 hle) hlt).le
      rw [t₄_sq_root] at hanti; linarith
    · rcases le_or_gt (t ^ 2) 17 with hle17 | hgt17
      · exact lt_of_lt_of_le (by norm_num) (twoLevelQ4_pos_on_zero_seventeen (sq_nonneg t) hle17)
      · have hgt := twoLevelQ4_strictAntiOn_Ici_sixteen (show (16 : ℝ) ≤ t ^ 2 by linarith)
          ht4_ge16 hlt
        rwa [t₄_sq_root] at hgt
  rw [hsq, ← sq_abs t]
  have ht4_pos : 0 < t₄ := by linarith [t₄_bounds.1]
  constructor <;> intro h <;> nlinarith [abs_nonneg t]

/-- Negativity characterization of $Q_4(t^2)$: $Q_4(t^2) < 0$ iff $t_4 < |t|$. -/
theorem twoLevelQ4_neg_iff (t : ℝ) : twoLevelQ4 (t ^ 2) < 0 ↔ t₄ < |t| := by
  have ht4_pos : 0 < t₄ := by linarith [t₄_bounds.1]
  have ht4_ge16 : 16 ≤ t₄ ^ 2 := by nlinarith [t₄_bounds.1]
  constructor
  · intro hneg; by_contra hle; rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hsq : t ^ 2 = t₄ ^ 2 := by rw [← sq_abs t, heq]
      rw [hsq, t₄_sq_root] at hneg; exact lt_irrefl 0 hneg
    · exact (lt_asymm hneg ((twoLevelQ4_pos_iff t).mpr hlt))
  · intro hlt
    have hsq : t₄ ^ 2 < t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    have hgt := twoLevelQ4_strictAntiOn_Ici_sixteen ht4_ge16 (le_trans ht4_ge16 hsq.le) hsq
    rwa [t₄_sq_root] at hgt

/-- Uniqueness of the nonnegative root $t_4$ of $Q_4(t^2) = 0$. -/
theorem t₄_unique_nonneg_root (t : ℝ) : 0 ≤ t ∧ twoLevelQ4 (t ^ 2) = 0 ↔ t = t₄ := by
  have ht4_pos : 0 < t₄ := by linarith [t₄_bounds.1]
  constructor
  · rintro ⟨ht0, hq⟩
    have hnotlt : ¬ |t| < t₄ := fun h ↦ ((twoLevelQ4_pos_iff t).mpr h).ne' hq
    have hnotgt : ¬ t₄ < |t| := fun h ↦ ((twoLevelQ4_neg_iff t).mpr h).ne hq
    have heq : |t| = t₄ := le_antisymm (not_lt.mp hnotgt) (not_lt.mp hnotlt)
    rwa [abs_of_nonneg ht0] at heq
  · rintro rfl; exact ⟨ht4_pos.le, t₄_sq_root⟩

/-- Nonnegativity of $Q_4(t^2)$ iff $|t| \le t_4$. -/
theorem twoLevelQ4_nonneg_iff (t : ℝ) : 0 ≤ twoLevelQ4 (t ^ 2) ↔ |t| ≤ t₄ := by
  rw [← not_lt, twoLevelQ4_neg_iff, not_lt]

private theorem twoLevel_four_disc_sqrt (t : ℝ) :
    Real.sqrt ((2 * twoLevelB 4 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 4)) =
      2 * Real.sqrt (twoLevelQ4 (t ^ 2)) := by
  rw [twoLevelRealCharpoly_four_disc,
    show 4 * twoLevelQ4 (t ^ 2) = 2 ^ 2 * twoLevelQ4 (t ^ 2) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Explicit real factorization of `twoLevelRealCharpoly 4 t` for $|t| \le t_4$. -/
theorem twoLevelRealCharpoly_four_factor {t : ℝ} (ht : |t| ≤ t₄) :
    twoLevelRealCharpoly 4 t =
      (X - C (16 + 24 * t ^ 2 + t ^ 4 + Real.sqrt (twoLevelQ4 (t ^ 2)))) *
        (X - C (16 + 24 * t ^ 2 + t ^ 4 - Real.sqrt (twoLevelQ4 (t ^ 2)))) := by
  have hdisc : 0 ≤ (2 * twoLevelB 4 t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ 4) := by
    rw [twoLevelRealCharpoly_four_disc]; linarith [(twoLevelQ4_nonneg_iff t).mpr ht]
  rw [twoLevelRealCharpoly_def, quad_factor_of_disc_nonneg hdisc,
    twoLevel_four_disc_sqrt, twoLevelB_four]
  set s := Real.sqrt (twoLevelQ4 (t ^ 2))
  rw [show (2 * (16 + 24 * t ^ 2 + t ^ 4) + 2 * s) / 2 = 16 + 24 * t ^ 2 + t ^ 4 + s by ring,
    show (2 * (16 + 24 * t ^ 2 + t ^ 4) - 2 * s) / 2 = 16 + 24 * t ^ 2 + t ^ 4 - s by ring]

/-- Both real eigenvalues of $\Theta_4(t)$ are strictly positive whenever
$t \ne 0$, $|t| \ne 2$, and $|t| \le t_4$. -/
theorem twoLevelRealCharpoly_four_roots_pos_iff {t : ℝ} (ht : |t| ≤ t₄) :
    (0 < 16 + 24 * t ^ 2 + t ^ 4 + Real.sqrt (twoLevelQ4 (t ^ 2)) ∧
      0 < 16 + 24 * t ^ 2 + t ^ 4 - Real.sqrt (twoLevelQ4 (t ^ 2))) ↔ t ≠ 0 ∧ |t| ≠ 2 := by
  have hsq : (Real.sqrt (twoLevelQ4 (t ^ 2))) ^ 2 = twoLevelQ4 (t ^ 2) :=
    Real.sq_sqrt ((twoLevelQ4_nonneg_iff t).mpr ht)
  have hup : 0 < 16 + 24 * t ^ 2 + t ^ 4 + Real.sqrt (twoLevelQ4 (t ^ 2)) := by
    have := Real.sqrt_nonneg (twoLevelQ4 (t ^ 2)); positivity
  have hprod : (16 + 24 * t ^ 2 + t ^ 4 - Real.sqrt (twoLevelQ4 (t ^ 2))) *
      (16 + 24 * t ^ 2 + t ^ 4 + Real.sqrt (twoLevelQ4 (t ^ 2))) =
      t ^ 2 * (4 - t ^ 2) ^ (2 * 2) := by
    have : (16 + 24 * t ^ 2 + t ^ 4 - Real.sqrt (twoLevelQ4 (t ^ 2))) *
        (16 + 24 * t ^ 2 + t ^ 4 + Real.sqrt (twoLevelQ4 (t ^ 2))) =
        (16 + 24 * t ^ 2 + t ^ 4) ^ 2 - (Real.sqrt (twoLevelQ4 (t ^ 2))) ^ 2 := by ring
    rw [this, hsq, twoLevelQ4_def]; ring
  rw [and_iff_right hup, ← mul_pos_iff_of_pos_right hup, hprod]
  exact twoLevel_even_det_pos_iff 2 (by decide) t

/-- On $(0, 2) \cup (2, t_4)$, `twoLevelRealCharpoly 4 t` has two strictly positive roots. -/
theorem twoLevelRealCharpoly_four_pos_of_mem_unfolding {t : ℝ}
    (ht : (0 < t ∧ t < 2) ∨ (2 < t ∧ t < t₄)) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      twoLevelRealCharpoly 4 t = (X - C r₁) * (X - C r₂) := by
  have ⟨hle, hne⟩ : |t| ≤ t₄ ∧ t ≠ 0 ∧ |t| ≠ 2 := by
    rcases ht with ⟨h0, h2⟩ | ⟨h2, ht4⟩ <;> rw [abs_of_pos (by linarith)] <;>
      exact ⟨by linarith [t₄_bounds.1], by linarith, by linarith⟩
  obtain ⟨hp, hm⟩ := (twoLevelRealCharpoly_four_roots_pos_iff hle).mpr hne
  exact ⟨_, _, hp, hm, twoLevelRealCharpoly_four_factor hle⟩

/-- Complexification for $\rho = 4$: whenever $|t| > t_4$ (in particular $t > t_4$),
`twoLevelRealCharpoly 4 t` has no real roots. -/
theorem twoLevelRealCharpoly_four_no_real_root_of_lt {t : ℝ} (ht : t₄ < |t|) (r : ℝ) :
    ¬ (twoLevelRealCharpoly 4 t).IsRoot r := by
  rw [twoLevelRealCharpoly_def]
  refine quad_no_real_root_of_disc_neg ?_ r
  rw [twoLevelRealCharpoly_four_disc]; linarith [(twoLevelQ4_neg_iff t).mpr ht]

end CaseRho4

section ThresholdComparison

/-- Strict ordering of the critical unitarity and complexification thresholds
$1 < 2 < t_2 < t_4$. -/
theorem critical_thresholds_lt : (1 : ℝ) < 2 ∧ (2 : ℝ) < t₂ ∧ t₂ < t₄ :=
  ⟨by norm_num, by linarith [t₂_bounds.1], by linarith [t₂_bounds.2, t₄_bounds.1]⟩

end ThresholdComparison

end Papers.arxiv_2408_02491
