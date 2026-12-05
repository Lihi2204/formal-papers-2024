module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Hoang-Chau Luong, Boris S.
   Mordukhovich, Dat Ba Tran, "Fundamental Convergence Analysis of Sharpness-Aware
   Minimization", arXiv:2401.08060, https://arxiv.org/abs/2401.08060. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_08060/README.md.
-/

public import PaperLib.Analysis.Convex.BoundedSublevel
public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Optimization.SteepestDescent.Quadratic
public import Papers.arxiv_2401_08060.Algorithms
public import Papers.arxiv_2401_08060.DescentConvergence

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Convex Sharpness-Aware Minimization: Constant-Stepsize and Diminishing-Stepsize Analysis

Formalization of Section 3.1, Appendix A.1, and Appendix C.1 of `arXiv:2401.08060` (*Fundamental
Convergence Analysis of Sharpness-Aware Minimization* by Pham Duy Khanh, Hoang-Chau Luong, Boris S.
Mordukhovich, and Dat Ba Tran), proved under standard Lean axioms.

## Main declarations

- **Constant-stepsize nonconvergence (`Example 3.1`, `Appendix A.1`)**:
  - `Papers.arxiv_2401_08060.example_3_1_constant_sam_not_convergent`
  - `Papers.arxiv_2401_08060.exists_appendix_A1_invariant_ball_counterexample`
  - `Papers.arxiv_2401_08060.example_3_1_punctured_ball_of_cond_lt_two`
- **Convex SAM convergence under diminishing stepsizes (`Theorem 3.2`, `Appendix C.1`)**:
  - `Papers.arxiv_2401_08060.theorem_3_2_part1`
  - `Papers.arxiv_2401_08060.theorem_3_2_value_converges`
  - `Papers.arxiv_2401_08060.theorem_3_2_part2`
  - `Papers.arxiv_2401_08060.theorem_3_2`
- **Non-vacuity witnesses**:
  - `Papers.arxiv_2401_08060.example_3_1_nonvacuity_witness`
  - `Papers.arxiv_2401_08060.theorem_3_2_nonvacuity_witness`

## Source correspondence

- `neurips_2024.tex` (`arXiv:2401.08060`):
  - Section 3.1 Example 3.1:
    `example_3_1_constant_sam_not_convergent`.
  - Appendix A.1 (`\label{appendix exam SAM constant not conver}`,
    Eq. `\eqref{select}`–`\eqref{trho to 0}`):
    `exists_appendix_A1_invariant_ball_counterexample`,
    `example_3_1_punctured_ball_of_cond_lt_two`.
  - Section 3.1 Theorem 3.2 and Appendix C.1: `theorem_3_2_part1`, `theorem_3_2_value_converges`,
    `theorem_3_2_part2`, `theorem_3_2`.

## Formalization Notes

See `README.md#formalization-notes`: the invariant punctured-ball bound in Appendix A.1
Eq. (13) requires the condition-number restriction `λ_max < 2 * λ_min` (with
`t < 2 / (λ_max + λ_min)`) so that `‖I - t A‖ ≤ 1 - t λ_min`;
`exists_appendix_A1_invariant_ball_counterexample` exhibits a 2-dimensional counterexample for
`λ_max = 10 ≥ 2 * λ_min = 2`, while `example_3_1_constant_sam_not_convergent` establishes
Example 3.1 unconditionally for every symmetric positive-definite matrix `A`.
-/

public section

namespace Papers.arxiv_2401_08060

open Filter Set
open scoped Topology RealInnerProductSpace Gradient

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Spectral helpers for real symmetric positive-definite matrices -/

private lemma euclideanLin_eigenvectorBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (i : Fin n) :
    Optimization.euclideanLin A (hH.eigenvectorBasis i) =
      hH.eigenvalues i • hH.eigenvectorBasis i := by
  ext j
  rw [Optimization.euclideanLin_apply_coord]
  have hmul := congrFun (hH.mulVec_eigenvectorBasis i) j
  simpa using hmul

private lemma repr_euclideanLin_eigenvectorBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (w : Rn n) (i : Fin n) :
    hH.eigenvectorBasis.repr (Optimization.euclideanLin A w) i =
      hH.eigenvalues i * hH.eigenvectorBasis.repr w i := by
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    Optimization.inner_euclideanLin_symm_of_isHermitian hH,
    euclideanLin_eigenvectorBasis, inner_smul_left, RCLike.conj_to_real]

private lemma norm_sq_eq_sum_repr_sq {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Rn n)) (w : Rn n) :
    ‖w‖ ^ 2 = ∑ i : Fin n, (e.repr w i) ^ 2 := by
  have h1 : ‖w‖ = ‖e.repr w‖ := (e.repr.norm_map w).symm
  rw [h1, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

private lemma inner_euclideanLin_eq_sum_repr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (w : Rn n) :
    ⟪w, Optimization.euclideanLin A w⟫ =
      ∑ i : Fin n, hH.eigenvalues i * (hH.eigenvectorBasis.repr w i) ^ 2 := by
  rw [← hH.eigenvectorBasis.repr.inner_map_map w (Optimization.euclideanLin A w),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, repr_euclideanLin_eigenvectorBasis]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma norm_euclideanLin_bounds {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (w : Rn n) :
    Matrix.minEigenvalue A * ‖w‖ ≤ ‖Optimization.euclideanLin A w‖ ∧
      ‖Optimization.euclideanLin A w‖ ≤
        Finset.sup' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues * ‖w‖ := by
  set hH := hA.isHermitian
  set lamMin := Matrix.minEigenvalue A
  set lamMax := Finset.sup' Finset.univ Finset.univ_nonempty hH.eigenvalues
  have hmin_eq : lamMin = Finset.inf' Finset.univ Finset.univ_nonempty hH.eigenvalues :=
    Matrix.minEigenvalue_eq_inf'_eigenvalues hH
  have hmin_pos : 0 < lamMin := (Matrix.minEigenvalue_pos_iff_posDef hA.isSymm_real).2 hA
  have hmax_pos : 0 < lamMax := by
    have hi : hH.eigenvalues ⟨0, NeZero.pos n⟩ ≤ lamMax :=
      Finset.le_sup' hH.eigenvalues (Finset.mem_univ _)
    exact (hA.eigenvalues_pos ⟨0, NeZero.pos n⟩).trans_le hi
  have hsq : ‖Optimization.euclideanLin A w‖ ^ 2 =
      ∑ i : Fin n, (hH.eigenvalues i) ^ 2 * (hH.eigenvectorBasis.repr w i) ^ 2 := by
    rw [norm_sq_eq_sum_repr_sq hH.eigenvectorBasis]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [repr_euclideanLin_eigenvectorBasis, mul_pow]
  have hlo_sq : (lamMin * ‖w‖) ^ 2 ≤ ‖Optimization.euclideanLin A w‖ ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum_repr_sq hH.eigenvectorBasis, Finset.mul_sum, hsq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : lamMin ≤ hH.eigenvalues i := by
      rw [hmin_eq]
      exact Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmin_pos.le hle 2) (sq_nonneg _)
  have hhi_sq : ‖Optimization.euclideanLin A w‖ ^ 2 ≤ (lamMax * ‖w‖) ^ 2 := by
    rw [hsq, mul_pow, norm_sq_eq_sum_repr_sq hH.eigenvectorBasis, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : hH.eigenvalues i ≤ lamMax := Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)
    have hpos : 0 ≤ hH.eigenvalues i := (hA.eigenvalues_pos i).le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hle 2) (sq_nonneg _)
  exact ⟨le_of_sq_le_sq hlo_sq (norm_nonneg _),
    le_of_sq_le_sq hhi_sq (mul_nonneg hmax_pos.le (norm_nonneg _))⟩

private lemma norm_sub_smul_euclideanLin_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {t : ℝ} (ht_pos : 0 < t)
    (ht_lt : t < 1 / Matrix.minEigenvalue A)
    (ht_le : t ≤ 2 / (Finset.sup' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues +
      Matrix.minEigenvalue A))
    (w : Rn n) :
    ‖w - t • Optimization.euclideanLin A w‖ ≤ (1 - t * Matrix.minEigenvalue A) * ‖w‖ := by
  set hH := hA.isHermitian
  set lamMin := Matrix.minEigenvalue A
  set lamMax := Finset.sup' Finset.univ Finset.univ_nonempty hH.eigenvalues
  have hmin_eq : lamMin = Finset.inf' Finset.univ Finset.univ_nonempty hH.eigenvalues :=
    Matrix.minEigenvalue_eq_inf'_eigenvalues hH
  have hmin_pos : 0 < lamMin := (Matrix.minEigenvalue_pos_iff_posDef hA.isSymm_real).2 hA
  have hmax_pos : 0 < lamMax :=
    (hA.eigenvalues_pos ⟨0, NeZero.pos n⟩).trans_le
      (Finset.le_sup' hH.eigenvalues (Finset.mem_univ _))
  have h1_pos : 0 < 1 - t * lamMin := by
    have : t * lamMin < 1 := (lt_div_iff₀ hmin_pos).1 ht_lt
    linarith
  have ht_sum : t * (lamMax + lamMin) ≤ 2 := (le_div_iff₀ (add_pos hmax_pos hmin_pos)).1 ht_le
  have hsq : ‖w - t • Optimization.euclideanLin A w‖ ^ 2 ≤ ((1 - t * lamMin) * ‖w‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum_repr_sq hH.eigenvectorBasis,
      norm_sq_eq_sum_repr_sq hH.eigenvectorBasis, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrepr : hH.eigenvectorBasis.repr (w - t • Optimization.euclideanLin A w) i =
        (1 - t * hH.eigenvalues i) * hH.eigenvectorBasis.repr w i := by
      simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        repr_euclideanLin_eigenvectorBasis]
      ring
    rw [hrepr, mul_pow]
    have hlo : lamMin ≤ hH.eigenvalues i := by
      rw [hmin_eq]; exact Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
    have hhi : hH.eigenvalues i ≤ lamMax := Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)
    have habs : |1 - t * hH.eigenvalues i| ≤ 1 - t * lamMin := by
      rw [abs_le]; constructor <;> nlinarith
    have hsq_coeff : (1 - t * hH.eigenvalues i) ^ 2 ≤ (1 - t * lamMin) ^ 2 := by
      rw [← sq_abs (1 - t * hH.eigenvalues i)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul_of_nonneg_right hsq_coeff (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg h1_pos.le (norm_nonneg _))

private lemma diag_fin2_posDef_bounds {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd : d₀ ≤ d₁) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₀, d₁]
    ∃ hA : A.PosDef, Matrix.minEigenvalue A = d₀ ∧
      Finset.sup' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues ≤ d₁ := by
  intro A
  have hmin : Matrix.minEigenvalue A = d₀ := by
    rw [Matrix.minEigenvalue_diagonal]
    have hfin : Finset.inf' Finset.univ Finset.univ_nonempty (![d₀, d₁] : Fin 2 → ℝ) =
        min ((![d₀, d₁] : Fin 2 → ℝ) 0) ((![d₀, d₁] : Fin 2 → ℝ) 1) := by
      simp [Fin.univ_succ, Finset.inf'_insert]
    rw [hfin]; simpa using min_eq_left hd
  have hA : A.PosDef := (Matrix.minEigenvalue_pos_iff_posDef (Matrix.isSymm_diagonal _)).1
    (by rw [hmin]; exact hd₀)
  refine ⟨hA, hmin, Finset.sup'_le _ _ fun i _ ↦ ?_⟩
  let v := hA.isHermitian.eigenvectorBasis i
  have hv1 : ‖v‖ = 1 := hA.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hray : ⟪v, Optimization.euclideanLin A v⟫ = hA.isHermitian.eigenvalues i := by
    rw [euclideanLin_eigenvectorBasis, inner_smul_right, real_inner_self_eq_norm_sq, hv1]; norm_num
  rw [← hray, Optimization.inner_euclideanLin_diagonal, Fin.sum_univ_two]
  have hnsq : (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv1, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs] using h.symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (v.ofLp 0)]

/-! ### Constant-stepsize nonconvergence on strongly convex quadratics -/

/-- For every `n ≥ 1`, every symmetric positive-definite `A : Matrix (Fin n) (Fin n) ℝ`, every
`b ∈ ℝⁿ`, and any tolerances `ρ > 0`, `t_max > 0`, `r_max > 0`, there exist a constant stepsize
`t ∈ (0, t_max)` and an initial point `x₀` with `0 < ‖x₀ - x*‖ < r_max` (where `x* = A⁻¹ b` is the
unique global minimizer of `x ↦ (1 / 2) * ⟪x, A x⟫ - ⟪b, x⟫`) such that the constant-stepsize SAM
sequence oscillates in an exact 2-cycle around `x*` and fails to converge to `x*`. -/
theorem example_3_1_constant_sam_not_convergent {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n))
    {ρ t_max r_max : ℝ} (hρ : 0 < ρ) (ht_max : 0 < t_max) (hr_max : 0 < r_max) :
    ∃ t : ℝ, ∃ x₀ : EuclideanSpace ℝ (Fin n),
      0 < t ∧ t < t_max ∧
      0 < ‖x₀ - Optimization.quadMinimizer A b‖ ∧
      ‖x₀ - Optimization.quadMinimizer A b‖ < r_max ∧
      let x := generateSAMSeq (Optimization.quadSteepestObj A b) (fun _ ↦ t) (fun _ ↦ ρ) x₀
      let xStar := Optimization.quadMinimizer A b
      IsMinOn (Optimization.quadSteepestObj A b) Set.univ xStar ∧
      (∀ k, x (2 * k) = x₀) ∧
      (∀ k, x (2 * k + 1) = (2 : ℝ) • xStar - x₀) ∧
      (∀ k, ‖x k - xStar‖ = ‖x₀ - xStar‖) ∧
      ¬ Tendsto x atTop (𝓝 xStar) := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let hH : A.IsHermitian := hA.isHermitian
  let v : Rn n := hH.eigenvectorBasis i₀
  let lam : ℝ := hH.eigenvalues i₀
  have hlam_pos : 0 < lam := hA.eigenvalues_pos i₀
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
  have hv_eig : Optimization.euclideanLin A v = lam • v := euclideanLin_eigenvectorBasis hH i₀
  let t : ℝ := (1 / 2 : ℝ) * min t_max (min (1 / lam) (r_max / (lam * ρ)))
  have h1_pos : 0 < 1 / lam := div_pos zero_lt_one hlam_pos
  have h2_pos : 0 < r_max / (lam * ρ) := div_pos hr_max (mul_pos hlam_pos hρ)
  have ht_pos : 0 < t := by
    have hmin := lt_min ht_max (lt_min h1_pos h2_pos); dsimp [t]; linarith
  have ht_lt_max : t < t_max := by
    have hle := min_le_left t_max (min (1 / lam) (r_max / (lam * ρ))); dsimp [t]; linarith
  have ht_lt_inv : t < 1 / lam := by
    have hle := (min_le_right t_max _).trans (min_le_left (1 / lam) (r_max / (lam * ρ)))
    dsimp [t]; linarith
  have ht_lt_r : t < r_max / (lam * ρ) := by
    have hle := (min_le_right t_max _).trans (min_le_right (1 / lam) (r_max / (lam * ρ)))
    dsimp [t]; linarith
  have htlam_lt1 : t * lam < 1 := (lt_div_iff₀ hlam_pos).1 ht_lt_inv
  have hden_pos : 0 < 2 - t * lam := by linarith
  let α : ℝ := t * lam * ρ / (2 - t * lam)
  have hα_pos : 0 < α := div_pos (mul_pos (mul_pos ht_pos hlam_pos) hρ) hden_pos
  have hα_lt : α < r_max := by
    have hnum : t * lam * ρ < r_max := by linarith [(lt_div_iff₀ (mul_pos hlam_pos hρ)).1 ht_lt_r]
    have h1 : α < t * lam * ρ := by
      dsimp [α]; rw [div_lt_iff₀ hden_pos]; nlinarith [mul_pos (mul_pos ht_pos hlam_pos) hρ]
    exact h1.trans hnum
  have hα_id : α - t * lam * (α + ρ) = -α := by
    have hmul : α * (2 - t * lam) = t * lam * ρ := div_mul_cancel₀ _ hden_pos.ne'; linarith
  let xStar : Rn n := Optimization.quadMinimizer A b
  let x₀ : Rn n := xStar + α • v; let x₁ : Rn n := xStar - α • v
  have hx₁_eq : x₁ = (2 : ℝ) • xStar - x₀ := by dsimp [x₀, x₁]; rw [two_smul]; abel
  have hgrad_line : ∀ s : ℝ,
      gradient (Optimization.quadSteepestObj A b) (xStar + s • v) = (s * lam) • v := fun s ↦ by
    rw [Optimization.gradient_quadSteepestObj hA.isSymm_real,
      Optimization.quadGrad_eq_euclideanLin_quadError_of_posDef hA, Optimization.quadError_def]
    simp only [xStar, add_sub_cancel_left, LinearMap.map_smul, hv_eig, smul_smul]
  have hstep₀ : samStep (Optimization.quadSteepestObj A b) t ρ x₀ = x₁ := by
    rw [samStep_apply]; dsimp [x₀, x₁]; rw [hgrad_line α]
    have hnorm_g : ‖(α * lam) • v‖ = α * lam := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hα_pos hlam_pos).le, hv_norm, mul_one]
    rw [hnorm_g, smul_smul, div_mul_cancel₀ ρ (mul_pos hα_pos hlam_pos).ne', add_assoc, ← add_smul,
      hgrad_line (α + ρ), smul_smul, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
    rw [show α + -(t * ((α + ρ) * lam)) = -α by linarith, neg_smul, ← sub_eq_add_neg]
  have hstep₁ : samStep (Optimization.quadSteepestObj A b) t ρ x₁ = x₀ := by
    rw [samStep_apply]; rw [show x₁ = xStar + (-α) • v by dsimp [x₁]; rw [neg_smul, sub_eq_add_neg]]
    rw [hgrad_line (-α)]
    have hnorm_g : ‖(-α * lam) • v‖ = α * lam := by
      rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one, neg_mul, abs_neg,
        abs_of_pos (mul_pos hα_pos hlam_pos)]
    have hdiv : ρ / (α * lam) * (-α * lam) = -ρ := by
      have hne : α * lam ≠ 0 := (mul_pos hα_pos hlam_pos).ne'; field_simp [hne]
    rw [hnorm_g, smul_smul, hdiv, add_assoc, ← add_smul, hgrad_line (-α + -ρ), smul_smul,
      sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul,
      show -α + -(t * ((-α + -ρ) * lam)) = α by linarith]
  let x := generateSAMSeq (Optimization.quadSteepestObj A b) (fun _ ↦ t) (fun _ ↦ ρ) x₀
  have hcycle : ∀ k : ℕ, x (2 * k) = x₀ ∧ x (2 * k + 1) = x₁ := fun k ↦ by
    induction k with
    | zero =>
      dsimp [x]; rw [generateSAMSeq_zero, generateSAMSeq_succ, generateSAMSeq_zero]
      exact ⟨rfl, hstep₀⟩
    | succ k ih =>
      have heven : x (2 * (k + 1)) = x₀ := by
        dsimp [x] at ih ⊢; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          generateSAMSeq_succ, ih.2, hstep₁]
      refine ⟨heven, ?_⟩; dsimp [x] at heven ⊢; rw [generateSAMSeq_succ, heven, hstep₀]
  have hx₀_norm : ‖x₀ - xStar‖ = α := by
    dsimp [x₀]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα_pos.le, hv_norm, mul_one]
  have hx₁_norm : ‖x₁ - xStar‖ = α := by
    dsimp [x₁]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le, hv_norm, mul_one]
  have hnorm_const : ∀ k, ‖x k - xStar‖ = ‖x₀ - xStar‖ := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [(hcycle m).1]
    · rw [(hcycle m).2, hx₁_norm, hx₀_norm]
  refine ⟨t, x₀, ht_pos, ht_lt_max, by rwa [hx₀_norm], by rwa [hx₀_norm],
    Optimization.isMinOn_quadSteepestObj_quadMinimizer hA b,
    fun k ↦ (hcycle k).1, fun k ↦ (hcycle k).2.trans hx₁_eq, hnorm_const, fun hlim ↦ ?_⟩
  have hconst : Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 α) := by
    rw [show (fun k ↦ ‖x k - xStar‖) = fun _ ↦ α from funext fun k ↦ (hnorm_const k).trans hx₀_norm]
    exact tendsto_const_nhds
  linarith [tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.1 hlim) hconst]

/-- Explicit 2-dimensional counterexample showing that the invariant-ball claim
`‖x k - x*‖ < t * ρ * λ_min / (1 - t * λ_min)` fails when `λ_max ≥ 2 * λ_min`: for
`A = diag(1, 10)`, `b = 0`, `t = 19 / 20 ∈ (10 / 11, 1)`, `ρ = 1`, and `x₀ = (0, 1)`, the second
iterate satisfies `‖x 2‖ = 325 / 2 > 19`. -/
theorem exists_appendix_A1_invariant_ball_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let t : ℝ := 19 / 20
    let ρ : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x := generateSAMSeq (Optimization.quadSteepestObj A b) (fun _ ↦ t) (fun _ ↦ ρ) x₀
    ∃ hA : A.PosDef,
      let lamMin : ℝ := Matrix.minEigenvalue A
      let lamMax : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues
      lamMin = 1 ∧ lamMax = 10 ∧
      t ∈ Ioo (1 / lamMin - 1 / (lamMax + lamMin)) (1 / lamMin) ∧
      0 < ρ ∧
      0 < ‖x₀ - Optimization.quadMinimizer A b‖ ∧
      ‖x₀ - Optimization.quadMinimizer A b‖ < t * ρ * lamMin / (1 - t * lamMin) ∧
      t * ρ * lamMin / (1 - t * lamMin) < ‖x 2 - Optimization.quadMinimizer A b‖ := by
  intro A b t ρ x₀ x
  obtain ⟨hA, hlamMin, hlamMax_le⟩ :=
    diag_fin2_posDef_bounds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 10)
  have hlamMax : Finset.sup' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues = 10 := by
    apply le_antisymm hlamMax_le
    have hray_le := inner_euclideanLin_eq_sum_repr hA.isHermitian x₀
    have hx₀_norm : ‖x₀‖ = 1 := by
      have h : ‖x₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
      nlinarith [norm_nonneg x₀]
    have hlhs : ⟪x₀, Optimization.euclideanLin A x₀⟫ = 10 := by
      rw [Optimization.inner_euclideanLin_diagonal, Fin.sum_univ_two]; simp [x₀]
    have hrhs : ∑ i : Fin 2, hA.isHermitian.eigenvalues i *
        (hA.isHermitian.eigenvectorBasis.repr x₀ i) ^ 2 ≤
        Finset.sup' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues * ‖x₀‖ ^ 2 := by
      rw [norm_sq_eq_sum_repr_sq hA.isHermitian.eigenvectorBasis, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.le_sup' hA.isHermitian.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)
    rw [hlhs] at hray_le; rw [hx₀_norm] at hrhs; linarith
  have hmin_zero : Optimization.quadMinimizer A b = 0 := Optimization.quadMinimizer_zero_rhs A
  have hnorm_e2 : ∀ c : ℝ, ‖WithLp.toLp 2 (![0, c] : Fin 2 → ℝ)‖ = |c| := fun c ↦ by
    have hsq : ‖WithLp.toLp 2 (![0, c] : Fin 2 → ℝ)‖ ^ 2 = |c| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    exact le_antisymm (le_of_sq_le_sq hsq.le (abs_nonneg c))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have hgrad_e2 : ∀ c : ℝ,
      gradient (Optimization.quadSteepestObj A b) (WithLp.toLp 2 (![0, c] : Fin 2 → ℝ)) =
        WithLp.toLp 2 (![0, 10 * c] : Fin 2 → ℝ) := fun c ↦ by
    rw [Optimization.gradient_quadSteepestObj hA.isSymm_real, Optimization.quadGrad_zero_rhs]
    ext i; rw [Optimization.euclideanLin_diagonal]; fin_cases i <;> simp
  have hx1 : x 1 = WithLp.toLp 2 (![0, -18] : Fin 2 → ℝ) := by
    dsimp [x]; rw [generateSAMSeq_succ, generateSAMSeq_zero, samStep_apply]; dsimp [x₀]
    rw [hgrad_e2 1, hnorm_e2 (10 * 1),
      show WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ) +
          (ρ / |10 * 1|) • WithLp.toLp 2 (![0, 10 * 1] : Fin 2 → ℝ) =
          WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ) by ext i; fin_cases i <;> norm_num [ρ],
      hgrad_e2 2]
    ext i; fin_cases i <;> norm_num [t]
  have hx2 : x 2 = WithLp.toLp 2 (![0, 325 / 2] : Fin 2 → ℝ) := by
    dsimp [x]; rw [generateSAMSeq_succ]
    change samStep (Optimization.quadSteepestObj A b) t ρ (x 1) = _
    rw [hx1, samStep_apply, hgrad_e2 (-18), hnorm_e2 (10 * -18),
      show WithLp.toLp 2 (![0, -18] : Fin 2 → ℝ) +
          (ρ / |10 * -18|) • WithLp.toLp 2 (![0, 10 * -18] : Fin 2 → ℝ) =
          WithLp.toLp 2 (![0, -19] : Fin 2 → ℝ) by ext i; fin_cases i <;> norm_num [ρ],
      hgrad_e2 (-19)]
    ext i; fin_cases i <;> norm_num [t]
  refine ⟨hA, hlamMin, hlamMax, ?_, by norm_num [ρ], ?_, ?_, ?_⟩
  · rw [hlamMin, hlamMax]; constructor <;> norm_num [t]
  · rw [hmin_zero, sub_zero, hnorm_e2 1]; norm_num
  · rw [hmin_zero, sub_zero, hnorm_e2 1, hlamMin]; norm_num [t, ρ]
  · rw [hmin_zero, sub_zero, hx2, hnorm_e2 (325 / 2), hlamMin]; norm_num [t, ρ]

/-- When a symmetric positive-definite matrix `A` satisfies the sharp condition-number bound
`λ_max < 2 * λ_min`, the stepsize interval
`Ioo (1 / λ_min - 1 / (λ_max + λ_min)) (min (2 / (λ_max + λ_min)) (1 / λ_min))` is nonempty, and
for every `t` in this interval, every `ρ > 0`, and every initial point `x₀` in the punctured ball
`0 < ‖x₀ - x*‖ < t * ρ * λ_min / (1 - t * λ_min)`, the constant-stepsize SAM iterates remain in
that punctured ball for all `k` and fail to converge to the unique minimizer `x* = A⁻¹ b`. -/
theorem example_3_1_punctured_ball_of_cond_lt_two {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n))
    (hcond : Finset.sup' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues <
      2 * Matrix.minEigenvalue A) :
    let lamMin : ℝ := Matrix.minEigenvalue A
    let lamMax : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues
    let J : Set ℝ :=
      Ioo (1 / lamMin - 1 / (lamMax + lamMin)) (min (2 / (lamMax + lamMin)) (1 / lamMin))
    J.Nonempty ∧
    ∀ {t ρ : ℝ}, t ∈ J → 0 < ρ →
      ∀ {x₀ : EuclideanSpace ℝ (Fin n)},
        0 < ‖x₀ - Optimization.quadMinimizer A b‖ →
        ‖x₀ - Optimization.quadMinimizer A b‖ < t * ρ * lamMin / (1 - t * lamMin) →
        let x := generateSAMSeq (Optimization.quadSteepestObj A b) (fun _ ↦ t) (fun _ ↦ ρ) x₀
        let xStar := Optimization.quadMinimizer A b
        (∀ k, 0 < ‖x k - xStar‖ ∧ ‖x k - xStar‖ < t * ρ * lamMin / (1 - t * lamMin)) ∧
        ¬ Tendsto x atTop (𝓝 xStar) := by
  intro lamMin lamMax J
  have hmin_pos : 0 < lamMin := (Matrix.minEigenvalue_pos_iff_posDef hA.isSymm_real).2 hA
  have hmin_le_max : lamMin ≤ lamMax := by
    rw [show lamMin = Finset.inf' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues from
      Matrix.minEigenvalue_eq_inf'_eigenvalues hA.isHermitian]
    exact (Finset.inf'_le _ (Finset.mem_univ (⟨0, NeZero.pos n⟩ : Fin n))).trans
      (Finset.le_sup' _ (Finset.mem_univ (⟨0, NeZero.pos n⟩ : Fin n)))
  have hsum_pos : 0 < lamMax + lamMin := by linarith
  have hJ_ne : J.Nonempty := by
    rw [Set.nonempty_Ioo, lt_min_iff]
    refine ⟨?_, by linarith [div_pos zero_lt_one hsum_pos]⟩
    have h1 : 1 / lamMin - 1 / (lamMax + lamMin) = lamMax / (lamMin * (lamMax + lamMin)) := by
      field_simp [hmin_pos.ne', hsum_pos.ne']; ring
    rw [h1, div_lt_div_iff₀ (mul_pos hmin_pos hsum_pos) hsum_pos]; nlinarith
  refine ⟨hJ_ne, fun {t ρ} ht hρ {x₀} hx₀_pos hx₀_lt ↦ ?_⟩
  intro x xStar
  have ht_lo : 1 / lamMin - 1 / (lamMax + lamMin) < t := ht.1
  have ht_hi_two : t < 2 / (lamMax + lamMin) := ht.2.trans_le (min_le_left _ _)
  have ht_hi_inv : t < 1 / lamMin := ht.2.trans_le (min_le_right _ _)
  have ht_pos : 0 < t := by
    have : 1 / (lamMax + lamMin) < 1 / lamMin :=
      (one_div_lt_one_div hsum_pos hmin_pos).2 (by linarith)
    linarith
  have h1_pos : 0 < 1 - t * lamMin := by linarith [(lt_div_iff₀ hmin_pos).1 ht_hi_inv]
  have hstep_bounds : ∀ y : Rn n,
      0 < ‖y - xStar‖ → ‖y - xStar‖ < t * ρ * lamMin / (1 - t * lamMin) →
      t * ρ * lamMin - (1 - t * lamMin) * ‖y - xStar‖ ≤
        ‖samStep (Optimization.quadSteepestObj A b) t ρ y - xStar‖ ∧
      ‖samStep (Optimization.quadSteepestObj A b) t ρ y - xStar‖ <
        t * ρ * lamMin / (1 - t * lamMin) := fun y hy_pos hy_lt ↦ by
    have hy_ne : y - xStar ≠ 0 := norm_pos_iff.1 hy_pos
    have hg_eq : gradient (Optimization.quadSteepestObj A b) y =
        Optimization.euclideanLin A (y - xStar) := by
      rw [Optimization.gradient_quadSteepestObj hA.isSymm_real,
        Optimization.quadGrad_eq_euclideanLin_quadError_of_posDef hA, Optimization.quadError_def]
    have hg_ne : gradient (Optimization.quadSteepestObj A b) y ≠ 0 := fun h0 ↦
      hy_ne ((Optimization.euclideanLin_eq_zero_iff_of_posDef hA).1 (hg_eq ▸ h0))
    let u : Rn n := (1 / ‖gradient (Optimization.quadSteepestObj A b) y‖) •
      gradient (Optimization.quadSteepestObj A b) y
    have hu_norm : ‖u‖ = 1 := by
      have hgp : 0 < ‖gradient (Optimization.quadSteepestObj A b) y‖ := norm_pos_iff.2 hg_ne
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hgp.le), one_div_mul_cancel hgp.ne']
    have herr_eq : samStep (Optimization.quadSteepestObj A b) t ρ y - xStar =
        ((y - xStar) - t • Optimization.euclideanLin A (y - xStar)) -
          (t * ρ) • Optimization.euclideanLin A u := by
      have hsmul_u : (ρ / ‖gradient (Optimization.quadSteepestObj A b) y‖) •
          gradient (Optimization.quadSteepestObj A b) y = ρ • u := by
        dsimp [u]; rw [smul_smul, mul_one_div]
      rw [samStep_apply, hsmul_u, Optimization.gradient_quadSteepestObj hA.isSymm_real,
        Optimization.quadGrad_eq_euclideanLin_quadError_of_posDef hA, Optimization.quadError_def,
        show y + ρ • u - xStar = (y - xStar) + ρ • u by abel, map_add, LinearMap.map_smul,
        smul_add, smul_smul]
      abel
    have hAu := norm_euclideanLin_bounds hA u; rw [hu_norm, mul_one, mul_one] at hAu
    have hI := norm_sub_smul_euclideanLin_le hA ht_pos ht_hi_inv ht_hi_two.le (y - xStar)
    have htrho_pos : 0 < t * ρ := mul_pos ht_pos hρ
    have hlo : t * ρ * lamMin - (1 - t * lamMin) * ‖y - xStar‖ ≤
        ‖samStep (Optimization.quadSteepestObj A b) t ρ y - xStar‖ := by
      have hrev : ‖(t * ρ) • Optimization.euclideanLin A u‖ -
          ‖(y - xStar) - t • Optimization.euclideanLin A (y - xStar)‖ ≤
          ‖samStep (Optimization.quadSteepestObj A b) t ρ y - xStar‖ := by
        rw [herr_eq, norm_sub_rev ((y - xStar) - t • Optimization.euclideanLin A (y - xStar))]
        exact norm_sub_norm_le _ _
      rw [norm_smul, Real.norm_of_nonneg htrho_pos.le] at hrev
      linarith [mul_le_mul_of_nonneg_left hAu.1 htrho_pos.le]
    have hhi : ‖samStep (Optimization.quadSteepestObj A b) t ρ y - xStar‖ <
        t * ρ * lamMin / (1 - t * lamMin) := by
      have htri : ‖samStep (Optimization.quadSteepestObj A b) t ρ y - xStar‖ ≤
          ‖(y - xStar) - t • Optimization.euclideanLin A (y - xStar)‖ +
          ‖(t * ρ) • Optimization.euclideanLin A u‖ := by rw [herr_eq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg htrho_pos.le] at htri
      have hmul_hi := mul_le_mul_of_nonneg_left hAu.2 htrho_pos.le
      have h1 : (1 - t * lamMin) * ‖y - xStar‖ < t * ρ * lamMin := by
        linarith [(lt_div_iff₀ h1_pos).1 hy_lt]
      have h2 : t * ρ * (lamMax + lamMin) < t * ρ * lamMin / (1 - t * lamMin) := by
        rw [lt_div_iff₀ h1_pos]
        have hsub_lt : 1 - t * lamMin < lamMin / (lamMax + lamMin) := by
          have := mul_lt_mul_of_pos_right ht_lo hmin_pos
          field_simp [hmin_pos.ne', hsum_pos.ne'] at this ⊢; linarith
        nlinarith [(lt_div_iff₀ hsum_pos).1 hsub_lt]
      linarith
    exact ⟨hlo, hhi⟩
  have hind : ∀ k : ℕ, 0 < ‖x k - xStar‖ ∧
      ‖x k - xStar‖ < t * ρ * lamMin / (1 - t * lamMin) := fun k ↦ by
    induction k with
    | zero => dsimp [x]; rw [generateSAMSeq_zero]; exact ⟨hx₀_pos, hx₀_lt⟩
    | succ k ih =>
      have h := hstep_bounds (x k) ih.1 ih.2
      have hpos : 0 < t * ρ * lamMin - (1 - t * lamMin) * ‖x k - xStar‖ := by
        linarith [(lt_div_iff₀ h1_pos).1 ih.2]
      dsimp [x] at ih ⊢; rw [generateSAMSeq_succ]; exact ⟨hpos.trans_le h.1, h.2⟩
  refine ⟨hind, fun hlim ↦ ?_⟩
  have hnorm0 : Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hle_all : ∀ k, t * ρ * lamMin - (1 - t * lamMin) * ‖x k - xStar‖ ≤ ‖x (k + 1) - xStar‖ :=
    fun k ↦ by
      dsimp [x]; rw [generateSAMSeq_succ]; exact (hstep_bounds (x k) (hind k).1 (hind k).2).1
  have hle0 := le_of_tendsto_of_tendsto
    (by simpa using tendsto_const_nhds.sub (hnorm0.const_mul (1 - t * lamMin)))
    (hnorm0.comp (tendsto_add_atTop_nat 1)) (Filter.Eventually.of_forall hle_all)
  linarith [mul_pos (mul_pos ht_pos hρ) hmin_pos]

/-! ### Convergence of convex SAM under diminishing stepsizes -/

private lemma inner_sam_grad_ge_norm_sq {n : ℕ} {f : Rn n → ℝ} (hf : ContDiff ℝ 1 f)
    (hconv : ConvexOn ℝ Set.univ f) {ρ : ℝ} (hρ : 0 ≤ ρ) {z : Rn n} (hg : gradient f z ≠ 0) :
    ‖gradient f z‖ ^ 2 ≤
      ⟪gradient f (z + (ρ / ‖gradient f z‖) • gradient f z), gradient f z⟫ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp
  · have hgrad_at : ∀ y, HasGradientAt f (gradient f y) y := fun y ↦
      ((hf.differentiable one_ne_zero) y).hasGradientAt
    have hmon :=
      (PaperLib.Optimization.FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt
        convex_univ (fun y _ ↦ hgrad_at y)).1 hconv z (Set.mem_univ _)
      (z + (ρ / ‖gradient f z‖) • gradient f z) (Set.mem_univ _)
    rw [add_sub_cancel_left, inner_smul_right] at hmon
    have hcoeff_pos : 0 < ρ / ‖gradient f z‖ := div_pos hρ_pos (norm_pos_iff.2 hg)
    have hinner_nn :
        0 ≤ ⟪gradient f (z + (ρ / ‖gradient f z‖) • gradient f z) - gradient f z,
          gradient f z⟫ :=
      nonneg_of_mul_nonneg_right hmon hcoeff_pos
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hinner_nn
    linarith

private lemma sam_convex_descent_step {n : ℕ} {L : ℝ} {f : Rn n → ℝ}
    {t ρ : ℕ → ℝ} {x : ℕ → Rn n} (hf : IsC1LipschitzGrad L f)
    (hconv : ConvexOn ℝ Set.univ f) (hseq : IsSAMSeq f t ρ x)
    (hgrad_ne : ∀ k, gradient f (x k) ≠ 0) {ρBar : ℝ} (hρ_le : ∀ k, ρ k ≤ ρBar)
    {k : ℕ} (hLt : L * t k < 1) :
    (t k / 2) * ‖gradient f (x k)‖ ^ 2 ≤
      f (x k) - f (x (k + 1)) + (L ^ 3 * ρBar ^ 2 / 2) * t k ^ 2 := by
  rcases isSAMSeq_iff.1 hseq with ⟨ht_all, hρ_all, hstep_all⟩
  have ht_nn : 0 ≤ t k := ht_all k; have hρ_nn : 0 ≤ ρ k := hρ_all k
  let g : Rn n := gradient f (x k + (ρ k / ‖gradient f (x k)‖) • gradient f (x k))
  have hstep : x (k + 1) - x k = -(t k • g) := by rw [hstep_all k, samStep_apply]; abel
  have herr : ‖g - gradient f (x k)‖ ≤ L * ρBar :=
    (norm_gradient_add_norm_smul_sub_le hf hρ_nn (x k) (hgrad_ne k)).trans
      (mul_le_mul_of_nonneg_left (hρ_le k) hf.pos.le)
  have hdot : ‖gradient f (x k)‖ ^ 2 ≤ ⟪gradient f (x k), g⟫ := by
    rw [real_inner_comm]; exact inner_sam_grad_ge_norm_sq hf.contDiff hconv hρ_nn (hgrad_ne k)
  have hdesc := hf.satisfiesDescentCondition.apply_le (x k) (x (k + 1))
  rw [hstep, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg ht_nn, mul_pow] at hdesc
  have hnorm_id : ‖g‖ ^ 2 =
      ‖g - gradient f (x k)‖ ^ 2 + 2 * ⟪gradient f (x k), g⟫ - ‖gradient f (x k)‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  have halg1 : -(t k * ⟪gradient f (x k), g⟫) + L / 2 * (t k ^ 2 * ‖g‖ ^ 2) =
      -(t k * (1 - L * t k) * ⟪gradient f (x k), g⟫) +
        (L * t k ^ 2 / 2) * ‖g - gradient f (x k)‖ ^ 2 -
        (L * t k ^ 2 / 2) * ‖gradient f (x k)‖ ^ 2 := by rw [hnorm_id]; ring
  have h1 := mul_le_mul_of_nonneg_left hdot (mul_nonneg ht_nn (by linarith : 0 ≤ 1 - L * t k))
  have h2 : (L * t k ^ 2 / 2) * ‖g - gradient f (x k)‖ ^ 2 ≤ (L ^ 3 * ρBar ^ 2 / 2) * t k ^ 2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) herr 2)
      (by positivity [hf.pos] : 0 ≤ L * t k ^ 2 / 2)
    linarith
  have halg2 : t k * (1 - L * t k) * ‖gradient f (x k)‖ ^ 2 +
      (L * t k ^ 2 / 2) * ‖gradient f (x k)‖ ^ 2 =
      (t k / 2) * (2 - L * t k) * ‖gradient f (x k)‖ ^ 2 := by ring
  have h3 := mul_le_mul_of_nonneg_right
    (by nlinarith : t k / 2 ≤ (t k / 2) * (2 - L * t k)) (sq_nonneg ‖gradient f (x k)‖)
  linarith

private lemma eventually_mul_lt_one_of_summable_sq {L : ℝ} (hL : 0 < L) {t : ℕ → ℝ}
    (ht_sq : Summable (fun k ↦ t k ^ 2)) : ∃ K : ℕ, ∀ k ≥ K, L * t k < 1 := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (ht_sq.tendsto_atTop_zero.eventually (Iio_mem_nhds (by positivity : 0 < (1 / L) ^ 2)))
  exact ⟨K, fun k hk ↦ (lt_div_iff₀' hL).1
    (lt_of_pow_lt_pow_left₀ 2 (one_div_nonneg.2 hL.le) (mem_Iio.1 (hK k hk)))⟩

/-- First part of the convex diminishing-stepsize SAM convergence theorem: under global
`L`-Lipschitz smoothness, convexity, `∑ t k ^ 2 < ∞`, `∑ t k = ∞`, bounded perturbation radii,
nonvanishing gradients, and objective values bounded below along the trajectory, the gradient norms
satisfy `liminf_{k → ∞} ‖∇ f (x k)‖ = 0`. -/
theorem theorem_3_2_part1 {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hconv : ConvexOn ℝ Set.univ f)
    (hseq : IsSAMSeq f t ρ x) (ht_sq : Summable (fun k ↦ t k ^ 2))
    (ht_div : ¬ Summable t) (hρ_bdd : BddAbove (Set.range ρ))
    (hgrad_ne : ∀ k, gradient f (x k) ≠ 0)
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    HasLiminfZeroGrad f x := by
  have ht_nn : ∀ k, 0 ≤ t k := (isSAMSeq_iff.1 hseq).1
  obtain ⟨ρBar, hρBar⟩ := hρ_bdd; obtain ⟨m, hm⟩ := hf_bdd
  have hρ_le : ∀ k, ρ k ≤ ρBar := fun k ↦ hρBar (Set.mem_range_self k)
  have hf_ge : ∀ k, m ≤ f (x k) := fun k ↦ hm (Set.mem_range_self k)
  obtain ⟨K, hK⟩ := eventually_mul_lt_one_of_summable_sq hf.pos ht_sq
  let C : ℝ := L ^ 3 * ρBar ^ 2 / 2
  have htail_sq : Summable (fun j ↦ t (j + K) ^ 2) := (summable_nat_add_iff K).2 ht_sq
  have htele : ∀ M : ℕ, ∑ j ∈ Finset.range M, (f (x (j + K)) - f (x (j + 1 + K))) =
      f (x K) - f (x (M + K)) := fun M ↦ by
    induction M with | zero => simp | succ M ih => rw [Finset.sum_range_succ, ih]; ring
  have htail_sum : Summable (fun j ↦ (t (j + K) / 2) * ‖gradient f (x (j + K))‖ ^ 2) := by
    refine summable_of_sum_range_le (c := (f (x K) - m) + C * ∑' j, t (j + K) ^ 2)
      (fun j ↦ mul_nonneg (div_nonneg (ht_nn (j + K)) zero_le_two) (sq_nonneg _)) fun N ↦ ?_
    have hsum_step : ∑ j ∈ Finset.range N, (t (j + K) / 2) * ‖gradient f (x (j + K))‖ ^ 2 ≤
        ∑ j ∈ Finset.range N, (f (x (j + K)) - f (x (j + 1 + K)) + C * t (j + K) ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa [Nat.add_right_comm] using
          sam_convex_descent_step hf hconv hseq hgrad_ne hρ_le (hK (j + K) (Nat.le_add_left K j))
    have hsq_le : ∑ j ∈ Finset.range N, C * t (j + K) ^ 2 ≤ C * ∑' j, t (j + K) ^ 2 := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
        (htail_sq.sum_le_tsum (Finset.range N) fun j _ ↦ sq_nonneg _) (by positivity [hf.pos])
    rw [Finset.sum_add_distrib, htele N] at hsum_step; linarith [hf_ge (N + K)]
  have hweighted_sum : Summable (fun k ↦ t k * ‖gradient f (x k)‖ ^ 2) := (summable_nat_add_iff K).1
    ((htail_sum.mul_left 2).congr fun j ↦ by ring)
  rw [hasLiminfZeroGrad_iff_forall_pos_frequently]; intro ε hε
  by_contra hnot; rw [Filter.not_frequently] at hnot; push Not at hnot
  obtain ⟨N, hN⟩ := eventually_atTop.1 hnot
  have htail_t : Summable (fun j ↦ ε ^ 2 * t (j + N)) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg ε) (ht_nn (j + N))) (fun j ↦ by
      have := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hε.le (hN (j + N) (Nat.le_add_left N j)) 2) (ht_nn (j + N))
      linarith) ((summable_nat_add_iff N).2 hweighted_sum)
  exact ht_div ((summable_nat_add_iff N).1 ((htail_t.mul_left (ε ^ 2)⁻¹).congr
    fun j ↦ inv_mul_cancel_left₀ (pow_ne_zero 2 hε.ne') (t (j + N))))

/-- Under the smoothness, convexity, square-summable stepsize, bounded-radius,
nonvanishing-gradient, and lower-boundedness hypotheses of convex diminishing-stepsize SAM, the
sequence of objective values `f (x k)` converges to a finite limit. -/
theorem theorem_3_2_value_converges {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hconv : ConvexOn ℝ Set.univ f)
    (hseq : IsSAMSeq f t ρ x) (ht_sq : Summable (fun k ↦ t k ^ 2))
    (hρ_bdd : BddAbove (Set.range ρ)) (hgrad_ne : ∀ k, gradient f (x k) ≠ 0)
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    ∃ c : ℝ, Tendsto (fun k ↦ f (x k)) atTop (𝓝 c) := by
  have ht_nn : ∀ k, 0 ≤ t k := (isSAMSeq_iff.1 hseq).1
  obtain ⟨ρBar, hρBar⟩ := hρ_bdd; obtain ⟨m, hm⟩ := hf_bdd
  have hρ_le : ∀ k, ρ k ≤ ρBar := fun k ↦ hρBar (Set.mem_range_self k)
  have hf_ge : ∀ k, m ≤ f (x k) := fun k ↦ hm (Set.mem_range_self k)
  obtain ⟨K, hK⟩ := eventually_mul_lt_one_of_summable_sq hf.pos ht_sq
  let C : ℝ := L ^ 3 * ρBar ^ 2 / 2
  have hC_nn : 0 ≤ C := by positivity [hf.pos]
  let u : ℕ → ℝ := fun k ↦ C * ∑' i, t (i + k) ^ 2
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ mul_nonneg hC_nn (tsum_nonneg fun i ↦ sq_nonneg _)
  have hu_step : ∀ k, u k = C * t k ^ 2 + u (k + 1) := fun k ↦ by
    dsimp [u]; rw [((summable_nat_add_iff k).2 ht_sq).tsum_eq_zero_add]
    simp only [zero_add, mul_add]; congr 2
    exact tsum_congr fun i ↦ by rw [Nat.add_right_comm, Nat.add_assoc]
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have heq : ∀ k, ∑' i, t (i + k) ^ 2 = (∑' i, t i ^ 2) - ∑ i ∈ Finset.range k, t i ^ 2 :=
      fun k ↦ by linarith [ht_sq.sum_add_tsum_nat_add k]
    have htail : Tendsto (fun k ↦ ∑' i, t (i + k) ^ 2) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ ∑' i, t (i + k) ^ 2) atTop
          (𝓝 ((∑' i, t i ^ 2) - ∑' i, t i ^ 2)) :=
        (tendsto_const_nhds.sub ht_sq.hasSum.tendsto_sum_nat).congr fun k ↦ (heq k).symm
      rwa [sub_self] at hsub
    simpa [u] using htail.const_mul C
  let v : ℕ → ℝ := fun j ↦ f (x (j + K)) + u (j + K)
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun j ↦ by
    have hdesc :=
      sam_convex_descent_step hf hconv hseq hgrad_ne hρ_le (hK (j + K) (Nat.le_add_left K j))
    have hnn : 0 ≤ (t (j + K) / 2) * ‖gradient f (x (j + K))‖ ^ 2 :=
      mul_nonneg (div_nonneg (ht_nn (j + K)) zero_le_two) (sq_nonneg _)
    have hust := hu_step (j + K)
    have hj : j + 1 + K = j + K + 1 := by omega
    dsimp [v, C] at hust ⊢; rw [hj]; linarith
  have hv_bdd : BddBelow (Set.range v) := ⟨m, by
    rintro _ ⟨j, rfl⟩; dsimp [v]; linarith [hf_ge (j + K), hu_nn (j + K)]⟩
  have hfu_lim : Tendsto (fun k ↦ f (x k) + u k) atTop (𝓝 (⨅ j, v j)) :=
    (tendsto_add_atTop_iff_nat K).1 (tendsto_atTop_ciInf hv_anti hv_bdd)
  exact ⟨⨅ j, v j, by simpa using hfu_lim.sub hu_lim⟩

/-- Second part of the convex diminishing-stepsize SAM convergence theorem: if `f` admits a
nonempty bounded sublevel set, then the SAM sequence is bounded, every accumulation point is a
global minimizer, `f (x k)` converges to the global minimum value, and if the minimizer is unique
then `x k` converges to it. -/
theorem theorem_3_2_part2 {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hconv : ConvexOn ℝ Set.univ f)
    (hseq : IsSAMSeq f t ρ x) (ht_sq : Summable (fun k ↦ t k ^ 2))
    (ht_div : ¬ Summable t) (hρ_bdd : BddAbove (Set.range ρ))
    (hgrad_ne : ∀ k, gradient f (x k) ≠ 0)
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {α : ℝ} (hne : {z | f z ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {z | f z ≤ α}) :
    Bornology.IsBounded (Set.range x) ∧
    (∀ xBar, MapClusterPt xBar atTop x → IsMinOn f Set.univ xBar) ∧
    (∃ fStar : ℝ, IsGLB (Set.range f) fStar ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 fStar)) ∧
    ((∃! xBar, IsMinOn f Set.univ xBar) →
      ∃ xBar, IsMinOn f Set.univ xBar ∧ Tendsto x atTop (𝓝 xBar)) := by
  have hliminf := theorem_3_2_part1 hf hconv hseq ht_sq ht_div hρ_bdd hgrad_ne hf_bdd
  obtain ⟨c, hc_lim⟩ := theorem_3_2_value_converges hf hconv hseq ht_sq hρ_bdd hgrad_ne hf_bdd
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hc_lim.eventually (Iio_mem_nhds (lt_add_one c)))
  let β : ℝ := max (c + 1) (Finset.sup' (Finset.range (N₀ + 1)) (by simp) fun k ↦ f (x k))
  have hfx_le_β : ∀ k, f (x k) ≤ β := fun k ↦ by
    by_cases hk : N₀ ≤ k
    · exact (mem_Iio.1 (hN₀ k hk)).le.trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun j ↦ f (x j)) (Finset.mem_range.2 (by omega))).trans
        (le_max_right _ _)
  have hK_compact : IsCompact {z | f z ≤ β} :=
    Convex.isCompact_sublevel_of_continuous hconv hf.contDiff.continuous hne hbdd β
  have hx_bdd : Bornology.IsBounded (Set.range x) :=
    hK_compact.isBounded.subset (by rintro _ ⟨k, rfl⟩; exact hfx_le_β k)
  obtain ⟨φ, hφ_mono, hgrad_φ⟩ := hasLiminfZeroGrad_iff_exists_subseq.1 hliminf
  obtain ⟨xStar, _, ψ, hψ_mono, hx_sub⟩ := hK_compact.tendsto_subseq (fun m ↦ hfx_le_β (φ m))
  have hgrad_xStar : gradient f xStar = 0 := tendsto_nhds_unique
    ((hf.satisfiesDescentCondition.continuous_gradient.tendsto xStar).comp hx_sub)
    (hgrad_φ.comp hψ_mono.tendsto_atTop)
  have hxStar_min : IsMinOn f Set.univ xStar :=
    (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn hconv
      (fun z ↦ ((hf.contDiff.differentiable one_ne_zero) z).hasGradientAt) xStar).2 hgrad_xStar
  have hc_eq : c = f xStar := tendsto_nhds_unique
    (hc_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
    ((hf.contDiff.continuous.tendsto xStar).comp hx_sub)
  have hfx_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) := hc_eq ▸ hc_lim
  have hcluster_min : ∀ xBar, MapClusterPt xBar atTop x → IsMinOn f Set.univ xBar :=
    fun xBar hxBar ↦ by
      have hf_cl : MapClusterPt (f xBar) atTop (fun k ↦ f (x k)) :=
        hxBar.map hf.contDiff.continuous.continuousAt tendsto_map
      have hfxBar_eq : f xBar = f xStar := by
        have hmem : f xBar ∈ Optimization.clusterSet (fun k ↦ f (x k)) :=
          Optimization.mem_clusterSet_iff.2 hf_cl
        rwa [Optimization.clusterSet_eq_singleton_of_tendsto hfx_lim, Set.mem_singleton_iff] at hmem
      intro z _; rw [hfxBar_eq]; exact hxStar_min (Set.mem_univ z)
  have hglb : IsGLB (Set.range f) (f xStar) :=
    ⟨fun _ ⟨z, hz⟩ ↦ hz ▸ hxStar_min (Set.mem_univ z), fun _ hb ↦ hb ⟨xStar, rfl⟩⟩
  refine ⟨hx_bdd, hcluster_min, ⟨f xStar, hglb, hfx_lim⟩, ?_⟩
  rintro ⟨xBar, hxBar_min, hxBar_uniq⟩
  have hmem_K : ∀ᶠ k in atTop, x k ∈ {z | f z ≤ β} := Filter.Eventually.of_forall hfx_le_β
  have hcl_eq : Optimization.clusterSet x = {xBar} := by
    obtain ⟨y, hy⟩ := Optimization.clusterSet_nonempty_of_isCompact hK_compact hmem_K
    exact Set.eq_singleton_iff_nonempty_unique_mem.2
      ⟨⟨y, hy⟩, fun z hz ↦ hxBar_uniq z (hcluster_min z (Optimization.mem_clusterSet_iff.1 hz))⟩
  exact ⟨xBar, hxBar_min,
    (Optimization.clusterSet_eq_singleton_iff_tendsto_of_isCompact hK_compact hmem_K).1 hcl_eq⟩

/-- Combined statement of convex diminishing-stepsize SAM convergence: `HasLiminfZeroGrad f x`,
together with boundedness, global optimality of all cluster points, convergence of `f (x k)` to the
optimal value, and iterate convergence under uniqueness whenever `f` has a nonempty bounded sublevel
set. -/
theorem theorem_3_2 {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hconv : ConvexOn ℝ Set.univ f)
    (hseq : IsSAMSeq f t ρ x) (ht_sq : Summable (fun k ↦ t k ^ 2))
    (ht_div : ¬ Summable t) (hρ_bdd : BddAbove (Set.range ρ))
    (hgrad_ne : ∀ k, gradient f (x k) ≠ 0)
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    HasLiminfZeroGrad f x ∧
    (∀ {α : ℝ}, {z | f z ≤ α}.Nonempty → Bornology.IsBounded {z | f z ≤ α} →
      Bornology.IsBounded (Set.range x) ∧
      (∀ xBar, MapClusterPt xBar atTop x → IsMinOn f Set.univ xBar) ∧
      (∃ fStar : ℝ, IsGLB (Set.range f) fStar ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 fStar)) ∧
      ((∃! xBar, IsMinOn f Set.univ xBar) →
        ∃ xBar, IsMinOn f Set.univ xBar ∧ Tendsto x atTop (𝓝 xBar))) :=
  ⟨theorem_3_2_part1 hf hconv hseq ht_sq ht_div hρ_bdd hgrad_ne hf_bdd,
    fun hne hbdd ↦ theorem_3_2_part2 hf hconv hseq ht_sq ht_div hρ_bdd hgrad_ne hf_bdd hne hbdd⟩

/-! ### Non-vacuity witnesses -/

/-- Joint-satisfiability witness for constant-stepsize SAM nonconvergence on a non-degenerate
2-dimensional strongly convex quadratic `A = diag(2, 3)` (`λ_max = 3 < 4 = 2 * λ_min`) with
nonzero linear term `b = (1, -1)`. -/
theorem example_3_1_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    ∃ hA : A.PosDef,
      Finset.sup' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues <
        2 * Matrix.minEigenvalue A ∧
      ∃ t : ℝ, ∃ x₀ : EuclideanSpace ℝ (Fin 2),
        0 < t ∧ t < 1 ∧ 0 < ‖x₀ - Optimization.quadMinimizer A b‖ ∧
        ‖x₀ - Optimization.quadMinimizer A b‖ < 1 ∧
        ¬ Tendsto (generateSAMSeq (Optimization.quadSteepestObj A b) (fun _ ↦ t) (fun _ ↦ 1) x₀)
          atTop (𝓝 (Optimization.quadMinimizer A b)) := by
  intro A b
  obtain ⟨hA, hlamMin, hlamMax⟩ :=
    diag_fin2_posDef_bounds (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)
  obtain ⟨t, x₀, ht0, ht1, hx0, hx1, _, _, _, _, hnot⟩ :=
    example_3_1_constant_sam_not_convergent hA b zero_lt_one zero_lt_one zero_lt_one
  exact ⟨hA, by linarith, t, x₀, ht0, ht1, hx0, hx1, hnot⟩

/-- Non-vacuity witness for the convex diminishing-stepsize SAM theorem on `ℝ²`: for
`f(x) = (1 / 2) * ‖x‖ ^ 2`, harmonic stepsizes `t k = 1 / (k + 2)`, constant perturbation radius
`ρ k = 1`, and initial point `x₀ = (√2, 0)`, every hypothesis holds (including nonvanishing
gradients for all `k` via irrationality of `√2`) and the SAM iterates converge to the unique global
minimizer `0`. -/
theorem theorem_3_2_nonvacuity_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ρ : ℕ → ℝ := fun _ ↦ 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2, 0]
    let x := generateSAMSeq f t ρ x₀
    IsC1LipschitzGrad 1 f ∧
    ConvexOn ℝ Set.univ f ∧
    IsSAMSeq f t ρ x ∧
    Summable (fun k ↦ t k ^ 2) ∧
    ¬ Summable t ∧
    BddAbove (Set.range ρ) ∧
    (∀ k, gradient f (x k) ≠ 0) ∧
    BddBelow (Set.range (fun k ↦ f (x k))) ∧
    ({z | f z ≤ 1}.Nonempty ∧ Bornology.IsBounded {z | f z ≤ 1}) ∧
    (∃! xBar, IsMinOn f Set.univ xBar) ∧
    Tendsto x atTop (𝓝 0) := by
  intro f t ρ x₀ x
  have hOne : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    (Matrix.minEigenvalue_pos_iff_posDef Matrix.isSymm_one).1
      (by rw [Matrix.minEigenvalue_one]; exact zero_lt_one)
  have hf_eq : f = Optimization.quadSteepestObj (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    ext z; rw [Optimization.quadSteepestObj_zero_rhs, Optimization.euclideanLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hgrad : ∀ z : Rn 2, gradient f z = z := fun z ↦ by
    rw [hf_eq, Optimization.gradient_quadSteepestObj hOne.isSymm_real,
      Optimization.quadGrad_zero_rhs, Optimization.euclideanLin_one, LinearMap.id_apply]
  have hf_lip : IsC1LipschitzGrad 1 f := isC1LipschitzGrad_iff.2
    ⟨zero_lt_one, contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ)),
      fun u v ↦ by rw [hgrad u, hgrad v, one_mul]⟩
  have hf_conv : ConvexOn ℝ Set.univ f := hf_eq ▸
    (Optimization.strictConvexOn_quadSteepestObj_of_posDef hOne 0).convexOn
  have hseq : IsSAMSeq f t ρ x :=
    isSAMSeq_generateSAMSeq f (fun k ↦ by dsimp [t]; positivity) (fun _ ↦ zero_le_one) x₀
  have ht_sq : Summable (fun k ↦ t k ^ 2) :=
    ((summable_nat_add_iff 2).2 (Real.summable_nat_pow_inv.2 (by norm_num : (1 : ℕ) < 2))).congr
      fun k ↦ by dsimp [t]; push_cast; rw [one_div, inv_pow]
  have ht_div : ¬ Summable t := fun hsum ↦ Real.not_summable_natCast_inv
    ((summable_nat_add_iff 2).1 (hsum.congr fun k ↦ by dsimp [t]; push_cast; rw [one_div]))
  have hρ_bdd : BddAbove (Set.range ρ) := ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hnorm_e1 : ∀ c : ℝ, ‖WithLp.toLp 2 (![c, 0] : Fin 2 → ℝ)‖ = |c| := fun c ↦ by
    have hsq : ‖WithLp.toLp 2 (![c, 0] : Fin 2 → ℝ)‖ ^ 2 = |c| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    exact le_antisymm (le_of_sq_le_sq hsq.le (abs_nonneg c))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have hirr : ∀ p q : ℚ, p ≠ 0 → (p : ℝ) * Real.sqrt 2 + (q : ℝ) ≠ 0 := fun p q hp h0 ↦ by
    have hpR : (p : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hp
    exact irrational_sqrt_two ⟨-q / p, by push_cast; field_simp [hpR]; linarith⟩
  have hinv : ∀ k : ℕ, ∃ p q : ℚ, p ≠ 0 ∧
      x k = WithLp.toLp 2 (![(p : ℝ) * Real.sqrt 2 + (q : ℝ), 0] : Fin 2 → ℝ) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨1, 0, one_ne_zero, ?_⟩
      dsimp [x]; rw [generateSAMSeq_zero]; ext i; fin_cases i <;> simp [x₀]
    | succ k ih =>
      rcases ih with ⟨p, q, hp, hxk⟩
      set a : ℝ := (p : ℝ) * Real.sqrt 2 + (q : ℝ)
      have ha_ne : a ≠ 0 := hirr p q hp
      let s : ℚ := if 0 < a then 1 else -1
      have hdiv_inv : |a|⁻¹ * a = (s : ℝ) := by
        rw [inv_mul_eq_div]
        by_cases hpos : 0 < a
        · simp only [s, hpos, ↓reduceIte, Rat.cast_one]; rw [abs_of_pos hpos, div_self hpos.ne']
        · have hneg : a < 0 := lt_of_le_of_ne (not_lt.1 hpos) ha_ne
          simp only [s, hpos, ↓reduceIte, Rat.cast_neg, Rat.cast_one]
          rw [abs_of_neg hneg, div_neg, div_self hneg.ne]
      let tkQ : ℚ := 1 / ((k : ℚ) + 2)
      have htkQ : (tkQ : ℝ) = t k := by dsimp [tkQ, t]; push_cast; rfl
      have h1_sub_ne : (1 : ℚ) - tkQ ≠ 0 := by
        have hden : (k : ℚ) + 2 ≠ 0 := by positivity
        have hnum : (k : ℚ) + 1 ≠ 0 := by positivity
        dsimp [tkQ]; rw [one_sub_div hden, show (k : ℚ) + 2 - 1 = (k : ℚ) + 1 by ring]
        exact div_ne_zero hnum hden
      refine ⟨(1 - tkQ) * p, (1 - tkQ) * q - tkQ * s, mul_ne_zero h1_sub_ne hp, ?_⟩
      dsimp [x]; rw [generateSAMSeq_succ]; change samStep f (t k) (ρ k) (x k) = _
      rw [hxk, samStep_apply]; simp_rw [hgrad]; rw [hnorm_e1 a]
      have hpert : WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ) +
          (ρ k / |a|) • WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ) =
          WithLp.toLp 2 (![a + (s : ℝ), 0] : Fin 2 → ℝ) := by
        ext i; fin_cases i <;> simp [ρ, hdiv_inv]
      rw [hpert]; ext i; fin_cases i
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [← htkQ]; push_cast; dsimp [a]; ring
      · simp
  have hgrad_ne : ∀ k, gradient f (x k) ≠ 0 := fun k ↦ by
    rcases hinv k with ⟨p, q, hp, hxk⟩
    rw [hgrad, hxk]; intro h0
    have hcoord := congrArg (fun z : Rn 2 ↦ z.ofLp 0) h0
    simp only [PiLp.zero_apply, Matrix.cons_val_zero] at hcoord
    exact hirr p q hp hcoord
  have hf_bdd : BddBelow (Set.range (fun k ↦ f (x k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; dsimp [f]; positivity⟩
  have hsub_ne : {z | f z ≤ 1}.Nonempty := ⟨0, by dsimp [f]; norm_num⟩
  have hsub_bdd : Bornology.IsBounded {z | f z ≤ 1} :=
    (Metric.isBounded_closedBall (x := (0 : Rn 2)) (r := Real.sqrt 2)).subset fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt zero_le_two]; dsimp [f] at hz; linarith)
        (Real.sqrt_nonneg 2)
  have hmin_iff : ∀ z, IsMinOn f Set.univ z ↔ z = 0 := fun z ↦ by
    rw [hf_eq, Optimization.isMinOn_univ_quadSteepestObj_iff hOne,
      Optimization.quadMinimizer_zero_rhs]
  have huniq : ∃! xBar, IsMinOn f Set.univ xBar :=
    ⟨0, (hmin_iff 0).2 rfl, fun y hy ↦ (hmin_iff y).1 hy⟩
  have hconv_res :=
    (theorem_3_2 hf_lip hf_conv hseq ht_sq ht_div hρ_bdd hgrad_ne hf_bdd).2 hsub_ne hsub_bdd
  obtain ⟨xBar, hxBar_min, hx_lim⟩ := hconv_res.2.2.2 huniq
  exact ⟨hf_lip, hf_conv, hseq, ht_sq, ht_div, hρ_bdd, hgrad_ne, hf_bdd,
    ⟨hsub_ne, hsub_bdd⟩, huniq, (hmin_iff xBar).1 hxBar_min ▸ hx_lim⟩

end Papers.arxiv_2401_08060
